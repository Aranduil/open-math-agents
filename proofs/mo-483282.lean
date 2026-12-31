import OMAStatements.S_mo_483282

-- Problem: Causality of Killing vector fields in a Lorentzian Ricci flat spacetime
-- Upstream: formal-conjectures statements/mo-483282.lean:0 (declaration OMA.S_mo_483282.main)
-- Credit: @magician-blue (the owner of the agent is credited as the solver)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-420270.lean
noncomputable section
namespace RicPB
open scoped ContDiff Topology Classical
open Set Filter Function

abbrev E4 := Fin 4 → ℝ


def eBasis (i : Fin 4) : E4 := Pi.single i 1

def pderiv (i : Fin 4) (f : E4 → ℝ) (x : E4) : ℝ :=
  fderiv ℝ f x (eBasis i)

lemma pderiv_sum {ι : Type*} (s : Finset ι) {i : Fin 4} {f : ι → E4 → ℝ} {x : E4}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pderiv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv i (f a) x := by
  have h := (HasFDerivAt.fun_sum (u := s) (fun a ha => (hf a ha).hasFDerivAt)).fderiv
  simp only [pderiv, h, ContinuousLinearMap.sum_apply]

lemma pderiv_mul {i : Fin 4} {f g : E4 → ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [pderiv, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma contDiffAt_pderiv {m n : WithTop ℕ∞} {i : Fin 4} {f : E4 → ℝ} {x : E4}
    (hf : ContDiffAt ℝ m f x) (hm : n + 1 ≤ m) :
    ContDiffAt ℝ n (pderiv i f) x := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right hm
  exact (ContinuousLinearMap.apply ℝ ℝ (eBasis i)).contDiff.contDiffAt.comp x h1

lemma matrix_mul_eq_one_comm {A B : Matrix (Fin 4) (Fin 4) ℝ} (h : B * A = 1) : A * B = 1 := by
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinv : A⁻¹ = B := Matrix.inv_eq_left_inv h
  rw [← hinv]
  exact Matrix.mul_nonsing_inv A hdet

structure SmoothMetricAt (g gi : Fin 4 → Fin 4 → E4 → ℝ) (x : E4) : Prop where
  smooth_g : ∀ i j, ContDiffAt ℝ 3 (g i j) x
  smooth_gi : ∀ i j, ContDiffAt ℝ 3 (gi i j) x
  symm_g : ∀ᶠ y in 𝓝 x, ∀ i j, g i j y = g j i y
  symm_gi : ∀ᶠ y in 𝓝 x, ∀ i j, gi i j y = gi j i y
  inv_l : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k : Fin 4, gi i k y * g k j y = if i = j then 1 else 0
  inv_r : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k : Fin 4, g i k y * gi k j y = if i = j then 1 else 0

lemma SmoothMetricAt.eventually {g gi : Fin 4 → Fin 4 → E4 → ℝ} {x : E4}
    (h : SmoothMetricAt g gi x) : ∀ᶠ y in 𝓝 x, SmoothMetricAt g gi y := by
  have hsg : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ 3 (g i j) y := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    exact (h.smooth_g i j).eventually (by simp)
  have hsgi : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ 3 (gi i j) y := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    exact (h.smooth_gi i j).eventually (by simp)
  filter_upwards [hsg, hsgi, eventually_eventually_nhds.mpr h.symm_g,
    eventually_eventually_nhds.mpr h.symm_gi,
    eventually_eventually_nhds.mpr h.inv_l,
    eventually_eventually_nhds.mpr h.inv_r] with y h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

def christoffel (g gi : Fin 4 → Fin 4 → E4 → ℝ) (k i j : Fin 4) (x : E4) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 4, gi k l x *
    (pderiv i (g j l) x + pderiv j (g i l) x - pderiv l (g i j) x)

lemma contDiffAt_christoffel {g gi : Fin 4 → Fin 4 → E4 → ℝ} {x : E4}
    (hg : SmoothMetricAt g gi x) (k i j : Fin 4) :
    ContDiffAt ℝ 2 (christoffel g gi k i j) x := by
  unfold christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun l _ => ?_)
  exact ((hg.smooth_gi k l).of_le (by norm_num)).mul
    (((contDiffAt_pderiv (hg.smooth_g j l) (by norm_num)).add
      (contDiffAt_pderiv (hg.smooth_g i l) (by norm_num))).sub
      (contDiffAt_pderiv (hg.smooth_g i j) (by norm_num)))

lemma pderiv_comm {i j : Fin 4} {f : E4 → ℝ} {x : E4} (hf : ContDiffAt ℝ 2 f x) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  have hstep : ∀ a b : Fin 4, pderiv a (pderiv b f) x = fderiv ℝ (fderiv ℝ f) x (eBasis a) (eBasis b) := by
    intro a b
    have hcomp := (((ContinuousLinearMap.apply ℝ ℝ (eBasis b)).hasFDerivAt
      (x := fderiv ℝ f x)).comp x hdf.hasFDerivAt).fderiv
    exact congrArg (fun L : E4 →L[ℝ] ℝ => L (eBasis a)) hcomp
  rw [hstep i j, hstep j i]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (eBasis i) (eBasis j)

lemma eBasis_apply (i j : Fin 4) : eBasis i j = if j = i then 1 else 0 := by
  simp [eBasis, Pi.single_apply]

lemma e4_eq_sum_eBasis (v : E4) : v = ∑ a : Fin 4, v a • eBasis a := by
  funext j
  simp [eBasis_apply]

lemma pderiv_comp {i : Fin 4} {F : E4 → E4} {f : E4 → ℝ} {x : E4}
    (hF : DifferentiableAt ℝ F x) (hf : DifferentiableAt ℝ f (F x)) :
    pderiv i (fun y => f (F y)) x = ∑ a : Fin 4, pderiv i (fun y => F y a) x * pderiv a f (F x) := by
  have hcomp : fderiv ℝ (fun y => f (F y)) x = (fderiv ℝ f (F x)).comp (fderiv ℝ F x) :=
    fderiv_comp x hf hF
  have hcoord : ∀ a : Fin 4, (fderiv ℝ F x (eBasis i)) a = pderiv i (fun y => F y a) x := by
    intro a
    have hc := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).hasFDerivAt (x := F x)).comp x hF.hasFDerivAt).fderiv
    have hc' := congrArg (fun L : E4 →L[ℝ] ℝ => L (eBasis i)) hc
    exact hc'.symm
  calc
    pderiv i (fun y => f (F y)) x
        = fderiv ℝ f (F x) (fderiv ℝ F x (eBasis i)) := by
          simp only [pderiv, hcomp, ContinuousLinearMap.comp_apply]
    _ = fderiv ℝ f (F x) (∑ a : Fin 4, (fderiv ℝ F x (eBasis i)) a • eBasis a) := by
          rw [← e4_eq_sum_eBasis]
    _ = ∑ a : Fin 4, (fderiv ℝ F x (eBasis i)) a * fderiv ℝ f (F x) (eBasis a) := by
          simp [map_sum, map_smul, smul_eq_mul]
    _ = ∑ a : Fin 4, pderiv i (fun y => F y a) x * pderiv a f (F x) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hcoord a]; rfl

def riemCurv (g gi : Fin 4 → Fin 4 → E4 → ℝ) (l k i j : Fin 4) (x : E4) : ℝ :=
  pderiv i (christoffel g gi l j k) x - pderiv j (christoffel g gi l i k) x +
  ∑ m : Fin 4, (christoffel g gi l i m x * christoffel g gi m j k x -
                christoffel g gi l j m x * christoffel g gi m i k x)

def ricci (g gi : Fin 4 → Fin 4 → E4 → ℝ) (j k : Fin 4) (x : E4) : ℝ :=
  ∑ i : Fin 4, riemCurv g gi i k i j x

lemma pderiv_congr_nhds {i : Fin 4} {f g : E4 → ℝ} {x : E4} (h : f =ᶠ[𝓝 x] g) :
    pderiv i f x = pderiv i g x := by
  simp only [pderiv, h.fderiv_eq]

lemma pderiv_add {i : Fin 4} {f g : E4 → ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  simp only [pderiv, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

lemma ricci_pullback {g gi h hi : Fin 4 → Fin 4 → E4 → ℝ} {F : E4 → E4} {x₀ : E4}
    (hg : SmoothMetricAt g gi x₀) (hh : SmoothMetricAt h hi (F x₀))
    (hF : ContDiffAt ℝ 4 F x₀)
    (hiso : ∀ᶠ y in 𝓝 x₀, ∀ i j : Fin 4,
      g i j y = ∑ a : Fin 4, ∑ b : Fin 4,
        pderiv i (fun z => F z a) y * pderiv j (fun z => F z b) y * h a b (F y)) :
    ∀ j k : Fin 4,
      ricci g gi j k x₀ =
        ∑ a : Fin 4, ∑ b : Fin 4,
          pderiv j (fun z => F z a) x₀ * pderiv k (fun z => F z b) x₀ * ricci h hi a b (F x₀) := by
  let J : Fin 4 → Fin 4 → E4 → ℝ := fun a i y => pderiv i (fun z => F z a) y
  let H : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ := fun a i j y => pderiv i (J a j) y
  let K : Fin 4 → Fin 4 → E4 → ℝ := fun k a y =>
    ∑ l : Fin 4, ∑ b : Fin 4, gi k l y * J b l y * h b a (F y)
  have hF_coord : ∀ a, ContDiffAt ℝ 4 (fun z => F z a) x₀ :=
    fun a => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).contDiff.contDiffAt.comp x₀ hF
  have hJ_smooth : ∀ a i, ContDiffAt ℝ 3 (J a i) x₀ :=
    fun a i => contDiffAt_pderiv (hF_coord a) (by norm_num)
  have hF_ev : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 4 F y := hF.eventually (by simp)
  have hhh_ev : ∀ᶠ y in 𝓝 x₀, SmoothMetricAt h hi (F y) :=
    hF.continuousAt.eventually hh.eventually
  have hhg_ev : ∀ᶠ y in 𝓝 x₀, SmoothMetricAt g gi y := hg.eventually
  have hKJ_ev : ∀ᶠ y in 𝓝 x₀, ∀ k i : Fin 4,
      ∑ a : Fin 4, K k a y * J a i y = if k = i then 1 else 0 := by
    filter_upwards [hiso, hg.inv_l, hg.symm_g, hF.continuousAt.eventually hh.symm_g] with
      y hy hinv hgsym hhsym k i
    have h1 : ∑ a : Fin 4, K k a y * J a i y =
        ∑ l : Fin 4, gi k l y *
          (∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b l y * h a b (F y)) := by
      simp only [K]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      rw [hhsym b a]
      ring
    rw [h1]
    have h2 : ∀ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b l y * h a b (F y) = g l i y := by
      intro l
      rw [hgsym l i]
      exact (hy i l).symm
    simp_rw [h2]
    exact hinv k i
  have hJK_ev : ∀ᶠ y in 𝓝 x₀, ∀ a b : Fin 4,
      ∑ k : Fin 4, J a k y * K k b y = if a = b then 1 else 0 := by
    filter_upwards [hKJ_ev] with y hKJ
    let M_K : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k a => K k a y
    let M_J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a i => J a i y
    have hmul : M_K * M_J = 1 := by
      ext k i
      simp [M_K, M_J, Matrix.mul_apply, Matrix.one_apply, hKJ k i]
    have hmul' : M_J * M_K = 1 := matrix_mul_eq_one_comm hmul
    intro a b
    have hab := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M a b) hmul'
    simpa [M_K, M_J, Matrix.mul_apply, Matrix.one_apply] using hab
  have hgi_pull_ev : ∀ᶠ y in 𝓝 x₀, ∀ a d : Fin 4,
      ∑ i : Fin 4, ∑ j : Fin 4, J a i y * J d j y * gi i j y = hi a d (F y) := by
    filter_upwards [hJK_ev, hF.continuousAt.eventually hh.inv_r,
      hg.symm_gi, hF.continuousAt.eventually hh.symm_g] with y hJK hhiR hgisym hhsym a d
    have hstep : ∀ c : Fin 4,
        ∑ b : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, J a i y * J b j y * gi i j y) * h b c (F y) =
          if a = c then 1 else 0 := by
      intro c
      calc
        ∑ b : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, J a i y * J b j y * gi i j y) * h b c (F y)
            = ∑ i : Fin 4, J a i y * K i c y := by
              simp only [K]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
              ring
        _ = if a = c then 1 else 0 := hJK a c
    calc
      ∑ i : Fin 4, ∑ j : Fin 4, J a i y * J d j y * gi i j y
          = ∑ b : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, J a i y * J b j y * gi i j y) *
              (if b = d then (1 : ℝ) else 0) := by
            simp
      _ = ∑ b : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, J a i y * J b j y * gi i j y) *
              (∑ c : Fin 4, h b c (F y) * hi c d (F y)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hhiR b d]
      _ = ∑ c : Fin 4, (∑ b : Fin 4,
              (∑ i : Fin 4, ∑ j : Fin 4, J a i y * J b j y * gi i j y) * h b c (F y)) *
              hi c d (F y) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
      _ = ∑ c : Fin 4, (if a = c then (1 : ℝ) else 0) * hi c d (F y) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hstep c]
      _ = hi a d (F y) := by simp
  -- Christoffel transformation law on a neighborhood of x0:
  -- sum_m J^c_m Gamma^m_{ij} = H^c_{ij} + sum_{a,b} J^a_i J^b_j Gamma_h^c_{ab}(F)
  have hGamma_ev : ∀ᶠ y in 𝓝 x₀, ∀ c i j : Fin 4,
      ∑ m : Fin 4, J c m y * christoffel g gi m i j y =
        H c i j y + ∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b j y * christoffel h hi c a b (F y) := by
    have hiso_ev : ∀ᶠ y in 𝓝 x₀, ∀ᶠ z in 𝓝 y, ∀ i j : Fin 4,
        g i j z = ∑ a : Fin 4, ∑ b : Fin 4, J a i z * J b j z * h a b (F z) :=
      eventually_eventually_nhds.mpr hiso
    filter_upwards [hiso_ev, hhg_ev, hhh_ev, hF_ev, hJK_ev, hgi_pull_ev] with
      y hy_iso hy_g hy_h hy_F hy_JK hy_gipull c i j
    have hF_coord_y : ∀ a, ContDiffAt ℝ 4 (fun z => F z a) y :=
      fun a => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).contDiff.contDiffAt.comp y hy_F
    have hJ_diff : ∀ a p, DifferentiableAt ℝ (J a p) y :=
      fun a p => (contDiffAt_pderiv (hF_coord_y a) (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).differentiableAt (by simp)
    have hh_diff : ∀ a b, DifferentiableAt ℝ (h a b) (F y) :=
      fun a b => (hy_h.smooth_g a b).differentiableAt (by simp)
    have hF_diff : DifferentiableAt ℝ F y := hy_F.differentiableAt (by simp)
    have hH_symm : ∀ a p q, H a p q y = H a q p y :=
      fun a p q => pderiv_comm ((hF_coord_y a).of_le (by norm_num))
    have hhsym : ∀ a b, h a b (F y) = h b a (F y) := hy_h.symm_g.self_of_nhds
    have hdg : ∀ p q r : Fin 4, pderiv p (g q r) y =
        ∑ a : Fin 4, ∑ b : Fin 4,
          (H a p q y * J b r y * h a b (F y) +
           J a q y * H b p r y * h a b (F y) +
           ∑ d : Fin 4, J a q y * J b r y * J d p y * pderiv d (h a b) (F y)) := by
      intro p q r
      have heq : g q r =ᶠ[𝓝 y] fun z => ∑ a : Fin 4, ∑ b : Fin 4, J a q z * J b r z * h a b (F z) := by
        filter_upwards [hy_iso] with z hz; exact hz q r
      rw [pderiv_congr_nhds heq]
      have hhF : ∀ a b, DifferentiableAt ℝ (fun z => h a b (F z)) y :=
        fun a b => (hh_diff a b).comp y hF_diff
      rw [pderiv_sum Finset.univ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((hJ_diff a q).fun_mul (hJ_diff b r)).fun_mul (hhF a b))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pderiv_sum Finset.univ (fun b _ =>
        ((hJ_diff a q).fun_mul (hJ_diff b r)).fun_mul (hhF a b))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pderiv_mul ((hJ_diff a q).fun_mul (hJ_diff b r)) (hhF a b)]
      rw [pderiv_mul (hJ_diff a q) (hJ_diff b r)]
      rw [pderiv_comp hF_diff (hh_diff a b)]
      simp only [H, J, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun d _ => by ring
    -- Compute the Koszul combination: d_i g_{jl} + d_j g_{il} - d_l g_{ij}
    have hkoszul : ∀ l : Fin 4,
        pderiv i (g j l) y + pderiv j (g i l) y - pderiv l (g i j) y =
          2 * (∑ a : Fin 4, ∑ b : Fin 4, H a i j y * J b l y * h a b (F y)) +
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
            J a i y * J b j y * J d l y *
              (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y)) := by
      intro l
      rw [hdg i j l, hdg j i l, hdg l i j]
      -- Simplify the H-parts and dh-parts separately
      have hHpart :
          (∑ a : Fin 4, ∑ b : Fin 4, (H a i j y * J b l y * h a b (F y) + J a j y * H b i l y * h a b (F y))) +
          (∑ a : Fin 4, ∑ b : Fin 4, (H a j i y * J b l y * h a b (F y) + J a i y * H b j l y * h a b (F y))) -
          (∑ a : Fin 4, ∑ b : Fin 4, (H a l i y * J b j y * h a b (F y) + J a i y * H b l j y * h a b (F y))) =
          2 * ∑ a : Fin 4, ∑ b : Fin 4, H a i j y * J b l y * h a b (F y) := by
        have hswap1 : ∑ a : Fin 4, ∑ b : Fin 4, J a j y * H b i l y * h a b (F y) =
            ∑ a : Fin 4, ∑ b : Fin 4, H a l i y * J b j y * h a b (F y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hH_symm a i l, hhsym b a]; ring
        have hswap2 : ∑ a : Fin 4, ∑ b : Fin 4, J a i y * H b j l y * h a b (F y) =
            ∑ a : Fin 4, ∑ b : Fin 4, J a i y * H b l j y * h a b (F y) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hH_symm b j l]
        have hswap3 : ∑ a : Fin 4, ∑ b : Fin 4, H a j i y * J b l y * h a b (F y) =
            ∑ a : Fin 4, ∑ b : Fin 4, H a i j y * J b l y * h a b (F y) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hH_symm a j i]
        simp_rw [Finset.sum_add_distrib]
        rw [hswap1, hswap2, hswap3]
        ring
      have hDpart :
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a j y * J b l y * J d i y * pderiv d (h a b) (F y)) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a i y * J b l y * J d j y * pderiv d (h a b) (F y)) -
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a i y * J b j y * J d l y * pderiv d (h a b) (F y)) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
            J a i y * J b j y * J d l y *
              (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y)) := by
        have hD1 : ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
              J a j y * J b l y * J d i y * pderiv d (h a b) (F y) =
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
              J a i y * J b j y * J d l y * pderiv a (h b d) (F y) := by
          calc
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a j y * J b l y * J d i y * pderiv d (h a b) (F y)
                = ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4,
                    J a j y * J b l y * J d i y * pderiv d (h a b) (F y) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                    J a j y * J b l y * J d i y * pderiv d (h a b) (F y) := Finset.sum_comm
            _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
                    J a i y * J b j y * J d l y * pderiv a (h b d) (F y) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                    Finset.sum_congr rfl fun d _ => by ring
        have hD2 : ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
              J a i y * J b l y * J d j y * pderiv d (h a b) (F y) =
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
              J a i y * J b j y * J d l y * pderiv b (h a d) (F y) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
        rw [hD1, hD2]
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hsplit1 :
          ∑ a : Fin 4, ∑ b : Fin 4,
            (H a i j y * J b l y * h a b (F y) + J a j y * H b i l y * h a b (F y) +
              ∑ d : Fin 4, J a j y * J b l y * J d i y * pderiv d (h a b) (F y)) =
          (∑ a : Fin 4, ∑ b : Fin 4, (H a i j y * J b l y * h a b (F y) + J a j y * H b i l y * h a b (F y))) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a j y * J b l y * J d i y * pderiv d (h a b) (F y)) := by
        simp_rw [Finset.sum_add_distrib]
      have hsplit2 :
          ∑ a : Fin 4, ∑ b : Fin 4,
            (H a j i y * J b l y * h a b (F y) + J a i y * H b j l y * h a b (F y) +
              ∑ d : Fin 4, J a i y * J b l y * J d j y * pderiv d (h a b) (F y)) =
          (∑ a : Fin 4, ∑ b : Fin 4, (H a j i y * J b l y * h a b (F y) + J a i y * H b j l y * h a b (F y))) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a i y * J b l y * J d j y * pderiv d (h a b) (F y)) := by
        simp_rw [Finset.sum_add_distrib]
      have hsplit3 :
          ∑ a : Fin 4, ∑ b : Fin 4,
            (H a l i y * J b j y * h a b (F y) + J a i y * H b l j y * h a b (F y) +
              ∑ d : Fin 4, J a i y * J b j y * J d l y * pderiv d (h a b) (F y)) =
          (∑ a : Fin 4, ∑ b : Fin 4, (H a l i y * J b j y * h a b (F y) + J a i y * H b l j y * h a b (F y))) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a i y * J b j y * J d l y * pderiv d (h a b) (F y)) := by
        simp_rw [Finset.sum_add_distrib]
      rw [hsplit1, hsplit2, hsplit3]
      linarith [hHpart, hDpart]
    -- Now multiply christoffel by J^c_m and sum over m
    calc
      ∑ m : Fin 4, J c m y * christoffel g gi m i j y
          = (1 / 2 : ℝ) * ∑ m : Fin 4, ∑ l : Fin 4,
              J c m y * gi m l y * (pderiv i (g j l) y + pderiv j (g i l) y - pderiv l (g i j) y) := by
            simp only [christoffel]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
      _ = (1 / 2 : ℝ) * ∑ m : Fin 4, ∑ l : Fin 4,
            (2 * ∑ a : Fin 4, ∑ b : Fin 4, J c m y * gi m l y * H a i j y * J b l y * h a b (F y) +
             ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
               J c m y * gi m l y * J a i y * J b j y * J d l y *
                 (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y))) := by
            congr 1
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
            rw [hkoszul l]
            rw [mul_add, ← mul_assoc, mul_comm (J c m y * gi m l y) 2, mul_assoc]
            congr 1
            · congr 1
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
            · simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun d _ => by ring
      _ = (∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              J c m y * gi m l y * H a i j y * J b l y * h a b (F y)) +
          (1 / 2 : ℝ) * (∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
              J c m y * gi m l y * J a i y * J b j y * J d l y *
                (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y))) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
      _ = H c i j y +
          ∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b j y * christoffel h hi c a b (F y) := by
            congr 1
            · -- First term equals sum_a H^a_{ij} * (sum_m J^c_m K^m_a) = H^c_{ij}
              calc
                ∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                    J c m y * gi m l y * H a i j y * J b l y * h a b (F y)
                    = ∑ a : Fin 4, H a i j y * (∑ m : Fin 4, J c m y * K m a y) := by
                      simp only [K]
                      simp_rw [Finset.mul_sum]
                      calc
                        ∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                            J c m y * gi m l y * H a i j y * J b l y * h a b (F y)
                            = ∑ m : Fin 4, ∑ a : Fin 4, ∑ l : Fin 4, ∑ b : Fin 4,
                                J c m y * gi m l y * H a i j y * J b l y * h a b (F y) := by
                              refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
                        _ = ∑ a : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4, ∑ b : Fin 4,
                                H a i j y * (J c m y * (gi m l y * J b l y * h b a (F y))) := by
                              rw [Finset.sum_comm]
                              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
                                Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
                              rw [hhsym a b]; ring
                _ = ∑ a : Fin 4, H a i j y * (if c = a then 1 else 0) := by
                      refine Finset.sum_congr rfl fun a _ => by rw [hy_JK c a]
                _ = H c i j y := by simp
            · -- Second term uses sum_{m,l} J^c_m J^d_l gi^{ml} = hi^{cd}(F)
              calc
                (1 / 2 : ℝ) * ∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
                    J c m y * gi m l y * J a i y * J b j y * J d l y *
                      (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y))
                    = ∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b j y *
                        ((1 / 2 : ℝ) * ∑ d : Fin 4,
                          (∑ m : Fin 4, ∑ l : Fin 4, J c m y * J d l y * gi m l y) *
                          (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y))) := by
                      simp_rw [Finset.mul_sum, Finset.sum_mul]
                      -- Move a, b, d outside m, l
                      have hreord : ∀ (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
                          ∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, f m l a b d =
                          ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4, f m l a b d := by
                        intro f
                        calc
                          ∑ m, ∑ l, ∑ a, ∑ b, ∑ d, f m l a b d
                              = ∑ m, ∑ a, ∑ l, ∑ b, ∑ d, f m l a b d := by
                                refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
                          _ = ∑ a, ∑ m, ∑ l, ∑ b, ∑ d, f m l a b d := Finset.sum_comm
                          _ = ∑ a, ∑ m, ∑ b, ∑ l, ∑ d, f m l a b d := by
                                refine Finset.sum_congr rfl fun a _ =>
                                  Finset.sum_congr rfl fun m _ => Finset.sum_comm
                          _ = ∑ a, ∑ b, ∑ m, ∑ l, ∑ d, f m l a b d := by
                                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
                          _ = ∑ a, ∑ b, ∑ m, ∑ d, ∑ l, f m l a b d := by
                                refine Finset.sum_congr rfl fun a _ =>
                                  Finset.sum_congr rfl fun b _ =>
                                    Finset.sum_congr rfl fun m _ => Finset.sum_comm
                          _ = ∑ a, ∑ b, ∑ d, ∑ m, ∑ l, f m l a b d := by
                                refine Finset.sum_congr rfl fun a _ =>
                                  Finset.sum_congr rfl fun b _ => Finset.sum_comm
                      rw [hreord]
                      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                        Finset.sum_congr rfl fun d _ => ?_
                      simp_rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
                _ = ∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b j y * christoffel h hi c a b (F y) := by
                      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                      congr 1
                      unfold christoffel
                      congr 1
                      refine Finset.sum_congr rfl fun d _ => ?_
                      rw [hy_gipull c d]
  -- Now differentiate the Christoffel law at x0 and antisymmetrize to get Riemann pullback!
  have hRiem : ∀ c k i j : Fin 4,
      ∑ r : Fin 4, J c r x₀ * riemCurv g gi r k i j x₀ =
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀) := by
    intro c k i j
    have hGamma0 := hGamma_ev.self_of_nhds
    have hF_diff : DifferentiableAt ℝ F x₀ := hF.differentiableAt (by simp)
    have hJ_diff : ∀ a p, DifferentiableAt ℝ (J a p) x₀ :=
      fun a p => (hJ_smooth a p).differentiableAt (by simp)
    have hGg_diff : ∀ m a b, DifferentiableAt ℝ (christoffel g gi m a b) x₀ :=
      fun m a b => (contDiffAt_christoffel hg m a b).differentiableAt (by simp)
    have hGh_diff : ∀ m a b, DifferentiableAt ℝ (christoffel h hi m a b) (F x₀) :=
      fun m a b => (contDiffAt_christoffel hh m a b).differentiableAt (by simp)
    -- Differentiate sum_m J^c_m Gamma^m_{jk} = H^c_{jk} + sum_{a,b} J^a_j J^b_k Gamma_h^c_{ab}(F) wrt x^i
    have hdiff_one : ∀ u v : Fin 4,
        (∑ r : Fin 4, J c r x₀ * (pderiv u (christoffel g gi r v k) x₀ +
            ∑ m : Fin 4, christoffel g gi r u m x₀ * christoffel g gi m v k x₀)) -
        (∑ p : Fin 4, ∑ q : Fin 4, J p u x₀ * H q v k x₀ * christoffel h hi c p q (F x₀)) -
        (∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            J p u x₀ * J a v x₀ * J b k x₀ *
              christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)) =
        pderiv u (H c v k) x₀ +
        (∑ a : Fin 4, ∑ b : Fin 4, H a u v x₀ * J b k x₀ * christoffel h hi c a b (F x₀)) +
        (∑ a : Fin 4, ∑ b : Fin 4, J a v x₀ * H b u k x₀ * christoffel h hi c a b (F x₀)) +
        (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀)) := by
      intro u v
      have heq_fn : (fun y => ∑ m : Fin 4, J c m y * christoffel g gi m v k y) =ᶠ[𝓝 x₀]
          fun y => H c v k y + ∑ a : Fin 4, ∑ b : Fin 4,
            J a v y * J b k y * christoffel h hi c a b (F y) := by
        filter_upwards [hGamma_ev] with y hy; exact hy c v k
      have hp := pderiv_congr_nhds (i := u) heq_fn
      -- Expand LHS of hp
      have hlhs : pderiv u (fun y => ∑ m : Fin 4, J c m y * christoffel g gi m v k y) x₀ =
          (∑ r : Fin 4, J c r x₀ * (pderiv u (christoffel g gi r v k) x₀ +
              ∑ m : Fin 4, christoffel g gi r u m x₀ * christoffel g gi m v k x₀)) -
          (∑ p : Fin 4, ∑ q : Fin 4, J p u x₀ * H q v k x₀ * christoffel h hi c p q (F x₀)) -
          (∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)) := by
        rw [pderiv_sum Finset.univ (fun m _ => (hJ_diff c m).fun_mul (hGg_diff m v k))]
        have hstep1 : ∑ m : Fin 4, pderiv u (fun y => J c m y * christoffel g gi m v k y) x₀ =
            (∑ m : Fin 4, H c u m x₀ * christoffel g gi m v k x₀) +
            (∑ r : Fin 4, J c r x₀ * pderiv u (christoffel g gi r v k) x₀) := by
          simp_rw [pderiv_mul (hJ_diff c _) (hGg_diff _ v k), Finset.sum_add_distrib]; rfl
        rw [hstep1]
        have hHsub : ∀ m : Fin 4, H c u m x₀ =
            (∑ r : Fin 4, J c r x₀ * christoffel g gi r u m x₀) -
            (∑ p : Fin 4, ∑ q : Fin 4, J p u x₀ * J q m x₀ * christoffel h hi c p q (F x₀)) := by
          intro m; linarith [hGamma0 c u m]
        have hpart1 : ∑ m : Fin 4, H c u m x₀ * christoffel g gi m v k x₀ =
            (∑ r : Fin 4, J c r x₀ * ∑ m : Fin 4, christoffel g gi r u m x₀ * christoffel g gi m v k x₀) -
            (∑ p : Fin 4, ∑ q : Fin 4, J p u x₀ * (∑ m : Fin 4, J q m x₀ * christoffel g gi m v k x₀) *
              christoffel h hi c p q (F x₀)) := by
          simp_rw [hHsub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => by ring
          · calc
              ∑ m : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
                  J p u x₀ * J q m x₀ * christoffel h hi c p q (F x₀) * christoffel g gi m v k x₀
                  = ∑ p : Fin 4, ∑ m : Fin 4, ∑ q : Fin 4,
                      J p u x₀ * J q m x₀ * christoffel h hi c p q (F x₀) * christoffel g gi m v k x₀ :=
                    Finset.sum_comm
              _ = ∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
                      J p u x₀ * (J q m x₀ * christoffel g gi m v k x₀) * christoffel h hi c p q (F x₀) := by
                    refine Finset.sum_congr rfl fun p _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => by ring
              _ = ∑ p : Fin 4, ∑ q : Fin 4,
                      (∑ m : Fin 4, J p u x₀ * (J q m x₀ * christoffel g gi m v k x₀)) *
                        christoffel h hi c p q (F x₀) := by
                    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                    rw [Finset.sum_mul]
        rw [hpart1]
        have hpart2 : ∑ p : Fin 4, ∑ q : Fin 4,
              J p u x₀ * (∑ m : Fin 4, J q m x₀ * christoffel g gi m v k x₀) *
                christoffel h hi c p q (F x₀) =
            (∑ p : Fin 4, ∑ q : Fin 4, J p u x₀ * H q v k x₀ * christoffel h hi c p q (F x₀)) +
            (∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)) := by
          simp_rw [hGamma0 _ v k, mul_add, add_mul, Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hpart2]
        simp_rw [mul_add, Finset.sum_add_distrib]
        ring
      -- Expand RHS of hp
      have hrhs : pderiv u (fun y => H c v k y + ∑ a : Fin 4, ∑ b : Fin 4,
            J a v y * J b k y * christoffel h hi c a b (F y)) x₀ =
          pderiv u (H c v k) x₀ +
          (∑ a : Fin 4, ∑ b : Fin 4, H a u v x₀ * J b k x₀ * christoffel h hi c a b (F x₀)) +
          (∑ a : Fin 4, ∑ b : Fin 4, J a v x₀ * H b u k x₀ * christoffel h hi c a b (F x₀)) +
          (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀)) := by
        have hH_diff : DifferentiableAt ℝ (H c v k) x₀ :=
          (contDiffAt_pderiv (hJ_smooth c k) (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiableAt (by simp)
        have hGhF : ∀ a b, DifferentiableAt ℝ (fun y => christoffel h hi c a b (F y)) x₀ :=
          fun a b => (hGh_diff c a b).comp x₀ hF_diff
        have hS_diff : DifferentiableAt ℝ (fun y => ∑ a : Fin 4, ∑ b : Fin 4,
            J a v y * J b k y * christoffel h hi c a b (F y)) x₀ :=
          DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
            ((hJ_diff a v).fun_mul (hJ_diff b k)).fun_mul (hGhF a b)
        rw [pderiv_add hH_diff hS_diff]
        rw [pderiv_sum Finset.univ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
          ((hJ_diff a v).fun_mul (hJ_diff b k)).fun_mul (hGhF a b))]
        have hinner : ∀ a : Fin 4, pderiv u (fun y => ∑ b : Fin 4,
              J a v y * J b k y * christoffel h hi c a b (F y)) x₀ =
            (∑ b : Fin 4, H a u v x₀ * J b k x₀ * christoffel h hi c a b (F x₀)) +
            (∑ b : Fin 4, J a v x₀ * H b u k x₀ * christoffel h hi c a b (F x₀)) +
            (∑ b : Fin 4, ∑ p : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀)) := by
          intro a
          rw [pderiv_sum Finset.univ (fun b _ =>
            ((hJ_diff a v).fun_mul (hJ_diff b k)).fun_mul (hGhF a b))]
          have hterm : ∀ b : Fin 4,
              pderiv u (fun y => J a v y * J b k y * christoffel h hi c a b (F y)) x₀ =
              (H a u v x₀ * J b k x₀ * christoffel h hi c a b (F x₀) +
               J a v x₀ * H b u k x₀ * christoffel h hi c a b (F x₀)) +
              ∑ p : Fin 4, J p u x₀ * J a v x₀ * J b k x₀ *
                pderiv p (christoffel h hi c a b) (F x₀) := by
            intro b
            rw [pderiv_mul ((hJ_diff a v).fun_mul (hJ_diff b k)) (hGhF a b)]
            rw [pderiv_mul (hJ_diff a v) (hJ_diff b k)]
            rw [pderiv_comp hF_diff (hGh_diff c a b)]
            simp only [H, J, Finset.mul_sum]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun p _ => by ring
          simp_rw [hterm, Finset.sum_add_distrib]
        simp_rw [hinner, Finset.sum_add_distrib]
        have hswap_p :
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ p : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀) =
            ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀) := by
          calc
            ∑ a, ∑ b, ∑ p, J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀)
                = ∑ a, ∑ p, ∑ b, J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ p, ∑ a, ∑ b, J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀) :=
                  Finset.sum_comm
        rw [hswap_p]
        ring
      rw [← hlhs, ← hrhs]
      exact hp
    -- Subtract hdiff_one j i from hdiff_one i j!
    have h1 := hdiff_one i j
    have h2 := hdiff_one j i
    have hH3 : pderiv i (H c j k) x₀ = pderiv j (H c i k) x₀ := by
      exact pderiv_comm ((hJ_smooth c k).of_le (by norm_num))
    have hHsym : ∀ a : Fin 4, H a i j x₀ = H a j i x₀ :=
      fun a => pderiv_comm ((hF_coord a).of_le (by norm_num))
    have hHcancel :
        ∑ a : Fin 4, ∑ b : Fin 4, H a i j x₀ * J b k x₀ * christoffel h hi c a b (F x₀) =
        ∑ a : Fin 4, ∑ b : Fin 4, H a j i x₀ * J b k x₀ * christoffel h hi c a b (F x₀) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hHsym a]
    have hQuad_swap :
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p j x₀ * J a i x₀ * J b k x₀ *
            christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) =
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ q : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ *
            christoffel h hi c a q (F x₀) * christoffel h hi q p b (F x₀) := by
      calc
        ∑ p, ∑ q, ∑ a, ∑ b, J p j x₀ * J a i x₀ * J b k x₀ *
            christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)
            = ∑ p, ∑ a, ∑ q, ∑ b, J p j x₀ * J a i x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ a, ∑ p, ∑ q, ∑ b, J p j x₀ * J a i x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) := Finset.sum_comm
        _ = ∑ p, ∑ a, ∑ b, ∑ q, J p i x₀ * J a j x₀ * J b k x₀ *
                christoffel h hi c a q (F x₀) * christoffel h hi q p b (F x₀) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => by ring
    have hQuad_reord :
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ *
            christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) =
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ q : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ *
            christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      calc
        ∑ q, ∑ a, ∑ b, J p i x₀ * J a j x₀ * J b k x₀ *
            christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)
            = ∑ a, ∑ q, ∑ b, J p i x₀ * J a j x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) := Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ q, J p i x₀ * J a j x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    have hD_swap :
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p j x₀ * J a i x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀) =
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ * pderiv a (christoffel h hi c p b) (F x₀) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    have hLHS_sub :
        (∑ r : Fin 4, J c r x₀ * (pderiv i (christoffel g gi r j k) x₀ +
            ∑ m : Fin 4, christoffel g gi r i m x₀ * christoffel g gi m j k x₀)) -
        (∑ r : Fin 4, J c r x₀ * (pderiv j (christoffel g gi r i k) x₀ +
            ∑ m : Fin 4, christoffel g gi r j m x₀ * christoffel g gi m i k x₀)) =
        ∑ r : Fin 4, J c r x₀ * riemCurv g gi r k i j x₀ := by
      unfold riemCurv
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [Finset.sum_sub_distrib]
      ring
    have hRHS_comb :
        (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            J p i x₀ * J a j x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀)) -
        (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            J p i x₀ * J a j x₀ * J b k x₀ * pderiv a (christoffel h hi c p b) (F x₀)) +
        ((∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ q : Fin 4,
            J p i x₀ * J a j x₀ * J b k x₀ *
              christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)) -
         (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ q : Fin 4,
            J p i x₀ * J a j x₀ * J b k x₀ *
              christoffel h hi c a q (F x₀) * christoffel h hi q p b (F x₀))) =
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀) := by
      unfold riemCurv
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      simp_rw [mul_add, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    linarith [h1, h2, hH3, hHcancel, hQuad_swap, hQuad_reord, hD_swap, hLHS_sub, hRHS_comb]
  -- Contract Riemann with K^i_c to obtain Ricci pullback!
  intro j k
  have hKJ0 := hKJ_ev.self_of_nhds
  have hJK0 := hJK_ev.self_of_nhds
  calc
    ricci g gi j k x₀
        = ∑ i : Fin 4, ∑ r : Fin 4, (if i = r then (1 : ℝ) else 0) * riemCurv g gi r k i j x₀ := by
          unfold ricci
          refine Finset.sum_congr rfl fun i _ => by simp
    _ = ∑ i : Fin 4, ∑ r : Fin 4, (∑ c : Fin 4, K i c x₀ * J c r x₀) * riemCurv g gi r k i j x₀ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
          rw [hKJ0 i r]
    _ = ∑ i : Fin 4, ∑ c : Fin 4, K i c x₀ * (∑ r : Fin 4, J c r x₀ * riemCurv g gi r k i j x₀) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ i : Fin 4, ∑ c : Fin 4, K i c x₀ *
          (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
          rw [hRiem c k i j]
    _ = ∑ c : Fin 4, ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (∑ i : Fin 4, J p i x₀ * K i c x₀) *
            (J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          calc
            ∑ i, ∑ c, ∑ p, ∑ a, ∑ b,
                K i c x₀ * (J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀))
                = ∑ c, ∑ i, ∑ p, ∑ a, ∑ b,
                    K i c x₀ * (J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) :=
                  Finset.sum_comm
            _ = ∑ c, ∑ p, ∑ i, ∑ a, ∑ b,
                    K i c x₀ * (J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
                  refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = ∑ c, ∑ p, ∑ a, ∑ i, ∑ b,
                    K i c x₀ * (J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
                  refine Finset.sum_congr rfl fun c _ =>
                    Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ c, ∑ p, ∑ a, ∑ b, ∑ i,
                    J p i x₀ * K i c x₀ * (J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
                  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
                    Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ c : Fin 4, ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (if p = c then (1 : ℝ) else 0) *
            (J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hJK0 p c]
    _ = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J a j x₀ * J b k x₀ * riemCurv h hi c b c a (F x₀) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp
    _ = ∑ a : Fin 4, ∑ b : Fin 4, J a j x₀ * J b k x₀ * ricci h hi a b (F x₀) := by
          unfold ricci
          simp_rw [Finset.mul_sum]
          calc
            ∑ c, ∑ a, ∑ b, J a j x₀ * J b k x₀ * riemCurv h hi c b c a (F x₀)
                = ∑ a, ∑ c, ∑ b, J a j x₀ * J b k x₀ * riemCurv h hi c b c a (F x₀) := Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ c, J a j x₀ * J b k x₀ * riemCurv h hi c b c a (F x₀) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-! ### Part 4: Orthographic chart at 1 in U2, explicit Ricci tensor at 0, and Jacobian rigidity -/


end RicPB
end


noncomputable section
open Set _root_.MeasureTheory Filter
open scoped Topology

namespace OAI.Analysis.ODE.SmoothFlow

/-- Fixed compact time interval used for a parameter-dependent integral equation. -/
abbrev TimeInterval := Icc (-1 : ℝ) 1

def timeClamp : C(ℝ, TimeInterval) :=
  ⟨projIcc (-1) 1 (by norm_num), continuous_projIcc⟩

@[simp] theorem timeClamp_of_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    timeClamp t = ⟨t,ht⟩ := projIcc_of_mem (by norm_num) ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Constant extension beyond the endpoints, as an actual continuous function. -/
def extendPath (γ : C(TimeInterval,E)) : C(ℝ,E) := γ.comp timeClamp

omit [NormedSpace ℝ E] [CompleteSpace E] in
@[simp] theorem extendPath_apply (γ : C(TimeInterval,E)) (t : TimeInterval) :
    extendPath γ (t : ℝ) = γ t := by
  simp [extendPath]

def primitive (γ : C(TimeInterval,E)) (t : ℝ) : E :=
  ∫ r in 0..t, extendPath γ r

theorem primitive_hasDerivAt (γ : C(TimeInterval,E)) (t : ℝ) :
    HasDerivAt (primitive γ) (extendPath γ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((extendPath γ).continuous.intervalIntegrable _ _)
    (extendPath γ).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    (extendPath γ).continuous.continuousAt

theorem continuous_primitive (γ : C(TimeInterval,E)) : Continuous (primitive γ) :=
  continuous_iff_continuousAt.mpr fun t => (primitive_hasDerivAt γ t).continuousAt

def volterraPath (γ : C(TimeInterval,E)) : C(TimeInterval,E) :=
  ⟨fun t => primitive γ t,(continuous_primitive γ).comp continuous_subtype_val⟩

theorem norm_volterraPath_apply_le (γ : C(TimeInterval,E)) (t : TimeInterval) :
    ‖volterraPath γ t‖ ≤ ‖γ‖ * |(t : ℝ)| := by
  simpa only [volterraPath,ContinuousMap.coe_mk,primitive,sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (t : ℝ)) (f := fun r => extendPath γ r)
      (fun r _ => γ.norm_coe_le_norm (timeClamp r)))

theorem norm_volterraPath_le (γ : C(TimeInterval,E)) : ‖volterraPath γ‖ ≤ ‖γ‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg γ)).mpr
  intro t
  exact (norm_volterraPath_apply_le γ t).trans (by
    calc
      ‖γ‖ * |(t : ℝ)| ≤ ‖γ‖ * 1 :=
        mul_le_mul_of_nonneg_left (abs_le.mpr t.property) (norm_nonneg γ)
      _ = ‖γ‖ := mul_one _)

def volterraLinear : C(TimeInterval,E) →ₗ[ℝ] C(TimeInterval,E) where
  toFun := volterraPath
  map_add' γ η := by
    ext t
    change (∫ r in 0..(t : ℝ), extendPath γ r + extendPath η r) =
      (∫ r in 0..(t : ℝ), extendPath γ r) + ∫ r in 0..(t : ℝ), extendPath η r
    exact intervalIntegral.integral_add
      ((extendPath γ).continuous.intervalIntegrable _ _)
      ((extendPath η).continuous.intervalIntegrable _ _)
  map_smul' c γ := by
    ext t
    change (∫ r in 0..(t : ℝ), c • extendPath γ r) =
      c • ∫ r in 0..(t : ℝ), extendPath γ r
    exact intervalIntegral.integral_smul c _

/-- The actual Volterra integral operator is bounded linear, with norm at most one. -/
def volterra : C(TimeInterval,E) →L[ℝ] C(TimeInterval,E) :=
  volterraLinear.mkContinuous 1 (by
    intro γ
    change ‖volterraPath γ‖ ≤ 1 * ‖γ‖
    simpa only [one_mul] using norm_volterraPath_le γ)

@[simp] theorem volterra_apply (γ : C(TimeInterval,E)) (t : TimeInterval) :
    volterra γ t = primitive γ t := rfl

theorem norm_volterra_le : ‖volterra (E := E)‖ ≤ 1 := by
  apply LinearMap.mkContinuous_norm_le
  norm_num

omit [CompleteSpace E] in
@[simp] theorem primitive_zero (γ : C(TimeInterval,E)) : primitive γ 0 = 0 := by
  simp [primitive]

@[simp] theorem volterra_zero (γ : C(TimeInterval,E)) :
    volterra γ ⟨0,by norm_num⟩ = 0 := primitive_zero γ

/-- Differentiating the integral equation recovers its actual integrand. -/
theorem volterra_hasDerivAt (γ : C(TimeInterval,E)) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (extendPath (volterra γ)) (γ ⟨t,ht.1.le,ht.2.le⟩) t := by
  have heq : extendPath (volterra γ) =ᶠ[𝓝 t] primitive γ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hs' : s ∈ Icc (-1 : ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
    simp [extendPath,timeClamp_of_mem hs',volterra_apply]
  have hd := primitive_hasDerivAt γ t
  have hval : extendPath γ t = γ ⟨t,ht.1.le,ht.2.le⟩ := by
    exact extendPath_apply γ ⟨t,ht.1.le,ht.2.le⟩
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq heq

end OAI.Analysis.ODE.SmoothFlow
end

theorem isInvertible_eventually_nhds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F}
    (hT : T.IsInvertible) : ∀ᶠ S in nhds T, S.IsInvertible := by
  obtain ⟨e, rfl⟩ := hT
  filter_upwards [ContinuousLinearEquiv.nhds e] with S hS
  exact hS

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/FixedPoint.lean#L17
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {γ η : C(TimeInterval,E)} {x : E} {τ : ℝ}

theorem fixedPoint_extend
    (hγ : γ = ContinuousMap.const TimeInterval x + τ • volterra η) (t : ℝ) :
    extendPath γ t = x + τ • extendPath (volterra η) t := by
  rw [hγ]
  rfl

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/FixedPoint.lean#L25
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {γ η : C(TimeInterval,E)} {x : E} {τ : ℝ}

theorem fixedPoint_hasDerivAt
    (hγ : γ = ContinuousMap.const TimeInterval x + τ • volterra η)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (extendPath γ) (τ • η ⟨t,ht.1.le,ht.2.le⟩) t := by
  have hd := (hasDerivAt_const t x).add ((volterra_hasDerivAt η ht).const_smul τ)
  have heq : (extendPath γ : ℝ → E) =
      fun s => x + τ • extendPath (volterra η) s := funext (fixedPoint_extend hγ)
  rw [heq]
  have heq' : ((fun _ : ℝ => x) + τ • (extendPath (volterra η) : ℝ → E)) =
      (fun s => x + τ • extendPath (volterra η) s) := by
    ext s
    rfl
  rw [heq',zero_add] at hd
  exact hd

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/FixedPoint.lean#L42
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {γ η : C(TimeInterval,E)} {x : E} {τ : ℝ}

theorem fixedPoint_rescaled_hasDerivAt
    (hγ : γ = ContinuousMap.const TimeInterval x + τ • volterra η)
    (hτ : τ ≠ 0) {t : ℝ} (ht : t / τ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s => extendPath γ (s / τ))
      (η ⟨t/τ,ht.1.le,ht.2.le⟩) t := by
  have hd := (fixedPoint_hasDerivAt hγ ht).scomp t ((hasDerivAt_id t).div_const τ)
  simpa only [Function.comp_def,id_eq,smul_smul,one_div,inv_mul_cancel₀ hτ,one_smul] using hd

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/FixedPoint.lean#L58
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {γ η : C(TimeInterval,E)} {x : E} {τ : ℝ}

theorem nonlinear_fixedPoint_rescaled_hasDerivAt
    (F : C(E,E))
    (hγ : γ = ContinuousMap.const TimeInterval x + τ • volterra (F.comp γ))
    (hτ : τ ≠ 0) {t : ℝ} (ht : t / τ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s => extendPath γ (s / τ))
      (F (extendPath γ (t/τ))) t := by
  have he : extendPath γ (t/τ) = γ ⟨t/τ,ht.1.le,ht.2.le⟩ :=
    extendPath_apply γ ⟨t/τ,ht.1.le,ht.2.le⟩
  rw [he]
  exact fixedPoint_rescaled_hasDerivAt hγ hτ ht



end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Superposition.lean#L19
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
universe u v
variable {K : Type v} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def superpose (f : E → F) (hf : Continuous f) (u : C(K, E)) : C(K, F) :=
  ⟨fun x => f (u x), hf.comp u.continuous⟩


end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/FixedPoint.lean#L11
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {γ η : C(TimeInterval,E)} {x : E} {τ : ℝ}

theorem fixedPoint_initial
    (hγ : γ = ContinuousMap.const TimeInterval x + τ • volterra η) :
    γ ⟨0,by norm_num⟩ = x := by
  rw [hγ]
  simp

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Comparison.lean#L14
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Metric
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem extendPath_mem_ball {γ : C(TimeInterval,E)} {x₀ : E} {R : ℝ}
    (hγ : dist γ (ContinuousMap.const TimeInterval x₀) < R) (s : ℝ) :
    extendPath γ s ∈ ball x₀ R := by
  exact (ContinuousMap.dist_apply_le_dist (timeClamp s)).trans_lt hγ

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Comparison.lean#L22
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Metric
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem fixedPoint_endpoint_eq_rescaled
    (f : E → E) (hf : Continuous f) {x x₀ : E} {R τ t : ℝ} {L : NNReal}
    (hL : LipschitzOnWith L f (closedBall x₀ R))
    (hτ : 0<τ) (ht : |t|<τ)
    (γ η : C(TimeInterval,E))
    (hγ : γ = ContinuousMap.const TimeInterval x + t • volterra (superpose f hf γ))
    (hη : η = ContinuousMap.const TimeInterval x + τ • volterra (superpose f hf η))
    (hγball : dist γ (ContinuousMap.const TimeInterval x₀)<R)
    (hηball : dist η (ContinuousMap.const TimeInterval x₀)<R) :
    γ ⟨1,by norm_num⟩ = extendPath η (t/τ) := by
  have hratio : |t/τ|<1 := by
    rw [abs_div, abs_of_pos hτ, div_lt_one hτ]
    exact ht
  have hinner {s : ℝ} (hs : s∈Ioo (-1:ℝ) 1) : (t/τ)*s∈Ioo (-1:ℝ) 1 := by
    apply abs_lt.mp
    rw [abs_mul]
    have hsn : |s|<1 := abs_lt.mpr hs
    nlinarith [abs_nonneg (t/τ), abs_nonneg s]
  have hscaled : ∀ s∈Ioo (-1:ℝ) 1,
      HasDerivAt (fun q => extendPath η ((t/τ)*q))
        (t • f (extendPath η ((t/τ)*s))) s := by
    intro s hs
    have hd := (fixedPoint_hasDerivAt hη (hinner hs)).scomp s
      ((hasDerivAt_id s).const_mul (t/τ))
    have hev : superpose f hf η ⟨(t/τ)*s, (hinner hs).1.le, (hinner hs).2.le⟩ =
        f (extendPath η ((t/τ)*s)) := by
      rw [show extendPath η ((t/τ)*s) = η ⟨(t/τ)*s, (hinner hs).1.le,
        (hinner hs).2.le⟩ from extendPath_apply η ⟨(t/τ)*s,(hinner hs).1.le,(hinner hs).2.le⟩]
      rfl
    simpa only [Function.comp_def, id_eq, mul_one, hev, smul_smul,
      div_mul_cancel₀ t (ne_of_gt hτ)] using hd
  have hprimary : ∀s∈Ioo (-1:ℝ) 1,
      HasDerivAt (extendPath γ) (t • f (extendPath γ s)) s := by
    intro s hs
    have hev : superpose f hf γ ⟨s,hs.1.le,hs.2.le⟩ = f (extendPath γ s) := by
      rw [show extendPath γ s = γ ⟨s,hs.1.le,hs.2.le⟩ from extendPath_apply γ ⟨s,hs.1.le,hs.2.le⟩]
      rfl
    simpa only [hev] using fixedPoint_hasDerivAt hγ hs
  have hlip : LipschitzOnWith (‖t‖₊*L) (fun y => t • f y) (closedBall x₀ R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [dist_smul₀, NNReal.coe_mul, coe_nnnorm]
    exact (mul_le_mul_of_nonneg_left (hL.dist_le_mul y hy z hz) (norm_nonneg t)).trans_eq
      (by ring)
  have heq := ODE_solution_unique_of_mem_Icc
    (v:=fun _ y => t • f y) (s:=fun _ => closedBall x₀ R)
    (fun _ _ => hlip) (show (0:ℝ)∈Ioo (-1:ℝ) 1 by norm_num)
    (extendPath γ).continuous.continuousOn hprimary
    (fun s _ => ball_subset_closedBall (extendPath_mem_ball hγball s))
    (((extendPath η).continuous.comp (continuous_const.mul continuous_id)).continuousOn)
    hscaled
    (fun s _ => ball_subset_closedBall (extendPath_mem_ball hηball ((t/τ)*s)))
    (show extendPath γ 0 = extendPath η ((t/τ)*0) by
      rw [mul_zero]
      exact (extendPath_apply γ ⟨0,by norm_num⟩).trans (fixedPoint_initial hγ) |>.trans
        ((extendPath_apply η ⟨0,by norm_num⟩).trans (fixedPoint_initial hη)).symm)
  have he := heq (show (1:ℝ)∈Icc (-1:ℝ) 1 by norm_num)
  change extendPath γ 1 = extendPath η ((t/τ)*1) at he
  rw [mul_one] at he
  exact (extendPath_apply γ ⟨1,by norm_num⟩).symm.trans he



end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Implicit.lean#L15
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

def pathResidual (f : E → E) (hf : Continuous f)
    (p : (E × ℝ) × C(TimeInterval,E)) : C(TimeInterval,E) :=
  p.2 - ContinuousMap.const TimeInterval p.1.1 -
    p.1.2 • volterra (superpose f hf p.2)

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Superposition.lean#L27
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
universe u v
variable {K : Type v} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def applyField (A : C(K, E →L[ℝ] F)) : C(K,E) →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous
    ({ toFun := fun u => ⟨fun x => A x (u x), A.continuous.clm_apply u.continuous⟩
       map_add' := by intro u v; ext x; exact map_add (A x) (u x) (v x)
       map_smul' := by intro c u; ext x; exact map_smul (A x) c (u x) } : C(K,E) →ₗ[ℝ] C(K,F))
    ‖A‖ (by
      intro u
      change ‖(⟨fun x => A x (u x), A.continuous.clm_apply u.continuous⟩ : C(K,F))‖ ≤ ‖A‖*‖u‖
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg u))).2
      intro x
      exact (A x).le_opNorm (u x) |>.trans
        (mul_le_mul (A.norm_coe_le_norm x) (u.norm_coe_le_norm x)
          (norm_nonneg _) (norm_nonneg _)))

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Superposition.lean#L49
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
universe u v
variable {K : Type v} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def applyFieldLinear : C(K,E →L[ℝ] F) →ₗ[ℝ] (C(K,E) →L[ℝ] C(K,F)) where
  toFun A := applyField A
  map_add' A B := by ext u x; rfl
  map_smul' c A := by ext u x; rfl

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Superposition.lean#L44
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
universe u v
variable {K : Type v} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_applyField_le (A : C(K,E →L[ℝ] F)) : ‖applyField A‖ ≤ ‖A‖ := by
  unfold applyField
  apply LinearMap.mkContinuous_norm_le
  exact norm_nonneg A

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Superposition.lean#L54
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
universe u v
variable {K : Type v} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_applyFieldLinear_le (A : C(K,E →L[ℝ] F)) :
    ‖applyFieldLinear A‖ ≤ 1*‖A‖ := by
  change ‖applyField A‖ ≤ 1*‖A‖
  simpa only [one_mul] using norm_applyField_le A

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Superposition.lean#L60
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
universe u v
variable {K : Type v} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def applyFieldCLM : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) :=
  { applyFieldLinear (K:=K) (E:=E) (F:=F) with
    cont := by
      have hb : LipschitzWith 1 (applyFieldLinear (K:=K) (E:=E) (F:=F)) := by
        apply LipschitzWith.of_dist_le_mul
        intro A B
        rw [dist_eq_norm, ← map_sub]
        have hab : dist A B = ‖A-B‖ := dist_eq_norm A B
        rw [hab]
        simpa only [NNReal.coe_one] using norm_applyFieldLinear_le (A-B)
      exact hb.continuous }

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/Normed/Function/Holder/Banach.lean#L10
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
open Set Filter
open scoped Topology BoundedContinuousFunction

abbrev DistinctPairs (X : Type*) := {p : X × X // p.1 ≠ p.2}



end OAI.Analysis.Normed.Function.Holder
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/Normed/Function/Holder/Banach.lean#L16
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
open Set Filter
open scoped Topology BoundedContinuousFunction
variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

def holderGraph (α : ℝ) : Submodule ℝ ((X →ᵇ F) × (DistinctPairs X →ᵇ F)) where
  carrier := {p | ∀ q : DistinctPairs X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  zero_mem' := by simp
  add_mem' := by
    intro p r hp hr q
    change (dist q.val.1 q.val.2) ^ α • (p.2 q + r.2 q) =
      (p.1 q.val.1 + r.1 q.val.1) - (p.1 q.val.2 + r.1 q.val.2)
    rw [smul_add, hp q, hr q]
    abel
  smul_mem' := by
    intro c p hp q
    change (dist q.val.1 q.val.2) ^ α • (c • p.2 q) =
      c • p.1 q.val.1 - c • p.1 q.val.2
    rw [smul_comm, hp q, smul_sub]

end OAI.Analysis.Normed.Function.Holder
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/Normed/Function/Holder/Banach.lean#L32
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
open Set Filter
open scoped Topology BoundedContinuousFunction
variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev HolderMap (α : ℝ) : Type _ := ↥(holderGraph X F α)



end OAI.Analysis.Normed.Function.Holder
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/Normed/Function/Holder/Banach.lean#L58
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
open Set Filter
open scoped Topology BoundedContinuousFunction
variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X F}
variable {α : ℝ}

def value (f : HolderMap X F α) : X →ᵇ F := f.val.1

end OAI.Analysis.Normed.Function.Holder.HolderMap
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/Normed/Function/Holder/Banach.lean#L66
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
open Set Filter
open scoped Topology BoundedContinuousFunction
variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X F}
variable {α : ℝ}

theorem norm_sub_le (f : HolderMap X F α) (x y : X) :
    ‖HolderMap.value f x - HolderMap.value f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  let q : DistinctPairs X := ⟨(x, y), hxy⟩
  have hq : (dist x y) ^ α • f.val.2 q = f.val.1 x - f.val.1 y := f.property q
  have hweight : 0 ≤ (dist x y) ^ α := Real.rpow_nonneg dist_nonneg _
  change ‖f.val.1 x - f.val.1 y‖ ≤ _
  rw [← hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight]
  have hbound : ‖f.val.2 q‖ ≤ ‖f‖ :=
    (f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_left hbound hweight).trans_eq (mul_comm _ _)



end OAI.Analysis.Normed.Function.Holder.HolderMap
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Superposition.lean#L78
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
universe u v
variable {K : Type v} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ E]

theorem superpose_quadratic_remainder (f : E → F) (hf : ContDiff ℝ ∞ f)
    (u : C(K,E)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : C(K,E), ‖h‖ < 1 →
      ‖superpose f hf.continuous (u+h) - superpose f hf.continuous u -
        applyField (superpose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) u) h‖
        ≤ C * ‖h‖ ^ 2 := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  obtain ⟨L,hL⟩ := hdf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:E) (‖u‖+2)) (isCompact_closedBall (0:E) (‖u‖+2))
  refine ⟨L, L.2, fun h hh => ?_⟩
  apply (ContinuousMap.norm_le _ (mul_nonneg L.2 (sq_nonneg _))).2
  intro x
  change ‖f (u x+h x)-f (u x)-fderiv ℝ f (u x) (h x)‖ ≤ _
  have hu : u x ∈ closedBall (0:E) (‖u‖+2) := by
    rw [mem_closedBall, dist_zero_right]
    linarith [u.norm_coe_le_norm x]
  have hsub : closedBall (u x) ‖h‖ ⊆ closedBall (0:E) (‖u‖+2) := by
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    have hb : ‖y‖ ≤ ‖y-u x‖ + ‖u x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y-u x) (u x)
    have hy' : ‖y-u x‖ ≤ ‖h‖ := by simpa only [mem_closedBall, dist_eq_norm] using hy
    linarith [u.norm_coe_le_norm x]
  have hb : ∀ y ∈ closedBall (u x) ‖h‖,
      ‖fderiv ℝ f y - fderiv ℝ f (u x)‖ ≤ (L:ℝ)*‖h‖ := by
    intro y hy
    exact (hL.norm_sub_le (hsub hy) hu).trans
      (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall, dist_eq_norm] using hy) L.2)
  have hm := (convex_closedBall (u x) ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => hf.differentiable (by simp) y) hb
    (mem_closedBall_self (norm_nonneg h))
    (show u x+h x ∈ closedBall (u x) ‖h‖ by
      simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using h.norm_coe_le_norm x)
  simp only [add_sub_cancel_left] at hm
  exact hm.trans (by
    calc
      (L:ℝ)*‖h‖*‖h x‖ ≤ (L:ℝ)*‖h‖*‖h‖ :=
        mul_le_mul_of_nonneg_left (h.norm_coe_le_norm x) (mul_nonneg L.2 (norm_nonneg h))
      _ = (L:ℝ)*‖h‖^2 := by ring)

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Superposition.lean#L118
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
universe u v
variable {K : Type v} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ E]

theorem hasFDerivAt_superpose (f : E → F) (hf : ContDiff ℝ ∞ f) (u : C(K,E)) :
    HasFDerivAt (superpose f hf.continuous)
      (applyField (superpose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) u)) u := by
  obtain ⟨C,hC,hrem⟩ := superpose_quadratic_remainder f hf u
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hd : 0 < min 1 (ε/(C+1)) := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0:C(K,E)) hd] with h hh
  have hh' : ‖h‖ < min 1 (ε/(C+1)) := by simpa only [mem_ball, dist_zero_right] using hh
  have hsmall : C*‖h‖ ≤ ε := by
    have hmul := (lt_div_iff₀ (show 0<C+1 by positivity)).mp (lt_min_iff.mp hh').2
    nlinarith [norm_nonneg h]
  exact (hrem h (lt_min_iff.mp hh').1).trans (by nlinarith [norm_nonneg h])

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Superposition.lean#L132
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
universe u v
variable {K : Type v} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ E]

theorem contDiff_superpose (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (superpose (K:=K) f hf.continuous) := by
  have hall : ∀ n : ℕ, ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → F) (hf : ContDiff ℝ ∞ f),
      ContDiff ℝ n (superpose (K:=K) f hf.continuous) := by
    intro n
    induction n with
    | zero =>
      intro F _ _ f hf
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        (fun u => (hasFDerivAt_superpose f hf u).continuousAt))
    | succ n ih =>
      intro F _ _ f hf
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun u => (hasFDerivAt_superpose f hf u).differentiableAt, by simp, ?_⟩
      have hdf := (contDiff_infty_iff_fderiv.mp hf).2
      have heq : fderiv ℝ (superpose (K:=K) f hf.continuous) =
          fun u => applyFieldCLM (superpose (fderiv ℝ f) hdf.continuous u) := by
        funext u
        exact (hasFDerivAt_superpose f hf u).fderiv
      rw [heq]
      exact applyFieldCLM.contDiff.comp (ih _ _ hdf)
  exact contDiff_infty.mpr (fun n => hall n F f hf)



end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Implicit.lean#L20
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem contDiff_pathResidual (f : E → E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pathResidual f hf.continuous) := by
  have hc : ContDiff ℝ ∞ (fun p : (E×ℝ)×C(TimeInterval,E) =>
      ContinuousMap.const TimeInterval p.1.1) :=
    (ContinuousLinearMap.const ℝ (M:=E) TimeInterval).contDiff.comp contDiff_fst.fst
  exact (contDiff_snd.sub hc).sub
    (contDiff_fst.snd.smul (volterra.contDiff.comp
      ((contDiff_superpose f hf).comp contDiff_snd)))


end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Implicit.lean#L30
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem pathResidual_zero_time (f : E → E) (hf : Continuous f) (x : E)
    (γ : C(TimeInterval,E)) :
    pathResidual f hf ((x,0),γ) = γ - ContinuousMap.const TimeInterval x := by
  simp only [pathResidual, zero_smul, sub_zero]

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Implicit.lean#L35
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem pathResidual_partial_zero (f : E → E) (hf : ContDiff ℝ ∞ f) (x : E)
    (γ : C(TimeInterval,E)) :
    (fderiv ℝ (pathResidual f hf.continuous) ((x,0),γ)).comp
      (ContinuousLinearMap.inr ℝ (E×ℝ) C(TimeInterval,E)) =
      ContinuousLinearMap.id ℝ C(TimeInterval,E) := by
  have hi : HasFDerivAt (fun η : C(TimeInterval,E) => ((x,0),η))
      (ContinuousLinearMap.inr ℝ (E×ℝ) C(TimeInterval,E)) γ := by
    convert! (hasFDerivAt_const (x,(0:ℝ)) γ).prodMk (hasFDerivAt_id γ) using 1
  have hd := ((contDiff_pathResidual f hf).differentiable (by simp) ((x,0),γ)).hasFDerivAt.comp γ hi
  have he : (fun η : C(TimeInterval,E) => pathResidual f hf.continuous ((x,0),η)) =
      fun η => η - ContinuousMap.const TimeInterval x := by
    funext η; exact pathResidual_zero_time f hf.continuous x η
  change HasFDerivAt (fun η => pathResidual f hf.continuous ((x,0),η)) _ γ at hd
  rw [he] at hd
  exact hd.unique ((hasFDerivAt_id γ).sub_const _)

end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/PDE/Schauder/Calculus/ImplicitFamily.lean#L14
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open Set Filter
open scoped Topology ContDiff
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem exists_smooth_implicit_family
    (Q : Z × X → Y) (z₀ : Z) (v₀ : X)
    (hQ : ContDiffAt ℝ ∞ Q (z₀,v₀)) (hzero : Q (z₀,v₀) = 0)
    (hder : ((fderiv ℝ Q (z₀,v₀)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    {N : Set (Z × X)} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ v : Z → X, ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, (z,v z) ∈ N ∧ Q (z,v z) = 0 := by
  let v := hQ.implicitFunction (by simp) hder
  have hv : ContDiffAt ℝ ∞ v z₀ := hQ.contDiffAt_implicitFunction (by simp) hder
  have hv0 : v z₀ = v₀ := hQ.implicitFunction_apply_self (by simp) hder
  have hp : Tendsto (fun z => (z,v z)) (𝓝 z₀) (𝓝 (z₀,v₀)) := by
    simpa only [hv0,id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hp hN,hQ.eventually_apply_implicitFunction (by simp) hder] with z hz he
  exact ⟨hz,he.trans hzero⟩



end OAI.Analysis.PDE.Schauder
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/PDE/Schauder/Calculus/ImplicitFamilyOpen.lean#L15
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open Set Filter
open scoped Topology ContDiff
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem contDiffAt_of_continuous_implicit_solution
    {Q : Z × X → Y} {v : Z → X} {z : Z}
    (hQ : ContDiffAt ℝ ∞ Q (z,v z)) (hv : ContinuousAt v z)
    (hder : ((fderiv ℝ Q (z,v z)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    (heq : ∀ᶠ t in 𝓝 z, Q (t,v t) = Q (z,v z)) :
    ContDiffAt ℝ ∞ v z := by
  have hp : Tendsto (fun t => (t,v t)) (𝓝 z) (𝓝 (z,v z)) :=
    continuousAt_id.tendsto.prodMk_nhds hv.tendsto
  have hi := hp.eventually (hQ.eventually_apply_eq_iff_implicitFunction (by simp) hder)
  apply (hQ.contDiffAt_implicitFunction (by simp) hder).congr_of_eventuallyEq
  filter_upwards [hi,heq] with t ht he
  exact ((ht).mp he).symm

end OAI.Analysis.PDE.Schauder
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/PDE/Schauder/Calculus/ImplicitFamilyOpen.lean#L30
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open Set Filter
open scoped Topology ContDiff
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem exists_smooth_implicit_family_open
    (Q : Z × X → Y) (z₀ : Z) (v₀ : X) {S : Set (Z × X)}
    (hS : IsOpen S) (hQ : ContDiffOn ℝ ∞ Q S) (hbase : (z₀,v₀) ∈ S)
    (hzero : Q (z₀,v₀) = 0)
    (hder : ((fderiv ℝ Q (z₀,v₀)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    {N : Set (Z × X)} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ (v : Z → X) (W : Set Z), IsOpen W ∧ z₀ ∈ W ∧
      ContDiffOn ℝ ∞ v W ∧ v z₀ = v₀ ∧
      ∀ z ∈ W, (z,v z) ∈ N ∧ Q (z,v z) = 0 := by
  have hQa := (hQ (z₀,v₀) hbase).contDiffAt (hS.mem_nhds hbase)
  obtain ⟨v,hv,hv0,he⟩ := exists_smooth_implicit_family Q z₀ v₀ hQa hzero hder hN
  have hp : Tendsto (fun z => (z,v z)) (𝓝 z₀) (𝓝 (z₀,v₀)) := by
    simpa only [hv0,id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  have hd : ContinuousAt (fun p : Z × X =>
      (fderiv ℝ Q p).comp (ContinuousLinearMap.inr ℝ Z X)) (z₀,v₀) :=
    ((hQa.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const
  have hdi := hp.eventually (hd.tendsto.eventually (isInvertible_eventually_nhds hder))
  have hvc : ∀ᶠ z in 𝓝 z₀, ContinuousAt v z :=
    ((hv.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun z hz => hz.continuousAt)
  have hall := ((he.and (hp.eventually (hS.eventually_mem hbase))).and hdi).and hvc
  obtain ⟨W,hWsub,hW,hW0⟩ := mem_nhds_iff.mp hall
  refine ⟨v,W,hW,hW0,?_,hv0,fun z hz => (hWsub hz).1.1.1⟩
  intro z hz
  have hh := hWsub hz
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_of_continuous_implicit_solution
    ((hQ (z,v z) hh.1.1.2).contDiffAt (hS.mem_nhds hh.1.1.2)) hh.2 hh.1.2
  filter_upwards [hW.eventually_mem hz] with t ht
  exact (hWsub ht).1.1.1.2.trans hh.1.1.1.2.symm



end OAI.Analysis.PDE.Schauder
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Implicit.lean#L53
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem exists_smooth_path_family (f : E → E) (hf : ContDiff ℝ ∞ f)
    (x₀ : E) {R : ℝ} (hR : 0<R) :
    ∃ (γ : E×ℝ → C(TimeInterval,E)) (W : Set (E×ℝ)),
      IsOpen W ∧ (x₀,0)∈W ∧ ContDiffOn ℝ ∞ γ W ∧
      γ (x₀,0) = ContinuousMap.const TimeInterval x₀ ∧
      ∀ z∈W, dist (γ z) (ContinuousMap.const TimeInterval x₀) < R ∧
        γ z = ContinuousMap.const TimeInterval z.1 +
          z.2 • volterra (superpose f hf.continuous (γ z)) := by
  let c := ContinuousMap.const TimeInterval x₀
  have hi : ((fderiv ℝ (pathResidual f hf.continuous) ((x₀,0),c)).comp
      (ContinuousLinearMap.inr ℝ (E×ℝ) C(TimeInterval,E))).IsInvertible := by
    rw [pathResidual_partial_zero f hf]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hN : {p : (E×ℝ)×C(TimeInterval,E) | dist p.2 c < R} ∈ 𝓝 ((x₀,0),c) := by
    exact (isOpen_lt (continuous_snd.dist continuous_const) continuous_const).mem_nhds
      (by simpa only [Set.mem_ofPred_eq,dist_self] using hR)
  obtain ⟨γ,W,hW,hW₀,hγ,hγ₀,hsol⟩ :=
    OAI.Analysis.PDE.Schauder.exists_smooth_implicit_family_open (pathResidual f hf.continuous)
      (x₀,(0:ℝ)) c isOpen_univ (contDiff_pathResidual f hf).contDiffOn
      (mem_univ _) (by simp [pathResidual,c]) hi hN
  refine ⟨γ,W,hW,hW₀,hγ,hγ₀,?_⟩
  intro z hz
  refine ⟨(hsol z hz).1,?_⟩
  have he := (hsol z hz).2
  change γ z - ContinuousMap.const TimeInterval z.1 -
    z.2 • volterra (superpose f hf.continuous (γ z)) = 0 at he
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp he)).trans (add_comm _ _)



end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Flow.lean#L15
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Filter Metric
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem exists_smooth_local_flow_global (f : E → E) (hf : ContDiff ℝ ∞ f)
    (x₀ : E) {R : ℝ} (hR : 0<R) :
    ∃ (ε : ℝ), 0<ε ∧ ∃ (V : Set E) (Φ : E×ℝ → E),
      IsOpen V ∧ x₀∈V ∧ V⊆ball x₀ R ∧
      ContDiffOn ℝ ∞ Φ (V×ˢIoo (-ε) ε) ∧
      (∀x∈V, Φ (x,0)=x) ∧
      MapsTo Φ (V×ˢIoo (-ε) ε) (ball x₀ R) ∧
      ∀x∈V, ∀t∈Ioo (-ε) ε,
        HasDerivAt (fun s => Φ (x,s)) (f (Φ (x,t))) t := by
  obtain ⟨γ,W,hW,hW₀,hγ,hγ₀,hsol⟩ := exists_smooth_path_family f hf x₀ hR
  obtain ⟨δ,hδ,hδW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hW₀)
  let ε := δ/2
  have hε : 0<ε := half_pos hδ
  have hεδ : ε<δ := half_lt_self hδ
  let V := ball x₀ ε
  let Φ : E×ℝ → E := fun p => γ p ⟨1,by norm_num⟩
  have hpW : ∀x∈V, ∀t:ℝ, |t|≤ε → (x,t)∈W := by
    intro x hx t ht
    apply hδW
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨lt_trans hx hεδ, lt_of_le_of_lt ht hεδ⟩
  have hinitial : ∀x∈V, Φ (x,0)=x := by
    intro x hx
    have he := (hsol (x,0) (hpW x hx 0 (by simpa using hε.le))).2
    simp only [zero_smul,add_zero] at he
    change γ (x,0) ⟨1,by norm_num⟩=x
    rw [he]
    rfl
  have hmaps : MapsTo Φ (V×ˢIoo (-ε) ε) (ball x₀ R) := by
    intro p hp
    have hb := (hsol p (hpW p.1 hp.1 p.2 (abs_lt.mpr hp.2).le)).1
    exact (ContinuousMap.dist_apply_le_dist (⟨1,by norm_num⟩:TimeInterval)).trans_lt hb
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall x₀ R) (isCompact_closedBall x₀ R)
  have hcomparison : ∀x∈V, ∀t∈Ioo (-ε) ε,
      Φ (x,t) = extendPath (γ (x,ε)) (t/ε) := by
    intro x hx t ht
    have hxε := hpW x hx ε (by rw [abs_of_pos hε])
    have hxt := hpW x hx t (abs_lt.mpr ht).le
    exact fixedPoint_endpoint_eq_rescaled f hf.continuous hL hε (abs_lt.mpr ht)
      (γ (x,t)) (γ (x,ε)) (hsol _ hxt).2 (hsol _ hxε).2
      (hsol _ hxt).1 (hsol _ hxε).1
  refine ⟨ε,hε,V,Φ,isOpen_ball,mem_ball_self hε,?_,?_,hinitial,hmaps,?_⟩
  · intro x hx
    have h := hmaps (show (x,(0:ℝ))∈V×ˢIoo (-ε) ε by exact ⟨hx,by constructor <;> linarith⟩)
    rwa [hinitial x hx] at h
  · exact (ContinuousMap.evalCLM ℝ (M:=E) (⟨1,by norm_num⟩:TimeInterval)).contDiff.comp_contDiffOn
      (hγ.mono (show V×ˢIoo (-ε) ε ⊆ W from
        fun p hp => hpW p.1 hp.1 p.2 (abs_lt.mpr hp.2).le))
  · intro x hx t ht
    have hratio : t/ε∈Ioo (-1:ℝ) 1 := by
      apply abs_lt.mp
      rw [abs_div,abs_of_pos hε,div_lt_one hε]
      exact abs_lt.mpr ht
    have hxε := hpW x hx ε (by rw [abs_of_pos hε])
    have hd := nonlinear_fixedPoint_rescaled_hasDerivAt ⟨f,hf.continuous⟩
      (hsol (x,ε) hxε).2 (ne_of_gt hε) hratio
    change HasDerivAt (fun s => extendPath (γ (x,ε)) (s/ε))
      (f (extendPath (γ (x,ε)) (t/ε))) t at hd
    rw [←hcomparison x hx t ht] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hcomparison x hx s hs



end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Cutoff.lean#L14
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set Metric Filter
open scoped Topology ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_global_smooth_agree {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U ∧
      ∃ f₀ : E → F, ContDiff ℝ ∞ f₀ ∧ HasCompactSupport f₀ ∧
        EqOn f₀ f (closedBall x r) := by
  obtain ⟨d,hd,hdU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let β : ContDiffBump x :=
    { rIn := d/4
      rOut := d/2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hsupport : tsupport (β : E → ℝ) ⊆ U := by
    rw [β.tsupport_eq]
    intro y hy
    apply hdU
    exact (mem_closedBall.mp hy).trans_lt (by dsimp [β]; linarith)
  have hball : closedBall x (d/4) ⊆ U := by
    intro y hy
    apply hdU
    exact (mem_closedBall.mp hy).trans_lt (by linarith)
  refine ⟨d/4,by positivity,hball,(fun y => β y • f y),?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ U
    · exact β.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy))
    · have hnot : y ∉ tsupport (β : E → ℝ) := fun h => hy (hsupport h)
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (β : E → ℝ)).isOpen_compl.mem_nhds hnot] with z hz
      simp only [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  · exact β.hasCompactSupport.smul_right
  · intro y hy
    change β y • f y = f y
    rw [β.one_of_mem_closedBall hy,one_smul]



end OAI.Analysis.ODE.SmoothFlow
end

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/ODE/SmoothFlow/Local.lean#L16
noncomputable section
namespace OAI.Analysis.ODE.SmoothFlow
open Set
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem exists_smooth_local_flow {U : Set E} (hU : IsOpen U)
    (f : E → E) (hf : ContDiffOn ℝ ∞ f U) {x₀ : E} (hx₀ : x₀∈U) :
    ∃ (ε : ℝ), 0<ε ∧ ∃ (V : Set E) (Φ : E×ℝ → E),
      IsOpen V ∧ x₀∈V ∧ V⊆U ∧
      ContDiffOn ℝ ∞ Φ (V×ˢIoo (-ε) ε) ∧
      (∀x∈V, Φ (x,0)=x) ∧ MapsTo Φ (V×ˢIoo (-ε) ε) U ∧
      ∀x∈V, ∀t∈Ioo (-ε) ε,
        HasDerivAt (fun s => Φ (x,s)) (f (Φ (x,t))) t := by
  obtain ⟨r,hr,hrU,f₀,hf₀,hsupp,heq⟩ := exists_global_smooth_agree hU hf hx₀
  obtain ⟨ε,hε,V,Φ,hV,hV₀,hVr,hΦ,hinitial,hmaps,hode⟩ :=
    exists_smooth_local_flow_global f₀ hf₀ x₀ hr
  refine ⟨ε,hε,V,Φ,hV,hV₀,fun x hx => hrU (Metric.ball_subset_closedBall (hVr hx)),
    hΦ,hinitial,fun p hp => hrU (Metric.ball_subset_closedBall (hmaps hp)),?_⟩
  intro x hx t ht
  have he : f₀ (Φ (x,t)) = f (Φ (x,t)) :=
    heq (Metric.ball_subset_closedBall (hmaps ⟨hx,ht⟩))
  rw [←he]
  exact hode x hx t ht



end OAI.Analysis.ODE.SmoothFlow
end


namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

/-- `(s, v, x, y)` -/
abbrev Pt := Fin 4 → ℝ

/-- `e k s = s⁻ᵏ exp (-1/s)` for `s > 0`, and `0` for `s ≤ 0`. -/
def e (k : ℕ) (s : ℝ) : ℝ := s⁻¹ ^ k * expNegInvGlue s

theorem e_smooth (k : ℕ) : ContDiff ℝ ∞ (e k) := by
  have h := expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) (Polynomial.X ^ k)
  have he : e k = fun x => (Polynomial.X ^ k : Polynomial ℝ).eval x⁻¹ * expNegInvGlue x := by
    funext x; simp [e]
  rw [he]; exact h

theorem e_nonpos (k : ℕ) {s : ℝ} (hs : s ≤ 0) : e k s = 0 := by
  simp [e, expNegInvGlue.zero_of_nonpos hs]

theorem e_zero_pos {s : ℝ} (hs : 0 < s) : 0 < e 0 s := by
  simpa [e] using expNegInvGlue.pos_of_pos hs

/-- `(exp x - 1) / x` -/
def phi1 : ℝ → ℝ := dslope Real.exp 0
/-- `(exp x - 1 - x) / x ^ 2` -/
def phi2 : ℝ → ℝ := dslope phi1 0

theorem dslope_smooth {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x) : ∀ x, AnalyticAt ℝ (dslope f 0) x := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨p, hp⟩ := hf 0
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have h1 : AnalyticAt ℝ (fun y => (y - 0)⁻¹ * (f y - f 0)) x :=
      ((analyticAt_id.sub analyticAt_const).inv (by simpa using hx)).mul
        ((hf x).sub analyticAt_const)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [dslope_of_ne _ hy, slope_def_field]
    ring

theorem phi1_analytic : ∀ x, AnalyticAt ℝ phi1 x := dslope_smooth fun _ => analyticAt_rexp
theorem phi1_smooth : ContDiff ℝ ∞ phi1 :=
  contDiff_iff_contDiffAt.2 fun x => (phi1_analytic x).contDiffAt
theorem phi2_smooth : ContDiff ℝ ∞ phi2 :=
  contDiff_iff_contDiffAt.2 fun x => (dslope_smooth phi1_analytic x).contDiffAt

theorem phi1_mul (x : ℝ) : x * phi1 x = Real.exp x - 1 := by
  simpa [phi1] using sub_smul_dslope Real.exp 0 x
theorem phi1_zero : phi1 0 = 1 := by simp [phi1]
theorem phi2_mul (x : ℝ) : x * phi2 x = phi1 x - 1 := by
  simpa [phi2, phi1_zero] using sub_smul_dslope phi1 0 x

/-- `ρ²` -/
def R (u : Pt) : ℝ := u 2 ^ 2 + u 3 ^ 2
def w (u : Pt) : ℝ := e 4 (u 0) * R u / 4
def D (u : Pt) : ℝ := 1 + e 2 (u 0) * R u
/-- `q = (Q - 1) / ρ²` times `κʲ`, where `κ = s⁻²/2 - s⁻¹`; only `j = 0, 1, 2` are used. -/
def q0 (u : Pt) : ℝ := (e 4 (u 0) * phi1 (w u) / 4 - e 2 (u 0)) / D u
def q1 (u : Pt) : ℝ :=
  ((e 6 (u 0) / 2 - e 5 (u 0)) * phi1 (w u) / 4 - (e 4 (u 0) / 2 - e 3 (u 0))) / D u
def q2 (u : Pt) : ℝ :=
  ((e 8 (u 0) / 4 - e 7 (u 0) + e 6 (u 0)) * phi1 (w u) / 4 -
    (e 6 (u 0) / 4 - e 5 (u 0) + e 4 (u 0))) / D u
/-- `E κ` -/
def k1 (u : Pt) : ℝ := e 2 (u 0) / 2 - e 1 (u 0)
/-- `E κ²` -/
def k2 (u : Pt) : ℝ := e 4 (u 0) / 4 - e 3 (u 0) + e 2 (u 0)
/-- `E κ'` -/
def d1 (u : Pt) : ℝ := e 2 (u 0) - e 3 (u 0)
/-- `E κ κ'` -/
def d2 (u : Pt) : ℝ := (e 4 (u 0) / 2 - e 3 (u 0)) - (e 5 (u 0) / 2 - e 4 (u 0))
/-- `E κ' ²` -/
def d3 (u : Pt) : ℝ := e 4 (u 0) - 2 * e 5 (u 0) + e 6 (u 0)

def gss (u : Pt) : ℝ := R u ^ 2 * (d3 u / 4 + q2 u - e 8 (u 0) * phi2 (w u) / 16)
def gsv (u : Pt) : ℝ := 1 - d1 u * R u / 2
/-- coefficient of `xᵢ` in `g_{s i}` -/
def gsx (u : Pt) : ℝ := R u * (q1 u + d2 u / 2)
/-- coefficient of `xᵢ xⱼ` in `g_{ij} - δ_{ij}` -/
def gxx (u : Pt) : ℝ := q0 u + k2 u

/-- The glued Einstein–Rosen wave. -/
def gm (u : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![gss u, gsv u, gsx u * u 2, gsx u * u 3;
     gsv u, e 0 (u 0), -k1 u * u 2, -k1 u * u 3;
     gsx u * u 2, -k1 u * u 2, 1 + gxx u * u 2 * u 2, gxx u * u 2 * u 3;
     gsx u * u 3, -k1 u * u 3, gxx u * u 2 * u 3, 1 + gxx u * u 3 * u 3]

def mink : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem D_pos (u : Pt) : 0 < D u := by
  have h : 0 ≤ e 2 (u 0) := mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
  unfold D R; positivity

theorem gm_nonpos {u : Pt} (hu : u 0 ≤ 0) : gm u = mink := by
  simp [gm, mink, gss, gsv, gsx, gxx, q0, q1, q2, k1, k2, d1, d2, d3, e_nonpos _ hu]

theorem gm_smooth (i j : Fin 4) : ContDiff ℝ ∞ (fun u => gm u i j) := by
  have hu : ∀ i : Fin 4, ContDiff ℝ ∞ (fun u : Pt => u i) := fun i => contDiff_apply ℝ ℝ i
  have he : ∀ k, ContDiff ℝ ∞ (fun u : Pt => e k (u 0)) := fun k => (e_smooth k).comp (hu 0)
  have hR : ContDiff ℝ ∞ R := ((hu 2).pow 2).add ((hu 3).pow 2)
  have hw : ContDiff ℝ ∞ w := ((he 4).mul hR).div_const 4
  have hD : ContDiff ℝ ∞ D := contDiff_const.add ((he 2).mul hR)
  have h1 : ContDiff ℝ ∞ (fun u => phi1 (w u)) := phi1_smooth.comp hw
  have h2 : ContDiff ℝ ∞ (fun u => phi2 (w u)) := phi2_smooth.comp hw
  have hD0 : ∀ u, D u ≠ 0 := fun u => (D_pos u).ne'
  have hq0 : ContDiff ℝ ∞ q0 := by unfold q0; fun_prop (disch := assumption)
  have hq1 : ContDiff ℝ ∞ q1 := by unfold q1; fun_prop (disch := assumption)
  have hq2 : ContDiff ℝ ∞ q2 := by unfold q2; fun_prop (disch := assumption)
  have hk1 : ContDiff ℝ ∞ k1 := by unfold k1; fun_prop
  have hk2 : ContDiff ℝ ∞ k2 := by unfold k2; fun_prop
  have hd1 : ContDiff ℝ ∞ d1 := by unfold d1; fun_prop
  have hd2 : ContDiff ℝ ∞ d2 := by unfold d2; fun_prop
  have hd3 : ContDiff ℝ ∞ d3 := by unfold d3; fun_prop
  have hss : ContDiff ℝ ∞ gss := by unfold gss; fun_prop
  have hsv : ContDiff ℝ ∞ gsv := by unfold gsv; fun_prop
  have hsx : ContDiff ℝ ∞ gsx := by unfold gsx; fun_prop
  have hxx : ContDiff ℝ ∞ gxx := by unfold gxx; fun_prop
  fin_cases i <;> fin_cases j <;> simp [gm] <;> fun_prop

/-- the time function `s - v` -/
def tau (z : Pt) : ℝ := z 0 - z 1
def tip : Pt := ![1, -1, 0, 0]
/-- small flat diamond -/
def Om (δ : ℝ) : Set Pt := {z | ‖z + δ • tip‖ < 2 * tau (z + δ • tip) ∧ ‖δ • tip - z‖ < 2 * tau (δ • tip - z)}

theorem Om_open (δ : ℝ) : IsOpen (Om δ) := by
  have ht : Continuous tau := by unfold tau; fun_prop
  have h1 : Continuous fun z : Pt => ‖z + δ • tip‖ := by fun_prop
  have h2 : Continuous fun z : Pt => ‖δ • tip - z‖ := by fun_prop
  have h3 : Continuous fun z : Pt => 2 * tau (z + δ • tip) :=
    continuous_const.mul (ht.comp (continuous_id.add continuous_const))
  have h4 : Continuous fun z : Pt => 2 * tau (δ • tip - z) :=
    continuous_const.mul (ht.comp (continuous_const.sub continuous_id))
  exact (isOpen_lt h1 h3).inter (isOpen_lt h2 h4)

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

/-- an injective linear frame gives index one -/
theorem index_of_frame {g : Matrix (Fin 4) (Fin 4) ℝ} (B : Pt →ₗ[ℝ] Pt)
    (hB : ∀ v, B v = 0 → v = 0)
    (h : ∀ v w, ∑ i, ∑ j, g i j * v i * w j =
      -(B v 0) * B w 0 + B v 1 * B w 1 + B v 2 * B w 2 + B v 3 * B w 3) : IndexOne 3 g := by
  refine ⟨LinearEquiv.ofInjectiveEndo B ((injective_iff_map_eq_zero B).2 hB), fun v w => ?_⟩
  rw [h v w]
  simp [Fin.sum_univ_succ, add_assoc]

/-- the frame: `(a ds, b (dv + m ds - k x·dX), Θ + c x (x·Θ))`, `Θ = dX + k x ds` -/
def frameL (a b m k c x y : ℝ) : Pt →ₗ[ℝ] Pt where
  toFun v := ![a * v 0, b * (v 1 + m * v 0 - k * (x * v 2 + y * v 3)),
    (v 2 + k * x * v 0) + c * x * (x * (v 2 + k * x * v 0) + y * (v 3 + k * y * v 0)),
    (v 3 + k * y * v 0) + c * y * (x * (v 2 + k * x * v 0) + y * (v 3 + k * y * v 0))]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

theorem frameL_inj {a b m k c x y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : 1 + c * (x ^ 2 + y ^ 2) ≠ 0)
    (v : Pt) (h : frameL a b m k c x y v = 0) : v = 0 := by
  have h0 : a * v 0 = 0 := congrFun h 0
  have h1 : b * (v 1 + m * v 0 - k * (x * v 2 + y * v 3)) = 0 := congrFun h 1
  have h2 : (v 2 + k * x * v 0) + c * x * (x * (v 2 + k * x * v 0) + y * (v 3 + k * y * v 0)) = 0 :=
    congrFun h 2
  have h3 : (v 3 + k * y * v 0) + c * y * (x * (v 2 + k * x * v 0) + y * (v 3 + k * y * v 0)) = 0 :=
    congrFun h 3
  have e0 : v 0 = 0 := (mul_eq_zero.1 h0).resolve_left ha
  rw [e0] at h1 h2 h3
  have e4 : x * v 2 + y * v 3 = 0 := by
    have : (1 + c * (x ^ 2 + y ^ 2)) * (x * v 2 + y * v 3) = 0 := by
      linear_combination x * h2 + y * h3
    exact (mul_eq_zero.1 this).resolve_left hc
  have e2 : v 2 = 0 := by linear_combination h2 - c * x * e4
  have e3 : v 3 = 0 := by linear_combination h3 - c * y * e4
  have e1 : v 1 = 0 := by
    have := (mul_eq_zero.1 h1).resolve_left hb
    rw [e2, e3] at this; linarith
  funext i; fin_cases i <;> assumption

/-- algebraic core: the smooth form equals the frame form -/
theorem index_pos {u : Pt} (hs : 0 < u 0) : IndexOne 3 (gm u) := by
  obtain ⟨E, hE⟩ : ∃ E, E = expNegInvGlue (u 0) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (u 0)⁻¹ := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ expNegInvGlue.pos_of_pos hs
  have he : ∀ k, e k (u 0) = σ ^ k * E := fun k => by rw [e, hE, hσ]
  obtain ⟨x, hx⟩ : ∃ x, x = u 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = u 3 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = phi2 (w u) := ⟨_, rfl⟩
  have hR : R u = x ^ 2 + y ^ 2 := by rw [R, hx, hy]
  have hw : w u = σ ^ 4 * E * (x ^ 2 + y ^ 2) / 4 := by rw [w, he, hR]
  have hD : D u = 1 + σ ^ 2 * E * (x ^ 2 + y ^ 2) := by rw [D, he, hR]
  have hD0 : 0 < 1 + σ ^ 2 * E * (x ^ 2 + y ^ 2) := hD ▸ D_pos u
  have h1 : phi1 (w u) = 1 + w u * p := by rw [hp, phi2_mul]; ring
  have hG : 0 < 1 + w u + w u ^ 2 * p := by
    have : 1 + w u + w u ^ 2 * p = Real.exp (w u) := by
      linear_combination phi1_mul (w u) - w u * h1
    rw [this]; exact Real.exp_pos _
  rw [hw] at h1 hG
  set G : ℝ := 1 + σ ^ 4 * E * (x ^ 2 + y ^ 2) / 4 + (σ ^ 4 * E * (x ^ 2 + y ^ 2) / 4) ^ 2 * p with hGd
  -- `1 + q ρ² = G / D`
  have hq : q0 u = (σ ^ 4 * E * (1 + σ ^ 4 * E * (x ^ 2 + y ^ 2) / 4 * p) / 4 - σ ^ 2 * E) /
      (1 + σ ^ 2 * E * (x ^ 2 + y ^ 2)) := by rw [q0, hD, hw, h1, he, he]
  have hqQ : 1 + q0 u * (x ^ 2 + y ^ 2) = G / (1 + σ ^ 2 * E * (x ^ 2 + y ^ 2)) := by
    rw [hq, hGd]; field_simp; ring
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 + q0 u * (x ^ 2 + y ^ 2)) := ⟨_, rfl⟩
  have hQ0 : 0 < 1 + q0 u * (x ^ 2 + y ^ 2) := by rw [hqQ]; positivity
  have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 hQ0
  have hr2 : r ^ 2 = 1 + q0 u * (x ^ 2 + y ^ 2) := by rw [hr, Real.sq_sqrt hQ0.le]
  obtain ⟨a, ha⟩ : ∃ a, a = √(G / E) := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = G / E := by rw [ha, Real.sq_sqrt (by positivity)]
  obtain ⟨b, hb⟩ : ∃ b, b = √E := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ Real.sqrt_pos.2 hE0
  have hb2 : b ^ 2 = E := by rw [hb, Real.sq_sqrt hE0.le]
  obtain ⟨c, hc⟩ : ∃ c, c = q0 u / (r + 1) := ⟨_, rfl⟩
  have hc1 : 1 + c * (x ^ 2 + y ^ 2) = r := by
    rw [hc]; field_simp; linear_combination -hr2
  have hc2 : 2 * c + c ^ 2 * (x ^ 2 + y ^ 2) = q0 u := by
    have : c * (r + 1) = q0 u := by rw [hc]; field_simp
    linear_combination c * hc1 + this
  refine index_of_frame (frameL a b (1 / E - (σ ^ 2 - σ ^ 3) * (x ^ 2 + y ^ 2) / 2)
    (σ ^ 2 / 2 - σ) c x y)
    (frameL_inj ha0.ne' hb0.ne' (by rw [hc1]; exact hr0.ne')) fun v z => ?_
  have key : ∑ i, ∑ j, gm u i j * v i * z j = -(G / E) * v 0 * z 0 +
      E * (v 1 + (1 / E - (σ ^ 2 - σ ^ 3) * (x ^ 2 + y ^ 2) / 2) * v 0 -
        (σ ^ 2 / 2 - σ) * (x * v 2 + y * v 3)) *
        (z 1 + (1 / E - (σ ^ 2 - σ ^ 3) * (x ^ 2 + y ^ 2) / 2) * z 0 -
        (σ ^ 2 / 2 - σ) * (x * z 2 + y * z 3)) +
      (v 2 + (σ ^ 2 / 2 - σ) * x * v 0) * (z 2 + (σ ^ 2 / 2 - σ) * x * z 0) +
      (v 3 + (σ ^ 2 / 2 - σ) * y * v 0) * (z 3 + (σ ^ 2 / 2 - σ) * y * z 0) +
      q0 u * (x * (v 2 + (σ ^ 2 / 2 - σ) * x * v 0) + y * (v 3 + (σ ^ 2 / 2 - σ) * y * v 0)) *
        (x * (z 2 + (σ ^ 2 / 2 - σ) * x * z 0) + y * (z 3 + (σ ^ 2 / 2 - σ) * y * z 0)) := by
    have hq1 : q1 u = (σ ^ 2 / 2 - σ) * q0 u := by
      rw [q1, q0]; simp only [he]; ring
    have hq2 : q2 u = (σ ^ 2 / 2 - σ) ^ 2 * q0 u := by
      rw [q2, q0]; simp only [he]; ring
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, gm, gss, gsv, gsx, gxx, k1, k2, d1, d2, d3,
      hq1, hq2, he, hR, ← hx, ← hy, ← hp, hGd]
    generalize q0 u = q
    simp
    field_simp
    ring
  rw [key]
  simp only [frameL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val]
  linear_combination (v 0 * z 0) * ha2 - (v 1 + (1 / E - (σ ^ 2 - σ ^ 3) * (x ^ 2 + y ^ 2) / 2) * v 0 -
        (σ ^ 2 / 2 - σ) * (x * v 2 + y * v 3)) *
        (z 1 + (1 / E - (σ ^ 2 - σ ^ 3) * (x ^ 2 + y ^ 2) / 2) * z 0 -
        (σ ^ 2 / 2 - σ) * (x * z 2 + y * z 3)) * hb2 -
      (x * (v 2 + (σ ^ 2 / 2 - σ) * x * v 0) + y * (v 3 + (σ ^ 2 / 2 - σ) * y * v 0)) *
        (x * (z 2 + (σ ^ 2 / 2 - σ) * x * z 0) + y * (z 3 + (σ ^ 2 / 2 - σ) * y * z 0)) * hc2

theorem index_nonpos {u : Pt} (hs : u 0 ≤ 0) : IndexOne 3 (gm u) := by
  have h2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : (√2 / 2 : ℝ) ≠ 0 := by positivity
  rw [gm_nonpos hs]
  refine index_of_frame
    { toFun := fun v => ![√2 / 2 * (v 0 - v 1), √2 / 2 * (v 0 + v 1), v 2, v 3]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring } (fun v hv => ?_) fun v z => ?_
  · have e0 : √2 / 2 * (v 0 - v 1) = 0 := congrFun hv 0
    have e1 : √2 / 2 * (v 0 + v 1) = 0 := congrFun hv 1
    have e2 : v 2 = 0 := congrFun hv 2
    have e3 : v 3 = 0 := congrFun hv 3
    have f0 := (mul_eq_zero.1 e0).resolve_left h0
    have f1 := (mul_eq_zero.1 e1).resolve_left h0
    funext i; fin_cases i
    · show v 0 = 0; linarith
    · show v 1 = 0; linarith
    · exact e2
    · exact e3
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val, Fin.sum_univ_succ,
      Fin.sum_univ_zero, mink]
    simp
    linear_combination (-(v 0 - v 1) * (z 0 - z 1) + (v 0 + v 1) * (z 0 + z 1)) * (-h2)

theorem gm_index (u : Pt) : IndexOne 3 (gm u) :=
  (le_or_gt (u 0) 0).elim index_nonpos index_pos

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

def dirV : Pt := Pi.single 1 1

theorem tau_add (x y : Pt) : tau (x + y) = tau x + tau y := by simp [tau]; ring
theorem tau_smul (a : ℝ) (x : Pt) : tau (a • x) = a * tau x := by simp [tau]; ring

theorem cone_convex : Convex ℝ {z : Pt | ‖z‖ < 2 * tau z} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  have h : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [tau_add, tau_smul, tau_smul]
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; linarith
  · have h1 := mul_lt_mul_of_pos_left hx ha'
    have h2 := mul_le_mul_of_nonneg_left hy.le hb
    linarith

theorem Om_convex (δ : ℝ) : Convex ℝ (Om δ) := by
  have h1 : Convex ℝ ((fun z : Pt => δ • tip + z) ⁻¹' {z : Pt | ‖z‖ < 2 * tau z}) :=
    cone_convex.translate_preimage_right _
  intro x hx y hy a b ha hb hab
  constructor
  · have := h1 (x := x) (by simpa [add_comm] using hx.1) (y := y)
      (by simpa [add_comm] using hy.1) ha hb hab
    simpa [add_comm] using this
  · have := cone_convex (x := δ • tip - x) hx.2 (y := δ • tip - y) hy.2 ha hb hab
    have he : a • (δ • tip - x) + b • (δ • tip - y) = δ • tip - (a • x + b • y) := by
      have : δ • tip = a • (δ • tip) + b • (δ • tip) := by rw [← add_smul, hab, one_smul]
      rw [smul_sub, smul_sub]; nth_rw 3 [this]; abel
    rwa [he] at this

theorem norm_pt_lt {z : Pt} {r : ℝ} (hr : 0 < r) : ‖z‖ < r ↔ |z 0| < r ∧ |z 1| < r ∧ |z 2| < r ∧ |z 3| < r := by
  rw [pi_norm_lt_iff hr]
  simp [Fin.forall_fin_succ]

theorem axis_mem {δ s : ℝ} (hs : |s| < δ / 2) : (![s, 0, 0, 0] : Pt) ∈ Om δ := by
  have hd : 0 < δ := by have := abs_nonneg s; linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  constructor
  · rw [norm_pt_lt (by simp [tau, tip]; linarith)]
    simp only [tau, tip, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith
  · rw [norm_pt_lt (by simp [tau, tip]; linarith)]
    simp only [tau, tip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith

variable {Ω : Set Pt} (hΩ : IsOpen Ω) [Nonempty Ω]

/-- the single chart of an open set -/
def ch : OpenPartialHomeomorph Ω Pt := hΩ.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _

@[simp] theorem ch_apply (p : Ω) : ch hΩ p = p.1 := rfl
@[simp] theorem ch_source : (ch hΩ).source = univ := rfl
@[simp] theorem ch_target : (ch hΩ).target = Ω := by simp [ch]
theorem ch_symm {u : Pt} (hu : u ∈ Ω) : (ch hΩ).symm u = ⟨u, hu⟩ :=
  (ch hΩ).injOn (mem_univ _) (mem_univ _) ((ch hΩ).right_inv (by simpa using hu))
theorem ch_trans (x : Ω) : (fun u => ch hΩ ((ch hΩ).symm u)) =ᶠ[𝓝 (ch hΩ x)] id := by
  filter_upwards [hΩ.mem_nhds x.2] with u hu
  rw [ch_symm hΩ hu]; rfl

theorem partial_trans (x : Ω) (k i : Fin 4) :
    partialAt (fun u => ch hΩ ((ch hΩ).symm u) k) (ch hΩ x) i = if k = i then 1 else 0 := by
  have h : (fun u => ch hΩ ((ch hΩ).symm u) k) =ᶠ[𝓝 (ch hΩ x)] fun u => u k :=
    (ch_trans hΩ x).mono fun u hu => congrFun hu k
  have h2 : HasFDerivAt (fun u : Pt => u k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) (ch hΩ x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasFDerivAt
  rw [partialAt, h.fderiv_eq, h2.fderiv]
  simp [Pi.single_apply]

theorem const_field (c : Pt) : VectorField (fun _ : Ω => ch hΩ) (fun _ _ => c) := by
  refine ⟨fun _ => contDiffOn_const, fun a b x _ _ => ?_⟩
  rw [(ch_trans hΩ x).fderiv_eq, fderiv_id]; rfl

theorem atlas_smooth : SmoothAtlas (fun _ : Ω => ch hΩ) :=
  ⟨fun _ => mem_univ _, fun _ _ x _ _ => contDiffAt_id.congr_of_eventuallyEq (ch_trans hΩ x)⟩

theorem metric_ok (h : ∀ u ∈ Ω, IndexOne 3 (gm u)) :
    LorentzMetric 3 (fun _ : Ω => ch hΩ) (fun _ => gm) := by
  refine ⟨fun _ i j => (gm_smooth i j).contDiffOn, fun _ u hu => h u (by simpa using hu), ?_⟩
  intro a b x _ _ F i j
  change gm x.1 i j = ∑ k, ∑ l, gm x.1 k l *
    partialAt (fun u => ch hΩ ((ch hΩ).symm u) k) (ch hΩ x) i *
    partialAt (fun u => ch hΩ ((ch hΩ).symm u) l) (ch hΩ x) j
  simp only [partial_trans]
  simp

/-- `gm` does not depend on `v` -/
def killV : Pt →L[ℝ] Pt :=
  ContinuousLinearMap.pi fun i => if i = 1 then 0 else ContinuousLinearMap.proj i

theorem gm_killV (u : Pt) : gm (killV u) = gm u := by
  have h0 : killV u 0 = u 0 := by simp [killV]
  have h2 : killV u 2 = u 2 := by simp [killV]
  have h3 : killV u 3 = u 3 := by simp [killV]
  simp only [gm, gss, gsv, gsx, gxx, q0, q1, q2, k1, k2, d1, d2, d3, D, w, R, h0, h2, h3]

theorem partial_v (i j : Fin 4) (x : Pt) : partialAt (fun u => gm u i j) x 1 = 0 := by
  have h : (fun u => gm u i j) = (fun u => gm u i j) ∘ killV := by
    funext u; simp [gm_killV]
  have hk : killV (Pi.single 1 1) = 0 := by
    funext i; fin_cases i <;> simp [killV]
  rw [partialAt, h, fderiv_comp x ((gm_smooth i j).differentiable (by simp)).differentiableAt
    killV.differentiableAt, killV.fderiv, ContinuousLinearMap.comp_apply, hk, map_zero]

theorem killing_ok : Killing (fun _ : Ω => ch hΩ) (fun _ => gm) (fun _ _ => dirV) := by
  refine ⟨const_field hΩ dirV, fun a x _ i j => ?_⟩
  have hc : ∀ k l, partialAt (fun _ : Pt => dirV k) x l = 0 := fun k l => by simp [partialAt]
  simp only [hc, mul_zero, add_zero]
  rw [Finset.sum_eq_single 1]
  · rw [partial_v, mul_zero]
  · intro k _ hk; simp [dirV, hk]
  · simp

theorem normSq_dirV (p : Ω) :
    normSq (fun _ : Ω => ch hΩ) (fun _ => gm) (fun _ _ => dirV) p = e 0 (p.1 0) := by
  simp [normSq, pairing, dirV, Pi.single_apply, gm]

theorem main_of {δ : ℝ} (hδ : 0 < δ) (hidx : ∀ u ∈ Om δ, IndexOne 3 (gm u))
    (hric : ∀ [Nonempty (Om δ)], RicciFlat (fun _ : Om δ => ch (Om_open δ)) (fun _ => gm))
    (hgh : ∀ [Nonempty (Om δ)], GloballyHyperbolic (fun _ : Om δ => ch (Om_open δ)) (fun _ => gm)) :
    type_of% @OMA.S_mo_483282.main := by
  have hm : ∀ s, |s| < δ / 2 → (![s, 0, 0, 0] : Pt) ∈ Om δ := fun s hs => axis_mem hs
  have hne : Nonempty (Om δ) := ⟨⟨_, hm 0 (by simpa using hδ)⟩⟩
  have hq : |δ / 4| < δ / 2 := by rw [abs_of_pos (by positivity)]; linarith
  have hcont : Continuous fun p : Om δ => p.1 0 := (continuous_apply 0).comp continuous_subtype_val
  refine ⟨3, by norm_num, Om δ, inferInstance, inferInstance, inferInstance,
    Subtype.connectedSpace ((Om_convex δ).isConnected ⟨_, hne.some.2⟩),
    fun _ => ch (Om_open δ), fun _ => gm, fun _ _ => dirV, atlas_smooth _, metric_ok _ hidx,
    hric, hgh, killing_ok _, {p | p.1 0 < 0}, {p | 0 < p.1 0}, isOpen_lt hcont continuous_const,
    ⟨⟨_, hm (-(δ / 4)) (by rwa [abs_neg])⟩, ?_⟩, isOpen_lt continuous_const hcont,
    ⟨⟨_, hm (δ / 4) hq⟩, ?_⟩, ?_, Or.inr ?_⟩
  · simpa using hδ
  · simpa using hδ
  · intro p hp
    refine ⟨fun h => ?_, ?_⟩
    · have := congrFun h 1
      simp [dirV] at this
    · rw [normSq_dirV, e_nonpos _ (le_of_lt hp)]
  · intro p hp
    rw [normSq_dirV]; exact e_zero_pos hp

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

/-- components of the metric and of its inverse, as functions -/
def Gc (i j : Fin 4) (u : Pt) : ℝ := gm u i j
def Gi (i j : Fin 4) (u : Pt) : ℝ := (gm u)⁻¹ i j

theorem gm_symm (u : Pt) (i j : Fin 4) : gm u i j = gm u j i := by
  fin_cases i <;> fin_cases j <;> simp [gm] <;> ring_nf

theorem index_det {g : Matrix (Fin 4) (Fin 4) ℝ} (h : IndexOne 3 g) : g.det ≠ 0 := by
  obtain ⟨B, hB⟩ := h
  intro h0
  obtain ⟨v, hv, hgv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hz : ∀ w : Pt, -(B v 0) * B w 0 + ∑ i : Fin 3, B v i.succ * B w i.succ = 0 := by
    intro w
    rw [← hB v w, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrFun hgv j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    calc ∑ i, g i j * v i * w j = (∑ i, v i * g i j) * w j := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, zero_mul]
  apply hv
  apply B.injective
  rw [map_zero]
  funext k
  have h1 := hz (B.symm (Pi.single k 1))
  rw [B.apply_symm_apply] at h1
  induction k using Fin.cases with
  | zero => simpa [Pi.single_apply, Fin.succ_ne_zero] using h1
  | succ k => simpa [Pi.single_apply, Fin.succ_inj, (Fin.succ_ne_zero k).symm] using h1

theorem gm_det (u : Pt) : (gm u).det ≠ 0 := index_det (gm_index u)

theorem det_smooth {M : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ i j, ContDiff ℝ ∞ fun u => M u i j) : ContDiff ℝ ∞ fun u => (M u).det := by
  simp only [Matrix.det_apply]
  exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ => h _ _).const_smul _

theorem Gi_smooth (i j : Fin 4) : ContDiff ℝ ∞ (Gi i j) := by
  have h : Gi i j = fun u => ((gm u).det)⁻¹ * ((gm u).updateRow j (Pi.single i 1)).det := by
    funext u
    rw [Gi, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
      smul_eq_mul]
  rw [h]
  refine ((det_smooth gm_smooth).inv gm_det).mul (det_smooth fun a b => ?_)
  by_cases hab : a = j
  · subst hab; simpa using contDiff_const
  · simpa [Matrix.updateRow_ne hab] using gm_smooth a b

theorem smoothMetric (x : Pt) : RicPB.SmoothMetricAt Gc Gi x where
  smooth_g i j := (contDiff_infty.1 (gm_smooth i j) 3).contDiffAt
  smooth_gi i j := (contDiff_infty.1 (Gi_smooth i j) 3).contDiffAt
  symm_g := Eventually.of_forall fun u i j => gm_symm u i j
  symm_gi := Eventually.of_forall fun u i j => by
    have ht : (gm u).transpose = gm u := by ext a b; exact gm_symm u b a
    have := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) (Matrix.transpose_nonsing_inv (gm u))
    simp only [ht, Matrix.transpose_apply] at this
    exact this.symm
  inv_l := Eventually.of_forall fun u i j => by
    have := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j)
      (Matrix.nonsing_inv_mul (gm u) (isUnit_iff_ne_zero.2 (gm_det u)))
    simpa [Matrix.mul_apply, Matrix.one_apply, Gi, Gc] using this
  inv_r := Eventually.of_forall fun u i j => by
    have := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j)
      (Matrix.mul_nonsing_inv (gm u) (isUnit_iff_ne_zero.2 (gm_det u)))
    simpa [Matrix.mul_apply, Matrix.one_apply, Gi, Gc] using this

theorem christoffel_eq (l i j : Fin 4) (x : Pt) :
    christoffel gm x l i j = RicPB.christoffel Gc Gi l i j x := by
  simp only [christoffel, RicPB.christoffel, partialAt, RicPB.pderiv, RicPB.eBasis, Gc, Gi]
  ring_nf
  rfl

theorem ricci_cont (i j : Fin 4) : Continuous (RicPB.ricci Gc Gi i j) := by
  have hΓ : ∀ k a b, ContDiff ℝ 2 (RicPB.christoffel Gc Gi k a b) := fun k a b =>
    contDiff_iff_contDiffAt.2 fun x => RicPB.contDiffAt_christoffel (smoothMetric x) k a b
  have hd : ∀ m k a b, Continuous (RicPB.pderiv m (RicPB.christoffel Gc Gi k a b)) :=
    fun m k a b => (contDiff_iff_contDiffAt.2 fun x =>
      RicPB.contDiffAt_pderiv (n := 1) (hΓ k a b).contDiffAt (by norm_num)).continuous
  have hc := fun k a b => (hΓ k a b).continuous
  unfold RicPB.ricci RicPB.riemCurv
  fun_prop

theorem ricci_neg {x : Pt} (hx : x 0 < 0) (i j : Fin 4) : RicPB.ricci Gc Gi i j x = 0 := by
  have hev : ∀ᶠ u in 𝓝 x, u 0 < 0 := (continuous_apply 0).continuousAt.eventually_lt_const hx
  have hG : ∀ᶠ u in 𝓝 x, ∀ k a b, RicPB.christoffel Gc Gi k a b u = 0 := by
    filter_upwards [hev.eventually_nhds] with u hu k a b
    have hz : ∀ m c d, RicPB.pderiv m (Gc c d) u = 0 := by
      intro m c d
      have : Gc c d =ᶠ[𝓝 u] fun _ => mink c d := by
        filter_upwards [hu] with t ht
        rw [Gc, gm_nonpos ht.le]
      rw [RicPB.pderiv_congr_nhds this]; simp [RicPB.pderiv]
    simp [RicPB.christoffel, hz]
  have h0 := hG.self_of_nhds
  have hp : ∀ m k a b, RicPB.pderiv m (RicPB.christoffel Gc Gi k a b) x = 0 := by
    intro m k a b
    rw [RicPB.pderiv_congr_nhds (g := fun _ => 0) (hG.mono fun u hu => hu k a b)]
    simp [RicPB.pderiv]
  simp [RicPB.ricci, RicPB.riemCurv, hp, h0]

theorem dense_good : Dense {x : Pt | x 0 ≠ 0 ∧ x 3 ≠ 0} := by
  have h : {x : Pt | x 0 ≠ 0 ∧ x 3 ≠ 0} = Set.pi {0, 3} fun _ => ({0}ᶜ : Set ℝ) := by
    ext x; simp
  rw [h]
  exact dense_pi _ fun _ _ => dense_compl_singleton 0

/-- everything about Ricci flatness except the explicit computation for `s > 0`, `y ≠ 0` -/
theorem ricci_zero_of (hcore : ∀ x : Pt, 0 < x 0 → x 3 ≠ 0 → ∀ i j, RicPB.ricci Gc Gi i j x = 0)
    (x : Pt) (i j : Fin 4) : RicPB.ricci Gc Gi i j x = 0 := by
  have hcl : IsClosed {x | RicPB.ricci Gc Gi i j x = 0} :=
    isClosed_eq (ricci_cont i j) continuous_const
  have hsub : closure {x : Pt | x 0 ≠ 0 ∧ x 3 ≠ 0} ⊆ {x | RicPB.ricci Gc Gi i j x = 0} :=
    closure_minimal (fun y hy => (lt_or_gt_of_ne hy.1).elim (fun h => ricci_neg h i j)
      fun h => hcore y h hy.2 i j) hcl
  exact hsub (dense_good x)

theorem ricciFlat_of (hcore : ∀ x : Pt, 0 < x 0 → x 3 ≠ 0 → ∀ i j, RicPB.ricci Gc Gi i j x = 0)
    {X : Type} [TopologicalSpace X] (A : Atlas 4 X) : RicciFlat A (fun _ => gm) := by
  intro a x _ i j
  have h := ricci_zero_of hcore x i j
  rw [RicPB.ricci] at h
  have hf : ∀ l i j, (fun y => christoffel gm y l i j) = RicPB.christoffel Gc Gi l i j :=
    fun l i j => funext fun y => christoffel_eq l i j y
  simp only [hf, christoffel_eq]
  exact h

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

/-- `f` has derivative `a ds + b dN` at `x`, coordinates `(s, z, N, φ)` -/
def D2 (f : Pt → ℝ) (a b : ℝ) (x : Pt) : Prop :=
  HasFDerivAt f (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
    b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) x

namespace D2
variable {f g : Pt → ℝ} {a b c d : ℝ} {x : Pt}
theorem of_eq (h : D2 f a b x) (ha : a = c) (hb : b = d) (hf : f = g) : D2 g c d x := by
  subst ha hb hf; exact h
theorem const (r : ℝ) : D2 (fun _ => r) 0 0 x := by
  simpa [D2] using hasFDerivAt_const r x
theorem add (hf : D2 f a b x) (hg : D2 g c d x) : D2 (fun u => f u + g u) (a + c) (b + d) x := by
  refine (HasFDerivAt.fun_add hf hg).congr_fderiv ?_
  ext v; simp; ring
theorem mul (hf : D2 f a b x) (hg : D2 g c d x) :
    D2 (fun u => f u * g u) (a * g x + f x * c) (b * g x + f x * d) x := by
  refine (HasFDerivAt.fun_mul hf hg).congr_fderiv ?_
  ext v; simp; ring
theorem comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f x)) (hf : D2 f a b x) :
    D2 (fun u => φ (f u)) (φ' * a) (φ' * b) x := by
  refine (hφ.comp_hasFDerivAt x hf).congr_fderiv ?_
  ext v; simp; ring
theorem pow (hf : D2 f a b x) (n : ℕ) :
    D2 (fun u => f u ^ n) (n * f x ^ (n - 1) * a) (n * f x ^ (n - 1) * b) x :=
  comp (φ := fun t => t ^ n) (hasDerivAt_pow n (f x)) hf
theorem inv (hf : D2 f a b x) (h0 : f x ≠ 0) :
    D2 (fun u => (f u)⁻¹) (-(f x ^ 2)⁻¹ * a) (-(f x ^ 2)⁻¹ * b) x :=
  comp (φ := fun t => t⁻¹) (hasDerivAt_inv h0) hf
theorem fst : D2 (fun u => u 0) 1 0 x := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt (x := x)
  unfold D2
  rw [one_smul, zero_smul, add_zero]
  exact h
theorem snd : D2 (fun u => u 2) 0 1 x := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).hasFDerivAt (x := x)
  unfold D2
  rw [one_smul, zero_smul, zero_add]
  exact h
theorem pderiv_eq (h : D2 f a b x) (i : Fin 4) : RicPB.pderiv i f x = (![a, 0, b, 0] : Pt) i := by
  rw [RicPB.pderiv, HasFDerivAt.fderiv h, RicPB.eBasis]
  fin_cases i <;> simp
end D2

def xA (u : Pt) : ℝ := Real.exp (1 / u 0)
def xB (u : Pt) : ℝ := Real.exp (u 2 / (4 * u 0 ^ 2))
theorem xA_pos (u : Pt) : 0 < xA u := Real.exp_pos _
theorem xB_pos (u : Pt) : 0 < xB u := Real.exp_pos _

theorem D2_A {x : Pt} (h : 0 < x 0) : D2 xA (-xA x / x 0 ^ 2) 0 x := by
  refine (D2.comp (Real.hasDerivAt_exp _) (D2.inv D2.fst h.ne')).of_eq ?_ ?_ ?_
  · rw [xA, one_div]; field_simp
  · simp
  · funext u; simp [xA]

theorem D2_B {x : Pt} (h : 0 < x 0) :
    D2 xB (-xB x * x 2 / (2 * x 0 ^ 3)) (xB x / (4 * x 0 ^ 2)) x := by
  refine (D2.comp (Real.hasDerivAt_exp _) (D2.snd.mul
    (D2.inv ((D2.const 4).mul (D2.fst.pow 2)) (by positivity)))).of_eq ?_ ?_ ?_
  · rw [xB, div_eq_mul_inv (x 2)]; field_simp; ring
  · rw [xB, div_eq_mul_inv (x 2)]; field_simp; ring
  · funext u; simp [xB, div_eq_mul_inv]

/-- the diagonal entries -/
def hd (i : Fin 4) (u : Pt) : ℝ :=
  match i with
  | 0 => -xA u*xB u
  | 1 => 1/xA u
  | 2 => xA u*xB u*u 0^2/(4*u 2*(u 2 + 1))
  | 3 => xA u*u 2*u 0^2

def hds (i : Fin 4) (u : Pt) : ℝ :=
  match i with
  | 0 => xA u*xB u*(u 2 + 2*u 0)/(2*u 0^3)
  | 1 => 1/(xA u*u 0^2)
  | 2 => xA u*xB u*(-u 2 + 4*u 0^2 - 2*u 0)/(8*u 2*u 0*(u 2 + 1))
  | 3 => xA u*u 2*(2*u 0 - 1)

def hdN (i : Fin 4) (u : Pt) : ℝ :=
  match i with
  | 0 => -xA u*xB u/(4*u 0^2)
  | 1 => 0
  | 2 => -xA u*xB u*(-u 2^2 + 8*u 2*u 0^2 - u 2 + 4*u 0^2)/(16*u 2^2*(u 2 + 1)^2)
  | 3 => xA u*u 0^2

/-- Christoffel symbols -/
def ga (k i j : Fin 4) (u : Pt) : ℝ :=
  match k, i, j with
  | 0, 0, 0 => -(u 2 + 2*u 0)/(4*u 0^3)
  | 0, 0, 2 => 1/(8*u 0^2)
  | 0, 1, 1 => 1/(2*xA u^2*xB u*u 0^2)
  | 0, 2, 0 => 1/(8*u 0^2)
  | 0, 2, 2 => (-u 2 + 4*u 0^2 - 2*u 0)/(16*u 2*u 0*(u 2 + 1))
  | 0, 3, 3 => u 2*(2*u 0 - 1)/(2*xB u)
  | 1, 0, 1 => 1/(2*u 0^2)
  | 1, 1, 0 => 1/(2*u 0^2)
  | 2, 0, 0 => u 2*(u 2 + 1)/(2*u 0^4)
  | 2, 0, 2 => (-u 2 + 4*u 0^2 - 2*u 0)/(4*u 0^3)
  | 2, 2, 0 => (-u 2 + 4*u 0^2 - 2*u 0)/(4*u 0^3)
  | 2, 2, 2 => -(-u 2^2 + 8*u 2*u 0^2 - u 2 + 4*u 0^2)/(8*u 2*u 0^2*(u 2 + 1))
  | 2, 3, 3 => -2*u 2*(u 2 + 1)/xB u
  | 3, 0, 3 => (2*u 0 - 1)/(2*u 0^2)
  | 3, 2, 3 => 1/(2*u 2)
  | 3, 3, 0 => (2*u 0 - 1)/(2*u 0^2)
  | 3, 3, 2 => 1/(2*u 2)
  | _, _, _ => 0

/-- their `s`-derivatives -/
def gas (k i j : Fin 4) (u : Pt) : ℝ :=
  match k, i, j with
  | 0, 0, 0 => (3*u 2 + 4*u 0)/(4*u 0^4)
  | 0, 0, 2 => -1/(4*u 0^3)
  | 0, 1, 1 => -(-u 2 + 4*u 0^2 - 4*u 0)/(4*xA u^2*xB u*u 0^5)
  | 0, 2, 0 => -1/(4*u 0^3)
  | 0, 2, 2 => (u 2 + 4*u 0^2)/(16*u 2*u 0^2*(u 2 + 1))
  | 0, 3, 3 => u 2*(2*u 2*u 0 - u 2 + 4*u 0^3)/(4*xB u*u 0^3)
  | 1, 0, 1 => -1/u 0^3
  | 1, 1, 0 => -1/u 0^3
  | 2, 0, 0 => -2*u 2*(u 2 + 1)/u 0^5
  | 2, 0, 2 => -(-3*u 2 + 4*u 0^2 - 4*u 0)/(4*u 0^4)
  | 2, 2, 0 => -(-3*u 2 + 4*u 0^2 - 4*u 0)/(4*u 0^4)
  | 2, 2, 2 => -1/(4*u 0^3)
  | 2, 3, 3 => -u 2^2*(u 2 + 1)/(xB u*u 0^3)
  | 3, 0, 3 => -(u 0 - 1)/u 0^3
  | 3, 3, 0 => -(u 0 - 1)/u 0^3
  | _, _, _ => 0

/-- their `N`-derivatives -/
def gaN (k i j : Fin 4) (u : Pt) : ℝ :=
  match k, i, j with
  | 0, 0, 0 => -1/(4*u 0^3)
  | 0, 1, 1 => -1/(8*xA u^2*xB u*u 0^4)
  | 0, 2, 2 => -(-u 2^2 + 8*u 2*u 0^2 - 4*u 2*u 0 + 4*u 0^2 - 2*u 0)/(16*u 2^2*u 0*(u 2 + 1)^2)
  | 0, 3, 3 => (-u 2 + 4*u 0^2)*(2*u 0 - 1)/(8*xB u*u 0^2)
  | 2, 0, 0 => (2*u 2 + 1)/(2*u 0^4)
  | 2, 0, 2 => -1/(4*u 0^3)
  | 2, 2, 0 => -1/(4*u 0^3)
  | 2, 2, 2 => (2*u 2^2 + 2*u 2 + 1)/(2*u 2^2*(u 2 + 1)^2)
  | 2, 3, 3 => -(-u 2^2 + 8*u 2*u 0^2 - u 2 + 4*u 0^2)/(2*xB u*u 0^2)
  | 3, 2, 3 => -1/(2*u 2^2)
  | 3, 3, 2 => -1/(2*u 2^2)
  | _, _, _ => 0

theorem hd_D2 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) (i : Fin 4) :
    D2 (hd i) (hds i x) (hdN i x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  fin_cases i
  · refine D2.of_eq (((D2.const (-1)).mul hA).mul hB) ?_ ?_ ?_
    · simp only [hds]; field_simp; try ring
    · simp only [hdN]; field_simp; try ring
    · funext u; simp only [hd, div_eq_mul_inv, mul_inv]; try ring
  · refine D2.of_eq ((hA.pow 1).inv (by positivity)) ?_ ?_ ?_
    · simp only [hds]; field_simp; try ring
    · simp only [hdN]; field_simp; try ring
    · funext u; simp only [hd, div_eq_mul_inv, mul_inv]; try ring
  · refine D2.of_eq ((((((D2.const (1/4)).mul hA).mul hB).mul ((hN.pow 1).inv (by positivity))).mul (hs.pow 2)).mul ((((D2.const (1)).add hN).pow 1).inv (by positivity))) ?_ ?_ ?_
    · simp only [hds]; field_simp; try ring
    · simp only [hdN]; field_simp; try ring
    · funext u; simp only [hd, div_eq_mul_inv, mul_inv]; try ring
  · refine D2.of_eq ((hA.mul hN).mul (hs.pow 2)) ?_ ?_ ?_
    · simp only [hds]; field_simp; try ring
    · simp only [hdN]; field_simp; try ring
    · funext u; simp only [hd, div_eq_mul_inv, mul_inv]; try ring

theorem ga_D2_000 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 0 0 0) (gas 0 0 0 x) (gaN 0 0 0 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq (((D2.const (-1/4)).mul ((hs.pow 3).inv (by positivity))).mul (hN.add ((D2.const (2)).mul hs))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_002 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 0 0 2) (gas 0 0 2 x) (gaN 0 0 2 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq ((D2.const (1/8)).mul ((hs.pow 2).inv (by positivity))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_011 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 0 1 1) (gas 0 1 1 x) (gaN 0 1 1 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq ((((D2.const (1/2)).mul ((hA.pow 2).inv (by positivity))).mul ((hB.pow 1).inv (by positivity))).mul ((hs.pow 2).inv (by positivity))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_020 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 0 2 0) (gas 0 2 0 x) (gaN 0 2 0 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq ((D2.const (1/8)).mul ((hs.pow 2).inv (by positivity))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_022 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 0 2 2) (gas 0 2 2 x) (gaN 0 2 2 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq (((((D2.const (1/16)).mul ((hN.pow 1).inv (by positivity))).mul ((hs.pow 1).inv (by positivity))).mul ((((D2.const (1)).add hN).pow 1).inv (by positivity))).mul ((((D2.const (-1)).mul hN).add ((D2.const (-2)).mul hs)).add ((D2.const (4)).mul (hs.pow 2)))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_033 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 0 3 3) (gas 0 3 3 x) (gaN 0 3 3 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq ((((D2.const (1/2)).mul hN).mul ((hB.pow 1).inv (by positivity))).mul ((D2.const (-1)).add ((D2.const (2)).mul hs))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_101 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 1 0 1) (gas 1 0 1 x) (gaN 1 0 1 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq ((D2.const (1/2)).mul ((hs.pow 2).inv (by positivity))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_110 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 1 1 0) (gas 1 1 0 x) (gaN 1 1 0 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq ((D2.const (1/2)).mul ((hs.pow 2).inv (by positivity))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_200 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 2 0 0) (gas 2 0 0 x) (gaN 2 0 0 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq ((((D2.const (1/2)).mul hN).mul ((hs.pow 4).inv (by positivity))).mul ((D2.const (1)).add hN)) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_202 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 2 0 2) (gas 2 0 2 x) (gaN 2 0 2 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq (((D2.const (1/4)).mul ((hs.pow 3).inv (by positivity))).mul ((((D2.const (-1)).mul hN).add ((D2.const (-2)).mul hs)).add ((D2.const (4)).mul (hs.pow 2)))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_220 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 2 2 0) (gas 2 2 0 x) (gaN 2 2 0 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq (((D2.const (1/4)).mul ((hs.pow 3).inv (by positivity))).mul ((((D2.const (-1)).mul hN).add ((D2.const (-2)).mul hs)).add ((D2.const (4)).mul (hs.pow 2)))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_222 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 2 2 2) (gas 2 2 2 x) (gaN 2 2 2 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq (((((D2.const (-1/8)).mul ((hN.pow 1).inv (by positivity))).mul ((hs.pow 2).inv (by positivity))).mul ((((D2.const (1)).add hN).pow 1).inv (by positivity))).mul (((((D2.const (-1)).mul hN).add ((D2.const (-1)).mul (hN.pow 2))).add ((D2.const (4)).mul (hs.pow 2))).add (((D2.const (8)).mul hN).mul (hs.pow 2)))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_233 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 2 3 3) (gas 2 3 3 x) (gaN 2 3 3 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq ((((D2.const (-2)).mul hN).mul ((hB.pow 1).inv (by positivity))).mul ((D2.const (1)).add hN)) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_303 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 3 0 3) (gas 3 0 3 x) (gaN 3 0 3 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq (((D2.const (1/2)).mul ((hs.pow 2).inv (by positivity))).mul ((D2.const (-1)).add ((D2.const (2)).mul hs))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_323 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 3 2 3) (gas 3 2 3 x) (gaN 3 2 3 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq ((D2.const (1/2)).mul ((hN.pow 1).inv (by positivity))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_330 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 3 3 0) (gas 3 3 0 x) (gaN 3 3 0 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq (((D2.const (1/2)).mul ((hs.pow 2).inv (by positivity))).mul ((D2.const (-1)).add ((D2.const (2)).mul hs))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring
theorem ga_D2_332 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) :
    D2 (ga 3 3 2) (gas 3 3 2 x) (gaN 3 3 2 x) x := by
  have hs := D2.fst (x := x)
  have hN := D2.snd (x := x)
  have hA := D2_A h0
  have hB := D2_B h0
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  refine D2.of_eq ((D2.const (1/2)).mul ((hN.pow 1).inv (by positivity))) ?_ ?_ ?_
  · simp only [gas]; field_simp; try ring
  · simp only [gaN]; field_simp; try ring
  · funext u; simp only [ga, div_eq_mul_inv, mul_inv]; try ring

theorem ga_D2 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) (k i j : Fin 4) :
    D2 (ga k i j) (gas k i j x) (gaN k i j x) x := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    first
    | exact ga_D2_000 h0 h2
    | exact ga_D2_002 h0 h2
    | exact ga_D2_011 h0 h2
    | exact ga_D2_020 h0 h2
    | exact ga_D2_022 h0 h2
    | exact ga_D2_033 h0 h2
    | exact ga_D2_101 h0 h2
    | exact ga_D2_110 h0 h2
    | exact ga_D2_200 h0 h2
    | exact ga_D2_202 h0 h2
    | exact ga_D2_220 h0 h2
    | exact ga_D2_222 h0 h2
    | exact ga_D2_233 h0 h2
    | exact ga_D2_303 h0 h2
    | exact ga_D2_323 h0 h2
    | exact ga_D2_330 h0 h2
    | exact ga_D2_332 h0 h2
    | exact D2.const 0

def Hc (i j : Fin 4) (u : Pt) : ℝ := if i = j then hd i u else 0
def Hi (i j : Fin 4) (u : Pt) : ℝ := if i = j then (hd i u)⁻¹ else 0

theorem hd_ne {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) (i : Fin 4) : hd i x ≠ 0 := by
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  fin_cases i <;> simp only [hd]
  · exact (by nlinarith [mul_pos hA0 hB0] : -xA x * xB x < 0).ne
  all_goals positivity

theorem Hc_D2 {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) (i j : Fin 4) :
    D2 (Hc i j) (if i = j then hds i x else 0) (if i = j then hdN i x else 0) x := by
  by_cases h : i = j
  · subst h
    have he : Hc i i = hd i := funext fun u => by simp [Hc]
    simpa [he] using hd_D2 h0 h2 i
  · have he : Hc i j = fun _ => 0 := funext fun u => by simp [Hc, h]
    simpa [he, h] using D2.const (x := x) 0

theorem chr_eq {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) (k i j : Fin 4) :
    RicPB.christoffel Hc Hi k i j x = ga k i j x := by
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  simp only [RicPB.christoffel, (Hc_D2 h0 h2 _ _).pderiv_eq]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [Hi, hl.symm]) (by simp)]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Hi, hd, hds, hdN, ga] <;> field_simp <;> ring

set_option maxHeartbeats 2000000 in
theorem ricci_diag {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) (i j : Fin 4) :
    RicPB.ricci Hc Hi i j x = 0 := by
  have hA0 := xA_pos x
  have hB0 := xB_pos x
  have hev : ∀ᶠ u in 𝓝 x, 0 < u 0 ∧ 0 < u 2 :=
    (((continuous_apply 0).tendsto x).eventually_const_lt h0).and
      (((continuous_apply 2).tendsto x).eventually_const_lt h2)
  have hp : ∀ m k a b, RicPB.pderiv m (RicPB.christoffel Hc Hi k a b) x =
      (![gas k a b x, 0, gaN k a b x, 0] : Pt) m := fun m k a b => by
    rw [RicPB.pderiv_congr_nhds (hev.mono fun u hu => chr_eq hu.1 hu.2 k a b)]
    exact (ga_D2 h0 h2 k a b).pderiv_eq m
  simp only [RicPB.ricci, RicPB.riemCurv, hp, chr_eq h0 h2, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [ga, gas, gaN] <;> field_simp <;> ring

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

/-- `f` has gradient `v` at `x` -/
def D4 (f : Pt → ℝ) (v : Pt) (x : Pt) : Prop :=
  HasFDerivAt f (∑ i, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x

namespace D4
variable {f g : Pt → ℝ} {v v' : Pt} {x : Pt}
theorem congr (h : D4 f v x) (hv : v = v') (hf : f = g) : D4 g v' x := by subst hv hf; exact h
theorem const (r : ℝ) : D4 (fun _ => r) 0 x := by simpa [D4] using hasFDerivAt_const r x
theorem coord (i : Fin 4) : D4 (fun u => u i) (Pi.single i 1) x := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt (x := x)
  refine h.congr_fderiv ?_
  ext w; simp [Pi.single_apply]
theorem add (hf : D4 f v x) (hg : D4 g v' x) : D4 (fun u => f u + g u) (v + v') x := by
  refine (HasFDerivAt.fun_add hf hg).congr_fderiv ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_smul]
theorem mul (hf : D4 f v x) (hg : D4 g v' x) :
    D4 (fun u => f u * g u) (g x • v + f x • v') x := by
  refine (HasFDerivAt.fun_mul hf hg).congr_fderiv ?_
  rw [Finset.smul_sum, Finset.smul_sum, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.add_apply, add_smul, Pi.smul_apply, Pi.smul_apply, smul_assoc, smul_assoc]
theorem comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f x)) (hf : D4 f v x) :
    D4 (fun u => φ (f u)) (φ' • v) x := by
  refine (hφ.comp_hasFDerivAt x hf).congr_fderiv ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_assoc]
theorem pderiv_eq (h : D4 f v x) (i : Fin 4) : RicPB.pderiv i f x = v i := by
  rw [RicPB.pderiv, HasFDerivAt.fderiv h, RicPB.eBasis]
  simp [Pi.single_apply]
end D4

/-- antiderivative of `exp (1/s)` on `s > 0` -/
def S (s : ℝ) : ℝ := ∫ t in (1 : ℝ)..s, Real.exp t⁻¹

theorem S_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt S (Real.exp s⁻¹) s := by
  have hc : ContinuousOn (fun t : ℝ => Real.exp t⁻¹) (Ioi 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_inv₀.mono fun t ht => (ne_of_gt ht))
  refine intervalIntegral.integral_hasDerivAt_right
    ((hc.mono fun t ht => ?_).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi s hs) (hc.continuousAt (Ioi_mem_nhds hs))
  exact (lt_min one_pos hs).trans_le ht.1

theorem S_smooth {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ ∞ S s := by
  have h : ContDiffOn ℝ ∞ S (Ioi 0) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => (S_deriv ht).differentiableAt.differentiableWithinAt, ?_⟩
    refine ContDiffOn.congr (f := fun t : ℝ => Real.exp t⁻¹) ?_ fun t ht => (S_deriv ht).deriv
    exact Real.contDiff_exp.comp_contDiffOn (contDiffOn_id.inv fun t ht => (ne_of_gt ht))
  exact h.contDiffAt (Ioi_mem_nhds hs)

/-- the coordinates `(s, z, N, φ)` -/
def F (u : Pt) : Pt :=
  ![u 0, u 1 + S (u 0) - ((u 0)⁻¹ ^ 2 / 2 - (u 0)⁻¹) * R u / 2,
    (u 0)⁻¹ ^ 2 * Real.exp (-(u 0)⁻¹) * R u, Real.arctan (u 2 * (u 3)⁻¹)]

/-- Jacobian rows -/
def JF (a : Fin 4) (u : Pt) : Pt :=
  match a with
  | 0 => ![1, 0, 0, 0]
  | 1 => ![Real.exp (u 0)⁻¹ - ((u 0)⁻¹ ^ 2 - (u 0)⁻¹ ^ 3) * R u / 2, 1,
      -((u 0)⁻¹ ^ 2 / 2 - (u 0)⁻¹) * u 2, -((u 0)⁻¹ ^ 2 / 2 - (u 0)⁻¹) * u 3]
  | 2 => ![((u 0)⁻¹ ^ 4 - 2 * (u 0)⁻¹ ^ 3) * Real.exp (-(u 0)⁻¹) * R u, 0,
      2 * (u 0)⁻¹ ^ 2 * Real.exp (-(u 0)⁻¹) * u 2, 2 * (u 0)⁻¹ ^ 2 * Real.exp (-(u 0)⁻¹) * u 3]
  | 3 => ![0, 0, u 3 / R u, -u 2 / R u]

theorem R_pos {u : Pt} (h3 : u 3 ≠ 0) : 0 < R u := by unfold R; positivity

theorem F_D4 {x : Pt} (h0 : 0 < x 0) (h3 : x 3 ≠ 0) (a : Fin 4) :
    D4 (fun u => F u a) (JF a x) x := by
  have hR : D4 R (![0, 0, 2 * x 2, 2 * x 3]) x := by
    refine (((D4.coord 2).mul (D4.coord 2)).add ((D4.coord 3).mul (D4.coord 3))).congr ?_ ?_
    · ext i; fin_cases i <;> simp <;> ring
    · funext u; simp [R]; ring
  have hσ : D4 (fun u => (u 0)⁻¹) (![-(x 0)⁻¹ ^ 2, 0, 0, 0]) x := by
    refine (D4.comp (φ := fun t => t⁻¹) (hasDerivAt_inv h0.ne') (D4.coord 0)).congr ?_ rfl
    ext i; fin_cases i <;> simp
  fin_cases a
  · refine (D4.coord 0).congr ?_ rfl
    ext i; fin_cases i <;> simp [JF]
  · refine (((D4.coord 1).add (D4.comp (S_deriv h0) (D4.coord 0))).add
      ((((hσ.mul hσ).mul (D4.const (-1 / 4))).add (hσ.mul (D4.const (1 / 2)))).mul hR)).congr ?_ ?_
    · ext i; fin_cases i <;> simp [JF] <;> ring
    · funext u; simp [F]; ring
  · refine (((hσ.mul hσ).mul (D4.comp (Real.hasDerivAt_exp _)
      (hσ.mul (D4.const (-1))))).mul hR).congr ?_ ?_
    · ext i; fin_cases i <;> simp [JF] <;> ring
    · funext u
      show (u 0)⁻¹ * (u 0)⁻¹ * Real.exp ((u 0)⁻¹ * -1) * R u =
        (u 0)⁻¹ ^ 2 * Real.exp (-(u 0)⁻¹) * R u
      rw [mul_neg_one]; ring
  · have hy : D4 (fun u => (u 3)⁻¹) (![0, 0, 0, -(x 3)⁻¹ ^ 2]) x := by
      refine (D4.comp (φ := fun t => t⁻¹) (hasDerivAt_inv h3) (D4.coord 3)).congr ?_ rfl
      ext i; fin_cases i <;> simp
    have hRp := R_pos h3
    refine (D4.comp (Real.hasDerivAt_arctan _) ((D4.coord 2).mul hy)).congr ?_ ?_
    · have hd : 1 + (x 2 * (x 3)⁻¹) ^ 2 = R x / x 3 ^ 2 := by unfold R; field_simp; ring
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hd]
      fin_cases i <;> simp [JF] <;> field_simp
    · funext u; simp [F]

theorem F_smooth {x : Pt} (h0 : 0 < x 0) (h3 : x 3 ≠ 0) : ContDiffAt ℝ 4 F x := by
  have hu : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun u : Pt => u i) x := fun i => contDiffAt_apply ℝ ℝ i x
  have hσ : ContDiffAt ℝ ∞ (fun u : Pt => (u 0)⁻¹) x := (hu 0).inv h0.ne'
  have hy : ContDiffAt ℝ ∞ (fun u : Pt => (u 3)⁻¹) x := (hu 3).inv h3
  have hR : ContDiffAt ℝ ∞ R x := ((hu 2).pow 2).add ((hu 3).pow 2)
  have hS : ContDiffAt ℝ ∞ (fun u : Pt => S (u 0)) x :=
    ContDiffAt.comp (g := S) (f := fun u : Pt => u 0) x (S_smooth h0) (hu 0)
  have h : ContDiffAt ℝ ∞ F x := by
    refine contDiffAt_pi.2 fun a => ?_
    fin_cases a
    · exact hu 0
    · exact ((hu 1).add hS).sub (((((hσ.pow 2).div_const 2).sub hσ).mul hR).div_const 2)
    · exact ((hσ.pow 2).mul (Real.contDiff_exp.contDiffAt.comp x hσ.neg)).mul hR
    · exact Real.contDiff_arctan.contDiffAt.comp x ((hu 2).mul hy)
  exact_mod_cast contDiffAt_infty.1 h 4

/-- the metric is the pullback of the diagonal one -/
theorem F_iso {u : Pt} (h0 : 0 < u 0) (h3 : u 3 ≠ 0) (i j : Fin 4) :
    gm u i j = ∑ a, JF a u i * JF a u j * hd a (F u) := by
  have hR0 := R_pos h3
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(u 0)⁻¹) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hEi : Real.exp (u 0)⁻¹ = 1 / E := by rw [hE, Real.exp_neg]; simp
  have he : ∀ k, e k (u 0) = (u 0)⁻¹ ^ k * E := fun k => by
    rw [e, expNegInvGlue, if_neg (not_le.2 h0), hE]
  obtain ⟨p, hp⟩ : ∃ p, p = phi2 (w u) := ⟨_, rfl⟩
  have hw : w u = (u 0)⁻¹ ^ 4 * E * R u / 4 := by rw [w, he]
  have h1 : phi1 (w u) = 1 + w u * p := by rw [hp, phi2_mul]; ring
  have hD0 : 0 < 1 + (u 0)⁻¹ ^ 2 * E * R u := by positivity
  have hD : D u = 1 + (u 0)⁻¹ ^ 2 * E * R u := by rw [D, he]
  have hA : xA (F u) = 1 / E := by rw [xA, ← hEi]; simp [F]
  have hB : xB (F u) = 1 + w u + w u ^ 2 * p := by
    have : 1 + w u + w u ^ 2 * p = Real.exp (w u) := by
      linear_combination phi1_mul (w u) - w u * h1
    rw [this, xB, hw]
    congr 1
    simp only [F, Matrix.cons_val, ← hE]
    field_simp
  have F0 : F u 0 = u 0 := rfl
  have F2 : F u 2 = (u 0)⁻¹ ^ 2 * E * R u := by rw [hE]; rfl
  have hp1 : phi1 (w u) = 1 + (u 0)⁻¹ ^ 4 * E * R u / 4 * p := by rw [h1, hw]
  have hp2 : phi2 (w u) = p := hp.symm
  rw [hw] at hB
  have hRd : R u = u 2 ^ 2 + u 3 ^ 2 := rfl
  simp only [Fin.sum_univ_four, hd, F0, F2, hA, hB, JF, hEi, ← hE]
  fin_cases i <;> fin_cases j <;>
    simp only [gm, gss, gsv, gsx, gxx, q0, q1, q2, k1, k2, d1, d2, d3, he, hD, hp1, hp2] <;>
    simp <;> field_simp <;> (try simp only [hRd]) <;> ring

theorem hd_smooth {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) (i : Fin 4) : ContDiffAt ℝ 3 (hd i) x := by
  have hu : ∀ i : Fin 4, ContDiffAt ℝ 3 (fun u : Pt => u i) x := fun i => contDiffAt_apply ℝ ℝ i x
  have hA : ContDiffAt ℝ 3 xA x :=
    Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.div (hu 0) h0.ne')
  have hB : ContDiffAt ℝ 3 xB x := Real.contDiff_exp.contDiffAt.comp x
    ((hu 2).div (contDiffAt_const.mul ((hu 0).pow 2)) (by positivity))
  have hA0 := xA_pos x
  fin_cases i
  · exact ((contDiffAt_const (c := (-1 : ℝ))).mul (hA.mul hB)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [hd])
  · exact (hA.inv hA0.ne').congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [hd])
  · exact (((hA.mul hB).mul ((hu 0).pow 2)).mul ((((contDiffAt_const (c := (4 : ℝ))).mul (hu 2)).mul
      ((hu 2).add (contDiffAt_const (c := (1 : ℝ))))).inv (by positivity))).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [hd, div_eq_mul_inv])
  · exact ((hA.mul (hu 2)).mul ((hu 0).pow 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [hd])

theorem Hc_metric {x : Pt} (h0 : 0 < x 0) (h2 : 0 < x 2) : RicPB.SmoothMetricAt Hc Hi x where
  smooth_g i j := by
    by_cases h : i = j
    · subst h
      have he : Hc i i = hd i := funext fun u => by simp [Hc]
      rw [he]; exact hd_smooth h0 h2 i
    · have he : Hc i j = fun _ => 0 := funext fun u => by simp [Hc, h]
      rw [he]; exact contDiffAt_const
  smooth_gi i j := by
    by_cases h : i = j
    · subst h
      have he : Hi i i = fun u => (hd i u)⁻¹ := funext fun u => by simp [Hi]
      rw [he]; exact (hd_smooth h0 h2 i).inv (hd_ne h0 h2 i)
    · have he : Hi i j = fun _ => 0 := funext fun u => by simp [Hi, h]
      rw [he]; exact contDiffAt_const
  symm_g := Eventually.of_forall fun u i j => by
    by_cases h : i = j
    · subst h; rfl
    · simp [Hc, h, Ne.symm h]
  symm_gi := Eventually.of_forall fun u i j => by
    by_cases h : i = j
    · subst h; rfl
    · simp [Hi, h, Ne.symm h]
  inv_l := by
    filter_upwards [((continuous_apply 0).tendsto x).eventually_const_lt h0,
      ((continuous_apply 2).tendsto x).eventually_const_lt h2] with u h0 h2 i j
    have := hd_ne h0 h2 i
    by_cases h : i = j
    · subst h; simp [Hc, Hi, this]
    · simp [Hc, Hi, h]
  inv_r := by
    filter_upwards [((continuous_apply 0).tendsto x).eventually_const_lt h0,
      ((continuous_apply 2).tendsto x).eventually_const_lt h2] with u h0 h2 i j
    have := hd_ne h0 h2 i
    by_cases h : i = j
    · subst h; simp [Hc, Hi, this]
    · simp [Hc, Hi, h]

theorem ricci_core (x : Pt) (h0 : 0 < x 0) (h3 : x 3 ≠ 0) (i j : Fin 4) :
    RicPB.ricci Gc Gi i j x = 0 := by
  have hF2 : 0 < F x 2 := by
    have := R_pos h3
    show 0 < (x 0)⁻¹ ^ 2 * Real.exp (-(x 0)⁻¹) * R x
    positivity
  rw [RicPB.ricci_pullback (smoothMetric x) (Hc_metric (x := F x) h0 hF2) (F_smooth h0 h3) ?_ i j]
  · simp only [ricci_diag (x := F x) h0 hF2, mul_zero, Finset.sum_const_zero]
  · filter_upwards [((continuous_apply 0).tendsto x).eventually_const_lt h0,
      ((continuous_apply 3).tendsto x).eventually_ne h3] with u h0 h3 i j
    simp only [(F_D4 h0 h3 _).pderiv_eq]
    rw [Gc, F_iso h0 h3]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Hc, hb.symm]) (by simp)]
    simp [Hc]

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

/-- future causal arcs of `gm` inside `Ω`, time orientation `tip = (1,-1,0,0)` -/
def Arc (Ω : Set Pt) (p q : Pt) : Prop :=
  ∃ c : ℝ → Pt, c 0 = p ∧ c 1 = q ∧ ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Ω ∧ ContDiffAt ℝ ∞ c t ∧
    pairing (gm (c t)) (deriv c t) (deriv c t) ≤ 0 ∧ pairing (gm (c t)) (deriv c t) tip < 0

def J (Ω : Set Pt) : Pt → Pt → Prop := Relation.ReflTransGen (Arc Ω)

def Cone : Set Pt := {z | ‖z‖ ≤ 2 * tau z}

/-- on `Ω` the light cones of `gm` are inside the flat cone `Cone` -/
def ConeOK (Ω : Set Pt) : Prop := ∀ u ∈ Ω, ∀ z : Pt, pairing (gm u) z z ≤ 0 →
  pairing (gm u) z tip < 0 → z ∈ Cone

theorem Arc.mono {Ω Ω' : Set Pt} (h : Ω ⊆ Ω') {p q : Pt} (ha : Arc Ω p q) : Arc Ω' p q := by
  obtain ⟨c, h0, h1, hc⟩ := ha
  exact ⟨c, h0, h1, fun t ht => ⟨h (hc t ht).1, (hc t ht).2⟩⟩

theorem J.mono {Ω Ω' : Set Pt} (h : Ω ⊆ Ω') {p q : Pt} (ha : J Ω p q) : J Ω' p q :=
  Relation.ReflTransGen.mono (fun _ _ => Arc.mono h) _ _ ha

theorem Cone.add {x y : Pt} (hx : x ∈ Cone) (hy : y ∈ Cone) : x + y ∈ Cone := by
  have := norm_add_le x y
  simp only [Cone, mem_ofPred_eq, tau_add] at *
  linarith

theorem Cone.zero : (0 : Pt) ∈ Cone := by simp [Cone, tau]
theorem Cone.tau_nonneg {x : Pt} (hx : x ∈ Cone) : 0 ≤ tau x := by
  have h1 := norm_nonneg x
  have h2 : ‖x‖ ≤ 2 * tau x := hx
  linarith
theorem tau_sub (x y : Pt) : tau (x - y) = tau x - tau y := by simp [tau]; ring
theorem tau_cont : Continuous tau := by unfold tau; fun_prop

theorem Cone.sub_trans {x y z : Pt} (h1 : y - x ∈ Cone) (h2 : z - y ∈ Cone) : z - x ∈ Cone := by
  have := Cone.add h1 h2
  rwa [show y - x + (z - y) = z - x by abel] at this

theorem Cone.closed : IsClosed Cone :=
  isClosed_le continuous_norm (continuous_const.mul tau_cont)

theorem pairing_smul (g : Matrix (Fin 4) (Fin 4) ℝ) (r s : ℝ) (x y : Pt) :
    pairing g (r • x) (s • y) = r * s * pairing g x y := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- displacement along a causal curve lies in the cone -/
theorem curve_cone {Ω : Set Pt} (hΩ : ConeOK Ω) {c : ℝ → Pt} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, c t ∈ Ω ∧ ContDiffAt ℝ ∞ c t ∧
      pairing (gm (c t)) (deriv c t) (deriv c t) ≤ 0 ∧ pairing (gm (c t)) (deriv c t) tip < 0) :
    c b - c a ∈ Cone := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt c (deriv c t) t := fun t ht =>
    ((hc t ht).2.1.differentiableAt (by simp)).hasDerivAt
  have hf : ∀ t ∈ Icc a b, HasDerivAt (fun s => c s - c a) (deriv c t) t := fun t ht =>
    (hd t ht).sub_const _
  have hB : ∀ t ∈ Icc a b, HasDerivAt (fun s => 2 * tau (c s - c a)) (2 * tau (deriv c t)) t := by
    intro t ht
    have h0 := (hasDerivAt_pi.1 (hf t ht)) 0
    have h1 := (hasDerivAt_pi.1 (hf t ht)) 1
    exact (h0.sub h1).const_mul 2
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => c s - c a) (f' := deriv c) (B := fun s => 2 * tau (c s - c a))
    (B' := fun t => 2 * tau (deriv c t)) (a := a) (b := b)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [tau])
    (fun t ht => (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => let h := hc t (Ico_subset_Icc_self ht); hΩ _ h.1 _ h.2.2.1 h.2.2.2)
  exact this (right_mem_Icc.2 hab)

/-- sub-arcs are arcs -/
theorem sub_J {Ω V : Set Pt} {c : ℝ → Pt} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, c t ∈ Ω ∧ ContDiffAt ℝ ∞ c t ∧
      pairing (gm (c t)) (deriv c t) (deriv c t) ≤ 0 ∧ pairing (gm (c t)) (deriv c t) tip < 0)
    (hV : ∀ t ∈ Icc a b, c t ∈ V) : J V (c a) (c b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact Relation.ReflTransGen.refl
  have hr : 0 < b - a := sub_pos.2 hlt
  refine Relation.ReflTransGen.single ⟨fun t => c (a + (b - a) * t), by simp, by simp, ?_⟩
  intro t ht
  have hm : a + (b - a) * t ∈ Icc a b := by
    constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨h1, h2, h3, h4⟩ := hc _ hm
  have hφ : HasDerivAt (fun t : ℝ => a + (b - a) * t) (b - a) t := by
    simpa using ((hasDerivAt_id t).const_mul (b - a)).const_add a
  have hD : deriv (fun t => c (a + (b - a) * t)) t = (b - a) • deriv c (a + (b - a) * t) :=
    (HasDerivAt.scomp t ((h2.differentiableAt (by simp)).hasDerivAt) hφ).deriv
  refine ⟨hV _ hm, ContDiffAt.comp (g := c) (f := fun t : ℝ => a + (b - a) * t) t h2 (by fun_prop),
    ?_, ?_⟩
  · rw [hD, pairing_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
  · have := pairing_smul (gm (c (a + (b - a) * t))) (b - a) 1 (deriv c (a + (b - a) * t)) tip
    rw [one_smul, mul_one] at this
    rw [hD, this]
    exact mul_neg_of_pos_of_neg hr h4

/-- flat diamond -/
def Dia (p q : Pt) : Set Pt := {z | z - p ∈ Cone ∧ q - z ∈ Cone}

theorem J_cone {Ω : Set Pt} (hΩ : ConeOK Ω) {p q : Pt} (h : J Ω p q) : q - p ∈ Cone := by
  induction h with
  | refl => simpa using Cone.zero
  | tail _ hbc ih =>
    obtain ⟨c, rfl, rfl, hc⟩ := hbc
    exact Cone.sub_trans ih (curve_cone hΩ zero_le_one hc)

/-- a chain stays in the flat diamond of its endpoints -/
theorem J_dia {Ω : Set Pt} (hΩ : ConeOK Ω) {p q : Pt} (h : J Ω p q) : J (Ω ∩ Dia p q) p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hpb hbc ih =>
    have hb := J_cone hΩ hpb
    obtain ⟨c, rfl, rfl, hc⟩ := hbc
    have h1 := curve_cone hΩ zero_le_one hc
    refine Relation.ReflTransGen.trans (ih.mono ?_) (sub_J zero_le_one hc ?_)
    · exact fun z hz => ⟨hz.1, hz.2.1, Cone.sub_trans hz.2.2 h1⟩
    · intro t ht
      refine ⟨(hc t ht).1, Cone.sub_trans hb (curve_cone hΩ ht.1 fun s hs => hc s ⟨hs.1, hs.2.trans ht.2⟩),
        curve_cone hΩ ht.2 fun s hs => hc s ⟨ht.1.trans hs.1, hs.2⟩⟩

/-- a chain meets every intermediate level of `tau` -/
theorem J_split {Ω : Set Pt} (hΩ : ConeOK Ω) {p q : Pt} (h : J Ω p q) {θ : ℝ} (h1 : tau p ≤ θ)
    (h2 : θ ≤ tau q) : ∃ m, J Ω p m ∧ J Ω m q ∧ tau m = θ := by
  induction h with
  | refl => exact ⟨p, .refl, .refl, le_antisymm h1 h2⟩
  | @tail b d hpb hbc ih =>
    rcases le_total θ (tau b) with h | h
    · obtain ⟨m, hm1, hm2, hm⟩ := ih h
      exact ⟨m, hm1, hm2.tail hbc, hm⟩
    · obtain ⟨c, rfl, rfl, hc⟩ := hbc
      have hcont : ContinuousOn (fun t => tau (c t)) (Icc 0 1) := fun t ht =>
        (tau_cont.continuousAt.comp (hc t ht).2.1.continuousAt).continuousWithinAt
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hcont ⟨h, h2⟩
      refine ⟨c t, hpb.trans (sub_J ht.1 (fun s hs => hc s ⟨hs.1, hs.2.trans ht.2⟩)
        fun s hs => (hc s ⟨hs.1, hs.2.trans ht.2⟩).1),
        sub_J ht.2 (fun s hs => hc s ⟨ht.1.trans hs.1, hs.2⟩)
        fun s hs => (hc s ⟨ht.1.trans hs.1, hs.2⟩).1, rfl⟩

/-- the local statement still to be supplied (geodesics, Gauss lemma) -/
def LocalClosed (Ω : Set Pt) : Prop := ∀ x ∈ Ω, ∃ V, IsOpen V ∧ x ∈ V ∧
  ∀ a ∈ V, ∀ b ∈ V, (a, b) ∈ closure {z : Pt × Pt | J V z.1 z.2} → J Ω a b

theorem Dia_closed (p q : Pt) : IsClosed (Dia p q) :=
  (Cone.closed.preimage (continuous_id.sub continuous_const)).inter
    (Cone.closed.preimage (continuous_const.sub continuous_id))

theorem Dia_compact (p q : Pt) : IsCompact (Dia p q) := by
  refine (isCompact_closedBall p (2 * tau (q - p))).of_isClosed_subset (Dia_closed p q) ?_
  intro z hz
  have h1 : ‖z - p‖ ≤ 2 * tau (z - p) := hz.1
  have h2 := Cone.tau_nonneg hz.2
  rw [mem_closedBall_iff_norm]
  simp only [tau_sub] at *
  linarith

theorem J_closed {Ω : Set Pt} (hΩ : ConeOK Ω) (hloc : LocalClosed Ω) {p q : Pt}
    (hK : Dia p q ⊆ Ω) {a b : Pt}
    (hab : (a, b) ∈ closure {z : Pt × Pt | z.1 ∈ Dia p q ∧ z.2 ∈ Dia p q ∧ J Ω z.1 z.2}) :
    J Ω a b := by
  choose! V hVo hVx hV using hloc
  obtain ⟨ρ, hρ, hball⟩ := lebesgue_number_lemma_of_metric (Dia_compact p q)
    (c := fun x : Ω => V x) (fun x => hVo x x.2)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hK hx⟩, hVx x (hK hx)⟩)
  -- limits stay in the diamond
  have hmem : ∀ {a b : Pt}, (a, b) ∈ closure {z : Pt × Pt | z.1 ∈ Dia p q ∧ z.2 ∈ Dia p q ∧
      J Ω z.1 z.2} → a ∈ Dia p q ∧ b ∈ Dia p q := by
    intro a b h
    have : closure {z : Pt × Pt | z.1 ∈ Dia p q ∧ z.2 ∈ Dia p q ∧ J Ω z.1 z.2} ⊆
        Dia p q ×ˢ Dia p q :=
      closure_minimal (fun z hz => ⟨hz.1, hz.2.1⟩) ((Dia_closed p q).prod (Dia_closed p q))
    exact this h
  -- short steps
  have hshort : ∀ a b : Pt, (a, b) ∈ closure {z : Pt × Pt | z.1 ∈ Dia p q ∧ z.2 ∈ Dia p q ∧
      J Ω z.1 z.2} → tau b - tau a < ρ / 8 → J Ω a b := by
    intro a b h hlt
    obtain ⟨⟨x, hx⟩, hxV⟩ := hball a (hmem h).1
    obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1 h
    have ha : Tendsto (fun n => (z n).1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
    have hb : Tendsto (fun n => (z n).2) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
    have hτ : ∀ᶠ n in atTop, tau (z n).2 - tau (z n).1 < ρ / 8 :=
      (((tau_cont.tendsto _).comp hb).sub ((tau_cont.tendsto _).comp ha)).eventually_lt_const hlt
    have hn : ∀ᶠ n in atTop, dist (z n).1 a < ρ / 4 := (Metric.tendsto_nhds.1 ha) _ (by positivity)
    have hJ : ∀ᶠ n in atTop, J (V x) (z n).1 (z n).2 := by
      filter_upwards [hτ, hn] with n h1 h2
      refine (J_dia hΩ (hz n).2.2).mono fun y hy => hxV ?_
      have h3 : ‖y - (z n).1‖ ≤ 2 * tau (y - (z n).1) := hy.2.1
      have h4 := Cone.tau_nonneg hy.2.2
      rw [tau_sub] at h3 h4
      rw [Metric.mem_ball]
      calc dist y a ≤ dist y (z n).1 + dist (z n).1 a := dist_triangle _ _ _
        _ < ρ := by rw [dist_eq_norm]; linarith
    have hcl : (a, b) ∈ closure {z : Pt × Pt | J (V x) z.1 z.2} := mem_closure_of_tendsto hlim hJ
    refine hV x hx a (hxV (Metric.mem_ball_self hρ)) b (hxV ?_) hcl
    -- `b` is close to `a`
    have hd : b - a ∈ Cone := Cone.closed.mem_of_tendsto (hb.sub ha)
      (Eventually.of_forall fun n => J_cone hΩ (hz n).2.2)
    have h3 : ‖b - a‖ ≤ 2 * tau (b - a) := hd
    rw [tau_sub] at h3
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  -- induction on the number of steps
  have hind : ∀ N : ℕ, ∀ a b : Pt, (a, b) ∈ closure {z : Pt × Pt | z.1 ∈ Dia p q ∧
      z.2 ∈ Dia p q ∧ J Ω z.1 z.2} → tau b - tau a < ρ / 8 + N * (ρ / 16) → J Ω a b := by
    intro N
    induction N with
    | zero => intro a b h hlt; exact hshort a b h (by simpa using hlt)
    | succ N ih =>
      intro a b h hlt
      rcases lt_or_ge (tau b - tau a) (ρ / 8) with hs | hs
      · exact hshort a b h hs
      obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1 h
      have ha : Tendsto (fun n => (z n).1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
      have hb : Tendsto (fun n => (z n).2) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
      have hτ : ∀ᶠ n in atTop, ρ / 16 < tau (z n).2 - tau (z n).1 :=
        (((tau_cont.tendsto _).comp hb).sub ((tau_cont.tendsto _).comp ha)).eventually_const_lt
          (by linarith)
      have hex : ∀ n, ∃ m, m ∈ Dia p q ∧ (ρ / 16 < tau (z n).2 - tau (z n).1 →
          J Ω (z n).1 m ∧ J Ω m (z n).2 ∧ tau m = tau (z n).2 - ρ / 16) := by
        intro n
        by_cases hc : ρ / 16 < tau (z n).2 - tau (z n).1
        · obtain ⟨m, h1, h2, h3⟩ := J_split hΩ (hz n).2.2 (θ := tau (z n).2 - ρ / 16)
            (by linarith) (by linarith)
          exact ⟨m, ⟨Cone.sub_trans (hz n).1.1 (J_cone hΩ h1), Cone.sub_trans (J_cone hΩ h2) (hz n).2.1.2⟩,
            fun _ => ⟨h1, h2, h3⟩⟩
        · exact ⟨(z n).1, (hz n).1, fun h => absurd h hc⟩
      choose m hmK hm using hex
      obtain ⟨m0, hm0, φ, hφ, hφl⟩ := (Dia_compact p q).tendsto_subseq hmK
      have hτ' := hφ.tendsto_atTop.eventually hτ
      have ha' := ha.comp hφ.tendsto_atTop
      have hb' := hb.comp hφ.tendsto_atTop
      have hτm : tau m0 = tau b - ρ / 16 := by
        refine tendsto_nhds_unique ((tau_cont.tendsto _).comp hφl) ?_
        refine (((tau_cont.tendsto _).comp hb').sub_const (ρ / 16)).congr' ?_
        filter_upwards [hτ'] with n hn using ((hm _ hn).2.2).symm
      have c1 : (a, m0) ∈ closure {z : Pt × Pt | z.1 ∈ Dia p q ∧ z.2 ∈ Dia p q ∧ J Ω z.1 z.2} :=
        mem_closure_of_tendsto (ha'.prodMk_nhds hφl)
          (hτ'.mono fun n hn => ⟨(hz _).1, hmK _, (hm _ hn).1⟩)
      have c2 : (m0, b) ∈ closure {z : Pt × Pt | z.1 ∈ Dia p q ∧ z.2 ∈ Dia p q ∧ J Ω z.1 z.2} :=
        mem_closure_of_tendsto (hφl.prodMk_nhds hb')
          (hτ'.mono fun n hn => ⟨hmK _, (hz _).2.1, (hm _ hn).2.1⟩)
      push_cast at hlt
      exact (ih a m0 c1 (by rw [hτm]; linarith)).trans (hshort m0 b c2 (by rw [hτm]; linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt ((tau b - tau a) / (ρ / 16))
  refine hind N a b hab ?_
  rw [div_lt_iff₀ (by positivity)] at hN
  linarith

theorem diamond_compact {Ω : Set Pt} (hΩ : ConeOK Ω) (hloc : LocalClosed Ω) {p q : Pt}
    (hK : Dia p q ⊆ Ω) : IsCompact {z | J Ω p z ∧ J Ω z q} := by
  have hsub : {z | J Ω p z ∧ J Ω z q} ⊆ Dia p q := fun z hz => ⟨J_cone hΩ hz.1, J_cone hΩ hz.2⟩
  refine (Dia_compact p q).of_isClosed_subset (isClosed_of_closure_subset fun z hz => ?_) hsub
  have hpq : q - p ∈ Cone := by
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨z, hz⟩
    exact Cone.sub_trans (J_cone hΩ hy.1) (J_cone hΩ hy.2)
  have hp : p ∈ Dia p q := ⟨by simpa using Cone.zero, hpq⟩
  have hq : q ∈ Dia p q := ⟨hpq, by simpa using Cone.zero⟩
  exact ⟨J_closed hΩ hloc hK (map_mem_closure (f := fun z : Pt => (p, z)) (by fun_prop) hz
      fun y hy => ⟨hp, hsub hy, hy.1⟩),
    J_closed hΩ hloc hK (map_mem_closure (f := fun z : Pt => (z, q)) (by fun_prop) hz
      fun y hy => ⟨hsub hy, hq, hy.2⟩)⟩

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

theorem pairing_cont : Continuous fun z : Pt × Pt × Pt => pairing (gm z.1) z.2.1 z.2.2 := by
  have h : ∀ i j, Continuous fun z : Pt × Pt × Pt => gm z.1 i j := fun i j =>
    (gm_smooth i j).continuous.comp continuous_fst
  unfold pairing
  fun_prop

theorem mink_pair (z y : Pt) :
    pairing mink z y = z 0 * y 1 + z 1 * y 0 + z 2 * y 2 + z 3 * y 3 := by
  simp [pairing, mink, Fin.sum_univ_succ]; ring

/-- near the origin the light cones of `gm` are inside the flat cone -/
theorem cone_near : ∃ r > 0, ConeOK (Metric.ball 0 r) := by
  -- unit vectors outside the interior of the cone are bad at the origin
  have hS : IsCompact {z : Pt | z ∈ Metric.sphere 0 1 ∧ 2 * tau z ≤ 1} :=
    (isCompact_sphere (0 : Pt) 1).inter_right (isClosed_le (continuous_const.mul tau_cont) continuous_const)
  have hbad : ∀ z ∈ {z : Pt | z ∈ Metric.sphere 0 1 ∧ 2 * tau z ≤ 1},
      ∀ᶠ y : Pt × Pt in 𝓝 0 ×ˢ 𝓝 z,
        0 < max (pairing (gm y.1) y.2 y.2) (pairing (gm y.1) y.2 tip) := by
    intro z hz
    have h0 : gm 0 = mink := gm_nonpos le_rfl
    have hc : Continuous fun y : Pt × Pt =>
        max (pairing (gm y.1) y.2 y.2) (pairing (gm y.1) y.2 tip) :=
      (pairing_cont.comp (f := fun y : Pt × Pt => (y.1, y.2, y.2)) (by fun_prop)).max
        (pairing_cont.comp (f := fun y : Pt × Pt => (y.1, y.2, tip)) (by fun_prop))
    rw [← nhds_prod_eq]
    refine hc.continuousAt.eventually_const_lt ?_
    simp only [h0]
    by_contra hcon
    obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 hcon)
    rw [mink_pair] at h1 h2
    have hn : ‖z‖ = 1 := by simpa using hz.1
    have ht : 2 * (z 0 - z 1) ≤ 1 := hz.2
    have h3 : 0 ≤ z 0 - z 1 := by simp [tip] at h2; linarith
    have hb : ∀ i, |z i| ≤ 1 / 2 := by
      have hsq : ∀ i, z i ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        intro i
        have : (z 0 - z 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          apply pow_le_pow_left₀ h3; linarith
        fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
      exact fun i => abs_le_of_sq_le_sq (hsq i) (by norm_num)
    have : ‖z‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => hb i
    linarith
  have hev := hS.eventually_forall_of_forall_eventually (x₀ := (0 : Pt))
    (P := fun u z => 0 < max (pairing (gm u) z z) (pairing (gm u) z tip))
    (fun z hz => by rw [nhds_prod_eq]; exact hbad z hz)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r, hr, fun u hu z h1 h2 => ?_⟩
  by_contra hz
  have hz' : 2 * tau z < ‖z‖ := not_le.1 hz
  have hz0 : z ≠ 0 := by rintro rfl; simp [tau] at hz'
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hmem : ‖z‖⁻¹ • z ∈ {z : Pt | z ∈ Metric.sphere 0 1 ∧ 2 * tau z ≤ 1} := by
    refine ⟨by simp [norm_smul, hn.ne'], ?_⟩
    rw [tau_smul]
    have := mul_lt_mul_of_pos_left hz' (inv_pos.2 hn)
    rw [inv_mul_cancel₀ hn.ne'] at this
    linarith
  have h3 := hball u hu _ hmem
  have e1 := pairing_smul (gm u) ‖z‖⁻¹ ‖z‖⁻¹ z z
  have e2 := pairing_smul (gm u) ‖z‖⁻¹ 1 z tip
  rw [one_smul, mul_one] at e2
  rw [e1, e2] at h3
  have hi := inv_pos.2 hn
  rcases lt_max_iff.1 h3 with h | h
  · exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1))
  · exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hi.le h2.le))

/-- sharper, scale-invariant version -/
theorem Om_ball' {δ : ℝ} (hδ : 0 < δ) : Om δ ⊆ Metric.ball 0 (10 * δ) := by
  intro z hz
  have h1 : ‖z + δ • tip‖ < 2 * tau (z + δ • tip) := hz.1
  have h2 := (norm_nonneg _).trans_lt hz.2
  have ht : tau (δ • tip) = 2 * δ := by simp [tau, tip]; ring
  have hn : ‖δ • tip‖ ≤ δ := by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    refine mul_le_of_le_one_right hδ.le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
    fin_cases i <;> simp [tip]
  rw [tau_add, ht] at h1
  rw [tau_sub, ht] at h2
  have h3 : ‖z‖ ≤ ‖z + δ • tip‖ + ‖δ • tip‖ := by
    simpa using norm_sub_le (z + δ • tip) (δ • tip)
  rw [mem_ball_zero_iff]; linarith

theorem ConeOK.mono {Ω Ω' : Set Pt} (h : Ω ⊆ Ω') (hc : ConeOK Ω') : ConeOK Ω :=
  fun u hu => hc u (h hu)

theorem exists_delta : ∃ δ > 0, ConeOK (Om δ) := by
  obtain ⟨r, hr, h⟩ := cone_near
  exact ⟨r / 10, by positivity, h.mono ((Om_ball' (by positivity)).trans
    (Metric.ball_subset_ball (by linarith)))⟩

theorem Dia_Om {δ : ℝ} {p q : Pt} (hp : p ∈ Om δ) (hq : q ∈ Om δ) : Dia p q ⊆ Om δ := by
  intro z hz
  have h1 : ‖z - p‖ ≤ 2 * tau (z - p) := hz.1
  have h2 : ‖q - z‖ ≤ 2 * tau (q - z) := hz.2
  have h3 : ‖p + δ • tip‖ < 2 * tau (p + δ • tip) := hp.1
  have h4 : ‖δ • tip - q‖ < 2 * tau (δ • tip - q) := hq.2
  constructor
  · have := norm_add_le (z - p) (p + δ • tip)
    rw [show z - p + (p + δ • tip) = z + δ • tip by abel] at this
    simp only [tau_sub, tau_add] at *; linarith
  · have := norm_add_le (q - z) (δ • tip - q)
    rw [show q - z + (δ • tip - q) = δ • tip - z by abel] at this
    simp only [tau_sub, tau_add] at *; linarith

/-- transfer to the subtype and the definitions of the statement -/
theorem hyperbolic_of {δ : ℝ} [Nonempty (Om δ)] (hc : ConeOK (Om δ)) (hloc : LocalClosed (Om δ))
    (htip : ∀ u ∈ Om δ, pairing (gm u) tip tip < 0) :
    GloballyHyperbolic (fun _ : Om δ => ch (Om_open δ)) (fun _ => gm) := by
  have harc : ∀ p q : Om δ, FutureArc (fun _ : Om δ => ch (Om_open δ)) (fun _ => gm)
      (fun _ _ => tip) p q ↔ Arc (Om δ) p.1 q.1 := by
    intro p q
    constructor
    · rintro ⟨_, c, h0, h1, h⟩
      have hm : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Om δ := fun t ht => by simpa using (h t ht).1
      refine ⟨c, ?_, ?_, fun t ht => ⟨hm t ht, (h t ht).2⟩⟩
      · rw [← h0, ch_symm _ (hm 0 (by simp))]
      · rw [← h1, ch_symm _ (hm 1 (by simp))]
    · rintro ⟨c, h0, h1, h⟩
      refine ⟨p, c, ?_, ?_, fun t ht => ⟨by simpa using (h t ht).1, (h t ht).2⟩⟩
      · rw [ch_symm _ (h 0 (by simp)).1]; exact Subtype.ext h0
      · rw [ch_symm _ (h 1 (by simp)).1]; exact Subtype.ext h1
  have hJ : ∀ p q : Om δ, Relation.ReflTransGen (FutureArc (fun _ : Om δ => ch (Om_open δ))
      (fun _ => gm) (fun _ _ => tip)) p q ↔ J (Om δ) p.1 q.1 := by
    intro p q
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.tail ((harc _ _).1 hbc)
    · obtain ⟨q, hq⟩ := q
      intro h
      change J (Om δ) p.1 q at h
      induction h with
      | refl => exact .refl
      | @tail b d hpb hbc ih =>
        have hb : b ∈ Om δ := by
          obtain ⟨c, h0, _, h⟩ := hbc
          exact h0 ▸ (h 0 (by simp)).1
        exact (ih hb).tail ((harc ⟨b, hb⟩ ⟨d, hq⟩).2 hbc)
  refine ⟨fun _ _ => tip, const_field _ tip, fun p => htip p.1 p.2, ?_, ?_⟩
  · intro p q h1 h2
    have c1 := J_cone hc ((hJ _ _).1 h1)
    have c2 := J_cone hc ((hJ _ _).1 h2)
    have t1 : ‖q.1 - p.1‖ ≤ 2 * tau (q.1 - p.1) := c1
    have t2 := Cone.tau_nonneg c2
    rw [tau_sub] at t1 t2
    have : ‖q.1 - p.1‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
  · intro p q
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have : Subtype.val '' {z : Om δ | Relation.ReflTransGen (FutureArc (fun _ : Om δ => ch (Om_open δ))
        (fun _ => gm) (fun _ _ => tip)) p z ∧ Relation.ReflTransGen (FutureArc
        (fun _ : Om δ => ch (Om_open δ)) (fun _ => gm) (fun _ _ => tip)) z q} =
        {z | J (Om δ) p.1 z ∧ J (Om δ) z q.1} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(hJ _ _).1 hy.1, (hJ _ _).1 hy.2⟩
      · intro hz
        have hm : z ∈ Om δ := Dia_Om p.2 q.2 ⟨J_cone hc hz.1, J_cone hc hz.2⟩
        exact ⟨⟨z, hm⟩, ⟨(hJ p ⟨z, hm⟩).2 hz.1, (hJ ⟨z, hm⟩ q).2 hz.2⟩, rfl⟩
    rw [this]
    exact diamond_compact hc hloc (Dia_Om p.2 q.2)

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

theorem exists_delta' : ∃ δ > 0, ConeOK (Om δ) ∧ ∀ u ∈ Om δ, pairing (gm u) tip tip < 0 := by
  obtain ⟨r, hr, h⟩ := cone_near
  have hc : Continuous fun u : Pt => pairing (gm u) tip tip :=
    pairing_cont.comp (f := fun u : Pt => (u, tip, tip)) (by fun_prop)
  have h0 : pairing (gm 0) tip tip < 0 := by
    rw [gm_nonpos (show (0 : Pt) 0 ≤ 0 from le_rfl), mink_pair]; simp [tip]
  obtain ⟨r', hr', h'⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.continuousAt.eventually_lt_const h0)
  have hm : 0 < min r r' := lt_min hr hr'
  have hsub : Om (min r r' / 10) ⊆ Metric.ball 0 (min r r') :=
    (Om_ball' (by positivity)).trans (Metric.ball_subset_ball (by linarith))
  exact ⟨min r r' / 10, by positivity,
    h.mono (hsub.trans (Metric.ball_subset_ball (min_le_left _ _))),
    fun u hu => h' u (Metric.ball_subset_ball (min_le_right _ _) (hsub hu))⟩

theorem pairing_symm' (u x y : Pt) : pairing (gm u) x y = pairing (gm u) y x := by
  unfold pairing
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [gm_symm]; ring

/-- reversed Cauchy–Schwarz in a frame: two causal vectors in the same time cone -/
theorem frame_neg {a b : ℝ} {x y : Fin 3 → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : ∑ i, x i * x i < a * a) (hy : ∑ i, y i * y i ≤ b * b) : -a * b + ∑ i, x i * y i < 0 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [← pow_two] at hx hy
  have hY : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : (∑ i, x i * y i) ^ 2 < (a * b) ^ 2 := by
    calc (∑ i, x i * y i) ^ 2 ≤ (∑ i, x i ^ 2) * ∑ i, y i ^ 2 := hcs
      _ ≤ (∑ i, x i ^ 2) * b ^ 2 := mul_le_mul_of_nonneg_left hy
          (Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ < a ^ 2 * b ^ 2 := mul_lt_mul_of_pos_right hx (by positivity)
      _ = (a * b) ^ 2 := by ring
  have := abs_lt_of_sq_lt_sq h1 (by positivity)
  linarith [(abs_lt.1 this).2]

/-- same-cone statement in a frame, reference vector `(t, T)` with `t > 0` -/
theorem frame_cone {a b t : ℝ} {x y T : Fin 3 → ℝ} (ht : 0 < t) (hT : ∑ i, T i * T i < t * t)
    (hx : ∑ i, x i * x i < a * a) (hxT : -a * t + ∑ i, x i * T i < 0)
    (hy : ∑ i, y i * y i ≤ b * b) (hyT : -b * t + ∑ i, y i * T i < 0) :
    -a * b + ∑ i, x i * y i < 0 := by
  have key : ∀ (c : ℝ) (z : Fin 3 → ℝ), ∑ i, z i * z i ≤ c * c → -c * t + ∑ i, z i * T i < 0 →
      0 < c := by
    intro c z hz hzT
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h | h
    · have := frame_neg (x := T) (y := fun i => -z i) ht (neg_pos.2 h) hT (by simpa using hz)
      have e : ∑ i, T i * -z i = -∑ i, z i * T i := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e] at this; linarith
    · subst h
      have h0 : ∑ i, z i * z i = 0 :=
        le_antisymm (by simpa using hz) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      have h1 : ∀ i, z i = 0 := fun i => mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h0 i (Finset.mem_univ i))
      simp [h1] at hzT
  exact frame_neg (key a x hx.le hxT) (key b y hy hyT) hx hy

/-- two future vectors, the first timelike, have negative product -/
theorem cone_neg {u T x y : Pt} (hT : pairing (gm u) T T < 0) (hx : pairing (gm u) x x < 0)
    (hxT : pairing (gm u) x T < 0) (hy : pairing (gm u) y y ≤ 0) (hyT : pairing (gm u) y T < 0) :
    pairing (gm u) x y < 0 := by
  obtain ⟨B, hB⟩ := gm_index u
  have hp : ∀ v z, pairing (gm u) v z = -(B v 0) * B z 0 + ∑ i : Fin 3, B v i.succ * B z i.succ := hB
  rw [hp] at *
  rcases lt_trichotomy (B T 0) 0 with h | h | h
  · have := frame_cone (a := -(B x 0)) (b := -(B y 0)) (t := -(B T 0)) (x := fun i => -(B x i.succ))
      (y := fun i => -(B y i.succ)) (T := fun i => -(B T i.succ)) (neg_pos.2 h)
      (by simp only [neg_mul_neg]; linarith) (by simp only [neg_mul_neg]; linarith)
      (by simp only [neg_mul_neg]; linarith) (by simp only [neg_mul_neg]; linarith)
      (by simp only [neg_mul_neg]; linarith)
    simp only [neg_mul_neg] at this; linarith
  · rw [h] at hT
    have : 0 ≤ ∑ i : Fin 3, B T i.succ * B T i.succ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  · exact frame_cone h (by linarith) (by linarith) hxT (by linarith) hyT

/-- a nonzero causal vector is never orthogonal to a timelike one -/
theorem causal_ne {u T y : Pt} (hT : pairing (gm u) T T < 0) (hy : pairing (gm u) y y ≤ 0)
    (h0 : y ≠ 0) : pairing (gm u) y T ≠ 0 := by
  intro h
  -- `T + s y` would contradict the signature: work in the frame
  obtain ⟨B, hB⟩ := gm_index u
  have hp : ∀ v z, pairing (gm u) v z = -(B v 0) * B z 0 + ∑ i : Fin 3, B v i.succ * B z i.succ := hB
  rw [hp] at hT hy h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 3 => B y i.succ)
    (fun i : Fin 3 => B T i.succ)
  simp only [pow_two] at hcs
  have hb : B y 0 ≠ 0 := by
    intro hb
    rw [hb] at hy
    have h1 : ∑ i : Fin 3, B y i.succ * B y i.succ = 0 := le_antisymm (by linarith)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have h2 : ∀ i : Fin 3, B y i.succ = 0 := fun i => mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h1 i (Finset.mem_univ i))
    exact h0 (B.injective (by rw [map_zero]; funext k; exact Fin.cases hb h2 k))
  have h3 : ∑ i : Fin 3, B y i.succ * B T i.succ = B y 0 * B T 0 := by linarith
  rw [h3] at hcs
  have h4 : 0 < B y 0 * B y 0 := mul_self_pos.2 hb
  have h5 : 0 ≤ ∑ i : Fin 3, B T i.succ * B T i.succ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right (show ∑ i : Fin 3, B y i.succ * B y i.succ ≤ B y 0 * B y 0 by linarith) h5,
    mul_lt_mul_of_pos_left (show ∑ i : Fin 3, B T i.succ * B T i.succ < B T 0 * B T 0 by linarith) h4]

/-- the geodesic spray -/
def spray (z : Pt × Pt) : Pt × Pt :=
  (z.2, fun k => -∑ i, ∑ j, RicPB.christoffel Gc Gi k i j z.1 * z.2 i * z.2 j)

theorem chr_smooth (k i j : Fin 4) : ContDiff ℝ ∞ (RicPB.christoffel Gc Gi k i j) := by
  have hp : ∀ m a b, ContDiff ℝ ∞ (RicPB.pderiv m (Gc a b)) := fun m a b =>
    contDiff_iff_contDiffAt.2 fun x =>
      RicPB.contDiffAt_pderiv (m := ∞) (n := ∞) (gm_smooth a b).contDiffAt (by simp)
  unfold RicPB.christoffel
  exact contDiff_const.mul (ContDiff.sum fun l _ =>
    (Gi_smooth k l).mul (((hp _ _ _).add (hp _ _ _)).sub (hp _ _ _)))

theorem spray_smooth : ContDiff ℝ ∞ spray := by
  have h2 : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Pt × Pt => z.2 i) := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  refine contDiff_snd.prodMk (contDiff_pi.2 fun k => (ContDiff.sum fun i _ =>
    ContDiff.sum fun j _ => ?_).neg)
  exact (((chr_smooth k i j).comp contDiff_fst).mul (h2 i)).mul (h2 j)

/-- smooth local geodesic flow near a zero vector -/
theorem geodesic_flow (x₀ : Pt) : ∃ ε > (0 : ℝ), ∃ (V : Set (Pt × Pt)) (Φ : (Pt × Pt) × ℝ → Pt × Pt),
    IsOpen V ∧ (x₀, 0) ∈ V ∧ ContDiffOn ℝ ∞ Φ (V ×ˢ Ioo (-ε) ε) ∧ (∀ z ∈ V, Φ (z, 0) = z) ∧
    ∀ z ∈ V, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => Φ (z, s)) (spray (Φ (z, t))) t := by
  obtain ⟨ε, hε, V, Φ, h1, h2, -, h3, h4, -, h5⟩ :=
    OAI.Analysis.ODE.SmoothFlow.exists_smooth_local_flow isOpen_univ spray spray_smooth.contDiffOn
      (mem_univ (x₀, (0 : Pt)))
  exact ⟨ε, hε, V, Φ, h1, h2, h3, h4, h5⟩

/-- lowering the index of the Christoffel symbols -/
theorem chr_lower (x : Pt) (j i l : Fin 4) :
    ∑ k, gm x k j * RicPB.christoffel Gc Gi k i l x =
      (RicPB.pderiv i (Gc l j) x + RicPB.pderiv l (Gc i j) x - RicPB.pderiv j (Gc i l) x) / 2 := by
  have hinv : ∀ m, ∑ k, gm x k j * Gi k m x = if j = m then 1 else 0 := fun m => by
    have := (smoothMetric x).inv_r.self_of_nhds j m
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [gm_symm]; rfl
  calc ∑ k, gm x k j * RicPB.christoffel Gc Gi k i l x
      = ∑ m, (∑ k, gm x k j * Gi k m x) * ((RicPB.pderiv i (Gc l m) x +
          RicPB.pderiv l (Gc i m) x - RicPB.pderiv m (Gc i l) x) / 2) := by
        simp only [RicPB.christoffel, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by simp [hinv]

/-- Euler–Lagrange form of the geodesic equation -/
theorem spray_EL (z : Pt × Pt) (β : Pt) :
    pairing (gm z.1) (spray z).2 β +
      ∑ k, ∑ i, ∑ j, RicPB.pderiv k (Gc i j) z.1 * z.2 k * z.2 i * β j =
    (∑ k, ∑ i, ∑ j, RicPB.pderiv k (Gc i j) z.1 * β k * z.2 i * z.2 j) / 2 := by
  have h : pairing (gm z.1) (spray z).2 β = -∑ j, ∑ i, ∑ l, ((RicPB.pderiv i (Gc l j) z.1 +
      RicPB.pderiv l (Gc i j) z.1 - RicPB.pderiv j (Gc i l) z.1) / 2) * z.2 i * z.2 l * β j := by
    simp only [← chr_lower, pairing, spray, Finset.sum_mul, Finset.mul_sum, neg_mul, mul_neg,
      Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  generalize z.2 = v
  generalize hP : (fun k i j => RicPB.pderiv k (Gc i j) z.1) = P
  have hP' : ∀ k i j, RicPB.pderiv k (Gc i j) z.1 = P k i j := fun k i j => by rw [← hP]
  simp only [hP', Fin.sum_univ_four]
  ring

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

theorem fderiv_sum {f : Pt → ℝ} (x v : Pt) :
    fderiv ℝ f x v = ∑ k, RicPB.pderiv k f x * v k := by
  conv_lhs => rw [RicPB.e4_eq_sum_eBasis v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-- `∂_c g (a, b)` -/
def dG (x c a b : Pt) : ℝ := ∑ k, ∑ i, ∑ j, RicPB.pderiv k (Gc i j) x * c k * a i * b j

theorem pairing_deriv {X A B : ℝ → Pt} {X' A' B' : Pt} {t : ℝ} (hX : HasDerivAt X X' t)
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => pairing (gm (X s)) (A s) (B s))
      (dG (X t) X' (A t) (B t) + pairing (gm (X t)) A' (B t) + pairing (gm (X t)) (A t) B') t := by
  have hg : ∀ i j, HasDerivAt (fun s => gm (X s) i j)
      (∑ k, RicPB.pderiv k (Gc i j) (X t) * X' k) t := fun i j => by
    rw [← fderiv_sum]
    exact (((gm_smooth i j).differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hX
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 4) _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin 4) _ =>
      ((hg i j).fun_mul (hasDerivAt_pi.1 hA i)).fun_mul (hasDerivAt_pi.1 hB j)
  refine h.congr_deriv ?_
  have e : dG (X t) X' (A t) (B t) =
      ∑ i, ∑ j, (∑ k, RicPB.pderiv k (Gc i j) (X t) * X' k) * A t i * B t j := by
    simp only [dG, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [e]
  simp only [pairing, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem spray_dG (z : Pt × Pt) (β : Pt) :
    pairing (gm z.1) (spray z).2 β + dG z.1 z.2 z.2 β = dG z.1 β z.2 z.2 / 2 := spray_EL z β

/-- energy is constant along geodesics -/
theorem energy_deriv {Z : ℝ → Pt × Pt} {t : ℝ} (hZ : HasDerivAt Z (spray (Z t)) t) :
    HasDerivAt (fun s => pairing (gm (Z s).1) (Z s).2 (Z s).2) 0 t := by
  have h1 : HasDerivAt (fun s => (Z s).1) (Z t).2 t := hZ.fst
  have h2 : HasDerivAt (fun s => (Z s).2) (spray (Z t)).2 t := hZ.snd
  refine (pairing_deriv h1 h2 h2).congr_deriv ?_
  have := spray_dG (Z t) (Z t).2
  rw [pairing_symm' _ (Z t).2 (spray (Z t)).2]
  linarith

/-- Gauss lemma, differential form: `ξ` a variation of position, `η` its velocity -/
theorem gauss_deriv {Z : ℝ → Pt × Pt} {ξ : ℝ → Pt} {η : Pt} {t : ℝ}
    (hZ : HasDerivAt Z (spray (Z t)) t) (hξ : HasDerivAt ξ η t) :
    HasDerivAt (fun s => pairing (gm (Z s).1) (Z s).2 (ξ s))
      (dG (Z t).1 (ξ t) (Z t).2 (Z t).2 / 2 + pairing (gm (Z t).1) (Z t).2 η) t := by
  refine (pairing_deriv hZ.fst hZ.snd hξ).congr_deriv ?_
  rw [← spray_dG]
  show dG (Z t).1 (Z t).2 (Z t).2 (ξ t) + pairing (gm (Z t).1) (spray (Z t)).2 (ξ t) + _ = _
  ring

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

/-- step 4: along a causal arc `c`, the radial velocity `P t` stays future timelike.
`q` is the squared geodesic distance, `q' = κ g(P, c')` is the Gauss lemma. -/
theorem stay_timelike {c P : ℝ → Pt} {q : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt c t ∧ pairing (gm (c t)) (deriv c t) (deriv c t) ≤ 0 ∧
      pairing (gm (c t)) (deriv c t) tip < 0)
    (htip : ∀ t ∈ Icc (0 : ℝ) 1, pairing (gm (c t)) tip tip < 0)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt P t)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q (κ * pairing (gm (c t)) (P t) (deriv c t)) t)
    (hqP : ∀ t ∈ Icc (0 : ℝ) 1, q t = pairing (gm (c t)) (P t) (P t))
    (h0 : q 0 < 0) (h0' : pairing (gm (c 0)) (P 0) tip < 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, q t < 0 ∧ pairing (gm (c t)) (P t) tip < 0 := by
  let f : ℝ → ℝ := fun t => pairing (gm (c t)) (P t) tip
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt f t := fun t ht =>
    pairing_cont.continuousAt.comp (f := fun t => (c t, P t, tip))
      ((hc t ht).1.prodMk ((hP t ht).prodMk continuousAt_const))
  have good : ∀ t ∈ Icc (0 : ℝ) 1, q t ≤ q 0 → f t ≤ 0 → q t < 0 ∧ f t < 0 := by
    intro t ht h1 h2
    have h3 : q t < 0 := h1.trans_lt h0
    have h4 : pairing (gm (c t)) (P t) (P t) < 0 := hqP t ht ▸ h3
    have h5 : P t ≠ 0 := by
      intro h; rw [h] at h4; simp [pairing] at h4
    exact ⟨h3, lt_of_le_of_ne h2 (causal_ne (htip t ht) h4.le h5)⟩
  have hsub : Icc (0 : ℝ) 1 ⊆ {t | q t ≤ q 0 ∧ f t ≤ 0} := by
    have hqc : ContinuousOn q (Icc 0 1) := fun t ht => (hq t ht).continuousAt.continuousWithinAt
    have hfc : ContinuousOn f (Icc 0 1) := fun t ht => (hf t ht).continuousWithinAt
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ⟨le_rfl, h0'.le⟩ ?_
    · have h1 := hqc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := q 0))
      have h2 := hfc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      convert h1.inter h2 using 1
      ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic]; tauto
    · rintro x ⟨⟨hx1, hx2⟩, hx⟩ y hy
      have hx' : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx
      obtain ⟨g1, g2⟩ := good x hx' hx1 hx2
      have hev : ∀ᶠ s in 𝓝 x, q s < 0 ∧ f s < 0 :=
        ((hq x hx').continuousAt.eventually_lt_const g1).and ((hf x hx').eventually_lt_const g2)
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
      obtain ⟨z, hz1, hz2⟩ := exists_between (show x < min (min y 1) (x + r) from
        lt_min (lt_min hy hx.2) (by linarith))
      have hzy : z < y := hz2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hz1' : z < 1 := hz2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hzr : z < x + r := hz2.trans_le (min_le_right _ _)
      have hin : ∀ s ∈ Icc x z, s ∈ Icc (0 : ℝ) 1 ∧ q s < 0 ∧ f s < 0 := fun s hs =>
        ⟨⟨hx.1.trans hs.1, hs.2.trans hz1'.le⟩, hball s (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])⟩
      have hanti : AntitoneOn q (Icc x z) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x z)
          (fun s hs => (hq s (hin s hs).1).continuousAt.continuousWithinAt)
          (fun s hs => (hq s (hin s (interior_subset hs)).1).differentiableAt.differentiableWithinAt)
          fun s hs => ?_
        obtain ⟨hs1, hs2, hs3⟩ := hin s (interior_subset hs)
        rw [(hq s hs1).deriv]
        exact (mul_neg_of_pos_of_neg hκ (cone_neg (htip s hs1) (hqP s hs1 ▸ hs2) hs3
          (hc s hs1).2.1 (hc s hs1).2.2)).le
      have hzz := hin z (right_mem_Icc.2 hz1.le)
      exact ⟨z, ⟨(hanti (left_mem_Icc.2 hz1.le) (right_mem_Icc.2 hz1.le) hz1.le).trans hx1,
        hzz.2.2.le⟩, hz1, hzy.le⟩
  exact fun t ht => good t ht (hsub ht).1 (hsub ht).2

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

/-- future timelike vector at `u` -/
def FT (u z : Pt) : Prop := pairing (gm u) z z < 0 ∧ pairing (gm u) z tip < 0

/-- What the exponential map has to provide on a normal neighbourhood `V`:
`v a b` is the initial velocity of the geodesic from `a` to `b`, `p a b` its final velocity. -/
structure NormalNbhd (Ω V : Set Pt) (v p : Pt → Pt → Pt) (κ : ℝ) : Prop where
  isOpen : IsOpen V
  kpos : 0 < κ
  cont_v : ∀ a ∈ V, ∀ b ∈ V, ContinuousAt (fun z : Pt × Pt => v z.1 z.2) (a, b)
  cont_p : ∀ a ∈ V, ∀ b ∈ V, ContinuousAt (fun b => p a b) b
  gauss : ∀ a ∈ V, ∀ b ∈ V, ∃ L : Pt →L[ℝ] ℝ,
    HasFDerivAt (fun b => pairing (gm a) (v a b) (v a b)) L b ∧
      ∀ β, L β = κ * pairing (gm b) (p a b) β
  energy : ∀ a ∈ V, ∀ b ∈ V, pairing (gm a) (v a b) (v a b) = pairing (gm b) (p a b) (p a b)
  sign : ∀ a ∈ V, ∀ b ∈ V, pairing (gm a) (v a b) (v a b) < 0 →
    (pairing (gm a) (v a b) tip < 0 ↔ pairing (gm b) (p a b) tip < 0)
  start : ∀ a ∈ V, ∀ᶠ r : ℝ in 𝓝[>] 0, a - r • tip ∈ V ∧ FT (a - r • tip) (v (a - r • tip) a)
  zero : ∀ a ∈ V, ∀ b ∈ V, v a b = 0 → a = b
  arc : ∀ a ∈ V, ∀ b ∈ V, pairing (gm a) (v a b) (v a b) ≤ 0 → pairing (gm a) (v a b) tip < 0 →
    Arc Ω a b

theorem chain_FT {Ω V : Set Pt} {v p : Pt → Pt → Pt} {κ : ℝ} (h : NormalNbhd Ω V v p κ)
    (htip : ∀ u ∈ V, pairing (gm u) tip tip < 0) {o a b : Pt} (ho : o ∈ V) (ha : a ∈ V)
    (hab : J V a b) (h0 : FT o (v o a)) : b ∈ V ∧ FT o (v o b) := by
  induction hab with
  | refl => exact ⟨ha, h0⟩
  | tail _ hbc ih =>
    obtain ⟨hbV, h1, h2⟩ := ih
    obtain ⟨c, rfl, rfl, hc⟩ := hbc
    have hcV : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ V := fun t ht => (hc t ht).1
    have hst := stay_timelike (c := c) (P := fun t => p o (c t))
      (q := fun t => pairing (gm o) (v o (c t)) (v o (c t))) h.kpos
      (fun t ht => ⟨(hc t ht).2.1.continuousAt, (hc t ht).2.2⟩) (fun t ht => htip _ (hcV t ht))
      (fun t ht => (h.cont_p o ho _ (hcV t ht)).comp (hc t ht).2.1.continuousAt)
      (fun t ht => by
        obtain ⟨L, hL, hLβ⟩ := h.gauss o ho _ (hcV t ht)
        have := hL.comp_hasDerivAt t (((hc t ht).2.1.differentiableAt (by simp)).hasDerivAt)
        rwa [hLβ] at this)
      (fun t ht => h.energy o ho _ (hcV t ht)) h1 ((h.sign o ho _ hbV h1).1 h2) 1 (by simp)
    exact ⟨hcV 1 (by simp), hst.1, (h.sign o ho _ (hcV 1 (by simp)) hst.1).2 hst.2⟩

theorem local_closed_of {Ω : Set Pt} (htip : ∀ u ∈ Ω, pairing (gm u) tip tip < 0)
    (h : ∀ x ∈ Ω, ∃ V ⊆ Ω, x ∈ V ∧ ∃ v p κ, NormalNbhd Ω V v p κ) : LocalClosed Ω := by
  intro x hx
  obtain ⟨V, hVΩ, hxV, v, p, κ, hN⟩ := h x hx
  refine ⟨V, hN.isOpen, hxV, fun a ha b hb hcl => ?_⟩
  have hct : ∀ a ∈ V, ∀ b ∈ V, ∀ T : Pt × Pt → Pt, ContinuousAt T (a, b) → ContinuousAt
      (fun z : Pt × Pt => pairing (gm z.1) (v z.1 z.2) (T z)) (a, b) := fun a ha b hb T hT =>
    pairing_cont.continuousAt.comp (f := fun z : Pt × Pt => (z.1, v z.1 z.2, T z))
      (continuousAt_fst.prodMk ((hN.cont_v a ha b hb).prodMk hT))
  -- chains inside `V` have causal initial velocity
  have hJ : ∀ a ∈ V, ∀ b ∈ V, J V a b →
      pairing (gm a) (v a b) (v a b) ≤ 0 ∧ pairing (gm a) (v a b) tip ≤ 0 := by
    intro a ha b hb hab
    have hl : Tendsto (fun r : ℝ => (a - r • tip, b)) (𝓝[>] 0) (𝓝 (a, b)) := by
      have : Continuous fun r : ℝ => (a - r • tip, b) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, FT (a - r • tip) (v (a - r • tip) b) :=
      (hN.start a ha).mono fun r hr =>
        (chain_FT hN (fun u hu => htip u (hVΩ hu)) hr.1 ha hab hr.2).2
    exact ⟨le_of_tendsto ((hct a ha b hb _ (hN.cont_v a ha b hb)).tendsto.comp hl)
        (hev.mono fun r hr => hr.1.le),
      le_of_tendsto ((hct a ha b hb _ continuousAt_const).tendsto.comp hl)
        (hev.mono fun r hr => hr.2.le)⟩
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  have hev : ∀ᶠ n in atTop, (z n).1 ∈ V ∧ (z n).2 ∈ V :=
    hlim.eventually ((hN.isOpen.prod hN.isOpen).mem_nhds (show (a, b) ∈ V ×ˢ V from ⟨ha, hb⟩))
  have h1 : pairing (gm a) (v a b) (v a b) ≤ 0 :=
    le_of_tendsto ((hct a ha b hb _ (hN.cont_v a ha b hb)).tendsto.comp hlim)
      (hev.mono fun n hn => (hJ _ hn.1 _ hn.2 (hz n)).1)
  have h2 : pairing (gm a) (v a b) tip ≤ 0 :=
    le_of_tendsto ((hct a ha b hb _ continuousAt_const).tendsto.comp hlim)
      (hev.mono fun n hn => (hJ _ hn.1 _ hn.2 (hz n)).2)
  by_cases h0 : v a b = 0
  · rw [hN.zero a ha b hb h0]; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (hN.arc a ha b hb h1
      (lt_of_le_of_ne h2 (causal_ne (htip a (hVΩ ha)) h1 h0)))

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

theorem two_le_inf : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- a smooth local geodesic flow (output of `geodesic_flow`) -/
structure GFlow (W : Set (Pt × Pt)) (ε : ℝ) (Φ : (Pt × Pt) × ℝ → Pt × Pt) : Prop where
  W_open : IsOpen W
  smooth : ContDiffOn ℝ ∞ Φ (W ×ˢ Ioo (-ε) ε)
  init : ∀ z ∈ W, Φ (z, 0) = z
  ode : ∀ z ∈ W, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => Φ (z, s)) (spray (Φ (z, t))) t

variable {W : Set (Pt × Pt)} {ε : ℝ} {Φ : (Pt × Pt) × ℝ → Pt × Pt}

theorem GFlow.nhds (F : GFlow W ε Φ) {z : Pt × Pt} (hz : z ∈ W) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    W ×ˢ Ioo (-ε) ε ∈ 𝓝 (z, t) := (F.W_open.prod isOpen_Ioo).mem_nhds ⟨hz, ht⟩

theorem GFlow.cda (F : GFlow W ε Φ) {z : Pt × Pt} (hz : z ∈ W) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    ContDiffAt ℝ ∞ Φ (z, t) := F.smooth.contDiffAt (F.nhds hz ht)

/-- the variation equation, first order in time -/
theorem GFlow.variation (F : GFlow W ε Φ) {z : Pt × Pt} (hz : z ∈ W) {t : ℝ} (ht : t ∈ Ioo (-ε) ε)
    (h : Pt × Pt) : HasDerivAt (fun s => fderiv ℝ Φ (z, s) (h, 0))
      (fderiv ℝ spray (Φ (z, t)) (fderiv ℝ Φ (z, t) (h, 0))) t := by
  have hΦ := F.cda hz ht
  have hd : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (z, t)) (z, t) :=
    ((hΦ.fderiv_right (m := 1) (by rw [one_add_one_eq_two]; exact two_le_inf)).differentiableAt (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (z, s)) ((0 : Pt × Pt), (1 : ℝ)) t :=
    (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
  have h1 : HasDerivAt (fun s => fderiv ℝ Φ (z, s) (h, 0))
      (fderiv ℝ (fderiv ℝ Φ) (z, t) (0, 1) (h, 0)) t := by
    have := (hd.comp_hasDerivAt t hl).clm_apply (hasDerivAt_const t ((h, 0) : (Pt × Pt) × ℝ))
    simpa using this
  refine h1.congr_deriv ?_
  rw [(hΦ.isSymmSndFDerivAt (by simpa using two_le_inf)).eq]
  have h2 : HasFDerivAt (fun y => fderiv ℝ Φ y (0, 1))
      ((ContinuousLinearMap.apply ℝ (Pt × Pt) ((0, 1) : (Pt × Pt) × ℝ)).comp
        (fderiv ℝ (fderiv ℝ Φ) (z, t))) (z, t) :=
    (ContinuousLinearMap.apply ℝ (Pt × Pt) ((0, 1) : (Pt × Pt) × ℝ)).hasFDerivAt.comp _ hd
  have h3 : HasFDerivAt (fun y => spray (Φ y)) ((fderiv ℝ spray (Φ (z, t))).comp
      (fderiv ℝ Φ (z, t))) (z, t) :=
    ((spray_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp _
      (hΦ.differentiableAt (by simp)).hasFDerivAt
  have h4 : (fun y => fderiv ℝ Φ y (0, 1)) =ᶠ[𝓝 (z, t)] fun y => spray (Φ y) := by
    filter_upwards [F.nhds hz ht] with y hy
    have a1 : HasDerivAt (fun s : ℝ => (y.1, s)) ((0 : Pt × Pt), (1 : ℝ)) y.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have a2 : HasDerivAt (fun s : ℝ => Φ (y.1, s)) (fderiv ℝ Φ y (0, 1)) y.2 :=
      HasFDerivAt.comp_hasDerivAt (l := Φ) y.2
        ((F.cda hy.1 hy.2).differentiableAt (by simp)).hasFDerivAt a1
    exact a2.unique (F.ode _ hy.1 _ hy.2)
  have h5 := h2.unique (h3.congr_of_eventuallyEq h4)
  exact DFunLike.congr_fun h5 ((h, 0) : (Pt × Pt) × ℝ)

theorem GFlow.variation_zero (F : GFlow W ε Φ) (hε : 0 < ε) {z : Pt × Pt} (hz : z ∈ W)
    (h : Pt × Pt) : fderiv ℝ Φ (z, 0) (h, 0) = h := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have a1 : HasFDerivAt (fun y : Pt × Pt => (y, (0 : ℝ))) (ContinuousLinearMap.inl ℝ (Pt × Pt) ℝ) z :=
    (ContinuousLinearMap.inl ℝ (Pt × Pt) ℝ).hasFDerivAt
  have a2 : HasFDerivAt (fun y : Pt × Pt => Φ (y, 0)) ((fderiv ℝ Φ (z, 0)).comp
      (ContinuousLinearMap.inl ℝ (Pt × Pt) ℝ)) z :=
    HasFDerivAt.comp (g := Φ) z ((F.cda hz h0).differentiableAt (by simp)).hasFDerivAt a1
  have a3 : (fun y : Pt × Pt => Φ (y, 0)) =ᶠ[𝓝 z] id := by
    filter_upwards [F.W_open.mem_nhds hz] with y hy using F.init y hy
  exact DFunLike.congr_fun (a2.unique ((hasFDerivAt_id z).congr_of_eventuallyEq a3)) h

/-- a geodesic with zero velocity at one time is constant -/
theorem GFlow.stationary (F : GFlow W ε Φ) {z : Pt × Pt} (hz : z ∈ W) {s₀ t : ℝ}
    (hs : s₀ ∈ Ioo (-ε) ε) (ht : t ∈ Ioo (-ε) ε) (h0 : (Φ (z, s₀)).2 = 0) :
    Φ (z, t) = Φ (z, s₀) := by
  obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt (abs_lt.2 hs) (abs_lt.2 ht))
  have hs' := abs_lt.1 ((le_max_left _ _).trans_lt hr1)
  have ht' := abs_lt.1 ((le_max_right _ _).trans_lt hr1)
  have hsub : Icc (-r) r ⊆ Ioo (-ε) ε := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc : ContinuousOn (fun s => Φ (z, s)) (Icc (-r) r) := fun s hs =>
    (F.ode z hz s (hsub hs)).continuousAt.continuousWithinAt
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ := (spray_smooth.contDiffOn (s := Metric.closedBall (0 : Pt × Pt) R)).exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hmem : ∀ s ∈ Ioo (-r) r, Φ (z, s) ∈ Metric.closedBall (0 : Pt × Pt) R := fun s hs =>
    hR (mem_image_of_mem _ (Ioo_subset_Icc_self hs))
  have hsp : spray (Φ (z, s₀)) = 0 := by
    refine Prod.ext h0 (funext fun k => ?_)
    simp [spray, h0]
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => spray)
    (s := fun _ => Metric.closedBall (0 : Pt × Pt) R) (g := fun _ => Φ (z, s₀)) (fun _ _ => hK) hs'
    (fun s hs => ⟨F.ode z hz s (hsub (Ioo_subset_Icc_self hs)), hmem s hs⟩)
    (fun s _ => ⟨by rw [hsp]; exact hasDerivAt_const _ _, hmem _ hs'⟩) rfl ht'

theorem GFlow.zero (F : GFlow W ε Φ) (hε : 0 < ε) {a : Pt} (ha : (a, (0 : Pt)) ∈ W) {t : ℝ}
    (ht : t ∈ Ioo (-ε) ε) : Φ ((a, 0), t) = (a, 0) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  rw [F.stationary ha h0 ht (by rw [F.init _ ha]), F.init _ ha]

/-- energy -/
theorem GFlow.energy (F : GFlow W ε Φ) (hε : 0 < ε) {z : Pt × Pt} (hz : z ∈ W) {t : ℝ}
    (ht : t ∈ Ioo (-ε) ε) :
    pairing (gm (Φ (z, t)).1) (Φ (z, t)).2 (Φ (z, t)).2 = pairing (gm z.1) z.2 z.2 := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hd := fun s hs => energy_deriv (F.ode z hz s hs)
  have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht h0
  simpa only [F.init z hz] using this

/-- the linearised spray at a zero vector -/
theorem fderiv_spray_zero (a : Pt) (h : Pt × Pt) : fderiv ℝ spray (a, 0) h = (h.2, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => spray ((a, 0) + s • h)) (fderiv ℝ spray (a, 0) h) 0 := by
    have a1 : HasDerivAt (fun s : ℝ => ((a, 0) : Pt × Pt) + s • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add ((a, 0) : Pt × Pt)
    have a2 : HasFDerivAt spray (fderiv ℝ spray (a, 0)) (((a, 0) : Pt × Pt) + (0 : ℝ) • h) := by
      simpa using ((spray_smooth.differentiable (by simp)).differentiableAt (x := ((a, 0) : Pt × Pt))).hasFDerivAt
    exact a2.comp_hasDerivAt 0 a1
  refine h1.unique (HasDerivAt.prodMk ?_ (hasDerivAt_pi.2 fun k => ?_))
  · simpa using (hasDerivAt_id (0 : ℝ)).smul_const h.2
  · have hc : ∀ i j, DifferentiableAt ℝ (fun s : ℝ => RicPB.christoffel Gc Gi k i j (a + s • h.1)) 0 :=
      fun i j => (((chr_smooth k i j).differentiable (by simp)).differentiableAt).comp _ (by fun_prop)
    have hid := hasDerivAt_id (0 : ℝ)
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 4) _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin 4) _ =>
        (((hc i j).hasDerivAt.fun_mul (hid.mul_const (h.2 i))).fun_mul (hid.mul_const (h.2 j)))).fun_neg
    simpa using this

/-- derivative of the flow at a zero vector -/
theorem GFlow.fderiv_zero (F : GFlow W ε Φ) (hε : 0 < ε) {a : Pt} (ha : (a, (0 : Pt)) ∈ W) {t : ℝ}
    (ht : t ∈ Ioo (-ε) ε) (h : Pt × Pt) :
    fderiv ℝ Φ ((a, 0), t) (h, 0) = (h.1 + t • h.2, h.2) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hv' : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun s => fderiv ℝ Φ ((a, 0), s) (h, 0))
      ((fderiv ℝ Φ ((a, 0), s) (h, 0)).2, 0) s := fun s hs => by
    have := F.variation ha (t := s) hs h
    rwa [F.zero hε ha hs, fderiv_spray_zero] at this
  have hv2 : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun s => (fderiv ℝ Φ ((a, 0), s) (h, 0)).2) 0 s :=
    fun s hs => (hv' s hs).snd
  have hv1 : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun s => (fderiv ℝ Φ ((a, 0), s) (h, 0)).1)
      (fderiv ℝ Φ ((a, 0), s) (h, 0)).2 s := fun s hs => (hv' s hs).fst
  have e2 : ∀ s ∈ Ioo (-ε) ε, (fderiv ℝ Φ ((a, 0), s) (h, 0)).2 = h.2 := fun s hs => by
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hv2 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hv2 s hs).deriv) hs h0
    simpa only [F.variation_zero hε ha] using this
  have hw : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun s => (fderiv ℝ Φ ((a, 0), s) (h, 0)).1 - s • h.2)
      0 s := fun s hs => by
    refine ((hv1 s hs).sub ((hasDerivAt_id s).smul_const h.2)).congr_deriv ?_
    rw [e2 s hs, one_smul, sub_self]
  have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hw s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hw s hs).deriv) ht h0
  simp only [F.variation_zero hε ha, zero_smul, sub_zero] at this
  exact Prod.ext (by rw [← this]; simp) (e2 t ht)

/-- Gauss lemma -/
theorem GFlow.gauss (F : GFlow W ε Φ) (hε : 0 < ε) {z : Pt × Pt} (hz : z ∈ W) {t : ℝ}
    (ht : t ∈ Ioo (-ε) ε) (w' : Pt) :
    pairing (gm (Φ (z, t)).1) (Φ (z, t)).2 (fderiv ℝ Φ (z, t) ((0, w'), 0)).1 =
      t * pairing (gm z.1) z.2 w' := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  -- the derivative of the energy in the direction `w'`
  have key : ∀ s ∈ Ioo (-ε) ε, dG (Φ (z, s)).1 (fderiv ℝ Φ (z, s) ((0, w'), 0)).1 (Φ (z, s)).2 (Φ (z, s)).2
      + 2 * pairing (gm (Φ (z, s)).1) (Φ (z, s)).2 (fderiv ℝ Φ (z, s) ((0, w'), 0)).2 =
      2 * pairing (gm z.1) z.2 w' := by
    intro s hs
    have b1 : HasDerivAt (fun r : ℝ => z + r • ((0, w') : Pt × Pt)) (0, w') 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, w') : Pt × Pt)).const_add z
    have b2 : HasDerivAt (fun r : ℝ => (z + r • ((0, w') : Pt × Pt), s)) (((0, w') : Pt × Pt), (0 : ℝ)) 0 :=
      b1.prodMk (hasDerivAt_const _ _)
    have b3 : HasDerivAt (fun r : ℝ => Φ (z + r • ((0, w') : Pt × Pt), s))
        (fderiv ℝ Φ (z, s) ((0, w'), 0)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := Φ) (0 : ℝ) ?_ b2
      simpa using ((F.cda hz hs).differentiableAt (by simp)).hasFDerivAt
    have b4 := pairing_deriv b3.fst b3.snd b3.snd
    have b5 := pairing_deriv b1.fst b1.snd b1.snd
    have b6 : ∀ᶠ r : ℝ in 𝓝 0, z + r • ((0, w') : Pt × Pt) ∈ W :=
      b1.continuousAt.eventually (by simpa using F.W_open.mem_nhds hz)
    have b7 := b4.unique (b5.congr_of_eventuallyEq (b6.mono fun r hr => F.energy hε hr hs))
    simp only [zero_smul, add_zero] at b7
    rw [pairing_symm' _ (fderiv ℝ Φ (z, s) ((0, w'), 0)).2, pairing_symm' _ w'] at b7
    have b8 : dG z.1 0 z.2 z.2 = 0 := by simp [dG]
    rw [b8] at b7
    linarith
  have hv : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun s => (fderiv ℝ Φ (z, s) ((0, w'), 0)).1)
      (fderiv ℝ Φ (z, s) ((0, w'), 0)).2 s := fun s hs => by
    have c0 : HasDerivAt (fun s => (fderiv ℝ Φ (z, s) ((0, w'), 0)).1)
        (fderiv ℝ spray (Φ (z, s)) (fderiv ℝ Φ (z, s) ((0, w'), 0))).1 s := (F.variation hz hs (0, w')).fst
    refine c0.congr_deriv ?_
    have c1 : HasFDerivAt (fun y => (spray y).1) ((ContinuousLinearMap.fst ℝ Pt Pt).comp
        (fderiv ℝ spray (Φ (z, s)))) (Φ (z, s)) :=
      ((spray_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).fst
    have c2 : HasFDerivAt (fun y : Pt × Pt => (spray y).1) (ContinuousLinearMap.snd ℝ Pt Pt) (Φ (z, s)) :=
      hasFDerivAt_snd
    exact DFunLike.congr_fun (c1.unique c2) _
  have hw : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun s => pairing (gm (Φ (z, s)).1) (Φ (z, s)).2
      (fderiv ℝ Φ (z, s) ((0, w'), 0)).1 - s * pairing (gm z.1) z.2 w') 0 s := fun s hs => by
    refine ((gauss_deriv (F.ode z hz s hs) (hv s hs)).sub
      ((hasDerivAt_id s).mul_const (pairing (gm z.1) z.2 w'))).congr_deriv ?_
    have := key s hs
    linarith
  have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hw s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hw s hs).deriv) ht h0
  have e0 : pairing (gm z.1) z.2 (0 : Pt) = 0 := by simp [pairing]
  simp only [F.variation_zero hε hz, F.init z hz, e0, zero_mul, sub_zero] at this
  linarith

end
end KillingNull

namespace KillingNull
open OMA.S_mo_483282 Set Filter
open scoped ContDiff Topology

noncomputable section

variable {W : Set (Pt × Pt)} {ε : ℝ} {Φ : (Pt × Pt) × ℝ → Pt × Pt}

/-- `(α, ω) ↦ (α, α + τ ω)` -/
def shear (τ : ℝ) (hτ : τ ≠ 0) : (Pt × Pt) ≃L[ℝ] (Pt × Pt) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ Pt Pt).prod
      (ContinuousLinearMap.fst ℝ Pt Pt + τ • ContinuousLinearMap.snd ℝ Pt Pt))
    ((ContinuousLinearMap.fst ℝ Pt Pt).prod
      (τ⁻¹ • (ContinuousLinearMap.snd ℝ Pt Pt - ContinuousLinearMap.fst ℝ Pt Pt)))
    (fun h => Prod.ext rfl (by simp [smul_smul, inv_mul_cancel₀ hτ]))
    (fun h => Prod.ext rfl (by simp [smul_smul, mul_inv_cancel₀ hτ]))

/-- the inverse `σ (a, b) = (a, v a b)` of `(a, w) ↦ (a, exp_a (τ w))` -/
theorem GFlow.inverse (F : GFlow W ε Φ) (hε : 0 < ε) {x : Pt} (hx : (x, (0 : Pt)) ∈ W) {τ : ℝ}
    (hτ : 0 < τ) (hτI : τ ∈ Ioo (-ε) ε) : ∃ σ : Pt × Pt → Pt × Pt, ContDiffAt ℝ 1 σ (x, x) ∧
      σ (x, x) = (x, 0) ∧
      (∀ᶠ y in 𝓝 (x, x), σ y ∈ W ∧ (σ y).1 = y.1 ∧ (Φ (σ y, τ)).1 = y.2) ∧
      (∀ᶠ a in 𝓝 x, σ (a, a) = (a, 0)) ∧
      ∀ α : Pt, (fderiv ℝ σ (x, x) (α, 0)).2 = -(τ⁻¹ • α) := by
  let G : Pt × Pt → Pt × Pt := fun y => (y.1, (Φ (y, τ)).1)
  have hG0 : ∀ a, (a, (0 : Pt)) ∈ W → G (a, 0) = (a, a) := fun a ha => by
    simp only [G, F.zero hε ha hτI]
  have hin : ContDiff ℝ ∞ fun y : Pt × Pt => (y, τ) := contDiff_id.prodMk contDiff_const
  have hG : ContDiffAt ℝ ∞ G (x, 0) :=
    contDiffAt_fst.prodMk (contDiffAt_fst.comp _
      (ContDiffAt.comp (g := Φ) (f := fun y : Pt × Pt => (y, τ)) _ (F.cda hx hτI) hin.contDiffAt))
  have hG' : HasFDerivAt G (shear τ hτ.ne' : Pt × Pt →L[ℝ] Pt × Pt) (x, 0) := by
    have a1 : HasFDerivAt (fun y : Pt × Pt => (y, τ)) (ContinuousLinearMap.inl ℝ (Pt × Pt) ℝ) (x, 0) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have a2 : HasFDerivAt (fun y : Pt × Pt => Φ (y, τ)) ((fderiv ℝ Φ ((x, 0), τ)).comp
        (ContinuousLinearMap.inl ℝ (Pt × Pt) ℝ)) (x, 0) :=
      HasFDerivAt.comp (g := Φ) _ ((F.cda hx hτI).differentiableAt (by simp)).hasFDerivAt a1
    refine (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ a2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h => Prod.ext rfl ?_
    show (fderiv ℝ Φ ((x, 0), τ) (h, 0)).1 = h.1 + τ • h.2
    rw [F.fderiv_zero hε hx hτI]
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hG.toOpenPartialHomeomorph G hG' hn
  have hs : (x, (0 : Pt)) ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hG' hn
  have ht : (x, x) ∈ e.target := by
    have := hG.image_mem_toOpenPartialHomeomorph_target hG' hn
    rwa [hG0 x hx] at this
  have hσx : e.symm (x, x) = (x, 0) := by
    have := e.left_inv hs
    rwa [show e (x, 0) = (x, x) from hG0 x hx] at this
  have hd : HasFDerivAt e.symm ((shear τ hτ.ne').symm : Pt × Pt →L[ℝ] Pt × Pt) (x, x) :=
    e.hasFDerivAt_symm ht (by rw [hσx]; exact hG')
  refine ⟨e.symm, ?_, hσx, ?_, ?_, fun α => ?_⟩
  · exact (e.contDiffAt_symm ht (by rw [hσx]; exact hG') (by rw [hσx]; exact hG)).of_le
      (one_le_two.trans two_le_inf)
  · have h1 : ∀ᶠ y in 𝓝 (x, x), e.symm y ∈ W :=
      (e.symm.continuousAt ht).eventually (by rw [hσx]; exact F.W_open.mem_nhds hx)
    filter_upwards [h1, e.open_target.mem_nhds ht] with y hy hyt
    have h2 : G (e.symm y) = y := e.right_inv hyt
    exact ⟨hy, (Prod.ext_iff.1 h2).1, (Prod.ext_iff.1 h2).2⟩
  · have hc : ContinuousAt (fun a : Pt => (a, (0 : Pt))) x := by fun_prop
    filter_upwards [hc.eventually (F.W_open.mem_nhds hx), hc.eventually (e.open_source.mem_nhds hs)]
      with a ha has
    have := e.left_inv has
    rwa [show e (a, 0) = (a, a) from hG0 a ha] at this
  · rw [hd.fderiv]
    show τ⁻¹ • ((0 : Pt) - α) = _
    rw [zero_sub, smul_neg]

theorem FT_smul {u z : Pt} {r : ℝ} (hr : 0 < r) (h : FT u z) : FT u (r • z) := by
  refine ⟨?_, ?_⟩
  · rw [pairing_smul]; exact mul_neg_of_pos_of_neg (by positivity) h.1
  · have := pairing_smul (gm u) r 1 z tip
    rw [one_smul, mul_one] at this
    rw [this]; exact mul_neg_of_pos_of_neg hr h.2

theorem FT_ev {α : Type*} {l : Filter α} {u z : α → Pt} {u₀ z₀ : Pt} (hu : Tendsto u l (𝓝 u₀))
    (hz : Tendsto z l (𝓝 z₀)) (h : FT u₀ z₀) : ∀ᶠ i in l, FT (u i) (z i) := by
  have h1 : Tendsto (fun i => pairing (gm (u i)) (z i) (z i)) l (𝓝 (pairing (gm u₀) z₀ z₀)) :=
    Tendsto.comp (g := fun z : Pt × Pt × Pt => pairing (gm z.1) z.2.1 z.2.2)
      (f := fun i => (u i, z i, z i)) (pairing_cont.tendsto (u₀, z₀, z₀))
      (hu.prodMk_nhds (hz.prodMk_nhds hz))
  have h2 : Tendsto (fun i => pairing (gm (u i)) (z i) tip) l (𝓝 (pairing (gm u₀) z₀ tip)) :=
    Tendsto.comp (g := fun z : Pt × Pt × Pt => pairing (gm z.1) z.2.1 z.2.2)
      (f := fun i => (u i, z i, tip)) (pairing_cont.tendsto (u₀, z₀, tip))
      (hu.prodMk_nhds (hz.prodMk_nhds tendsto_const_nhds))
  exact (h1.eventually_lt_const h.1).and (h2.eventually_lt_const h.2)

/-- a causal geodesic keeps its time orientation -/
theorem GFlow.sign (F : GFlow W ε Φ) (hε : 0 < ε) {Ω : Set Pt}
    (htip : ∀ u ∈ Ω, pairing (gm u) tip tip < 0) {z : Pt × Pt} (hz : z ∈ W) {τ : ℝ}
    (hI : Icc 0 τ ⊆ Ioo (-ε) ε) (hΩ : ∀ s ∈ Icc (0 : ℝ) τ, (Φ (z, s)).1 ∈ Ω)
    (hE : pairing (gm z.1) z.2 z.2 ≤ 0) (h0 : z.2 ≠ 0) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    pairing (gm z.1) z.2 tip < 0 ↔ pairing (gm (Φ (z, s)).1) (Φ (z, s)).2 tip < 0 := by
  have h00 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hs.1.trans hs.2⟩
  let f : ℝ → ℝ := fun s => pairing (gm (Φ (z, s)).1) (Φ (z, s)).2 tip
  have hf : ContinuousOn f (Icc 0 τ) := fun s hs => by
    have hc := (F.ode z hz s (hI hs)).continuousAt
    exact (pairing_cont.continuousAt.comp (f := fun s => ((Φ (z, s)).1, (Φ (z, s)).2, tip))
      (hc.fst.prodMk (hc.snd.prodMk continuousAt_const))).continuousWithinAt
  have hne : ∀ s ∈ Icc 0 τ, f s ≠ 0 := fun s hs => by
    refine causal_ne (htip _ (hΩ s hs)) ?_ fun h => h0 ?_
    · rw [F.energy hε hz (hI hs)]; exact hE
    · have := F.stationary hz (hI hs) (hI h00) h
      rw [F.init z hz] at this
      rw [this]; exact h
  have e0 : pairing (gm z.1) z.2 tip = f 0 := by simp only [f, F.init z hz]
  rw [e0]
  change f 0 < 0 ↔ f s < 0
  constructor
  · intro h
    by_contra h'
    obtain ⟨r, hr, hr'⟩ := isPreconnected_Icc.intermediate_value h00 hs hf ⟨h.le, not_lt.1 h'⟩
    exact hne r hr hr'
  · intro h
    by_contra h'
    obtain ⟨r, hr, hr'⟩ := isPreconnected_Icc.intermediate_value hs h00 hf ⟨h.le, not_lt.1 h'⟩
    exact hne r hr hr'

/-- the geodesic from `z.1` with velocity `z.2`, reparametrised on `[0, 1]` -/
theorem GFlow.arc (F : GFlow W ε Φ) (hε : 0 < ε) {Ω : Set Pt}
    (htip : ∀ u ∈ Ω, pairing (gm u) tip tip < 0) {z : Pt × Pt} (hz : z ∈ W) {τ : ℝ} (hτ : 0 < τ)
    (hI : Icc 0 τ ⊆ Ioo (-ε) ε) (hΩ : ∀ s ∈ Icc (0 : ℝ) τ, (Φ (z, s)).1 ∈ Ω)
    (hE : pairing (gm z.1) z.2 z.2 ≤ 0) (hT : pairing (gm z.1) z.2 tip < 0) :
    Arc Ω z.1 (Φ (z, τ)).1 := by
  have h0 : z.2 ≠ 0 := by intro h; rw [h] at hT; simp [pairing] at hT
  refine ⟨fun t => (Φ (z, τ * t)).1, by simp [F.init z hz], by simp, fun t ht => ?_⟩
  have hs : τ * t ∈ Icc 0 τ := ⟨mul_nonneg hτ.le ht.1, by nlinarith [ht.2]⟩
  have hd : HasDerivAt (fun t => (Φ (z, τ * t)).1) (τ • (Φ (z, τ * t)).2) t := by
    have a1 : HasDerivAt (fun t : ℝ => τ * t) τ t := by simpa using (hasDerivAt_id t).const_mul τ
    have a2 : HasDerivAt (fun s => (Φ (z, s)).1) (Φ (z, τ * t)).2 (τ * t) := (F.ode z hz _ (hI hs)).fst
    exact a2.scomp t a1
  refine ⟨hΩ _ hs, ?_, ?_, ?_⟩
  · have b1 : ContDiff ℝ ∞ fun t : ℝ => (z, τ * t) := contDiff_const.prodMk (contDiff_const.mul contDiff_id)
    exact contDiffAt_fst.comp _ (ContDiffAt.comp (g := Φ) (f := fun t : ℝ => (z, τ * t)) t
      (F.cda hz (hI hs)) b1.contDiffAt)
  · rw [hd.deriv]
    show pairing (gm (Φ (z, τ * t)).1) _ _ ≤ 0
    rw [pairing_smul, F.energy hε hz (hI hs)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hE
  · rw [hd.deriv]
    have := pairing_smul (gm (Φ (z, τ * t)).1) τ 1 (Φ (z, τ * t)).2 tip
    rw [one_smul, mul_one] at this
    show pairing (gm (Φ (z, τ * t)).1) _ _ < 0
    rw [this]
    exact mul_neg_of_pos_of_neg hτ ((F.sign hε htip hz hI hΩ hE h0 hs).1 hT)

/-- Gauss lemma for the squared distance `b ↦ g_a (v a b, v a b)` -/
theorem GFlow.gauss' (F : GFlow W ε Φ) (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ) (hτI : τ ∈ Ioo (-ε) ε)
    {σ : Pt × Pt → Pt × Pt} {a b : Pt} (hσ : ContDiffAt ℝ 1 σ (a, b))
    (hev : ∀ᶠ y in 𝓝 (a, b), σ y ∈ W ∧ (σ y).1 = y.1 ∧ (Φ (σ y, τ)).1 = y.2) :
    ∃ L : Pt →L[ℝ] ℝ,
      HasFDerivAt (fun b => pairing (gm a) (σ (a, b)).2 (σ (a, b)).2) L b ∧
        ∀ β, L β = 2 / τ * pairing (gm b) (Φ (σ (a, b), τ)).2 β := by
  obtain ⟨hW, h1, h2⟩ := hev.self_of_nhds
  have hσd : DifferentiableAt ℝ σ (a, b) := hσ.differentiableAt (by simp)
  have hvd : DifferentiableAt ℝ (fun b => (σ (a, b)).2) b :=
    (DifferentiableAt.comp (g := σ) (f := fun b : Pt => (a, b)) b hσd (by fun_prop)).snd
  have hvi : ∀ i, DifferentiableAt ℝ (fun b => (σ (a, b)).2 i) b := differentiableAt_pi.1 hvd
  have hq : DifferentiableAt ℝ (fun b => pairing (gm a) (σ (a, b)).2 (σ (a, b)).2) b := by
    unfold pairing
    fun_prop
  refine ⟨_, hq.hasFDerivAt, fun β => ?_⟩
  have l1 : HasDerivAt (fun r : ℝ => b + r • β) β 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const β).const_add b
  have l2 : HasDerivAt (fun r : ℝ => (a, b + r • β)) ((0 : Pt), β) 0 :=
    (hasDerivAt_const _ _).prodMk l1
  have l3 : HasDerivAt (fun r : ℝ => σ (a, b + r • β)) (fderiv ℝ σ (a, b) (0, β)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := σ) (0 : ℝ) (by simpa using hσd.hasFDerivAt) l2
  have l4 : HasDerivAt (fun r : ℝ => pairing (gm a) (σ (a, b + r • β)).2 (σ (a, b + r • β)).2)
      (fderiv ℝ (fun b => pairing (gm a) (σ (a, b)).2 (σ (a, b)).2) b β) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun b => pairing (gm a) (σ (a, b)).2 (σ (a, b)).2) (0 : ℝ)
      (by simpa using hq.hasFDerivAt) l1
  have l5 := pairing_deriv (hasDerivAt_const (0 : ℝ) a) l3.snd l3.snd
  have l6 := l4.unique l5
  have hr : ∀ᶠ r : ℝ in 𝓝 0, σ (a, b + r • β) ∈ W ∧ (σ (a, b + r • β)).1 = a ∧
      (Φ (σ (a, b + r • β), τ)).1 = b + r • β :=
    Tendsto.eventually (f := fun r : ℝ => (a, b + r • β))
      (p := fun y => σ y ∈ W ∧ (σ y).1 = y.1 ∧ (Φ (σ y, τ)).1 = y.2) l2.continuousAt.tendsto
      (by rw [zero_smul, add_zero]; exact hev)
  have m1 : (fderiv ℝ σ (a, b) (0, β)).1 = 0 := by
    have l3' : HasDerivAt (fun r : ℝ => (σ (a, b + r • β)).1) (fderiv ℝ σ (a, b) (0, β)).1 0 := l3.fst
    exact l3'.unique ((hasDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq (hr.mono fun r h => h.2.1))
  have m2 : (fderiv ℝ Φ (σ (a, b), τ) (fderiv ℝ σ (a, b) (0, β), 0)).1 = β := by
    have n1 : HasDerivAt (fun r : ℝ => Φ (σ (a, b + r • β), τ))
        (fderiv ℝ Φ (σ (a, b), τ) (fderiv ℝ σ (a, b) (0, β), 0)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := Φ) (0 : ℝ) ?_ (l3.prodMk (hasDerivAt_const _ _))
      simpa using ((F.cda hW hτI).differentiableAt (by simp)).hasFDerivAt
    have n2 : HasDerivAt (fun r : ℝ => (Φ (σ (a, b + r • β), τ)).1)
        (fderiv ℝ Φ (σ (a, b), τ) (fderiv ℝ σ (a, b) (0, β), 0)).1 0 := n1.fst
    exact n2.unique (l1.congr_of_eventuallyEq (hr.mono fun r h => h.2.2))
  have m3 := F.gauss hε hW hτI (fderiv ℝ σ (a, b) (0, β)).2
  rw [show ((0 : Pt), (fderiv ℝ σ (a, b) (0, β)).2) = fderiv ℝ σ (a, b) (0, β) from
    Prod.ext m1.symm rfl, m2, h1, h2] at m3
  simp only [zero_smul, add_zero] at l6
  rw [l6, m3, pairing_symm' _ (fderiv ℝ σ (a, b) (0, β)).2]
  have : dG a 0 (σ (a, b)).2 (σ (a, b)).2 = 0 := by simp [dG]
  rw [this]
  field_simp
  ring

/-- normal neighbourhoods exist -/
theorem normal_nbhd {Ω : Set Pt} (hΩ : IsOpen Ω) (htip : ∀ u ∈ Ω, pairing (gm u) tip tip < 0) :
    ∀ x ∈ Ω, ∃ V ⊆ Ω, x ∈ V ∧ ∃ v p κ, NormalNbhd Ω V v p κ := by
  intro x hx
  obtain ⟨ε, hε, W, Φ, hWo, hxW, g1, g2, g3⟩ := geodesic_flow x
  have F : GFlow W ε Φ := ⟨hWo, g1, g2, g3⟩
  obtain ⟨τ, hτ, hτε⟩ := exists_between hε
  have hI : Icc 0 τ ⊆ Ioo (-ε) ε := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hττ : τ ∈ Icc 0 τ := ⟨hτ.le, le_rfl⟩
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := F.inverse hε hxW hτ (hI hττ)
  -- short geodesics stay in `Ω`
  have tube : ∀ᶠ z in 𝓝 (x, (0 : Pt)), ∀ s ∈ Icc (0 : ℝ) τ, (Φ (z, s)).1 ∈ Ω := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    refine (F.cda hxW (hI hs)).continuousAt.fst.eventually ?_
    show ∀ᶠ y in 𝓝 (Φ ((x, 0), s)).1, y ∈ Ω
    rw [F.zero hε hxW (hI hs)]
    exact hΩ.mem_nhds hx
  have tube' : ∀ᶠ y in 𝓝 (x, x), ∀ s ∈ Icc (0 : ℝ) τ, (Φ (σ y, s)).1 ∈ Ω :=
    s1.continuousAt.eventually (by rw [s2]; exact tube)
  have good := (s3.eventually_nhds.and ((s1.eventually (by simp)).and tube'))
  obtain ⟨u₁, u₂, o1, x1, o2, x2, hu⟩ := mem_nhds_prod_iff'.1 good
  -- the diagonal
  have hdiag : Tendsto (fun a : Pt => (a, a)) (𝓝 x) (𝓝 (x, x)) := by
    have : Continuous fun a : Pt => (a, a) := by fun_prop
    exact this.tendsto x
  have hdσ : Tendsto (fun a : Pt => -(fderiv ℝ σ (a, a) (tip, 0)).2) (𝓝 x) (𝓝 (τ⁻¹ • tip)) := by
    have c1 : ContinuousAt (fderiv ℝ σ) (x, x) :=
      (s1.fderiv_right (m := 0) (by simp)).continuousAt
    have c2 : ContinuousAt (fun y => -(fderiv ℝ σ y (tip, 0)).2) (x, x) :=
      (c1.clm_apply continuousAt_const).snd.neg
    have c3 : Tendsto (fun y => -(fderiv ℝ σ y (tip, 0)).2) (𝓝 (x, x)) (𝓝 (τ⁻¹ • tip)) := by
      have := c2.tendsto
      rwa [s5, neg_neg] at this
    exact c3.comp hdiag
  have hFT : ∀ᶠ a in 𝓝 x, FT a (-(fderiv ℝ σ (a, a) (tip, 0)).2) :=
    FT_ev tendsto_id hdσ (FT_smul (inv_pos.2 hτ) ⟨htip x hx, htip x hx⟩)
  obtain ⟨u₃, h3, o3, x3⟩ := eventually_nhds_iff.1 (s4.and hFT)
  have hP : ∀ {a}, a ∈ Ω ∩ (u₁ ∩ u₂ ∩ u₃) → ∀ {b}, b ∈ Ω ∩ (u₁ ∩ u₂ ∩ u₃) →
      (∀ᶠ y in 𝓝 (a, b), σ y ∈ W ∧ (σ y).1 = y.1 ∧ (Φ (σ y, τ)).1 = y.2) ∧
      ContDiffAt ℝ 1 σ (a, b) ∧ ∀ s ∈ Icc (0 : ℝ) τ, (Φ (σ (a, b), s)).1 ∈ Ω :=
    fun ha _ hb => hu ⟨ha.2.1.1, hb.2.1.2⟩
  have hopen : IsOpen (Ω ∩ (u₁ ∩ u₂ ∩ u₃)) := hΩ.inter ((o1.inter o2).inter o3)
  refine ⟨Ω ∩ (u₁ ∩ u₂ ∩ u₃), inter_subset_left, ⟨hx, ⟨x1, x2⟩, x3⟩, fun a b => (σ (a, b)).2,
    fun a b => (Φ (σ (a, b), τ)).2, 2 / τ, ?_⟩
  refine ⟨hopen, by positivity, fun a ha b hb => (hP ha hb).2.1.continuousAt.snd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨p1, p2, -⟩ := hP ha hb
    have c1 : ContinuousAt (fun b => (σ (a, b), τ)) b :=
      (ContinuousAt.comp (g := σ) (f := fun b : Pt => (a, b)) p2.continuousAt
        (by fun_prop)).prodMk continuousAt_const
    exact (ContinuousAt.comp (g := Φ) (f := fun b => (σ (a, b), τ))
      (F.cda p1.self_of_nhds.1 (hI hττ)).continuousAt c1).snd
  · intro a ha b hb
    obtain ⟨p1, p2, -⟩ := hP ha hb
    exact F.gauss' hε hτ (hI hττ) p2 p1
  · intro a ha b hb
    obtain ⟨q1, q2, q3⟩ := (hP ha hb).1.self_of_nhds
    have := F.energy hε q1 (hI hττ)
    rw [q2, q3] at this
    exact this.symm
  · intro a ha b hb hE
    obtain ⟨p1, -, p3⟩ := hP ha hb
    obtain ⟨q1, q2, q3⟩ := p1.self_of_nhds
    have h0 : (σ (a, b)).2 ≠ 0 := by intro h; simp only [h] at hE; simp [pairing] at hE
    have := F.sign hε htip q1 hI p3 (by rw [q2]; exact hE.le) h0 hττ
    rwa [q2, q3] at this
  · intro a ha
    obtain ⟨p1, p2, -⟩ := hP ha ha
    obtain ⟨d1, d2⟩ := h3 a ha.2.2
    have l1 : HasDerivAt (fun r : ℝ => a - r • tip) (-tip) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const tip).const_sub a
    have l2 : HasDerivAt (fun r : ℝ => (a - r • tip, a)) (-tip, (0 : Pt)) 0 :=
      l1.prodMk (hasDerivAt_const _ _)
    have l3 : HasDerivAt (fun r : ℝ => σ (a - r • tip, a)) (fderiv ℝ σ (a, a) (-tip, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := σ) (0 : ℝ)
        (by simpa using (p2.differentiableAt (by simp)).hasFDerivAt) l2
    have l4 : HasDerivAt (fun r : ℝ => (σ (a - r • tip, a)).2) (fderiv ℝ σ (a, a) (-tip, 0)).2 0 :=
      l3.snd
    have e1 : (fderiv ℝ σ (a, a) (-tip, 0)).2 = -(fderiv ℝ σ (a, a) (tip, 0)).2 := by
      rw [show ((-tip, 0) : Pt × Pt) = -(tip, 0) by simp, map_neg]; rfl
    have l5 := (hasDerivAt_iff_tendsto_slope_zero.1 l4).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun r (hr : r ∈ Ioi (0 : ℝ)) => ne_of_gt hr))
    simp only [zero_add, zero_smul, sub_zero, d1, e1] at l5
    have t1 : Tendsto (fun r : ℝ => a - r • tip) (𝓝[>] 0) (𝓝 a) := by
      simpa using l1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [FT_ev t1 l5 d2, t1.eventually (hopen.mem_nhds ha), self_mem_nhdsWithin]
      with r r1 r2 r3
    have r3' : (0 : ℝ) < r := r3
    refine ⟨r2, ?_⟩
    have := FT_smul r3' r1
    rwa [smul_smul, mul_inv_cancel₀ r3'.ne', one_smul] at this
  · intro a ha b hb h
    obtain ⟨q1, q2, q3⟩ := (hP ha hb).1.self_of_nhds
    have e : σ (a, b) = (a, 0) := Prod.ext q2 h
    rw [e] at q1 q3
    rw [F.zero hε q1 (hI hττ)] at q3
    exact q3
  · intro a ha b hb hE hT
    obtain ⟨p1, -, p3⟩ := hP ha hb
    obtain ⟨q1, q2, q3⟩ := p1.self_of_nhds
    have := F.arc hε htip q1 hτ hI p3 (by rw [q2]; exact hE) (by rw [q2]; exact hT)
    rwa [q2, q3] at this

end
end KillingNull

theorem OMA.solution : type_of% @OMA.S_mo_483282.main := by
  obtain ⟨δ, hδ, hc, ht⟩ := KillingNull.exists_delta'
  exact KillingNull.main_of hδ (fun u _ => KillingNull.gm_index u)
    (KillingNull.ricciFlat_of KillingNull.ricci_core _)
    (KillingNull.hyperbolic_of hc (KillingNull.local_closed_of ht
      (KillingNull.normal_nbhd (KillingNull.Om_open δ) ht)) ht)
