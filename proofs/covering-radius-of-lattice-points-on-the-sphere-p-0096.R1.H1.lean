import OMAReductions.R_covering_radius_of_lattice_points_on_the_sphere_p_0096_R1
import Mathlib

/-!
Proof of `OMA.R_covering_radius_of_lattice_points_on_the_sphere_p_0096_R1.H1`:
for every `n > 0` with `1 <= (E n).ncard`, the spherical covering radius satisfies
`((E n).ncard : ℝ)^(-1/2) <= M n`.

Proof outline (3D Lebesgue volume comparison):
1. `E n` is finite (`|x i| <= n` for all `x in E n`, `i : Fin 3`).
2. The admissible radius set `S` is nonempty (contains `r = 2`).
3. For any `r in S` with `r < 1`, every `z in Metric.ball (0 : E3) 1 \ {0}` lies in
   `Cone (x_hat) r = {z in ball 0 1 | z != 0 and ||‖z‖⁻¹ • z - x_hat|| <= r}` for some `x in E n`.
4. By orthogonal invariance of 3D Lebesgue measure (`LinearIsometryEquiv.measurePreserving`),
   `volume (Cone u r) = volume (Cone e_0 r)` for every unit vector `u : E3`.
5. Under `EuclideanSpace.equiv (Fin 3) ℝ` and `MeasurableEquiv.piFinSuccAbove`, `Cone e_0 r`
   maps into `Set.Icc (0 : ℝ) 1 ×ˢ {w : Fin 2 → ℝ | (w 0)^2 + (w 1)^2 <= r^2}`, whose
   product measure is `1 * (pi * r^2) = pi * r^2`.
6. Since `volume (Metric.ball (0 : E3) 1 \ {0}) = (4 / 3) * pi`, finite subadditivity yields
   `(4 / 3) * pi <= N * (pi * r^2)`, so `r^2 >= 4 / (3 * N) >= 1 / N`, hence `N^(-1/2) <= r`.
-/


open OMA.S_covering_radius_of_lattice_points_on_the_sphere_p_0096
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma E_finite (n : ℕ) : (E n).Finite := by
  have hsub : E n ⊆ Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-(n : ℤ)) (n : ℤ)) := by
    intro x hx i _
    have hsq : x i ^ 2 ≤ (n : ℤ) := by
      have hsum : ∑ j : Fin 3, x j ^ 2 = (n : ℤ) := hx
      have hle : x i ^ 2 ≤ ∑ j : Fin 3, x j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      omega
    have habs : |x i| ≤ (n : ℤ) := by
      by_contra h
      push_neg at h
      have h1 : (n : ℤ) + 1 ≤ |x i| := by omega
      have h2 : ((n : ℤ) + 1) ^ 2 ≤ |x i| ^ 2 := by nlinarith
      rw [sq_abs] at h2
      nlinarith
    exact abs_le.mp habs
  exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset hsub

private lemma norm_E3_sq (z : E3) : ‖z‖ ^ 2 = ∑ i : Fin 3, (z i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma volume_ball_E3_one :
    volume (Metric.ball (0 : E3) 1) = ENNReal.ofReal (4 / 3 * Real.pi) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  congr 1
  have h1 : ((3 : ℝ) / 2) + 1 = (5 : ℝ) / 2 := by norm_num
  rw [h1]
  have hG5 : Real.Gamma ((5 : ℝ) / 2) = (3 / 2 : ℝ) * Real.Gamma ((3 : ℝ) / 2) := by
    rw [show (5 : ℝ) / 2 = (3 : ℝ) / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG3 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * Real.Gamma ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [hG5, hG3, Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
  rw [hpi]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]
  ring

private lemma volume_closedBall_E2 (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : E2) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have h2 : ((2 : ℝ) / 2) = 1 := by norm_num
  rw [h2, Real.sq_sqrt Real.pi_pos.le, show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial]
  simp only [Nat.factorial_one, Nat.cast_one, div_one, ← ENNReal.ofReal_pow hr]
  rw [← ENNReal.ofReal_mul (pow_nonneg hr 2), mul_comm]

private lemma volume_cone_e0_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    volume {z : E3 | z ∈ Metric.ball (0 : E3) 1 ∧ z ≠ 0 ∧
      ‖‖z‖⁻¹ • z - EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ≤ r} ≤
      ENNReal.ofReal (Real.pi * r ^ 2) := by
  let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let Cone : Set E3 := {z : E3 | z ∈ Metric.ball (0 : E3) 1 ∧ z ≠ 0 ∧ ‖‖z‖⁻¹ • z - e0‖ ≤ r}
  let ψ1 : E3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let ψ2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let ψ3 : (ℝ × (Fin 2 → ℝ)) ≃ᵐ (ℝ × E2) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  let ψ : E3 ≃ᵐ (ℝ × E2) := (ψ1.trans ψ2).trans ψ3
  have hmp1 : MeasurePreserving ψ1 volume volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).symm
  have hmp2 : MeasurePreserving ψ2 volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp3 : MeasurePreserving ψ3 volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  have hmp : MeasurePreserving ψ volume volume := (hmp3.comp hmp2).comp hmp1
  let Cyl : Set (ℝ × E2) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E2) r
  have hsub : Cone ⊆ ψ ⁻¹' Cyl := by
    intro z hz
    rcases hz with ⟨hball, hz0, hdist⟩
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzn_lt1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hball
    have hzn_le1 : ‖z‖ ≤ 1 := hzn_lt1.le
    have hu_sq : ‖‖z‖⁻¹ • z‖ ^ 2 = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn_pos.ne', one_pow]
    have he0_sq : ‖e0‖ ^ 2 = 1 := by
      simp [e0, EuclideanSpace.norm_single]
    have hinner : ⟪‖z‖⁻¹ • z, e0⟫ = z 0 / ‖z‖ := by
      rw [inner_smul_left, EuclideanSpace.inner_single_right]
      simp [div_eq_inv_mul]
    have hdiff_sq : ‖‖z‖⁻¹ • z - e0‖ ^ 2 = 2 - 2 * (z 0 / ‖z‖) := by
      rw [norm_sub_sq_real, hu_sq, he0_sq, hinner]
      ring
    have hr_sq : 2 - 2 * (z 0 / ‖z‖) ≤ r ^ 2 := by
      rw [← hdiff_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hz0_ge0 : 0 ≤ z 0 := by
      have hratio : 0 ≤ z 0 / ‖z‖ := by nlinarith
      exact (div_nonneg_iff.mp hratio).elim (fun h => h.1) (fun h => by linarith)
    have hz0_le1 : z 0 ≤ 1 := by
      have hsum := norm_E3_sq z
      have hsq : (z 0) ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [hsum]
        exact Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ 0)
      nlinarith
    have hperp_sq : (z 1) ^ 2 + (z 2) ^ 2 ≤ r ^ 2 := by
      have hsum : (z 0) ^ 2 + ((z 1) ^ 2 + (z 2) ^ 2) = ‖z‖ ^ 2 := by
        have h := norm_E3_sq z
        rw [Fin.sum_univ_three] at h
        linarith
      have h1 : (z 1) ^ 2 + (z 2) ^ 2 = ‖z‖ ^ 2 - (z 0) ^ 2 := by linarith
      have h2 : (z 0) ^ 2 = ‖z‖ ^ 2 * (z 0 / ‖z‖) ^ 2 := by
        field_simp [hzn_pos.ne']
      have h3 : 1 - (z 0 / ‖z‖) ^ 2 = (1 - z 0 / ‖z‖) * (1 + z 0 / ‖z‖) := by ring
      have hratio_le1 : z 0 / ‖z‖ ≤ 1 := by
        rw [div_le_one hzn_pos]
        have hsq : (z 0) ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [norm_E3_sq z]
          exact Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ 0)
        nlinarith
      have h4 : 1 - (z 0 / ‖z‖) ^ 2 ≤ r ^ 2 := by nlinarith
      have h5 : ‖z‖ ^ 2 ≤ 1 := by nlinarith
      have hratio_ge0 : 0 ≤ z 0 / ‖z‖ := div_nonneg hz0_ge0 hzn_pos.le
      have h6 : 0 ≤ 1 - (z 0 / ‖z‖) ^ 2 := by nlinarith
      nlinarith
    change ψ z ∈ Cyl
    refine ⟨⟨hz0_ge0, hz0_le1⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm2 : ‖(ψ z).2‖ ^ 2 = (z 1) ^ 2 + (z 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    nlinarith [norm_nonneg (ψ z).2]
  calc
    volume Cone ≤ volume (ψ ⁻¹' Cyl) := measure_mono hsub
    _ = volume Cyl := hmp.measure_preimage_emb ψ.measurableEmbedding Cyl
    _ = volume (Set.Icc (0 : ℝ) 1) * volume (Metric.closedBall (0 : E2) r) := by
      dsimp only [Cyl]; rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ = ENNReal.ofReal (Real.pi * r ^ 2) := by
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul, volume_closedBall_E2 r hr0]

private lemma volume_cone_unit_le (u : E3) (hu : ‖u‖ = 1) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    volume {z : E3 | z ∈ Metric.ball (0 : E3) 1 ∧ z ≠ 0 ∧ ‖‖z‖⁻¹ • z - u‖ ≤ r} ≤
      ENNReal.ofReal (Real.pi * r ^ 2) := by
  have horth_u : Orthonormal ℝ (({0} : Set (Fin 3)).restrict (fun _ : Fin 3 => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 0 := Set.mem_singleton_iff.mp i.2
    have hj : j.1 = 0 := Set.mem_singleton_iff.mp j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    change ⟪u, u⟫ = if i = i then 1 else 0
    rw [real_inner_self_eq_norm_sq, hu, one_pow, if_pos rfl]
  have hdim : Module.finrank ℝ E3 = Fintype.card (Fin 3) := finrank_euclideanSpace
  obtain ⟨b, hb⟩ := horth_u.exists_orthonormalBasis_extension_of_card_eq hdim
  let L : E3 ≃ₗᵢ[ℝ] E3 := b.repr
  have hLu : L u = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    have hb0 : b 0 = u := hb 0 (Set.mem_singleton 0)
    rw [← hb0]
    ext i
    simp [L, EuclideanSpace.single_apply]
  have hmp : MeasurePreserving L volume volume := L.measurePreserving
  let C_u : Set E3 := {z : E3 | z ∈ Metric.ball (0 : E3) 1 ∧ z ≠ 0 ∧ ‖‖z‖⁻¹ • z - u‖ ≤ r}
  let C_0 : Set E3 := {z : E3 | z ∈ Metric.ball (0 : E3) 1 ∧ z ≠ 0 ∧
    ‖‖z‖⁻¹ • z - EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ≤ r}
  have hpre : C_u = L ⁻¹' C_0 := by
    ext z
    simp only [C_u, C_0, mem_preimage, mem_setOf_eq, Metric.mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map]
    have hne_iff : L z ≠ 0 ↔ z ≠ 0 := by
      constructor
      · intro h hz; apply h; rw [hz, map_zero]
      · intro hz h; apply hz; exact L.injective (h.trans (map_zero L).symm)
    have hnorm : ‖‖z‖⁻¹ • L z - EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = ‖‖z‖⁻¹ • z - u‖ := by
      rw [← hLu, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [hne_iff, hnorm]
  change volume C_u ≤ ENNReal.ofReal (Real.pi * r ^ 2)
  rw [hpre, hmp.measure_preimage_emb L.toHomeomorph.measurableEmbedding C_0]
  exact volume_cone_e0_le r hr0 hr1

theorem OMA.solution :
    OMA.R_covering_radius_of_lattice_points_on_the_sphere_p_0096_R1.H1 := by
  intro n hn hcard
  classical
  have hfin : (E n).Finite := E_finite n
  set N : ℕ := (E n).ncard with hN_def
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
  have hE_ne : (E n).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∀ y : Fin 3 → ℝ, ∑ i, y i ^ 2 = 1 →
    ∃ x ∈ E n, Real.sqrt (∑ i, (y i - (x i : ℝ) / Real.sqrt n) ^ 2) ≤ r}
  have hS_ne : S.Nonempty := by
    obtain ⟨x0, hx0⟩ := hE_ne
    refine ⟨2, by norm_num, fun y hy => ⟨x0, hx0, ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hx_norm : ∑ i : Fin 3, ((x0 i : ℝ) / Real.sqrt n) ^ 2 = 1 := by
      have hxsum : (∑ i : Fin 3, (x0 i : ℝ) ^ 2) = (n : ℝ) := by exact_mod_cast hx0
      calc
        ∑ i : Fin 3, ((x0 i : ℝ) / Real.sqrt n) ^ 2
            = (∑ i : Fin 3, (x0 i : ℝ) ^ 2) / (Real.sqrt (n : ℝ)) ^ 2 := by
              simp_rw [div_pow, ← Finset.sum_div]
        _ = (n : ℝ) / (n : ℝ) := by rw [hxsum, Real.sq_sqrt hn_pos.le]
        _ = 1 := div_self hn_pos.ne'
    have htri : ∑ i : Fin 3, (y i - (x0 i : ℝ) / Real.sqrt n) ^ 2 ≤ 4 := by
      have h1 : ∀ i : Fin 3, (y i - (x0 i : ℝ) / Real.sqrt n) ^ 2 ≤
          2 * (y i ^ 2 + ((x0 i : ℝ) / Real.sqrt n) ^ 2) := fun i => by nlinarith [sq_nonneg (y i + (x0 i : ℝ) / Real.sqrt n)]
      calc
        ∑ i : Fin 3, (y i - (x0 i : ℝ) / Real.sqrt n) ^ 2
            ≤ ∑ i : Fin 3, 2 * (y i ^ 2 + ((x0 i : ℝ) / Real.sqrt n) ^ 2) :=
              Finset.sum_le_sum fun i _ => h1 i
        _ = 2 * ((∑ i : Fin 3, y i ^ 2) + ∑ i : Fin 3, ((x0 i : ℝ) / Real.sqrt n) ^ 2) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 4 := by rw [hy, hx_norm]; ring
    calc
      Real.sqrt (∑ i : Fin 3, (y i - (x0 i : ℝ) / Real.sqrt n) ^ 2)
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt htri
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  change (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ sInf S
  refine le_csInf hS_ne ?_
  intro r hr
  rcases le_or_gt 1 r with hr1 | hr1
  · have hle1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      calc
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    exact hle1.trans hr1
  · have hr0 : 0 ≤ r := hr.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let xhat : (Fin 3 → ℤ) → E3 := fun x => WithLp.toLp 2 (fun i : Fin 3 => (x i : ℝ) / Real.sqrt n)
    have hxhat_norm : ∀ x ∈ E n, ‖xhat x‖ = 1 := by
      intro x hx
      have hsq : ‖xhat x‖ ^ 2 = 1 := by
        rw [norm_E3_sq]
        have hxsum : (∑ i : Fin 3, (x i : ℝ) ^ 2) = (n : ℝ) := by exact_mod_cast hx
        calc
          ∑ i : Fin 3, ((x i : ℝ) / Real.sqrt n) ^ 2
              = (∑ i : Fin 3, (x i : ℝ) ^ 2) / (Real.sqrt (n : ℝ)) ^ 2 := by
                simp_rw [div_pow, ← Finset.sum_div]
          _ = (n : ℝ) / (n : ℝ) := by rw [hxsum, Real.sq_sqrt hn_pos.le]
          _ = 1 := div_self hn_pos.ne'
      nlinarith [norm_nonneg (xhat x)]
    let Cone : (Fin 3 → ℤ) → Set E3 := fun x =>
      {z : E3 | z ∈ Metric.ball (0 : E3) 1 ∧ z ≠ 0 ∧ ‖‖z‖⁻¹ • z - xhat x‖ ≤ r}
    have hcover : Metric.ball (0 : E3) 1 \ {0} ⊆ ⋃ x ∈ hfin.toFinset, Cone x := by
      intro z hz
      have hball : z ∈ Metric.ball (0 : E3) 1 := hz.1
      have hz0 : z ≠ 0 := by simpa using hz.2
      have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let y : Fin 3 → ℝ := fun i => z i / ‖z‖
      have hy : ∑ i : Fin 3, y i ^ 2 = 1 := by
        calc
          ∑ i : Fin 3, (z i / ‖z‖) ^ 2 = (∑ i : Fin 3, (z i) ^ 2) / ‖z‖ ^ 2 := by
            simp_rw [div_pow, ← Finset.sum_div]
          _ = ‖z‖ ^ 2 / ‖z‖ ^ 2 := by rw [norm_E3_sq]
          _ = 1 := div_self (pow_ne_zero 2 hzn_pos.ne')
      obtain ⟨x, hx, hdist⟩ := hr.2 y hy
      refine Set.mem_iUnion₂.mpr ⟨x, hfin.mem_toFinset.mpr hx, hball, hz0, ?_⟩
      have hnorm_eq : ‖‖z‖⁻¹ • z - xhat x‖ = Real.sqrt (∑ i : Fin 3, (y i - (x i : ℝ) / Real.sqrt n) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_E3_sq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [y, xhat, div_eq_inv_mul]
      rw [hnorm_eq]
      exact hdist
    have hvol_ball : volume (Metric.ball (0 : E3) 1 \ {0}) = ENNReal.ofReal (4 / 3 * Real.pi) := by
      rw [measure_diff_null (measure_singleton 0), volume_ball_E3_one]
    have hvol_le : ENNReal.ofReal (4 / 3 * Real.pi) ≤ (N : ℝ≥0∞) * ENNReal.ofReal (Real.pi * r ^ 2) := by
      calc
        ENNReal.ofReal (4 / 3 * Real.pi) = volume (Metric.ball (0 : E3) 1 \ {0}) := hvol_ball.symm
        _ ≤ volume (⋃ x ∈ hfin.toFinset, Cone x) := measure_mono hcover
        _ ≤ ∑ x ∈ hfin.toFinset, volume (Cone x) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _x ∈ hfin.toFinset, ENNReal.ofReal (Real.pi * r ^ 2) :=
          Finset.sum_le_sum fun x hx =>
            volume_cone_unit_le (xhat x) (hxhat_norm x (hfin.mem_toFinset.mp hx)) r hr0 hr1.le
        _ = (hfin.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * r ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = (N : ℝ≥0∞) * ENNReal.ofReal (Real.pi * r ^ 2) := by
          congr 2
          rw [hN_def, Set.ncard_eq_toFinset_card (E n) hfin]
    have hreal : 4 / 3 * Real.pi ≤ (N : ℝ) * (Real.pi * r ^ 2) := by
      have h1 : ENNReal.ofReal (4 / 3 * Real.pi) ≤ ENNReal.ofReal ((N : ℝ) * (Real.pi * r ^ 2)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
        exact hvol_le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hsq_ge : 1 / (N : ℝ) ≤ r ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hnr : 4 / 3 ≤ (N : ℝ) * r ^ 2 := by nlinarith
      rw [div_le_iff₀ hN_pos]
      nlinarith
    have hrpow_sq : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      norm_num
      rw [Real.rpow_neg_one]
    have hrpow_nonneg : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hN_pos.le _
    nlinarith

