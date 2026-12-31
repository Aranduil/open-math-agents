import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of mo-299508.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1:
-- Good-block exponential sum cancellation via local 4th-power Taylor approximation,
-- Dirichlet residue-class splitting, Fejer convolution, and quadratic/cubic Weyl bounds.

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

open Filter Real Finset
open scoped Topology
open OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  unfold e
  rw [← Complex.exp_conj]
  have hc : starRingEnd ℂ ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (y : ℂ)) =
      -((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (y : ℂ)) := by
    simp [map_mul, Complex.conj_ofReal, map_ofNat]
  rw [hc, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_int (z : ℤ) : e (z : ℝ) = 1 := by
  unfold e
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((z : ℝ) : ℂ) =
      (z : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_add_int (x : ℝ) (z : ℤ) : e (x + (z : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

lemma e_mul_fract_eq (y x : ℝ) :
    e (y * Int.fract x) = e (((⌊y⌋ : ℤ) : ℝ) * x + Int.fract y * Int.fract x) := by
  have h : y * Int.fract x =
      (((⌊y⌋ : ℤ) : ℝ) * x + Int.fract y * Int.fract x) + ((-(⌊y⌋ * ⌊x⌋) : ℤ) : ℝ) := by
    unfold Int.fract; push_cast; ring
  rw [h, e_add_int]

lemma norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  unfold e
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e_add, add_sub_cancel]
  rw [hfac, norm_mul, norm_e, one_mul, norm_e_sub_one]
  have hsin : |Real.sin (Real.pi * (x - y))| ≤ |Real.pi * (x - y)| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  linarith

lemma norm_e_sub_one_ge {x η : ℝ} (hη : ∀ z : ℤ, η ≤ |x - (z : ℝ)|) :
    4 * η ≤ ‖e x - 1‖ := by
  set z : ℤ := round x
  have hdist : |x - (z : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hηz : η ≤ |x - (z : ℝ)| := hη z
  have heq : e x = e (x - (z : ℝ)) := by
    have : x = (x - (z : ℝ)) + (z : ℝ) := by ring
    conv_lhs => rw [this, e_add_int]
  rw [heq, norm_e_sub_one]
  have habs_le : |Real.pi * (x - (z : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hjordan := Real.mul_abs_le_abs_sin habs_le
  rw [abs_mul, abs_of_pos Real.pi_pos] at hjordan
  have hsimp : 2 / Real.pi * (Real.pi * |x - (z : ℝ)|) = 2 * |x - (z : ℝ)| := by
    field_simp [Real.pi_pos.ne']
  linarith

lemma norm_sum_e_linear_le (N : ℕ) {α β η : ℝ} (hη_pos : 0 < η)
    (hη : ∀ z : ℤ, η ≤ |α - (z : ℝ)|) :
    ‖∑ n ∈ Finset.range N, e (α * (n : ℝ) + β)‖ ≤ 1 / (2 * η) := by
  have hpull : ∑ n ∈ Finset.range N, e (α * (n : ℝ) + β) =
      e β * ∑ n ∈ Finset.range N, (e α) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [e_add, mul_comm (e β)]; congr 1
    unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpull, norm_mul, norm_e, one_mul]
  have hge : 4 * η ≤ ‖e α - 1‖ := norm_e_sub_one_ge hη
  have hgeom : (∑ n ∈ Finset.range N, (e α) ^ n) * (e α - 1) = (e α) ^ N - 1 :=
    geom_sum_mul (e α) N
  have hnorm_mul : ‖∑ n ∈ Finset.range N, (e α) ^ n‖ * ‖e α - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc ‖(e α) ^ N - 1‖ ≤ ‖(e α) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 ^ N + 1 := by rw [norm_pow, norm_e, norm_one]
      _ = 2 := by norm_num
  have hnorm_pos : 0 < ‖e α - 1‖ := by linarith
  have h1 : ‖∑ n ∈ Finset.range N, (e α) ^ n‖ ≤ 2 / ‖e α - 1‖ :=
    (le_div_iff₀ hnorm_pos).mpr hnorm_mul
  have h2 : 2 / ‖e α - 1‖ ≤ 2 / (4 * η) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
  have h3 : 2 / (4 * η) = 1 / (2 * η) := by field_simp [hη_pos.ne']; ring
  linarith

lemma vdc_A (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ Finset.range N, f n‖ ^ 2 ≤
      (((N + H : ℕ) : ℝ) / (H : ℝ)) *
        ((N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1),
          ‖∑ n ∈ Finset.range (N - s), f (n + s) * starRingEnd ℂ (f n)‖) := by
  let g : ℕ → ℂ := fun t => if t < N then f t else 0
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hshift : ((H : ℂ)) * ∑ n ∈ Finset.range N, f n =
      ∑ u ∈ Finset.range (N + H), ∑ j ∈ Finset.range H,
        if j ≤ u then g (u - j) else 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range H,
        ∑ u ∈ Finset.range (N + H), (if j ≤ u then g (u - j) else 0) =
          ∑ n ∈ Finset.range N, f n := by
      intro j hj
      have hjH : j < H := Finset.mem_range.mp hj
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (N + H)).filter (fun u => j ≤ u) = Finset.Ico j (N + H) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
      have hsplit : Finset.Ico j (N + H) = Finset.Ico j (j + N) ∪ Finset.Ico (j + N) (N + H) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico j (j + N)) (Finset.Ico (j + N) (N + H)) := by
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb
        have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ u ∈ Finset.Ico (j + N) (N + H), g (u - j) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have := Finset.mem_Ico.mp hu; dsimp only [g]; rw [if_neg (by omega)]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun u _ => u - j) ?_ ?_ ?_ ?_
      · intro u hu; have := Finset.mem_Ico.mp hu; simp only [Finset.mem_range]; omega
      · intro u1 hu1 u2 hu2 heq
        have := Finset.mem_Ico.mp hu1; have := Finset.mem_Ico.mp hu2; omega
      · intro n hn; have := Finset.mem_range.mp hn
        exact ⟨n + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu; have := Finset.mem_Ico.mp hu; dsimp only [g]; rw [if_pos (by omega)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let A : ℕ → ℂ := fun u => ∑ j ∈ Finset.range H, if j ≤ u then g (u - j) else 0
  have hcs : ((H : ℝ) * ‖∑ n ∈ Finset.range N, f n‖) ^ 2 ≤
      ((N + H : ℕ) : ℝ) * ∑ u ∈ Finset.range (N + H), ‖A u‖ ^ 2 := by
    have hnorm_eq : (H : ℝ) * ‖∑ n ∈ Finset.range N, f n‖ = ‖∑ u ∈ Finset.range (N + H), A u‖ := by
      have := congrArg norm hshift
      simp only [norm_mul, Complex.norm_natCast] at this
      exact this
    rw [hnorm_eq]
    have htri : ‖∑ u ∈ Finset.range (N + H), A u‖ ≤ ∑ u ∈ Finset.range (N + H), ‖A u‖ :=
      norm_sum_le _ _
    have hsq1 : ‖∑ u ∈ Finset.range (N + H), A u‖ ^ 2 ≤ (∑ u ∈ Finset.range (N + H), ‖A u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (∑ u ∈ Finset.range (N + H), (1 : ℝ) * ‖A u‖) ^ 2 ≤
        (∑ _u ∈ Finset.range (N + H), (1 : ℝ) ^ 2) * ∑ u ∈ Finset.range (N + H), ‖A u‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsq2
    exact hsq1.trans hsq2
  have hexp : ∑ u ∈ Finset.range (N + H), ‖A u‖ ^ 2 ≤
      (H : ℝ) * ((N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1),
        ‖∑ n ∈ Finset.range (N - s), f (n + s) * starRingEnd ℂ (f n)‖) := by
    have hAu : ∀ u, ‖A u‖ ^ 2 =
        (∑ j1 ∈ Finset.range H, ∑ j2 ∈ Finset.range H,
          (if j1 ≤ u then g (u - j1) else 0) *
            starRingEnd ℂ (if j2 ≤ u then g (u - j2) else 0)).re := by
      intro u
      have hns : ‖A u‖ ^ 2 = (A u * starRingEnd ℂ (A u)).re := by
        rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]; simp [Complex.ofReal_re]
      rw [hns]; congr 1; dsimp only [A]; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j1 _ => Finset.mul_sum _ _ _
    simp_rw [hAu, ← Complex.re_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ j1 ∈ Finset.range H, ∑ u ∈ Finset.range (N + H), ∑ j2 ∈ Finset.range H,
          (if j1 ≤ u then g (u - j1) else 0) *
            starRingEnd ℂ (if j2 ≤ u then g (u - j2) else 0) =
        ∑ j1 ∈ Finset.range H, ∑ j2 ∈ Finset.range H, ∑ u ∈ Finset.range (N + H),
          (if j1 ≤ u then g (u - j1) else 0) *
            starRingEnd ℂ (if j2 ≤ u then g (u - j2) else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap, Complex.re_sum]
    have hre2 : ∀ j1 ∈ Finset.range H,
        (∑ j2 ∈ Finset.range H, ∑ u ∈ Finset.range (N + H),
          (if j1 ≤ u then g (u - j1) else 0) *
            starRingEnd ℂ (if j2 ≤ u then g (u - j2) else 0)).re =
        ∑ j2 ∈ Finset.range H,
          (∑ u ∈ Finset.range (N + H),
            (if j1 ≤ u then g (u - j1) else 0) *
              starRingEnd ℂ (if j2 ≤ u then g (u - j2) else 0)).re :=
      fun _ _ => Complex.re_sum _ _
    rw [Finset.sum_congr rfl hre2]
    have hpair : ∀ j1 ∈ Finset.range H, ∀ j2 ∈ Finset.range H,
        (∑ u ∈ Finset.range (N + H),
          (if j1 ≤ u then g (u - j1) else 0) *
            starRingEnd ℂ (if j2 ≤ u then g (u - j2) else 0)).re ≤
        if j1 = j2 then (N : ℝ)
        else if j2 < j1 then ‖∑ n ∈ Finset.range (N - (j1 - j2)), f (n + (j1 - j2)) * starRingEnd ℂ (f n)‖
        else ‖∑ n ∈ Finset.range (N - (j2 - j1)), f (n + (j2 - j1)) * starRingEnd ℂ (f n)‖ := by
      intro j1 hj1 j2 hj2
      have hj1H := Finset.mem_range.mp hj1
      have hj2H := Finset.mem_range.mp hj2
      by_cases heq : j1 = j2
      · subst heq; rw [if_pos rfl]
        refine (Complex.re_le_norm _).trans ?_
        calc ‖∑ u ∈ Finset.range (N + H),
              (if j1 ≤ u then g (u - j1) else 0) *
                starRingEnd ℂ (if j1 ≤ u then g (u - j1) else 0)‖
            ≤ ∑ u ∈ Finset.range (N + H),
                ‖(if j1 ≤ u then g (u - j1) else 0) *
                  starRingEnd ℂ (if j1 ≤ u then g (u - j1) else 0)‖ := norm_sum_le _ _
          _ ≤ (N : ℝ) := by
              have hle : ∀ u ∈ Finset.range (N + H),
                  ‖(if j1 ≤ u then g (u - j1) else 0) *
                    starRingEnd ℂ (if j1 ≤ u then g (u - j1) else 0)‖ ≤
                  if j1 ≤ u ∧ u < j1 + N then (1 : ℝ) else 0 := by
                intro u _
                by_cases h1 : j1 ≤ u
                · rw [if_pos h1]
                  by_cases h2 : u < j1 + N
                  · rw [if_pos ⟨h1, h2⟩]; dsimp only [g]
                    rw [if_pos (by omega), norm_mul, Complex.norm_conj]
                    have hfn := hf (u - j1); nlinarith [norm_nonneg (f (u - j1))]
                  · rw [if_neg (by omega)]; dsimp only [g]; rw [if_neg (by omega)]; simp
                · rw [if_neg h1, if_neg (by omega)]; simp
              calc ∑ u ∈ Finset.range (N + H), _
                  ≤ ∑ u ∈ Finset.range (N + H), if j1 ≤ u ∧ u < j1 + N then (1 : ℝ) else 0 :=
                    Finset.sum_le_sum hle
                _ = ((Finset.range (N + H)).filter (fun u => j1 ≤ u ∧ u < j1 + N)).card := by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                _ = (N : ℝ) := by
                    have hfl : (Finset.range (N + H)).filter (fun u => j1 ≤ u ∧ u < j1 + N) =
                        Finset.Ico j1 (j1 + N) := by
                      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
                    rw [hfl, Nat.card_Ico]; simp
      · rw [if_neg heq]
        by_cases hlt : j2 < j1
        · rw [if_pos hlt]
          set s := j1 - j2
          have hsum_eq : ∑ u ∈ Finset.range (N + H),
                (if j1 ≤ u then g (u - j1) else 0) *
                  starRingEnd ℂ (if j2 ≤ u then g (u - j2) else 0) =
              ∑ n ∈ Finset.range (N - s), f n * starRingEnd ℂ (f (n + s)) := by
            have h1 : ∑ u ∈ Finset.range (N + H),
                  (if j1 ≤ u then g (u - j1) else 0) *
                    starRingEnd ℂ (if j2 ≤ u then g (u - j2) else 0) =
                ∑ u ∈ Finset.Ico j1 (j2 + N), f (u - j1) * starRingEnd ℂ (f (u - j2)) := by
              have hsub : Finset.Ico j1 (j2 + N) ⊆ Finset.range (N + H) := by
                intro u hu; have := Finset.mem_Ico.mp hu; simp only [Finset.mem_range]; omega
              rw [← Finset.sum_subset hsub]
              · refine Finset.sum_congr rfl fun u hu => ?_
                have := Finset.mem_Ico.mp hu
                rw [if_pos (by omega), if_pos (by omega)]; dsimp only [g]
                rw [if_pos (by omega), if_pos (by omega)]
              · intro u hu hnot
                have := Finset.mem_range.mp hu; simp only [Finset.mem_Ico] at hnot
                by_cases h1u : j1 ≤ u
                · rw [if_pos h1u, if_pos (by omega)]; dsimp only [g]
                  rw [if_neg (by omega : ¬ u - j2 < N)]; simp
                · rw [if_neg h1u]; simp
            rw [h1]
            refine Finset.sum_bij (fun u _ => u - j1) ?_ ?_ ?_ ?_
            · intro u hu; have := Finset.mem_Ico.mp hu; simp only [Finset.mem_range]; omega
            · intro u1 hu1 u2 hu2 heq'
              have := Finset.mem_Ico.mp hu1; have := Finset.mem_Ico.mp hu2; omega
            · intro n hn; have := Finset.mem_range.mp hn
              exact ⟨n + j1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro u hu; have := Finset.mem_Ico.mp hu
              have hidx : u - j2 = (u - j1) + s := by omega
              rw [hidx]
          rw [hsum_eq]
          have hconj_eq : starRingEnd ℂ (∑ n ∈ Finset.range (N - s), f (n + s) * starRingEnd ℂ (f n)) =
              ∑ n ∈ Finset.range (N - s), f n * starRingEnd ℂ (f (n + s)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
          rw [← hconj_eq, Complex.conj_re]
          exact Complex.re_le_norm _
        · rw [if_neg hlt]
          have hgt : j1 < j2 := by omega
          set s := j2 - j1
          have hsum_eq : ∑ u ∈ Finset.range (N + H),
                (if j1 ≤ u then g (u - j1) else 0) *
                  starRingEnd ℂ (if j2 ≤ u then g (u - j2) else 0) =
              ∑ n ∈ Finset.range (N - s), f (n + s) * starRingEnd ℂ (f n) := by
            have h1 : ∑ u ∈ Finset.range (N + H),
                  (if j1 ≤ u then g (u - j1) else 0) *
                    starRingEnd ℂ (if j2 ≤ u then g (u - j2) else 0) =
                ∑ u ∈ Finset.Ico j2 (j1 + N), f (u - j1) * starRingEnd ℂ (f (u - j2)) := by
              have hsub : Finset.Ico j2 (j1 + N) ⊆ Finset.range (N + H) := by
                intro u hu; have := Finset.mem_Ico.mp hu; simp only [Finset.mem_range]; omega
              rw [← Finset.sum_subset hsub]
              · refine Finset.sum_congr rfl fun u hu => ?_
                have := Finset.mem_Ico.mp hu
                rw [if_pos (by omega), if_pos (by omega)]; dsimp only [g]
                rw [if_pos (by omega), if_pos (by omega)]
              · intro u hu hnot
                have := Finset.mem_range.mp hu; simp only [Finset.mem_Ico] at hnot
                by_cases h2u : j2 ≤ u
                · rw [if_pos (by omega), if_pos h2u]; dsimp only [g]
                  rw [if_neg (by omega)]; simp
                · rw [if_neg h2u]; simp
            rw [h1]
            refine Finset.sum_bij (fun u _ => u - j2) ?_ ?_ ?_ ?_
            · intro u hu; have := Finset.mem_Ico.mp hu; simp only [Finset.mem_range]; omega
            · intro u1 hu1 u2 hu2 heq'
              have := Finset.mem_Ico.mp hu1; have := Finset.mem_Ico.mp hu2; omega
            · intro n hn; have := Finset.mem_range.mp hn
              exact ⟨n + j2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro u hu; have := Finset.mem_Ico.mp hu
              have hidx : u - j1 = (u - j2) + s := by omega
              rw [hidx]
          rw [hsum_eq]
          exact Complex.re_le_norm _
    calc ∑ j1 ∈ Finset.range H, ∑ j2 ∈ Finset.range H,
            (∑ u ∈ Finset.range (N + H),
              (if j1 ≤ u then g (u - j1) else 0) *
                starRingEnd ℂ (if j2 ≤ u then g (u - j2) else 0)).re
        ≤ ∑ j1 ∈ Finset.range H, ∑ j2 ∈ Finset.range H,
            (if j1 = j2 then (N : ℝ)
            else if j2 < j1 then ‖∑ n ∈ Finset.range (N - (j1 - j2)), f (n + (j1 - j2)) * starRingEnd ℂ (f n)‖
            else ‖∑ n ∈ Finset.range (N - (j2 - j1)), f (n + (j2 - j1)) * starRingEnd ℂ (f n)‖) :=
          Finset.sum_le_sum fun j1 hj1 => Finset.sum_le_sum fun j2 hj2 => hpair j1 hj1 j2 hj2
      _ ≤ (H : ℝ) * ((N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1),
            ‖∑ n ∈ Finset.range (N - s), f (n + s) * starRingEnd ℂ (f n)‖) := by
          let T : ℕ → ℝ := fun s =>
            ‖∑ n ∈ Finset.range (N - s), f (n + s) * starRingEnd ℂ (f n)‖
          have hrow : ∀ j1 ∈ Finset.range H,
              ∑ j2 ∈ Finset.range H,
                (if j1 = j2 then (N : ℝ)
                else if j2 < j1 then T (j1 - j2) else T (j2 - j1)) ≤
              (N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1), T s := by
            intro j1 hj1
            have hj1H := Finset.mem_range.mp hj1
            have hdecomp : Finset.range H =
                Finset.range j1 ∪ (insert j1 (Finset.Ico (j1 + 1) H)) := by
              ext j2; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]; omega
            have hd1 : Disjoint (Finset.range j1) (insert j1 (Finset.Ico (j1 + 1) H)) := by
              rw [Finset.disjoint_iff_ne]
              intro a ha b hb; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at ha hb; omega
            have hnot : j1 ∉ Finset.Ico (j1 + 1) H := by simp
            rw [hdecomp, Finset.sum_union hd1, Finset.sum_insert hnot]
            have hdiag : (if j1 = j1 then (N : ℝ)
                else if j1 < j1 then T (j1 - j1) else T (j1 - j1)) = (N : ℝ) := by simp
            have hlo : ∑ j2 ∈ Finset.range j1,
                (if j1 = j2 then (N : ℝ) else if j2 < j1 then T (j1 - j2) else T (j2 - j1)) ≤
                ∑ s ∈ Finset.Icc 1 (H - 1), T s := by
              have heq1 : ∑ j2 ∈ Finset.range j1,
                  (if j1 = j2 then (N : ℝ) else if j2 < j1 then T (j1 - j2) else T (j2 - j1)) =
                  ∑ s ∈ Finset.Icc 1 j1, T s := by
                refine Finset.sum_bij (fun j2 _ => j1 - j2) ?_ ?_ ?_ ?_
                · intro j2 hj2; have := Finset.mem_range.mp hj2; simp only [Finset.mem_Icc]; omega
                · intro a ha b hb heq'
                  have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
                · intro s hs; have := Finset.mem_Icc.mp hs
                  exact ⟨j1 - s, Finset.mem_range.mpr (by omega), by omega⟩
                · intro j2 hj2; have := Finset.mem_range.mp hj2
                  rw [if_neg (by omega), if_pos (by omega)]
              rw [heq1]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
              intro s hs; have := Finset.mem_Icc.mp hs; simp only [Finset.mem_Icc]; omega
            have hhi : ∑ j2 ∈ Finset.Ico (j1 + 1) H,
                (if j1 = j2 then (N : ℝ) else if j2 < j1 then T (j1 - j2) else T (j2 - j1)) ≤
                ∑ s ∈ Finset.Icc 1 (H - 1), T s := by
              have heq2 : ∑ j2 ∈ Finset.Ico (j1 + 1) H,
                  (if j1 = j2 then (N : ℝ) else if j2 < j1 then T (j1 - j2) else T (j2 - j1)) =
                  ∑ s ∈ Finset.Icc 1 (H - 1 - j1), T s := by
                refine Finset.sum_bij (fun j2 _ => j2 - j1) ?_ ?_ ?_ ?_
                · intro j2 hj2; have := Finset.mem_Ico.mp hj2; simp only [Finset.mem_Icc]; omega
                · intro a ha b hb heq'
                  have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
                · intro s hs; have := Finset.mem_Icc.mp hs
                  exact ⟨j1 + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro j2 hj2; have := Finset.mem_Ico.mp hj2
                  rw [if_neg (by omega), if_neg (by omega)]
              rw [heq2]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
              intro s hs; have := Finset.mem_Icc.mp hs; simp only [Finset.mem_Icc]; omega
            linarith
          calc ∑ j1 ∈ Finset.range H, _
              ≤ ∑ _j1 ∈ Finset.range H, ((N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1), T s) :=
                Finset.sum_le_sum hrow
            _ = (H : ℝ) * ((N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1), T s) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcomb : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.range N, f n‖ ^ 2 ≤
      ((N + H : ℕ) : ℝ) * ((H : ℝ) * ((N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1),
        ‖∑ n ∈ Finset.range (N - s), f (n + s) * starRingEnd ℂ (f n)‖)) := by
    have h1 : ((H : ℝ) * ‖∑ n ∈ Finset.range N, f n‖) ^ 2 =
        (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.range N, f n‖ ^ 2 := by ring
    rw [← h1]
    exact hcs.trans (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
  have hdiv := div_le_div_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ (H : ℝ) ^ 2)
  have hlhs : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.range N, f n‖ ^ 2 / (H : ℝ) ^ 2 =
      ‖∑ n ∈ Finset.range N, f n‖ ^ 2 := by field_simp [hH_pos.ne']
  have hrhs : ((N + H : ℕ) : ℝ) * ((H : ℝ) * ((N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1),
        ‖∑ n ∈ Finset.range (N - s), f (n + s) * starRingEnd ℂ (f n)‖)) / (H : ℝ) ^ 2 =
      (((N + H : ℕ) : ℝ) / (H : ℝ)) * ((N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1),
        ‖∑ n ∈ Finset.range (N - s), f (n + s) * starRingEnd ℂ (f n)‖) := by
    field_simp [hH_pos.ne']
  linarith

lemma weyl_quad (N H : ℕ) (hH : 1 ≤ H) {A2 A1 A0 η : ℝ} (hη_pos : 0 < η)
    (hη : ∀ s ∈ Finset.Icc 1 H, ∀ z : ℤ, η ≤ |2 * (s : ℝ) * A2 - (z : ℝ)|) :
    ‖∑ n ∈ Finset.range N, e (A2 * (n : ℝ) ^ 2 + A1 * (n : ℝ) + A0)‖ ^ 2 ≤
      ((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hvdc := vdc_A (fun n => e (A2 * (n : ℝ) ^ 2 + A1 * (n : ℝ) + A0))
    (fun n => (norm_e _).le) N H hH
  have hsum_le : ∑ s ∈ Finset.Icc 1 (H - 1),
      ‖∑ n ∈ Finset.range (N - s),
        e (A2 * ((n + s : ℕ) : ℝ) ^ 2 + A1 * ((n + s : ℕ) : ℝ) + A0) *
          starRingEnd ℂ (e (A2 * (n : ℝ) ^ 2 + A1 * (n : ℝ) + A0))‖ ≤
      (H : ℝ) * (1 / (2 * η)) := by
    calc ∑ s ∈ Finset.Icc 1 (H - 1), _
        ≤ ∑ _s ∈ Finset.Icc 1 (H - 1), (1 / (2 * η)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsI := Finset.mem_Icc.mp hs
          have hphase : ∀ n ∈ Finset.range (N - s),
              e (A2 * ((n + s : ℕ) : ℝ) ^ 2 + A1 * ((n + s : ℕ) : ℝ) + A0) *
                starRingEnd ℂ (e (A2 * (n : ℝ) ^ 2 + A1 * (n : ℝ) + A0)) =
              e ((2 * (s : ℝ) * A2) * (n : ℝ) + (A2 * (s : ℝ) ^ 2 + A1 * (s : ℝ))) := by
            intro n _; rw [← e_sub]; congr 1; push_cast; ring
          rw [Finset.sum_congr rfl hphase]
          exact norm_sum_e_linear_le (N - s) hη_pos (hη s (Finset.mem_Icc.mpr ⟨hsI.1, by omega⟩))
      _ = ((Finset.Icc 1 (H - 1)).card : ℝ) * (1 / (2 * η)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (1 / (2 * η)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]; exact_mod_cast (by omega : H - 1 + 1 - 1 ≤ H)
  have h1 : (((N + H : ℕ) : ℝ) / (H : ℝ)) *
      ((N : ℝ) + 2 * ((H : ℝ) * (1 / (2 * η)))) =
      ((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η) := by
    field_simp [hH_pos.ne', hη_pos.ne']
  have h2 := mul_le_mul_of_nonneg_left (show (N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1), _ ≤
      (N : ℝ) + 2 * ((H : ℝ) * (1 / (2 * η))) by linarith) (by positivity : 0 ≤ ((N + H : ℕ) : ℝ) / (H : ℝ))
  linarith

lemma weyl_cubic (N H : ℕ) (hH : 1 ≤ H) {C3 C2 C1 C0 η : ℝ} (hη_pos : 0 < η)
    (hη : ∀ s1 ∈ Finset.Icc 1 H, ∀ s2 ∈ Finset.Icc 1 H,
      ∀ z : ℤ, η ≤ |6 * (s1 : ℝ) * (s2 : ℝ) * C3 - (z : ℝ)|) :
    ‖∑ n ∈ Finset.range N,
      e (C3 * (n : ℝ) ^ 3 + C2 * (n : ℝ) ^ 2 + C1 * (n : ℝ) + C0)‖ ^ 4 ≤
      10 * ((N + H : ℕ) : ℝ) ^ 3 * ((N : ℝ) / (H : ℝ) + 1 / η) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  set f : ℕ → ℂ := fun n => e (C3 * (n : ℝ) ^ 3 + C2 * (n : ℝ) ^ 2 + C1 * (n : ℝ) + C0)
  have hvdc := vdc_A f (fun n => (norm_e _).le) N H hH
  set T : ℕ → ℝ := fun s => ‖∑ n ∈ Finset.range (N - s), f (n + s) * starRingEnd ℂ (f n)‖
  have hsq : ‖∑ n ∈ Finset.range N, f n‖ ^ 4 ≤
      (((N + H : ℕ) : ℝ) / (H : ℝ)) ^ 2 *
        (2 * (N : ℝ) ^ 2 + 8 * (H : ℝ) * ∑ s ∈ Finset.Icc 1 (H - 1), T s ^ 2) := by
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hvdc 2
    have h4 : (‖∑ n ∈ Finset.range N, f n‖ ^ 2) ^ 2 = ‖∑ n ∈ Finset.range N, f n‖ ^ 4 := by ring
    rw [h4, mul_pow] at hpow
    have hcs : (∑ s ∈ Finset.Icc 1 (H - 1), (1 : ℝ) * T s) ^ 2 ≤
        (∑ _s ∈ Finset.Icc 1 (H - 1), (1 : ℝ) ^ 2) * ∑ s ∈ Finset.Icc 1 (H - 1), T s ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard_le : ((Finset.Icc 1 (H - 1)).card : ℝ) ≤ (H : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : H - 1 + 1 - 1 ≤ H)
    have hcs2 : (∑ s ∈ Finset.Icc 1 (H - 1), T s) ^ 2 ≤
        (H : ℝ) * ∑ s ∈ Finset.Icc 1 (H - 1), T s ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hab : ((N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1), T s) ^ 2 ≤
        2 * (N : ℝ) ^ 2 + 8 * (∑ s ∈ Finset.Icc 1 (H - 1), T s) ^ 2 := by
      nlinarith [sq_nonneg ((N : ℝ) - 2 * ∑ s ∈ Finset.Icc 1 (H - 1), T s)]
    have hcomb : ((N : ℝ) + 2 * ∑ s ∈ Finset.Icc 1 (H - 1), T s) ^ 2 ≤
        2 * (N : ℝ) ^ 2 + 8 * (H : ℝ) * ∑ s ∈ Finset.Icc 1 (H - 1), T s ^ 2 := by nlinarith
    exact hpow.trans (mul_le_mul_of_nonneg_left hcomb (sq_nonneg _))
  have hT2 : ∀ s ∈ Finset.Icc 1 (H - 1),
      T s ^ 2 ≤ ((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η) := by
    intro s hs
    have hsI := Finset.mem_Icc.mp hs
    have hphase : ∀ n ∈ Finset.range (N - s),
        f (n + s) * starRingEnd ℂ (f n) =
        e ((3 * (s : ℝ) * C3) * (n : ℝ) ^ 2 +
           (3 * (s : ℝ) ^ 2 * C3 + 2 * (s : ℝ) * C2) * (n : ℝ) +
           (C3 * (s : ℝ) ^ 3 + C2 * (s : ℝ) ^ 2 + C1 * (s : ℝ))) := by
      intro n _; dsimp only [f]; rw [← e_sub]; congr 1; push_cast; ring
    have hTs : T s = ‖∑ n ∈ Finset.range (N - s),
        e ((3 * (s : ℝ) * C3) * (n : ℝ) ^ 2 +
           (3 * (s : ℝ) ^ 2 * C3 + 2 * (s : ℝ) * C2) * (n : ℝ) +
           (C3 * (s : ℝ) ^ 3 + C2 * (s : ℝ) ^ 2 + C1 * (s : ℝ)))‖ := by
      dsimp only [T]; rw [Finset.sum_congr rfl hphase]
    rw [hTs]
    have hq := weyl_quad (N - s) H hH hη_pos (A2 := 3 * (s : ℝ) * C3)
      (A1 := 3 * (s : ℝ) ^ 2 * C3 + 2 * (s : ℝ) * C2)
      (A0 := C3 * (s : ℝ) ^ 3 + C2 * (s : ℝ) ^ 2 + C1 * (s : ℝ))
      (fun s2 hs2 z => by
        have hmul : 2 * (s2 : ℝ) * (3 * (s : ℝ) * C3) = 6 * (s : ℝ) * (s2 : ℝ) * C3 := by ring
        rw [hmul]; exact hη s (Finset.mem_Icc.mpr ⟨hsI.1, by omega⟩) s2 hs2 z)
    have h1 : (((N - s) + H : ℕ) : ℝ) ≤ ((N + H : ℕ) : ℝ) := by exact_mod_cast (by omega : N - s + H ≤ N + H)
    have h2 : ((N - s : ℕ) : ℝ) / (H : ℝ) ≤ (N : ℝ) / (H : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le N s) hH_pos.le
    exact hq.trans (mul_le_mul h1 (by linarith) (by positivity) (by positivity))
  have hsum_T2 : ∑ s ∈ Finset.Icc 1 (H - 1), T s ^ 2 ≤
      (H : ℝ) * (((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η)) := by
    calc ∑ s ∈ Finset.Icc 1 (H - 1), T s ^ 2
        ≤ ∑ _s ∈ Finset.Icc 1 (H - 1), (((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η)) :=
          Finset.sum_le_sum hT2
      _ = ((Finset.Icc 1 (H - 1)).card : ℝ) * (((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]; exact_mod_cast (by omega : H - 1 + 1 - 1 ≤ H)
  have hN2 : 2 * (N : ℝ) ^ 2 ≤ 2 * (H : ℝ) ^ 2 * (((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η)) := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hN_le : (N : ℝ) ≤ ((N + H : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + H)
    have h1 : (N : ℝ) ^ 2 = (H : ℝ) * ((N : ℝ) * ((N : ℝ) / (H : ℝ))) := by field_simp [hH_pos.ne']
    have h2 : (N : ℝ) * ((N : ℝ) / (H : ℝ)) ≤ ((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η) :=
      mul_le_mul hN_le (by linarith [show (0 : ℝ) < 1 / η by positivity]) (by positivity) (by positivity)
    have h3 : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
    nlinarith [show 0 ≤ ((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η) by positivity]
  have hbr : 2 * (N : ℝ) ^ 2 + 8 * (H : ℝ) * ∑ s ∈ Finset.Icc 1 (H - 1), T s ^ 2 ≤
      10 * (H : ℝ) ^ 2 * (((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η)) := by nlinarith
  have hfin := hsq.trans (mul_le_mul_of_nonneg_left hbr (sq_nonneg _))
  have hrhs : (((N + H : ℕ) : ℝ) / (H : ℝ)) ^ 2 *
      (10 * (H : ℝ) ^ 2 * (((N + H : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ) + 1 / η))) =
      10 * ((N + H : ℕ) : ℝ) ^ 3 * ((N : ℝ) / (H : ℝ) + 1 / η) := by field_simp [hH_pos.ne']
  linarith

lemma taylor_neg_quarter {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |(1 + u) ^ (-(1 : ℝ) / 4) - (1 - u / 4 + 5 / 32 * u ^ 2 - 15 / 128 * u ^ 3)| ≤ 4 * u ^ 4 := by
  set a : ℝ := (1 + u) ^ (-(1 : ℝ) / 4)
  set P : ℝ := 1 - u / 4 + 5 / 32 * u ^ 2 - 15 / 128 * u ^ 3
  have h1u_pos : 0 < 1 + u := by linarith
  have ha_pos : 0 < a := Real.rpow_pos_of_pos h1u_pos _
  have ha4 : a ^ 4 = (1 + u)⁻¹ := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1u_pos.le]
    norm_num
    exact Real.rpow_neg_one (1 + u)
  have hP_ge : (1 : ℝ) / 2 ≤ P := by
    dsimp only [P]
    have hu2 : u ^ 2 ≤ u / 2 := by nlinarith
    have hu3 : u ^ 3 ≤ u ^ 2 / 2 := by nlinarith
    nlinarith
  have ha_ge : (1 : ℝ) / 2 ≤ a := by
    by_contra hlt
    push Not at hlt
    have h4 : a ^ 4 < ((1 : ℝ) / 2) ^ 4 := pow_lt_pow_left₀ hlt ha_pos.le (by norm_num)
    rw [ha4] at h4
    have hinv : (1 : ℝ) / 2 ≤ (1 + u)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) h1u_pos]; linarith
    norm_num at h4; linarith
  have hpoly : |(1 + u) * P ^ 4 - 1| ≤ 2 * u ^ 4 := by
    have hexp : (1 + u) * P ^ 4 - 1 =
        u ^ 4 * (50625 / 268435456 * u ^ 9 - 219375 / 268435456 * u ^ 8 +
          43875 / 16777216 * u ^ 7 - 92625 / 8388608 * u ^ 6 +
          13325 / 524288 * u ^ 5 - 55575 / 1048576 * u ^ 4 +
          2145 / 16384 * u ^ 3 - 1365 / 8192 * u ^ 2 +
          117 / 512 * u - 195 / 512) := by dsimp only [P]; ring
    rw [hexp, abs_mul, abs_of_nonneg (pow_nonneg hu0 4)]
    have hup : ∀ k : ℕ, 0 ≤ u ^ k ∧ u ^ k ≤ 1 := fun k =>
      ⟨pow_nonneg hu0 k, pow_le_one₀ hu0 (by linarith)⟩
    have h1 := hup 1; have h2 := hup 2; have h3 := hup 3; have h4 := hup 4
    have h5 := hup 5; have h6 := hup 6; have h7 := hup 7; have h8 := hup 8; have h9 := hup 9
    have hbd : |50625 / 268435456 * u ^ 9 - 219375 / 268435456 * u ^ 8 +
          43875 / 16777216 * u ^ 7 - 92625 / 8388608 * u ^ 6 +
          13325 / 524288 * u ^ 5 - 55575 / 1048576 * u ^ 4 +
          2145 / 16384 * u ^ 3 - 1365 / 8192 * u ^ 2 +
          117 / 512 * u - 195 / 512| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [pow_nonneg hu0 4]
  have hdiff4 : |P ^ 4 - a ^ 4| ≤ 2 * u ^ 4 := by
    have hrew : P ^ 4 - a ^ 4 = ((1 + u) * P ^ 4 - 1) / (1 + u) := by
      rw [ha4]; field_simp [h1u_pos.ne']
    rw [hrew, abs_div, abs_of_pos h1u_pos]
    have h1 : |(1 + u) * P ^ 4 - 1| / (1 + u) ≤ |(1 + u) * P ^ 4 - 1| :=
      div_le_self (abs_nonneg _) (by linarith)
    linarith
  have hfac : P ^ 4 - a ^ 4 = (P - a) * (P ^ 3 + P ^ 2 * a + P * a ^ 2 + a ^ 3) := by ring
  have hsum_ge : (1 : ℝ) / 2 ≤ P ^ 3 + P ^ 2 * a + P * a ^ 2 + a ^ 3 := by
    have hP2 : (1 : ℝ) / 4 ≤ P ^ 2 := by nlinarith
    have ha2 : (1 : ℝ) / 4 ≤ a ^ 2 := by nlinarith
    have hP3 : (1 : ℝ) / 8 ≤ P ^ 3 := by nlinarith
    have ha3 : (1 : ℝ) / 8 ≤ a ^ 3 := by nlinarith
    nlinarith
  rw [hfac, abs_mul, abs_of_pos (by linarith : 0 < P ^ 3 + P ^ 2 * a + P * a ^ 2 + a ^ 3)] at hdiff4
  rw [abs_sub_comm]
  nlinarith [abs_nonneg (P - a)]

lemma taylor_three_quarters {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |(1 + u) ^ ((3 : ℝ) / 4) - (1 + 3 / 4 * u - 3 / 32 * u ^ 2 + 5 / 128 * u ^ 3)| ≤ u ^ 4 := by
  set a : ℝ := (1 + u) ^ ((3 : ℝ) / 4)
  set Q : ℝ := 1 + 3 / 4 * u - 3 / 32 * u ^ 2 + 5 / 128 * u ^ 3
  have h1u_pos : 0 < 1 + u := by linarith
  have ha4 : a ^ 4 = (1 + u) ^ 3 := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1u_pos.le]; norm_num
  have hQ_ge : 1 ≤ Q := by
    have hu2 : u ^ 2 ≤ u / 2 := by nlinarith
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    dsimp only [Q]; linarith
  have ha_ge : 1 ≤ a := Real.one_le_rpow (by linarith) (by norm_num)
  have hpoly : |Q ^ 4 - a ^ 4| ≤ u ^ 4 := by
    rw [ha4]
    have hexp : Q ^ 4 - (1 + u) ^ 3 =
        u ^ 4 * (625 / 268435456 * u ^ 8 - 375 / 16777216 * u ^ 7 +
          2175 / 8388608 * u ^ 6 - 1235 / 1048576 * u ^ 5 +
          6921 / 1048576 * u ^ 4 - 153 / 16384 * u ^ 3 +
          291 / 8192 * u ^ 2 + 9 / 64 * u + 45 / 512) := by dsimp only [Q]; ring
    rw [hexp, abs_mul, abs_of_nonneg (pow_nonneg hu0 4)]
    have hup : ∀ k : ℕ, 0 ≤ u ^ k ∧ u ^ k ≤ 1 := fun k =>
      ⟨pow_nonneg hu0 k, pow_le_one₀ hu0 (by linarith)⟩
    have h1 := hup 1; have h2 := hup 2; have h3 := hup 3; have h4 := hup 4
    have h5 := hup 5; have h6 := hup 6; have h7 := hup 7; have h8 := hup 8
    have hbd : |625 / 268435456 * u ^ 8 - 375 / 16777216 * u ^ 7 +
          2175 / 8388608 * u ^ 6 - 1235 / 1048576 * u ^ 5 +
          6921 / 1048576 * u ^ 4 - 153 / 16384 * u ^ 3 +
          291 / 8192 * u ^ 2 + 9 / 64 * u + 45 / 512| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [pow_nonneg hu0 4]
  have hfac : Q ^ 4 - a ^ 4 = (Q - a) * (Q ^ 3 + Q ^ 2 * a + Q * a ^ 2 + a ^ 3) := by ring
  have hsum_ge : 4 ≤ Q ^ 3 + Q ^ 2 * a + Q * a ^ 2 + a ^ 3 := by
    have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have hQ3 : 1 ≤ Q ^ 3 := by nlinarith
    have ha3 : 1 ≤ a ^ 3 := by nlinarith
    nlinarith
  rw [hfac, abs_mul, abs_of_pos (by linarith : 0 < Q ^ 3 + Q ^ 2 * a + Q * a ^ 2 + a ^ 3)] at hpoly
  rw [abs_sub_comm]
  nlinarith [abs_nonneg (Q - a)]

lemma taylor_inv {u : ℝ} (hu0 : 0 ≤ u) : |(1 + u)⁻¹ - (1 - u)| ≤ u ^ 2 := by
  have h1u : 0 < 1 + u := by linarith
  have heq : (1 + u)⁻¹ - (1 - u) = u ^ 2 / (1 + u) := by field_simp [h1u.ne']; ring
  rw [heq, abs_of_nonneg (by positivity)]
  exact div_le_self (sq_nonneg u) (by linarith)

noncomputable def fejerKernel (M : ℕ) (t : ℝ) : ℝ :=
  (1 / (M : ℝ)) * ‖∑ j ∈ Finset.range M, e ((j : ℝ) * t)‖ ^ 2

noncomputable def fejerCoeff (M : ℕ) (y : ℝ) (j : ℤ) : ℂ :=
  ((1 - (|j| : ℝ) / (M : ℝ) : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1, e ((y - (j : ℝ)) * u)

lemma fejerKernel_nonneg (M : ℕ) (t : ℝ) : 0 ≤ fejerKernel M t := by
  unfold fejerKernel; positivity

lemma fejerKernel_eq_sum {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    (fejerKernel M t : ℂ) =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((1 - (|j| : ℝ) / (M : ℝ) : ℝ) : ℂ) * e ((j : ℝ) * t) := by
  have hM_cne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hsq : ((‖∑ j ∈ Finset.range M, e ((j : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j1 ∈ Finset.range M, ∑ j2 ∈ Finset.range M, e ((((j1 : ℤ) - (j2 : ℤ)) : ℝ) * t) := by
    set S : ℂ := ∑ j ∈ Finset.range M, e ((j : ℝ) * t)
    have h1 : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
      rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    rw [h1]; dsimp only [S]; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    unfold e; rw [← Complex.exp_conj]
    have hc : starRingEnd ℂ ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (((j2 : ℝ) * t : ℝ) : ℂ)) =
        -((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (((j2 : ℝ) * t : ℝ) : ℂ)) := by
      simp [map_mul, Complex.conj_ofReal, map_ofNat]
    rw [hc, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcount : ∑ j1 ∈ Finset.range M, ∑ j2 ∈ Finset.range M,
        e ((((j1 : ℤ) - (j2 : ℤ)) : ℝ) * t) =
      ∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (((M : ℝ) - (|d| : ℝ) : ℝ) : ℂ) * e ((d : ℝ) * t) := by
    rw [← Finset.sum_product']
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.range M) ×ˢ (Finset.range M))
      (t := Finset.Icc (-(M : ℤ)) (M : ℤ))
      (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (f := fun p : ℕ × ℕ => e ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * t))
      (fun p hp => by
        have hp1 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        have hp2 := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        simp only [Finset.mem_Icc]; omega)
    rw [← hfiber]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdI := Finset.mem_Icc.mp hd
    have hcongr : ∑ p ∈ ((Finset.range M) ×ˢ (Finset.range M)).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d),
          e ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * t) =
        ∑ _p ∈ ((Finset.range M) ×ˢ (Finset.range M)).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d),
          e ((d : ℝ) * t) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have h1 : (((p.1 : ℤ) : ℝ) - ((p.2 : ℤ) : ℝ)) = (d : ℝ) := by
        have h2 := (Finset.mem_filter.mp hp).2
        have h3 : ((((p.1 : ℤ) - (p.2 : ℤ)) : ℤ) : ℝ) = (d : ℝ) := by exact_mod_cast h2
        simpa using h3
      rw [h1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (((Finset.range M) ×ˢ (Finset.range M)).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d)).card =
        M - d.natAbs := by
      rw [← Finset.card_range (M - d.natAbs)]
      by_cases hd0 : 0 ≤ d
      · refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have h2 := (Finset.mem_filter.mp hp).2
          have hp1 := Finset.mem_range.mp h1.1; have hp2 := Finset.mem_range.mp h1.2
          simp only [Finset.mem_range]; omega
        · intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
          ext <;> omega
        · intro b hb; have hb' := Finset.mem_range.mp hb
          refine ⟨(b + d.natAbs, b), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      · refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have h2 := (Finset.mem_filter.mp hp).2
          have hp1 := Finset.mem_range.mp h1.1; have hp2 := Finset.mem_range.mp h1.2
          simp only [Finset.mem_range]; omega
        · intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
          ext <;> omega
        · intro a ha; have ha' := Finset.mem_range.mp ha
          refine ⟨(a, a + d.natAbs), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hcard]
    have hd_le : d.natAbs ≤ M := by omega
    have hcast : ((M - d.natAbs : ℕ) : ℝ) = (M : ℝ) - (|d| : ℝ) := by
      rw [Nat.cast_sub hd_le]; congr 1
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact_mod_cast hcast
  unfold fejerKernel
  rw [Complex.ofReal_mul, hsq, hcount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]; congr 1
  rw [Complex.ofReal_div, Complex.ofReal_one]; push_cast; field_simp [hM_cne]

lemma integral_e_int_unit (j : ℤ) :
    ∫ t in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), e ((j : ℝ) * t) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj
    simp [e, intervalIntegral.integral_const]; norm_num
  · rw [if_neg hj]
    have hc : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (j : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')
        · exact Complex.I_ne_zero
      · exact_mod_cast hj
    have heq : (fun t : ℝ => e ((j : ℝ) * t)) =
        fun t : ℝ => Complex.exp (((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (j : ℂ)) * (t : ℂ)) := by
      ext t; unfold e; congr 1; push_cast; ring
    rw [heq, integral_exp_mul_complex hc]
    have hnum : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((1 / 2 : ℝ) : ℂ)) -
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((-(1 / 2) : ℝ) : ℂ)) = 0 := by
      have hdiff : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((-(1 / 2) : ℝ) : ℂ)) *
            Complex.exp ((j : ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hdiff, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
    rw [hnum, zero_div]

lemma integral_fejerKernel_eq_one {M : ℕ} (hM : 1 ≤ M) :
    ∫ t in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), fejerKernel M t = 1 := by
  have hC : ((∫ t in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), fejerKernel M t : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [fejerKernel_eq_sum hM]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_e_int_unit]
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; exfalso; apply h0; simp only [Finset.mem_Icc]; omega
    · intro j _; apply Continuous.intervalIntegrable; unfold e; continuity
  exact_mod_cast hC

lemma fejer_approx_exp_fract {M : ℕ} (hM : 1 ≤ M) {y δ : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖fejerCoeff M y j‖ ≤ 5 + 2 * Real.log (M : ℝ)) ∧
    (∀ x : ℝ, ‖∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fejerCoeff M y j * e ((j : ℝ) * x)‖ ≤ 1) ∧
    (∀ x : ℝ, (∀ z : ℤ, 2 * δ ≤ |x - (z : ℝ)|) →
      ‖e (y * Int.fract x) - ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fejerCoeff M y j * e ((j : ℝ) * x)‖ ≤
        2 * Real.pi * δ + 1 / (2 * (M : ℝ) * δ ^ 2)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hK_cont : Continuous (fun t => fejerKernel M t) := by unfold fejerKernel e; continuity
  have hl1 : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖fejerCoeff M y j‖ ≤ 5 + 2 * Real.log (M : ℝ) := by
    have hterm : ∀ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ‖fejerCoeff M y j‖ ≤ if j.natAbs ≤ 1 then (1 : ℝ) else 1 / ((j.natAbs - 1 : ℕ) : ℝ) := by
      intro j hj
      have hjI := Finset.mem_Icc.mp hj
      unfold fejerCoeff
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hwt_nn : 0 ≤ 1 - (|j| : ℝ) / (M : ℝ) := by
        have : (|j| : ℝ) ≤ (M : ℝ) := by exact_mod_cast (abs_le.mpr ⟨hjI.1, hjI.2⟩)
        have : (|j| : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr this
        linarith
      have hwt_le1 : |1 - (|j| : ℝ) / (M : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg hwt_nn]; linarith [show 0 ≤ (|j| : ℝ) / (M : ℝ) by positivity]
      have hint_le1 : ‖∫ u in (0 : ℝ)..1, e ((y - (j : ℝ)) * u)‖ ≤ 1 := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := 1) (f := fun u => e ((y - (j : ℝ)) * u)) (fun u _ => (norm_e _).le)
        simpa using h
      by_cases hj1 : j.natAbs ≤ 1
      · rw [if_pos hj1]; nlinarith [norm_nonneg (∫ u in (0 : ℝ)..1, e ((y - (j : ℝ)) * u))]
      · rw [if_neg hj1]
        have hj2 : 2 ≤ j.natAbs := by omega
        have hsub_ge : ((j.natAbs - 1 : ℕ) : ℝ) ≤ |y - (j : ℝ)| := by
          have hj_abs : (j.natAbs : ℝ) = |(j : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rw [Nat.cast_sub (by omega : 1 ≤ j.natAbs), Nat.cast_one, hj_abs]
          have htri : |(j : ℝ)| - |y| ≤ |y - (j : ℝ)| := by
            rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (j : ℝ) y
          rw [abs_of_nonneg hy0] at htri; linarith
        have hsub_pos : (0 : ℝ) < ((j.natAbs - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j.natAbs - 1)
        have hyj_ne : y - (j : ℝ) ≠ 0 := by intro h0; rw [h0, abs_zero] at hsub_ge; linarith
        have hc : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((y - (j : ℝ) : ℝ) : ℂ) ≠ 0 := by
          apply mul_ne_zero
          · apply mul_ne_zero
            · apply mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')
            · exact Complex.I_ne_zero
          · exact_mod_cast hyj_ne
        have heq : (fun u : ℝ => e ((y - (j : ℝ)) * u)) =
            fun u : ℝ => Complex.exp (((2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((y - (j : ℝ) : ℝ) : ℂ)) * (u : ℂ)) := by
          ext u; unfold e; congr 1; push_cast; ring
        rw [heq, integral_exp_mul_complex hc, norm_div]
        have hnum_le : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y - (j : ℝ) : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) -
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y - (j : ℝ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ))‖ ≤ 2 := by
          have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y - (j : ℝ) : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) =
              e (y - (j : ℝ)) := by unfold e; congr 1; push_cast; ring
          have h0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y - (j : ℝ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
          rw [h1, h0]
          calc ‖e (y - (j : ℝ)) - 1‖ ≤ ‖e (y - (j : ℝ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_e, norm_one]; norm_num
        have hden : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((y - (j : ℝ) : ℝ) : ℂ)‖ =
            2 * Real.pi * |y - (j : ℝ)| := by
          simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
        rw [hden]
        have hdiv1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y - (j : ℝ) : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) -
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y - (j : ℝ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ))‖ /
            (2 * Real.pi * |y - (j : ℝ)|) ≤ 1 / ((j.natAbs - 1 : ℕ) : ℝ) := by
          have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
          have hd_ge : 2 * ((j.natAbs - 1 : ℕ) : ℝ) ≤ 2 * Real.pi * |y - (j : ℝ)| := by nlinarith
          calc _ ≤ 2 / (2 * Real.pi * |y - (j : ℝ)|) := div_le_div_of_nonneg_right hnum_le (by positivity)
            _ ≤ 2 / (2 * ((j.natAbs - 1 : ℕ) : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hd_ge
            _ = 1 / ((j.natAbs - 1 : ℕ) : ℝ) := by field_simp [hsub_pos.ne']
        have hq_nn : 0 ≤ ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y - (j : ℝ) : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) -
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y - (j : ℝ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ))‖ /
            (2 * Real.pi * |y - (j : ℝ)|) := by positivity
        nlinarith [abs_nonneg (1 - (|j| : ℝ) / (M : ℝ))]
    have hharm : ∀ K : ℕ, 1 ≤ K → ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
      intro K hK
      induction K with
      | zero => omega
      | succ n ih =>
        by_cases hn : n = 0
        · subst hn; simp
        · have hn1 : 1 ≤ n := by omega
          have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
          rw [hsplit, Finset.sum_insert hnot]
          have hstep : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
            have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
            rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
            have hlhs : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
              push_cast; field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]; ring
            linarith
          linarith [ih hn1]
    calc ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖fejerCoeff M y j‖
        ≤ ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (if j.natAbs ≤ 1 then (1 : ℝ) else 1 / ((j.natAbs - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ ≤ 3 + 2 * ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) := by
          have hsplit : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆
              (Finset.Icc (-1 : ℤ) 1) ∪ (Finset.Icc (2 : ℤ) (M : ℤ) ∪ Finset.Icc (-(M : ℤ)) (-2 : ℤ)) := by
            intro j hj; simp only [Finset.mem_Icc, Finset.mem_union] at hj ⊢; omega
          have hsum_sub : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                (if j.natAbs ≤ 1 then (1 : ℝ) else 1 / ((j.natAbs - 1 : ℕ) : ℝ)) ≤
              ∑ _j ∈ Finset.Icc (-1 : ℤ) 1, (1 : ℝ) +
              ∑ j ∈ Finset.Icc (2 : ℤ) (M : ℤ), (1 / ((j.natAbs - 1 : ℕ) : ℝ)) +
              ∑ j ∈ Finset.Icc (-(M : ℤ)) (-2 : ℤ), (1 / ((j.natAbs - 1 : ℕ) : ℝ)) := by
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun j : ℤ => if j.natAbs ≤ 1 then (1 : ℝ) else 1 / ((j.natAbs - 1 : ℕ) : ℝ))
              hsplit (fun _ _ _ => by split_ifs <;> positivity)
            have hd1 : Disjoint (Finset.Icc (-1 : ℤ) 1)
                (Finset.Icc (2 : ℤ) (M : ℤ) ∪ Finset.Icc (-(M : ℤ)) (-2 : ℤ)) := by
              rw [Finset.disjoint_iff_ne]
              intro a ha b hb; simp only [Finset.mem_Icc, Finset.mem_union] at ha hb; omega
            have hd2 : Disjoint (Finset.Icc (2 : ℤ) (M : ℤ)) (Finset.Icc (-(M : ℤ)) (-2 : ℤ)) := by
              rw [Finset.disjoint_iff_ne]
              intro a ha b hb; simp only [Finset.mem_Icc] at ha hb; omega
            rw [Finset.sum_union hd1, Finset.sum_union hd2] at h1
            have hs0 : ∑ j ∈ Finset.Icc (-1 : ℤ) 1,
                (if j.natAbs ≤ 1 then (1 : ℝ) else 1 / ((j.natAbs - 1 : ℕ) : ℝ)) =
                ∑ _j ∈ Finset.Icc (-1 : ℤ) 1, (1 : ℝ) :=
              Finset.sum_congr rfl fun j hj => by have := Finset.mem_Icc.mp hj; rw [if_pos (by omega)]
            have hs1 : ∑ j ∈ Finset.Icc (2 : ℤ) (M : ℤ),
                (if j.natAbs ≤ 1 then (1 : ℝ) else 1 / ((j.natAbs - 1 : ℕ) : ℝ)) =
                ∑ j ∈ Finset.Icc (2 : ℤ) (M : ℤ), (1 / ((j.natAbs - 1 : ℕ) : ℝ)) :=
              Finset.sum_congr rfl fun j hj => by have := Finset.mem_Icc.mp hj; rw [if_neg (by omega)]
            have hs2 : ∑ j ∈ Finset.Icc (-(M : ℤ)) (-2 : ℤ),
                (if j.natAbs ≤ 1 then (1 : ℝ) else 1 / ((j.natAbs - 1 : ℕ) : ℝ)) =
                ∑ j ∈ Finset.Icc (-(M : ℤ)) (-2 : ℤ), (1 / ((j.natAbs - 1 : ℕ) : ℝ)) :=
              Finset.sum_congr rfl fun j hj => by have := Finset.mem_Icc.mp hj; rw [if_neg (by omega)]
            linarith
          have hmid : ∑ _j ∈ Finset.Icc (-1 : ℤ) 1, (1 : ℝ) = 3 := by
            rw [Finset.sum_const, Int.card_Icc]; norm_num; simp
          have hpos_le : ∑ j ∈ Finset.Icc (2 : ℤ) (M : ℤ), (1 / ((j.natAbs - 1 : ℕ) : ℝ)) ≤
              ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) := by
            have heq : ∑ j ∈ Finset.Icc (2 : ℤ) (M : ℤ), (1 / ((j.natAbs - 1 : ℕ) : ℝ)) =
                ∑ k ∈ Finset.Icc 1 (M - 1), (1 / (k : ℝ)) := by
              refine Finset.sum_bij (fun j _ => j.natAbs - 1) ?_ ?_ ?_ ?_
              · intro j hj; have := Finset.mem_Icc.mp hj; simp only [Finset.mem_Icc]; omega
              · intro a ha b hb heq'
                have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
              · intro k hk; have := Finset.mem_Icc.mp hk
                exact ⟨((k + 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [heq]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro k hk; have := Finset.mem_Icc.mp hk; simp only [Finset.mem_Icc]; omega
          have hneg_le : ∑ j ∈ Finset.Icc (-(M : ℤ)) (-2 : ℤ), (1 / ((j.natAbs - 1 : ℕ) : ℝ)) ≤
              ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) := by
            have heq : ∑ j ∈ Finset.Icc (-(M : ℤ)) (-2 : ℤ), (1 / ((j.natAbs - 1 : ℕ) : ℝ)) =
                ∑ k ∈ Finset.Icc 1 (M - 1), (1 / (k : ℝ)) := by
              refine Finset.sum_bij (fun j _ => j.natAbs - 1) ?_ ?_ ?_ ?_
              · intro j hj; have := Finset.mem_Icc.mp hj; simp only [Finset.mem_Icc]; omega
              · intro a ha b hb heq'
                have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
              · intro k hk; have := Finset.mem_Icc.mp hk
                exact ⟨-((k + 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [heq]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro k hk; have := Finset.mem_Icc.mp hk; simp only [Finset.mem_Icc]; omega
          linarith
      _ ≤ 5 + 2 * Real.log (M : ℝ) := by linarith [hharm M hM]
  have hconv : ∀ x : ℝ,
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fejerCoeff M y j * e ((j : ℝ) * x) =
        ∫ t in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), e (y * Int.fract (x - t)) * (fejerKernel M t : ℂ) := by
    intro x
    simp_rw [fejerKernel_eq_sum hM, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hpull : (fun t : ℝ => e (y * Int.fract (x - t)) *
          (((1 - (|j| : ℝ) / (M : ℝ) : ℝ) : ℂ) * e ((j : ℝ) * t))) =
          fun t : ℝ => ((1 - (|j| : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            (e (y * Int.fract (x - t)) * e ((j : ℝ) * t)) := by ext t; ring
      rw [hpull, intervalIntegral.integral_const_mul]
      unfold fejerCoeff; rw [mul_assoc]; congr 1
      have hsub : ∫ t in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), e (y * Int.fract (x - t)) * e ((j : ℝ) * t) =
          ∫ u in (x - 1 / 2)..(x + 1 / 2), e (y * Int.fract u) * e ((j : ℝ) * (x - u)) := by
        have h := intervalIntegral.integral_comp_sub_left
          (fun u : ℝ => e (y * Int.fract u) * e ((j : ℝ) * (x - u))) x
          (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        rw [show x - (-(1 / 2 : ℝ)) = x + 1 / 2 by ring] at h
        have h3 : (fun t : ℝ => e (y * Int.fract (x - t)) * e ((j : ℝ) * (x - (x - t)))) =
            fun t : ℝ => e (y * Int.fract (x - t)) * e ((j : ℝ) * t) := by
          ext t; congr 2; ring
        rw [h3] at h; exact h
      rw [hsub]
      have hfac : (fun u : ℝ => e (y * Int.fract u) * e ((j : ℝ) * (x - u))) =
          fun u : ℝ => e ((j : ℝ) * x) * (e (y * Int.fract u) * e (-((j : ℝ) * u))) := by
        ext u; have : (j : ℝ) * (x - u) = (j : ℝ) * x + (-((j : ℝ) * u)) := by ring
        rw [this, e_add]; ring
      rw [hfac, intervalIntegral.integral_const_mul, mul_comm (e ((j : ℝ) * x))]
      congr 1
      have hper : Function.Periodic (fun u : ℝ => e (y * Int.fract u) * e (-((j : ℝ) * u))) 1 := by
        intro u; dsimp only; rw [Int.fract_add_one]; congr 1
        have : -((j : ℝ) * (u + 1)) = -((j : ℝ) * u) + ((-j : ℤ) : ℝ) := by push_cast; ring
        rw [this, e_add_int]
      have hshift := hper.intervalIntegral_add_eq (x - 1 / 2) 0
      rw [show x - 1 / 2 + 1 = x + 1 / 2 by ring, zero_add] at hshift
      rw [hshift]
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ u ∂MeasureTheory.volume, u ≠ (1 : ℝ) := MeasureTheory.ae_iff.mpr (by simp)
      filter_upwards [hae] with u hu hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      rw [Int.fract_eq_self.mpr ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hu⟩, ← e_add]
      congr 1; ring
    · intro j _
      have hm : Measurable (fun t : ℝ => e (y * Int.fract (x - t)) *
          (((1 - (|j| : ℝ) / (M : ℝ) : ℝ) : ℂ) * e ((j : ℝ) * t))) := by unfold e; measurability
      refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
      refine MeasureTheory.Integrable.mono'
        (g := fun _ : ℝ => |1 - (|j| : ℝ) / (M : ℝ)|)
        (MeasureTheory.integrableOn_const (by simp)) hm.aestronglyMeasurable ?_
      filter_upwards with t
      rw [norm_mul, norm_mul, norm_e, norm_e, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hunif : ∀ x : ℝ, ‖∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fejerCoeff M y j * e ((j : ℝ) * x)‖ ≤ 1 := by
    intro x; rw [hconv x]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (f := fun t => e (y * Int.fract (x - t)) * (fejerKernel M t : ℂ))
      (g := fun t => fejerKernel M t) (by norm_num)
      (by
        filter_upwards with t _
        rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (fejerKernel_nonneg M t)])
      (hK_cont.intervalIntegrable _ _)
    linarith [integral_fejerKernel_eq_one hM]
  have herr : ∀ x : ℝ, (∀ z : ℤ, 2 * δ ≤ |x - (z : ℝ)|) →
      ‖e (y * Int.fract x) - ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fejerCoeff M y j * e ((j : ℝ) * x)‖ ≤
        2 * Real.pi * δ + 1 / (2 * (M : ℝ) * δ ^ 2) := by
    intro x hx; rw [hconv x]
    have hconst : e (y * Int.fract x) =
        ∫ t in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), e (y * Int.fract x) * (fejerKernel M t : ℂ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_fejerKernel_eq_one hM, Complex.ofReal_one, mul_one]
    have hint1 : IntervalIntegrable (fun t => e (y * Int.fract x) * (fejerKernel M t : ℂ))
        MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
      (Continuous.const_mul (Complex.continuous_ofReal.comp hK_cont) _).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t => e (y * Int.fract (x - t)) * (fejerKernel M t : ℂ))
        MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr ?_
      have hm2 : Measurable (fun t : ℝ => e (y * Int.fract (x - t)) * (fejerKernel M t : ℂ)) :=
        (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp (measurable_const.mul
            (measurable_fract.comp (measurable_const.sub measurable_id)))))).mul
          (Complex.continuous_ofReal.measurable.comp hK_cont.measurable)
      refine MeasureTheory.Integrable.mono' (g := fun t => fejerKernel M t)
        hK_cont.integrableOn_Icc hm2.aestronglyMeasurable ?_
      filter_upwards with t
      rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fejerKernel_nonneg M t)]
    have hsub_int : e (y * Int.fract x) -
        ∫ t in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), e (y * Int.fract (x - t)) * (fejerKernel M t : ℂ) =
        ∫ t in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
          (e (y * Int.fract x) - e (y * Int.fract (x - t))) * (fejerKernel M t : ℂ) := by
      conv_lhs => rw [hconst]
      rw [← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hsub_int]
    let g : ℝ → ℝ := fun t =>
      if |t| ≤ δ then 2 * Real.pi * δ * fejerKernel M t
      else 1 / (2 * (M : ℝ) * δ ^ 2)
    have hdom_cont : Continuous (fun t => 2 * Real.pi * δ * fejerKernel M t + 1 / (2 * (M : ℝ) * δ ^ 2)) :=
      (continuous_const.mul hK_cont).add continuous_const
    have hg_int : IntervalIntegrable g MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr ?_
      refine MeasureTheory.Integrable.mono'
        (g := fun t => 2 * Real.pi * δ * fejerKernel M t + 1 / (2 * (M : ℝ) * δ ^ 2))
        hdom_cont.integrableOn_Icc
        (by
          dsimp only [g]
          exact (Measurable.ite (measurableSet_le measurable_norm measurable_const)
            (hK_cont.measurable.const_mul _) measurable_const).aestronglyMeasurable) ?_
      filter_upwards with t
      dsimp only [g]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [fejerKernel_nonneg M t])]
        linarith [show (0 : ℝ) < 1 / (2 * (M : ℝ) * δ ^ 2) by positivity]
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith [show 0 ≤ 2 * Real.pi * δ * fejerKernel M t by positivity [fejerKernel_nonneg M t]]
    have hpt : ∀ t ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        ‖(e (y * Int.fract x) - e (y * Int.fract (x - t))) * (fejerKernel M t : ℂ)‖ ≤ g t := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerKernel_nonneg M t)]
      dsimp only [g]
      by_cases htd : |t| ≤ δ
      · rw [if_pos htd]
        have hfl_eq : ⌊x - t⌋ = ⌊x⌋ := by
          have hlo : (⌊x⌋ : ℝ) + 2 * δ ≤ x := by
            have h1 := Int.floor_le x; have h2 := hx ⌊x⌋
            rw [abs_of_nonneg (by linarith)] at h2; linarith
          have hhi : x ≤ (⌊x⌋ : ℝ) + 1 - 2 * δ := by
            have h1 := Int.lt_floor_add_one x; have h2 := hx (⌊x⌋ + 1)
            push_cast at h2; rw [abs_of_nonpos (by linarith)] at h2; linarith
          have ht_le : -δ ≤ t ∧ t ≤ δ := abs_le.mp htd
          exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        have hfr : Int.fract x - Int.fract (x - t) = t := by unfold Int.fract; rw [hfl_eq]; ring
        have hdiff : ‖e (y * Int.fract x) - e (y * Int.fract (x - t))‖ ≤ 2 * Real.pi * δ := by
          calc ‖e (y * Int.fract x) - e (y * Int.fract (x - t))‖
              ≤ 2 * Real.pi * |y * Int.fract x - y * Int.fract (x - t)| := norm_e_sub_e_le _ _
            _ = 2 * Real.pi * |y * t| := by rw [← mul_sub, hfr]
            _ = 2 * Real.pi * (y * |t|) := by rw [abs_mul, abs_of_nonneg hy0]
            _ ≤ 2 * Real.pi * (1 * δ) := by
                have : y * |t| ≤ 1 * δ := mul_le_mul hy1 htd (abs_nonneg t) (by norm_num)
                nlinarith [Real.pi_pos]
            _ = 2 * Real.pi * δ := by ring
        exact mul_le_mul_of_nonneg_right hdiff (fejerKernel_nonneg M t)
      · rw [if_neg htd]; push Not at htd
        have hdist_t : ∀ z : ℤ, δ ≤ |t - (z : ℝ)| := by
          intro z
          by_cases hz0 : z = 0
          · subst hz0; simp [htd.le]
          · have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
              have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
              exact_mod_cast h1
            have ht_half : |t| ≤ 1 / 2 := abs_le.mpr ⟨ht.1.le, ht.2⟩
            have htri : |(z : ℝ)| - |t| ≤ |t - (z : ℝ)| := by
              rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (z : ℝ) t
            linarith
        have hsum_le := norm_sum_e_linear_le M hδ0 (α := t) (β := 0) hdist_t
        have hK_le : fejerKernel M t ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
          unfold fejerKernel
          have h1 : ‖∑ j ∈ Finset.range M, e ((j : ℝ) * t)‖ ≤ 1 / (2 * δ) := by
            simpa only [mul_comm t, add_zero] using hsum_le
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have hrew : (1 / (M : ℝ)) * (1 / (2 * δ)) ^ 2 = 1 / (4 * (M : ℝ) * δ ^ 2) := by
            field_simp [hM_pos.ne', hδ0.ne']; ring
          have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (M : ℝ))
          linarith
        have hdiff2 : ‖e (y * Int.fract x) - e (y * Int.fract (x - t))‖ ≤ 2 := by
          calc ‖e (y * Int.fract x) - e (y * Int.fract (x - t))‖
              ≤ ‖e (y * Int.fract x)‖ + ‖e (y * Int.fract (x - t))‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_e, norm_e]; norm_num
        have hprod := mul_le_mul hdiff2 hK_le (fejerKernel_nonneg M t) (by norm_num)
        have hrew2 : 2 * (1 / (4 * (M : ℝ) * δ ^ 2)) = 1 / (2 * (M : ℝ) * δ ^ 2) := by
          field_simp [hM_pos.ne', hδ0.ne']; ring
        linarith
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (f := fun t => (e (y * Int.fract x) - e (y * Int.fract (x - t))) * (fejerKernel M t : ℂ))
      (g := g) (by norm_num) (by filter_upwards with t ht; exact hpt t ht) hg_int
    have hg_le : ∫ t in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), g t ≤
        ∫ t in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
          (2 * Real.pi * δ * fejerKernel M t + 1 / (2 * (M : ℝ) * δ ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hg_int
        (hdom_cont.intervalIntegrable _ _) fun t _ => ?_
      dsimp only [g]
      split_ifs
      · linarith [show (0 : ℝ) < 1 / (2 * (M : ℝ) * δ ^ 2) by positivity]
      · linarith [show 0 ≤ 2 * Real.pi * δ * fejerKernel M t by positivity [fejerKernel_nonneg M t]]
    have hrhs_eval : ∫ t in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
          (2 * Real.pi * δ * fejerKernel M t + 1 / (2 * (M : ℝ) * δ ^ 2)) =
        2 * Real.pi * δ + 1 / (2 * (M : ℝ) * δ ^ 2) := by
      have hint_a : IntervalIntegrable (fun t => 2 * Real.pi * δ * fejerKernel M t)
          MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
        (hK_cont.const_mul _).intervalIntegrable _ _
      have hint_b : IntervalIntegrable (fun _ : ℝ => 1 / (2 * (M : ℝ) * δ ^ 2))
          MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
        continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_add hint_a hint_b, intervalIntegral.integral_const_mul,
        integral_fejerKernel_eq_one hM, mul_one, intervalIntegral.integral_const]
      norm_num
    linarith
  exact ⟨hl1, hunif, herr⟩

/-! Part 3: Residue-class splitting, monotone floor splitting, algebraic & MVT helpers -/

lemma sum_range_mod_split {β : Type*} [AddCommMonoid β] (f : ℕ → β) (L q : ℕ) (hq : 1 ≤ q) :
    ∑ t ∈ Finset.range L, f t =
      ∑ v ∈ Finset.range q,
        ∑ u ∈ Finset.range (if v < L then (L - 1 - v) / q + 1 else 0), f (q * u + v) := by
  have hsig : ∑ v ∈ Finset.range q,
        ∑ u ∈ Finset.range (if v < L then (L - 1 - v) / q + 1 else 0), f (q * u + v) =
      ∑ p ∈ (Finset.range q).sigma (fun v => Finset.range (if v < L then (L - 1 - v) / q + 1 else 0)),
        f (q * p.2 + p.1) :=
    (Finset.sum_sigma (Finset.range q) (fun v => Finset.range (if v < L then (L - 1 - v) / q + 1 else 0))
      (fun p => f (q * p.2 + p.1))).symm
  rw [hsig]
  refine Finset.sum_bij (fun t _ => (⟨t % q, t / q⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro t ht
    have htL := Finset.mem_range.mp ht
    have hq0 : 0 < q := by omega
    have hmod : t % q < q := Nat.mod_lt t hq0
    have hlt : t % q < L := lt_of_le_of_lt (Nat.mod_le t q) htL
    simp only [Finset.mem_sigma, Finset.mem_range]
    refine ⟨hmod, ?_⟩
    rw [if_pos hlt]
    have hdiv : t / q ≤ (L - 1 - t % q) / q := by
      have hmul : q * (t / q) + t % q = t := Nat.div_add_mod t q
      have hle : q * (t / q) ≤ L - 1 - t % q := by omega
      exact (Nat.le_div_iff_mul_le hq0).mpr (by rw [mul_comm]; exact hle)
    omega
  · intro t1 _ t2 _ heq
    have h1 : t1 % q = t2 % q := congrArg Sigma.fst heq
    have h2 : t1 / q = t2 / q := congrArg Sigma.snd heq
    have hd1 := Nat.div_add_mod t1 q
    have hd2 := Nat.div_add_mod t2 q
    rw [← hd1, ← hd2, h1, h2]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    rcases hp with ⟨hp1, hp2⟩
    by_cases hlt : p.1 < L
    · rw [if_pos hlt] at hp2
      have hq0 : 0 < q := by omega
      have hle : p.2 ≤ (L - 1 - p.1) / q := by omega
      have hmul_le : p.2 * q ≤ L - 1 - p.1 := (Nat.le_div_iff_mul_le hq0).mp hle
      refine ⟨q * p.2 + p.1, Finset.mem_range.mpr (by rw [mul_comm] at hmul_le; omega), ?_⟩
      ext
      · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp1]
      · dsimp only; rw [Nat.mul_add_div hq0, Nat.div_eq_of_lt hp1, add_zero]
    · rw [if_neg hlt] at hp2; omega
  · intro t _; dsimp only; rw [Nat.div_add_mod]

lemma exists_floor_split (U : ℕ) {w0 θ : ℝ} (hθ : |θ| * (U : ℝ) ≤ 1 / 2) :
    ∃ u_cut : ℕ, u_cut ≤ U ∧
      ∃ K1 K2 : ℤ,
        (∀ u < u_cut, ⌊w0 + θ * (u : ℝ)⌋ = K1) ∧
        (∀ u, u_cut ≤ u → u < U → ⌊w0 + θ * (u : ℝ)⌋ = K2) := by
  by_cases hU : U = 0
  · subst hU; exact ⟨0, le_rfl, 0, 0, fun _ h => by omega, fun _ _ h => by omega⟩
  · by_cases hθ0 : 0 ≤ θ
    · set K1 := ⌊w0⌋
      set S : Finset ℕ := (Finset.range U).filter (fun (u : ℕ) => ⌊w0 + θ * (u : ℝ)⌋ = K1)
      set u_cut := S.card
      have hu_cut_le : u_cut ≤ U := by
        calc S.card ≤ (Finset.range U).card := Finset.card_filter_le _ _
          _ = U := Finset.card_range U
      have hmono : ∀ u1 u2 : ℕ, u1 ≤ u2 → ⌊w0 + θ * (u1 : ℝ)⌋ ≤ ⌊w0 + θ * (u2 : ℝ)⌋ := fun u1 u2 hle =>
        Int.floor_mono (by nlinarith [show (u1 : ℝ) ≤ (u2 : ℝ) by exact_mod_cast hle])
      have hge_K1 : ∀ u : ℕ, K1 ≤ ⌊w0 + θ * (u : ℝ)⌋ := fun u => by simpa using hmono 0 u (Nat.zero_le u)
      have hle_K1_add : ∀ u < U, ⌊w0 + θ * (u : ℝ)⌋ ≤ K1 + 1 := by
        intro u hu
        have hu_r : (u : ℝ) ≤ (U : ℝ) := by exact_mod_cast hu.le
        have hstep : θ * (u : ℝ) ≤ 1 / 2 := by
          have hab : θ = |θ| := (abs_of_nonneg hθ0).symm; nlinarith
        have hlt : w0 + θ * (u : ℝ) < ((K1 + 2 : ℤ) : ℝ) := by
          push_cast; linarith [Int.lt_floor_add_one w0]
        have hle2 : ⌊w0 + θ * (u : ℝ)⌋ < K1 + 2 := Int.floor_lt.mpr hlt
        omega
      have hS_eq : S = Finset.range u_cut := by
        have hdown : ∀ u1 u2 : ℕ, u1 ≤ u2 → u2 ∈ S → u1 ∈ S := by
          intro u1 u2 hle hu2
          have hu2' := Finset.mem_filter.mp hu2; have hu2U := Finset.mem_range.mp hu2'.1
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have h1 := hge_K1 u1; have h2 := hmono u1 u2 hle; omega
        by_contra hne
        have hnot_sub : ¬ Finset.range u_cut ⊆ S := fun hsub =>
          hne (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])).symm
        rw [Finset.not_subset] at hnot_sub
        rcases hnot_sub with ⟨u1, hu1_r, hu1_not⟩
        have hu1_lt : u1 < u_cut := Finset.mem_range.mp hu1_r
        have hS_sub : S ⊆ Finset.range u1 := by
          intro u2 hu2; rw [Finset.mem_range]
          by_contra hge; push Not at hge; exact hu1_not (hdown u1 u2 hge hu2)
        have hcard := Finset.card_le_card hS_sub; rw [Finset.card_range] at hcard; omega
      refine ⟨u_cut, hu_cut_le, K1, K1 + 1, ?_, ?_⟩
      · intro u hu; have huS : u ∈ S := by rw [hS_eq]; exact Finset.mem_range.mpr hu
        exact (Finset.mem_filter.mp huS).2
      · intro u hge hlt
        have huNot : u ∉ S := by rw [hS_eq, Finset.mem_range]; omega
        have hne : ⌊w0 + θ * (u : ℝ)⌋ ≠ K1 := fun heq =>
          huNot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, heq⟩)
        have h1 := hge_K1 u; have h2 := hle_K1_add u hlt; omega
    · push Not at hθ0
      set K1 := ⌊w0⌋
      set S : Finset ℕ := (Finset.range U).filter (fun (u : ℕ) => ⌊w0 + θ * (u : ℝ)⌋ = K1)
      set u_cut := S.card
      have hu_cut_le : u_cut ≤ U := by
        calc S.card ≤ (Finset.range U).card := Finset.card_filter_le _ _
          _ = U := Finset.card_range U
      have hanti : ∀ u1 u2 : ℕ, u1 ≤ u2 → ⌊w0 + θ * (u2 : ℝ)⌋ ≤ ⌊w0 + θ * (u1 : ℝ)⌋ := fun u1 u2 hle =>
        Int.floor_mono (by nlinarith [show (u1 : ℝ) ≤ (u2 : ℝ) by exact_mod_cast hle])
      have hle_K1 : ∀ u : ℕ, ⌊w0 + θ * (u : ℝ)⌋ ≤ K1 := fun u => by simpa using hanti 0 u (Nat.zero_le u)
      have hge_K1_sub : ∀ u < U, K1 - 1 ≤ ⌊w0 + θ * (u : ℝ)⌋ := by
        intro u hu
        have hu_r : (u : ℝ) ≤ (U : ℝ) := by exact_mod_cast hu.le
        have hstep : -1 / 2 ≤ θ * (u : ℝ) := by
          have hab : -θ = |θ| := (abs_of_neg hθ0).symm; nlinarith
        have hge : ((K1 - 1 : ℤ) : ℝ) ≤ w0 + θ * (u : ℝ) := by
          push_cast; linarith [Int.floor_le w0]
        exact Int.le_floor.mpr hge
      have hS_eq : S = Finset.range u_cut := by
        have hdown : ∀ u1 u2 : ℕ, u1 ≤ u2 → u2 ∈ S → u1 ∈ S := by
          intro u1 u2 hle hu2
          have hu2' := Finset.mem_filter.mp hu2; have hu2U := Finset.mem_range.mp hu2'.1
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have h1 := hle_K1 u1; have h2 := hanti u1 u2 hle; omega
        by_contra hne
        have hnot_sub : ¬ Finset.range u_cut ⊆ S := fun hsub =>
          hne (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])).symm
        rw [Finset.not_subset] at hnot_sub
        rcases hnot_sub with ⟨u1, hu1_r, hu1_not⟩
        have hu1_lt : u1 < u_cut := Finset.mem_range.mp hu1_r
        have hS_sub : S ⊆ Finset.range u1 := by
          intro u2 hu2; rw [Finset.mem_range]
          by_contra hge; push Not at hge; exact hu1_not (hdown u1 u2 hge hu2)
        have hcard := Finset.card_le_card hS_sub; rw [Finset.card_range] at hcard; omega
      refine ⟨u_cut, hu_cut_le, K1, K1 - 1, ?_, ?_⟩
      · intro u hu; have huS : u ∈ S := by rw [hS_eq]; exact Finset.mem_range.mpr hu
        exact (Finset.mem_filter.mp huS).2
      · intro u hge hlt
        have huNot : u ∉ S := by rw [hS_eq, Finset.mem_range]; omega
        have hne : ⌊w0 + θ * (u : ℝ)⌋ ≠ K1 := fun heq =>
          huNot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, heq⟩)
        have h1 := hle_K1 u; have h2 := hge_K1_sub u hlt; omega

lemma a2_mul_B_div_six {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    a ^ (2 : ℕ) * (2 * m ^ ((1 : ℝ) / 4) * a ^ (-(5 : ℝ) / 4)) / 6 =
      (m * a ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) / 3 := by
  have ha3 : (m * a ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) = m ^ ((1 : ℝ) / 4) * a ^ ((3 : ℝ) / 4) := by
    rw [Real.mul_rpow hm.le (pow_nonneg ha.le 3), ← Real.rpow_natCast a 3, ← Real.rpow_mul ha.le]; norm_num
  have ha2 : a ^ (2 : ℕ) * a ^ (-(5 : ℝ) / 4) = a ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]; norm_num
  rw [ha3]
  calc a ^ (2 : ℕ) * (2 * m ^ ((1 : ℝ) / 4) * a ^ (-(5 : ℝ) / 4)) / 6
      = 2 * m ^ ((1 : ℝ) / 4) * (a ^ (2 : ℕ) * a ^ (-(5 : ℝ) / 4)) / 6 := by ring
    _ = 2 * m ^ ((1 : ℝ) / 4) * a ^ ((3 : ℝ) / 4) / 6 := by rw [ha2]
    _ = m ^ ((1 : ℝ) / 4) * a ^ ((3 : ℝ) / 4) / 3 := by ring

lemma rpow_add_factor {r0 t p : ℝ} (hr0 : 0 < r0) (ht : 0 ≤ t) :
    (r0 + t) ^ p = r0 ^ p * (1 + t / r0) ^ p := by
  have heq : r0 + t = r0 * (1 + t / r0) := by field_simp [hr0.ne']
  rw [heq, Real.mul_rpow hr0.le (by positivity)]

lemma rpow_mul_div_pow {r0 t p : ℝ} (hr0 : 0 < r0) (n : ℕ) :
    r0 ^ p * (t / r0) ^ n = r0 ^ (p - (n : ℝ)) * t ^ n := by
  rw [div_pow, ← mul_div_assoc, mul_comm (r0 ^ p), mul_div_assoc,
    ← Real.rpow_natCast r0 n, ← Real.rpow_sub hr0]
  ring

lemma cubic_shift_expand (c3 c2 c1 c0 g2 g1 g0 q p K j u0 v s : ℝ) :
    (c0 + c1 * (q * (u0 + s) + v) + c2 * (q * (u0 + s) + v) ^ 2 + c3 * (q * (u0 + s) + v) ^ 3) +
      (p * (u0 + s) + K + j) * (g0 + g1 * (q * (u0 + s) + v) + g2 * (q * (u0 + s) + v) ^ 2) =
    (q ^ 2 * (q * c3 + p * g2)) * s ^ 3 +
    (3 * c3 * q ^ 2 * (q * u0 + v) + c2 * q ^ 2 +
      p * q * (2 * g2 * (q * u0 + v) + g1) + (p * u0 + K + j) * g2 * q ^ 2) * s ^ 2 +
    (3 * c3 * q * (q * u0 + v) ^ 2 + 2 * c2 * q * (q * u0 + v) + c1 * q +
      p * (g0 + g1 * (q * u0 + v) + g2 * (q * u0 + v) ^ 2) +
      (p * u0 + K + j) * (g1 * q + 2 * g2 * q * (q * u0 + v))) * s +
    (c0 + c1 * (q * u0 + v) + c2 * (q * u0 + v) ^ 2 + c3 * (q * u0 + v) ^ 3 +
      (p * u0 + K + j) * (g0 + g1 * (q * u0 + v) + g2 * (q * u0 + v) ^ 2)) := by
  ring

lemma hasDerivAt_const_mul_rpow {c p r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => c * x ^ p) (c * (p * r ^ (p - 1))) r :=
  (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul c

lemma rpow_sub_rpow_ge {a b c p c_lo : ℝ} (ha : 0 < a)
    (hderiv : ∀ x ∈ Set.Icc a b, c_lo ≤ c * (p * x ^ (p - 1))) :
    ∀ x y, a ≤ y → y ≤ x → x ≤ b → c_lo * (x - y) ≤ c * x ^ p - c * y ^ p := by
  intro x y hay hyx hxb
  have hcont : ContinuousOn (fun t : ℝ => c * t ^ p) (Set.Icc a b) := fun t ht =>
    (hasDerivAt_const_mul_rpow (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t : ℝ => c * t ^ p) (interior (Set.Icc a b)) := fun t ht => by
    rw [interior_Icc] at ht
    exact (hasDerivAt_const_mul_rpow (lt_trans ha ht.1)).differentiableAt.differentiableWithinAt
  have hge : ∀ t ∈ interior (Set.Icc a b), c_lo ≤ deriv (fun s : ℝ => c * s ^ p) t := fun t ht => by
    rw [interior_Icc] at ht
    rw [(hasDerivAt_const_mul_rpow (lt_trans ha ht.1)).deriv]
    exact hderiv t ⟨ht.1.le, ht.2.le⟩
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiff hge y ⟨hay, hyx.trans hxb⟩
    x ⟨hay.trans hyx, hxb⟩ hyx


/-! Part 4: Taylor approximation and single good-block bound -/

noncomputable def psiPhase (m a : ℕ) (k : ℤ) (h r : ℕ) : ℝ :=
  (h : ℝ) * (((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) - (a : ℝ) / 2 +
    ((a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ))) *
      (Int.fract (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4)) -
        (k : ℝ)))

set_option maxHeartbeats 800000 in
lemma taylor_psi_approx {m a h r0 L : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hr0 : 1 ≤ r0) (hLr : 2 * L ≤ r0) (k : ℤ) {δ : ℝ} (hδ0 : 0 < δ)
    (hg3_small : (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)) *
      (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (L : ℝ) ^ 3 ≤ δ)
    {t : ℕ} (htL : t < L)
    (hP2_away : ∀ z : ℤ, 2 * δ ≤
      |((2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)) * (r0 : ℝ) ^ ((3 : ℝ) / 4) +
        (3 : ℝ) / 4 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)) * (r0 : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) +
        (-(3 : ℝ) / 32 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)) * (r0 : ℝ) ^ (-(5 : ℝ) / 4)) * (t : ℝ) ^ 2) - (z : ℝ)|) :
    let A : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
    let B : ℝ := 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)
    let α0 : ℝ := (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ))
    let α1 : ℝ := -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ)))
    let P2 : ℝ := B * (r0 : ℝ) ^ ((3 : ℝ) / 4) +
      (3 : ℝ) / 4 * B * (r0 : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) +
      (-(3 : ℝ) / 32 * B * (r0 : ℝ) ^ (-(5 : ℝ) / 4)) * (t : ℝ) ^ 2
    let P3 : ℝ := ((h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) - (h : ℝ) * ((a : ℝ) / 2) -
        (h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ))) +
      (-(1 : ℝ) / 4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(5 : ℝ) / 4) +
        (h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ))) * (t : ℝ) +
      ((5 : ℝ) / 32 * (h : ℝ) * A * (r0 : ℝ) ^ (-(9 : ℝ) / 4)) * (t : ℝ) ^ 2 +
      (-(5 : ℝ) / 48 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4)) * (t : ℝ) ^ 3
    |psiPhase m a k h (r0 + t) - (P3 + (α0 + α1 * (t : ℝ)) * Int.fract P2)| ≤
      5 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 +
      (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 := by
  dsimp only
  set A : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
  set B : ℝ := 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)
  set α0 : ℝ := (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ))
  set α1 : ℝ := -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ)))
  set g3 : ℝ := (5 : ℝ) / 128 * B * (r0 : ℝ) ^ (-(9 : ℝ) / 4)
  set P2 : ℝ := B * (r0 : ℝ) ^ ((3 : ℝ) / 4) +
    (3 : ℝ) / 4 * B * (r0 : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) +
    (-(3 : ℝ) / 32 * B * (r0 : ℝ) ^ (-(5 : ℝ) / 4)) * (t : ℝ) ^ 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hr0_pos : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hα0_pos : 0 < α0 := by positivity
  set u : ℝ := (t : ℝ) / (r0 : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have htL_r : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast htL.le
  have hu1 : u ≤ 1 / 2 := by
    dsimp only [u]; rw [div_le_iff₀ hr0_pos]
    have h2L : (2 : ℝ) * (L : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hLr
    linarith
  have hrt_eq : ((r0 + t : ℕ) : ℝ) = (r0 : ℝ) + (t : ℝ) := by push_cast; rfl
  have hrt_pos : 0 < (r0 : ℝ) + (t : ℝ) := by positivity
  -- 1. First term: h * (m * a^3 / (r0 + t))^(1/4)
  have hT1_eq : (h : ℝ) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r0 + t : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) =
      (h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) * (1 + u) ^ (-(1 : ℝ) / 4) := by
    rw [hrt_eq, Real.div_rpow (by positivity) hrt_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hrt_pos.le, rpow_add_factor hr0_pos (Nat.cast_nonneg t)]
    have : -((1 : ℝ) / 4) = -(1 : ℝ) / 4 := by ring
    rw [this]; ring
  have hT1_err : |(h : ℝ) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r0 + t : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) -
      ((h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) -
       (1 : ℝ) / 4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(5 : ℝ) / 4) * (t : ℝ) +
       (5 : ℝ) / 32 * (h : ℝ) * A * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 2 -
       (15 : ℝ) / 128 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 3)| ≤
      4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 := by
    rw [hT1_eq]
    have hp1 : (r0 : ℝ) ^ (-(1 : ℝ) / 4) * u = (r0 : ℝ) ^ (-(5 : ℝ) / 4) * (t : ℝ) := by
      have := rpow_mul_div_pow (p := -(1 : ℝ) / 4) (t := (t : ℝ)) hr0_pos 1
      norm_num at this ⊢; exact this
    have hp2 : (r0 : ℝ) ^ (-(1 : ℝ) / 4) * u ^ 2 = (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 2 := by
      have := rpow_mul_div_pow (p := -(1 : ℝ) / 4) (t := (t : ℝ)) hr0_pos 2
      norm_num at this ⊢; exact this
    have hp3 : (r0 : ℝ) ^ (-(1 : ℝ) / 4) * u ^ 3 = (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 3 := by
      have := rpow_mul_div_pow (p := -(1 : ℝ) / 4) (t := (t : ℝ)) hr0_pos 3
      norm_num at this ⊢; exact this
    have hp4 : (r0 : ℝ) ^ (-(1 : ℝ) / 4) * u ^ 4 = (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (t : ℝ) ^ 4 := by
      have := rpow_mul_div_pow (p := -(1 : ℝ) / 4) (t := (t : ℝ)) hr0_pos 4
      norm_num at this ⊢; exact this
    have hfac : (h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) * (1 + u) ^ (-(1 : ℝ) / 4) -
        ((h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) -
         (1 : ℝ) / 4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(5 : ℝ) / 4) * (t : ℝ) +
         (5 : ℝ) / 32 * (h : ℝ) * A * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 2 -
         (15 : ℝ) / 128 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 3) =
        ((h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4)) *
          ((1 + u) ^ (-(1 : ℝ) / 4) - (1 - u / 4 + 5 / 32 * u ^ 2 - 15 / 128 * u ^ 3)) := by
      have h1 : ((h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4)) *
          ((1 + u) ^ (-(1 : ℝ) / 4) - (1 - u / 4 + 5 / 32 * u ^ 2 - 15 / 128 * u ^ 3)) =
          (h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) * (1 + u) ^ (-(1 : ℝ) / 4) -
          (h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) +
          (1 : ℝ) / 4 * (h : ℝ) * A * ((r0 : ℝ) ^ (-(1 : ℝ) / 4) * u) -
          (5 : ℝ) / 32 * (h : ℝ) * A * ((r0 : ℝ) ^ (-(1 : ℝ) / 4) * u ^ 2) +
          (15 : ℝ) / 128 * (h : ℝ) * A * ((r0 : ℝ) ^ (-(1 : ℝ) / 4) * u ^ 3) := by ring
      rw [hp1, hp2, hp3] at h1; linarith
    rw [hfac, abs_mul, abs_of_pos (by positivity)]
    have htq := taylor_neg_quarter hu0 hu1
    have h1 := mul_le_mul_of_nonneg_left htq (by positivity : 0 ≤ (h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4))
    have h2 : (h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) * (4 * u ^ 4) =
        4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (t : ℝ) ^ 4 := by
      linear_combination 4 * (h : ℝ) * A * hp4
    have ht4 : (t : ℝ) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg t) htL_r 4
    have h3 : 4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (t : ℝ) ^ 4 ≤
        4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left ht4 (by positivity)
    linarith
  -- 2. Inverse term: 1 / (r0 + t) = (1 / r0) * (1 + u)^(-1)
  have hinv_eq : (1 : ℝ) / ((r0 + t : ℕ) : ℝ) = (1 / (r0 : ℝ)) * (1 + u)⁻¹ := by
    rw [hrt_eq]; dsimp only [u]; field_simp [hr0_pos.ne', hrt_pos.ne']
  have hα_err : |(h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ))) - (α0 + α1 * (t : ℝ))| ≤
      (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 := by
    have hfac : (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ))) - (α0 + α1 * (t : ℝ)) =
        α0 * ((1 + u)⁻¹ - (1 - u)) := by
      have : (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ))) = α0 * (1 + u)⁻¹ := by
        dsimp only [α0, u]; rw [hrt_eq]; field_simp [hr0_pos.ne', hrt_pos.ne']
      rw [this]; dsimp only [α0, α1, u]; field_simp [hr0_pos.ne']; ring
    rw [hfac, abs_mul, abs_of_pos hα0_pos]
    have h1 := mul_le_mul_of_nonneg_left (taylor_inv hu0) hα0_pos.le
    have h2 : α0 * u ^ 2 = (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (t : ℝ) ^ 2 := by
      dsimp only [α0, u]; field_simp [hr0_pos.ne']
    have ht2 : (t : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg t) htL_r 2
    have h3 := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)))
    linarith
  have hk_err : |-((h : ℝ) * (k : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ)))) -
      (-((h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ))) +
        (h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ)) * (t : ℝ))| ≤
      (h : ℝ) * |(k : ℝ)| * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 := by
    have hfac : -((h : ℝ) * (k : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ)))) -
        (-((h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ))) +
          (h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ)) * (t : ℝ)) =
        -(k : ℝ) * ((h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ))) - (α0 + α1 * (t : ℝ))) := by
      dsimp only [α0, α1]; ring
    rw [hfac, abs_mul, abs_neg]
    have h1 := mul_le_mul_of_nonneg_left hα_err (abs_nonneg (k : ℝ))
    have h2 : |(k : ℝ)| * ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2) =
        (h : ℝ) * |(k : ℝ)| * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 := by ring
    linarith
  -- 3. Bracket argument g(r0 + t) = B * (r0 + t)^(3/4)
  set G : ℝ := B * ((r0 + t : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
  set Eg : ℝ := G - P2
  have hG_err : |Eg - g3 * (t : ℝ) ^ 3| ≤ B * (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 4 := by
    have hG_eq : G = B * (r0 : ℝ) ^ ((3 : ℝ) / 4) * (1 + u) ^ ((3 : ℝ) / 4) := by
      dsimp only [G]; rw [hrt_eq, rpow_add_factor hr0_pos (Nat.cast_nonneg t)]; ring
    have hq1 : (r0 : ℝ) ^ ((3 : ℝ) / 4) * u = (r0 : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := by
      have := rpow_mul_div_pow (p := (3 : ℝ) / 4) (t := (t : ℝ)) hr0_pos 1
      norm_num at this ⊢; exact this
    have hq2 : (r0 : ℝ) ^ ((3 : ℝ) / 4) * u ^ 2 = (r0 : ℝ) ^ (-(5 : ℝ) / 4) * (t : ℝ) ^ 2 := by
      have := rpow_mul_div_pow (p := (3 : ℝ) / 4) (t := (t : ℝ)) hr0_pos 2
      norm_num at this ⊢; exact this
    have hq3 : (r0 : ℝ) ^ ((3 : ℝ) / 4) * u ^ 3 = (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3 := by
      have := rpow_mul_div_pow (p := (3 : ℝ) / 4) (t := (t : ℝ)) hr0_pos 3
      norm_num at this ⊢; exact this
    have hq4 : (r0 : ℝ) ^ ((3 : ℝ) / 4) * u ^ 4 = (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 4 := by
      have := rpow_mul_div_pow (p := (3 : ℝ) / 4) (t := (t : ℝ)) hr0_pos 4
      norm_num at this ⊢; exact this
    have hfac : Eg - g3 * (t : ℝ) ^ 3 =
        (B * (r0 : ℝ) ^ ((3 : ℝ) / 4)) *
          ((1 + u) ^ ((3 : ℝ) / 4) - (1 + 3 / 4 * u - 3 / 32 * u ^ 2 + 5 / 128 * u ^ 3)) := by
      dsimp only [Eg, P2, g3]; rw [hG_eq]
      have h1 : (B * (r0 : ℝ) ^ ((3 : ℝ) / 4)) *
          ((1 + u) ^ ((3 : ℝ) / 4) - (1 + 3 / 4 * u - 3 / 32 * u ^ 2 + 5 / 128 * u ^ 3)) =
          B * (r0 : ℝ) ^ ((3 : ℝ) / 4) * (1 + u) ^ ((3 : ℝ) / 4) -
          B * (r0 : ℝ) ^ ((3 : ℝ) / 4) -
          (3 : ℝ) / 4 * B * ((r0 : ℝ) ^ ((3 : ℝ) / 4) * u) +
          (3 : ℝ) / 32 * B * ((r0 : ℝ) ^ ((3 : ℝ) / 4) * u ^ 2) -
          (5 : ℝ) / 128 * B * ((r0 : ℝ) ^ ((3 : ℝ) / 4) * u ^ 3) := by ring
      rw [hq1, hq2, hq3] at h1; linarith
    rw [hfac, abs_mul, abs_of_pos (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (taylor_three_quarters hu0 hu1)
      (by positivity : 0 ≤ B * (r0 : ℝ) ^ ((3 : ℝ) / 4))
    have h2 : B * (r0 : ℝ) ^ ((3 : ℝ) / 4) * u ^ 4 = B * (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 4 := by
      linear_combination B * hq4
    linarith
  have hEg_le : |Eg| ≤ B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3 := by
    have htri : |Eg| ≤ |Eg - g3 * (t : ℝ) ^ 3| + |g3 * (t : ℝ) ^ 3| := by
      have : Eg = (Eg - g3 * (t : ℝ) ^ 3) + g3 * (t : ℝ) ^ 3 := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    have hg3_abs : |g3 * (t : ℝ) ^ 3| = (5 : ℝ) / 128 * B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3 := by
      dsimp only [g3]; rw [abs_of_nonneg (by positivity)]
    have ht4_le : B * (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 4 ≤
        (1 : ℝ) / 2 * B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3 := by
      have hrew : (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 4 =
          ((r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3) * u := by
        dsimp only [u]
        have h1 : (r0 : ℝ) ^ (-(13 : ℝ) / 4) = (r0 : ℝ) ^ (-(9 : ℝ) / 4) / (r0 : ℝ) := by
          rw [show -(13 : ℝ) / 4 = -(9 : ℝ) / 4 - 1 by norm_num, Real.rpow_sub hr0_pos, Real.rpow_one]
        rw [h1]; ring
      rw [mul_assoc, hrew]
      have hnn : 0 ≤ B * ((r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3) := by positivity
      nlinarith
    have hnn3 : 0 ≤ B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3 := by positivity
    have hcomb : (5 : ℝ) / 128 * B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3 +
        (1 : ℝ) / 2 * B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3 =
        (69 : ℝ) / 128 * (B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3) := by ring
    linarith
  have hEg_le_δ : |Eg| ≤ δ := by
    have ht3 : (t : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg t) htL_r 3
    have h1 : B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3 ≤
        B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (L : ℝ) ^ 3 := mul_le_mul_of_nonneg_left ht3 (by positivity)
    linarith
  have hfract_eq : Int.fract G = Int.fract P2 + Eg := by
    have hG_sum : G = P2 + Eg := by dsimp only [Eg]; ring
    have hfl_eq : ⌊P2 + Eg⌋ = ⌊P2⌋ := by
      have hlo : (⌊P2⌋ : ℝ) + 2 * δ ≤ P2 := by
        have h1 := Int.floor_le P2; have h2 := hP2_away ⌊P2⌋
        rw [abs_of_nonneg (by linarith)] at h2; linarith
      have hhi : P2 ≤ (⌊P2⌋ : ℝ) + 1 - 2 * δ := by
        have h1 := Int.lt_floor_add_one P2; have h2 := hP2_away (⌊P2⌋ + 1)
        push_cast at h2; rw [abs_of_nonpos (by linarith)] at h2; linarith
      have hEg_b := abs_le.mp hEg_le_δ
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hG_sum]; unfold Int.fract; rw [hfl_eq]; ring
  -- 4. Combine alpha(r0 + t) * fract(G)
  have hα0_B : α0 * B * (r0 : ℝ) ^ (-(13 : ℝ) / 4) =
      (1 : ℝ) / 3 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) := by
    have hAB := a2_mul_B_div_six hm_pos ha_pos
    have hr_sub : (r0 : ℝ) ^ (-(13 : ℝ) / 4) / (r0 : ℝ) = (r0 : ℝ) ^ (-(17 : ℝ) / 4) := by
      rw [show -(17 : ℝ) / 4 = -(13 : ℝ) / 4 - 1 by norm_num, Real.rpow_sub hr0_pos, Real.rpow_one]
    dsimp only [α0]
    calc (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ)) * B * (r0 : ℝ) ^ (-(13 : ℝ) / 4)
        = (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) * B / 6) * ((r0 : ℝ) ^ (-(13 : ℝ) / 4) / (r0 : ℝ)) := by ring
      _ = (h : ℝ) * (A / 3) * (r0 : ℝ) ^ (-(17 : ℝ) / 4) := by rw [hAB, hr_sub]
      _ = (1 : ℝ) / 3 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) := by ring
  have hα0_g3 : α0 * g3 = (5 : ℝ) / 384 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4) := by
    have hAB := a2_mul_B_div_six hm_pos ha_pos
    have hr_sub : (r0 : ℝ) ^ (-(9 : ℝ) / 4) / (r0 : ℝ) = (r0 : ℝ) ^ (-(13 : ℝ) / 4) := by
      rw [show -(13 : ℝ) / 4 = -(9 : ℝ) / 4 - 1 by norm_num, Real.rpow_sub hr0_pos, Real.rpow_one]
    dsimp only [α0, g3]
    calc (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ)) * ((5 : ℝ) / 128 * B * (r0 : ℝ) ^ (-(9 : ℝ) / 4))
        = (5 : ℝ) / 128 * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) * B / 6) * ((r0 : ℝ) ^ (-(9 : ℝ) / 4) / (r0 : ℝ)) := by ring
      _ = (5 : ℝ) / 128 * (h : ℝ) * (A / 3) * (r0 : ℝ) ^ (-(13 : ℝ) / 4) := by rw [hAB, hr_sub]
      _ = (5 : ℝ) / 384 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4) := by ring
  have hT3_err : |(h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ))) * Int.fract G -
      ((α0 + α1 * (t : ℝ)) * Int.fract P2 + α0 * g3 * (t : ℝ) ^ 3)| ≤
      (2 : ℝ) / 3 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 +
      (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 := by
    set αt : ℝ := (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ)))
    have hdecomp : αt * Int.fract G - ((α0 + α1 * (t : ℝ)) * Int.fract P2 + α0 * g3 * (t : ℝ) ^ 3) =
        (αt - (α0 + α1 * (t : ℝ))) * Int.fract P2 + (αt - α0) * Eg + α0 * (Eg - g3 * (t : ℝ) ^ 3) := by
      rw [hfract_eq]; ring
    rw [hdecomp]
    have htri1 := abs_add_le ((αt - (α0 + α1 * (t : ℝ))) * Int.fract P2 + (αt - α0) * Eg)
      (α0 * (Eg - g3 * (t : ℝ) ^ 3))
    have htri2 := abs_add_le ((αt - (α0 + α1 * (t : ℝ))) * Int.fract P2) ((αt - α0) * Eg)
    have hpA : |(αt - (α0 + α1 * (t : ℝ))) * Int.fract P2| ≤
        (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Int.fract_nonneg P2)]
      have hfr1 : Int.fract P2 ≤ 1 := (Int.fract_lt_one P2).le
      have := mul_le_mul hα_err hfr1 (Int.fract_nonneg P2) (by positivity)
      linarith
    have hpB : |(αt - α0) * Eg| ≤ (1 : ℝ) / 3 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 := by
      rw [abs_mul]
      have hα_diff : |αt - α0| ≤ α0 * u := by
        have heq : αt - α0 = -(α0 * u / (1 + u)) := by
          dsimp only [αt, α0, u]; rw [hrt_eq]; field_simp [hr0_pos.ne', hrt_pos.ne']; ring
        rw [heq, abs_neg, abs_of_nonneg (by positivity)]
        exact div_le_self (by positivity) (by linarith)
      have hprod := mul_le_mul hα_diff hEg_le (abs_nonneg Eg) (by positivity)
      have hrew : α0 * u * (B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3) =
          α0 * B * (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 4 := by
        dsimp only [u]
        have hr1 : (r0 : ℝ) ^ (-(9 : ℝ) / 4) / (r0 : ℝ) = (r0 : ℝ) ^ (-(13 : ℝ) / 4) := by
          rw [show -(13 : ℝ) / 4 = -(9 : ℝ) / 4 - 1 by norm_num, Real.rpow_sub hr0_pos, Real.rpow_one]
        calc α0 * ((t : ℝ) / (r0 : ℝ)) * (B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 3)
            = α0 * B * ((r0 : ℝ) ^ (-(9 : ℝ) / 4) / (r0 : ℝ)) * (t : ℝ) ^ 4 := by ring
          _ = α0 * B * (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 4 := by rw [hr1]
      rw [hrew, hα0_B] at hprod
      have ht4 : (t : ℝ) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg t) htL_r 4
      have hle := mul_le_mul_of_nonneg_left ht4 (by positivity : 0 ≤ (1 : ℝ) / 3 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4))
      linarith
    have hpC : |α0 * (Eg - g3 * (t : ℝ) ^ 3)| ≤ (1 : ℝ) / 3 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 := by
      rw [abs_mul, abs_of_pos hα0_pos]
      have h1 := mul_le_mul_of_nonneg_left hG_err hα0_pos.le
      have h2 : α0 * (B * (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 4) =
          (1 : ℝ) / 3 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (t : ℝ) ^ 4 := by
        linear_combination (t : ℝ) ^ 4 * hα0_B
      have ht4 : (t : ℝ) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg t) htL_r 4
      have hle := mul_le_mul_of_nonneg_left ht4 (by positivity : 0 ≤ (1 : ℝ) / 3 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4))
      linarith
    linarith
  -- 5. Put T1, k-term, and T3 together
  have htotal_eq : psiPhase m a k h (r0 + t) -
      (((h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) - (h : ℝ) * ((a : ℝ) / 2) -
          (h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ))) +
        (-(1 : ℝ) / 4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(5 : ℝ) / 4) +
          (h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ))) * (t : ℝ) +
        ((5 : ℝ) / 32 * (h : ℝ) * A * (r0 : ℝ) ^ (-(9 : ℝ) / 4)) * (t : ℝ) ^ 2 +
        (-(5 : ℝ) / 48 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4)) * (t : ℝ) ^ 3 +
        (α0 + α1 * (t : ℝ)) * Int.fract P2) =
      ((h : ℝ) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r0 + t : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) -
        ((h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) -
         (1 : ℝ) / 4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(5 : ℝ) / 4) * (t : ℝ) +
         (5 : ℝ) / 32 * (h : ℝ) * A * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 2 -
         (15 : ℝ) / 128 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 3)) +
      (-((h : ℝ) * (k : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ)))) -
        (-((h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ))) +
          (h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ)) * (t : ℝ))) +
      ((h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ))) * Int.fract G -
        ((α0 + α1 * (t : ℝ)) * Int.fract P2 + α0 * g3 * (t : ℝ) ^ 3)) := by
    unfold psiPhase
    dsimp only [G, B]
    linear_combination (t : ℝ) ^ 3 * hα0_g3
  rw [htotal_eq]
  have ht1 := abs_add_le
    (((h : ℝ) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r0 + t : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) -
        ((h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) -
         (1 : ℝ) / 4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(5 : ℝ) / 4) * (t : ℝ) +
         (5 : ℝ) / 32 * (h : ℝ) * A * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 2 -
         (15 : ℝ) / 128 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 3)) +
      (-((h : ℝ) * (k : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ)))) -
        (-((h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ))) +
          (h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ)) * (t : ℝ))))
    ((h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ))) * Int.fract G -
        ((α0 + α1 * (t : ℝ)) * Int.fract P2 + α0 * g3 * (t : ℝ) ^ 3))
  have ht2 := abs_add_le
    ((h : ℝ) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r0 + t : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) -
        ((h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) -
         (1 : ℝ) / 4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(5 : ℝ) / 4) * (t : ℝ) +
         (5 : ℝ) / 32 * (h : ℝ) * A * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (t : ℝ) ^ 2 -
         (15 : ℝ) / 128 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4) * (t : ℝ) ^ 3))
    (-((h : ℝ) * (k : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (6 * ((r0 + t : ℕ) : ℝ)))) -
        (-((h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ))) +
          (h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ)) * (t : ℝ)))
  have hsum_k : (h : ℝ) * |(k : ℝ)| * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 +
      (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 =
      (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 := by ring
  have hnn_L4 : 0 ≤ (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 := by positivity
  linarith

lemma good_subinterval_bound {c3 c2 c1 c0 g2 g1 g0 y0 δ η3 : ℝ}
    {q u0 v N_I M_F H3 : ℕ} {p K_I : ℤ}
    (hy0 : 0 ≤ y0) (hy1 : y0 ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hMF : 1 ≤ M_F) (hH3 : 1 ≤ H3) (hη3 : 0 < η3)
    (hC3_good : ∀ s1 ∈ Finset.Icc 1 H3, ∀ s2 ∈ Finset.Icc 1 H3,
      ∀ z : ℤ, η3 ≤ |6 * (s1 : ℝ) * (s2 : ℝ) * ((q : ℝ) ^ 2 * ((q : ℝ) * c3 + (p : ℝ) * g2)) - (z : ℝ)|) :
    let P2 : ℝ → ℝ := fun t => g0 + g1 * t + g2 * t ^ 2
    let P3 : ℝ → ℝ := fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3
    letI := Classical.decPred (fun s : ℕ => ∃ z : ℤ, |P2 ((q * (u0 + s) + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)
    ‖∑ s ∈ Finset.range N_I,
      e (P3 ((q * (u0 + s) + v : ℕ) : ℝ) +
        (((p * ((u0 + s : ℕ) : ℤ) + K_I : ℤ) : ℝ)) * P2 ((q * (u0 + s) + v : ℕ) : ℝ) +
        y0 * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ)))‖ ≤
      (N_I : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) +
      2 * (((Finset.range N_I).filter (fun (s : ℕ) => ∃ z : ℤ, |P2 ((q * (u0 + s) + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card : ℝ) +
      (5 + 2 * Real.log (M_F : ℝ)) *
        (10 * ((N_I + H3 : ℕ) : ℝ) ^ 3 * ((N_I : ℝ) / (H3 : ℝ) + 1 / η3)) ^ ((1 : ℝ) / 4) := by
  classical
  dsimp only
  set P2 : ℝ → ℝ := fun t => g0 + g1 * t + g2 * t ^ 2
  set P3 : ℝ → ℝ := fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3
  set T : ℝ → ℂ := fun x => ∑ j ∈ Finset.Icc (-(M_F : ℤ)) (M_F : ℤ), fejerCoeff M_F y0 j * e ((j : ℝ) * x)
  rcases fejer_approx_exp_fract hMF hy0 hy1 hδ0 hδ1 with ⟨hl1, hunif, herr⟩
  set B_bad : Finset ℕ := (Finset.range N_I).filter (fun (s : ℕ) => ∃ z : ℤ, |P2 ((q * (u0 + s) + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)
  let base : ℕ → ℂ := fun s =>
    e (P3 ((q * (u0 + s) + v : ℕ) : ℝ) +
      (((p * ((u0 + s : ℕ) : ℤ) + K_I : ℤ) : ℝ)) * P2 ((q * (u0 + s) + v : ℕ) : ℝ))
  have hsplit : ∑ s ∈ Finset.range N_I,
        e (P3 ((q * (u0 + s) + v : ℕ) : ℝ) +
          (((p * ((u0 + s : ℕ) : ℤ) + K_I : ℤ) : ℝ)) * P2 ((q * (u0 + s) + v : ℕ) : ℝ) +
          y0 * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ))) =
      (∑ s ∈ Finset.range N_I, base s * (e (y0 * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ))) -
        T (P2 ((q * (u0 + s) + v : ℕ) : ℝ)))) +
      (∑ s ∈ Finset.range N_I, base s * T (P2 ((q * (u0 + s) + v : ℕ) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [base]; rw [e_add]; ring
  rw [hsplit]
  have htri := norm_add_le
    (∑ s ∈ Finset.range N_I, base s * (e (y0 * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ))) -
        T (P2 ((q * (u0 + s) + v : ℕ) : ℝ))))
    (∑ s ∈ Finset.range N_I, base s * T (P2 ((q * (u0 + s) + v : ℕ) : ℝ)))
  -- Error sum bound
  have herr_sum : ‖∑ s ∈ Finset.range N_I, base s *
        (e (y0 * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ))) - T (P2 ((q * (u0 + s) + v : ℕ) : ℝ)))‖ ≤
      (N_I : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) + 2 * (B_bad.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ s ∈ Finset.range N_I,
        ‖base s * (e (y0 * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ))) -
          T (P2 ((q * (u0 + s) + v : ℕ) : ℝ)))‖ ≤
        (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) + (if s ∈ B_bad then (2 : ℝ) else 0) := by
      intro s hs
      rw [norm_mul, show ‖base s‖ = 1 from norm_e _, one_mul]
      by_cases hmem : s ∈ B_bad
      · rw [if_pos hmem]
        have h2 : ‖e (y0 * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ))) -
            T (P2 ((q * (u0 + s) + v : ℕ) : ℝ))‖ ≤ 2 := by
          calc _ ≤ ‖e (y0 * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ)))‖ +
                ‖T (P2 ((q * (u0 + s) + v : ℕ) : ℝ))‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_e]; linarith [hunif (P2 ((q * (u0 + s) + v : ℕ) : ℝ))]
            _ = 2 := by norm_num
        linarith [show 0 ≤ 2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2) by positivity]
      · rw [if_neg hmem, add_zero]
        have haway : ∀ z : ℤ, 2 * δ ≤ |P2 ((q * (u0 + s) + v : ℕ) : ℝ) - (z : ℝ)| := by
          intro z; by_contra hlt; push Not at hlt
          exact hmem (Finset.mem_filter.mpr ⟨hs, ⟨z, hlt⟩⟩)
        exact herr _ haway
    calc ∑ s ∈ Finset.range N_I, _
        ≤ ∑ s ∈ Finset.range N_I,
            ((2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) + (if s ∈ B_bad then (2 : ℝ) else 0)) :=
          Finset.sum_le_sum hpt
      _ = (N_I : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) + 2 * (B_bad.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
          ring
  -- Main sum bound via cubic Weyl
  have hmain_sum : ‖∑ s ∈ Finset.range N_I, base s * T (P2 ((q * (u0 + s) + v : ℕ) : ℝ))‖ ≤
      (5 + 2 * Real.log (M_F : ℝ)) *
        (10 * ((N_I + H3 : ℕ) : ℝ) ^ 3 * ((N_I : ℝ) / (H3 : ℝ) + 1 / η3)) ^ ((1 : ℝ) / 4) := by
    have hswap : ∑ s ∈ Finset.range N_I, base s * T (P2 ((q * (u0 + s) + v : ℕ) : ℝ)) =
        ∑ j ∈ Finset.Icc (-(M_F : ℤ)) (M_F : ℤ),
          fejerCoeff M_F y0 j *
            ∑ s ∈ Finset.range N_I, base s * e ((j : ℝ) * P2 ((q * (u0 + s) + v : ℕ) : ℝ)) := by
      dsimp only [T]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hswap]
    set W : ℝ := (10 * ((N_I + H3 : ℕ) : ℝ) ^ 3 * ((N_I : ℝ) / (H3 : ℝ) + 1 / η3)) ^ ((1 : ℝ) / 4)
    have hW_nn : 0 ≤ W := by positivity
    refine (norm_sum_le _ _).trans ?_
    have hj_le : ∀ j ∈ Finset.Icc (-(M_F : ℤ)) (M_F : ℤ),
        ‖fejerCoeff M_F y0 j * ∑ s ∈ Finset.range N_I, base s * e ((j : ℝ) * P2 ((q * (u0 + s) + v : ℕ) : ℝ))‖ ≤
          ‖fejerCoeff M_F y0 j‖ * W := by
      intro j _
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hphase : ∀ s ∈ Finset.range N_I,
          base s * e ((j : ℝ) * P2 ((q * (u0 + s) + v : ℕ) : ℝ)) =
          e (((q : ℝ) ^ 2 * ((q : ℝ) * c3 + (p : ℝ) * g2)) * (s : ℝ) ^ 3 +
            (3 * c3 * (q : ℝ) ^ 2 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + c2 * (q : ℝ) ^ 2 +
              (p : ℝ) * (q : ℝ) * (2 * g2 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + g1) +
              ((p : ℝ) * (u0 : ℝ) + (K_I : ℝ) + (j : ℝ)) * g2 * (q : ℝ) ^ 2) * (s : ℝ) ^ 2 +
            (3 * c3 * (q : ℝ) * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) ^ 2 +
              2 * c2 * (q : ℝ) * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + c1 * (q : ℝ) +
              (p : ℝ) * (g0 + g1 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + g2 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) ^ 2) +
              ((p : ℝ) * (u0 : ℝ) + (K_I : ℝ) + (j : ℝ)) * (g1 * (q : ℝ) + 2 * g2 * (q : ℝ) * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)))) * (s : ℝ) +
            (c0 + c1 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + c2 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) ^ 2 +
              c3 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) ^ 3 +
              ((p : ℝ) * (u0 : ℝ) + (K_I : ℝ) + (j : ℝ)) *
                (g0 + g1 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + g2 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) ^ 2))) := by
        intro s _
        dsimp only [base, P2, P3]
        rw [← e_add]
        congr 1
        have hcast : ((q * (u0 + s) + v : ℕ) : ℝ) = (q : ℝ) * ((u0 : ℝ) + (s : ℝ)) + (v : ℝ) := by
          push_cast; ring
        have hcast2 : (((p * ((u0 + s : ℕ) : ℤ) + K_I : ℤ) : ℝ)) =
            (p : ℝ) * ((u0 : ℝ) + (s : ℝ)) + (K_I : ℝ) := by push_cast; ring
        rw [hcast, hcast2]
        have h := cubic_shift_expand c3 c2 c1 c0 g2 g1 g0 (q : ℝ) (p : ℝ) (K_I : ℝ) (j : ℝ) (u0 : ℝ) (v : ℝ) (s : ℝ)
        linarith
      rw [Finset.sum_congr rfl hphase]
      have hwc := weyl_cubic N_I H3 hH3 hη3 hC3_good
        (C2 := 3 * c3 * (q : ℝ) ^ 2 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + c2 * (q : ℝ) ^ 2 +
          (p : ℝ) * (q : ℝ) * (2 * g2 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + g1) +
          ((p : ℝ) * (u0 : ℝ) + (K_I : ℝ) + (j : ℝ)) * g2 * (q : ℝ) ^ 2)
        (C1 := 3 * c3 * (q : ℝ) * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) ^ 2 +
          2 * c2 * (q : ℝ) * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + c1 * (q : ℝ) +
          (p : ℝ) * (g0 + g1 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + g2 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) ^ 2) +
          ((p : ℝ) * (u0 : ℝ) + (K_I : ℝ) + (j : ℝ)) * (g1 * (q : ℝ) + 2 * g2 * (q : ℝ) * ((q : ℝ) * (u0 : ℝ) + (v : ℝ))))
        (C0 := c0 + c1 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + c2 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) ^ 2 +
          c3 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) ^ 3 +
          ((p : ℝ) * (u0 : ℝ) + (K_I : ℝ) + (j : ℝ)) *
            (g0 + g1 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) + g2 * ((q : ℝ) * (u0 : ℝ) + (v : ℝ)) ^ 2))
      have hroot := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) 4) hwc (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
      conv_lhs at hroot => rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      exact hroot
    calc ∑ j ∈ Finset.Icc (-(M_F : ℤ)) (M_F : ℤ), _
        ≤ ∑ j ∈ Finset.Icc (-(M_F : ℤ)) (M_F : ℤ), (‖fejerCoeff M_F y0 j‖ * W) :=
          Finset.sum_le_sum hj_le
      _ = (∑ j ∈ Finset.Icc (-(M_F : ℤ)) (M_F : ℤ), ‖fejerCoeff M_F y0 j‖) * W := by
          rw [Finset.sum_mul]
      _ ≤ (5 + 2 * Real.log (M_F : ℝ)) * W := mul_le_mul_of_nonneg_right hl1 hW_nn
  linarith

set_option maxHeartbeats 800000 in
lemma good_block_bound {m a h r0 L q Q M_F M_ET H2 H3 : ℕ} {k p : ℤ} {δ η2 η3 : ℝ}
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hh : 1 ≤ h) (hr0 : 1 ≤ r0) (hL : 1 ≤ L) (hLr : 2 * L ≤ r0)
    (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hMF : 1 ≤ M_F) (hMET : 1 ≤ M_ET) (hH2 : 1 ≤ H2) (hH3 : 1 ≤ H3)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδ_MET : 2 * δ ≤ 1 / (6 * (M_ET : ℝ)))
    (hη2 : 0 < η2) (hη3 : 0 < η3)
    (hdir : |(q : ℝ) * (-((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ)))) - (p : ℝ)| ≤ 1 / (Q : ℝ))
    (htheta_small : (1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ) ≤ 1 / 2)
    (hg3_small : (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)) *
      (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (L : ℝ) ^ 3 ≤ δ)
    (hg2_good : ∀ k' ∈ Finset.Icc 1 (M_ET * H2), ∀ z : ℤ,
      η2 ≤ |2 * (k' : ℝ) * (-(3 : ℝ) / 32 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)) *
        (r0 : ℝ) ^ (-(5 : ℝ) / 4)) - (z : ℝ)|)
    (hC3_good : ∀ s1 ∈ Finset.Icc 1 H3, ∀ s2 ∈ Finset.Icc 1 H3, ∀ z : ℤ,
      η3 ≤ |6 * (s1 : ℝ) * (s2 : ℝ) *
        ((q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) *
            (r0 : ℝ) ^ (-(13 : ℝ) / 4)) +
          (p : ℝ) * (-(3 : ℝ) / 32 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)) *
            (r0 : ℝ) ^ (-(5 : ℝ) / 4)))) - (z : ℝ)|) :
    let A : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
    ‖∑ t ∈ Finset.range L, e (psiPhase m a k h (r0 + t))‖ ≤
      2 * Real.pi * (L : ℝ) * (5 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 +
        (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2) +
      2 * Real.pi * (L : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) +
      (L : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) +
      4 * (4 * (L : ℝ) / (M_ET : ℝ) +
        8 * (((L + H2 : ℕ) : ℝ) * ((L : ℝ) / (H2 : ℝ) + 1 / η2)) ^ ((1 : ℝ) / 2)) +
      2 * (q : ℝ) * (5 + 2 * Real.log (M_F : ℝ)) *
        (10 * ((L / q + 1 + H3 : ℕ) : ℝ) ^ 3 * (((L / q + 1 : ℕ) : ℝ) / (H3 : ℝ) + 1 / η3)) ^ ((1 : ℝ) / 4) := by
  classical
  dsimp only
  set A : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
  set B : ℝ := 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)
  set α0 : ℝ := (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ))
  set α1 : ℝ := -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ)))
  set g0 : ℝ := B * (r0 : ℝ) ^ ((3 : ℝ) / 4)
  set g1 : ℝ := (3 : ℝ) / 4 * B * (r0 : ℝ) ^ (-(1 : ℝ) / 4)
  set g2 : ℝ := -(3 : ℝ) / 32 * B * (r0 : ℝ) ^ (-(5 : ℝ) / 4)
  set c0 : ℝ := (h : ℝ) * A * (r0 : ℝ) ^ (-(1 : ℝ) / 4) - (h : ℝ) * ((a : ℝ) / 2) -
    (h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ))
  set c1 : ℝ := -(1 : ℝ) / 4 * (h : ℝ) * A * (r0 : ℝ) ^ (-(5 : ℝ) / 4) +
    (h : ℝ) * (k : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (2 : ℕ))
  set c2 : ℝ := (5 : ℝ) / 32 * (h : ℝ) * A * (r0 : ℝ) ^ (-(9 : ℝ) / 4)
  set c3 : ℝ := -(5 : ℝ) / 48 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4)
  set P2 : ℝ → ℝ := fun x => g0 + g1 * x + g2 * x ^ 2
  set P3 : ℝ → ℝ := fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3
  set E_tay : ℝ := 5 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 +
    (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2
  set B_P2 : Finset ℕ := (Finset.range L).filter (fun (t : ℕ) => ∃ z : ℤ, |P2 (t : ℝ) - (z : ℝ)| < 2 * δ)
  -- Step 1: Bound B_P2.card via parent's fejer_erdos_turan + weyl_quad
  have hB_P2_le : (B_P2.card : ℝ) ≤
      4 * (L : ℝ) / (M_ET : ℝ) +
        8 * (((L + H2 : ℕ) : ℝ) * ((L : ℝ) / (H2 : ℝ) + 1 / η2)) ^ ((1 : ℝ) / 2) := by
    have hsub : B_P2 ⊆ (Finset.range L).filter (fun (t : ℕ) => ∃ z : ℤ, |P2 (t : ℝ) - (z : ℝ)| ≤ 1 / (6 * (M_ET : ℝ))) := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      rcases ht'.2 with ⟨z, hz⟩
      exact Finset.mem_filter.mpr ⟨ht'.1, ⟨z, hz.le.trans hδ_MET⟩⟩
    have hcard1 : (B_P2.card : ℝ) ≤
        (((Finset.range L).filter (fun (t : ℕ) => ∃ z : ℤ, |P2 (t : ℝ) - (z : ℝ)| ≤ 1 / (6 * (M_ET : ℝ)))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hfet := OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.fejer_erdos_turan
      (I := Finset.range L) (f := fun t => P2 (t : ℝ)) hMET
    rw [Finset.card_range] at hfet
    have hMET_pos : (0 : ℝ) < (M_ET : ℝ) := by exact_mod_cast hMET
    have hsum_le : ∑ l ∈ Finset.Icc 1 (M_ET - 1),
          ‖∑ t ∈ Finset.range L, Complex.exp (2 * Real.pi * Complex.I * ((((l : ℝ) * P2 (t : ℝ)) : ℝ) : ℂ))‖ ≤
        (M_ET : ℝ) * (((L + H2 : ℕ) : ℝ) * ((L : ℝ) / (H2 : ℝ) + 1 / η2)) ^ ((1 : ℝ) / 2) := by
      calc ∑ l ∈ Finset.Icc 1 (M_ET - 1), _
          ≤ ∑ _l ∈ Finset.Icc 1 (M_ET - 1),
              (((L + H2 : ℕ) : ℝ) * ((L : ℝ) / (H2 : ℝ) + 1 / η2)) ^ ((1 : ℝ) / 2) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hlI := Finset.mem_Icc.mp hl
            have hphase : ∀ t ∈ Finset.range L,
                Complex.exp (2 * Real.pi * Complex.I * ((((l : ℝ) * P2 (t : ℝ)) : ℝ) : ℂ)) =
                e (((l : ℝ) * g2) * (t : ℝ) ^ 2 + ((l : ℝ) * g1) * (t : ℝ) + ((l : ℝ) * g0)) := by
              intro t _; unfold e; congr 1; dsimp only [P2]; push_cast; ring
            rw [Finset.sum_congr rfl hphase]
            have hwq := weyl_quad L H2 hH2 hη2 (A2 := (l : ℝ) * g2) (A1 := (l : ℝ) * g1) (A0 := (l : ℝ) * g0)
              (fun s hs z => by
                have hsI := Finset.mem_Icc.mp hs
                have hprod_mem : l * s ∈ Finset.Icc 1 (M_ET * H2) := by
                  simp only [Finset.mem_Icc]
                  exact ⟨by nlinarith, Nat.mul_le_mul (by omega : l ≤ M_ET) hsI.2⟩
                have hmul : 2 * (s : ℝ) * ((l : ℝ) * g2) = 2 * ((l * s : ℕ) : ℝ) * g2 := by push_cast; ring
                rw [hmul]; exact hg2_good (l * s) hprod_mem z)
            have hroot := Real.rpow_le_rpow (sq_nonneg _) hwq (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
            conv_lhs at hroot => rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
            exact hroot
        _ = ((Finset.Icc 1 (M_ET - 1)).card : ℝ) *
              (((L + H2 : ℕ) : ℝ) * ((L : ℝ) / (H2 : ℝ) + 1 / η2)) ^ ((1 : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M_ET : ℝ) * (((L + H2 : ℕ) : ℝ) * ((L : ℝ) / (H2 : ℝ) + 1 / η2)) ^ ((1 : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Icc]; exact_mod_cast (by omega : M_ET - 1 + 1 - 1 ≤ M_ET)
    have hmul8 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 8 / (M_ET : ℝ))
    have h8eq : (8 / (M_ET : ℝ)) * ((M_ET : ℝ) * (((L + H2 : ℕ) : ℝ) * ((L : ℝ) / (H2 : ℝ) + 1 / η2)) ^ ((1 : ℝ) / 2)) =
        8 * (((L + H2 : ℕ) : ℝ) * ((L : ℝ) / (H2 : ℝ) + 1 / η2)) ^ ((1 : ℝ) / 2) := by
      field_simp [hMET_pos.ne']
    linarith
  -- Step 2: Replace e(psiPhase(r0 + t)) by e(P3(t) + (alpha0 + alpha1*t)*fract(P2(t)))
  set f_approx : ℕ → ℂ := fun t => e (P3 (t : ℝ) + (α0 + α1 * (t : ℝ)) * Int.fract (P2 (t : ℝ)))
  have hstep1 : ‖∑ t ∈ Finset.range L, e (psiPhase m a k h (r0 + t))‖ ≤
      2 * Real.pi * (L : ℝ) * E_tay + 2 * (B_P2.card : ℝ) + ‖∑ t ∈ Finset.range L, f_approx t‖ := by
    have hdecomp : ∑ t ∈ Finset.range L, e (psiPhase m a k h (r0 + t)) =
        (∑ t ∈ Finset.range L, (e (psiPhase m a k h (r0 + t)) - f_approx t)) +
        ∑ t ∈ Finset.range L, f_approx t := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hdecomp]
    have htri := norm_add_le (∑ t ∈ Finset.range L, (e (psiPhase m a k h (r0 + t)) - f_approx t))
      (∑ t ∈ Finset.range L, f_approx t)
    have hdiff : ‖∑ t ∈ Finset.range L, (e (psiPhase m a k h (r0 + t)) - f_approx t)‖ ≤
        2 * Real.pi * (L : ℝ) * E_tay + 2 * (B_P2.card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ t ∈ Finset.range L,
          ‖e (psiPhase m a k h (r0 + t)) - f_approx t‖ ≤
            2 * Real.pi * E_tay + (if t ∈ B_P2 then (2 : ℝ) else 0) := by
        intro t ht
        by_cases hmem : t ∈ B_P2
        · rw [if_pos hmem]
          have h2 : ‖e (psiPhase m a k h (r0 + t)) - f_approx t‖ ≤ 2 := by
            calc _ ≤ ‖e (psiPhase m a k h (r0 + t))‖ + ‖f_approx t‖ := norm_sub_le _ _
              _ = 2 := by dsimp only [f_approx]; rw [norm_e, norm_e]; norm_num
          have hE_nn : 0 ≤ E_tay := by positivity
          linarith [show 0 ≤ 2 * Real.pi * E_tay by positivity]
        · rw [if_neg hmem, add_zero]
          have haway : ∀ z : ℤ, 2 * δ ≤ |P2 (t : ℝ) - (z : ℝ)| := by
            intro z; by_contra hlt; push Not at hlt
            exact hmem (Finset.mem_filter.mpr ⟨ht, ⟨z, hlt⟩⟩)
          have htay := taylor_psi_approx hm ha hh hr0 hLr k hδ0 hg3_small (Finset.mem_range.mp ht) haway
          calc ‖e (psiPhase m a k h (r0 + t)) - f_approx t‖
              ≤ 2 * Real.pi * |psiPhase m a k h (r0 + t) - (P3 (t : ℝ) + (α0 + α1 * (t : ℝ)) * Int.fract (P2 (t : ℝ)))| :=
                norm_e_sub_e_le _ _
            _ ≤ 2 * Real.pi * E_tay := mul_le_mul_of_nonneg_left htay (by positivity)
      calc ∑ t ∈ Finset.range L, _
          ≤ ∑ t ∈ Finset.range L, (2 * Real.pi * E_tay + (if t ∈ B_P2 then (2 : ℝ) else 0)) :=
            Finset.sum_le_sum hpt
        _ = 2 * Real.pi * (L : ℝ) * E_tay + 2 * (B_P2.card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
            ring
    linarith
  -- Step 3: Split sum of f_approx into q residue classes and <= 2 subintervals each
  set θ : ℝ := (q : ℝ) * α1 - (p : ℝ)
  have hθ_le : |θ| ≤ 1 / (Q : ℝ) := hdir
  let U : ℕ → ℕ := fun v => if v < L then (L - 1 - v) / q + 1 else 0
  have hU_le : ∀ v, U v ≤ L / q + 1 := by
    intro v; dsimp only [U]
    split_ifs
    · have : (L - 1 - v) / q ≤ L / q := Nat.div_le_div_right (by omega)
      omega
    · exact Nat.zero_le _
  have hsum_U : ∑ v ∈ Finset.range q, (U v : ℝ) = (L : ℝ) := by
    have h1 := sum_range_mod_split (fun _ => (1 : ℝ)) L q hq
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    exact h1.symm
  have hsum_B_P2 : ∑ v ∈ Finset.range q,
      (((Finset.range (U v)).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card : ℝ) =
      (B_P2.card : ℝ) := by
    have h1 := sum_range_mod_split (fun t => if ∃ z : ℤ, |P2 (t : ℝ) - (z : ℝ)| < 2 * δ then (1 : ℝ) else 0) L q hq
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1.symm
  set W_max : ℝ := (10 * ((L / q + 1 + H3 : ℕ) : ℝ) ^ 3 * (((L / q + 1 : ℕ) : ℝ) / (H3 : ℝ) + 1 / η3)) ^ ((1 : ℝ) / 4)
  have hv_bound : ∀ v ∈ Finset.range q,
      ‖∑ u ∈ Finset.range (U v), f_approx (q * u + v)‖ ≤
        2 * Real.pi * (U v : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) +
        (U v : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) +
        2 * (((Finset.range (U v)).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card : ℝ) +
        2 * (5 + 2 * Real.log (M_F : ℝ)) * W_max := by
    intro v _
    have hUv_r : (U v : ℝ) ≤ ((L / q + 1 : ℕ) : ℝ) := by exact_mod_cast hU_le v
    have hθU : |θ| * (U v : ℝ) ≤ (1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ) :=
      mul_le_mul hθ_le hUv_r (Nat.cast_nonneg _) (by positivity)
    set w0 : ℝ := α0 + α1 * (v : ℝ)
    rcases exists_floor_split (U v) (hθU.trans htheta_small) with ⟨u_cut, hu_cut_le, K1, K2, hK1, hK2⟩
    have hsplit_u : ∑ u ∈ Finset.range (U v), f_approx (q * u + v) =
        (∑ s ∈ Finset.range u_cut, f_approx (q * (0 + s) + v)) +
        (∑ s ∈ Finset.range (U v - u_cut), f_approx (q * (u_cut + s) + v)) := by
      have hunion : Finset.range (U v) = Finset.range u_cut ∪ Finset.Ico u_cut (U v) := by
        ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range u_cut) (Finset.Ico u_cut (U v)) := by
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb; simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => by simp
      · refine Finset.sum_bij (fun u _ => u - u_cut) ?_ ?_ ?_ ?_
        · intro u hu; have := Finset.mem_Ico.mp hu; simp only [Finset.mem_range]; omega
        · intro a ha b hb heq; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
        · intro s hs; have := Finset.mem_range.mp hs
          exact ⟨u_cut + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro u hu; have := Finset.mem_Ico.mp hu; congr 2; congr 1; omega
    -- Helper to bound each of the two subintervals [u0, u0 + N_I)
    have hpiece : ∀ (u0 N_I : ℕ) (K_I : ℤ), u0 + N_I ≤ U v →
        (∀ s < N_I, ⌊w0 + θ * ((u0 + s : ℕ) : ℝ)⌋ = K_I) →
        ‖∑ s ∈ Finset.range N_I, f_approx (q * (u0 + s) + v)‖ ≤
          2 * Real.pi * (N_I : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) +
          (N_I : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) +
          2 * (((Finset.range N_I).filter (fun (s : ℕ) => ∃ z : ℤ, |P2 ((q * (u0 + s) + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card : ℝ) +
          (5 + 2 * Real.log (M_F : ℝ)) * W_max := by
      intro u0 N_I K_I hle_U hK_const
      by_cases hNI0 : N_I = 0
      · subst hNI0; simp only [Finset.range_zero, Finset.sum_empty, norm_zero, Nat.cast_zero,
          mul_zero, zero_mul, Finset.filter_empty, Finset.card_empty, add_zero, zero_add]
        have hMF1 : (1 : ℝ) ≤ (M_F : ℝ) := by exact_mod_cast hMF
        have hlog_nn : 0 ≤ Real.log (M_F : ℝ) := Real.log_nonneg hMF1
        positivity
      · set y0 : ℝ := Int.fract (w0 + θ * (u0 : ℝ))
        have hy0_nn : 0 ≤ y0 := Int.fract_nonneg _
        have hy0_le : y0 ≤ 1 := (Int.fract_lt_one _).le
        let g_frozen : ℕ → ℂ := fun s =>
          e (P3 ((q * (u0 + s) + v : ℕ) : ℝ) +
            (((p * ((u0 + s : ℕ) : ℤ) + K_I : ℤ) : ℝ)) * P2 ((q * (u0 + s) + v : ℕ) : ℝ) +
            y0 * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ)))
        have hfreeze : ‖∑ s ∈ Finset.range N_I, (f_approx (q * (u0 + s) + v) - g_frozen s)‖ ≤
            2 * Real.pi * (N_I : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) := by
          refine (norm_sum_le _ _).trans ?_
          have hpt : ∀ s ∈ Finset.range N_I,
              ‖f_approx (q * (u0 + s) + v) - g_frozen s‖ ≤
                2 * Real.pi * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) := by
            intro s hs
            have hsN : s < N_I := Finset.mem_range.mp hs
            have hα_eq : α0 + α1 * ((q * (u0 + s) + v : ℕ) : ℝ) =
                (w0 + θ * ((u0 + s : ℕ) : ℝ)) + ((p * ((u0 + s : ℕ) : ℤ) : ℤ) : ℝ) := by
              dsimp only [w0, θ]; push_cast; ring
            have hfl : ⌊α0 + α1 * ((q * (u0 + s) + v : ℕ) : ℝ)⌋ = p * ((u0 + s : ℕ) : ℤ) + K_I := by
              rw [hα_eq, Int.floor_add_intCast, hK_const s hsN]; ring
            have hfr : Int.fract (α0 + α1 * ((q * (u0 + s) + v : ℕ) : ℝ)) =
                Int.fract (w0 + θ * ((u0 + s : ℕ) : ℝ)) := by
              rw [hα_eq, Int.fract_add_intCast]
            have hf_eq : f_approx (q * (u0 + s) + v) =
                e (P3 ((q * (u0 + s) + v : ℕ) : ℝ) +
                  (((p * ((u0 + s : ℕ) : ℤ) + K_I : ℤ) : ℝ)) * P2 ((q * (u0 + s) + v : ℕ) : ℝ) +
                  Int.fract (w0 + θ * ((u0 + s : ℕ) : ℝ)) * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ))) := by
              dsimp only [f_approx]
              rw [e_add, e_mul_fract_eq, ← e_add, hfl, hfr]
              congr 1; ring
            rw [hf_eq]
            have hfr_diff : Int.fract (w0 + θ * ((u0 + s : ℕ) : ℝ)) - y0 = θ * (s : ℝ) := by
              dsimp only [y0]; unfold Int.fract
              have hK0 : ⌊w0 + θ * (u0 : ℝ)⌋ = K_I := by simpa using hK_const 0 (by omega)
              rw [hK_const s hsN, hK0]; push_cast; ring
            calc ‖e _ - g_frozen s‖
                ≤ 2 * Real.pi * |(Int.fract (w0 + θ * ((u0 + s : ℕ) : ℝ)) - y0) *
                    Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ))| := by
                  dsimp only [g_frozen]
                  have := norm_e_sub_e_le
                    (P3 ((q * (u0 + s) + v : ℕ) : ℝ) + (((p * ((u0 + s : ℕ) : ℤ) + K_I : ℤ) : ℝ)) * P2 ((q * (u0 + s) + v : ℕ) : ℝ) +
                      Int.fract (w0 + θ * ((u0 + s : ℕ) : ℝ)) * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ)))
                    (P3 ((q * (u0 + s) + v : ℕ) : ℝ) + (((p * ((u0 + s : ℕ) : ℤ) + K_I : ℤ) : ℝ)) * P2 ((q * (u0 + s) + v : ℕ) : ℝ) +
                      y0 * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ)))
                  have hsub : (P3 ((q * (u0 + s) + v : ℕ) : ℝ) + (((p * ((u0 + s : ℕ) : ℤ) + K_I : ℤ) : ℝ)) * P2 ((q * (u0 + s) + v : ℕ) : ℝ) +
                      Int.fract (w0 + θ * ((u0 + s : ℕ) : ℝ)) * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ))) -
                    (P3 ((q * (u0 + s) + v : ℕ) : ℝ) + (((p * ((u0 + s : ℕ) : ℤ) + K_I : ℤ) : ℝ)) * P2 ((q * (u0 + s) + v : ℕ) : ℝ) +
                      y0 * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ))) =
                    (Int.fract (w0 + θ * ((u0 + s : ℕ) : ℝ)) - y0) * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ)) := by ring
                  rwa [hsub] at this
              _ = 2 * Real.pi * (|θ| * (s : ℝ) * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ))) := by
                  rw [hfr_diff, abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s),
                    abs_of_nonneg (Int.fract_nonneg (P2 ((q * (u0 + s) + v : ℕ) : ℝ)))]
              _ ≤ 2 * Real.pi * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) := by
                  have hs_le : (s : ℝ) ≤ ((L / q + 1 : ℕ) : ℝ) := by
                    have : s ≤ L / q + 1 := by have := hU_le v; omega
                    exact_mod_cast this
                  have hfr1 : Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ)) ≤ 1 := (Int.fract_lt_one _).le
                  have h1 : |θ| * (s : ℝ) ≤ (1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ) :=
                    mul_le_mul hθ_le hs_le (Nat.cast_nonneg s) (by positivity)
                  have h2 : |θ| * (s : ℝ) * Int.fract (P2 ((q * (u0 + s) + v : ℕ) : ℝ)) ≤
                      (1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ) * 1 :=
                    mul_le_mul h1 hfr1 (Int.fract_nonneg _) (by positivity)
                  nlinarith [Real.pi_pos]
          calc ∑ s ∈ Finset.range N_I, _
              ≤ ∑ _s ∈ Finset.range N_I, (2 * Real.pi * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ))) :=
                Finset.sum_le_sum hpt
            _ = 2 * Real.pi * (N_I : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hgsub := good_subinterval_bound (c3 := c3) (c2 := c2) (c1 := c1) (c0 := c0)
          (g2 := g2) (g1 := g1) (g0 := g0) (q := q) (u0 := u0) (v := v) (N_I := N_I)
          (p := p) (K_I := K_I) hy0_nn hy0_le hδ0 hδ1 hMF hH3 hη3 hC3_good
        have hW_le : (10 * ((N_I + H3 : ℕ) : ℝ) ^ 3 * ((N_I : ℝ) / (H3 : ℝ) + 1 / η3)) ^ ((1 : ℝ) / 4) ≤ W_max := by
          dsimp only [W_max]
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          have hNI_le : N_I ≤ L / q + 1 := by have := hU_le v; omega
          have h1 : ((N_I + H3 : ℕ) : ℝ) ≤ ((L / q + 1 + H3 : ℕ) : ℝ) := by exact_mod_cast (by omega : N_I + H3 ≤ L / q + 1 + H3)
          have h2 : (N_I : ℝ) / (H3 : ℝ) ≤ ((L / q + 1 : ℕ) : ℝ) / (H3 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hNI_le) (by positivity)
          have h3 : ((N_I + H3 : ℕ) : ℝ) ^ 3 ≤ ((L / q + 1 + H3 : ℕ) : ℝ) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
          have h4 := mul_le_mul h3 (by linarith : (N_I : ℝ) / (H3 : ℝ) + 1 / η3 ≤ ((L / q + 1 : ℕ) : ℝ) / (H3 : ℝ) + 1 / η3)
            (by positivity) (by positivity)
          linarith
        have hMF1 : (1 : ℝ) ≤ (M_F : ℝ) := by exact_mod_cast hMF
        have hlog_nn : 0 ≤ Real.log (M_F : ℝ) := Real.log_nonneg hMF1
        have hdecomp : ∑ s ∈ Finset.range N_I, f_approx (q * (u0 + s) + v) =
            (∑ s ∈ Finset.range N_I, (f_approx (q * (u0 + s) + v) - g_frozen s)) +
            ∑ s ∈ Finset.range N_I, g_frozen s := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
        rw [hdecomp]
        have htri := norm_add_le (∑ s ∈ Finset.range N_I, (f_approx (q * (u0 + s) + v) - g_frozen s))
          (∑ s ∈ Finset.range N_I, g_frozen s)
        have hmul_W := mul_le_mul_of_nonneg_left hW_le (by linarith : 0 ≤ 5 + 2 * Real.log (M_F : ℝ))
        linarith
    have hp1 := hpiece 0 u_cut K1 (by omega) (fun s hs => by simpa using hK1 s hs)
    have hp2 := hpiece u_cut (U v - u_cut) K2 (by omega) (fun s hs => hK2 (u_cut + s) (by omega) (by omega))
    have hbad_add :
        (((Finset.range u_cut).filter (fun (s : ℕ) => ∃ z : ℤ, |P2 ((q * (0 + s) + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card : ℝ) +
        (((Finset.range (U v - u_cut)).filter (fun (s : ℕ) => ∃ z : ℤ, |P2 ((q * (u_cut + s) + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card : ℝ) =
        (((Finset.range (U v)).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card : ℝ) := by
      have h1 : (Finset.range (U v)).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ) =
          (Finset.range u_cut).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ) ∪
          (Finset.Ico u_cut (U v)).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ) := by
        rw [← Finset.filter_union]; congr 1
        ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint
          ((Finset.range u_cut).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ))
          ((Finset.Ico u_cut (U v)).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)) := by
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb
        have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1; omega
      have hcard2 : ((Finset.range (U v - u_cut)).filter (fun (s : ℕ) => ∃ z : ℤ, |P2 ((q * (u_cut + s) + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card =
          ((Finset.Ico u_cut (U v)).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card := by
        refine Finset.card_bij (fun s _ => u_cut + s) ?_ ?_ ?_
        · intro s hs
          have hs' := Finset.mem_filter.mp hs; have hsR := Finset.mem_range.mp hs'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hs'.2⟩
        · intro s1 _ s2 _ heq; omega
        · intro u hu
          have hu' := Finset.mem_filter.mp hu; have huI := Finset.mem_Ico.mp hu'.1
          refine ⟨u - u_cut, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
          have hrew : u_cut + (u - u_cut) = u := by omega
          rw [hrew]; exact hu'.2
      have hcard1 : ((Finset.range u_cut).filter (fun (s : ℕ) => ∃ z : ℤ, |P2 ((q * (0 + s) + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card =
          ((Finset.range u_cut).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card := by
        simp only [zero_add]
      rw [h1, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; push_cast; ring
    have hcast_U : (u_cut : ℝ) + ((U v - u_cut : ℕ) : ℝ) = (U v : ℝ) := by
      rw [Nat.cast_sub hu_cut_le]; ring
    rw [hsplit_u]
    have htri := norm_add_le (∑ s ∈ Finset.range u_cut, f_approx (q * (0 + s) + v))
      (∑ s ∈ Finset.range (U v - u_cut), f_approx (q * (u_cut + s) + v))
    have hadd_1 : 2 * Real.pi * (u_cut : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) +
        2 * Real.pi * ((U v - u_cut : ℕ) : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) =
        2 * Real.pi * (U v : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) := by
      rw [← hcast_U]; ring
    have hadd_2 : (u_cut : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) +
        ((U v - u_cut : ℕ) : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) =
        (U v : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) := by
      rw [← hcast_U]; ring
    linarith
  -- Step 4: Sum hv_bound over v ∈ range q
  have hf_approx_bound : ‖∑ t ∈ Finset.range L, f_approx t‖ ≤
      2 * Real.pi * (L : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) +
      (L : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) +
      2 * (B_P2.card : ℝ) +
      2 * (q : ℝ) * (5 + 2 * Real.log (M_F : ℝ)) * W_max := by
    rw [sum_range_mod_split f_approx L q hq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ v ∈ Finset.range q, ‖∑ u ∈ Finset.range (U v), f_approx (q * u + v)‖
        ≤ ∑ v ∈ Finset.range q,
            (2 * Real.pi * (U v : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) +
              (U v : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) +
              2 * (((Finset.range (U v)).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card : ℝ) +
              2 * (5 + 2 * Real.log (M_F : ℝ)) * W_max) := Finset.sum_le_sum hv_bound
      _ = 2 * Real.pi * (∑ v ∈ Finset.range q, (U v : ℝ)) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) +
          (∑ v ∈ Finset.range q, (U v : ℝ)) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) +
          2 * (∑ v ∈ Finset.range q,
            (((Finset.range (U v)).filter (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card : ℝ)) +
          2 * (q : ℝ) * (5 + 2 * Real.log (M_F : ℝ)) * W_max := by
            simp_rw [Finset.sum_add_distrib]
            have h1 : ∑ v ∈ Finset.range q, 2 * Real.pi * (U v : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) =
                2 * Real.pi * (∑ v ∈ Finset.range q, (U v : ℝ)) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
            have h2 : ∑ v ∈ Finset.range q, (U v : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) =
                (∑ v ∈ Finset.range q, (U v : ℝ)) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) := by
              rw [Finset.sum_mul]
            have h3 : ∑ v ∈ Finset.range q, 2 * (((Finset.range (U v)).filter
                  (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card : ℝ) =
                2 * ∑ v ∈ Finset.range q, (((Finset.range (U v)).filter
                  (fun (u : ℕ) => ∃ z : ℤ, |P2 ((q * u + v : ℕ) : ℝ) - (z : ℝ)| < 2 * δ)).card : ℝ) := by
              rw [Finset.mul_sum]
            have h4 : ∑ _v ∈ Finset.range q, (2 * (5 + 2 * Real.log (M_F : ℝ)) * W_max) =
                2 * (q : ℝ) * (5 + 2 * Real.log (M_F : ℝ)) * W_max := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            rw [h1, h2, h3, h4]
      _ = _ := by rw [hsum_U, hsum_B_P2]
  linarith

/-! Part 5: Bad-block counting and main theorem -/

lemma eventually_const_le_rpow {p : ℝ} (hp : 0 < p) (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, c ≤ (m : ℝ) ^ p :=
  ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop c)

lemma rpow_absorb {m : ℕ} {c p q : ℝ} (hm1 : (1 : ℝ) ≤ (m : ℝ))
    (hm_big : (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000))
    (hc0 : 0 ≤ c) (hc : c ≤ 10 ^ 12) (hpq : p + 1 / 1000000 ≤ q) :
    c * (m : ℝ) ^ p ≤ (m : ℝ) ^ q := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  calc c * (m : ℝ) ^ p ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000) * (m : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right (hc.trans hm_big) (Real.rpow_nonneg hm_pos.le _)
    _ = (m : ℝ) ^ (p + 1 / 1000000) := by rw [← Real.rpow_add hm_pos]; congr 1; ring
    _ ≤ (m : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le hm1 hpq

lemma rpow_ge_10e12 {m : ℕ} {p : ℝ} (hm1 : (1 : ℝ) ≤ (m : ℝ))
    (hm_big : (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000))
    (hp : (1 : ℝ) / 1000000 ≤ p) :
    (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ p :=
  hm_big.trans (Real.rpow_le_rpow_of_exponent_le hm1 hp)


noncomputable def alpha1Fn (a h : ℕ) (r : ℝ) : ℝ :=
  -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / 6) * r ^ (-(2 : ℝ))

noncomputable def g2Fn (m a : ℕ) (r : ℝ) : ℝ :=
  (-(3 : ℝ) / 32 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4))) * r ^ (-(5 : ℝ) / 4)

noncomputable def C3Fn (m a h q : ℕ) (p : ℤ) (r : ℝ) : ℝ :=
  ((q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)))) *
    r ^ (-(13 : ℝ) / 4) +
  ((q : ℝ) ^ 2 * ((p : ℝ) * (-(3 : ℝ) / 32 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4))))) *
    r ^ (-(5 : ℝ) / 4)

def isBad1 (m a h r0 : ℕ) : Prop :=
  ∃ q ∈ Finset.Icc 1 ⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊,
    ∃ p : ℤ, |(q : ℝ) * alpha1Fn a h (r0 : ℝ) - (p : ℝ)| ≤ 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)

def isBad2 (m a r0 : ℕ) : Prop :=
  ∃ k' ∈ Finset.Icc 1 (⌊(m : ℝ) ^ ((4 : ℝ) / 10000) / 12⌋₊ * ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊),
    ∃ z : ℤ, |2 * (k' : ℝ) * g2Fn m a (r0 : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(5 : ℝ) / 1000)

def isBad3 (m a h Rmin Rmax r0 : ℕ) : Prop :=
  ∃ q ∈ Finset.Icc (⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊ + 1) ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊,
    ∃ p ∈ Finset.Icc
      ⌊(q : ℝ) * alpha1Fn a h (Rmin : ℝ) - 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)⌋
      ⌈(q : ℝ) * alpha1Fn a h (Rmax : ℝ) + 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)⌉,
      |(q : ℝ) * alpha1Fn a h (r0 : ℝ) - (p : ℝ)| ≤ 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ∧
      ∃ k'' ∈ Finset.Icc 1 (⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊ * ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊),
        ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p (r0 : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(55 : ℝ) / 10000)


set_option maxHeartbeats 2400000 in
lemma good_block_final_bound {m a h Rmin Rmax r0 L : ℕ} {k : ℤ}
    (hm_ge1 : 1 ≤ m) (ha_ge1 : 1 ≤ a) (hh_lo : 1 ≤ h)
    (hm1 : (1 : ℝ) ≤ (m : ℝ))
    (hm_big : (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000))
    (hlog_small : Real.log (m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 100000))
    (hh_hi_r : (h : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 20000))
    (hk_hi_r : |(k : ℝ)| ≤ (m : ℝ) ^ ((3 : ℝ) / 100000))
    (hRmin_pos : (0 : ℝ) < (Rmin : ℝ))
    (hRmin_pow : (m : ℝ) ^ ((999 : ℝ) / 10000) ≤ (Rmin : ℝ))
    (hr0_in : (Rmin : ℝ) ≤ (r0 : ℝ) ∧ (r0 : ℝ) ≤ (Rmax : ℝ))
    (hA_hi : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((3251 : ℝ) / 10000))
    (hB_hi : 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) ≤ (m : ℝ) ^ ((1251 : ℝ) / 10000))
    (ha2_div_Rmin2 : (a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000))
    (hL_b : (m : ℝ) ^ ((23 : ℝ) / 1000) / 2 ≤ (L : ℝ) ∧ (L : ℝ) ≤ (m : ℝ) ^ ((23 : ℝ) / 1000) ∧ 1 ≤ L)
    (hQ_b : (m : ℝ) ^ ((15 : ℝ) / 1000) / 2 ≤ (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ∧
      (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((15 : ℝ) / 1000) ∧ 1 ≤ ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊)
    (hQ0_b : (m : ℝ) ^ ((12 : ℝ) / 1000) / 2 ≤ (⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊ : ℝ) ∧
      (⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((12 : ℝ) / 1000) ∧ 1 ≤ ⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊)
    (hMF_b : (m : ℝ) ^ ((12 : ℝ) / 10000) / 2 ≤ (⌊(m : ℝ) ^ ((12 : ℝ) / 10000)⌋₊ : ℝ) ∧
      (⌊(m : ℝ) ^ ((12 : ℝ) / 10000)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((12 : ℝ) / 10000) ∧ 1 ≤ ⌊(m : ℝ) ^ ((12 : ℝ) / 10000)⌋₊)
    (hMET_b : (m : ℝ) ^ ((4 : ℝ) / 10000) / 12 / 2 ≤ (⌊(m : ℝ) ^ ((4 : ℝ) / 10000) / 12⌋₊ : ℝ) ∧
      (⌊(m : ℝ) ^ ((4 : ℝ) / 10000) / 12⌋₊ : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 10000) / 12 ∧ 1 ≤ ⌊(m : ℝ) ^ ((4 : ℝ) / 10000) / 12⌋₊)
    (hH2_b : (m : ℝ) ^ ((2 : ℝ) / 1000) / 2 ≤ (⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊ : ℝ) ∧
      (⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 1000) ∧ 1 ≤ ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊)
    (hα1_eq : ∀ r : ℝ, 0 < r → alpha1Fn a h r = -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * r ^ (2 : ℕ))))
    (hα1_mono : ∀ x y, (Rmin : ℝ) ≤ y → y ≤ x → x ≤ (Rmax : ℝ) →
      ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ))) * (x - y) ≤ alpha1Fn a h x - alpha1Fn a h y)
    (hnb1 : ¬ isBad1 m a h r0)
    (hnb2 : ¬ isBad2 m a r0)
    (hnb3 : ¬ isBad3 m a h Rmin Rmax r0) :
    ‖∑ t ∈ Finset.range L, e (psiPhase m a k h (r0 + t))‖ ≤
      (1 : ℝ) / 10 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_ge1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_lo
  set A : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
  set B : ℝ := 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)
  set Q : ℕ := ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊
  set Q0 : ℕ := ⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊
  set δ : ℝ := (m : ℝ) ^ (-(4 : ℝ) / 10000)
  set M_F : ℕ := ⌊(m : ℝ) ^ ((12 : ℝ) / 10000)⌋₊
  set M_ET : ℕ := ⌊(m : ℝ) ^ ((4 : ℝ) / 10000) / 12⌋₊
  set H2 : ℕ := ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊
  set η2 : ℝ := (m : ℝ) ^ (-(5 : ℝ) / 1000)
  set H3 : ℕ := ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊
  set η3 : ℝ := (m : ℝ) ^ (-(55 : ℝ) / 10000)
  have hH3_b : (m : ℝ) ^ ((2 : ℝ) / 1000) / 2 ≤ (H3 : ℝ) ∧ (H3 : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 1000) ∧ 1 ≤ H3 := hH2_b
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hm_pos _
  have hδ1 : δ ≤ 1 / 4 := by
    dsimp only [δ]
    have h1 := rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 4 / 10000)
    rw [show -(4 : ℝ) / 10000 = -((4 : ℝ) / 10000) by ring, Real.rpow_neg hm_pos.le,
      inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hδ_MET : 2 * δ ≤ 1 / (6 * (M_ET : ℝ)) := by
    have hM_pos : (0 : ℝ) < (M_ET : ℝ) := by exact_mod_cast hMET_b.2.2
    rw [le_div_iff₀ (by positivity)]
    have hmul : 2 * δ * (6 * (M_ET : ℝ)) ≤ 2 * δ * (6 * ((m : ℝ) ^ ((4 : ℝ) / 10000) / 12)) := by
      have := hMET_b.2.1; nlinarith
    have hrhs : 2 * δ * (6 * ((m : ℝ) ^ ((4 : ℝ) / 10000) / 12)) = 1 := by
      dsimp only [δ]
      have : (m : ℝ) ^ (-(4 : ℝ) / 10000) * (m : ℝ) ^ ((4 : ℝ) / 10000) = 1 := by
        rw [← Real.rpow_add hm_pos]; norm_num
      linarith
    linarith
  have hη2 : 0 < η2 := Real.rpow_pos_of_pos hm_pos _
  have hη3 : 0 < η3 := Real.rpow_pos_of_pos hm_pos _
  let P_range : ℕ → Finset ℤ := fun q =>
    Finset.Icc ⌊(q : ℝ) * alpha1Fn a h (Rmin : ℝ) - 1 / (Q : ℝ)⌋
      ⌈(q : ℝ) * alpha1Fn a h (Rmax : ℝ) + 1 / (Q : ℝ)⌉
  have hr0_ge1 : 1 ≤ r0 := by
    have h1 : (1 : ℝ) ≤ (r0 : ℝ) := (Real.one_le_rpow hm1 (by norm_num)).trans (hRmin_pow.trans hr0_in.1)
    exact_mod_cast h1
  have hr0_pos : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0_ge1
  have hLr : 2 * L ≤ r0 := by
    have h1 : 2 * (L : ℝ) ≤ (r0 : ℝ) := by
      have h2 := rpow_absorb hm1 hm_big (c := 2) (p := (23 : ℝ) / 1000) (q := (999 : ℝ) / 10000)
        (by norm_num) (by norm_num) (by norm_num)
      linarith [hL_b.2.1, hRmin_pow, hr0_in.1]
    exact_mod_cast h1
  -- Dirichlet approximation to alpha1(r0)
  have hQ_pos_nat : 0 < Q := by have := hQ_b.2.2; omega
  rcases Real.exists_nat_abs_mul_sub_round_le (alpha1Fn a h (r0 : ℝ)) hQ_pos_nat with ⟨q, hq_pos_nat, hq_le_Q, hdir_raw⟩
  set p : ℤ := round ((q : ℝ) * alpha1Fn a h (r0 : ℝ))
  have hdir : |(q : ℝ) * alpha1Fn a h (r0 : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) := by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos_nat
    have h1 : 1 / ((Q : ℝ) + 1) ≤ 1 / (Q : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hQ_pos (by linarith)
    exact hdir_raw.trans h1
  have hq_gt_Q0 : Q0 < q := by
    by_contra hle; push Not at hle
    exact hnb1 ⟨q, Finset.mem_Icc.mpr ⟨by omega, hle⟩, p, hdir⟩
  have hp_mem : p ∈ P_range q := by
    dsimp only [P_range]; rw [Finset.mem_Icc]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
    have hmono1 : alpha1Fn a h (Rmin : ℝ) ≤ alpha1Fn a h (r0 : ℝ) := by
      have hstep := hα1_mono (r0 : ℝ) (Rmin : ℝ) le_rfl hr0_in.1 hr0_in.2
      have hnn : 0 ≤ (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ)) * ((r0 : ℝ) - (Rmin : ℝ)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hr0_in.1)
      linarith
    have hmono2 : alpha1Fn a h (r0 : ℝ) ≤ alpha1Fn a h (Rmax : ℝ) := by
      have hstep := hα1_mono (Rmax : ℝ) (r0 : ℝ) hr0_in.1 hr0_in.2 le_rfl
      have hnn : 0 ≤ (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ)) * ((Rmax : ℝ) - (r0 : ℝ)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hr0_in.2)
      linarith
    have hq_m1 : (q : ℝ) * alpha1Fn a h (Rmin : ℝ) ≤ (q : ℝ) * alpha1Fn a h (r0 : ℝ) :=
      mul_le_mul_of_nonneg_left hmono1 hq_pos.le
    have hq_m2 : (q : ℝ) * alpha1Fn a h (r0 : ℝ) ≤ (q : ℝ) * alpha1Fn a h (Rmax : ℝ) :=
      mul_le_mul_of_nonneg_left hmono2 hq_pos.le
    have hdir_b := abs_le.mp hdir
    have hlo : (q : ℝ) * alpha1Fn a h (Rmin : ℝ) - 1 / (Q : ℝ) ≤ (p : ℝ) := by linarith
    have hhi : (p : ℝ) ≤ (q : ℝ) * alpha1Fn a h (Rmax : ℝ) + 1 / (Q : ℝ) := by linarith
    constructor
    · have h1 : ((⌊(q : ℝ) * alpha1Fn a h (Rmin : ℝ) - 1 / (Q : ℝ)⌋ : ℤ) : ℝ) ≤ (p : ℝ) :=
        (Int.floor_le _).trans hlo
      exact_mod_cast h1
    · have h2 : (p : ℝ) ≤ ((⌈(q : ℝ) * alpha1Fn a h (Rmax : ℝ) + 1 / (Q : ℝ)⌉ : ℤ) : ℝ) :=
        hhi.trans (Int.le_ceil _)
      exact_mod_cast h2
  have hq_ge : (m : ℝ) ^ ((12 : ℝ) / 1000) / 2 ≤ (q : ℝ) :=
    hQ0_b.1.trans (by exact_mod_cast (by omega : Q0 ≤ q))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos_nat
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_b.2.2
  have hL_div_q_le : ((L / q + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ ((11 : ℝ) / 1000) := by
    have h1 : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := Nat.cast_div_le
    have h2 : (L : ℝ) / (q : ℝ) ≤ (m : ℝ) ^ ((23 : ℝ) / 1000) / ((m : ℝ) ^ ((12 : ℝ) / 1000) / 2) :=
      div_le_div₀ (by positivity) hL_b.2.1 (by positivity) hq_ge
    have h3 : (m : ℝ) ^ ((23 : ℝ) / 1000) / ((m : ℝ) ^ ((12 : ℝ) / 1000) / 2) = 2 * (m : ℝ) ^ ((11 : ℝ) / 1000) := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.rpow_sub hm_pos]; norm_num
    have h4 : (1 : ℝ) ≤ (m : ℝ) ^ ((11 : ℝ) / 1000) := Real.one_le_rpow hm1 (by norm_num)
    push_cast; linarith
  have htheta_small : (1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    have hinvQ : 1 / (Q : ℝ) ≤ 2 * (m : ℝ) ^ (-(15 : ℝ) / 1000) := by
      rw [div_le_iff₀ hQ_pos]
      have h2 : (m : ℝ) ^ (-(15 : ℝ) / 1000) * (m : ℝ) ^ ((15 : ℝ) / 1000) = 1 := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hQ_b.1 (by positivity : 0 ≤ 2 * (m : ℝ) ^ (-(15 : ℝ) / 1000))
      have heq : 2 * (m : ℝ) ^ (-(15 : ℝ) / 1000) * ((m : ℝ) ^ ((15 : ℝ) / 1000) / 2) = 1 := by linarith
      linarith
    have h1 := mul_le_mul hinvQ hL_div_q_le (Nat.cast_nonneg _) (by positivity)
    have h2 : 6 * ((m : ℝ) ^ (-(15 : ℝ) / 1000) * (m : ℝ) ^ ((11 : ℝ) / 1000)) ≤ 1 / 2 := by
      rw [← Real.rpow_add hm_pos]
      have h3 := rpow_absorb hm1 hm_big (c := 12) (p := -(15 : ℝ) / 1000 + 11 / 1000) (q := 0)
        (by norm_num) (by norm_num) (by norm_num)
      rw [Real.rpow_zero] at h3; linarith
    linarith
  have hg3_small : B * (r0 : ℝ) ^ (-(9 : ℝ) / 4) * (L : ℝ) ^ 3 ≤ δ := by
    have hr0_pow : (m : ℝ) ^ ((999 : ℝ) / 10000) ≤ (r0 : ℝ) := hRmin_pow.trans hr0_in.1
    have hr : (r0 : ℝ) ^ (-(9 : ℝ) / 4) ≤ ((m : ℝ) ^ ((999 : ℝ) / 10000)) ^ (-(9 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hr0_pow (by norm_num)
    rw [← Real.rpow_mul hm_pos.le] at hr
    have hL3 : (L : ℝ) ^ 3 ≤ (m : ℝ) ^ ((69 : ℝ) / 1000) := by
      have h1 := pow_le_pow_left₀ hL_pos.le hL_b.2.1 3
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 3, ← Real.rpow_mul hm_pos.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have h1 := mul_le_mul (mul_le_mul hB_hi hr (by positivity) (by positivity)) hL3 (by positivity) (by positivity)
    rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hg2_good : ∀ k' ∈ Finset.Icc 1 (M_ET * H2), ∀ z : ℤ,
      η2 ≤ |2 * (k' : ℝ) * (-(3 : ℝ) / 32 * B * (r0 : ℝ) ^ (-(5 : ℝ) / 4)) - (z : ℝ)| := by
    intro k' hk' z; by_contra hlt; push Not at hlt
    exact hnb2 ⟨k', hk', z, by dsimp only [g2Fn]; dsimp only [B, η2] at hlt; linarith⟩
  have hC3_good : ∀ s1 ∈ Finset.Icc 1 H3, ∀ s2 ∈ Finset.Icc 1 H3, ∀ z : ℤ,
      η3 ≤ |6 * (s1 : ℝ) * (s2 : ℝ) *
        ((q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4)) +
          (p : ℝ) * (-(3 : ℝ) / 32 * B * (r0 : ℝ) ^ (-(5 : ℝ) / 4)))) - (z : ℝ)| := by
    intro s1 hs1 s2 hs2 z; by_contra hlt; push Not at hlt
    have hs1I := Finset.mem_Icc.mp hs1; have hs2I := Finset.mem_Icc.mp hs2
    have hk''_mem : s1 * s2 ∈ Finset.Icc 1 (H3 * H3) :=
      Finset.mem_Icc.mpr ⟨by nlinarith, Nat.mul_le_mul hs1I.2 hs2I.2⟩
    have hmul : 6 * ((s1 * s2 : ℕ) : ℝ) * C3Fn m a h q p (r0 : ℝ) =
        6 * (s1 : ℝ) * (s2 : ℝ) *
          ((q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * A * (r0 : ℝ) ^ (-(13 : ℝ) / 4)) +
            (p : ℝ) * (-(3 : ℝ) / 32 * B * (r0 : ℝ) ^ (-(5 : ℝ) / 4)))) := by
      dsimp only [C3Fn]; push_cast; ring
    exact hnb3 ⟨q, Finset.mem_Icc.mpr ⟨by omega, hq_le_Q⟩, p, hp_mem,
      hdir, s1 * s2, hk''_mem, z, by rw [hmul]; exact hlt.le⟩
  have hgb := good_block_bound (k := k) hm_ge1 ha_ge1 hh_lo hr0_ge1 hL_b.2.2 hLr (by omega : 1 ≤ q)
    hQ_b.2.2 hMF_b.2.2 hMET_b.2.2 hH2_b.2.2 hH3_b.2.2 hδ0 hδ1 hδ_MET hη2 hη3
    (by rwa [← hα1_eq (r0 : ℝ) hr0_pos]) htheta_small hg3_small hg2_good hC3_good
  -- Bound each of the 5 terms on RHS of hgb by (1/50) * L * m^(-1/5000)
  have hr0_pow : (m : ℝ) ^ ((999 : ℝ) / 10000) ≤ (r0 : ℝ) := hRmin_pow.trans hr0_in.1
  have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
  -- Term 1: Taylor error
  have hT1 : 2 * Real.pi * (L : ℝ) * (5 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 +
      (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2) ≤
      (1 : ℝ) / 50 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    have hp1 : 5 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 ≤
        5 * (m : ℝ) ^ (-(7 : ℝ) / 1000) := by
      have hr17 : (r0 : ℝ) ^ (-(17 : ℝ) / 4) ≤ ((m : ℝ) ^ ((999 : ℝ) / 10000)) ^ (-(17 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hr0_pow (by norm_num)
      rw [← Real.rpow_mul hm_pos.le] at hr17
      have hL4 : (L : ℝ) ^ 4 ≤ (m : ℝ) ^ ((92 : ℝ) / 1000) := by
        have h1 := pow_le_pow_left₀ hL_pos.le hL_b.2.1 4
        rw [← Real.rpow_natCast ((m : ℝ) ^ _) 4, ← Real.rpow_mul hm_pos.le] at h1
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul hh_hi_r hA_hi (by positivity) (by positivity)) hr17
        (by positivity) (by positivity)) hL4 (by positivity) (by positivity)
      rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos] at h1
      have h2 := h1.trans (Real.rpow_le_rpow_of_exponent_le hm1
        (show (3 : ℝ) / 20000 + 3251 / 10000 + 999 / 10000 * (-(17 : ℝ) / 4) + 92 / 1000 ≤ -(7 : ℝ) / 1000 by norm_num))
      have hrew : 5 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 =
          5 * ((h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4) := by ring
      linarith
    have hp2 : (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 ≤
        (m : ℝ) ^ (-(7 : ℝ) / 1000) := by
      have hk1 : |(k : ℝ)| + 1 ≤ 2 * (m : ℝ) ^ ((3 : ℝ) / 100000) := by
        linarith [hk_hi_r, Real.one_le_rpow hm1 (by norm_num : (0 : ℝ) ≤ 3 / 100000)]
      have ha2_r0 : (a : ℝ) ^ (2 : ℕ) / (r0 : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000) / (m : ℝ) ^ ((999 : ℝ) / 10000) := by
        have h1 : (a : ℝ) ^ (2 : ℕ) / (r0 : ℝ) ^ (3 : ℕ) = ((a : ℝ) ^ (2 : ℕ) / (r0 : ℝ) ^ (2 : ℕ)) / (r0 : ℝ) := by
          field_simp [hr0_pos.ne']
        rw [h1]
        have h2 : (a : ℝ) ^ (2 : ℕ) / (r0 : ℝ) ^ (2 : ℕ) ≤ (a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hRmin_pos.le hr0_in.1 2)
        exact div_le_div₀ (by positivity) (h2.trans ha2_div_Rmin2) (by positivity) hr0_pow
      rw [← Real.rpow_sub hm_pos] at ha2_r0
      have hL2 : (L : ℝ) ^ 2 ≤ (m : ℝ) ^ ((46 : ℝ) / 1000) := by
        have h1 := pow_le_pow_left₀ hL_pos.le hL_b.2.1 2
        rw [← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at h1
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
      have hrew : (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 =
          (1 / 6) * ((h : ℝ) * (|(k : ℝ)| + 1) * ((a : ℝ) ^ (2 : ℕ) / (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2) := by ring
      rw [hrew]
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul hh_hi_r hk1 (by positivity) (by positivity)) ha2_r0
        (by positivity) (by positivity)) hL2 (by positivity) (by positivity)
      have h2 : (m : ℝ) ^ ((3 : ℝ) / 20000) * (2 * (m : ℝ) ^ ((3 : ℝ) / 100000)) *
          (m : ℝ) ^ ((3 : ℝ) / 10000 - 999 / 10000) * (m : ℝ) ^ ((46 : ℝ) / 1000) =
          2 * (m : ℝ) ^ ((3 : ℝ) / 20000 + 3 / 100000 + (3 / 10000 - 999 / 10000) + 46 / 1000) := by
        have h3 : (m : ℝ) ^ ((3 : ℝ) / 20000) * (m : ℝ) ^ ((3 : ℝ) / 100000) *
            (m : ℝ) ^ ((3 : ℝ) / 10000 - 999 / 10000) * (m : ℝ) ^ ((46 : ℝ) / 1000) =
            (m : ℝ) ^ ((3 : ℝ) / 20000 + 3 / 100000 + (3 / 10000 - 999 / 10000) + 46 / 1000) := by
          rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
        linarith
      have h3 := Real.rpow_le_rpow_of_exponent_le hm1 (show (3 : ℝ) / 20000 + 3 / 100000 + (3 / 10000 - 999 / 10000) + 46 / 1000 ≤ -(7 : ℝ) / 1000 by norm_num)
      have hm7_nn : (0 : ℝ) ≤ (m : ℝ) ^ (-(7 : ℝ) / 1000) := by positivity
      linarith
    have hfin := rpow_absorb hm1 hm_big (c := 2400) (p := -(7 : ℝ) / 1000) (q := -((1 : ℝ) / 5000))
      (by norm_num) (by norm_num) (by norm_num)
    have hsum : 5 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 +
        (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2 ≤
        6 * (m : ℝ) ^ (-(7 : ℝ) / 1000) := by linarith
    have h1 : 2 * Real.pi * (5 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 +
        (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2) ≤
        48 * (m : ℝ) ^ (-(7 : ℝ) / 1000) := by
      have h1a := mul_le_mul (by linarith : 2 * Real.pi ≤ 8) hsum (by positivity) (by positivity)
      linarith
    have h1' : 2 * Real.pi * (5 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 +
        (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2) ≤
        (1 : ℝ) / 50 * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by linarith
    calc 2 * Real.pi * (L : ℝ) * (5 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 +
          (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2)
        = (L : ℝ) * (2 * Real.pi * (5 * (h : ℝ) * A * (r0 : ℝ) ^ (-(17 : ℝ) / 4) * (L : ℝ) ^ 4 +
          (h : ℝ) * (|(k : ℝ)| + 1) * (a : ℝ) ^ (2 : ℕ) / (6 * (r0 : ℝ) ^ (3 : ℕ)) * (L : ℝ) ^ 2)) := by ring
      _ ≤ (L : ℝ) * ((1 : ℝ) / 50 * (m : ℝ) ^ (-((1 : ℝ) / 5000))) := mul_le_mul_of_nonneg_left h1' hL_pos.le
      _ = (1 : ℝ) / 50 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by ring
  -- Term 2: Freeze error
  have hT2 : 2 * Real.pi * (L : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) ≤
      (1 : ℝ) / 50 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    have hinvQ : 1 / (Q : ℝ) ≤ 2 * (m : ℝ) ^ (-(15 : ℝ) / 1000) := by
      rw [div_le_iff₀ hQ_pos]
      have h2 : (m : ℝ) ^ (-(15 : ℝ) / 1000) * (m : ℝ) ^ ((15 : ℝ) / 1000) = 1 := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have h3 := mul_le_mul_of_nonneg_left hQ_b.1 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ (-(15 : ℝ) / 1000))
      calc (1 : ℝ) = 2 * (m : ℝ) ^ (-(15 : ℝ) / 1000) * ((m : ℝ) ^ ((15 : ℝ) / 1000) / 2) := by
            linear_combination -h2
        _ ≤ 2 * (m : ℝ) ^ (-(15 : ℝ) / 1000) * (Q : ℝ) := h3
    have h1 := mul_le_mul hinvQ hL_div_q_le (Nat.cast_nonneg _) (by positivity)
    have h1r : 2 * (m : ℝ) ^ (-(15 : ℝ) / 1000) * (3 * (m : ℝ) ^ ((11 : ℝ) / 1000)) =
        6 * ((m : ℝ) ^ (-(15 : ℝ) / 1000) * (m : ℝ) ^ ((11 : ℝ) / 1000)) := by ring
    have h2 : 2400 * ((m : ℝ) ^ (-(15 : ℝ) / 1000) * (m : ℝ) ^ ((11 : ℝ) / 1000)) ≤ (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
      rw [← Real.rpow_add hm_pos]
      exact rpow_absorb hm1 hm_big (c := 2400) (by norm_num) (by norm_num) (by norm_num)
    have h3 : 2 * Real.pi * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ)) ≤
        (1 : ℝ) / 50 * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
      have h3a := mul_le_mul (by linarith : 2 * Real.pi ≤ 8) (by linarith : (1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ) ≤
        6 * ((m : ℝ) ^ (-(15 : ℝ) / 1000) * (m : ℝ) ^ ((11 : ℝ) / 1000))) (by positivity) (by positivity)
      linarith
    calc 2 * Real.pi * (L : ℝ) * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ))
        = (L : ℝ) * (2 * Real.pi * ((1 / (Q : ℝ)) * ((L / q + 1 : ℕ) : ℝ))) := by ring
      _ ≤ (L : ℝ) * ((1 : ℝ) / 50 * (m : ℝ) ^ (-((1 : ℝ) / 5000))) := mul_le_mul_of_nonneg_left h3 hL_pos.le
      _ = (1 : ℝ) / 50 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by ring
  -- Term 3: Fejer error
  have hT3 : (L : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2)) ≤
      (1 : ℝ) / 50 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    have hMF_term : 1 / (2 * (M_F : ℝ) * δ ^ 2) ≤ δ := by
      have h1 : (m : ℝ) ^ ((12 : ℝ) / 10000) ≤ 2 * (M_F : ℝ) := by linarith [hMF_b.1]
      have h2 : 1 ≤ 2 * (M_F : ℝ) * δ ^ 3 := by
        have h3 : (m : ℝ) ^ ((12 : ℝ) / 10000) * δ ^ 3 = 1 := by
          dsimp only [δ]; rw [← Real.rpow_natCast ((m : ℝ) ^ _) 3, ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos]; norm_num
        have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ δ ^ 3)
        linarith
      have hMF_pos : (0 : ℝ) < (M_F : ℝ) := by exact_mod_cast hMF_b.2.2
      rw [div_le_iff₀ (by positivity)]
      have : δ * (2 * (M_F : ℝ) * δ ^ 2) = 2 * (M_F : ℝ) * δ ^ 3 := by ring
      linarith
    have hfin := rpow_absorb hm1 hm_big (c := 450) (p := -(4 : ℝ) / 10000) (q := -((1 : ℝ) / 5000))
      (by norm_num) (by norm_num) (by norm_num)
    have h3 : 2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2) ≤ (1 : ℝ) / 50 * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
      have hpi_d := mul_le_mul_of_nonneg_right (by linarith : 2 * Real.pi ≤ 8) hδ0.le
      dsimp only [δ] at hMF_term hpi_d ⊢
      linarith
    calc (L : ℝ) * (2 * Real.pi * δ + 1 / (2 * (M_F : ℝ) * δ ^ 2))
        ≤ (L : ℝ) * ((1 : ℝ) / 50 * (m : ℝ) ^ (-((1 : ℝ) / 5000))) := mul_le_mul_of_nonneg_left h3 hL_pos.le
      _ = (1 : ℝ) / 50 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by ring
  -- Term 4: B_P2 error
  have hT4 : 4 * (4 * (L : ℝ) / (M_ET : ℝ) +
      8 * (((L + H2 : ℕ) : ℝ) * ((L : ℝ) / (H2 : ℝ) + 1 / η2)) ^ ((1 : ℝ) / 2)) ≤
      (1 : ℝ) / 50 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    have hp1 : 4 * (L : ℝ) / (M_ET : ℝ) ≤ 96 * (L : ℝ) * (m : ℝ) ^ (-(4 : ℝ) / 10000) := by
      have hM_pos : (0 : ℝ) < (M_ET : ℝ) := by exact_mod_cast hMET_b.2.2
      have h1 : (m : ℝ) ^ ((4 : ℝ) / 10000) / 24 ≤ (M_ET : ℝ) := by linarith [hMET_b.1]
      rw [div_le_iff₀ hM_pos]
      have h2 : (m : ℝ) ^ (-(4 : ℝ) / 10000) * (m : ℝ) ^ ((4 : ℝ) / 10000) = 1 := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 96 * (L : ℝ) * (m : ℝ) ^ (-(4 : ℝ) / 10000))
      calc 4 * (L : ℝ) = 96 * (L : ℝ) * (m : ℝ) ^ (-(4 : ℝ) / 10000) * ((m : ℝ) ^ ((4 : ℝ) / 10000) / 24) := by
            linear_combination -4 * (L : ℝ) * h2
        _ ≤ 96 * (L : ℝ) * (m : ℝ) ^ (-(4 : ℝ) / 10000) * (M_ET : ℝ) := h3
    have hp2 : (((L + H2 : ℕ) : ℝ) * ((L : ℝ) / (H2 : ℝ) + 1 / η2)) ^ ((1 : ℝ) / 2) ≤
        4 * (L : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 1000) := by
      have hH2_le_L : (H2 : ℝ) ≤ (L : ℝ) := by
        have h1 := rpow_absorb hm1 hm_big (c := 2) (p := (2 : ℝ) / 1000) (q := (23 : ℝ) / 1000)
          (by norm_num) (by norm_num) (by norm_num)
        linarith [hH2_b.2.1, hL_b.1]
      have hLH2 : ((L + H2 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by push_cast; linarith
      have hL_div_H2 : (L : ℝ) / (H2 : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) ^ (-(2 : ℝ) / 1000) := by
        have hH_pos : (0 : ℝ) < (H2 : ℝ) := by exact_mod_cast hH2_b.2.2
        rw [div_le_iff₀ hH_pos]
        have h2 : (m : ℝ) ^ (-(2 : ℝ) / 1000) * (m : ℝ) ^ ((2 : ℝ) / 1000) = 1 := by
          rw [← Real.rpow_add hm_pos]; norm_num
        have h3 := mul_le_mul_of_nonneg_left hH2_b.1 (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) ^ (-(2 : ℝ) / 1000))
        calc (L : ℝ) = 2 * (L : ℝ) * (m : ℝ) ^ (-(2 : ℝ) / 1000) * ((m : ℝ) ^ ((2 : ℝ) / 1000) / 2) := by
              linear_combination -(L : ℝ) * h2
          _ ≤ 2 * (L : ℝ) * (m : ℝ) ^ (-(2 : ℝ) / 1000) * (H2 : ℝ) := h3
      have hinvη2 : 1 / η2 ≤ (L : ℝ) * (m : ℝ) ^ (-(2 : ℝ) / 1000) := by
        dsimp only [η2]
        rw [one_div, ← Real.rpow_neg hm_pos.le, neg_div, neg_neg]
        have h1 := rpow_absorb hm1 hm_big (c := 2) (p := (5 : ℝ) / 1000) (q := (23 : ℝ) / 1000 + (-(2 : ℝ) / 1000))
          (by norm_num) (by norm_num) (by norm_num)
        rw [Real.rpow_add hm_pos] at h1
        have h2 := mul_le_mul_of_nonneg_right hL_b.1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (-(2 : ℝ) / 1000))
        have h2r : (m : ℝ) ^ ((23 : ℝ) / 1000) / 2 * (m : ℝ) ^ (-(2 : ℝ) / 1000) =
            (1 / 2) * ((m : ℝ) ^ ((23 : ℝ) / 1000) * (m : ℝ) ^ (-(2 : ℝ) / 1000)) := by ring
        linarith
      have hprod : ((L + H2 : ℕ) : ℝ) * ((L : ℝ) / (H2 : ℝ) + 1 / η2) ≤
          (4 * (L : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 1000)) ^ (2 : ℕ) := by
        have h1 := mul_le_mul hLH2 (by linarith : (L : ℝ) / (H2 : ℝ) + 1 / η2 ≤ 3 * (L : ℝ) * (m : ℝ) ^ (-(2 : ℝ) / 1000))
          (by positivity) (by positivity)
        have hsq : (4 * (L : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 1000)) ^ (2 : ℕ) =
            16 * (L : ℝ) ^ 2 * (m : ℝ) ^ (-(2 : ℝ) / 1000) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le]; norm_num
        rw [hsq]
        have hnn : (0 : ℝ) ≤ (L : ℝ) ^ 2 * (m : ℝ) ^ (-(2 : ℝ) / 1000) := by positivity
        have h1' : 2 * (L : ℝ) * (3 * (L : ℝ) * (m : ℝ) ^ (-(2 : ℝ) / 1000)) =
            6 * ((L : ℝ) ^ 2 * (m : ℝ) ^ (-(2 : ℝ) / 1000)) := by ring
        have hsq' : 16 * (L : ℝ) ^ 2 * (m : ℝ) ^ (-(2 : ℝ) / 1000) =
            16 * ((L : ℝ) ^ 2 * (m : ℝ) ^ (-(2 : ℝ) / 1000)) := by ring
        linarith
      have hroot := Real.rpow_le_rpow (by positivity) hprod (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
      rw [← Real.rpow_natCast (4 * (L : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 1000)) 2,
        ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at hroot
      exact hroot
    have h1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : -(1 : ℝ) / 1000 ≤ -(4 : ℝ) / 10000)) hL_pos.le
    have hfin := mul_le_mul_of_nonneg_left
      (rpow_absorb hm1 hm_big (c := 26000) (p := -(4 : ℝ) / 10000) (q := -((1 : ℝ) / 5000))
        (by norm_num) (by norm_num) (by norm_num)) hL_pos.le
    have hnn4 : (0 : ℝ) ≤ (L : ℝ) * (m : ℝ) ^ (-(4 : ℝ) / 10000) := by positivity
    have h1r : 4 * (L : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 1000) = 4 * ((L : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 1000)) := by ring
    have h2r : 96 * (L : ℝ) * (m : ℝ) ^ (-(4 : ℝ) / 10000) = 96 * ((L : ℝ) * (m : ℝ) ^ (-(4 : ℝ) / 10000)) := by ring
    have h3r : (L : ℝ) * (26000 * (m : ℝ) ^ (-(4 : ℝ) / 10000)) = 26000 * ((L : ℝ) * (m : ℝ) ^ (-(4 : ℝ) / 10000)) := by ring
    have h4r : (1 : ℝ) / 50 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) = (1 : ℝ) / 50 * ((L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000))) := by ring
    linarith only [hp1, hp2, h1, hfin, hnn4, h1r, h2r, h3r, h4r]
  -- Term 5: Cubic Weyl error
  have hT5 : 2 * (q : ℝ) * (5 + 2 * Real.log (M_F : ℝ)) *
      (10 * ((L / q + 1 + H3 : ℕ) : ℝ) ^ 3 * (((L / q + 1 : ℕ) : ℝ) / (H3 : ℝ) + 1 / η3)) ^ ((1 : ℝ) / 4) ≤
      (1 : ℝ) / 50 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    have hLq_ge : (m : ℝ) ^ ((8 : ℝ) / 1000) / 2 ≤ (L : ℝ) / (q : ℝ) := by
      have hq_le_m : (q : ℝ) ≤ (m : ℝ) ^ ((15 : ℝ) / 1000) := (by exact_mod_cast hq_le_Q : (q : ℝ) ≤ (Q : ℝ)).trans hQ_b.2.1
      have h1 := div_le_div₀ (by positivity) hL_b.1 hq_pos hq_le_m
      have h2 : (m : ℝ) ^ ((23 : ℝ) / 1000) / 2 / (m : ℝ) ^ ((15 : ℝ) / 1000) = (m : ℝ) ^ ((8 : ℝ) / 1000) / 2 := by
        rw [div_right_comm, ← Real.rpow_sub hm_pos]; norm_num
      linarith
    have hH3_le_Lq : (H3 : ℝ) ≤ (L : ℝ) / (q : ℝ) := by
      have h1 := rpow_absorb hm1 hm_big (c := 2) (p := (2 : ℝ) / 1000) (q := (8 : ℝ) / 1000)
        (by norm_num) (by norm_num) (by norm_num)
      linarith [hH3_b.2.1, hLq_ge]
    have h1_le_Lq : (1 : ℝ) ≤ (L : ℝ) / (q : ℝ) := by
      have h1 := rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 8 / 1000)
      linarith [hLq_ge]
    have hLq1_le : ((L / q + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) / (q : ℝ)) := by
      push_cast; have h1 : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := Nat.cast_div_le; linarith
    have hLqH3_le : ((L / q + 1 + H3 : ℕ) : ℝ) ≤ 3 * ((L : ℝ) / (q : ℝ)) := by
      push_cast; have h1 : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := Nat.cast_div_le; linarith
    have hdiv_H3 : ((L / q + 1 : ℕ) : ℝ) / (H3 : ℝ) ≤ 4 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(2 : ℝ) / 1000) := by
      have hH_pos : (0 : ℝ) < (H3 : ℝ) := by exact_mod_cast hH3_b.2.2
      rw [div_le_iff₀ hH_pos]
      have h2 : (m : ℝ) ^ (-(2 : ℝ) / 1000) * (m : ℝ) ^ ((2 : ℝ) / 1000) = 1 := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have h3 := mul_le_mul_of_nonneg_left hH3_b.1 (by positivity : (0 : ℝ) ≤ 4 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(2 : ℝ) / 1000))
      have h4 : 2 * ((L : ℝ) / (q : ℝ)) = 4 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(2 : ℝ) / 1000) * ((m : ℝ) ^ ((2 : ℝ) / 1000) / 2) := by
        linear_combination -2 * ((L : ℝ) / (q : ℝ)) * h2
      linarith
    have hinvη3 : 1 / η3 ≤ ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(2 : ℝ) / 1000) := by
      dsimp only [η3]
      rw [one_div, ← Real.rpow_neg hm_pos.le, neg_div, neg_neg]
      have h1 := rpow_absorb hm1 hm_big (c := 2) (p := (55 : ℝ) / 10000) (q := (8 : ℝ) / 1000 + (-(2 : ℝ) / 1000))
        (by norm_num) (by norm_num) (by norm_num)
      rw [Real.rpow_add hm_pos] at h1
      have h2 := mul_le_mul_of_nonneg_right hLq_ge (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (-(2 : ℝ) / 1000))
      have h2r : (m : ℝ) ^ ((8 : ℝ) / 1000) / 2 * (m : ℝ) ^ (-(2 : ℝ) / 1000) =
          (1 / 2) * ((m : ℝ) ^ ((8 : ℝ) / 1000) * (m : ℝ) ^ (-(2 : ℝ) / 1000)) := by ring
      linarith
    have hW_le : (10 * ((L / q + 1 + H3 : ℕ) : ℝ) ^ 3 * (((L / q + 1 : ℕ) : ℝ) / (H3 : ℝ) + 1 / η3)) ^ ((1 : ℝ) / 4) ≤
        7 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(5 : ℝ) / 10000) := by
      have h3 : ((L / q + 1 + H3 : ℕ) : ℝ) ^ 3 ≤ (3 * ((L : ℝ) / (q : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hLqH3_le 3
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 10))
        (by linarith : ((L / q + 1 : ℕ) : ℝ) / (H3 : ℝ) + 1 / η3 ≤ 5 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(2 : ℝ) / 1000))
        (by positivity) (by positivity)
      have hpow4 : (7 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(5 : ℝ) / 10000)) ^ (4 : ℕ) =
          2401 * ((L : ℝ) / (q : ℝ)) ^ 4 * (m : ℝ) ^ (-(2 : ℝ) / 1000) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 4, ← Real.rpow_mul hm_pos.le]; norm_num
      have hprod2 : 10 * (3 * ((L : ℝ) / (q : ℝ))) ^ 3 * (5 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(2 : ℝ) / 1000)) ≤
          (7 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(5 : ℝ) / 10000)) ^ (4 : ℕ) := by
        rw [hpow4]
        have h1' : 10 * (3 * ((L : ℝ) / (q : ℝ))) ^ 3 * (5 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(2 : ℝ) / 1000)) =
            1350 * (((L : ℝ) / (q : ℝ)) ^ 4 * (m : ℝ) ^ (-(2 : ℝ) / 1000)) := by ring
        have h2' : 2401 * ((L : ℝ) / (q : ℝ)) ^ 4 * (m : ℝ) ^ (-(2 : ℝ) / 1000) =
            2401 * (((L : ℝ) / (q : ℝ)) ^ 4 * (m : ℝ) ^ (-(2 : ℝ) / 1000)) := by ring
        have hnn : (0 : ℝ) ≤ ((L : ℝ) / (q : ℝ)) ^ 4 * (m : ℝ) ^ (-(2 : ℝ) / 1000) := by positivity
        linarith only [h1', h2', hnn]
      have hroot := Real.rpow_le_rpow (by positivity) (hprod.trans hprod2) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
      rw [← Real.rpow_natCast (7 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(5 : ℝ) / 10000)) 4,
        ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hroot
      exact hroot
    have hlogMF_nn : 0 ≤ Real.log (M_F : ℝ) := Real.log_nonneg (by exact_mod_cast hMF_b.2.2)
    have hlogMF : 5 + 2 * Real.log (M_F : ℝ) ≤ 7 * (m : ℝ) ^ ((1 : ℝ) / 100000) := by
      have hMF_le_m : (M_F : ℝ) ≤ (m : ℝ) := hMF_b.2.1.trans
        ((Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (12 : ℝ) / 10000 ≤ 1)).trans (by rw [Real.rpow_one]))
      have h1 : Real.log (M_F : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by exact_mod_cast hMF_b.2.2) hMF_le_m
      have h2 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 100000) := Real.one_le_rpow hm1 (by norm_num)
      linarith only [h1, h2, hlog_small]
    have hmul_q : 2 * (q : ℝ) * (5 + 2 * Real.log (M_F : ℝ)) *
        (7 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(5 : ℝ) / 10000)) ≤
        98 * (L : ℝ) * ((m : ℝ) ^ ((1 : ℝ) / 100000) * (m : ℝ) ^ (-(5 : ℝ) / 10000)) := by
      have h1 := mul_le_mul_of_nonneg_left hlogMF (by positivity : 0 ≤ 2 * (q : ℝ))
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 7 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(5 : ℝ) / 10000))
      have hrew : 2 * (q : ℝ) * (7 * (m : ℝ) ^ ((1 : ℝ) / 100000)) *
          (7 * ((L : ℝ) / (q : ℝ)) * (m : ℝ) ^ (-(5 : ℝ) / 10000)) =
          98 * (L : ℝ) * ((m : ℝ) ^ ((1 : ℝ) / 100000) * (m : ℝ) ^ (-(5 : ℝ) / 10000)) := by
        field_simp [hq_pos.ne']; ring
      linarith only [h2, hrew]
    have h3 := mul_le_mul_of_nonneg_left hW_le (mul_nonneg (by positivity : 0 ≤ 2 * (q : ℝ)) (by linarith only [hlogMF_nn] : 0 ≤ 5 + 2 * Real.log (M_F : ℝ)))
    have hfin : 4900 * ((m : ℝ) ^ ((1 : ℝ) / 100000) * (m : ℝ) ^ (-(5 : ℝ) / 10000)) ≤ (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
      rw [← Real.rpow_add hm_pos]
      exact rpow_absorb hm1 hm_big (c := 4900) (by norm_num) (by norm_num) (by norm_num)
    have hfinL := mul_le_mul_of_nonneg_left hfin hL_pos.le
    have h5a : 98 * (L : ℝ) * ((m : ℝ) ^ ((1 : ℝ) / 100000) * (m : ℝ) ^ (-(5 : ℝ) / 10000)) =
        98 * ((L : ℝ) * ((m : ℝ) ^ ((1 : ℝ) / 100000) * (m : ℝ) ^ (-(5 : ℝ) / 10000))) := by ring
    have h5b : (L : ℝ) * (4900 * ((m : ℝ) ^ ((1 : ℝ) / 100000) * (m : ℝ) ^ (-(5 : ℝ) / 10000))) =
        4900 * ((L : ℝ) * ((m : ℝ) ^ ((1 : ℝ) / 100000) * (m : ℝ) ^ (-(5 : ℝ) / 10000))) := by ring
    have h5c : (1 : ℝ) / 50 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) =
        (1 : ℝ) / 50 * ((L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000))) := by ring
    linarith only [h3, hmul_q, hfinL, h5a, h5b, h5c]
  refine hgb.trans ?_
  dsimp only [A] at hT1
  linarith only [hT1, hT2, hT3, hT4, hT5]


set_option maxHeartbeats 800000 in
theorem main_H1 : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  have hev_big : ∀ᶠ m : ℕ in atTop, (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000) :=
    eventually_const_le_rpow (by norm_num) (10 ^ 12 : ℝ)
  have hev_log : ∀ᶠ m : ℕ in atTop, Real.log (m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 100000) := by
    have h := OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1.eventually_log_pow_le_rpow 1
      (p := (1 : ℝ) / 100000) (by norm_num)
    filter_upwards [h] with m hm
    simpa only [pow_one] using hm
  filter_upwards [eventually_ge_atTop (100 : ℕ), hev_big, hev_log] with m hm100 hm_big hlog_small
  intro D hD_lo hD_hi a ha_lo ha_hi k hk_abs h hh_lo hh_hi
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_ge1 : 1 ≤ m := by omega
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) hD_lo
  have ha_lo_r : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤ (a : ℝ) := by
    have hfl := Nat.lt_floor_add_one (D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)))
    have ha' : ((⌊D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000))⌋₊ + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast ha_lo
    push_cast at ha'
    have h2 : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤
        D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) * ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)) =
          (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) := by
        rw [← mul_assoc, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1; norm_num
      linarith
    linarith
  have ha_hi_r : (a : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 12 / 1000000) := by
    have h1 : (a : ℝ) ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000) :=
      (by exact_mod_cast ha_hi : (a : ℝ) ≤ (⌊D / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hd := div_le_div_of_nonneg_right hD_hi (by positivity : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 5))
    have hmul := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 100000))
    have hrhs : (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000) =
        (m : ℝ) ^ ((1 : ℝ) / 10 + 12 / 1000000) := by
      rw [← Real.rpow_sub hm_pos, ← Real.rpow_add hm_pos]; congr 1; norm_num
    linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) ha_lo_r
  have ha_ge1 : 1 ≤ a := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) := (Real.one_le_rpow hm1 (by norm_num)).trans ha_lo_r
    exact_mod_cast h1
  have hh_hi_r : (h : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 20000) :=
    (by exact_mod_cast hh_hi : (h : ℝ) ≤ (⌊(m : ℝ) ^ ((3 : ℝ) / 20000)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_lo
  have hk_hi_r : |(k : ℝ)| ≤ (m : ℝ) ^ ((3 : ℝ) / 100000) := by
    have h1 : |(k : ℝ)| ≤ (⌊(m : ℝ) ^ ((3 : ℝ) / 100000)⌋₊ : ℝ) := by exact_mod_cast hk_abs
    exact h1.trans (Nat.floor_le (by positivity))
  set R0_val : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)
  set RmaxR : ℝ := 2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)
  have hRmaxR_eq : RmaxR = 2 * R0_val := by dsimp only [RmaxR, R0_val]; ring
  set Rmin : ℕ := ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ))⌋₊
  set Rmax : ℕ := ⌈2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)⌉₊
  set L : ℕ := ⌊(m : ℝ) ^ ((23 : ℝ) / 1000)⌋₊
  set N_grid : ℕ := (Rmax + 1 - Rmin) / L
  have hR0_lo : (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) ≤ R0_val := by
    dsimp only [R0_val]
    have ha3 : (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) ≤ (a : ℝ) ^ (3 : ℕ) := by
      have h0 := pow_le_pow_left₀ (by positivity) ha_lo_r 3
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 3, ← Real.rpow_mul hm_pos.le] at h0
      exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h0
    have hD4 : D ^ (4 : ℕ) ≤ (m : ℝ) ^ ((12 : ℝ) / 10 + 8 / 1000000) := by
      have h0 := pow_le_pow_left₀ hD_pos.le hD_hi 4
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 4, ← Real.rpow_mul hm_pos.le] at h0
      exact h0.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have hnum : (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) := by
      have h0 := mul_le_mul_of_nonneg_left ha3 hm_pos.le
      have h2' : (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) = (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) := by
        rw [show (13 : ℝ) / 10 - 36 / 1000000 = 1 + ((3 : ℝ) / 10 - 36 / 1000000) by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
      linarith
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hD4
    rw [← Real.rpow_sub hm_pos] at hdiv
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans hdiv
  have hR0_big : (10 ^ 12 : ℝ) ≤ R0_val := (rpow_ge_10e12 hm1 hm_big (by norm_num)).trans hR0_lo
  have hRmin_lo : R0_val / 18 ≤ (Rmin : ℝ) := by
    have heq : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ)) = R0_val / 17 := by dsimp only [R0_val]; ring
    have h1 := Nat.lt_floor_add_one (R0_val / 17)
    dsimp only [Rmin]; rw [heq]; linarith
  have hRmin_hi : (Rmin : ℝ) ≤ R0_val / 17 := by
    have heq : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ)) = R0_val / 17 := by dsimp only [R0_val]; ring
    dsimp only [Rmin]; rw [heq]; exact Nat.floor_le (by positivity)
  have hRmax_lo : 2 * R0_val ≤ (Rmax : ℝ) := by rw [← hRmaxR_eq]; exact Nat.le_ceil RmaxR
  have hRmin_le_Rmax : Rmin ≤ Rmax := by exact_mod_cast (show (Rmin : ℝ) ≤ (Rmax : ℝ) by linarith)
  have hRmin_pos : (0 : ℝ) < (Rmin : ℝ) := by linarith
  have hRmax_pos : (0 : ℝ) < (Rmax : ℝ) := by linarith
  have hRmin_pow : (m : ℝ) ^ ((999 : ℝ) / 10000) ≤ (Rmin : ℝ) := by
    have h1 := rpow_absorb hm1 hm_big (c := 18) (p := (999 : ℝ) / 10000) (q := (1 : ℝ) / 10 - 44 / 1000000)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hA_hi : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((3251 : ℝ) / 10000) := by
    have ha3 : (a : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 36 / 1000000) := by
      have h1 := pow_le_pow_left₀ ha_pos.le ha_hi_r 3
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 3, ← Real.rpow_mul hm_pos.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have hma : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) ^ ((13 : ℝ) / 10 + 36 / 1000000) := by
      have h1 := mul_le_mul_of_nonneg_left ha3 hm_pos.le
      have h2 : (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10 + 36 / 1000000) = (m : ℝ) ^ ((13 : ℝ) / 10 + 36 / 1000000) := by
        conv_rhs => rw [show (13 : ℝ) / 10 + 36 / 1000000 = 1 + ((3 : ℝ) / 10 + 36 / 1000000) by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
      linarith
    have h1 := Real.rpow_le_rpow (by positivity) hma (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    rw [← Real.rpow_mul hm_pos.le] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hB_hi : 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) ≤ (m : ℝ) ^ ((1251 : ℝ) / 10000) := by
    have h1 : (a : ℝ) ^ (-(5 : ℝ) / 4) ≤ ((m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000)) ^ (-(5 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) ha_lo_r (by norm_num)
    rw [← Real.rpow_mul hm_pos.le] at h1
    have h2 : 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) ≤
        2 * ((m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ (((1 : ℝ) / 10 - 12 / 1000000) * (-(5 : ℝ) / 4))) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 4)); linarith
    rw [← Real.rpow_add hm_pos] at h2
    have h3 := rpow_absorb hm1 hm_big (c := 2) (p := (1 : ℝ) / 4 + ((1 : ℝ) / 10 - 12 / 1000000) * (-(5 : ℝ) / 4))
      (q := (1251 : ℝ) / 10000) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have ha2_div_Rmin2 : (a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000) := by
    have ha2 : (a : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((2 : ℝ) / 10 + 24 / 1000000) := by
      have h1 := pow_le_pow_left₀ ha_pos.le ha_hi_r 2
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have hr2 : (m : ℝ) ^ ((1998 : ℝ) / 10000) ≤ (Rmin : ℝ) ^ (2 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hRmin_pow 2
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at h1
      exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h1
    have hdiv := div_le_div₀ (by positivity) ha2 (by positivity) hr2
    rw [← Real.rpow_sub hm_pos] at hdiv
    exact hdiv.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hfloor_half : ∀ {x : ℝ}, 2 ≤ x → x / 2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x ∧ 1 ≤ ⌊x⌋₊ := by
    intro x hx
    have h1 := Nat.lt_floor_add_one x; have h2 := Nat.floor_le (by linarith : 0 ≤ x)
    exact ⟨by linarith, h2, by exact_mod_cast (show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) by linarith)⟩
  have hL_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 23 / 1000)))
  have hQ_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 15 / 1000)))
  have hQ0_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 12 / 1000)))
  have hMF_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 12 / 10000)))
  have hMET_b := hfloor_half (show (2 : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 10000) / 12 by
    have := rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 4 / 10000); linarith)
  have hH2_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 2 / 1000)))
  have hα1_eq : ∀ r : ℝ, 0 < r → alpha1Fn a h r = -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * r ^ (2 : ℕ))) := by
    intro r hr; dsimp only [alpha1Fn]
    rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]; ring
  have hα1_mono : ∀ x y, (Rmin : ℝ) ≤ y → y ≤ x → x ≤ (Rmax : ℝ) →
      ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ))) * (x - y) ≤ alpha1Fn a h x - alpha1Fn a h y := by
    refine rpow_sub_rpow_ge hRmin_pos fun x hx => ?_
    have hx_pos : 0 < x := lt_of_lt_of_le hRmin_pos hx.1
    have hrew : -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / 6) * (-(2 : ℝ) * x ^ (-(2 : ℝ) - 1)) =
        (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * x ^ (3 : ℕ)) := by
      rw [show -(2 : ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]; ring
    rw [hrew]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hx3 : x ^ (3 : ℕ) ≤ (Rmax : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hx_pos.le hx.2 3
    linarith
  dsimp only
  intro i hi hnb1 hnb2 hnb3
  change i < N_grid at hi
  have hr0_in : (Rmin : ℝ) ≤ ((Rmin + i * L : ℕ) : ℝ) ∧ ((Rmin + i * L : ℕ) : ℝ) ≤ (Rmax : ℝ) := by
    have hNL : N_grid * L ≤ Rmax + 1 - Rmin := Nat.div_mul_le_self _ _
    have hmul : (i + 1) * L ≤ N_grid * L := Nat.mul_le_mul_right L (by omega)
    have hL1 : 1 ≤ L := hL_b.2.2
    have hmul' : i * L + L ≤ N_grid * L := by simpa [add_mul, one_mul] using hmul
    exact ⟨by exact_mod_cast (by omega : Rmin ≤ Rmin + i * L), by exact_mod_cast (by omega : Rmin + i * L ≤ Rmax)⟩
  exact good_block_final_bound hm_ge1 ha_ge1 hh_lo hm1 hm_big hlog_small hh_hi_r hk_hi_r
    hRmin_pos hRmin_pow hr0_in hA_hi hB_hi ha2_div_Rmin2 hL_b hQ_b hQ0_b hMF_b hMET_b hH2_b
    hα1_eq hα1_mono hnb1 hnb2 hnb3

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1.main_H1
