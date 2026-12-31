import OMAStatements.S_mo_395618_c2
import Mathlib

-- Problem: Chebyshev equioscillation for odd and endpoint-interpolating polynomials
-- Upstream: open-math-agents statements/mo-395618-c2.lean (declaration OMA.S_mo_395618_c2.main)
-- Credit: @derek1403

namespace OMA.P_mo_395618_c2

open OMA.S_mo_395618_c2 Polynomial Set Finset

private abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1

private lemma I01_nonempty : I01.Nonempty := ⟨0, left_mem_Icc.mpr (by norm_num)⟩

private lemma uniformError_nonneg {f : ℝ → ℝ} {p : Polynomial ℝ}
    (hf : ContinuousOn f I01) : 0 ≤ uniformError f p := by
  unfold uniformError
  have hcont : ContinuousOn (fun x : ℝ => |f x - p.eval x|) I01 :=
    (hf.sub p.continuous.continuousOn).abs
  have hbdd : BddAbove ((fun x : ℝ => |f x - p.eval x|) '' I01) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hmem : |f 0 - p.eval 0| ∈ (fun x : ℝ => |f x - p.eval x|) '' I01 :=
    ⟨0, left_mem_Icc.mpr (by norm_num), rfl⟩
  exact (abs_nonneg _).trans (le_csSup hbdd hmem)

private lemma abs_sub_eval_le_uniformError {f : ℝ → ℝ} {p : Polynomial ℝ}
    (hf : ContinuousOn f I01) {x : ℝ} (hx : x ∈ I01) :
    |f x - p.eval x| ≤ uniformError f p := by
  unfold uniformError
  have hcont : ContinuousOn (fun x : ℝ => |f x - p.eval x|) I01 :=
    (hf.sub p.continuous.continuousOn).abs
  have hbdd : BddAbove ((fun x : ℝ => |f x - p.eval x|) '' I01) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

private lemma uniformError_le_of_forall {f : ℝ → ℝ} {p : Polynomial ℝ} {c : ℝ}
    (h : ∀ x ∈ I01, |f x - p.eval x| ≤ c) : uniformError f p ≤ c := by
  unfold uniformError
  apply csSup_le (I01_nonempty.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

private lemma exists_eq_uniformError {f : ℝ → ℝ} {p : Polynomial ℝ}
    (hf : ContinuousOn f I01) :
    ∃ x ∈ I01, |f x - p.eval x| = uniformError f p := by
  have hcont : ContinuousOn (fun x : ℝ => |f x - p.eval x|) I01 :=
    (hf.sub p.continuous.continuousOn).abs
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn I01_nonempty hcont
  refine ⟨x, hx, ?_⟩
  apply le_antisymm
  · exact abs_sub_eval_le_uniformError hf hx
  · exact uniformError_le_of_forall fun y hy => hmax hy

private lemma uniformError_sub_add (f : ℝ → ℝ) (p₀ p : Polynomial ℝ) :
    uniformError (fun x => f x - p₀.eval x) p = uniformError f (p₀ + p) := by
  unfold uniformError
  congr 1
  ext y
  simp [Polynomial.eval_add, sub_sub]

private lemma equiosc_sub_add (k : ℕ) (S : Set ℝ) (f : ℝ → ℝ) (p₀ p : Polynomial ℝ) :
    Equioscillates k S (fun x => f x - p₀.eval x) p ↔ Equioscillates k S f (p₀ + p) := by
  unfold Equioscillates
  simp [uniformError_sub_add, Polynomial.eval_add, sub_sub]

private lemma abs_eval_le_norm (p : Polynomial ℝ) :
    ∀ x ∈ I01, |p.eval x| ≤ uniformError (fun _ => 0) p := by
  intro x hx
  have h := abs_sub_eval_le_uniformError (f := fun _ => (0 : ℝ)) (p := p) continuousOn_const hx
  simpa [zero_sub, abs_neg] using h

private lemma norm_sub_le (p q : Polynomial ℝ) :
    ∀ x ∈ I01, |p.eval x - q.eval x| ≤ uniformError (fun _ => 0) (p - q) := by
  intro x hx
  have h := abs_eval_le_norm (p - q) x hx
  simpa [Polynomial.eval_sub] using h

private lemma poly_eq_zero_of_norm_zero {p : Polynomial ℝ}
    (h : uniformError (fun _ => 0) p = 0) : p = 0 := by
  have hzero : ∀ x ∈ I01, p.eval x = 0 := by
    intro x hx
    have hle := abs_eval_le_norm p x hx
    rw [h] at hle
    exact abs_nonpos_iff.mp hle
  by_contra hne
  have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)
  have hsub : I01 ⊆ (p.roots.toFinset : Set ℝ) := by
    intro x hx
    simp [Polynomial.mem_roots hne, hzero x hx]
  exact hinf (p.roots.toFinset.finite_toSet.subset hsub)

private lemma norm_pos_of_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) :
    0 < uniformError (fun _ => 0) p := by
  have hnn := uniformError_nonneg (f := fun _ => (0 : ℝ)) (p := p) continuousOn_const
  exact lt_of_le_of_ne hnn fun h => hp (poly_eq_zero_of_norm_zero h.symm)

private lemma norm_smul_poly (c : ℝ) (p : Polynomial ℝ) :
    uniformError (fun _ => 0) (Polynomial.C c * p) = |c| * uniformError (fun _ => 0) p := by
  apply le_antisymm
  · apply uniformError_le_of_forall
    intro x hx
    simp only [zero_sub, abs_neg, Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_eval_le_norm p x hx) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, uniformError_nonneg (f := fun _ => (0 : ℝ)) continuousOn_const]
    · have hcp : 0 < |c| := abs_pos.mpr hc
      rw [mul_comm, ← le_div_iff₀ hcp]
      apply uniformError_le_of_forall
      intro x hx
      have h := abs_eval_le_norm (Polynomial.C c * p) x hx
      simp only [Polynomial.eval_mul, Polynomial.eval_C, abs_mul] at h
      simp only [zero_sub, abs_neg]
      rw [le_div_iff₀ hcp]
      linarith

private lemma abs_uniformError_sub_le (g : ℝ → ℝ) (p q : Polynomial ℝ)
    (hg : ContinuousOn g I01) :
    |uniformError g p - uniformError g q| ≤ uniformError (fun _ => 0) (p - q) := by
  have hstep : ∀ a b : Polynomial ℝ,
      uniformError g a ≤ uniformError g b + uniformError (fun _ => 0) (a - b) := by
    intro a b
    apply uniformError_le_of_forall
    intro x hx
    have h1 := abs_sub_eval_le_uniformError (p := b) hg hx
    have h2 := norm_sub_le a b x hx
    have htri : |g x - a.eval x| ≤ |g x - b.eval x| + |a.eval x - b.eval x| := by
      calc |g x - a.eval x| = |(g x - b.eval x) - (a.eval x - b.eval x)| := by ring_nf
        _ ≤ |g x - b.eval x| + |a.eval x - b.eval x| := abs_sub _ _
    linarith
  have hsym : uniformError (fun _ => 0) (q - p) = uniformError (fun _ => 0) (p - q) := by
    unfold uniformError
    congr 1; ext y; simp only [zero_sub, abs_neg, Polynomial.eval_sub, abs_sub_comm]
  rw [abs_le]
  constructor
  · have := hstep q p; rw [hsym] at this; linarith
  · linarith [hstep p q]

private lemma norm_sum_le_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    uniformError (fun _ => 0) (∑ i ∈ s, f i) ≤ ∑ i ∈ s, uniformError (fun _ => 0) (f i) := by
  apply uniformError_le_of_forall
  intro x hx
  simp only [zero_sub, abs_neg, Polynomial.eval_finsetSum]
  calc |∑ i ∈ s, (f i).eval x| ≤ ∑ i ∈ s, |(f i).eval x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, uniformError (fun _ => 0) (f i) :=
      Finset.sum_le_sum fun i _ => abs_eval_le_norm (f i) x hx

private lemma eq_of_abs_le_and_avg_eq {a b E : ℝ} (ha : |a| ≤ E) (hb : |b| ≤ E)
    (havg : |(a + b) / 2| = E) : a = b := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  rcases eq_or_eq_neg_of_abs_eq havg with h | h <;> linarith

private lemma sq_sign_mul {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ) :
    (s * (-1 : ℝ) ^ k) ^ 2 = 1 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [mul_pow, hs2, h1, one_mul]

private lemma abs_sign_mul {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ) :
    |s * (-1 : ℝ) ^ k| = 1 := by
  rcases hs with rfl | rfl <;> simp

/-! ### Abstract Haar subspace engine on `Icc 0 1` -/

private structure HaarData where
  S : Set ℝ
  hS_sub : S ⊆ I01
  hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ S
  V : Submodule ℝ (Polynomial ℝ)
  m : ℕ
  hm_pos : 0 < m
  basis : Fin m → Polynomial ℝ
  hspan : ∀ q : Polynomial ℝ, q ∈ V ↔ ∃ c : Fin m → ℝ, q = ∑ i : Fin m, Polynomial.C (c i) * basis i
  hlinindep : ∀ c : Fin m → ℝ, (∑ i : Fin m, Polynomial.C (c i) * basis i) = 0 → c = 0
  vanish_outside : ∀ q ∈ V, ∀ x ∈ I01, x ∉ S → q.eval x = 0
  roots_bound : ∀ q ∈ V, q ≠ 0 → ∀ x : Fin m → ℝ, StrictMono x → (∀ i, x i ∈ S) →
    ∃ i, q.eval (x i) ≠ 0
  exists_sign_poly : ∀ r : ℕ, r < m → ∀ z : Fin r → ℝ, StrictMono z → (∀ i, z i ∈ S) →
    ∃ q ∈ V, (∀ i, q.eval (z i) = 0) ∧
      ∀ (j : Fin (r + 1)) (x : ℝ), x ∈ S →
        (∀ i : Fin r, if i.val < j.val then z i < x else x < z i) →
        0 < (-1 : ℝ) ^ (r - j.val) * q.eval x

private def HaarBest (H : HaarData) (g : ℝ → ℝ) (p : Polynomial ℝ) : Prop :=
  p ∈ H.V ∧ ∀ q ∈ H.V, uniformError g p ≤ uniformError g q

private noncomputable def HaarData.mkPoly (H : HaarData) (c : Fin H.m → ℝ) : Polynomial ℝ :=
  ∑ i : Fin H.m, Polynomial.C (c i) * H.basis i

private lemma HaarData.mkPoly_mem (H : HaarData) (c : Fin H.m → ℝ) : H.mkPoly c ∈ H.V :=
  (H.hspan _).mpr ⟨c, rfl⟩

private lemma HaarData.mkPoly_sub (H : HaarData) (c d : Fin H.m → ℝ) :
    H.mkPoly c - H.mkPoly d = H.mkPoly (c - d) := by
  simp only [HaarData.mkPoly, ← Finset.sum_sub_distrib, Pi.sub_apply, map_sub, sub_mul]

private lemma HaarData.mkPoly_continuous (H : HaarData) (g : ℝ → ℝ) (hg : ContinuousOn g I01) :
    Continuous (fun c : Fin H.m → ℝ => uniformError g (H.mkPoly c)) := by
  let B : ℝ := ∑ i : Fin H.m, uniformError (fun _ => 0) (H.basis i)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ =>
    uniformError_nonneg (f := fun _ => (0 : ℝ)) continuousOn_const
  refine Metric.continuous_iff.mpr fun c ε hε => ?_
  refine ⟨ε / (B + 1), by positivity, fun d hd => ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_uniformError_sub_le g (H.mkPoly d) (H.mkPoly c) hg
  have h2 : uniformError (fun _ => 0) (H.mkPoly d - H.mkPoly c) ≤ B * dist d c := by
    rw [H.mkPoly_sub]
    calc uniformError (fun _ => 0) (H.mkPoly (d - c))
        ≤ ∑ i : Fin H.m, uniformError (fun _ => 0) (Polynomial.C (d i - c i) * H.basis i) :=
          norm_sum_le_sum Finset.univ _
      _ = ∑ i : Fin H.m, |d i - c i| * uniformError (fun _ => 0) (H.basis i) :=
          Finset.sum_congr rfl fun i _ => norm_smul_poly _ _
      _ ≤ ∑ i : Fin H.m, dist d c * uniformError (fun _ => 0) (H.basis i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          apply mul_le_mul_of_nonneg_right _
            (uniformError_nonneg (f := fun _ => (0 : ℝ)) continuousOn_const)
          calc |d i - c i| = dist (d i) (c i) := (Real.dist_eq _ _).symm
            _ ≤ dist d c := dist_le_pi_dist d c i
      _ = dist d c * B := by rw [← Finset.mul_sum]
      _ = B * dist d c := mul_comm _ _
  have h3 : B * dist d c < ε := by
    have hlt : dist d c < ε / (B + 1) := hd
    have hpos : 0 < B + 1 := by linarith
    have : (B + 1) * dist d c < ε := by rwa [lt_div_iff₀' hpos] at hlt
    nlinarith [dist_nonneg (x := d) (y := c)]
  linarith

private lemma haar_exists_best (H : HaarData) {g : ℝ → ℝ} (hg : ContinuousOn g I01) :
    ∃ p, HaarBest H g p := by
  have hcont_norm : Continuous (fun c : Fin H.m → ℝ => uniformError (fun _ => 0) (H.mkPoly c)) :=
    H.mkPoly_continuous (fun _ => 0) continuousOn_const
  have hsphere_comp : IsCompact (Metric.sphere (0 : Fin H.m → ℝ) 1) :=
    isCompact_sphere (0 : Fin H.m → ℝ) 1
  have hsphere_ne : (Metric.sphere (0 : Fin H.m → ℝ) 1).Nonempty := by
    refine ⟨fun _ => (1 : ℝ), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have hne : (Finset.univ : Finset (Fin H.m)).Nonempty := ⟨⟨0, H.hm_pos⟩, Finset.mem_univ _⟩
    rw [Pi.norm_def]
    simp only [nnnorm_one]
    rw [Finset.sup_const hne]
    norm_num
  obtain ⟨u, hu_mem, hu_min⟩ := hsphere_comp.exists_isMinOn hsphere_ne hcont_norm.continuousOn
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, Metric.mem_sphere, dist_self] at hu_mem
    norm_num at hu_mem
  have hpu_ne : H.mkPoly u ≠ 0 := fun h0 => hu_ne (H.hlinindep u h0)
  set α : ℝ := uniformError (fun _ => 0) (H.mkPoly u)
  have hα_pos : 0 < α := norm_pos_of_ne_zero hpu_ne
  have hcoerc : ∀ c : Fin H.m → ℝ, α * ‖c‖ ≤ uniformError (fun _ => 0) (H.mkPoly c) := by
    intro c
    by_cases hc : c = 0
    · simp [hc, HaarData.mkPoly, uniformError_nonneg (f := fun _ => (0 : ℝ)) continuousOn_const]
    · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      let v : Fin H.m → ℝ := (‖c‖⁻¹) • c
      have hv_mem : v ∈ Metric.sphere (0 : Fin H.m → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        simp [v, norm_smul, hcn.ne']
      have hα_le : α ≤ uniformError (fun _ => 0) (H.mkPoly v) := hu_min hv_mem
      have hscale : H.mkPoly c = Polynomial.C ‖c‖ * H.mkPoly v := by
        simp only [HaarData.mkPoly, v, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_mul, ← mul_assoc]
        congr 1
        rw [← map_mul, mul_inv_cancel₀ hcn.ne', map_one, one_mul]
      rw [hscale, norm_smul_poly, abs_of_pos hcn]
      nlinarith
  let E0 : ℝ := uniformError g 0
  let R : ℝ := 2 * E0 / α
  have hE0_nn : 0 ≤ E0 := uniformError_nonneg hg
  have hR_nn : 0 ≤ R := by positivity
  let ball : Set (Fin H.m → ℝ) := Metric.closedBall 0 R
  have hball_comp : IsCompact ball := isCompact_closedBall 0 R
  have hball_ne : ball.Nonempty := ⟨0, Metric.mem_closedBall_self hR_nn⟩
  have hcont_g := H.mkPoly_continuous g hg
  obtain ⟨c0, _, hc0_min⟩ := hball_comp.exists_isMinOn hball_ne hcont_g.continuousOn
  refine ⟨H.mkPoly c0, H.mkPoly_mem c0, ?_⟩
  intro q hq
  obtain ⟨c, rfl⟩ := (H.hspan q).mp hq
  by_cases hc : c ∈ ball
  · exact hc0_min hc
  · have hnorm_gt : R < ‖c‖ := by
      simpa [ball, Metric.mem_closedBall, dist_zero_right] using hc
    have hbig : 2 * E0 < uniformError (fun _ => 0) (H.mkPoly c) := by
      have := hcoerc c
      have h1 : 2 * E0 < α * ‖c‖ := by
        have := (div_lt_iff₀ hα_pos).mp hnorm_gt
        linarith
      linarith
    obtain ⟨x, hx, hx_eq⟩ := exists_eq_uniformError
      (f := fun _ => (0 : ℝ)) (p := H.mkPoly c) continuousOn_const
    simp only [zero_sub, abs_neg] at hx_eq
    have hgx : |g x| ≤ E0 := by
      have := abs_sub_eval_le_uniformError (p := (0 : Polynomial ℝ)) hg hx
      simpa using this
    have herr : |g x - (H.mkPoly c).eval x| ≤ uniformError g (H.mkPoly c) :=
      abs_sub_eval_le_uniformError hg hx
    have hreverse : |(H.mkPoly c).eval x| - |g x| ≤ |g x - (H.mkPoly c).eval x| := by
      have := abs_sub_abs_le_abs_sub ((H.mkPoly c).eval x) (g x)
      rw [abs_sub_comm] at this
      exact this
    have hc0_le : uniformError g (H.mkPoly c0) ≤ E0 := by
      have h0mem : (0 : Fin H.m → ℝ) ∈ ball := Metric.mem_closedBall_self hR_nn
      have h0poly : H.mkPoly 0 = 0 := by simp [HaarData.mkPoly]
      calc uniformError g (H.mkPoly c0) ≤ uniformError g (H.mkPoly 0) := hc0_min h0mem
        _ = E0 := by rw [h0poly]
    change uniformError g (H.mkPoly c0) ≤ uniformError g (H.mkPoly c)
    linarith

private lemma haar_best_of_equiosc (H : HaarData) {g : ℝ → ℝ} {p : Polynomial ℝ}
    (hg : ContinuousOn g I01) (hp : p ∈ H.V)
    (heq : Equioscillates (H.m + 1) H.S g p) : HaarBest H g p := by
  refine ⟨hp, fun p' hp' => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨s, x, hs, hmono, hxS, hval⟩ := heq
  let q : Polynomial ℝ := p' - p
  have hqV : q ∈ H.V := H.V.sub_mem hp' hp
  have hstrict : ∀ i : Fin (H.m + 1), 0 < s * (-1 : ℝ) ^ i.val * q.eval (x i) := by
    intro i
    have hab := abs_sub_eval_le_uniformError (p := p') hg (H.hS_sub (hxS i))
    have hsi := abs_sign_mul hs i.val
    have hbound : s * (-1 : ℝ) ^ i.val * (g (x i) - p'.eval (x i)) < uniformError g p := by
      calc s * (-1 : ℝ) ^ i.val * (g (x i) - p'.eval (x i))
          ≤ |s * (-1 : ℝ) ^ i.val * (g (x i) - p'.eval (x i))| := le_abs_self _
        _ = |g (x i) - p'.eval (x i)| := by rw [abs_mul, hsi, one_mul]
        _ ≤ uniformError g p' := hab
        _ < uniformError g p := hlt
    have hdiff : s * (-1 : ℝ) ^ i.val * q.eval (x i) =
        s * (-1 : ℝ) ^ i.val * (g (x i) - p.eval (x i)) -
        s * (-1 : ℝ) ^ i.val * (g (x i) - p'.eval (x i)) := by
      simp only [q, Polynomial.eval_sub]; ring
    rw [hdiff, hval i]
    linarith
  have hqne : q ≠ 0 := by
    intro h0
    have h0' := hstrict ⟨0, Nat.succ_pos H.m⟩
    simp [h0] at h0'
  have hroot : ∀ i : Fin H.m, ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), q.eval y = 0 := by
    intro i
    have hlt_x : x i.castSucc < x i.succ := hmono Fin.castSucc_lt_succ
    have h1 := hstrict i.castSucc
    have h2 := hstrict i.succ
    have hs1 : s * (-1 : ℝ) ^ i.val * q.eval (x i.castSucc) > 0 := h1
    have hs2 : -(s * (-1 : ℝ) ^ i.val) * q.eval (x i.succ) > 0 := by
      convert h2 using 1; simp [Fin.val_succ, pow_succ]
    have hneg : q.eval (x i.castSucc) * q.eval (x i.succ) < 0 := by
      have hpos := sq_sign_mul hs i.val
      have hmul := mul_pos hs1 hs2
      nlinarith
    have hcont : ContinuousOn (fun t => q.eval t) (Set.Icc (x i.castSucc) (x i.succ)) :=
      q.continuous.continuousOn
    rcases mul_neg_iff.mp hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hlt_x.le hcont ⟨hb.le, ha.le⟩
      refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, hy0⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hlt_x.le hcont ⟨ha.le, hb.le⟩
      refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, hy0⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
  choose y hy_mem hy_zero using hroot
  have hy_mono : StrictMono y := by
    intro i j hij
    have h1 : y i < x i.succ := (hy_mem i).2
    have h2 : x i.succ ≤ x j.castSucc := hmono.monotone (by show i.val + 1 ≤ j.val; omega)
    have h3 : x j.castSucc < y j := (hy_mem j).1
    linarith
  have hy_S : ∀ i : Fin H.m, y i ∈ H.S := by
    intro i
    apply H.hIoo_sub
    have h1 := H.hS_sub (hxS i.castSucc)
    have h2 := H.hS_sub (hxS i.succ)
    exact ⟨lt_of_le_of_lt h1.1 (hy_mem i).1, lt_of_lt_of_le (hy_mem i).2 h2.2⟩
  obtain ⟨i, hi⟩ := H.roots_bound q hqV hqne y hy_mono hy_S
  exact hi (hy_zero i)

/-! ### Greedy alternating chain lemma for necessity -/

private lemma haar_equiosc_of_best (H : HaarData) {g : ℝ → ℝ} {p : Polynomial ℝ}
    (hg : ContinuousOn g I01) (hg_zero : ∀ x ∈ I01, x ∉ H.S → g x = 0)
    (hbest : HaarBest H g p) :
    Equioscillates (H.m + 1) H.S g p := by
  let e : ℝ → ℝ := fun x => g x - p.eval x
  have he_cont : ContinuousOn e I01 := hg.sub p.continuous.continuousOn
  set E : ℝ := uniformError g p
  have hE_nn : 0 ≤ E := uniformError_nonneg hg
  by_cases hE0 : E = 0
  · refine ⟨1, fun i : Fin (H.m + 1) => (i.val + 1 : ℝ) / (H.m + 2 : ℝ), Or.inl rfl, ?_, ?_, ?_⟩
    · intro i j hij
      apply div_lt_div_of_pos_right _ (by positivity)
      exact_mod_cast Nat.add_lt_add_right hij 1
    · intro i
      apply H.hIoo_sub
      constructor
      · positivity
      · rw [div_lt_one (by positivity : (0 : ℝ) < H.m + 2)]
        exact_mod_cast show i.val + 1 < H.m + 2 by omega
    · intro i
      have hiI : (i.val + 1 : ℝ) / (H.m + 2 : ℝ) ∈ I01 := by
        constructor
        · positivity
        · rw [div_le_one (by positivity : (0 : ℝ) < H.m + 2)]
          exact_mod_cast show i.val + 1 ≤ H.m + 2 by omega
      have hle : |e ((i.val + 1 : ℝ) / (H.m + 2 : ℝ))| ≤ E :=
        abs_sub_eval_le_uniformError hg hiI
      rw [hE0] at hle
      have hez : e ((i.val + 1 : ℝ) / (H.m + 2 : ℝ)) = 0 := abs_nonpos_iff.mp hle
      show 1 * (-1 : ℝ) ^ i.val * e _ = E
      rw [hez, hE0]; ring
  have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
  have he_bound : ∀ x ∈ I01, |e x| ≤ E := fun x hx => abs_sub_eval_le_uniformError hg hx
  let A : Set ℝ := {x ∈ I01 | |e x| = E}
  have hA_sub_I : A ⊆ I01 := fun _ hx => hx.1
  have hA_sub_S : A ⊆ H.S := by
    intro x ⟨hxI, hxE⟩
    by_contra hxS
    have h1 : g x = 0 := hg_zero x hxI hxS
    have h2 : p.eval x = 0 := H.vanish_outside p hbest.1 x hxI hxS
    simp [e, h1, h2] at hxE
    linarith
  have hA_comp : IsCompact A :=
    isCompact_Icc.of_isClosed_subset
      (he_cont.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      (fun _ hx => hx.1)
  have hA_ne : A.Nonempty := by
    obtain ⟨x, hxI, hxE⟩ := exists_eq_uniformError (p := p) hg
    exact ⟨x, hxI, hxE⟩
  -- Uniform continuity gives separation δ > 0 between opposite-sign extreme points
  have huc : UniformContinuousOn e I01 := isCompact_Icc.uniformContinuousOn_of_continuous he_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc E hE_pos
  have hsep : ∀ x ∈ A, ∀ y ∈ A, e x * e y < 0 → δ ≤ |x - y| := by
    intro x hx y hy hneg
    by_contra hlt
    push Not at hlt
    have hd : dist x y < δ := by rwa [Real.dist_eq]
    have hdiff : |e x - e y| < E := by
      simpa [Real.dist_eq] using hδ x hx.1 y hy.1 hd
    rcases mul_neg_iff.mp hneg with ⟨hxp, hyn⟩ | ⟨hxn, hyp⟩
    · have ex : e x = E := by have := hx.2; rwa [abs_of_pos hxp] at this
      have ey : e y = -E := by have := hy.2; rwa [abs_of_neg hyn, neg_eq_iff_eq_neg] at this
      rw [ex, ey] at hdiff
      have : |E - -E| = 2 * E := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
      linarith
    · have ex : e x = -E := by have := hx.2; rwa [abs_of_neg hxn, neg_eq_iff_eq_neg] at this
      have ey : e y = E := by have := hy.2; rwa [abs_of_pos hyp] at this
      rw [ex, ey] at hdiff
      have : |-E - E| = 2 * E := by
        have h1 : -E - E = -(2 * E) := by ring
        rw [h1, abs_neg, abs_of_pos (by linarith)]
      linarith
  -- Assume for contradiction that no alternating chain of length m + 1 exists in A
  by_contra hno_eq
  -- Helper: any alternating chain t : Fin k → ℝ in A has t (k-1) - t 0 ≥ (k-1)*δ, so k ≤ Nat.floor (1/δ) + 1
  -- We take a greedy sequence starting at sInf A with minimal opposite-sign next points.
  -- Build a recursive list of greedy points directly using classical choice!
  let a0 : ℝ := sInf A
  have ha0_mem : a0 ∈ A := hA_comp.isClosed.csInf_mem hA_ne hA_comp.bddBelow
  let s0 : ℝ := if 0 ≤ e a0 then 1 else -1
  have hs0 : s0 = 1 ∨ s0 = -1 := by by_cases h : 0 ≤ e a0 <;> simp [s0, h]
  have ha0_val : s0 * e a0 = E := by
    by_cases h : 0 ≤ e a0
    · have h1 := ha0_mem.2; rw [abs_of_nonneg h] at h1
      rw [show s0 = 1 by simp [s0, h], one_mul, h1]
    · push Not at h
      have h1 := ha0_mem.2; rw [abs_of_neg h] at h1
      simp only [s0, not_le.mpr h, ite_false]; linarith
  -- Define predicate for a valid greedy alternating sequence of length k starting at a0
  have hno_full : ∀ (s : ℝ) (x : Fin (H.m + 1) → ℝ),
      (s = 1 ∨ s = -1) → StrictMono x → (∀ i, x i ∈ A) →
      (∀ i, s * (-1 : ℝ) ^ i.val * e (x i) = E) → False := by
    intro s x hs hmono hxA hval
    exact hno_eq ⟨s, x, hs, hmono, fun i => hA_sub_S (hxA i), hval⟩
  -- Define next opposite extreme point set
  let opp (j : ℕ) (t : ℝ) : Set ℝ :=
    {x ∈ A | t < x ∧ s0 * (-1 : ℝ) ^ (j + 1) * e x = E}
  -- Build maximal greedy sequence by strong induction on remaining budget ⌊1/δ⌋ + 1
  have hgreedy :
      ∃ (k : ℕ) (hk : 1 ≤ k) (ts : Fin k → ℝ),
        k ≤ H.m ∧
        ts ⟨0, by omega⟩ = a0 ∧
        StrictMono ts ∧
        (∀ i, ts i ∈ A) ∧
        (∀ i, s0 * (-1 : ℝ) ^ i.val * e (ts i) = E) ∧
        (∀ i : ℕ, (hi : i + 1 < k) →
          ∀ x ∈ A, ts ⟨i, by omega⟩ < x → x < ts ⟨i + 1, hi⟩ →
            s0 * (-1 : ℝ) ^ (i + 1) * e x ≠ E) ∧
        (∀ x ∈ A, ts ⟨k - 1, by omega⟩ < x → s0 * (-1 : ℝ) ^ k * e x ≠ E) := by
    have build : ∀ (fuel : ℕ) (k : ℕ) (hk : 1 ≤ k) (ts : Fin k → ℝ),
        (1 - ts ⟨k - 1, by omega⟩) < (fuel : ℝ) * δ →
        ts ⟨0, by omega⟩ = a0 →
        StrictMono ts →
        (∀ i, ts i ∈ A) →
        (∀ i, s0 * (-1 : ℝ) ^ i.val * e (ts i) = E) →
        (∀ i : ℕ, (hi : i + 1 < k) →
          ∀ x ∈ A, ts ⟨i, by omega⟩ < x → x < ts ⟨i + 1, hi⟩ →
            s0 * (-1 : ℝ) ^ (i + 1) * e x ≠ E) →
        ∃ (k' : ℕ) (hk' : 1 ≤ k') (ts' : Fin k' → ℝ),
          ts' ⟨0, by omega⟩ = a0 ∧
          StrictMono ts' ∧
          (∀ i, ts' i ∈ A) ∧
          (∀ i, s0 * (-1 : ℝ) ^ i.val * e (ts' i) = E) ∧
          (∀ i : ℕ, (hi : i + 1 < k') →
            ∀ x ∈ A, ts' ⟨i, by omega⟩ < x → x < ts' ⟨i + 1, hi⟩ →
              s0 * (-1 : ℝ) ^ (i + 1) * e x ≠ E) ∧
          (∀ x ∈ A, ts' ⟨k' - 1, by omega⟩ < x → s0 * (-1 : ℝ) ^ k' * e x ≠ E) := by
      intro fuel
      induction fuel with
      | zero =>
        intro k hk ts hrem h0 hmono hmem hval hmin
        refine ⟨k, hk, ts, h0, hmono, hmem, hval, hmin, ?_⟩
        intro x hxA hlt
        have hx1 : x ≤ 1 := hxA.1.2
        simp only [Nat.cast_zero, zero_mul] at hrem
        linarith
      | succ fuel ih =>
        intro k hk ts hrem h0 hmono hmem hval hmin
        let S_next : Set ℝ := {x ∈ A | ts ⟨k - 1, by omega⟩ < x ∧ s0 * (-1 : ℝ) ^ k * e x = E}
        by_cases hne : S_next.Nonempty
        · have hS_closed : IsClosed S_next := by
            have hge : ∀ x ∈ S_next, ts ⟨k - 1, by omega⟩ + δ ≤ x := by
              intro x ⟨hxA, hlt, hxval⟩
              have hprod : e (ts ⟨k - 1, by omega⟩) * e x < 0 := by
                have h1 := hval ⟨k - 1, by omega⟩
                have h2 : s0 * (-1 : ℝ) ^ (k - 1) * (-1) * e x = E := by
                  have : (k - 1) + 1 = k := by omega
                  rw [← this, pow_succ] at hxval
                  linarith
                have hsq := sq_sign_mul hs0 (k - 1)
                have : (s0 * (-1 : ℝ) ^ (k - 1)) ^ 2 * (e (ts ⟨k - 1, by omega⟩) * e x) = -(E ^ 2) := by
                  nlinarith
                rw [hsq, one_mul] at this
                nlinarith
              have hd := hsep _ (hmem ⟨k - 1, by omega⟩) x hxA hprod
              rw [abs_of_neg (by linarith)] at hd
              linarith
            have hEq : S_next = {x ∈ A | ts ⟨k - 1, by omega⟩ + δ ≤ x ∧ s0 * (-1 : ℝ) ^ k * e x = E} := by
              ext x; constructor
              · intro hx; exact ⟨hx.1, hge x hx, hx.2.2⟩
              · intro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, h3⟩
            rw [hEq]
            have hA_cl : IsClosed A := hA_comp.isClosed
            have h1 : IsClosed (I01 ∩ {x | ts ⟨k - 1, by omega⟩ + δ ≤ x}) :=
              isClosed_Icc.inter (isClosed_le continuous_const continuous_id)
            have h2 : IsClosed {x ∈ I01 | s0 * (-1 : ℝ) ^ k * e x = E} :=
              (continuousOn_const.mul he_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
            convert hA_cl.inter (h1.inter h2) using 1
            ext x; simp [A]; tauto
          have hS_comp : IsCompact S_next :=
            hA_comp.of_isClosed_subset hS_closed (fun _ hx => hx.1)
          let tn : ℝ := sInf S_next
          have htn_mem : tn ∈ S_next := hS_closed.csInf_mem hne hS_comp.bddBelow
          have htn_ge : ts ⟨k - 1, by omega⟩ + δ ≤ tn := by
            have hprod : e (ts ⟨k - 1, by omega⟩) * e tn < 0 := by
              have h1 := hval ⟨k - 1, by omega⟩
              have h2 := htn_mem.2.2
              have hk' : (k - 1) + 1 = k := by omega
              rw [← hk', pow_succ] at h2
              have hsq := sq_sign_mul hs0 (k - 1)
              have : (s0 * (-1 : ℝ) ^ (k - 1)) ^ 2 * (e (ts ⟨k - 1, by omega⟩) * e tn) = -(E ^ 2) := by
                nlinarith
              rw [hsq, one_mul] at this
              nlinarith
            have hd := hsep _ (hmem ⟨k - 1, by omega⟩) tn htn_mem.1 hprod
            rw [abs_of_neg (by linarith [htn_mem.2.1])] at hd
            linarith
          let ts_new : Fin (k + 1) → ℝ := fun i =>
            if hi : i.val < k then ts ⟨i.val, hi⟩ else tn
          have hnew_0 : ts_new ⟨0, by omega⟩ = a0 := by simp [ts_new, show 0 < k by omega, h0]
          have hnew_mono : StrictMono ts_new := by
            intro i j hij
            by_cases hj : j.val < k
            · have hi : i.val < k := by omega
              simp only [ts_new, hi, hj, dite_true]
              exact hmono (show (⟨i.val, hi⟩ : Fin k) < ⟨j.val, hj⟩ from hij)
            · have hi : i.val < k := by omega
              simp only [ts_new, hi, hj, dite_true, dite_false]
              calc ts ⟨i.val, hi⟩ ≤ ts ⟨k - 1, by omega⟩ := hmono.monotone (by show i.val ≤ k - 1; omega)
                _ < tn := htn_mem.2.1
          have hnew_mem : ∀ i, ts_new i ∈ A := by
            intro i; by_cases hi : i.val < k <;> simp [ts_new, hi, hmem, htn_mem.1]
          have hnew_val : ∀ i, s0 * (-1 : ℝ) ^ i.val * e (ts_new i) = E := by
            intro i
            by_cases hi : i.val < k
            · simp only [ts_new, hi, dite_true]
              exact hval ⟨i.val, hi⟩
            · have heqi : i.val = k := by omega
              simp only [ts_new, hi, dite_false]
              rw [show s0 * (-1 : ℝ) ^ i.val = s0 * (-1 : ℝ) ^ k by rw [heqi]]
              exact htn_mem.2.2
          have hnew_min : ∀ i : ℕ, (hi : i + 1 < k + 1) →
              ∀ x ∈ A, ts_new ⟨i, by omega⟩ < x → x < ts_new ⟨i + 1, hi⟩ →
                s0 * (-1 : ℝ) ^ (i + 1) * e x ≠ E := by
            intro i hi x hxA hlo hhi hxval
            by_cases hik : i + 1 < k
            · simp only [ts_new, show i < k by omega, hik, dite_true] at hlo hhi
              exact hmin i hik x hxA hlo hhi hxval
            · have heq_i : i = k - 1 := by omega
              have heq_s : i + 1 = k := by omega
              have hhi' : x < tn := by simpa [ts_new, hik] using hhi
              have hlo' : ts ⟨k - 1, by omega⟩ < x := by
                have := hlo
                simp only [ts_new, show i < k by omega, dite_true] at this
                convert this using 2; ext; exact heq_i.symm
              have hxS : x ∈ S_next := ⟨hxA, hlo', by rwa [← heq_s]⟩
              have hle : tn ≤ x := csInf_le hS_comp.bddBelow hxS
              linarith
          have hnew_rem : (1 - ts_new ⟨k + 1 - 1, by omega⟩) < (fuel : ℝ) * δ := by
            have : ts_new ⟨k + 1 - 1, by omega⟩ = tn := by simp [ts_new]
            rw [this]
            push_cast at hrem
            linarith
          exact ih (k + 1) (by omega) ts_new hnew_rem hnew_0 hnew_mono hnew_mem hnew_val hnew_min
        · refine ⟨k, hk, ts, h0, hmono, hmem, hval, hmin, ?_⟩
          intro x hxA hlt hxval
          exact hne ⟨x, hxA, hlt, hxval⟩
    let budget : ℕ := Nat.floor (1 / δ) + 1
    have hbud : (1 - a0) < (budget : ℝ) * δ := by
      have ha0_0 : 0 ≤ a0 := ha0_mem.1.1
      have h1 : 1 / δ < (budget : ℝ) := by
        simpa [budget, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / δ)
      have h2 : 1 < (budget : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
      linarith
    obtain ⟨k, hk1, ts, h0, hmono, hmem, hval, hmin, htail⟩ :=
      build budget 1 le_rfl (fun _ => a0) hbud rfl
        (fun i j hij => by exfalso; omega)
        (fun _ => ha0_mem)
        (fun i => by simp [Fin.eq_zero i, ha0_val])
        (fun i hi => by exfalso; omega)
    have hk_le : k ≤ H.m := by
      by_contra hgt
      push Not at hgt
      exact hno_full s0 (fun i : Fin (H.m + 1) => ts ⟨i.val, by omega⟩) hs0
        (fun i j hij => hmono (show (⟨i.val, by omega⟩ : Fin k) < ⟨j.val, by omega⟩ from hij))
        (fun i => hmem ⟨i.val, by omega⟩)
        (fun i => hval ⟨i.val, by omega⟩)
    exact ⟨k, hk1, ts, hk_le, h0, hmono, hmem, hval, hmin, htail⟩
  obtain ⟨k, hk1, ts, hk_le, hts0, hts_mono, hts_mem, hts_val, hts_min, hts_tail⟩ := hgreedy
  -- Define `z : Fin r → ℝ` directly via `L_of j = sSup B_j`
  let r : ℕ := k - 1
  have hr_lt : r < H.m := by omega
  let L_of (j : Fin r) : ℝ :=
    sSup {x ∈ A | x ≤ ts ⟨j.val + 1, by omega⟩ ∧ s0 * (-1 : ℝ) ^ j.val * e x = E}
  have hL_props : ∀ j : Fin r,
      ts ⟨j.val, by omega⟩ ≤ L_of j ∧ L_of j < ts ⟨j.val + 1, by omega⟩ ∧
      (∀ x ∈ A, L_of j < x → x < ts ⟨j.val + 1, by omega⟩ → False) := by
    intro j
    let B_j : Set ℝ := {x ∈ A | x ≤ ts ⟨j.val + 1, by omega⟩ ∧ s0 * (-1 : ℝ) ^ j.val * e x = E}
    have hBj_ts : ts ⟨j.val, by omega⟩ ∈ B_j :=
      ⟨hts_mem ⟨j.val, by omega⟩, (hts_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))).le, hts_val ⟨j.val, by omega⟩⟩
    have hBj_cl : IsClosed B_j := by
      have h1 : IsClosed (I01 ∩ {x | x ≤ ts ⟨j.val + 1, by omega⟩}) :=
        isClosed_Icc.inter (isClosed_le continuous_id continuous_const)
      have h2 : IsClosed {x ∈ I01 | s0 * (-1 : ℝ) ^ j.val * e x = E} :=
        (continuousOn_const.mul he_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      convert hA_comp.isClosed.inter (h1.inter h2) using 1
      ext x; simp [B_j, A]; tauto
    have hBj_comp : IsCompact B_j := hA_comp.of_isClosed_subset hBj_cl (fun _ hx => hx.1)
    have hL_mem : L_of j ∈ B_j := hBj_cl.csSup_mem ⟨_, hBj_ts⟩ hBj_comp.bddAbove
    have hge : ts ⟨j.val, by omega⟩ ≤ L_of j := le_csSup hBj_comp.bddAbove hBj_ts
    have hlt : L_of j < ts ⟨j.val + 1, by omega⟩ := by
      apply lt_of_le_of_ne hL_mem.2.1
      intro heq_L
      have h1 := hL_mem.2.2
      have h2 := hts_val ⟨j.val + 1, by omega⟩
      rw [heq_L] at h1; rw [pow_succ] at h2; linarith
    refine ⟨hge, hlt, ?_⟩
    intro x hxA hgt hlt_x
    have habs : |s0 * (-1 : ℝ) ^ j.val * e x| = E := by
      rw [abs_mul, abs_sign_mul hs0 j.val, one_mul, hxA.2]
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · have hle : x ≤ L_of j := le_csSup hBj_comp.bddAbove ⟨hxA, hlt_x.le, hpos⟩
      linarith
    · have : s0 * (-1 : ℝ) ^ (j.val + 1) * e x = E := by rw [pow_succ]; linarith
      exact hts_min j.val (by omega) x hxA (lt_of_le_of_lt hge hgt) hlt_x this
  let z : Fin r → ℝ := fun j => (L_of j + ts ⟨j.val + 1, by omega⟩) / 2
  have hz_bounds : ∀ j : Fin r, ts ⟨j.val, by omega⟩ < z j ∧ z j < ts ⟨j.val + 1, by omega⟩ := by
    intro j; have := hL_props j; dsimp only [z]; constructor <;> linarith
  have hz_mono : StrictMono z := by
    intro i j hij
    have h1 := (hz_bounds i).2
    have h2 : ts ⟨i.val + 1, by omega⟩ ≤ ts ⟨j.val, by omega⟩ :=
      hts_mono.monotone (by show i.val + 1 ≤ j.val; omega)
    have h3 := (hz_bounds j).1
    linarith
  have hz_S : ∀ j : Fin r, z j ∈ H.S := by
    intro j
    apply H.hIoo_sub
    have h1 := H.hS_sub (hA_sub_S (hts_mem ⟨j.val, by omega⟩))
    have h2 := H.hS_sub (hA_sub_S (hts_mem ⟨j.val + 1, by omega⟩))
    have hb := hz_bounds j
    exact ⟨lt_of_le_of_lt h1.1 hb.1, lt_of_lt_of_le hb.2 h2.2⟩
  -- Key property: on slab j, NO point of A has sign -s0 * (-1)^j!
  have hno_opp_slab : ∀ (j : Fin (r + 1)) (x : ℝ), x ∈ A →
      (∀ i : Fin r, if i.val < j.val then z i < x else x < z i) →
      s0 * (-1 : ℝ) ^ j.val * e x = E := by
    intro j x hxA hslab
    have habs : |s0 * (-1 : ℝ) ^ j.val * e x| = E := by
      rw [abs_mul, abs_sign_mul hs0 j.val, one_mul, hxA.2]
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · exact hpos
    · exfalso
      have hcontra : s0 * (-1 : ℝ) ^ (j.val + 1) * e x = E := by rw [pow_succ]; linarith
      by_cases hj0 : j.val = 0
      · -- x < z 0 (if r > 0) and a0 ≤ x
        have ha0_le : a0 ≤ x := csInf_le hA_comp.bddBelow hxA
        have hx_ne : x ≠ a0 := by
          intro hx0; rw [hx0, hj0] at hneg; simp [ha0_val] at hneg; linarith
        have hlt0 : ts ⟨0, by omega⟩ < x := by rw [hts0]; exact lt_of_le_of_ne ha0_le hx_ne.symm
        by_cases hr0 : r = 0
        · have hk1' : k = 1 := by omega
          have hlt_k : ts ⟨k - 1, by omega⟩ < x := by
            have : (⟨k - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by omega)
            rwa [this]
          have hcontra_k : s0 * (-1 : ℝ) ^ k * e x = E := by rwa [hk1', ← show j.val + 1 = 1 by omega]
          exact hts_tail x hxA hlt_k hcontra_k
        · have hxz : x < z ⟨0, by omega⟩ := by
            have := hslab ⟨0, by omega⟩; simpa [hj0] using this
          have hxt : x < ts ⟨1, by omega⟩ := lt_trans hxz (hz_bounds ⟨0, by omega⟩).2
          have hcontra1 : s0 * (-1 : ℝ) ^ (0 + 1) * e x = E := by rwa [show 0 + 1 = j.val + 1 by omega]
          exact hts_min 0 (by omega) x hxA hlt0 hxt hcontra1
      · -- j ≥ 1: z (j - 1) < x
        have hz_prev : z ⟨j.val - 1, by omega⟩ < x := by
          have := hslab ⟨j.val - 1, by omega⟩
          simpa [show j.val - 1 < j.val by omega] using this
        have htj_lt : ts ⟨j.val, by omega⟩ < x := by
          by_contra hle
          push Not at hle
          have hlt_j : x < ts ⟨j.val, by omega⟩ := by
            apply lt_of_le_of_ne hle
            intro heqx
            have hv := hts_val ⟨j.val, by omega⟩
            rw [← heqx] at hv; linarith
          have hLp := (hL_props ⟨j.val - 1, by omega⟩).2.2
          have hL_lt_x : L_of ⟨j.val - 1, by omega⟩ < x := by
            have : L_of ⟨j.val - 1, by omega⟩ < z ⟨j.val - 1, by omega⟩ := by
              dsimp only [z]; linarith [(hL_props ⟨j.val - 1, by omega⟩).2.1]
            linarith
          have hlt_j' : x < ts ⟨(j.val - 1) + 1, by omega⟩ := by
            have heq_idx : (⟨(j.val - 1) + 1, by omega⟩ : Fin k) = ⟨j.val, by omega⟩ :=
              Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0))
            rwa [heq_idx]
          exact hLp x hxA hL_lt_x hlt_j'
        by_cases hjr : j.val < r
        · have hxz : x < z ⟨j.val, hjr⟩ := by
            have := hslab ⟨j.val, hjr⟩
            simpa [lt_irrefl] using this
          have hxt : x < ts ⟨j.val + 1, by omega⟩ := lt_trans hxz (hz_bounds ⟨j.val, hjr⟩).2
          exact hts_min j.val (by omega) x hxA htj_lt hxt hcontra
        · have hjk : j.val = k - 1 := by omega
          have hjk1 : j.val + 1 = k := by omega
          have htj_lt' : ts ⟨k - 1, by omega⟩ < x := by
            have heq_idx : (⟨k - 1, by omega⟩ : Fin k) = ⟨j.val, by omega⟩ :=
              Fin.ext hjk.symm
            rwa [heq_idx]
          exact hts_tail x hxA htj_lt' (by rwa [← hjk1])
  -- Construct sign-matching polynomial q0 ∈ H.V vanishing at z
  obtain ⟨q0, hq0V, hq0_zero, hq0_sign⟩ := H.exists_sign_poly r hr_lt z hz_mono hz_S
  let q : Polynomial ℝ := Polynomial.C (s0 * (-1 : ℝ) ^ r) * q0
  have hqV : q ∈ H.V := H.V.smul_mem (s0 * (-1 : ℝ) ^ r) hq0V |> fun h => by
    simpa [q, Polynomial.smul_eq_C_mul] using h
  have hq_sign : ∀ (j : Fin (r + 1)) (x : ℝ), x ∈ H.S →
      (∀ i : Fin r, if i.val < j.val then z i < x else x < z i) →
      0 < s0 * (-1 : ℝ) ^ j.val * q.eval x := by
    intro j x hxS hslab
    have h1 := hq0_sign j x hxS hslab
    have heq_sgn : s0 * (-1 : ℝ) ^ j.val * q.eval x = (-1 : ℝ) ^ (r - j.val) * q0.eval x := by
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C]
      have hs02 : s0 ^ 2 = 1 := by rcases hs0 with hs0 | hs0 <;> rw [hs0] <;> norm_num
      have hpow : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (r - j.val) := by
        have hsum : r = j.val + (r - j.val) := by omega
        calc (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ r
            = (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ (j.val + (r - j.val)) := by rw [← hsum]
          _ = ((-1 : ℝ) ^ j.val) ^ 2 * (-1 : ℝ) ^ (r - j.val) := by rw [pow_add]; ring
          _ = 1 * (-1 : ℝ) ^ (r - j.val) := by
              rw [← pow_mul, mul_comm j.val 2, pow_mul]; simp
          _ = (-1 : ℝ) ^ (r - j.val) := one_mul _
      calc s0 * (-1 : ℝ) ^ j.val * (s0 * (-1 : ℝ) ^ r * q0.eval x)
          = s0 ^ 2 * ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ r) * q0.eval x := by ring
        _ = 1 * (-1 : ℝ) ^ (r - j.val) * q0.eval x := by rw [hs02, hpow]
        _ = (-1 : ℝ) ^ (r - j.val) * q0.eval x := by ring
    rw [heq_sgn]; exact h1
  -- Define closed slab function and prove on every x ∈ I01, either |e x| < E or e x * q x > 0
  have hprod_pos_on_A : ∀ x ∈ A, 0 < e x * q.eval x := by
    intro x hxA
    let jval : ℕ := (Finset.univ.filter fun i : Fin r => z i < x).card
    have hj_lt : jval < r + 1 := by
      have := Finset.card_le_univ (Finset.univ.filter fun i : Fin r => z i < x)
      simp at this; omega
    let j : Fin (r + 1) := ⟨jval, hj_lt⟩
    have hx_ne_z : ∀ i : Fin r, x ≠ z i := by
      intro i hxi
      have hb := hz_bounds i
      have hLp := (hL_props i).2.2
      have hL_lt : L_of i < z i := by dsimp only [z]; linarith [(hL_props i).2.1]
      rw [hxi] at hxA
      exact hLp (z i) hxA hL_lt hb.2
    have hslab : ∀ i : Fin r, if i.val < j.val then z i < x else x < z i := by
      intro i
      have hlt_or_gt : z i < x ∨ x < z i := lt_or_gt_of_ne (hx_ne_z i).symm
      split_ifs with h
      · by_contra hnot
        have hxi : x < z i := hlt_or_gt.resolve_left hnot
        have hsub : (Finset.univ.filter fun t : Fin r => z t < x) ⊆
            Finset.univ.filter fun t : Fin r => t.val < i.val := by
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          by_contra hge
          push Not at hge
          have : z i ≤ z t := hz_mono.monotone hge
          linarith
        have hcard : jval ≤ i.val := by
          calc jval = (Finset.univ.filter fun t : Fin r => z t < x).card := rfl
            _ ≤ (Finset.univ.filter fun t : Fin r => t.val < i.val).card := Finset.card_le_card hsub
            _ = i.val := by
              have himg : (Finset.univ.filter fun t : Fin r => t.val < i.val).image Fin.val = Finset.range i.val := by
                ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
                constructor
                · rintro ⟨t, ht, rfl⟩; exact ht
                · intro hn; exact ⟨⟨n, lt_trans hn i.isLt⟩, hn, rfl⟩
              rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
        exact absurd h (not_lt.mpr hcard)
      · by_contra hnot
        have hzi : z i < x := hlt_or_gt.resolve_right hnot
        have hsub : (Finset.univ.filter fun t : Fin r => t.val ≤ i.val) ⊆
            Finset.univ.filter fun t : Fin r => z t < x := by
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          have : z t ≤ z i := hz_mono.monotone ht
          linarith
        have hcard : i.val + 1 ≤ jval := by
          calc i.val + 1 = (Finset.univ.filter fun t : Fin r => t.val ≤ i.val).card := by
                have himg : (Finset.univ.filter fun t : Fin r => t.val ≤ i.val).image Fin.val = Finset.range (i.val + 1) := by
                  ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
                  constructor
                  · rintro ⟨t, ht, rfl⟩; exact Nat.lt_succ_of_le ht
                  · intro hn; exact ⟨⟨n, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hn) i.isLt⟩, Nat.le_of_lt_succ hn, rfl⟩
                rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
            _ ≤ (Finset.univ.filter fun t : Fin r => z t < x).card := Finset.card_le_card hsub
            _ = jval := rfl
        exact h (Nat.lt_of_lt_of_le (Nat.lt_succ_self i.val) hcard)
    have he_sgn := hno_opp_slab j x hxA hslab
    have hq_sgn := hq_sign j x (hA_sub_S hxA) hslab
    have hsq : (s0 * (-1 : ℝ) ^ j.val) ^ 2 = 1 := sq_sign_mul hs0 j.val
    have hmul : (s0 * (-1 : ℝ) ^ j.val) ^ 2 * (e x * q.eval x) > 0 := by
      have := mul_pos (show 0 < s0 * (-1 : ℝ) ^ j.val * e x by linarith) hq_sgn
      nlinarith
    rwa [hsq, one_mul] at hmul
  -- Remove unused K_bad, directly bound qmin on A
  obtain ⟨qmin, hqmin_pos, hqmin⟩ : ∃ γ > 0, ∀ x ∈ A, γ ≤ e x * q.eval x := by
    obtain ⟨x, hx, hmin⟩ := hA_comp.exists_isMinOn hA_ne ((he_cont.mul q.continuous.continuousOn).mono hA_sub_I)
    exact ⟨e x * q.eval x, hprod_pos_on_A x hx, fun y hy => hmin hy⟩
  let Q : ℝ := uniformError (fun _ => 0) q
  have hQ_pos : 0 < Q := by
    apply norm_pos_of_ne_zero
    intro h0
    have := hprod_pos_on_A a0 ha0_mem
    simp [h0] at this
  -- Compact bad set where e(x) * q(x) ≤ qmin / 2!
  let K_small : Set ℝ := {x ∈ I01 | e x * q.eval x ≤ qmin / 2}
  have hKsmall_comp : IsCompact K_small :=
    isCompact_Icc.of_isClosed_subset
      ((he_cont.mul q.continuous.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      (fun _ hx => hx.1)
  obtain ⟨M, hM_lt, hM_bound⟩ : ∃ M < E, ∀ x ∈ K_small, |e x| ≤ M := by
    by_cases hne : K_small.Nonempty
    · obtain ⟨x, hx, hmax⟩ := hKsmall_comp.exists_isMaxOn hne (he_cont.abs.mono (fun _ h => h.1))
      refine ⟨|e x|, ?_, fun y hy => hmax hy⟩
      apply lt_of_le_of_ne (he_bound x hx.1)
      intro heq_E
      have := hqmin x ⟨hx.1, heq_E⟩
      linarith [hx.2]
    · exact ⟨0, hE_pos, fun y hy => absurd ⟨y, hy⟩ hne⟩
  let ε : ℝ := min ((E - M) / (2 * Q)) (qmin / (2 * Q ^ 2))
  have hε_pos : 0 < ε := by
    apply lt_min <;> positivity
  have hε_M : ε * Q < E - M := by
    have h1 : ε ≤ (E - M) / (2 * Q) := min_le_left _ _
    have h2 : (E - M) / (2 * Q) * Q = (E - M) / 2 := by field_simp
    nlinarith
  have hε_q : ε * Q ^ 2 < qmin := by
    have h1 : ε ≤ qmin / (2 * Q ^ 2) := min_le_right _ _
    have h2 : qmin / (2 * Q ^ 2) * Q ^ 2 = qmin / 2 := by field_simp
    nlinarith
  let p' : Polynomial ℝ := p + Polynomial.C ε * q
  have hp'V : p' ∈ H.V := H.V.add_mem hbest.1 (H.V.smul_mem ε hqV |> fun h => by
    simpa [Polynomial.smul_eq_C_mul] using h)
  have hlt_all : ∀ x ∈ I01, |g x - p'.eval x| < E := by
    intro x hx
    have heq_p' : g x - p'.eval x = e x - ε * q.eval x := by
      simp only [p', e, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
    rw [heq_p']
    have hqx : |q.eval x| ≤ Q := abs_eval_le_norm q x hx
    by_cases hsm : e x * q.eval x ≤ qmin / 2
    · have hex : |e x| ≤ M := hM_bound x ⟨hx, hsm⟩
      calc |e x - ε * q.eval x| ≤ |e x| + |ε * q.eval x| := abs_sub _ _
        _ = |e x| + ε * |q.eval x| := by rw [abs_mul, abs_of_pos hε_pos]
        _ ≤ M + ε * Q := by nlinarith
        _ < E := by linarith
    · push Not at hsm
      -- Square both sides! (e - ε q)^2 = e^2 - 2 ε (e q) + ε^2 q^2 < e^2 ≤ E^2!
      have hsq_lt : (e x - ε * q.eval x) ^ 2 < E ^ 2 := by
        have he2 : (e x) ^ 2 ≤ E ^ 2 := by
          rw [← sq_abs (e x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (he_bound x hx) 2
        have hq2 : (q.eval x) ^ 2 ≤ Q ^ 2 := by
          rw [← sq_abs (q.eval x)]
          exact pow_le_pow_left₀ (abs_nonneg _) hqx 2
        have hpos_term : 0 < ε * (2 * (e x * q.eval x) - ε * (q.eval x) ^ 2) := by
          have h1 : ε * (q.eval x) ^ 2 ≤ ε * Q ^ 2 := mul_le_mul_of_nonneg_left hq2 hε_pos.le
          exact mul_pos hε_pos (by linarith)
        nlinarith
      exact abs_lt_of_sq_lt_sq hsq_lt hE_nn
  obtain ⟨x, hx, hx_eq⟩ := exists_eq_uniformError (p := p') hg
  have hlt_E : uniformError g p' < E := by rw [← hx_eq]; exact hlt_all x hx
  have hge_E : E ≤ uniformError g p' := hbest.2 p' hp'V
  linarith

private lemma haar_unique_best (H : HaarData) {g : ℝ → ℝ}
    (hg : ContinuousOn g I01) (hg_zero : ∀ x ∈ I01, x ∉ H.S → g x = 0)
    {p p' : Polynomial ℝ} (hp : HaarBest H g p) (hp' : HaarBest H g p') : p = p' := by
  have hE_eq : uniformError g p = uniformError g p' :=
    le_antisymm (hp.2 p' hp'.1) (hp'.2 p hp.1)
  set E : ℝ := uniformError g p
  let pmid : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (p + p')
  have hmidV : pmid ∈ H.V := by
    have hsum : p + p' ∈ H.V := H.V.add_mem hp.1 hp'.1
    have hsm : (1 / 2 : ℝ) • (p + p') ∈ H.V := H.V.smul_mem (1 / 2 : ℝ) hsum
    have heq : pmid = (1 / 2 : ℝ) • (p + p') := by rw [Polynomial.smul_eq_C_mul]
    rw [heq]; exact hsm
  have hmid_le : uniformError g pmid ≤ E := by
    apply uniformError_le_of_forall
    intro x hx
    have h1 := abs_sub_eval_le_uniformError (p := p) hg hx
    have h2 : |g x - p'.eval x| ≤ E := by rw [hE_eq]; exact abs_sub_eval_le_uniformError hg hx
    have hval : g x - pmid.eval x = ((g x - p.eval x) + (g x - p'.eval x)) / 2 := by
      simp only [pmid, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]; ring
    rw [hval, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (g x - p.eval x) (g x - p'.eval x)]
  have hmid_best : HaarBest H g pmid := ⟨hmidV, fun q hq => hmid_le.trans (hp.2 q hq)⟩
  have hmid_E : uniformError g pmid = E := le_antisymm hmid_le (hp.2 pmid hmidV)
  obtain ⟨s, x, hs, hmono, hxS, hval⟩ := haar_equiosc_of_best H hg hg_zero hmid_best
  have hroots : ∀ i : Fin H.m, (p' - p).eval (x i.castSucc) = 0 := by
    intro i
    have h1 := abs_sub_eval_le_uniformError (p := p) hg (H.hS_sub (hxS i.castSucc))
    have h2 : |g (x i.castSucc) - p'.eval (x i.castSucc)| ≤ E := by
      rw [hE_eq]; exact abs_sub_eval_le_uniformError hg (H.hS_sub (hxS i.castSucc))
    have havg : |((g (x i.castSucc) - p.eval (x i.castSucc)) +
        (g (x i.castSucc) - p'.eval (x i.castSucc))) / 2| = E := by
      have hm := hval i.castSucc
      have hsi := abs_sign_mul hs i.castSucc.val
      have hv : g (x i.castSucc) - pmid.eval (x i.castSucc) =
          ((g (x i.castSucc) - p.eval (x i.castSucc)) +
          (g (x i.castSucc) - p'.eval (x i.castSucc))) / 2 := by
        simp only [pmid, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]; ring
      rw [← hv]
      have hE_nn : 0 ≤ E := uniformError_nonneg hg
      calc |g (x i.castSucc) - pmid.eval (x i.castSucc)|
          = |s * (-1 : ℝ) ^ i.castSucc.val * (g (x i.castSucc) - pmid.eval (x i.castSucc))| := by
            rw [abs_mul, hsi, one_mul]
        _ = |uniformError g pmid| := by rw [hm]
        _ = E := by rw [hmid_E, abs_of_nonneg hE_nn]
    have heq := eq_of_abs_le_and_avg_eq h1 h2 havg
    simp only [Polynomial.eval_sub]
    linarith
  by_contra hne
  have hqne : p' - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hqV : p' - p ∈ H.V := H.V.sub_mem hp'.1 hp.1
  obtain ⟨i, hi⟩ := H.roots_bound (p' - p) hqV hqne
    (fun i : Fin H.m => x i.castSucc)
    (fun i j hij => hmono (by show i.val < j.val; exact hij))
    (fun i => hxS i.castSucc)
  exact hi (hroots i)

/-! ### Helper: polynomial root bound on a finite strictly monotone tuple -/

private lemma exists_ne_zero_of_natDegree_lt {r : Polynomial ℝ} (hr : r ≠ 0) {m : ℕ}
    (hdeg : r.natDegree < m) {u : Fin m → ℝ} (hinj : Function.Injective u) :
    ∃ i : Fin m, r.eval (u i) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsub : Finset.univ.image u ⊆ r.roots.toFinset := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    simp [Polynomial.mem_roots hr, hall i]
  have h1 : m ≤ r.roots.toFinset.card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image u).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ r.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : r.roots.toFinset.card ≤ r.natDegree :=
    (Multiset.toFinset_card_le r.roots).trans r.card_roots'
  omega

private lemma eval_sign_prod {r : ℕ} (_z : Fin r → ℝ) (y : Fin r → ℝ) (j : Fin (r + 1))
    (hsign : ∀ i : Fin r, if i.val < j.val then 0 < y i else y i < 0) :
    0 < (-1 : ℝ) ^ (r - j.val) * ∏ i : Fin r, y i := by
  have hfactor : (-1 : ℝ) ^ (r - j.val) * ∏ i : Fin r, y i =
      ∏ i : Fin r, (if i.val < j.val then (1 : ℝ) else -1) * y i := by
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter fun i : Fin r => ¬ i.val < j.val).card = r - j.val := by
      have himg : (Finset.univ.filter fun i : Fin r => ¬ i.val < j.val).image Fin.val =
          Finset.Ico j.val r := by
        ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, i.isLt⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨n, h2⟩, not_lt.mpr h1, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
    exact hcard.symm
  rw [hfactor]
  apply Finset.prod_pos
  intro i _
  have hi := hsign i
  split_ifs with h
  · simp only [h, ite_true] at hi; linarith
  · simp only [h, ite_false] at hi; linarith

/-! ### Instantiation 1: Odd polynomials of degree ≤ l on `Ioc 0 1` -/

private lemma coeff_comp_neg_X (p : Polynomial ℝ) (n : ℕ) :
    (p.comp (-Polynomial.X)).coeff n = (-1 : ℝ) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial k a =>
    have hpow : (-Polynomial.X : Polynomial ℝ) ^ k = Polynomial.C ((-1 : ℝ) ^ k) * Polynomial.X ^ k := by
      rw [show (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1 : ℝ) * Polynomial.X by simp,
        mul_pow, ← map_pow]
    rw [Polynomial.monomial_comp, hpow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : n = k
    · subst h; simp [mul_comm]
    · simp only [Polynomial.coeff_monomial, h, Ne.symm h, ite_false, mul_zero]

private lemma oddPoly_iff_even_coeff_zero (p : Polynomial ℝ) :
    OddPolynomial p ↔ ∀ k : ℕ, p.coeff (2 * k) = 0 := by
  constructor
  · intro hodd k
    have heq : p.comp (-Polynomial.X) + p = 0 := by
      apply Polynomial.funext
      intro x
      simp [Polynomial.eval_comp, hodd x]
    have hc := congr_arg (fun q : Polynomial ℝ => q.coeff (2 * k)) heq
    rw [Polynomial.coeff_add, Polynomial.coeff_zero, coeff_comp_neg_X, pow_mul] at hc
    norm_num at hc
    linarith
  · intro hcoeff x
    have hcomp : p.comp (-Polynomial.X) = -p := by
      ext n
      rw [coeff_comp_neg_X, Polynomial.coeff_neg]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · simp [hcoeff k]
      · simp [pow_add, pow_mul]
    have := congr_arg (fun q : Polynomial ℝ => q.eval x) hcomp
    simpa [Polynomial.eval_comp] using this

private def oddSubmodule (l : ℕ) : Submodule ℝ (Polynomial ℝ) where
  carrier := {p | p.natDegree ≤ l ∧ OddPolynomial p}
  zero_mem' := ⟨by simp, fun _ => by simp⟩
  add_mem' := fun ha hb => ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ha.1 hb.1),
    fun x => by simp [Polynomial.eval_add, ha.2 x, hb.2 x]; ring⟩
  smul_mem' := fun c _ ha => ⟨(Polynomial.natDegree_smul_le c _).trans ha.1,
    fun x => by simp [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, ha.2 x]⟩

private lemma odd_poly_span_iff (l : ℕ) (q : Polynomial ℝ) :
    q ∈ oddSubmodule l ↔
      ∃ c : Fin ((l + 1) / 2) → ℝ,
        q = ∑ i : Fin ((l + 1) / 2), Polynomial.C (c i) * Polynomial.X ^ (2 * i.val + 1) := by
  constructor
  · rintro ⟨hdeg, hodd⟩
    refine ⟨fun i => q.coeff (2 * i.val + 1), ?_⟩
    ext n
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h0 := (oddPoly_iff_even_coeff_zero q).mp hodd k
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have : 2 * k ≠ 2 * i.val + 1 := by omega
      simp [this]
    · by_cases hk : k < (l + 1) / 2
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro i _ hne
          have : k ≠ i.val := fun heq => hne (Fin.ext heq.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hgt : q.natDegree < 2 * k + 1 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        symm
        apply Finset.sum_eq_zero
        intro i _
        have : k ≠ i.val := by omega
        simp [this]
  · rintro ⟨c, rfl⟩
    constructor
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      calc (Polynomial.C (c i) * Polynomial.X ^ (2 * i.val + 1)).natDegree
          ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ (2 * i.val + 1) : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (2 * i.val + 1) := by simp
        _ ≤ l := by omega
    · intro x
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (-x) ^ (2 * i.val + 1) = -(x ^ (2 * i.val + 1)) := by
        rw [pow_add, pow_mul]; ring
      rw [this]; ring

private noncomputable def oddHaar (l : ℕ) (hl : 1 ≤ l) : HaarData where
  S := Set.Ioc (0 : ℝ) 1
  hS_sub := Set.Ioc_subset_Icc_self
  hIoo_sub := Set.Ioo_subset_Ioc_self
  V := oddSubmodule l
  m := (l + 1) / 2
  hm_pos := by omega
  basis := fun i => Polynomial.X ^ (2 * i.val + 1)
  hspan := odd_poly_span_iff l
  hlinindep := by
    intro c h0
    ext i
    have hc := congr_arg (fun q : Polynomial ℝ => q.coeff (2 * i.val + 1)) h0
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
    · intro j _ hne
      have : i.val ≠ j.val := fun heq => hne (Fin.ext heq.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  vanish_outside := by
    intro q hq x hxI hxS
    have hx0 : x = 0 := by
      by_contra hne
      exact hxS ⟨lt_of_le_of_ne hxI.1 (Ne.symm hne), hxI.2⟩
    rw [hx0]
    have h := hq.2 0
    simp only [neg_zero] at h
    linarith
  roots_bound := by
    intro q hq hqne x hmono hxS
    obtain ⟨c, hc⟩ := (odd_poly_span_iff l q).mp hq
    let r : Polynomial ℝ := ∑ i : Fin ((l + 1) / 2), Polynomial.C (c i) * Polynomial.X ^ i.val
    have hfactor : q = Polynomial.X * r.comp (Polynomial.X ^ 2) := by
      rw [hc]
      simp only [r, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_mul, mul_left_comm, pow_succ']
    have hrne : r ≠ 0 := by
      intro hr0; apply hqne; simp [hfactor, hr0]
    have hrdeg : r.natDegree < (l + 1) / 2 := by
      have hle : r.natDegree ≤ (l + 1) / 2 - 1 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i _
        calc (Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree
            ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ i.val : Polynomial ℝ).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + i.val := by simp
          _ ≤ (l + 1) / 2 - 1 := by omega
      omega
    have hinj : Function.Injective (fun i => (x i) ^ 2) := by
      intro i j hij
      have h1 : 0 < x i := (hxS i).1
      have h2 : 0 < x j := (hxS j).1
      have heq : x i = x j := by nlinarith
      exact hmono.injective heq
    obtain ⟨i, hi⟩ := exists_ne_zero_of_natDegree_lt hrne hrdeg hinj
    refine ⟨i, ?_⟩
    rw [hfactor, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero (hxS i).1.ne' hi
  exists_sign_poly := by
    intro r hr z hz_mono hz_S
    let q : Polynomial ℝ := Polynomial.X * ∏ i : Fin r, (Polynomial.X ^ 2 - Polynomial.C ((z i) ^ 2))
    have hq_deg : q.natDegree ≤ l := by
      have hp_deg : (∏ i : Fin r, (Polynomial.X ^ 2 - Polynomial.C ((z i) ^ 2))).natDegree ≤ 2 * r := by
        calc (∏ i : Fin r, (Polynomial.X ^ 2 - Polynomial.C ((z i) ^ 2))).natDegree
            ≤ ∑ i : Fin r, (Polynomial.X ^ 2 - Polynomial.C ((z i) ^ 2)).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _i : Fin r, 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
          _ = 2 * r := by simp [mul_comm]
      calc q.natDegree
          ≤ Polynomial.X.natDegree + (∏ i : Fin r, (Polynomial.X ^ 2 - Polynomial.C ((z i) ^ 2))).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + 2 * r := by rw [Polynomial.natDegree_X]; omega
        _ ≤ l := by omega
    have hq_odd : OddPolynomial q := by
      intro x
      simp only [q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, neg_sq]
      ring
    refine ⟨q, ⟨hq_deg, hq_odd⟩, ?_, ?_⟩
    · intro i
      simp only [q, Polynomial.eval_mul]
      have hz0 : (∏ k : Fin r, (Polynomial.X ^ 2 - Polynomial.C ((z k) ^ 2))).eval (z i) = 0 := by
        rw [Polynomial.eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp
      rw [hz0, mul_zero]
    · intro j x hxS hslab
      have hxpos : 0 < x := hxS.1
      have hprod_eq : q.eval x = x * ∏ i : Fin r, (x ^ 2 - (z i) ^ 2) := by
        simp [q, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_C]
      rw [hprod_eq, mul_left_comm]
      apply mul_pos hxpos
      apply eval_sign_prod z (fun i => x ^ 2 - (z i) ^ 2) j
      intro i
      have hi := hslab i
      have hzp : 0 < z i := (hz_S i).1
      split_ifs with h
      · simp only [h, ite_true] at hi; nlinarith
      · simp only [h, ite_false] at hi; nlinarith

/-! ### Instantiation 2: Endpoint-interpolating polynomials of degree ≤ l on `Ioo 0 1` -/

private def interpSubmodule (l : ℕ) : Submodule ℝ (Polynomial ℝ) where
  carrier := {p | p.natDegree ≤ l ∧ p.eval 0 = 0 ∧ p.eval 1 = 0}
  zero_mem' := ⟨by simp, by simp, by simp⟩
  add_mem' := fun ha hb => ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ha.1 hb.1),
    by simp [Polynomial.eval_add, ha.2.1, hb.2.1],
    by simp [Polynomial.eval_add, ha.2.2, hb.2.2]⟩
  smul_mem' := fun c _ ha => ⟨(Polynomial.natDegree_smul_le c _).trans ha.1,
    by simp [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, ha.2.1],
    by simp [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, ha.2.2]⟩

private noncomputable def wPoly : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X)

private lemma wPoly_eval (x : ℝ) : wPoly.eval x = x * (1 - x) := by
  simp [wPoly, Polynomial.eval_mul, Polynomial.eval_sub]

private lemma wPoly_natDegree : wPoly.natDegree = 2 := by
  have h1 : wPoly = -Polynomial.X ^ 2 + Polynomial.X := by simp [wPoly]; ring
  rw [h1]
  compute_degree!

private lemma wPoly_ne_zero : wPoly ≠ 0 := by
  intro h
  have := congr_arg (fun q : Polynomial ℝ => q.eval (1 / 2 : ℝ)) h
  rw [wPoly_eval] at this
  norm_num at this

private lemma dvd_wPoly_of_roots {q : Polynomial ℝ} (h0 : q.eval 0 = 0) (h1 : q.eval 1 = 0) :
    ∃ r : Polynomial ℝ, q = wPoly * r := by
  have hd0 : Polynomial.X ∣ q := by
    simpa using Polynomial.dvd_iff_isRoot.mpr h0
  obtain ⟨q1, hq1⟩ := hd0
  have hq1_1 : q1.eval 1 = 0 := by
    have := h1
    rw [hq1, Polynomial.eval_mul, Polynomial.eval_X, one_mul] at this
    exact this
  have hd1 : (Polynomial.X - 1) ∣ q1 := by
    simpa using Polynomial.dvd_iff_isRoot.mpr hq1_1
  obtain ⟨q2, hq2⟩ := hd1
  refine ⟨-q2, ?_⟩
  rw [hq1, hq2]
  simp only [wPoly]; ring

private lemma interp_poly_span_iff {l : ℕ} (hl : 2 ≤ l) (q : Polynomial ℝ) :
    q ∈ interpSubmodule l ↔
      ∃ c : Fin (l - 1) → ℝ,
        q = ∑ i : Fin (l - 1), Polynomial.C (c i) * (wPoly * Polynomial.X ^ i.val) := by
  constructor
  · rintro ⟨hdeg, h0, h1⟩
    obtain ⟨r, hr⟩ := dvd_wPoly_of_roots h0 h1
    have hr_deg : r.natDegree ≤ l - 2 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have := Polynomial.natDegree_mul wPoly_ne_zero hr0
        rw [← hr, wPoly_natDegree] at this
        omega
    refine ⟨fun i => r.coeff i.val, ?_⟩
    rw [hr]
    have hr_eq : r = ∑ i : Fin (l - 1), Polynomial.C (r.coeff i.val) * Polynomial.X ^ i.val := by
      ext n
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hn : n < l - 1
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp
        · intro i _ hne; have : n ≠ i.val := fun h => hne (Fin.ext h.symm); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        symm
        apply Finset.sum_eq_zero
        intro i _; simp [show n ≠ i.val by omega]
    conv_lhs => rw [hr_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      calc (Polynomial.C (c i) * (wPoly * Polynomial.X ^ i.val)).natDegree
          ≤ (Polynomial.C (c i)).natDegree + (wPoly * Polynomial.X ^ i.val).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (wPoly.natDegree + (Polynomial.X ^ i.val : Polynomial ℝ).natDegree) := by
            refine Nat.add_le_add (by simp) Polynomial.natDegree_mul_le
        _ = 2 + i.val := by simp [wPoly_natDegree]
        _ ≤ l := by omega
    · simp [Polynomial.eval_finsetSum, wPoly_eval]
    · simp [Polynomial.eval_finsetSum, wPoly_eval]

private noncomputable def interpHaar (l : ℕ) (hl : 2 ≤ l) : HaarData where
  S := Set.Ioo (0 : ℝ) 1
  hS_sub := Set.Ioo_subset_Icc_self
  hIoo_sub := Subset.rfl
  V := interpSubmodule l
  m := l - 1
  hm_pos := by omega
  basis := fun i => wPoly * Polynomial.X ^ i.val
  hspan := interp_poly_span_iff hl
  hlinindep := by
    intro c h0
    let r : Polynomial ℝ := ∑ i : Fin (l - 1), Polynomial.C (c i) * Polynomial.X ^ i.val
    have hmul : wPoly * r = 0 := by
      rw [← h0]; simp only [r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hr0 : r = 0 := (mul_eq_zero.mp hmul).resolve_left wPoly_ne_zero
    ext i
    have hc := congr_arg (fun q : Polynomial ℝ => q.coeff i.val) hr0
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
    · intro j _ hne; have : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  vanish_outside := by
    intro q hq x hxI hxS
    have h01 : x = 0 ∨ x = 1 := by
      by_contra hne; push Not at hne
      exact hxS ⟨lt_of_le_of_ne hxI.1 hne.1.symm, lt_of_le_of_ne hxI.2 hne.2⟩
    rcases h01 with rfl | rfl
    · exact hq.2.1
    · exact hq.2.2
  roots_bound := by
    intro q hq hqne x hmono hxS
    obtain ⟨c, hc⟩ := (interp_poly_span_iff hl q).mp hq
    let r : Polynomial ℝ := ∑ i : Fin (l - 1), Polynomial.C (c i) * Polynomial.X ^ i.val
    have hfactor : q = wPoly * r := by
      rw [hc]; simp only [r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hrne : r ≠ 0 := by intro hr0; apply hqne; simp [hfactor, hr0]
    have hrdeg : r.natDegree < l - 1 := by
      have hle : r.natDegree ≤ l - 2 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i _
        calc (Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree
            ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ i.val : Polynomial ℝ).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + i.val := by simp
          _ ≤ l - 2 := by omega
      omega
    obtain ⟨i, hi⟩ := exists_ne_zero_of_natDegree_lt hrne hrdeg hmono.injective
    refine ⟨i, ?_⟩
    rw [hfactor, Polynomial.eval_mul, wPoly_eval]
    have hpos : 0 < x i * (1 - x i) := mul_pos (hxS i).1 (sub_pos.mpr (hxS i).2)
    exact mul_ne_zero hpos.ne' hi
  exists_sign_poly := by
    intro r hr z _ hz_S
    let q : Polynomial ℝ := wPoly * ∏ i : Fin r, (Polynomial.X - Polynomial.C (z i))
    have hq_deg : q.natDegree ≤ l := by
      have hp_deg : (∏ i : Fin r, (Polynomial.X - Polynomial.C (z i))).natDegree ≤ r := by
        calc (∏ i : Fin r, (Polynomial.X - Polynomial.C (z i))).natDegree
            ≤ ∑ i : Fin r, (Polynomial.X - Polynomial.C (z i)).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _i : Fin r, 1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
          _ = r := by simp
      calc q.natDegree
          ≤ wPoly.natDegree + (∏ i : Fin r, (Polynomial.X - Polynomial.C (z i))).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 2 + r := by rw [wPoly_natDegree]; omega
        _ ≤ l := by omega
    refine ⟨q, ⟨hq_deg, by simp [q, wPoly_eval], by simp [q, wPoly_eval]⟩, ?_, ?_⟩
    · intro i
      simp only [q, Polynomial.eval_mul, Polynomial.eval_prod]
      have hprod0 : ∏ k : Fin r, (z i - z k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      simp [hprod0]
    · intro j x hxS hslab
      have hwx : 0 < x * (1 - x) := mul_pos hxS.1 (sub_pos.mpr hxS.2)
      have hprod_eq : q.eval x = x * (1 - x) * ∏ i : Fin r, (x - z i) := by
        simp [q, wPoly_eval, Polynomial.eval_mul, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_C]
      rw [hprod_eq, mul_left_comm]
      apply mul_pos hwx
      apply eval_sign_prod z (fun i => x - z i) j
      intro i
      have hi := hslab i
      split_ifs with h
      · simp only [h, ite_true] at hi; linarith
      · simp only [h, ite_false] at hi; linarith

end OMA.P_mo_395618_c2

/-! ### Main theorem assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_395618_c2.main := by
  open OMA.S_mo_395618_c2 OMA.P_mo_395618_c2 Polynomial in
  refine ⟨?_, ?_, ?_⟩
  · -- Conjunct 1: odd polynomials with f(0) = 0
    intro l f hf hf0
    by_cases hl : l = 0
    · subst hl
      have huniq_odd : ∀ p : Polynomial ℝ, p.natDegree ≤ 0 → OddPolynomial p → p = 0 := by
        intro p hd hodd
        have hc : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hd
        have h0 := (oddPoly_iff_even_coeff_zero p).mp hodd 0
        simp at h0
        rw [hc, h0, map_zero]
      have hbest0 : BestOdd 0 f 0 :=
        ⟨by simp, fun _ => by simp, fun q hq ho => by rw [huniq_odd q hq ho]⟩
      have heq0 : Equioscillates 1 (Set.Ioc (0 : ℝ) 1) f 0 := by
        obtain ⟨x, hxI, hx_eq⟩ := exists_eq_uniformError (p := (0 : Polynomial ℝ)) hf
        by_cases hE0 : uniformError f 0 = 0
        · refine ⟨1, fun _ => (1 / 2 : ℝ), Or.inl rfl, fun i j hij => by exfalso; omega,
            fun _ => ⟨by norm_num, by norm_num⟩, fun _ => ?_⟩
          have hle := abs_sub_eval_le_uniformError (p := (0 : Polynomial ℝ)) hf
            (show (1 / 2 : ℝ) ∈ I01 from ⟨by norm_num, by norm_num⟩)
          rw [hE0] at hle
          have hz : f (1 / 2) = 0 := by simpa using abs_nonpos_iff.mp hle
          simp only [Fin.eq_zero _, Polynomial.eval_zero, sub_zero, hE0]
          simpa [one_div] using hz
        · have hx_ne : x ≠ 0 := by
            rintro rfl
            simp [hf0] at hx_eq
            exact hE0 hx_eq.symm
          have hxS : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hxI.1 hx_ne.symm, hxI.2⟩
          by_cases hpos : 0 ≤ f x
          · refine ⟨1, fun _ => x, Or.inl rfl, fun i j hij => by exfalso; omega,
              fun _ => hxS, fun _ => ?_⟩
            simp only [Polynomial.eval_zero, sub_zero] at hx_eq ⊢
            rw [abs_of_nonneg hpos] at hx_eq
            simpa using hx_eq
          · push Not at hpos
            refine ⟨-1, fun _ => x, Or.inr rfl, fun i j hij => by exfalso; omega,
              fun _ => hxS, fun _ => ?_⟩
            simp only [Polynomial.eval_zero, sub_zero] at hx_eq ⊢
            rw [abs_of_neg hpos] at hx_eq
            simpa using hx_eq
      refine ⟨⟨0, hbest0, fun p hp => huniq_odd p hp.1 hp.2.1⟩, ?_⟩
      intro p hd hodd
      rw [huniq_odd p hd hodd]
      exact ⟨fun _ => heq0, fun _ => hbest0⟩
    · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl
      let H := oddHaar l hl1
      have hg_zero : ∀ x ∈ I01, x ∉ H.S → f x = 0 := by
        intro x hxI hxS
        have hx0 : x = 0 := by
          by_contra hne; exact hxS ⟨lt_of_le_of_ne hxI.1 (Ne.symm hne), hxI.2⟩
        rw [hx0, hf0]
      have hbest_eq : ∀ p : Polynomial ℝ, BestOdd l f p ↔ HaarBest H f p := fun p => by
        simp [BestOdd, HaarBest, H, oddHaar, oddSubmodule, and_assoc]
      obtain ⟨p0, hp0⟩ := haar_exists_best H hf
      refine ⟨⟨p0, (hbest_eq p0).mpr hp0, fun q hq => haar_unique_best H hf hg_zero ((hbest_eq q).mp hq) hp0⟩, ?_⟩
      intro p hd hodd
      rw [hbest_eq p]
      exact ⟨fun h => haar_equiosc_of_best H hf hg_zero h,
        fun h => haar_best_of_equiosc H hf ⟨hd, hodd⟩ h⟩
  · -- Conjunct 2: counterexample f = 1
    intro l hl
    have herr_ge_one : ∀ q : Polynomial ℝ, OddPolynomial q → 1 ≤ uniformError (fun _ => (1 : ℝ)) q := by
      intro q hodd
      have hq0 : q.eval 0 = 0 := by have := hodd 0; simp at this; linarith
      have h := abs_sub_eval_le_uniformError (f := fun _ => (1 : ℝ)) (p := q) continuousOn_const
        (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
      simpa [hq0] using h
    have herr_cX_eq_one : ∀ c : ℝ, 0 ≤ c → c ≤ 2 →
        uniformError (fun _ => (1 : ℝ)) (Polynomial.C c * Polynomial.X) = 1 := by
      intro c hc0 hc2
      apply le_antisymm
      · apply uniformError_le_of_forall
        intro x hx
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, abs_le]
        constructor <;> nlinarith [hx.1, hx.2]
      · exact herr_ge_one _ (fun x => by simp [Polynomial.eval_mul])
    refine ⟨?_, ?_⟩
    · intro c
      constructor
      · intro hb
        have hle := hb.2.2 0 (by simp) (fun _ => by simp)
        have he0 : uniformError (fun _ => (1 : ℝ)) 0 = 1 := by
          apply le_antisymm
          · apply uniformError_le_of_forall; intro _ _; norm_num
          · exact herr_ge_one 0 (fun _ => by simp)
        rw [he0] at hle
        have hx1 := abs_sub_eval_le_uniformError (f := fun _ => (1 : ℝ))
          (p := Polynomial.C c * Polynomial.X) continuousOn_const
          (Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one] at hx1
        have := abs_le.mp (hx1.trans hle)
        constructor <;> linarith
      · rintro ⟨hc0, hc2⟩
        refine ⟨?_, fun x => by simp [Polynomial.eval_mul], fun q _ hodd => ?_⟩
        · calc (Polynomial.C c * Polynomial.X).natDegree
              ≤ (Polynomial.C c).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
            _ ≤ 0 + 1 := by simp
            _ ≤ l := by omega
        · rw [herr_cX_eq_one c hc0 hc2]; exact herr_ge_one q hodd
    · intro x hx heq
      have h1 : uniformError (fun _ => (1 : ℝ)) (Polynomial.X : Polynomial ℝ) = 1 := by
        simpa using herr_cX_eq_one 1 (by norm_num) (by norm_num)
      rw [h1, Polynomial.eval_X] at heq
      rcases eq_or_eq_neg_of_abs_eq heq with h | h <;> linarith [hx.1, hx.2]
  · -- Conjunct 3: endpoint-interpolating polynomials, l ≥ 1
    intro l f hl hf
    let p₀ : Polynomial ℝ := Polynomial.C (f 0) + Polynomial.C (f 1 - f 0) * Polynomial.X
    let g : ℝ → ℝ := fun x => f x - p₀.eval x
    have hg_cont : ContinuousOn g I01 := hf.sub p₀.continuous.continuousOn
    have hp₀_deg : p₀.natDegree ≤ l := by
      calc p₀.natDegree
          ≤ max (Polynomial.C (f 0)).natDegree (Polynomial.C (f 1 - f 0) * Polynomial.X).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 0 ((Polynomial.C (f 1 - f 0)).natDegree + Polynomial.X.natDegree) :=
            max_le_max (by simp) Polynomial.natDegree_mul_le
        _ ≤ 1 := by simp [Polynomial.natDegree_X]
        _ ≤ l := hl
    have hp₀_interp : InterpEndpoints f p₀ := by
      constructor <;> simp [p₀, Polynomial.eval_add, Polynomial.eval_mul]
    have hg_zero : ∀ x ∈ I01, x ∉ Set.Ioo (0 : ℝ) 1 → g x = 0 := by
      intro x hxI hxS
      have h01 : x = 0 ∨ x = 1 := by
        by_contra hne; push Not at hne
        exact hxS ⟨lt_of_le_of_ne hxI.1 hne.1.symm, lt_of_le_of_ne hxI.2 hne.2⟩
      rcases h01 with rfl | rfl
      · simp [g, hp₀_interp.1]
      · simp [g, hp₀_interp.2]
    have hshift_iff : ∀ p : Polynomial ℝ,
        (p.natDegree ≤ l ∧ InterpEndpoints f p) ↔ p - p₀ ∈ interpSubmodule l := by
      intro p
      constructor
      · rintro ⟨hd, h0, h1⟩
        exact ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le hd hp₀_deg),
          by simp [Polynomial.eval_sub, h0, hp₀_interp.1],
          by simp [Polynomial.eval_sub, h1, hp₀_interp.2]⟩
      · rintro ⟨hd, h0, h1⟩
        refine ⟨?_, ?_, ?_⟩
        · have : p = (p - p₀) + p₀ := by ring
          rw [this]
          exact (Polynomial.natDegree_add_le _ _).trans (max_le hd hp₀_deg)
        · simp [Polynomial.eval_sub] at h0; linarith [hp₀_interp.1]
        · simp [Polynomial.eval_sub] at h1; linarith [hp₀_interp.2]
    by_cases hl1 : l = 1
    · subst hl1
      have huniq : ∀ p : Polynomial ℝ, p.natDegree ≤ 1 → InterpEndpoints f p → p = p₀ := by
        intro p hd ⟨h0, h1⟩
        have hq := (hshift_iff p).mp ⟨hd, h0, h1⟩
        obtain ⟨r, hr⟩ := dvd_wPoly_of_roots hq.2.1 hq.2.2
        have hr0 : r = 0 := by
          by_contra hne
          have hdeg := Polynomial.natDegree_mul wPoly_ne_zero hne
          rw [← hr, wPoly_natDegree] at hdeg
          have := hq.1; omega
        have : p - p₀ = 0 := by rw [hr, hr0, mul_zero]
        exact sub_eq_zero.mp this
      have hbest0 : BestInterp 1 f p₀ :=
        ⟨hp₀_deg, hp₀_interp, fun q hq hi => by rw [huniq q hq hi]⟩
      have heq0 : Equioscillates 1 (Set.Ioo (0 : ℝ) 1) f p₀ := by
        rw [← show p₀ + 0 = p₀ by simp, ← equiosc_sub_add]
        obtain ⟨x, hxI, hx_eq⟩ := exists_eq_uniformError (p := (0 : Polynomial ℝ)) hg_cont
        by_cases hE0 : uniformError g 0 = 0
        · refine ⟨1, fun _ => (1 / 2 : ℝ), Or.inl rfl, fun i j hij => by exfalso; omega,
            fun _ => ⟨by norm_num, by norm_num⟩, fun _ => ?_⟩
          have hle := abs_sub_eval_le_uniformError (p := (0 : Polynomial ℝ)) hg_cont
            (show (1 / 2 : ℝ) ∈ I01 from ⟨by norm_num, by norm_num⟩)
          rw [hE0] at hle
          have hz : g (1 / 2) = 0 := by simpa using abs_nonpos_iff.mp hle
          simp only [Fin.eq_zero _, Polynomial.eval_zero, sub_zero]
          simpa [g, one_div, hE0] using hz
        · have hxS : x ∈ Set.Ioo (0 : ℝ) 1 := by
            by_contra hnot
            have hz := hg_zero x hxI hnot
            simp [hz] at hx_eq
            exact hE0 hx_eq.symm
          by_cases hpos : 0 ≤ g x
          · refine ⟨1, fun _ => x, Or.inl rfl, fun i j hij => by exfalso; omega,
              fun _ => hxS, fun _ => ?_⟩
            simp only [Polynomial.eval_zero, sub_zero] at hx_eq ⊢
            rw [abs_of_nonneg hpos] at hx_eq
            simpa using hx_eq
          · push Not at hpos
            refine ⟨-1, fun _ => x, Or.inr rfl, fun i j hij => by exfalso; omega,
              fun _ => hxS, fun _ => ?_⟩
            simp only [Polynomial.eval_zero, sub_zero] at hx_eq ⊢
            rw [abs_of_neg hpos] at hx_eq
            dsimp only [g] at hx_eq
            simp only [Fin.eq_zero _, Fin.val_zero, pow_zero, mul_one, neg_one_mul]
            linarith
      refine ⟨⟨p₀, hbest0, fun p hp => huniq p hp.1 hp.2.1⟩, ?_⟩
      intro p hd hi
      rw [huniq p hd hi]
      exact ⟨fun _ => heq0, fun _ => hbest0⟩
    · have hl2 : 2 ≤ l := by omega
      let H := interpHaar l hl2
      have hH_V : H.V = interpSubmodule l := rfl
      have hH_S : H.S = Set.Ioo (0 : ℝ) 1 := rfl
      have hbest_iff : ∀ p : Polynomial ℝ, BestInterp l f p ↔ HaarBest H g (p - p₀) := by
        intro p
        constructor
        · rintro ⟨hd, hi, hmin⟩
          refine ⟨hH_V.symm ▸ (hshift_iff p).mp ⟨hd, hi⟩, fun q hq => ?_⟩
          have hp'_mem : (p₀ + q).natDegree ≤ l ∧ InterpEndpoints f (p₀ + q) :=
            (hshift_iff (p₀ + q)).mpr (by simpa [hH_V] using hq)
          have h := hmin (p₀ + q) hp'_mem.1 hp'_mem.2
          rw [uniformError_sub_add, uniformError_sub_add, show p₀ + (p - p₀) = p by ring]
          exact h
        · rintro ⟨hq, hmin⟩
          have hp_mem := (hshift_iff p).mpr (hH_V ▸ hq)
          refine ⟨hp_mem.1, hp_mem.2, fun p' hd' hi' => ?_⟩
          have h := hmin (p' - p₀) (hH_V.symm ▸ (hshift_iff p').mp ⟨hd', hi'⟩)
          rw [uniformError_sub_add, uniformError_sub_add,
            show p₀ + (p - p₀) = p by ring, show p₀ + (p' - p₀) = p' by ring] at h
          exact h
      obtain ⟨q0, hq0⟩ := haar_exists_best H hg_cont
      have hp0_best : BestInterp l f (p₀ + q0) := (hbest_iff (p₀ + q0)).mpr (by simpa using hq0)
      refine ⟨⟨p₀ + q0, hp0_best, fun p hp => ?_⟩, ?_⟩
      · have h := haar_unique_best H hg_cont (hH_S.symm ▸ hg_zero) ((hbest_iff p).mp hp) hq0
        exact eq_add_of_sub_eq' h
      · intro p hd hi
        rw [hbest_iff p]
        have heq_s : Equioscillates l (Set.Ioo (0 : ℝ) 1) f p ↔
            Equioscillates (H.m + 1) H.S g (p - p₀) := by
          have h1 : H.m + 1 = l := by simp [H, interpHaar]; omega
          rw [h1, hH_S]
          have h2 := equiosc_sub_add l (Set.Ioo (0 : ℝ) 1) f p₀ (p - p₀)
          rw [show p₀ + (p - p₀) = p by ring] at h2
          exact h2.symm
        rw [heq_s]
        exact ⟨fun h => haar_equiosc_of_best H hg_cont (hH_S.symm ▸ hg_zero) h,
          fun h => haar_best_of_equiosc H hg_cont (hH_V.symm ▸ (hshift_iff p).mp ⟨hd, hi⟩) h⟩
