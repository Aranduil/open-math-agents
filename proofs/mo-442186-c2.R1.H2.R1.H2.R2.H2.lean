import OMAReductions.R_mo_442186_c2_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Dirichlet polygon presentation of a torsion-free cocompact subgroup of `PSU(1, 1)` that is
symmetric under `z ↦ -z`.

* `polygon`: the extreme points of a finite symmetric planar set, in angular order (plane geometry
  of the polar dual of the Klein-model Dirichlet polygon).
* `pres`: side-pairing and vertex-cycle relations suffice, by descent on a generic height function.
* `mkAct`: transfer from `SL(2, ℂ)` to the hyperboloid model.
* `step`, `orb`, `reach`: vertex cycles; `final`: the antipodal fixed-point count.
-/

namespace OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H2
open Filter Topology

def dt (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im
def cr (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re
def Kp (S : Finset ℂ) (z : ℂ) : Prop := ∀ p ∈ S, dt z p ≤ 1
def Sd (S : Finset ℂ) (p : ℂ) : Prop := p ∈ S ∧ ∃ z, dt z p = 1 ∧ ∀ q ∈ S, q ≠ p → dt z q < 1
def Fl (S : Finset ℂ) (p q z : ℂ) : Prop :=
  p ∈ S ∧ q ∈ S ∧ Kp S z ∧ dt z p = 1 ∧ dt z q = 1 ∧ 0 < cr p q ∧
    ∀ r ∈ S, dt z r = 1 → 0 ≤ cr p r ∧ 0 ≤ cr r q

theorem perturb (S : Finset ℂ) (z d p : ℂ) (hz : dt z p = 1) (hd : dt d p = 0)
    (h : ∀ q ∈ S, q ≠ p → dt z q < 1 ∨ (dt z q = 1 ∧ dt d q < 0)) :
    ∃ z', dt z' p = 1 ∧ ∀ q ∈ S, q ≠ p → dt z' q < 1 := by
  have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ q ∈ S, q ≠ p → dt z q + e * dt d q < 1 := by
    rw [Filter.eventually_all_finset]
    intro q hq
    by_cases hqp : q = p
    · exact Eventually.of_forall fun e h => absurd hqp h
    rcases h q hq hqp with h1 | ⟨h1, h2⟩
    · have hc : Tendsto (fun e : ℝ => dt z q + e * dt d q) (𝓝[>] 0) (𝓝 (dt z q + 0 * dt d q)) := by
        apply Tendsto.mono_left _ nhdsWithin_le_nhds
        exact (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      have := hc.eventually (gt_mem_nhds (by linarith : dt z q + 0 * dt d q < 1))
      filter_upwards [this] with e he _ using he
    · filter_upwards [self_mem_nhdsWithin] with e he _
      have he' : (0:ℝ) < e := he
      nlinarith [mul_neg_of_pos_of_neg he' h2]
  obtain ⟨e, he⟩ := hev.exists
  refine ⟨z + e * d, ?_, fun q hq hqp => ?_⟩
  · simp only [dt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at *
    linear_combination hz + e * hd
  · have := he q hq hqp
    simp only [dt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at *
    linarith

theorem act_id (z r p : ℂ) (h1 : dt z r = 1) (h2 : dt z p = 1) :
    (z.re ^ 2 + z.im ^ 2) * cr r p = cr z p - cr z r := by
  simp only [dt, cr] at *
  linear_combination (z.re * p.im - z.im * p.re) * h1 - (z.re * r.im - z.im * r.re) * h2

theorem nz_of_act {z r : ℂ} (h1 : dt z r = 1) : 0 < z.re ^ 2 + z.im ^ 2 := by
  by_contra h
  have h2 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have h3 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  simp [dt, h2, h3] at h1

theorem eq_of_cr {z r p : ℂ} (h1 : dt z r = 1) (h2 : dt z p = 1) (h : cr r p = 0) : r = p := by
  have h3 := act_id z r p h1 h2
  have h4 := nz_of_act h1
  rw [h, mul_zero] at h3
  have e1 : (z.re ^ 2 + z.im ^ 2) * (r.re - p.re) = 0 := by
    simp only [dt, cr] at *
    linear_combination z.re * h1 - z.re * h2 - z.im * h3
  have e2 : (z.re ^ 2 + z.im ^ 2) * (r.im - p.im) = 0 := by
    simp only [dt, cr] at *
    linear_combination z.im * h1 - z.im * h2 + z.re * h3
  apply Complex.ext
  · have := (mul_eq_zero.1 e1).resolve_left h4.ne'; linarith
  · have := (mul_eq_zero.1 e2).resolve_left h4.ne'; linarith

theorem ccwmost (S : Finset ℂ) (z p0 : ℂ) (hz : Kp S z) (hp0 : p0 ∈ S) (h0 : dt z p0 = 1) :
    ∃ p, Sd S p ∧ dt z p = 1 ∧ ∀ r ∈ S, dt z r = 1 → 0 ≤ cr r p := by
  classical
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (S.filter fun r => dt z r = 1) (fun r => cr z r)
    ⟨p0, by simp [hp0, h0]⟩
  rw [Finset.mem_filter] at hp
  have hn := nz_of_act h0
  have hc : ∀ r ∈ S, dt z r = 1 → 0 ≤ cr r p := by
    intro r hr h1
    have h2 := hmax r (by simp [hr, h1])
    have h3 := act_id z r p h1 hp.2
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hn h]
  refine ⟨p, ⟨hp.1, ?_⟩, hp.2, hc⟩
  refine perturb S z ⟨-p.im, p.re⟩ p hp.2 (by simp [dt]; ring) ?_
  intro q hq hqp
  rcases (hz q hq).lt_or_eq with h | h
  · exact Or.inl h
  · right
    refine ⟨h, ?_⟩
    have h1 := hc q hq h
    have h2 : cr q p ≠ 0 := fun h3 => hqp (eq_of_cr h hp.2 h3)
    have h3 : 0 < cr q p := lt_of_le_of_ne h1 (Ne.symm h2)
    simp only [dt, cr] at *
    linarith

theorem next_ex (S : Finset ℂ) (hb : ∀ z, Kp S z → z.re ^ 2 + z.im ^ 2 < 1) (p : ℂ) (hp : Sd S p) :
    ∃ q z, Fl S p q z ∧ Sd S q := by
  classical
  obtain ⟨hpS, z0, h0, h1⟩ := hp
  have hp2 : 0 < p.re ^ 2 + p.im ^ 2 := by
    by_contra h
    have h2 : p.re = 0 := by nlinarith [sq_nonneg p.re, sq_nonneg p.im]
    have h3 : p.im = 0 := by nlinarith [sq_nonneg p.re, sq_nonneg p.im]
    simp [dt, h2, h3] at h0
  have hdt : ∀ (s : ℝ) (q : ℂ), dt (z0 + s * ⟨-p.im, p.re⟩) q = dt z0 q + s * cr p q := by
    intro s q
    simp only [dt, cr, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcpp : cr p p = 0 := by simp [cr]; ring
  have hle0 : ∀ q ∈ S, dt z0 q ≤ 1 := by
    intro q hq
    by_cases h : q = p
    · rw [h, h0]
    · exact (h1 q hq h).le
  have hne : (S.filter fun q => 0 < cr p q).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ q ∈ S, cr p q ≤ 0 := by
      intro q hq
      by_contra h
      push Not at h
      have : q ∈ S.filter fun q => 0 < cr p q := by simp [hq, h]
      rw [hemp] at this
      simp at this
    set n := p.re ^ 2 + p.im ^ 2
    set k := -z0.re * p.im + z0.im * p.re with hk
    set s := (|k| + n + 1) / n with hs
    have hs0 : 0 ≤ s := by positivity
    have hsn : s * n = |k| + n + 1 := by rw [hs]; field_simp
    have hK : Kp S (z0 + s * ⟨-p.im, p.re⟩) := by
      intro q hq
      rw [hdt]
      nlinarith [hle0 q hq, hall q hq, mul_nonneg hs0 (neg_nonneg.2 (hall q hq))]
    have h3 := hb _ hK
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at h3
    set a := z0.re + (s * -p.im - 0 * p.re)
    set b := z0.im + (s * p.re + 0 * -p.im)
    have h4 : -a * p.im + b * p.re = k + s * n := by simp only [a, b, k, n]; ring
    have h5 : n + 1 ≤ -a * p.im + b * p.re := by
      rw [h4, hsn]; linarith [neg_abs_le k]
    have h6 : (-a * p.im + b * p.re) ^ 2 ≤ (a ^ 2 + b ^ 2) * n := by
      simp only [n]; nlinarith [sq_nonneg (a * p.re + b * p.im)]
    nlinarith [mul_pos hp2 hp2, mul_lt_mul_of_pos_right h3 hp2]
  obtain ⟨q0, hq0, hmin⟩ := Finset.exists_min_image _ (fun q => (1 - dt z0 q) / cr p q) hne
  rw [Finset.mem_filter] at hq0
  set s := (1 - dt z0 q0) / cr p q0 with hs
  have hq0p : q0 ≠ p := by
    rintro rfl
    have := hq0.2
    rw [hcpp] at this
    exact lt_irrefl _ this
  have hs0 : 0 < s := div_pos (by linarith [h1 q0 hq0.1 hq0p]) hq0.2
  have hK : Kp S (z0 + s * ⟨-p.im, p.re⟩) := by
    intro q hq
    rw [hdt]
    rcases le_or_gt (cr p q) 0 with h | h
    · nlinarith [hle0 q hq, mul_nonneg hs0.le (neg_nonneg.2 h)]
    · have := hmin q (by simp [hq, h])
      have h2 := (le_div_iff₀ h).1 this
      linarith
  have hq0a : dt (z0 + s * ⟨-p.im, p.re⟩) q0 = 1 := by
    rw [hdt, hs]; field_simp [hq0.2.ne']; ring
  have hpa : dt (z0 + s * ⟨-p.im, p.re⟩) p = 1 := by rw [hdt, hcpp, h0]; ring
  obtain ⟨q, hqS, hqa, hqc⟩ := ccwmost S _ q0 hK hq0.1 hq0a
  have hpr : ∀ r ∈ S, dt (z0 + s * ⟨-p.im, p.re⟩) r = 1 → r ≠ p → 0 < cr p r := by
    intro r hr hra hrp
    rw [hdt] at hra
    have := h1 r hr hrp
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hs0.le (neg_nonneg.2 h)]
  have hqp : q ≠ p := by
    rintro rfl
    have h5 := hqc q0 hq0.1 hq0a
    have h6 := hq0.2
    simp only [cr] at h5 h6
    linarith
  refine ⟨q, _, ⟨hpS, hqS.1, hK, hpa, hqa, hpr q hqS.1 hqa hqp, fun r hr hra => ⟨?_, hqc r hr hra⟩⟩, hqS⟩
  by_cases h : r = p
  · rw [h, hcpp]
  · exact (hpr r hr hra h).le

theorem cr_comb (p q r z : ℂ) : cr p q * dt z r = cr r q * dt z p + cr p r * dt z q := by
  simp only [cr, dt]; ring

theorem side_gt (S : Finset ℂ) {p q r : ℂ} (hp : p ∈ S) (hq : q ∈ S) (hr : Sd S r)
    (h1 : 0 < cr p r) (h2 : 0 < cr r q) : cr p q < cr r q + cr p r := by
  obtain ⟨_, z, hz, hz2⟩ := hr
  have hpr : p ≠ r := by rintro rfl; simp only [cr] at h1; linarith
  have hqr : q ≠ r := by rintro rfl; simp only [cr] at h2; linarith
  have := cr_comb p q r z
  rw [hz] at this
  nlinarith [hz2 p hp hpr, hz2 q hq hqr, mul_lt_mul_of_pos_left (hz2 p hp hpr) h2,
    mul_lt_mul_of_pos_left (hz2 q hq hqr) h1]

theorem no_between (S : Finset ℂ) {p q r z : ℂ} (hf : Fl S p q z) (hr : Sd S r)
    (h1 : 0 < cr p r) (h2 : 0 < cr r q) : False := by
  obtain ⟨hp, hq, hK, ha, hb, hc, _⟩ := hf
  have h3 := side_gt S hp hq hr h1 h2
  have h4 := cr_comb p q r z
  rw [ha, hb] at h4
  nlinarith [hK r hr.1, mul_le_mul_of_nonneg_left (hK r hr.1) hc.le]

theorem contig (S : Finset ℂ) {p q r z : ℂ} (hp : p ∈ S) (hq : q ∈ S) (hr : Sd S r)
    (h0 : 0 < cr p q) (h1 : 0 < cr p r) (h2 : 0 < cr r q) (ha : 1 < dt z p) (hb : 1 < dt z q) :
    1 < dt z r := by
  have h3 := side_gt S hp hq hr h1 h2
  have h4 := cr_comb p q r z
  by_contra h
  push Not at h
  nlinarith [mul_lt_mul_of_pos_left ha h2, mul_lt_mul_of_pos_left hb h1,
    mul_le_mul_of_nonneg_left h h0.le]

theorem gen (S : Finset ℂ) (z : ℂ) (h : ∀ p, Sd S p → dt z p ≤ 1) : Kp S z := by
  classical
  by_contra hn
  unfold Kp at hn
  push Not at hn
  obtain ⟨q0, hq0, h0⟩ := hn
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image S (fun r => dt z r) ⟨q0, hq0⟩
  set M := dt z q with hM
  have hM1 : 1 < M := lt_of_lt_of_le h0 (hmax q0 hq0)
  have hdt : ∀ r, dt (((M⁻¹ : ℝ) : ℂ) * z) r = M⁻¹ * dt z r := by
    intro r
    simp only [dt, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hMi : 0 < M⁻¹ := by positivity
  have hMM : M⁻¹ * M = 1 := inv_mul_cancel₀ (by positivity)
  have hK : Kp S (((M⁻¹ : ℝ) : ℂ) * z) := by
    intro r hr
    rw [hdt]
    have := mul_le_mul_of_nonneg_left (hmax r hr) hMi.le
    linarith
  obtain ⟨p, hpS, hpa, _⟩ := ccwmost S _ q hK hq (by rw [hdt, ← hM, hMM])
  rw [hdt] at hpa
  have h3 := h p hpS
  have h4 : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM1
  nlinarith [mul_le_mul_of_nonneg_left h3 hMi.le]

theorem cr_sin (p q : ℂ) : cr p q = ‖p‖ * ‖q‖ * Real.sin (q.arg - p.arg) := by
  have h1 := Complex.norm_mul_cos_arg p
  have h2 := Complex.norm_mul_sin_arg p
  have h3 := Complex.norm_mul_cos_arg q
  have h4 := Complex.norm_mul_sin_arg q
  rw [Real.sin_sub]
  simp only [cr]
  rw [← h1, ← h2, ← h3, ← h4]
  ring

theorem cr_pos1 {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (0 < q.arg - p.arg ∧ q.arg - p.arg < Real.pi) ∨ q.arg - p.arg < -Real.pi) : 0 < cr p q := by
  rw [cr_sin]
  have h1 : 0 < ‖p‖ * ‖q‖ := by positivity
  apply mul_pos h1
  rcases h with ⟨h2, h3⟩ | h2
  · exact Real.sin_pos_of_pos_of_lt_pi h2 h3
  · rw [← Real.sin_add_two_pi]
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith [Complex.neg_pi_lt_arg q, Complex.arg_le_pi p]
    · linarith

theorem cr_pos2 {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (h : 0 < cr p q) :
    (0 < q.arg - p.arg ∧ q.arg - p.arg < Real.pi) ∨ q.arg - p.arg < -Real.pi := by
  rw [cr_sin] at h
  have h1 : 0 < ‖p‖ * ‖q‖ := by positivity
  have h2 : 0 < Real.sin (q.arg - p.arg) := (mul_pos_iff_of_pos_left h1).1 h
  by_contra hc
  push Not at hc
  obtain ⟨h3, h4⟩ := hc
  rcases le_or_gt (q.arg - p.arg) 0 with h5 | h5
  · linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le h5 h4]
  · have h6 := h3 h5
    have : 0 ≤ Real.sin (q.arg - p.arg - Real.pi) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Complex.arg_le_pi q, Complex.neg_pi_lt_arg p])
    rw [Real.sin_sub_pi] at this
    linarith

theorem polygon (S : Finset ℂ) (hb : ∀ z, Kp S z → z.re ^ 2 + z.im ^ 2 < 1)
    (hneg : ∀ p ∈ S, -p ∈ S) :
    ∃ (E : ℕ) (hE : 1 ≤ E) (P : Fin (2 * E) → ℂ), Function.Injective P ∧
      (∀ k, Sd S (P k)) ∧ (∀ p, Sd S p → ∃ k, P k = p) ∧
      (∀ k : Fin (2 * E), P ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩ = - P k) ∧
      (∀ k : Fin (2 * E), ∃ z, Fl S (P k) (P ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩) z) ∧
      (∀ z k l, k < l → 1 < dt z (P k) → 1 < dt z (P l) →
        (∀ i, k ≤ i → i ≤ l → 1 < dt z (P i)) ∨ (∀ i, i ≤ k ∨ l ≤ i → 1 < dt z (P i))) ∧
      (∀ z, (∀ k, dt z (P k) ≤ 1) → Kp S z) := by
  classical
  set T := S.filter (Sd S) with hT
  have memT : ∀ p, p ∈ T ↔ Sd S p := fun p => by
    rw [hT, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hnegT : ∀ p, Sd S p → Sd S (-p) := by
    rintro p ⟨hp, z, h1, h2⟩
    refine ⟨hneg p hp, -z, by simpa [dt] using h1, fun q hq hqp => ?_⟩
    have := h2 (-q) (hneg q hq) (fun h => hqp (by rw [← h, neg_neg]))
    simpa [dt] using this
  have hne0 : ∀ p, Sd S p → p ≠ 0 := by
    rintro p ⟨_, z, h1, _⟩ rfl
    simp [dt] at h1
  have hinj : ∀ p q, Sd S p → Sd S q → p.arg = q.arg → p = q := by
    intro p q hp hq h
    by_contra hpq
    obtain ⟨c, hc, hcq⟩ : ∃ c : ℝ, 0 < c ∧ p = c * q := by
      refine ⟨‖p‖ / ‖q‖, div_pos (norm_pos_iff.2 (hne0 p hp)) (norm_pos_iff.2 (hne0 q hq)), ?_⟩
      have := (Complex.arg_eq_arg_iff (hne0 p hp) (hne0 q hq)).1 h
      have hq' : ((‖p‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hne0 p hp)).ne'
      have hq'' : ((‖q‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hne0 q hq)).ne'
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff hq'] at this
      rw [div_mul_eq_mul_div, eq_div_iff hq'']
      linear_combination this
    have hd : ∀ z, dt z p = c * dt z q := by
      intro z; rw [hcq]
      simp only [dt, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    obtain ⟨hpS, z, h1, h2⟩ := hp
    obtain ⟨hqS, w, h3, h4⟩ := hq
    have h5 := h2 q hqS (Ne.symm hpq)
    have h6 := h4 p hpS hpq
    rw [hd] at h1 h6
    rw [h3] at h6
    nlinarith
  set Tm := T.filter (fun p => p.arg ≤ 0) with hTm
  set Θ := Tm.image Complex.arg with hΘ
  set E := Θ.card with hEdef
  have hTne : ∃ p, Sd S p := by
    by_contra h
    push Not at h
    have := hb 2 (gen S 2 fun p hp => absurd hp (h p))
    norm_num at this
  have hargneg : ∀ p : ℂ, p ≠ 0 → p.arg ≤ 0 → (-p).arg = p.arg + Real.pi := by
    intro p hp h
    rw [Complex.arg_neg_eq_arg_add_pi_iff]
    rcases h.lt_or_eq with h | h
    · exact Or.inl (Complex.arg_neg_iff.1 h)
    · rw [Complex.arg_eq_zero_iff] at h
      refine Or.inr ⟨h.2, lt_of_le_of_ne h.1 fun h1 => hp (Complex.ext h1.symm h.2)⟩
  have hargneg2 : ∀ p : ℂ, p ≠ 0 → 0 < p.arg → (-p).arg = p.arg - Real.pi := by
    intro p hp h
    rw [Complex.arg_neg_eq_arg_sub_pi_iff]
    by_cases h1 : 0 < p.im
    · exact Or.inl h1
    · right
      have h2 : p.im = 0 := le_antisymm (not_lt.1 h1) (Complex.arg_nonneg_iff.1 h.le)
      refine ⟨h2, ?_⟩
      by_contra h3
      push Not at h3
      exact h.ne' (Complex.arg_eq_zero_iff.2 ⟨h3, h2⟩)
  have hE : 1 ≤ E := by
    obtain ⟨p, hp⟩ := hTne
    apply Finset.card_pos.2
    rcases le_or_gt p.arg 0 with h | h
    · exact ⟨p.arg, Finset.mem_image_of_mem _ (by simp [hTm, memT, hp, h])⟩
    · refine ⟨(-p).arg, Finset.mem_image_of_mem _ ?_⟩
      rw [hTm, Finset.mem_filter, memT, hargneg2 p (hne0 p hp) h]
      exact ⟨hnegT p hp, by linarith [Complex.arg_le_pi p]⟩
  let e := Θ.orderEmbOfFin rfl
  have he : ∀ i, e i ∈ Θ := fun i => Finset.orderEmbOfFin_mem Θ rfl i
  have he2 : ∀ i, ∃ p, Sd S p ∧ p.arg = e i ∧ e i ≤ 0 := by
    intro i
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 (he i)
    rw [hTm, Finset.mem_filter, memT] at hp
    exact ⟨p, hp.1, hpe, hpe ▸ hp.2⟩
  choose f hf1 hf2 hf3 using he2
  let P : Fin (2 * E) → ℂ := fun k =>
    if h : k.1 < E then f ⟨k.1, h⟩ else - f ⟨k.1 - E, by have := k.2; omega⟩
  have hP1 : ∀ (k : Fin (2 * E)) (h : k.1 < E), P k = f ⟨k.1, h⟩ := fun k h => by simp [P, h]
  have hP2 : ∀ (k : Fin (2 * E)) (h : ¬ k.1 < E),
      P k = - f ⟨k.1 - E, by have := k.2; omega⟩ := fun k h => by simp [P, h]
  have hPS : ∀ k, Sd S (P k) := by
    intro k
    by_cases h : k.1 < E
    · rw [hP1 k h]; exact hf1 _
    · rw [hP2 k h]; exact hnegT _ (hf1 _)
  have hfneg : ∀ i, (-(f i)).arg = e i + Real.pi := by
    intro i
    rw [hargneg _ (hne0 _ (hf1 i)) (by rw [hf2]; exact hf3 i), hf2]
  have hmono : ∀ k l : Fin (2 * E), k < l → (P k).arg < (P l).arg := by
    intro k l hkl
    have hkl' : k.1 < l.1 := hkl
    by_cases h1 : k.1 < E
    · by_cases h2 : l.1 < E
      · rw [hP1 k h1, hP1 l h2, hf2, hf2]
        exact e.strictMono (by exact hkl')
      · rw [hP1 k h1, hP2 l h2, hf2, hfneg]
        have h3 := hf3 ⟨k.1, h1⟩
        have h4 := Complex.neg_pi_lt_arg (f ⟨l.1 - E, by have := l.2; omega⟩)
        rw [hf2] at h4
        linarith
    · have h2 : ¬ l.1 < E := by omega
      rw [hP2 k h1, hP2 l h2, hfneg, hfneg]
      have : e ⟨k.1 - E, by have := k.2; omega⟩ < e ⟨l.1 - E, by have := l.2; omega⟩ :=
        e.strictMono (by change k.1 - E < l.1 - E; omega)
      linarith
  have hsurj : ∀ p, Sd S p → ∃ k, P k = p := by
    intro p hp
    have key : ∀ q, Sd S q → q.arg ≤ 0 → ∃ i, f i = q := by
      intro q hq h
      have : q.arg ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by simp [hTm, memT, hq, h]))
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hinj _ _ (hf1 i) hq (by rw [hf2, hi])⟩
    rcases le_or_gt p.arg 0 with h | h
    · obtain ⟨i, hi⟩ := key p hp h
      exact ⟨⟨i.1, by have := i.2; omega⟩, by rw [hP1 _ i.2]; exact hi⟩
    · obtain ⟨i, hi⟩ := key (-p) (hnegT p hp) (by
        rw [hargneg2 p (hne0 p hp) h]; linarith [Complex.arg_le_pi p])
      refine ⟨⟨i.1 + E, by have := i.2; omega⟩, ?_⟩
      rw [hP2 _ (by simp)]
      have : (⟨i.1 + E - E, by have := i.2; omega⟩ : Fin E) = i := Fin.ext (by simp)
      simp only [this, hi, neg_neg]
  have hPinj : Function.Injective P := by
    intro k l h
    rcases lt_trichotomy k l with h1 | h1 | h1
    · exact absurd (hmono k l h1) (by rw [h]; exact lt_irrefl _)
    · exact h1
    · exact absurd (hmono l k h1) (by rw [h]; exact lt_irrefl _)
  have hP0 : ∀ k, P k ≠ 0 := fun k => hne0 _ (hPS k)
  have hrange : ∀ k l, (P l).arg - (P k).arg < 2 * Real.pi := fun k l => by
    linarith [Complex.neg_pi_lt_arg (P k), Complex.arg_le_pi (P l)]
  refine ⟨E, hE, P, hPinj, hPS, hsurj, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases h : k.1 < E
    · have h1 : (k.1 + E) % (2 * E) = k.1 + E := Nat.mod_eq_of_lt (by omega)
      rw [hP2 _ (by simp [h1]), hP1 k h]
      congr 2
      exact Fin.ext (by simp [h1])
    · have h1 : (k.1 + E) % (2 * E) = k.1 - E := by
        have := k.2
        rw [show k.1 + E = (k.1 - E) + 2 * E by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hP1 _ (by have := k.2; simp only [h1]; omega), hP2 k h, neg_neg]
      congr 1
      exact Fin.ext h1
  · intro k
    obtain ⟨q, z, hfl, hq⟩ := next_ex S hb (P k) (hPS k)
    obtain ⟨j, rfl⟩ := hsurj q hq
    refine ⟨z, ?_⟩
    have hc := cr_pos2 (hP0 k) (hP0 j) hfl.2.2.2.2.2.1
    have hj : (⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩ : Fin (2 * E)) = j := by
      by_contra hne
      set n : Fin (2 * E) := ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩ with hn
      apply no_between S hfl (hPS n)
      · -- cr (P k) (P n)
        apply cr_pos1 (hP0 _) (hP0 _)
        by_cases hlast : k.1 + 1 < 2 * E
        · have hn1 : n.1 = k.1 + 1 := by simp [hn, Nat.mod_eq_of_lt hlast]
          have hkn : k < n := by change k.1 < n.1; omega
          have h1 := hmono k n hkn
          left
          refine ⟨by linarith, ?_⟩
          rcases hc with ⟨h2, h3⟩ | h2
          · have hkj : k < j := by
              by_contra h
              rcases (not_lt.1 h).lt_or_eq with h | h
              · linarith [hmono j k h]
              · rw [h] at h2; linarith
            have hnj : n < j := by
              have h5 : k.1 < j.1 := hkj
              have h6 : n.1 ≠ j.1 := fun h => hne (Fin.ext h)
              change n.1 < j.1; omega
            linarith [hmono n j hnj]
          · linarith [hrange j n]
        · have hk1 : k.1 + 1 = 2 * E := by have := k.2; omega
          have hn1 : n.1 = 0 := by simp [hn, hk1]
          right
          have hnj : n < j := by
            have h6 : n.1 ≠ j.1 := fun h => hne (Fin.ext h)
            change n.1 < j.1; omega
          have h1 := hmono n j hnj
          rcases hc with ⟨h2, h3⟩ | h2
          · exfalso
            have : j ≤ k := by change j.1 ≤ k.1; have := j.2; omega
            rcases this.lt_or_eq with h | h
            · linarith [hmono j k h]
            · rw [h] at h2; linarith
          · linarith
      · apply cr_pos1 (hP0 _) (hP0 _)
        by_cases hlast : k.1 + 1 < 2 * E
        · have hn1 : n.1 = k.1 + 1 := by simp [hn, Nat.mod_eq_of_lt hlast]
          have hkn : k < n := by change k.1 < n.1; omega
          have h1 := hmono k n hkn
          rcases hc with ⟨h2, h3⟩ | h2
          · have hkj : k < j := by
              by_contra h
              rcases (not_lt.1 h).lt_or_eq with h | h
              · linarith [hmono j k h]
              · rw [h] at h2; linarith
            have hnj : n < j := by
              have h5 : k.1 < j.1 := hkj
              have h6 : n.1 ≠ j.1 := fun h => hne (Fin.ext h)
              change n.1 < j.1; omega
            left
            exact ⟨by linarith [hmono n j hnj], by linarith⟩
          · right; linarith
        · have hk1 : k.1 + 1 = 2 * E := by have := k.2; omega
          have hn1 : n.1 = 0 := by simp [hn, hk1]
          have hnj : n < j := by
            have h6 : n.1 ≠ j.1 := fun h => hne (Fin.ext h)
            change n.1 < j.1; omega
          have h1 := hmono n j hnj
          left
          rcases hc with ⟨h2, h3⟩ | h2
          · exfalso
            have : j ≤ k := by change j.1 ≤ k.1; have := j.2; omega
            rcases this.lt_or_eq with h | h
            · linarith [hmono j k h]
            · rw [h] at h2; linarith
          · exact ⟨by linarith, by linarith [hrange n k]⟩
    rw [hj]; exact hfl
  · intro z k l hkl hk hl
    have h1 := hmono k l hkl
    rcases lt_trichotomy ((P l).arg - (P k).arg) Real.pi with h2 | h2 | h2
    · left
      intro i hki hil
      rcases hki.lt_or_eq with hki | rfl
      swap; · exact hk
      rcases hil.lt_or_eq with hil | rfl
      swap; · exact hl
      have h3 := hmono _ _ hki
      have h4 := hmono _ _ hil
      exact contig S (hPS k).1 (hPS l).1 (hPS i)
        (cr_pos1 (hP0 _) (hP0 _) (Or.inl ⟨by linarith, by linarith⟩))
        (cr_pos1 (hP0 _) (hP0 _) (Or.inl ⟨by linarith, by linarith⟩))
        (cr_pos1 (hP0 _) (hP0 _) (Or.inl ⟨by linarith, by linarith⟩)) hk hl
    · exfalso
      have h3 : cr (P k) (P l) = 0 := by rw [cr_sin, h2, Real.sin_pi, mul_zero]
      have h4 : (P l) = -(P k) ∨ True := Or.inr trivial
      have e1 := Complex.norm_mul_cos_arg (P k)
      have e2 := Complex.norm_mul_sin_arg (P k)
      have e3 := Complex.norm_mul_cos_arg (P l)
      have e4 := Complex.norm_mul_sin_arg (P l)
      rw [show (P l).arg = (P k).arg + Real.pi by linarith, Real.cos_add_pi] at e3
      rw [show (P l).arg = (P k).arg + Real.pi by linarith, Real.sin_add_pi] at e4
      have a1 : 0 < ‖P k‖ := norm_pos_iff.2 (hP0 k)
      have a2 : 0 < ‖P l‖ := norm_pos_iff.2 (hP0 l)
      simp only [dt] at hk hl
      rw [← e1, ← e2] at hk
      rw [← e3, ← e4] at hl
      set c := z.re * Real.cos (P k).arg + z.im * Real.sin (P k).arg with hcdef
      have b1 : 1 < ‖P k‖ * c := by rw [hcdef]; linarith
      have b2 : 1 < ‖P l‖ * (-c) := by rw [hcdef]; linarith
      have b3 : 0 < c := by
        by_contra h; push Not at h; nlinarith [mul_nonneg a1.le (neg_nonneg.2 h)]
      nlinarith [mul_pos a2 b3]
    · right
      intro i hi
      have hlk : 0 < cr (P l) (P k) := cr_pos1 (hP0 _) (hP0 _) (Or.inr (by linarith))
      rcases hi with hi | hi
      · rcases hi.lt_or_eq with hi | rfl
        swap; · exact hk
        have h3 := hmono _ _ hi
        exact contig S (hPS l).1 (hPS k).1 (hPS i) hlk
          (cr_pos1 (hP0 _) (hP0 _) (Or.inr (by linarith)))
          (cr_pos1 (hP0 _) (hP0 _) (Or.inl ⟨by linarith, by linarith [hrange i l]⟩)) hl hk
      · rcases hi.lt_or_eq with hi | rfl
        swap; · exact hl
        have h3 := hmono _ _ hi
        exact contig S (hPS l).1 (hPS k).1 (hPS i) hlk
          (cr_pos1 (hP0 _) (hP0 _) (Or.inl ⟨by linarith, by linarith [hrange k i]⟩))
          (cr_pos1 (hP0 _) (hP0 _) (Or.inr (by linarith))) hl hk
  · intro z h
    apply gen
    intro p hp
    obtain ⟨k, rfl⟩ := hsurj p hp
    exact h k
/-- products along an orbit -/
def cyc {M ι : Type*} [Monoid M] (f : ι → M) (σ : ι → ι) (k : ι) : ℕ → M
  | 0 => 1
  | j + 1 => cyc f σ k j * f (σ^[j] k)

theorem cyc_ofFn {M ι : Type*} [Monoid M] (f : ι → M) (σ : ι → ι) (k : ι) (n : ℕ) :
    (List.ofFn fun i : Fin n => f (σ^[i.1] k)).prod = cyc f σ k n := by
  induction n with
  | zero => simp [cyc]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.prod_cons, List.prod_nil, mul_one]
    rw [ih, cyc]

theorem cyc_map {M N ι : Type*} [Monoid M] [Monoid N] (F : M →* N) (f : ι → M) (σ : ι → ι) (k : ι)
    (n : ℕ) : F (cyc f σ k n) = cyc (fun i => F (f i)) σ k n := by
  induction n with
  | zero => simp [cyc]
  | succ n ih => rw [cyc, cyc, map_mul, ih]

inductive Rch {G R ι : Type*} [Group G] [Group R] (h : G → ℝ) (γ : ι → G) (X : ι → R) (g0 : G) :
    G → R → Prop
  | base : Rch h γ X g0 g0 1
  | step (g : G) (k : ι) (x : R) : h (g * γ k) < h g → Rch h γ X g0 (g * γ k) x →
      Rch h γ X g0 g (x * (X k)⁻¹)

theorem pres {G : Type*} [Group G] {E : ℕ} (hE : 1 ≤ E) (sp : Fin (2 * E) → Fin (2 * E))
    (γ : Fin (2 * E) → G)
    (nxt σ : Fin (2 * E) → Fin (2 * E))
    (hnxt : nxt = fun k => ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩)
    (hσ : σ = fun k => nxt (sp k))
    (rels : Set (FreeGroup (Fin (2 * E))))
    (hrels : rels = { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (sp k)) ∨
          (∃ k : Fin (2 * E), w = (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
            FreeGroup.of (σ^[i.1] k)).prod) })
    (hsp : ∀ k, sp (sp k) = k) (hγ1 : ∀ k, γ k ≠ 1) (hinv : ∀ k, γ k * γ (sp k) = 1)
    (hcyc : ∀ k, cyc γ σ k (Function.minimalPeriod σ k) = 1)
    (h : G → ℝ) (hfin : ∀ M, {g | h g ≤ M}.Finite) (hinj : Function.Injective h)
    (hdesc : ∀ g g', h g' < h g → ∃ k, h (g * γ k) < h g)
    (hvert : ∀ g k, h (g * γ k) < h g → h (g * γ (nxt k)) < h g → ∀ j, 0 < j →
      j < Function.minimalPeriod σ (nxt k) → h (g * cyc γ σ (nxt k) j) < h g)
    (hcont : ∀ g k l, k < l → h (g * γ k) < h g → h (g * γ l) < h g →
      (∀ i, k ≤ i → i ≤ l → h (g * γ i) < h g) ∨ (∀ i, i ≤ k ∨ l ≤ i → h (g * γ i) < h g)) :
    Nonempty (G ≃* PresentedGroup rels) := by
  classical
  let X : Fin (2 * E) → PresentedGroup rels := fun k => PresentedGroup.of k
  have hXinv : ∀ k, X k * X (sp k) = 1 := by
    intro k
    have h1 : PresentedGroup.mk rels (FreeGroup.of k * FreeGroup.of (sp k)) = 1 :=
      PresentedGroup.one_of_mem (by rw [hrels]; exact Or.inl ⟨k, rfl⟩)
    rw [map_mul] at h1
    exact h1
  have hXcyc : ∀ k, cyc X σ k (Function.minimalPeriod σ k) = 1 := by
    intro k
    have h1 : PresentedGroup.mk rels ((List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
            FreeGroup.of (σ^[i.1] k)).prod) = 1 :=
      PresentedGroup.one_of_mem (by rw [hrels]; exact Or.inr ⟨k, rfl⟩)
    rw [cyc_ofFn (fun k => FreeGroup.of k) σ k, cyc_map] at h1
    exact h1
  have hnxtinj : Function.Injective nxt := by
    apply Finite.injective_iff_surjective.2
    intro j
    by_cases hj : j.1 = 0
    · refine ⟨⟨2 * E - 1, by omega⟩, ?_⟩
      rw [hnxt]; apply Fin.ext
      simp only [hj]
      rw [show 2 * E - 1 + 1 = 2 * E by omega, Nat.mod_self]
    · refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, ?_⟩
      rw [hnxt]; apply Fin.ext
      simp only
      rw [show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
  have hspinj : Function.Injective sp := fun a b hab => by rw [← hsp a, hab, hsp]
  have hσinj : Function.Injective σ := by
    rw [hσ]; exact hnxtinj.comp hspinj
  have hper : ∀ k, 0 < Function.minimalPeriod σ k := fun k =>
    Function.minimalPeriod_pos_of_mem_periodicPts (hσinj.mem_periodicPts k)
  -- strong induction on h
  have wf : ∀ (Q : G → Prop), (∀ g, (∀ g', h g' < h g → Q g') → Q g) → ∀ g, Q g := by
    intro Q hQ
    have : ∀ n : ℕ, ∀ g, (hfin (h g)).toFinset.card ≤ n → Q g := by
      intro n
      induction n with
      | zero =>
        intro g hg
        have : g ∈ (hfin (h g)).toFinset := by simp
        have := Finset.card_pos.2 ⟨g, this⟩
        omega
      | succ n ih =>
        intro g hg
        apply hQ
        intro g' hg'
        apply ih
        have : (hfin (h g')).toFinset ⊂ (hfin (h g)).toFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨g, by simp, by simpa using hg'⟩
          · intro a ha
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha ⊢
            linarith
        have := Finset.card_lt_card this
        omega
    exact fun g => this _ g le_rfl
  obtain ⟨g0, hg0⟩ : ∃ g0, ∀ g, h g0 ≤ h g := by
    by_contra hc
    push Not at hc
    exact wf (fun _ => False) (fun g hg => by obtain ⟨g', hg'⟩ := hc g; exact hg g' hg') 1
  let R := Rch h γ X g0
  have hγsp : ∀ k, γ (sp k) = (γ k)⁻¹ := fun k => eq_inv_of_mul_eq_one_right (hinv k)
  have hXsp : ∀ k, X (sp k) = (X k)⁻¹ := fun k => eq_inv_of_mul_eq_one_right (hXinv k)
  -- one-step transport
  have K : ∀ g k x, (∃! y, R (g * γ k) y) → (∃! y, R g y) → R g x → R (g * γ k) (x * X k) := by
    intro g k x h1 h2 hx
    have hne : h (g * γ k) ≠ h g := fun he => hγ1 k (by simpa using hinj he)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨y, hy, _⟩ := h1
      have h3 : R g (y * (X k)⁻¹) := Rch.step g k y hlt hy
      have := h2.unique hx h3
      rw [this, inv_mul_cancel_right]; exact hy
    · have h3 : g * γ k * γ (sp k) = g := by rw [mul_assoc, hinv, mul_one]
      have h4 : R (g * γ k) (x * (X (sp k))⁻¹) :=
        Rch.step (g * γ k) (sp k) x (by rw [h3]; exact hgt) (by rw [h3]; exact hx)
      rw [hXsp, inv_inv] at h4; exact h4
  have main : ∀ g, ∃! x, R g x := by
    apply wf
    intro g ih
    by_cases hmin : g = g0
    · subst hmin
      refine ⟨1, Rch.base, ?_⟩
      intro y hy
      cases hy with
      | base => rfl
      | step _ k x h1 h2 => exact absurd h1 (not_lt.2 (hg0 _))
    -- relation between descents
    have adj : ∀ k, h (g * γ k) < h g → h (g * γ (nxt k)) < h g → ∀ x y, R (g * γ k) x →
        R (g * γ (nxt k)) y → x * (X k)⁻¹ = y * (X (nxt k))⁻¹ := by
      intro k h1 h2 x y hx hy
      set k' := nxt k with hk'
      set m := Function.minimalPeriod σ k' with hm
      have hv : ∀ j, 0 < j → j < m → h (g * cyc γ σ k' j) < h g := hvert g k h1 h2
      have hm0 := hper k'
      have hstep : ∀ j, j + 1 < m → R (g * cyc γ σ k' (j + 1)) (y * (X k')⁻¹ * cyc X σ k' (j + 1)) := by
        intro j
        induction j with
        | zero =>
          intro _
          simp only [cyc, one_mul, Function.iterate_zero, id, zero_add, inv_mul_cancel_right]
          exact hy
        | succ j ihj =>
          intro hj
          have h3 := ihj (by omega)
          have e1 : g * cyc γ σ k' (j + 1 + 1) = g * cyc γ σ k' (j + 1) * γ (σ^[j + 1] k') := by
            rw [mul_assoc]; rfl
          have e2 : y * (X k')⁻¹ * cyc X σ k' (j + 1 + 1) =
              y * (X k')⁻¹ * cyc X σ k' (j + 1) * X (σ^[j + 1] k') := by
            rw [mul_assoc _ _ (X (σ^[j + 1] k'))]; rfl
          rw [e1, e2]
          apply K _ _ _ _ _ h3
          · rw [← e1]
            exact ih _ (hv (j + 1 + 1) (by omega) hj)
          · exact ih _ (hv (j + 1) (by omega) (by omega))
      have hlast : sp (σ^[m - 1] k') = k := by
        apply hnxtinj
        have : σ (σ^[m - 1] k') = k' := by
          rw [← Function.iterate_succ_apply' σ (m - 1) k', show (m - 1).succ = m by omega]
          exact Function.iterate_minimalPeriod
        rw [hσ] at this
        rw [hσ]
        exact this
      have hl2 : σ^[m - 1] k' = sp k := by rw [← hlast, hsp]
      have c1 : cyc γ σ k' (m - 1) = γ k := by
        have := hcyc k'
        rw [← hm, show m = m - 1 + 1 by omega, cyc, hl2, hγsp] at this
        exact mul_inv_eq_one.1 this
      have c2 : cyc X σ k' (m - 1) = X k := by
        have := hXcyc k'
        rw [← hm, show m = m - 1 + 1 by omega, cyc, hl2, hXsp] at this
        exact mul_inv_eq_one.1 this
      have hm1 : m - 1 ≠ 0 := by
        intro h0
        rw [h0] at c1
        exact hγ1 k c1.symm
      have h5 := hstep (m - 1 - 1) (by omega)
      rw [show m - 1 - 1 + 1 = m - 1 by omega, c1, c2] at h5
      have := (ih _ h1).unique hx h5
      rw [this, mul_inv_cancel_right]
    let rel : Fin (2 * E) → Fin (2 * E) → Prop := fun k l => ∀ x y, R (g * γ k) x →
      R (g * γ l) y → x * (X k)⁻¹ = y * (X l)⁻¹
    have rrefl : ∀ k, h (g * γ k) < h g → rel k k := by
      intro k hk x y hx hy
      rw [(ih _ hk).unique hx hy]
    have rtrans : ∀ k l m, h (g * γ l) < h g → rel k l → rel l m → rel k m := by
      intro k l m hl h1 h2 x z hx hz
      obtain ⟨y, hy, _⟩ := ih _ hl
      rw [h1 x y hx hy, h2 y z hy hz]
    have rsymm : ∀ k l, rel k l → rel l k := fun k l h1 x y hx hy => (h1 y x hy hx).symm
    have arc : ∀ (k : Fin (2 * E)) (n : ℕ) (hn : k.1 + n < 2 * E),
        (∀ i : Fin (2 * E), k.1 ≤ i.1 → i.1 ≤ k.1 + n → h (g * γ i) < h g) →
        rel k ⟨k.1 + n, hn⟩ := by
      intro k n
      induction n with
      | zero => intro hn hD; exact rrefl k (hD k le_rfl (by omega))
      | succ n ihn =>
        intro hn hD
        have h1 := ihn (by omega) (fun i h1 h2 => hD i h1 (by omega))
        have h2 : nxt ⟨k.1 + n, by omega⟩ = ⟨k.1 + (n + 1), hn⟩ := by
          rw [hnxt]; apply Fin.ext
          simp only
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        refine rtrans _ _ _ (hD ⟨k.1 + n, by omega⟩ (by simp) (by simp)) h1 ?_
        have h3 := adj ⟨k.1 + n, by omega⟩ (hD _ (by simp) (by simp))
          (by rw [h2]; exact hD _ (by simp) (by simp))
        rw [h2] at h3
        exact h3
    have rlt : ∀ k l, k < l → h (g * γ k) < h g → h (g * γ l) < h g → rel k l := by
      intro k l hkl hk hl
      have hkl' : k.1 < l.1 := hkl
      rcases hcont g k l hkl hk hl with hD | hD
      · have := arc k (l.1 - k.1) (by have := l.2; omega) (fun i h1 h2 => hD i h1 (by
          change i.1 ≤ l.1; omega))
        have h2 : (⟨k.1 + (l.1 - k.1), by have := l.2; omega⟩ : Fin (2 * E)) = l :=
          Fin.ext (by simp only; omega)
        rwa [h2] at this
      · apply rsymm
        have hl2 := l.2
        have a1 := arc l (2 * E - 1 - l.1) (by omega) (fun i h1 h2 => hD i (Or.inr h1))
        have a2 := arc ⟨0, by omega⟩ k.1 (by simp) (fun i h1 h2 => hD i (Or.inl (by
          change i.1 ≤ k.1; simpa using h2)))
        have e1 : (⟨l.1 + (2 * E - 1 - l.1), by omega⟩ : Fin (2 * E)) = ⟨2 * E - 1, by omega⟩ :=
          Fin.ext (by simp only; omega)
        have e2 : (⟨0 + k.1, by simp⟩ : Fin (2 * E)) = k := Fin.ext (by simp)
        have e3 : nxt ⟨2 * E - 1, by omega⟩ = ⟨0, by omega⟩ := by
          rw [hnxt]; apply Fin.ext
          simp only
          rw [show 2 * E - 1 + 1 = 2 * E by omega, Nat.mod_self]
        have d1 : h (g * γ ⟨2 * E - 1, by omega⟩) < h g :=
          hD _ (Or.inr (by change l.1 ≤ 2 * E - 1; omega))
        have d2 : h (g * γ ⟨0, by omega⟩) < h g := hD _ (Or.inl (by change 0 ≤ k.1; omega))
        have a3 := adj ⟨2 * E - 1, by omega⟩ d1 (by rw [e3]; exact d2)
        rw [e3] at a3
        rw [e1] at a1
        simp only [e2] at a2
        exact rtrans _ _ _ d2 (rtrans _ _ _ d1 a1 a3) a2
    have rall : ∀ k l, h (g * γ k) < h g → h (g * γ l) < h g → rel k l := by
      intro k l hk hl
      rcases lt_trichotomy k l with h1 | h1 | h1
      · exact rlt k l h1 hk hl
      · subst h1; exact rrefl k hk
      · exact rsymm _ _ (rlt l k h1 hl hk)
    have hlt : h g0 < h g := lt_of_le_of_ne (hg0 g) fun he => hmin (hinj he).symm
    obtain ⟨k, hk⟩ := hdesc g g0 hlt
    obtain ⟨x, hx, _⟩ := ih _ hk
    refine ⟨x * (X k)⁻¹, Rch.step g k x hk hx, ?_⟩
    intro y hy
    cases hy with
    | base => exact absurd rfl hmin
    | step _ l x' h1 h2 => exact rall l k h1 hk x' x h2 hx
  choose ψ hψ hψu using main
  have hψγ : ∀ g k, ψ (g * γ k) = ψ g * X k := fun g k =>
    (hψu _ _ (K g k _ ⟨_, hψ _, hψu _⟩ ⟨_, hψ _, hψu _⟩ (hψ g))).symm
  let φ : PresentedGroup rels →* G := PresentedGroup.toGroup (f := γ) (by
    intro r hr
    rw [hrels] at hr
    rcases hr with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [hinv]
    · rw [cyc_ofFn (fun k => FreeGroup.of k) σ k, cyc_map]
      simpa using hcyc k)
  have hφ : ∀ k, φ (X k) = γ k := fun k => PresentedGroup.toGroup.of _
  have hψφ0 : ∀ x : FreeGroup (Fin (2 * E)), ∀ g, ψ (g * φ (PresentedGroup.mk rels x)) =
      ψ g * PresentedGroup.mk rels x := by
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => intro g; simp
    | of k => intro g; have := hψγ g k; rw [← hφ] at this; exact this
    | inv_of k _ =>
      intro g
      have h1 := hψγ (g * (γ k)⁻¹) k
      rw [inv_mul_cancel_right, ← hφ] at h1
      rw [map_inv, map_inv]
      change ψ (g * (φ (X k))⁻¹) = ψ g * (X k)⁻¹
      rw [h1, mul_inv_cancel_right]
    | mul a b ha hb =>
      intro g
      rw [map_mul, map_mul, ← mul_assoc, hb, ha, mul_assoc]
  have hψφ : ∀ x : PresentedGroup rels, ∀ g, ψ (g * φ x) = ψ g * x := by
    intro x
    obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective rels x
    exact hψφ0 x
  have hinjφ : Function.Injective φ := by
    intro x y hxy
    have h1 := hψφ x 1
    have h2 := hψφ y 1
    rw [hxy, h2] at h1
    exact (mul_left_cancel h1).symm
  have hreach : ∀ g, ∃ x, g = g0 * φ x := by
    apply wf
    intro g ih
    by_cases hmin : g = g0
    · exact ⟨1, by rw [map_one, mul_one, hmin]⟩
    · obtain ⟨k, hk⟩ := hdesc g g0 (lt_of_le_of_ne (hg0 g) fun he => hmin (hinj he).symm)
      obtain ⟨x, hx⟩ := ih _ hk
      refine ⟨x * (X k)⁻¹, ?_⟩
      rw [map_mul, map_inv, hφ, ← mul_assoc, ← hx, mul_inv_cancel_right]
  have hsurjφ : Function.Surjective φ := by
    intro g
    obtain ⟨x0, h0⟩ := hreach 1
    obtain ⟨x, hx⟩ := hreach g
    refine ⟨x0⁻¹ * x, ?_⟩
    rw [map_mul, map_inv, hx, ← eq_inv_of_mul_eq_one_left h0.symm]
  exact ⟨(MulEquiv.ofBijective φ ⟨hinjφ, hsurjφ⟩).symm⟩
abbrev V := ℝ × ℝ × ℝ
def fm (v w : V) : ℝ := v.1 * w.1 - v.2.1 * w.2.1 - v.2.2 * w.2.2
def Jj (v : V) : V := (v.1, -v.2.1, -v.2.2)
def e0 : V := (1, 0, 0)
def dd (v x y : V) : ℝ := v.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1) - v.2.1 * (x.1 * y.2.2 - x.2.2 * y.1)
  + v.2.2 * (x.1 * y.2.1 - x.2.1 * y.1)
def HH (v : V) : Prop := 0 < v.1 ∧ fm v v = 1

structure Act (G : Type*) [Group G] where
  ρ : G → V →ₗ[ℝ] V
  mul : ∀ g h v, ρ (g * h) v = ρ g (ρ h v)
  one : ∀ v, ρ 1 v = v
  form : ∀ g v x, fm (ρ g v) (ρ g x) = fm v x
  det : ∀ g v x y, dd (ρ g v) (ρ g x) (ρ g y) = dd v x y
  pos : ∀ g v, 0 < v.1 → 0 ≤ fm v v → 0 < (ρ g v).1
  fin : ∀ M : ℝ, {g | (ρ g e0).1 ≤ M}.Finite
  tf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g
  w : G → G
  hw : ∀ g v, ρ (w g) v = Jj (ρ g (Jj v))
  bdd : ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ ∀ y : V, y.1 = 1 → y.2.1 ^ 2 + y.2.2 ^ 2 < 1 →
    (∀ g, y.1 ≤ fm y (ρ g e0)) → y.2.1 ^ 2 + y.2.2 ^ 2 ≤ R
  fix : ∃ y1, HH y1 ∧ (∃ h, ρ h y1 = Jj y1) ∧ (∀ g, ρ g y1 ≠ e0) ∧
    ∀ y, HH y → (∃ h, ρ h y = Jj y) → (∃ g, ρ g y = e0) ∨ ∃ g, ρ g y = y1

def rho (a b : ℂ) : V →ₗ[ℝ] V where
  toFun v := (v.1 * (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2)
      + 2 * ((a.re * b.re + a.im * b.im) * v.2.1 - (a.im * b.re - a.re * b.im) * v.2.2),
    2 * (a.re * b.re - a.im * b.im) * v.1 + (a.re ^ 2 - a.im ^ 2) * v.2.1 - 2 * a.re * a.im * v.2.2
      + (b.re ^ 2 - b.im ^ 2) * v.2.1 + 2 * b.re * b.im * v.2.2,
    2 * (a.re * b.im + a.im * b.re) * v.1 + (a.re ^ 2 - a.im ^ 2) * v.2.2 + 2 * a.re * a.im * v.2.1
      + 2 * b.re * b.im * v.2.1 - (b.re ^ 2 - b.im ^ 2) * v.2.2)
  map_add' v x := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

theorem rho_neg (a b : ℂ) : rho (-a) (-b) = rho a b := by
  ext v <;> simp [rho]

theorem rho_mul (a b c d : ℂ) (v : V) :
    rho (a * c + b * star d) (a * d + b * star c) v = rho a b (rho c d v) := by
  ext <;> simp [rho] <;> ring

theorem rho_form (a b : ℂ) (h : a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2) = 1) (v x : V) :
    fm (rho a b v) (rho a b x) = fm v x := by
  have h2 : (a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2)) ^ 2 = 1 := by rw [h]; ring
  simp only [fm, rho, LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination (v.1 * x.1 - v.2.1 * x.2.1 - v.2.2 * x.2.2) * h2

theorem rho_det (a b : ℂ) (h : a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2) = 1) (v x y : V) :
    dd (rho a b v) (rho a b x) (rho a b y) = dd v x y := by
  have h2 : (a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2)) ^ 3 = 1 := by rw [h]; ring
  have key : dd (rho a b v) (rho a b x) (rho a b y) =
      (a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2)) ^ 3 * dd v x y := by
    simp only [dd, rho, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [key, h2, one_mul]

theorem rho_pos (a b : ℂ) (h : a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2) = 1) (v : V)
    (h0 : 0 < v.1) (h1 : 0 ≤ fm v v) : 0 < (rho a b v).1 := by
  simp only [fm] at h1
  simp only [rho, LinearMap.coe_mk, AddHom.coe_mk]
  set A := a.re ^ 2 + a.im ^ 2 with hA
  set B := b.re ^ 2 + b.im ^ 2 with hB
  set m := (a.re * b.re + a.im * b.im) * v.2.1 - (a.im * b.re - a.re * b.im) * v.2.2 with hm
  have hB0 : 0 ≤ B := by positivity
  have h2 : m ^ 2 ≤ (A * B) * (v.1 ^ 2) := by
    have h3 : m ^ 2 ≤ (A * B) * (v.2.1 ^ 2 + v.2.2 ^ 2) := by
      have : (A * B) * (v.2.1 ^ 2 + v.2.2 ^ 2) - m ^ 2 =
        ((a.re * b.re + a.im * b.im) * v.2.2 + (a.im * b.re - a.re * b.im) * v.2.1) ^ 2 := by
        rw [hA, hB, hm]; ring
      nlinarith [sq_nonneg ((a.re * b.re + a.im * b.im) * v.2.2 + (a.im * b.re - a.re * b.im) * v.2.1)]
    have h4 : 0 ≤ A * B := by positivity
    nlinarith
  have h5 : (2 * m) ^ 2 < (v.1 * (A + B)) ^ 2 := by
    have e : (v.1 * (A + B)) ^ 2 - 4 * ((A * B) * (v.1 ^ 2)) = v.1 ^ 2 * (A - B) ^ 2 := by ring
    rw [h] at e
    nlinarith [pow_pos h0 2]
  have h6 := abs_lt_of_sq_lt_sq h5 (by positivity)
  have h7 := (abs_lt.1 h6).1
  have : v.1 * (A + b.re ^ 2 + b.im ^ 2) = v.1 * (A + B) := by rw [hB]; ring
  rw [this]; linarith

/-- lift of a disk point to the hyperboloid -/
noncomputable def Yy (z : ℂ) : V :=
  ((1 + Complex.normSq z) / (1 - Complex.normSq z), 2 * z.re / (1 - Complex.normSq z),
    2 * z.im / (1 - Complex.normSq z))

theorem Yy_HH (z : ℂ) (h : Complex.normSq z < 1) : HH (Yy z) := by
  have h1 : 0 < 1 - Complex.normSq z := by linarith
  constructor
  · exact div_pos (by linarith [Complex.normSq_nonneg z]) h1
  · simp only [fm, Yy]
    have h2 := h1.ne'
    have h3 := Complex.normSq_apply z
    set n := Complex.normSq z
    field_simp
    rw [h3]; ring

theorem Yy_surj (y : V) (h : HH y) : ∃ z, Complex.normSq z < 1 ∧ Yy z = y := by
  obtain ⟨h0, h1⟩ := h
  simp only [fm] at h1
  have h2 : 0 < y.1 + 1 := by linarith
  have hn : Complex.normSq ⟨y.2.1 / (y.1 + 1), y.2.2 / (y.1 + 1)⟩ = (y.1 - 1) / (y.1 + 1) := by
    rw [Complex.normSq_apply]
    field_simp
    nlinarith
  have h3 : 1 - (y.1 - 1) / (y.1 + 1) = 2 / (y.1 + 1) := by field_simp; ring
  refine ⟨⟨y.2.1 / (y.1 + 1), y.2.2 / (y.1 + 1)⟩, ?_, ?_⟩
  · rw [hn, div_lt_one h2]; linarith
  · simp only [Yy, hn, h3]
    ext
    · simp only; field_simp; ring
    · simp only; field_simp
    · simp only; field_simp

theorem Yy_inj {z z' : ℂ} (h : Complex.normSq z < 1) (h' : Complex.normSq z' < 1)
    (he : Yy z = Yy z') : z = z' := by
  have h1 : 0 < 1 - Complex.normSq z := by linarith
  have h2 : 0 < 1 - Complex.normSq z' := by linarith
  simp only [Yy, Prod.mk.injEq] at he
  obtain ⟨e1, e2, e3⟩ := he
  have e4 : Complex.normSq z = Complex.normSq z' := by
    rw [div_eq_div_iff h1.ne' h2.ne'] at e1; nlinarith
  rw [e4, div_left_inj' h2.ne'] at e2 e3
  exact Complex.ext (by linarith) (by linarith)

theorem den_ne (a b z : ℂ) (h : a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2) = 1)
    (hz : Complex.normSq z < 1) : star b * z + star a ≠ 0 := by
  intro h0
  have h1 : star b * z = - star a := by linear_combination h0
  have h2 := congrArg Complex.normSq h1
  rw [Complex.normSq_mul, Complex.normSq_neg] at h2
  simp only [Complex.star_def, Complex.normSq_conj] at h2
  rw [Complex.normSq_apply b, Complex.normSq_apply a] at h2
  nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im, Complex.normSq_nonneg z]

theorem Yy_act (a b z : ℂ) (h : a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2) = 1)
    (hz : Complex.normSq z < 1) :
    Complex.normSq ((a * z + b) / (star b * z + star a)) < 1 ∧
    Yy ((a * z + b) / (star b * z + star a)) = rho a b (Yy z) := by
  have hd := den_ne a b z h hz
  set d := star b * z + star a with hdd
  have hD : 0 < Complex.normSq d := Complex.normSq_pos.2 hd
  have h1 : 0 < 1 - Complex.normSq z := by linarith
  have hdiff : Complex.normSq d - Complex.normSq (a * z + b) = 1 - Complex.normSq z := by
    have : Complex.normSq d - Complex.normSq (a * z + b) =
        (a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2)) * (1 - Complex.normSq z) := by
      rw [hdd]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [this, h, one_mul]
  have hns : Complex.normSq ((a * z + b) / d) = Complex.normSq (a * z + b) / Complex.normSq d :=
    Complex.normSq_div _ _
  have h2 : 1 - Complex.normSq ((a * z + b) / d) = (1 - Complex.normSq z) / Complex.normSq d := by
    rw [hns, ← hdiff]; field_simp
  have h3 : 1 + Complex.normSq ((a * z + b) / d) =
      (Complex.normSq d + Complex.normSq (a * z + b)) / Complex.normSq d := by
    rw [hns]; field_simp
  have hre : ((a * z + b) / d).re = ((a * z + b) * star d).re / Complex.normSq d := by
    rw [Complex.div_re]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have him : ((a * z + b) / d).im = ((a * z + b) * star d).im / Complex.normSq d := by
    rw [Complex.div_im]
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  constructor
  · have : 0 < (1 - Complex.normSq z) / Complex.normSq d := div_pos h1 hD
    linarith
  · simp only [Yy, h2, h3, hre, him, rho, LinearMap.coe_mk, AddHom.coe_mk]
    have hD' := hD.ne'
    have h1' := h1.ne'
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      field_simp
      rw [hdd]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · simp only
      field_simp
      rw [hdd]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · simp only
      field_simp
      rw [hdd]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℂ

theorem mk_eq_sign (u v : SL2) (h : (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) = QuotientGroup.mk v) :
    (u.1 0 0 = v.1 0 0 ∧ u.1 0 1 = v.1 0 1) ∨ (u.1 0 0 = - v.1 0 0 ∧ u.1 0 1 = - v.1 0 1) := by
  rw [QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff] at h
  obtain ⟨r, hr, hr2⟩ := h
  have h2 : v.1 = u.1 * Matrix.scalar (Fin 2) r := by
    rw [hr2, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  have h3 : v.1 0 0 = u.1 0 0 * r := by
    rw [h2]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
  have h4 : v.1 0 1 = u.1 0 1 * r := by
    rw [h2]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
  simp only [Fintype.card_fin] at hr
  have h5 : (r - 1) * (r + 1) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 h5 with h | h
  · left; rw [h3, h4, sub_eq_zero.1 h]; simp
  · right; rw [h3, h4, eq_neg_of_add_eq_zero_left h]; simp

theorem mk_neg_eq (u v : SL2) (h0 : u.1 0 0 = v.1 0 0 ∧ u.1 0 1 = v.1 0 1 ∧ u.1 1 0 = v.1 1 0 ∧ u.1 1 1 = v.1 1 1) :
    u = v := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0]

theorem mkAct (Γ : Subgroup (SL2 ⧸ Subgroup.center SL2))
    (hsu : ∀ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ → u.1 1 0 = star (u.1 0 1) ∧ u.1 1 1 = star (u.1 0 0))
    (hw2 : ∀ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ → ∃ v : SL2, (QuotientGroup.mk v : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧
      v.1 0 0 = u.1 0 0 ∧ v.1 0 1 = -u.1 0 1 ∧ v.1 1 0 = -u.1 1 0 ∧ v.1 1 1 = u.1 1 1)
    (htf : ∀ g ∈ Γ, g ≠ 1 → ¬ IsOfFinOrder g)
    (hdisc : ∀ M : ℝ, Set.Finite { u : SL2 | (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ Complex.normSq (u.1 0 0) ≤ M })
    (hco : ∃ R : ℝ, R < 1 ∧ ∀ z : ℂ, Complex.normSq z < 1 →
      ∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧
        Complex.normSq ((u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)) ≤ R)
    (hfix : ∃ z₁ : ℂ, Complex.normSq z₁ < 1 ∧
      (∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ (u.1 0 0 * z₁ + u.1 0 1) / (u.1 1 0 * z₁ + u.1 1 1) = -z₁) ∧
      (¬ ∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ (u.1 0 0 * z₁ + u.1 0 1) / (u.1 1 0 * z₁ + u.1 1 1) = 0) ∧
      ∀ z : ℂ, Complex.normSq z < 1 →
        (∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1) = -z) →
        (∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1) = 0) ∨
        (∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧ (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1) = z₁)) :
    Nonempty (Act Γ) := by
  classical
  let r : Γ → SL2 := fun g => Quotient.out g.1
  have hr : ∀ g : Γ, (QuotientGroup.mk (r g) : SL2 ⧸ Subgroup.center SL2) = g.1 := fun g => Quotient.out_eq' g.1
  have hrm : ∀ g : Γ, (QuotientGroup.mk (r g) : SL2 ⧸ Subgroup.center SL2) ∈ Γ := fun g => by rw [hr]; exact g.2
  have hdet : ∀ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ →
      (u.1 0 0).re ^ 2 + (u.1 0 0).im ^ 2 - ((u.1 0 1).re ^ 2 + (u.1 0 1).im ^ 2) = 1 := by
    intro u hu
    have h1 := u.2
    rw [Matrix.det_fin_two, (hsu u hu).1, (hsu u hu).2] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at h2
    linarith
  let ρ : Γ → V →ₗ[ℝ] V := fun g => rho ((r g).1 0 0) ((r g).1 0 1)
  have hρ : ∀ (g : Γ) (u : SL2), (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) = g.1 →
      ρ g = rho (u.1 0 0) (u.1 0 1) := by
    intro g u hu
    rcases mk_eq_sign (r g) u (by rw [hr, hu]) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [ρ, h1, h2]
    · simp only [ρ, h1, h2]; exact rho_neg _ _
  have hact : ∀ (g : Γ) (u : SL2), (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) = g.1 → ∀ z, Complex.normSq z < 1 →
      Complex.normSq ((u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)) < 1 ∧
      Yy ((u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)) = ρ g (Yy z) := by
    intro g u hu z hz
    have hu' : (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ := by rw [hu]; exact g.2
    rw [hρ g u hu, (hsu u hu').1, (hsu u hu').2]
    exact Yy_act _ _ z (hdet u hu') hz
  have hmul : ∀ g h v, ρ (g * h) v = ρ g (ρ h v) := by
    intro g h v
    rw [hρ (g * h) (r g * r h) (by rw [QuotientGroup.mk_mul, hr, hr]; rfl)]
    simp only [ρ]
    rw [← rho_mul]
    have e1 := (hsu _ (hrm h)).1
    have e2 := (hsu _ (hrm h)).2
    rw [← e1, ← e2]
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hone : ∀ v, ρ 1 v = v := by
    intro v
    rw [hρ 1 1 rfl]
    ext <;> simp [rho]
  have hYneg : ∀ z, Yy (-z) = Jj (Yy z) := by
    intro z; simp [Yy, Jj, neg_div]
  have hY0 : Yy 0 = e0 := by simp [Yy, e0]
  have hform : ∀ g v x, fm (ρ g v) (ρ g x) = fm v x := fun g v x => rho_form _ _ (hdet _ (hrm g)) v x
  have hwex : ∀ g : Γ, ∃ g' : Γ, ∀ v, ρ g' v = Jj (ρ g (Jj v)) := by
    intro g
    obtain ⟨v, hv, h1, h2, h3, h4⟩ := hw2 (r g) (hrm g)
    refine ⟨⟨_, hv⟩, fun x => ?_⟩
    rw [hρ ⟨_, hv⟩ v rfl, h1, h2]
    simp only [ρ, rho, Jj, LinearMap.coe_mk, AddHom.coe_mk, Complex.neg_re, Complex.neg_im]
    ext <;> simp only <;> ring
  choose w hw using hwex
  have horb : ∀ z z', Complex.normSq z < 1 → Complex.normSq z' < 1 →
      ((∃ u : SL2, (QuotientGroup.mk u : SL2 ⧸ Subgroup.center SL2) ∈ Γ ∧
        (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1) = z') ↔ ∃ g, ρ g (Yy z) = Yy z') := by
    intro z z' hz hz'
    constructor
    · rintro ⟨u, hu, h⟩
      refine ⟨⟨_, hu⟩, ?_⟩
      rw [← (hact ⟨_, hu⟩ u rfl z hz).2, h]
    · rintro ⟨g, hg⟩
      refine ⟨r g, hrm g, ?_⟩
      have := hact g (r g) (hr g) z hz
      exact Yy_inj this.1 hz' (by rw [this.2, hg])
  refine ⟨{ ρ := ρ, mul := hmul, one := hone, form := hform,
            det := fun g v x y => rho_det _ _ (hdet _ (hrm g)) v x y,
            pos := fun g v => rho_pos _ _ (hdet _ (hrm g)) v,
            fin := ?_, tf := ?_, w := w, hw := hw, bdd := ?_, fix := ?_ }⟩
  · intro M
    have h1 := hdisc M
    apply Set.Finite.of_finite_image (f := r)
    · apply h1.subset
      rintro _ ⟨g, hg, rfl⟩
      refine ⟨hrm g, ?_⟩
      have hg' : (ρ g e0).1 ≤ M := hg
      simp only [ρ, rho, e0, LinearMap.coe_mk, AddHom.coe_mk] at hg'
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg ((r g).1 0 1).re, sq_nonneg ((r g).1 0 1).im]
    · intro a _ b _ hab
      apply Subtype.ext
      rw [← hr a, ← hr b, hab]
  · intro g hg hfo
    apply htf g.1 g.2 (fun h => hg (Subtype.ext h))
    exact Γ.subtype.isOfFinOrder hfo
  · obtain ⟨R, hR1, hR⟩ := hco
    refine ⟨max 0 (4 * R / (1 + R) ^ 2), le_max_left _ _, ?_, ?_⟩
    · obtain ⟨u, _, hu⟩ := hR 0 (by simp)
      have hR0 : 0 ≤ R := le_trans (Complex.normSq_nonneg _) hu
      apply max_lt one_pos
      rw [div_lt_one (by positivity)]
      nlinarith [sq_pos_of_neg (show R - 1 < 0 by linarith)]
    · intro y hy1 hy2 hP
      obtain ⟨u0, _, hu0⟩ := hR 0 (by simp)
      have hR0 : 0 ≤ R := le_trans (Complex.normSq_nonneg _) hu0
      apply le_trans _ (le_max_right _ _)
      -- normalise
      set q := y.2.1 ^ 2 + y.2.2 ^ 2 with hq
      have hs : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.2 (by linarith)
      have hs2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
      set s := Real.sqrt (1 - q)
      have hH : HH (s⁻¹ • y) := by
        constructor
        · simp only [Prod.smul_fst, smul_eq_mul, hy1]; positivity
        · simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hy1]
          field_simp
          rw [hs2, hq]; ring
      obtain ⟨z, hz, hYz⟩ := Yy_surj _ hH
      obtain ⟨u, hu, huR⟩ := hR z hz
      have h1 := hact ⟨_, hu⟩ u rfl z hz
      set z' := (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)
      have h2 : (Yy z).1 ≤ (Yy z').1 := by
        rw [h1.2]
        have h3 := hP (⟨_, hu⟩⁻¹ : Γ)
        have h4 : fm (Yy z) (ρ (⟨_, hu⟩⁻¹ : Γ) e0) = (ρ ⟨_, hu⟩ (Yy z)).1 := by
          rw [← hform ⟨_, hu⟩, ← hmul, mul_inv_cancel, hone]
          simp [fm, e0]
        rw [← h4, hYz]
        have h5 : fm (s⁻¹ • y) (ρ (⟨_, hu⟩⁻¹ : Γ) e0) = s⁻¹ * fm y (ρ (⟨_, hu⟩⁻¹ : Γ) e0) := by
          simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [h5]
        simp only [Prod.smul_fst, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      have h3 : (Yy z').1 ≤ (1 + R) / (1 - R) := by
        simp only [Yy]
        have := Complex.normSq_nonneg z'
        rw [div_le_div_iff₀ (by linarith [h1.1]) (by linarith)]
        nlinarith
      have h4 : (Yy z).1 = s⁻¹ := by rw [hYz]; simp [hy1]
      rw [h4] at h2
      have h5 : s⁻¹ ≤ (1 + R) / (1 - R) := h2.trans h3
      have h6 : (1 - R) ≤ (1 + R) * s := by
        rw [inv_eq_one_div, div_le_div_iff₀ hs (by linarith)] at h5
        linarith
      have h7 : (1 - R) ^ 2 ≤ (1 + R) ^ 2 * (1 - q) := by
        rw [← hs2, ← mul_pow]
        exact pow_le_pow_left₀ (by linarith) h6 2
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  · obtain ⟨z1, hz1, h1, h2, h3⟩ := hfix
    have n0 : Complex.normSq (0 : ℂ) < 1 := by simp
    refine ⟨Yy z1, Yy_HH z1 hz1, ?_, ?_, ?_⟩
    · rw [← hYneg]; exact (horb z1 (-z1) hz1 (by rwa [Complex.normSq_neg])).1 h1
    · intro g hg
      exact h2 ((horb z1 0 hz1 n0).2 ⟨g, by rw [hY0, hg]⟩)
    · intro y hy hfx
      obtain ⟨z, hz, rfl⟩ := Yy_surj y hy
      rw [← hYneg] at hfx
      rcases h3 z hz ((horb z (-z) hz (by rwa [Complex.normSq_neg])).2 hfx) with h | h
      · left; have := (horb z 0 hz n0).1 h; rwa [hY0] at this
      · right; exact (horb z z1 hz hz1).1 h

section geo
variable {G : Type*} [Group G] (A : Act G)

def Act.X (g : G) : V := A.ρ g e0
def InP (y : V) : Prop := ∀ g, y.1 ≤ fm y (A.X g)

theorem Jj_Jj (v : V) : Jj (Jj v) = v := by simp [Jj]
theorem Jj_e0 : Jj e0 = e0 := by simp [Jj, e0]
theorem fm_J (v x : V) : fm (Jj v) (Jj x) = fm v x := by simp [fm, Jj]
theorem fm_J' (v x : V) : fm (Jj v) x = fm v (Jj x) := by simp [fm, Jj]
theorem fm_e0 (v : V) : fm v e0 = v.1 := by simp [fm, e0]
theorem fm_comm (v x : V) : fm v x = fm x v := by simp only [fm]; ring
theorem HH_J {v : V} (h : HH v) : HH (Jj v) := ⟨h.1, by rw [fm_J]; exact h.2⟩
theorem HH_e0 : HH e0 := by constructor <;> simp [fm, e0]

variable {A}
theorem HH_ρ {v : V} (h : HH v) (g : G) : HH (A.ρ g v) :=
  ⟨A.pos g v h.1 (by rw [h.2]; exact zero_le_one), by rw [A.form]; exact h.2⟩
theorem HH_X (g : G) : HH (A.X g) := HH_ρ HH_e0 g
theorem HH_ge {v : V} (h : HH v) : 1 ≤ v.1 := by
  obtain ⟨h1, h2⟩ := h
  simp only [fm] at h2
  nlinarith [mul_self_nonneg v.2.1, mul_self_nonneg v.2.2]
theorem ρ_inv (g : G) (v : V) : A.ρ g⁻¹ (A.ρ g v) = v := by rw [← A.mul, inv_mul_cancel, A.one]
theorem ρ_inv' (g : G) (v : V) : A.ρ g (A.ρ g⁻¹ v) = v := by rw [← A.mul, mul_inv_cancel, A.one]
theorem ρX (g h : G) : A.ρ g (A.X h) = A.X (g * h) := (A.mul g h e0).symm
theorem X_one : A.X 1 = e0 := A.one e0
theorem fm_move (g : G) (y x : V) : fm (A.ρ g⁻¹ y) x = fm y (A.ρ g x) := by
  rw [← A.form g, ρ_inv']
theorem fm_moveX (g h : G) (y : V) : fm (A.ρ g⁻¹ y) (A.X h) = fm y (A.X (g * h)) := by
  rw [fm_move, ρX]
theorem fst_move (g : G) (y : V) : (A.ρ g⁻¹ y).1 = fm y (A.X g) := by
  rw [← fm_e0, fm_move]; rfl

theorem fm_low {v x : V} (hv : HH v) (hx : HH x) : x.1 ≤ 2 * v.1 * fm v x := by
  have h1 := HH_ge hv
  have h2 := HH_ge hx
  obtain ⟨_, h3⟩ := hv
  obtain ⟨_, h4⟩ := hx
  simp only [fm] at *
  set m := v.2.1 * x.2.1 + v.2.2 * x.2.2 with hm
  have h5 : m ^ 2 ≤ (v.1 ^ 2 - 1) * (x.1 ^ 2 - 1) := by
    have e1 : v.1 ^ 2 - 1 = v.2.1 ^ 2 + v.2.2 ^ 2 := by linarith
    have e2 : x.1 ^ 2 - 1 = x.2.1 ^ 2 + x.2.2 ^ 2 := by linarith
    rw [e1, e2, hm]; nlinarith [sq_nonneg (v.2.1 * x.2.2 - v.2.2 * x.2.1)]
  have h6 : (2 * v.1 * m) ^ 2 ≤ ((2 * v.1 ^ 2 - 1) * x.1) ^ 2 := by
    have e1 : (2 * v.1 * m) ^ 2 ≤ 4 * v.1 ^ 2 * ((v.1 ^ 2 - 1) * (x.1 ^ 2 - 1)) := by
      rw [mul_pow, mul_pow]; nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg v.1)]
    have e2 : 0 ≤ v.1 ^ 2 * (v.1 ^ 2 - 1) := by
      apply mul_nonneg (sq_nonneg _); nlinarith
    nlinarith [sq_nonneg x.1]
  have h7 : 0 ≤ (2 * v.1 ^ 2 - 1) * x.1 := by
    apply mul_nonneg <;> nlinarith
  have h8 := abs_le_of_sq_le_sq h6 h7
  have h9 := (le_abs_self _).trans h8
  have : 2 * v.1 * (v.1 * x.1 - v.2.1 * x.2.1 - v.2.2 * x.2.2) = 2 * v.1 ^ 2 * x.1 - 2 * v.1 * m := by
    rw [hm]; ring
  rw [this]; nlinarith

theorem finAt {v : V} (hv : HH v) (M : ℝ) : {g | fm v (A.X g) ≤ M}.Finite := by
  apply (A.fin (2 * v.1 * M)).subset
  intro g hg
  have hg' : fm v (A.X g) ≤ M := hg
  have := fm_low hv (HH_X (A := A) g)
  have h1 : 0 < 2 * v.1 := by linarith [hv.1]
  change (A.X g).1 ≤ _
  exact this.trans (mul_le_mul_of_nonneg_left hg' h1.le)

theorem stab {v : V} (hv : HH v) {g : G} (h : A.ρ g v = v) : g = 1 := by
  by_contra hg
  apply A.tf g hg
  rw [← finite_powers]
  apply (finAt (A := A) hv v.1).subset
  rintro _ ⟨n, rfl⟩
  have h1 : ∀ n : ℕ, A.ρ (g ^ n) v = v := by
    intro n
    induction n with
    | zero => rw [pow_zero, A.one]
    | succ n ih => rw [pow_succ, A.mul, h, ih]
  have h2 := fst_move (A := A) (g ^ n) v
  have h3 : A.ρ (g ^ n)⁻¹ v = v := by conv_lhs => rw [← h1 n]; exact ρ_inv _ _
  rw [h3] at h2
  exact h2.symm.le

theorem X_gt {g : G} (h : g ≠ 1) : 1 < (A.X g).1 := by
  refine lt_of_le_of_ne (HH_ge (HH_X g)) fun h1 => h (stab HH_e0 (A := A) ?_)
  have h2 := (HH_X (A := A) g).2
  simp only [fm] at h2
  rw [← h1] at h2
  have h3 : (A.X g).2.1 = 0 := by nlinarith [mul_self_nonneg (A.X g).2.1, mul_self_nonneg (A.X g).2.2]
  have h4 : (A.X g).2.2 = 0 := by nlinarith [mul_self_nonneg (A.X g).2.1, mul_self_nonneg (A.X g).2.2]
  exact Prod.ext h1.symm (Prod.ext h3 h4)

theorem X_inj {g h : G} (e : A.X g = A.X h) : g = h := by
  have : A.ρ (g⁻¹ * h) e0 = e0 := by
    rw [A.mul]; change A.ρ g⁻¹ (A.X h) = e0; rw [← e]; exact ρ_inv g e0
  exact inv_mul_eq_one.1 (stab HH_e0 this)

variable (A) in
noncomputable def pt (g : G) : ℂ := ⟨(A.X g).2.1 / ((A.X g).1 - 1), (A.X g).2.2 / ((A.X g).1 - 1)⟩
noncomputable def zt (y : V) : ℂ := ⟨y.2.1 / y.1, y.2.2 / y.1⟩

theorem key {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) :
    fm y (A.X g) - y.1 = y.1 * ((A.X g).1 - 1) * (1 - dt (zt y) (pt A g)) := by
  have h1 : (A.X g).1 - 1 ≠ 0 := by have := X_gt (A := A) hg; linarith
  simp only [fm, dt, zt, pt]
  field_simp
  ring

theorem key_pos {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) : 0 < y.1 * ((A.X g).1 - 1) :=
  mul_pos hy (by have := X_gt (A := A) hg; linarith)
theorem key_le {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) :
    dt (zt y) (pt A g) ≤ 1 ↔ y.1 ≤ fm y (A.X g) := by
  have h1 := key hy (A := A) hg
  have h2 := key_pos hy (A := A) hg
  constructor <;> intro h <;> by_contra h3 <;> push Not at h3 <;> nlinarith
theorem key_lt {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) :
    dt (zt y) (pt A g) < 1 ↔ y.1 < fm y (A.X g) := by
  have h1 := key hy (A := A) hg
  have h2 := key_pos hy (A := A) hg
  constructor <;> intro h <;> by_contra h3 <;> push Not at h3 <;> nlinarith
theorem key_eq {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) :
    dt (zt y) (pt A g) = 1 ↔ fm y (A.X g) = y.1 := by
  constructor
  · intro h
    have h1 := (key_le hy (A := A) hg).1 h.le
    have h2 := mt (key_lt hy (A := A) hg).2 (by rw [h]; exact lt_irrefl _)
    exact le_antisymm (not_lt.1 h2) h1
  · intro h
    have h1 := (key_le hy (A := A) hg).2 h.ge
    have h2 := mt (key_lt hy (A := A) hg).1 (by rw [h]; exact lt_irrefl _)
    exact le_antisymm h1 (not_lt.1 h2)

theorem pt_sq {g : G} (hg : g ≠ 1) :
    ((pt A g).re ^ 2 + (pt A g).im ^ 2) * ((A.X g).1 - 1) = (A.X g).1 + 1 := by
  have h1 : (A.X g).1 - 1 ≠ 0 := by have := X_gt (A := A) hg; linarith
  have h2 := (HH_X (A := A) g).2
  simp only [fm] at h2
  simp only [pt]
  field_simp
  linarith

theorem pt_inj {g h : G} (hg : g ≠ 1) (hh : h ≠ 1) (e : pt A g = pt A h) : g = h := by
  have h1 := pt_sq (A := A) hg
  have h2 := pt_sq (A := A) hh
  have h3 := X_gt (A := A) hg
  have h4 := X_gt (A := A) hh
  rw [e] at h1
  have h5 : (A.X g).1 = (A.X h).1 := by
    set q := (pt A h).re ^ 2 + (pt A h).im ^ 2
    have h6 : (q - 1) * ((A.X g).1 - (A.X h).1) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 h6 with h | h
    · rw [show q = 1 by linarith] at h1; linarith
    · linarith
  have h7 : (A.X h).1 - 1 ≠ 0 := by linarith
  simp only [pt, h5, Complex.mk.injEq, div_left_inj' h7] at e
  exact X_inj (A := A) (Prod.ext h5 (Prod.ext e.1 e.2))

theorem w_X (g : G) : A.X (A.w g) = Jj (A.X g) := by
  unfold Act.X; rw [A.hw, Jj_e0]
theorem w_ne {g : G} (hg : g ≠ 1) : A.w g ≠ 1 := by
  intro h
  have h1 := X_gt (A := A) hg
  have h2 := w_X (A := A) g
  rw [h, X_one] at h2
  have h3 := congrArg Prod.fst h2
  simp only [Jj, e0] at h3
  linarith
theorem w_pt (g : G) : pt A (A.w g) = - pt A g := by
  simp only [pt, w_X, Jj]
  apply Complex.ext <;> simp [neg_div]
theorem w_w (g : G) : A.w (A.w g) = g := X_inj (A := A) (by rw [w_X, w_X, Jj_Jj])
theorem w_inv (g : G) : A.w g⁻¹ = (A.w g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply stab HH_e0 (A := A)
  rw [A.mul, A.hw, A.hw, Jj_Jj, Jj_e0, ρ_inv, Jj_e0]

theorem lift_zt (z : ℂ) : zt (1, z.re, z.im) = z := by simp [zt]

theorem InP_lift {y : V} (hy : 0 < y.1) : InP A y ↔ ∀ g, g ≠ 1 → dt (zt y) (pt A g) ≤ 1 := by
  constructor
  · intro h g hg; exact (key_le hy hg).2 (h g)
  · intro h g
    by_cases hg : g = 1
    · rw [hg, X_one, fm_e0]
    · exact (key_le hy hg).1 (h g hg)

variable (A) in
/-- a side of the Dirichlet polygon -/
def Side (g : G) : Prop := g ≠ 1 ∧ ∃ y : V, 0 < y.1 ∧ fm y (A.X g) = y.1 ∧
  ∀ h, h ≠ 1 → h ≠ g → y.1 < fm y (A.X h)

theorem Side_inv {g : G} (h : Side A g) : Side A g⁻¹ := by
  obtain ⟨hg, y, h0, h1, h2⟩ := h
  have e : (A.ρ g⁻¹ y).1 = y.1 := by rw [fst_move, h1]
  refine ⟨inv_ne_one.2 hg, A.ρ g⁻¹ y, by rw [e]; exact h0, ?_, ?_⟩
  · rw [fm_moveX, mul_inv_cancel, X_one, fm_e0, e]
  · intro h hh1 hhg
    rw [fm_moveX, e]
    exact h2 _ (fun h3 => hhg (eq_inv_of_mul_eq_one_right h3)) (fun h3 => hh1 (by simpa using h3))

variable (A) in
structure Pol where
  S : Finset ℂ
  K : ∀ y : V, 0 < y.1 → (Kp S (zt y) ↔ InP A y)
  norm : ∀ z, Kp S z → z.re ^ 2 + z.im ^ 2 < 1
  acS : ∀ y : V, 0 < y.1 → InP A y → ∀ g, g ≠ 1 → fm y (A.X g) = y.1 → pt A g ∈ S
  Sac : ∀ p ∈ S, ∃ g, g ≠ 1 ∧ pt A g = p
  E : ℕ
  hE : 1 ≤ E
  P : Fin (2 * E) → ℂ
  γ : Fin (2 * E) → G
  γ1 : ∀ k, γ k ≠ 1
  Pγ : ∀ k, pt A (γ k) = P k
  Pinj : Function.Injective P
  sd : ∀ k, Sd S (P k)
  sds : ∀ p, Sd S p → ∃ k, P k = p
  side : ∀ k, Side A (γ k)
  sides : ∀ g, Side A g → ∃ k, γ k = g
  anti : ∀ k : Fin (2 * E), P ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩ = - P k
  fl : ∀ k : Fin (2 * E), ∃ z, Fl S (P k) (P ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩) z
  cont : ∀ z k l, k < l → 1 < dt z (P k) → 1 < dt z (P l) →
        (∀ i, k ≤ i → i ≤ l → 1 < dt z (P i)) ∨ (∀ i, i ≤ k ∨ l ≤ i → 1 < dt z (P i))
  gen : ∀ z, (∀ k, dt z (P k) ≤ 1) → Kp S z

theorem exPol : Nonempty (Pol A) := by
  classical
  obtain ⟨R, hR0, hR1, hR⟩ := A.bdd
  set r := (1 + R) / 2 with hr
  have hrR : R < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  set N : Finset G := (A.fin ((1 + r) / (1 - r))).toFinset.filter (fun g => g ≠ 1) with hN
  have memN : ∀ g, g ∈ N ↔ (A.X g).1 ≤ (1 + r) / (1 - r) ∧ g ≠ 1 := by
    intro g; rw [hN, Finset.mem_filter, Set.Finite.mem_toFinset]; rfl
  set S : Finset ℂ := N.image (pt A) with hS
  have hout : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 ≤ r → ∀ g, g ≠ 1 → g ∉ N → dt z (pt A g) < 1 := by
    intro z hz g hg hgN
    have h1 : (1 + r) / (1 - r) < (A.X g).1 := by
      by_contra h; push Not at h; exact hgN ((memN g).2 ⟨h, hg⟩)
    rw [div_lt_iff₀ (by linarith)] at h1
    have h2 := pt_sq (A := A) hg
    have h3 := X_gt (A := A) hg
    set q := (pt A g).re ^ 2 + (pt A g).im ^ 2 with hq
    have h4 : r * q < 1 := by
      by_contra h
      push Not at h
      nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ (A.X g).1 - 1)]
    have h5 : dt z (pt A g) ^ 2 < 1 := by
      have : dt z (pt A g) ^ 2 ≤ (z.re ^ 2 + z.im ^ 2) * q := by
        simp only [dt, hq]; nlinarith [sq_nonneg (z.re * (pt A g).im - z.im * (pt A g).re)]
      have hq0 : 0 ≤ q := by positivity
      nlinarith
    nlinarith
  have hin : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 ≤ r → Kp S z → InP A (1, z.re, z.im) := by
    intro z hz hK
    rw [InP_lift (by norm_num), lift_zt]
    intro g hg
    by_cases hgN : g ∈ N
    · exact hK _ (Finset.mem_image_of_mem _ hgN)
    · exact (hout z hz g hg hgN).le
  have hbd : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 ≤ r → Kp S z → z.re ^ 2 + z.im ^ 2 ≤ R := by
    intro z hz hK
    exact hR (1, z.re, z.im) rfl (by simp only; linarith) (hin z hz hK)
  have hnorm : ∀ z, Kp S z → z.re ^ 2 + z.im ^ 2 ≤ R := by
    intro z hK
    by_cases hz : z.re ^ 2 + z.im ^ 2 ≤ r
    · exact hbd z hz hK
    · exfalso
      push Not at hz
      set n := z.re ^ 2 + z.im ^ 2 with hn
      have hn0 : 0 < n := by linarith
      set t := Real.sqrt (r / n) with ht
      have ht2 : t ^ 2 = r / n := Real.sq_sqrt (by positivity)
      have ht0 : 0 ≤ t := Real.sqrt_nonneg _
      have ht1 : t ≤ 1 := by
        exact Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow, div_le_one hn0]; exact hz.le⟩
      have hre : ((t : ℂ) * z).re = t * z.re := by simp
      have him : ((t : ℂ) * z).im = t * z.im := by simp
      have hsq : ((t : ℂ) * z).re ^ 2 + ((t : ℂ) * z).im ^ 2 = r := by
        rw [hre, him]
        have : (t * z.re) ^ 2 + (t * z.im) ^ 2 = t ^ 2 * n := by rw [hn]; ring
        rw [this, ht2]; field_simp
      have hK' : Kp S ((t : ℂ) * z) := by
        intro p hp
        have h1 := hK p hp
        have : dt ((t : ℂ) * z) p = t * dt z p := by simp only [dt, hre, him]; ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left h1 ht0]
      have := hbd _ hsq.le hK'
      linarith
  have hneg : ∀ p ∈ S, -p ∈ S := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
    rw [← w_pt]
    apply Finset.mem_image_of_mem
    rw [memN] at hg ⊢
    refine ⟨?_, w_ne hg.2⟩
    rw [w_X]; exact hg.1
  have hK : ∀ y : V, 0 < y.1 → (Kp S (zt y) ↔ InP A y) := by
    intro y hy
    constructor
    · intro h
      have h1 := hin _ (by linarith [hnorm _ h]) h
      rw [InP_lift (by norm_num), lift_zt] at h1
      exact (InP_lift hy).2 h1
    · intro h p hp
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
      exact (InP_lift hy).1 h g ((memN g).1 hg).2
  have hac : ∀ y : V, 0 < y.1 → InP A y → ∀ g, g ≠ 1 → fm y (A.X g) = y.1 → pt A g ∈ S := by
    intro y hy hP g hg h
    apply Finset.mem_image_of_mem
    by_contra hgN
    have h1 := hout (zt y) (by linarith [hnorm _ ((hK y hy).2 hP)]) g hg hgN
    rw [(key_eq hy hg).2 h] at h1
    exact lt_irrefl _ h1
  have hside1 : ∀ g, Side A g → Sd S (pt A g) := by
    rintro g ⟨hg, y, h0, h1, h2⟩
    have hP : InP A y := by
      intro h
      by_cases hh : h = 1
      · rw [hh, X_one, fm_e0]
      by_cases hh2 : h = g
      · rw [hh2, h1]
      exact (h2 h hh hh2).le
    refine ⟨hac y h0 hP g hg h1, zt y, (key_eq h0 hg).2 h1, ?_⟩
    intro q hq hqg
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hq
    have hh1 := ((memN h).1 hh).2
    exact (key_lt h0 hh1).2 (h2 h hh1 (fun e => hqg (by rw [e])))
  have hside2 : ∀ g, g ≠ 1 → Sd S (pt A g) → Side A g := by
    rintro g hg ⟨_, z, h1, h2⟩
    have hK' : Kp S z := by
      intro q hq
      by_cases h : q = pt A g
      · rw [h, h1]
      · exact (h2 q hq h).le
    refine ⟨hg, (1, z.re, z.im), by norm_num, ?_, ?_⟩
    · rw [← key_eq (by norm_num) hg, lift_zt, h1]
    · intro h hh1 hhg
      rw [← key_lt (by norm_num) hh1, lift_zt]
      by_cases hhN : h ∈ N
      · exact h2 _ (Finset.mem_image_of_mem _ hhN) (fun e => hhg (pt_inj hh1 hg e))
      · exact hout z (by linarith [hnorm z hK']) h hh1 hhN
  obtain ⟨E, hE, P, hPinj, hPS, hsurj, hanti, hfl, hcont, hgen⟩ :=
    polygon S (fun z hz => lt_of_le_of_lt (hnorm z hz) hR1) hneg
  have hex : ∀ k, ∃ g, g ≠ 1 ∧ pt A g = P k := by
    intro k
    obtain ⟨g, hg, h⟩ := Finset.mem_image.1 (hPS k).1
    exact ⟨g, ((memN g).1 hg).2, h⟩
  choose γ hγ1 hγP using hex
  exact ⟨{ S := S, K := hK, norm := fun z hz => lt_of_le_of_lt (hnorm z hz) hR1, acS := hac,
           Sac := fun p hp => by
            obtain ⟨g, hg, h⟩ := Finset.mem_image.1 hp
            exact ⟨g, ((memN g).1 hg).2, h⟩
           E := E, hE := hE, P := P, γ := γ, γ1 := hγ1, Pγ := hγP, Pinj := hPinj, sd := hPS, sds := hsurj
           side := fun k => hside2 _ (hγ1 k) (by rw [hγP]; exact hPS k)
           sides := fun g hg => by
            obtain ⟨k, hk⟩ := hsurj _ (hside1 g hg)
            exact ⟨k, pt_inj (hγ1 k) hg.1 (by rw [hγP, hk])⟩
           anti := hanti, fl := hfl, cont := hcont, gen := hgen }⟩

theorem Fl_unique (S : Finset ℂ) {p q q' z z' : ℂ} (h : Fl S p q z) (h' : Fl S p q' z')
    (hq : Sd S q) (hq' : Sd S q') : q = q' := by
  have c1 := h.2.2.2.2.2.1
  have c2 := h'.2.2.2.2.2.1
  rcases lt_trichotomy (cr q q') 0 with h1 | h1 | h1
  · exact (no_between S h hq' c2 (by simp only [cr] at *; linarith)).elim
  · by_contra hne
    have h2 : cr q' q = 0 := by simp only [cr] at *; linarith
    obtain ⟨hqS, x, hx, hx2⟩ := hq
    obtain ⟨hqS', x', hx', hx2'⟩ := hq'
    have e1 := cr_comb p q q' x
    have e2 := cr_comb p q q' x'
    have l1 := hx2 q' hqS' (Ne.symm hne)
    have l2 := hx2' q hqS hne
    rw [h2, hx] at e1
    rw [h2, hx'] at e2
    nlinarith [mul_lt_mul_of_pos_left l1 c1, mul_lt_mul_of_pos_left l2 c2]
  · exact (no_between S h' hq c1 h1).elim

theorem normalise {y : V} (h0 : 0 < y.1) (h1 : 0 < fm y y) : ∃ c : ℝ, 0 < c ∧ HH (c • y) := by
  have hs : 0 < Real.sqrt (fm y y) := Real.sqrt_pos.2 h1
  have hs2 : Real.sqrt (fm y y) ^ 2 = fm y y := Real.sq_sqrt h1.le
  refine ⟨(Real.sqrt (fm y y))⁻¹, by positivity, ?_, ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul]; positivity
  · have : fm ((Real.sqrt (fm y y))⁻¹ • y) ((Real.sqrt (fm y y))⁻¹ • y) =
        ((Real.sqrt (fm y y)) ^ 2)⁻¹ * fm y y := by
      simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this, hs2, inv_mul_cancel₀ h1.ne']

theorem fm_smul (c : ℝ) (y x : V) : fm (c • y) x = c * fm y x := by
  simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem fm_add (y y' x : V) : fm (y + y') x = fm y x + fm y' x := by
  simp only [fm, Prod.fst_add, Prod.snd_add]; ring
theorem fm_sub (y x x' : V) : fm y (x - x') = fm y x - fm y x' := by
  simp only [fm, Prod.fst_sub, Prod.snd_sub]; ring
theorem zt_smul {c : ℝ} (hc : 0 < c) (y : V) : zt (c • y) = zt y := by
  have := hc.ne'
  simp only [zt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  apply Complex.ext
  · exact mul_div_mul_left _ _ this
  · exact mul_div_mul_left _ _ this

theorem HH_zt {v v' : V} (h : HH v) (h' : HH v') (e : zt v = zt v') : v = v' := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨h0', h1'⟩ := h'
  simp only [zt, Complex.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  rw [div_eq_div_iff h0.ne' h0'.ne'] at e1 e2
  simp only [fm] at h1 h1'
  have h2 : v.1 ^ 2 = v'.1 ^ 2 := by
    have a1 : (v.2.1 * v'.1) ^ 2 = (v'.2.1 * v.1) ^ 2 := by rw [e1]
    have a2 : (v.2.2 * v'.1) ^ 2 = (v'.2.2 * v.1) ^ 2 := by rw [e2]
    linear_combination (v'.1 ^ 2) * h1 - (v.1 ^ 2) * h1' + a1 + a2
  have h3 : v.1 = v'.1 := by nlinarith
  rw [h3] at e1 e2
  exact Prod.ext h3 (Prod.ext (mul_right_cancel₀ h0'.ne' e1) (mul_right_cancel₀ h0'.ne' e2))

theorem crd {u : V} {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (h1 : fm u (A.X a) = u.1)
    (h2 : fm u (A.X b) = u.1) :
    u.1 * dd u (A.X a - e0) (A.X b - e0) =
      fm u u * ((A.X a).1 - 1) * ((A.X b).1 - 1) * cr (pt A a) (pt A b) := by
  have h3 : (A.X a).1 - 1 ≠ 0 := by have := X_gt (A := A) ha; linarith
  have h4 : (A.X b).1 - 1 ≠ 0 := by have := X_gt (A := A) hb; linarith
  have h5 : fm u u * ((A.X a).1 - 1) * ((A.X b).1 - 1) * cr (pt A a) (pt A b) =
      fm u u * ((A.X a).2.1 * (A.X b).2.2 - (A.X a).2.2 * (A.X b).2.1) := by
    simp only [cr, pt]; field_simp
  rw [h5]
  simp only [fm, dd, e0, Prod.fst_sub, Prod.snd_sub] at *
  linear_combination (-(u.2.1 * ((A.X b).2.2 - 0)) + u.2.2 * ((A.X b).2.1 - 0)) * h1 +
    ((u.2.1 * ((A.X a).2.2 - 0)) - u.2.2 * ((A.X a).2.1 - 0)) * h2

variable (L : Pol A)

def Pol.nx (k : Fin (2 * L.E)) : Fin (2 * L.E) :=
  ⟨(k.1 + 1) % (2 * L.E), Nat.mod_lt _ (by have := L.hE; omega)⟩
def Pol.an (k : Fin (2 * L.E)) : Fin (2 * L.E) :=
  ⟨(k.1 + L.E) % (2 * L.E), Nat.mod_lt _ (by have := L.hE; omega)⟩
noncomputable def Pol.sp (k : Fin (2 * L.E)) : Fin (2 * L.E) :=
  (L.sides _ (Side_inv (L.side k))).choose
theorem γsp (k) : L.γ (L.sp k) = (L.γ k)⁻¹ := (L.sides _ (Side_inv (L.side k))).choose_spec
noncomputable def Pol.σ (k : Fin (2 * L.E)) : Fin (2 * L.E) := L.nx (L.sp k)

theorem γinj : Function.Injective L.γ := fun a b h => L.Pinj (by rw [← L.Pγ, ← L.Pγ, h])
theorem sp_sp (k) : L.sp (L.sp k) = k := γinj L (by rw [γsp, γsp, inv_inv])
theorem nx_surj : Function.Surjective L.nx := by
  intro j
  have hE := L.hE
  by_cases hj : j.1 = 0
  · refine ⟨⟨2 * L.E - 1, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [Pol.nx, hj]
    rw [show 2 * L.E - 1 + 1 = 2 * L.E by omega, Nat.mod_self]
  · refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, ?_⟩
    apply Fin.ext
    simp only [Pol.nx]
    rw [show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
theorem nx_inj : Function.Injective L.nx := Finite.injective_iff_surjective.2 (nx_surj L)
theorem an_an (k) : L.an (L.an k) = k := by
  apply Fin.ext
  simp only [Pol.an]
  rw [Nat.mod_add_mod, show k.1 + L.E + L.E = k.1 + 2 * L.E by ring, Nat.add_mod_right,
    Nat.mod_eq_of_lt k.2]
theorem nx_an (k) : L.nx (L.an k) = L.an (L.nx k) := by
  apply Fin.ext
  simp only [Pol.an, Pol.nx]
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1; ring
theorem P_an (k) : L.P (L.an k) = - L.P k := L.anti k
theorem γan (k) : L.γ (L.an k) = A.w (L.γ k) :=
  pt_inj (L.γ1 _) (w_ne (L.γ1 k)) (by rw [L.Pγ, w_pt, L.Pγ, P_an])
theorem sp_an (k) : L.sp (L.an k) = L.an (L.sp k) :=
  γinj L (by rw [γsp, γan, γan, γsp, w_inv])
theorem σinj : Function.Injective L.σ := (nx_inj L).comp fun a b h => by
  rw [← sp_sp L a, h, sp_sp]

theorem crp (k) : 0 < cr (L.P k) (L.P (L.nx k)) := by
  obtain ⟨z, hz⟩ := L.fl k; exact hz.2.2.2.2.2.1

def Vx (k : Fin (2 * L.E)) (v : V) : Prop :=
  HH v ∧ InP A v ∧ fm v (A.X (L.γ k)) = v.1 ∧ fm v (A.X (L.γ (L.nx k))) = v.1 ∧
    ∀ h, h ≠ 1 → fm v (A.X h) = v.1 → 0 ≤ cr (L.P k) (pt A h) ∧ 0 ≤ cr (pt A h) (L.P (L.nx k))

theorem ofFl {k} {v : V} (hv : HH v) (hf : Fl L.S (L.P k) (L.P (L.nx k)) (zt v)) : Vx L k v := by
  have hP := (L.K v hv.1).1 hf.2.2.1
  refine ⟨hv, hP, ?_, ?_, ?_⟩
  · rw [← key_eq hv.1 (L.γ1 k), L.Pγ]; exact hf.2.2.2.1
  · rw [← key_eq hv.1 (L.γ1 _), L.Pγ]; exact hf.2.2.2.2.1
  · intro h hh h1
    exact hf.2.2.2.2.2.2 _ (L.acS v hv.1 hP h hh h1) ((key_eq hv.1 hh).2 h1)

theorem exVx (k) : ∃ v, Vx L k v := by
  obtain ⟨z, hz⟩ := L.fl k
  have h1 := L.norm z hz.2.2.1
  obtain ⟨c, hc, hH⟩ := normalise (y := (1, z.re, z.im)) (by norm_num) (by simp only [fm]; linarith)
  refine ⟨_, ofFl L hH ?_⟩
  rw [zt_smul hc, lift_zt]; exact hz

theorem Vx_unique {k} {v v' : V} (h : Vx L k v) (h' : Vx L k v') : v = v' := by
  apply HH_zt h.1 h'.1
  have a1 := (key_eq h.1.1 (L.γ1 _)).2 h.2.2.1
  have a2 := (key_eq h.1.1 (L.γ1 _)).2 h.2.2.2.1
  have b1 := (key_eq h'.1.1 (L.γ1 _)).2 h'.2.2.1
  have b2 := (key_eq h'.1.1 (L.γ1 _)).2 h'.2.2.2.1
  rw [L.Pγ] at a1 a2 b1 b2
  have hc := crp L k
  set p := L.P k
  set q := L.P (L.nx k)
  set z := zt v
  set z' := zt v'
  simp only [dt, cr] at *
  apply Complex.ext
  · have : (p.re * q.im - p.im * q.re) * (z.re - z'.re) = 0 := by
      linear_combination q.im * a1 - q.im * b1 - p.im * a2 + p.im * b2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hc.ne'
    · linarith
  · have : (p.re * q.im - p.im * q.re) * (z.im - z'.im) = 0 := by
      linear_combination -q.re * a1 + q.re * b1 + p.re * a2 - p.re * b2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hc.ne'
    · linarith

theorem Vx_idx {k l} {v : V} (h : Vx L k v) (h' : Vx L l v) : k = l := by
  have h1 := (h.2.2.2.2 _ (L.γ1 l) h'.2.2.1).1
  have h2 := (h'.2.2.2.2 _ (L.γ1 k) h.2.2.1).1
  have a1 := (key_eq h.1.1 (L.γ1 _)).2 h.2.2.1
  have a2 := (key_eq h.1.1 (L.γ1 _)).2 h'.2.2.1
  rw [L.Pγ] at h1 h2 a1 a2
  apply L.Pinj
  apply eq_of_cr a1 a2
  simp only [cr] at *
  linarith

theorem step {k} {v : V} (hv : Vx L k v) :
    Vx L (L.sp (L.nx k)) (A.ρ (L.γ (L.nx k))⁻¹ v) ∧ (A.ρ (L.γ (L.nx k))⁻¹ v).1 = v.1 := by
  set j := L.nx k with hj
  set δ := L.γ j with hδ
  have hδ1 : δ ≠ 1 := L.γ1 j
  have hd1 : δ⁻¹ ≠ 1 := inv_ne_one.2 hδ1
  set u := A.ρ δ⁻¹ v with hu
  have hu1 : u.1 = v.1 := by rw [hu, fst_move]; exact hv.2.2.2.1
  have hmv : ∀ h, fm u (A.X h) = fm v (A.X (δ * h)) := fun h => fm_moveX δ h v
  have hH : HH u := HH_ρ hv.1 _
  have hP : InP A u := by intro h; rw [hmv, hu1]; exact hv.2.1 _
  have hactd : fm u (A.X δ⁻¹) = u.1 := by rw [hmv, mul_inv_cancel, X_one, fm_e0, hu1]
  have hcw : ∀ h, h ≠ 1 → fm u (A.X h) = u.1 → 0 ≤ cr (pt A δ⁻¹) (pt A h) := by
    intro h hh hac
    have h1 := crd hd1 hh hactd hac
    have h2 : dd u (A.X δ⁻¹ - e0) (A.X h - e0) = dd v (A.X (δ * h) - e0) (A.X δ - e0) := by
      have e1 : A.X δ⁻¹ - e0 = A.ρ δ⁻¹ (e0 - A.X δ) := by
        rw [map_sub, ρX, inv_mul_cancel, X_one]; rfl
      have e2 : A.X h - e0 = A.ρ δ⁻¹ (A.X (δ * h) - A.X δ) := by
        rw [map_sub, ρX, ρX, inv_mul_cancel, X_one, inv_mul_cancel_left]
      rw [e1, e2, hu, A.det]
      simp only [dd, Prod.fst_sub, Prod.snd_sub]; ring
    have h3 : 0 ≤ v.1 * dd v (A.X (δ * h) - e0) (A.X δ - e0) := by
      by_cases h4 : δ * h = 1
      · rw [h4, X_one, sub_self]; simp [dd]
      · have hac' : fm v (A.X (δ * h)) = v.1 := by rw [← hmv, hac, hu1]
        rw [crd h4 hδ1 hac' hv.2.2.2.1, hv.1.2]
        have h5 := (hv.2.2.2.2 _ h4 hac').2
        rw [← L.Pγ] at h5
        have h6 := X_gt (A := A) h4
        have h7 := X_gt (A := A) hδ1
        have : 0 ≤ ((A.X (δ * h)).1 - 1) * ((A.X δ).1 - 1) := mul_nonneg (by linarith) (by linarith)
        rw [one_mul]
        exact mul_nonneg this h5
    rw [h2, hu1, hH.2, one_mul] at h1
    rw [h1] at h3
    have h6 := X_gt (A := A) hh
    have h7 := X_gt (A := A) hd1
    have : 0 < ((A.X δ⁻¹).1 - 1) * ((A.X h).1 - 1) := mul_pos (by linarith) (by linarith)
    exact nonneg_of_mul_nonneg_right h3 this
  have hS := L.acS u hH.1 hP
  have hK := (L.K u hH.1).2 hP
  have hda := (key_eq hH.1 hd1).2 hactd
  obtain ⟨q, hqs, hqa, hqm⟩ := ccwmost L.S (zt u) _ hK (hS _ hd1 hactd) hda
  obtain ⟨gq, hgq, hgqp⟩ := L.Sac q hqs.1
  have hnk : L.γ k ≠ δ := by
    intro h
    have h1 := γinj L h
    have := crp L k
    rw [← hj, ← h1] at this
    simp only [cr] at this; linarith
  set t := δ⁻¹ * L.γ k with ht
  have ht1 : t ≠ 1 := fun h => hnk (inv_mul_eq_one.1 h).symm
  have hta : fm u (A.X t) = u.1 := by rw [hmv, ht, mul_inv_cancel_left, hu1]; exact hv.2.2.1
  have htd : t ≠ δ⁻¹ := fun h => L.γ1 k (by simpa [ht] using h)
  have hq0 : 0 ≤ cr (pt A δ⁻¹) q := by
    rw [← hgqp]; apply hcw _ hgq
    rw [← key_eq hH.1 hgq, hgqp, hqa]
  have hqpos : 0 < cr (pt A δ⁻¹) q := by
    refine lt_of_le_of_ne hq0 fun h => ?_
    have e := eq_of_cr hda hqa h.symm
    have hta' := (key_eq hH.1 ht1).2 hta
    have h1 := hqm _ (hS t ht1 hta) hta'
    have h2 := hcw t ht1 hta
    rw [← e] at h1
    apply htd
    apply pt_inj ht1 hd1 (A := A)
    apply eq_of_cr hta' hda
    simp only [cr] at *; linarith
  have hPs : pt A δ⁻¹ = L.P (L.sp j) := by rw [← L.Pγ, γsp]
  have hfl : Fl L.S (L.P (L.sp j)) q (zt u) := by
    rw [← hPs]
    refine ⟨hS _ hd1 hactd, hqs.1, hK, hda, hqa, hqpos, fun r hr hra => ⟨?_, hqm r hr hra⟩⟩
    obtain ⟨g, hg, rfl⟩ := L.Sac r hr
    exact hcw g hg ((key_eq hH.1 hg).1 hra)
  obtain ⟨z', hz'⟩ := L.fl (L.sp j)
  have hq := Fl_unique L.S hfl hz' hqs (L.sd _)
  rw [hq] at hfl
  exact ⟨ofFl L hH hfl, hu1⟩

noncomputable abbrev Pol.c (k : Fin (2 * L.E)) (n : ℕ) : G := cyc L.γ L.σ k n

theorem orb {k} {v : V} (hv : Vx L k v) (n : ℕ) :
    ∃ i, L.nx i = L.σ^[n] (L.nx k) ∧ Vx L i (A.ρ (L.c (L.nx k) n)⁻¹ v) ∧
      (A.ρ (L.c (L.nx k) n)⁻¹ v).1 = v.1 := by
  induction n with
  | zero => exact ⟨k, rfl, by simpa [cyc, A.one] using hv, by simp [cyc, A.one]⟩
  | succ n ih =>
    obtain ⟨i, hi, hv', h1⟩ := ih
    have h2 := step L hv'
    rw [hi, ← A.mul, ← mul_inv_rev] at h2
    refine ⟨L.sp (L.σ^[n] (L.nx k)), ?_, h2.1, h2.2.trans h1⟩
    rw [Function.iterate_succ_apply']; rfl

theorem perpos (k) : 0 < Function.minimalPeriod L.σ k :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((σinj L).mem_periodicPts k)

theorem c_ret {k} {v : V} (hv : Vx L k v) {n : ℕ} (h : L.σ^[n] (L.nx k) = L.nx k) :
    L.c (L.nx k) n = 1 := by
  obtain ⟨i, hi, hv', _⟩ := orb L hv n
  rw [h] at hi
  rw [nx_inj L hi] at hv'
  exact inv_eq_one.1 (stab hv.1 (Vx_unique L hv' hv))

theorem c_per (j) : L.c j (Function.minimalPeriod L.σ j) = 1 := by
  obtain ⟨k, rfl⟩ := nx_surj L j
  obtain ⟨v, hv⟩ := exVx L k
  exact c_ret L hv Function.iterate_minimalPeriod

theorem c_last (k) : L.c (L.nx k) (Function.minimalPeriod L.σ (L.nx k) - 1) = L.γ k := by
  set m := Function.minimalPeriod L.σ (L.nx k) with hm
  have hm0 : 0 < m := perpos L _
  have h1 : L.σ (L.σ^[m - 1] (L.nx k)) = L.nx k := by
    rw [← Function.iterate_succ_apply' L.σ (m - 1) (L.nx k), show (m - 1).succ = m by omega]
    exact Function.iterate_minimalPeriod
  have h2 : L.sp (L.σ^[m - 1] (L.nx k)) = k := nx_inj L h1
  have h3 : L.σ^[m - 1] (L.nx k) = L.sp k := by
    have := congrArg L.sp h2
    rwa [sp_sp] at this
  have h4 := c_per L (L.nx k)
  rw [← hm, show m = m - 1 + 1 by omega] at h4
  simp only [Pol.c, cyc] at h4
  rw [h3, γsp] at h4
  exact mul_inv_eq_one.1 h4

theorem act_c {k} {v : V} (hv : Vx L k v) (n : ℕ) : fm v (A.X (L.c (L.nx k) n)) = v.1 := by
  obtain ⟨i, _, _, h⟩ := orb L hv n
  rwa [fst_move] at h

theorem betw {k} {v : V} (hv : Vx L k v) {c : G} (hc : c ≠ 1) (ha : fm v (A.X c) = v.1) (z : ℂ) :
    (1 < dt z (L.P k) → 1 < dt z (L.P (L.nx k)) → 1 < dt z (pt A c)) ∧
    (1 < dt z (pt A c) → 1 < dt z (L.P k) ∨ 1 < dt z (L.P (L.nx k))) := by
  have a1 := (key_eq hv.1.1 (L.γ1 _)).2 hv.2.2.1
  have a2 := (key_eq hv.1.1 (L.γ1 _)).2 hv.2.2.2.1
  have a3 := (key_eq hv.1.1 hc).2 ha
  rw [L.Pγ] at a1 a2
  have e1 := cr_comb (L.P k) (L.P (L.nx k)) (pt A c) (zt v)
  have e2 := cr_comb (L.P k) (L.P (L.nx k)) (pt A c) z
  have h0 := crp L k
  obtain ⟨h1, h2⟩ := hv.2.2.2.2 c hc ha
  rw [a1, a2, a3] at e1
  constructor
  · intro b1 b2
    by_contra h
    push Not at h
    have c1 := mul_le_mul_of_nonneg_left h h0.le
    have c2 := mul_le_mul_of_nonneg_left b1.le h2
    have c3 := mul_le_mul_of_nonneg_left b2.le h1
    rcases h1.lt_or_eq with h4 | h4
    · have := mul_lt_mul_of_pos_left b2 h4; linarith
    · have h5 : 0 < cr (pt A c) (L.P (L.nx k)) := by linarith
      have := mul_lt_mul_of_pos_left b1 h5; linarith
  · intro b
    by_contra h
    push Not at h
    have c1 := mul_lt_mul_of_pos_left b h0
    have c2 := mul_le_mul_of_nonneg_left h.1 h2
    have c3 := mul_le_mul_of_nonneg_left h.2 h1
    linarith

theorem key_gt {y : V} (hy : 0 < y.1) {g : G} (hg : g ≠ 1) :
    1 < dt (zt y) (pt A g) ↔ fm y (A.X g) < y.1 := by
  rw [← not_le, ← not_le, key_le hy hg]

theorem reach {k} {v : V} (hv : Vx L k v) {a : G} (ha : fm v (A.X a) = v.1) :
    ∃ n, L.c (L.nx k) n = a := by
  set C : Set G := {c | ∃ n, L.c (L.nx k) n = c} with hC
  have hfin : C.Finite := by
    apply (finAt (A := A) hv.1 v.1).subset
    rintro _ ⟨n, rfl⟩
    exact (act_c L hv n).le
  obtain ⟨c, ⟨n, hn⟩, hmin⟩ := Set.exists_min_image C (fun c => fm (A.X a) (A.X c)) hfin ⟨1, 0, rfl⟩
  refine ⟨n, ?_⟩
  by_contra hne
  rw [hn] at hne
  obtain ⟨i, hi, hv', h1⟩ := orb L hv n
  rw [hn] at hv' h1
  have hx1 : c⁻¹ * a ≠ 1 := fun h => hne (inv_mul_eq_one.1 h)
  have hxa : fm (A.ρ c⁻¹ v) (A.X (c⁻¹ * a)) = (A.ρ c⁻¹ v).1 := by
    rw [fm_moveX, mul_inv_cancel_left, ha, h1]
  have hXH := HH_X (A := A) (c⁻¹ * a)
  have hgt : 1 < dt (zt (A.X (c⁻¹ * a))) (pt A (c⁻¹ * a)) := by
    rw [key_gt hXH.1 hx1, hXH.2]; exact X_gt hx1
  have hmain : ∀ g, g ≠ 1 → c * g ∈ C → ¬ 1 < dt (zt (A.X (c⁻¹ * a))) (pt A g) := by
    intro g hg hgC h
    rw [key_gt hXH.1 hg, ← ρX, fm_moveX, fst_move] at h
    exact absurd h (not_lt.2 (hmin _ hgC))
  rcases (betw L hv' hx1 hxa _).2 hgt with h | h
  · rw [← L.Pγ] at h
    refine hmain _ (L.γ1 i) ?_ h
    cases n with
    | zero =>
      have : i = k := nx_inj L hi
      refine ⟨Function.minimalPeriod L.σ (L.nx k) - 1, ?_⟩
      rw [c_last, ← hn, this]; simp [cyc]
    | succ n =>
      rw [Function.iterate_succ_apply'] at hi
      have : i = L.sp (L.σ^[n] (L.nx k)) := nx_inj L hi
      refine ⟨n, ?_⟩
      rw [← hn, this, γsp]; simp [cyc]
  · rw [← L.Pγ, hi] at h
    refine hmain _ (L.γ1 _) ⟨n + 1, ?_⟩ h
    rw [← hn]; rfl

theorem vert {k} {n : ℕ} (hn0 : 0 < n) (hn : n < Function.minimalPeriod L.σ (L.nx k)) (z : ℂ)
    (h1 : 1 < dt z (L.P k)) (h2 : 1 < dt z (L.P (L.nx k))) :
    L.c (L.nx k) n ≠ 1 ∧ 1 < dt z (pt A (L.c (L.nx k) n)) := by
  obtain ⟨v, hv⟩ := exVx L k
  have hne : L.c (L.nx k) n ≠ 1 := by
    intro h
    obtain ⟨i, hi, hv', _⟩ := orb L hv n
    rw [h, inv_one, A.one] at hv'
    rw [Vx_idx L hv' hv] at hi
    have := Function.IsPeriodicPt.minimalPeriod_le hn0 (show Function.IsPeriodicPt L.σ n (L.nx k) from hi.symm)
    omega
  exact ⟨hne, (betw L hv hne (act_c L hv n) z).1 h1 h2⟩

theorem countG (A : Act G) : Countable G := by
  have h : (Set.univ : Set G) = ⋃ n : ℕ, {g | (A.ρ g e0).1 ≤ n} := by
    ext g
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact exists_nat_ge (A.ρ g e0).1
  rw [← Set.countable_univ_iff, h]
  exact Set.countable_iUnion fun n => (A.fin n).countable

theorem generic (A : Act G) : ∃ y : V, HH y ∧ Function.Injective fun g => fm y (A.X g) := by
  have := countG A
  let bad : G × G → Set ℝ := fun q => {s | q.1 ≠ q.2 ∧ fm (1, s, s ^ 2) (A.X q.1 - A.X q.2) = 0}
  have hbad : ∀ q, (bad q).Countable := by
    rintro ⟨g, h⟩
    by_cases hgh : g = h
    · have : bad (g, h) = ∅ := by
        ext s; simp [bad, hgh]
      rw [this]; exact Set.countable_empty
    · set d := A.X g - A.X h with hd
      have hd0 : d ≠ 0 := fun h0 => hgh (X_inj (A := A) (sub_eq_zero.1 h0))
      let p : Polynomial ℝ := Polynomial.C d.1 - Polynomial.C d.2.1 * Polynomial.X
        - Polynomial.C d.2.2 * Polynomial.X ^ 2
      have hp : p ≠ 0 := by
        intro h0
        apply hd0
        have c0 := congrArg (fun q => Polynomial.eval 0 q) h0
        have c1 := congrArg (fun q => Polynomial.eval 1 q) h0
        have c2 := congrArg (fun q => Polynomial.eval (-1) q) h0
        simp [p] at c0 c1 c2
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simpa using c0
        · simp only [Prod.snd_zero, Prod.fst_zero]; linarith
        · simp only [Prod.snd_zero]; linarith
      apply (Polynomial.finite_setOfPred_isRoot hp).countable.mono
      rintro s ⟨_, hs⟩
      change Polynomial.eval s p = 0
      simp only [fm] at hs
      simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      rw [← hd] at hs
      linarith
  have hd : Dense (⋃ q, bad q)ᶜ := (Set.countable_iUnion hbad).dense_compl ℝ
  obtain ⟨s, hs, hs2⟩ := hd.exists_mem_open (isOpen_Ioo (a := (0:ℝ)) (b := 1/2)) ⟨1/4, by norm_num, by norm_num⟩
  obtain ⟨c, hc, hH⟩ := normalise (y := (1, s, s ^ 2)) (by norm_num) (by
    simp only [fm]
    have h1 := hs2.1
    have h2 := hs2.2
    have h3 : s ^ 2 < 1 / 4 := by nlinarith
    have h4 : s ^ 2 * s ^ 2 < 1 / 4 := by nlinarith [sq_nonneg s]
    nlinarith)
  refine ⟨_, hH, fun g h hgh => ?_⟩
  by_contra hne
  apply hs
  refine Set.mem_iUnion.2 ⟨(g, h), hne, ?_⟩
  simp only [fm_smul] at hgh
  have := mul_left_cancel₀ hc.ne' hgh
  simp only
  rw [fm_sub, this, sub_self]

theorem presG (L : Pol A) (rels : Set (FreeGroup (Fin (2 * L.E))))
    (hrels : rels = { w | (∃ k : Fin (2 * L.E), w = FreeGroup.of k * FreeGroup.of (L.sp k)) ∨
          (∃ k : Fin (2 * L.E), w = (List.ofFn fun i : Fin (Function.minimalPeriod L.σ k) =>
            FreeGroup.of (L.σ^[i.1] k)).prod) }) :
    Nonempty (G ≃* PresentedGroup rels) := by
  obtain ⟨y, hy, hinj⟩ := generic A
  have hD : ∀ g c, c ≠ 1 → (fm y (A.X (g * c)) < fm y (A.X g) ↔
      1 < dt (zt (A.ρ g⁻¹ y)) (pt A c)) := by
    intro g c hc
    rw [key_gt (HH_ρ hy _).1 hc, fm_moveX, fst_move]
  have hDk : ∀ g k, (fm y (A.X (g * L.γ k)) < fm y (A.X g) ↔
      1 < dt (zt (A.ρ g⁻¹ y)) (L.P k)) := by
    intro g k; rw [hD g _ (L.γ1 k), L.Pγ]
  apply pres L.hE L.sp L.γ L.nx L.σ rfl rfl rels hrels (sp_sp L) L.γ1
    (fun k => by rw [γsp, mul_inv_cancel]) (c_per L) (fun g => fm y (A.X g)) (finAt hy) hinj
  · intro g g' hlt
    by_contra hc
    push Not at hc
    have h1 : InP A (A.ρ g⁻¹ y) := by
      rw [← L.K _ (HH_ρ hy _).1]
      apply L.gen
      intro k
      have := mt (hDk g k).2 (not_lt.2 (hc k))
      exact not_lt.1 this
    have h2 := h1 (g⁻¹ * g')
    rw [fm_moveX, fst_move, mul_inv_cancel_left] at h2
    exact absurd hlt (not_lt.2 h2)
  · intro g k h1 h2 j hj0 hj
    have h3 := vert L hj0 hj _ ((hDk g k).1 h1) ((hDk g _).1 h2)
    exact (hD g _ h3.1).2 h3.2
  · intro g k l hkl h1 h2
    rcases L.cont _ k l hkl ((hDk g k).1 h1) ((hDk g l).1 h2) with h | h
    · exact Or.inl fun i a b => (hDk g i).2 (h i a b)
    · exact Or.inr fun i a => (hDk g i).2 (h i a)

variable (A) in
/-- a point of the polygon that is fixed by the symmetry in the quotient, not the centre -/
def Fx (y : V) : Prop := HH y ∧ InP A y ∧ ∃ h, A.ρ h y = Jj y

variable (A) in
def Et (g : G) (y : V) : Prop := g ≠ 1 ∧ fm y (A.X g) = y.1 ∧ ∀ h, h ≠ 1 → fm y (A.X h) = y.1 → h = g

theorem ac_move {y y' : V} (hP : InP A y) (hP' : InP A y') {g : G} (h : A.ρ g y = y') :
    y'.1 = y.1 ∧ ∀ c, fm y' (A.X c) = fm y (A.X (g⁻¹ * c)) := by
  have h1 : ∀ c, fm y' (A.X c) = fm y (A.X (g⁻¹ * c)) := by
    intro c
    have := fm_moveX (A := A) g⁻¹ c y
    rwa [inv_inv, h] at this
  refine ⟨le_antisymm ?_ ?_, h1⟩
  · have h2 := hP' g
    rwa [h1, inv_mul_cancel, X_one, fm_e0] at h2
  · have h2 := h1 1
    rw [X_one, fm_e0, mul_one] at h2
    rw [h2]; exact hP _

theorem act_inv {y y' : V} (hP : InP A y) (hP' : InP A y') {g : G} (h : A.ρ g y = y') :
    fm y (A.X g⁻¹) = y.1 := by
  obtain ⟨h1, h2⟩ := ac_move hP hP' h
  have := h2 1
  rw [X_one, fm_e0, mul_one] at this
  rw [← this, h1]

theorem not_e0 {y : V} (hy : HH y) (hP : InP A y) {c : G} (hc : c ≠ 1) (ha : fm y (A.X c) = y.1)
    (g : G) : A.ρ g y ≠ e0 := by
  intro h
  have h1 : A.X g⁻¹ = y := by unfold Act.X; rw [← h, ρ_inv]
  have h2 := hP g⁻¹
  rw [h1, hy.2] at h2
  have h3 := HH_ge hy
  have h4 : y.1 = 1 := le_antisymm h2 h3
  have h5 := hy.2
  simp only [fm] at h5
  rw [h4] at h5
  have h6 : y.2.1 = 0 := by nlinarith [mul_self_nonneg y.2.1, mul_self_nonneg y.2.2]
  have h7 : y.2.2 = 0 := by nlinarith [mul_self_nonneg y.2.1, mul_self_nonneg y.2.2]
  have h8 := X_gt (A := A) hc
  simp only [fm, h4, h6, h7] at ha
  linarith

theorem E_E {y y' : V} {a b : G} (hP : InP A y) (hP' : InP A y') (h : Et A a y) (h' : Et A b y')
    {g : G} (hg : A.ρ g y = y') : b = a ∨ b = a⁻¹ := by
  obtain ⟨e1, e2⟩ := ac_move hP hP' hg
  have h1 := act_inv hP hP' hg
  have h2 := e2 b
  rw [h'.2.1, e1] at h2
  by_cases hg1 : g⁻¹ = 1
  · left
    rw [hg1, one_mul] at h2
    exact h.2.2 b h'.1 h2.symm
  · right
    have h3 := h.2.2 _ hg1 h1
    rw [h3] at h2
    by_cases h4 : a * b = 1
    · exact eq_inv_of_mul_eq_one_right h4
    · have := h.2.2 _ h4 h2.symm
      exact absurd (by simpa using this) h'.1

theorem E_V (L : Pol A) {y y' : V} {a : G} {k} (hP : InP A y) (h : Et A a y) (h' : Vx L k y')
    {g : G} (hg : A.ρ g y = y') : False := by
  obtain ⟨e1, e2⟩ := ac_move hP h'.2.1 hg
  have h1 := act_inv hP h'.2.1 hg
  have h2 := e2 (L.γ k)
  have h3 := e2 (L.γ (L.nx k))
  rw [h'.2.2.1, e1] at h2
  rw [h'.2.2.2.1, e1] at h3
  have hne : L.γ k ≠ L.γ (L.nx k) := by
    intro h
    have h1 := γinj L h
    have := crp L k
    rw [← h1] at this
    simp only [cr] at this; linarith
  have T : ∀ c, fm y (A.X c) = y.1 → c = 1 ∨ c = a := fun c hc => by
    by_cases hc1 : c = 1
    · exact Or.inl hc1
    · exact Or.inr (h.2.2 c hc1 hc)
  have n1 : g⁻¹ ≠ g⁻¹ * L.γ k := fun h => L.γ1 k (by simpa using h)
  have n2 : g⁻¹ ≠ g⁻¹ * L.γ (L.nx k) := fun h => L.γ1 (L.nx k) (by simpa using h)
  have n3 : g⁻¹ * L.γ k ≠ g⁻¹ * L.γ (L.nx k) := fun h => hne (mul_left_cancel h)
  rcases T _ h1 with a1 | a1 <;> rcases T _ h2.symm with a2 | a2 <;> rcases T _ h3.symm with a3 | a3
  · exact n1 (a1.trans a2.symm)
  · exact n1 (a1.trans a2.symm)
  · exact n2 (a1.trans a3.symm)
  · exact n3 (a2.trans a3.symm)
  · exact n3 (a2.trans a3.symm)
  · exact n2 (a1.trans a3.symm)
  · exact n1 (a1.trans a2.symm)
  · exact n1 (a1.trans a2.symm)

theorem V_V (L : Pol A) {y y' : V} {k l} (h : Vx L k y) (h' : Vx L l y') {g : G} (hg : A.ρ g y = y') :
    ∃ n, L.σ^[n] (L.nx k) = L.nx l := by
  obtain ⟨n, hn⟩ := reach L h (act_inv h.2.1 h'.2.1 hg)
  obtain ⟨i, hi, hv, _⟩ := orb L h n
  rw [hn, inv_inv, hg] at hv
  exact ⟨n, by rw [← hi, Vx_idx L hv h']⟩

theorem fm_JX (y : V) (h : G) : fm (Jj y) (A.X h) = fm y (A.X (A.w h)) := by
  rw [fm_J', w_X]
theorem InP_J {y : V} (h : InP A y) : InP A (Jj y) := fun g => by rw [fm_JX]; exact h _

theorem Vx_J (L : Pol A) {k} {v : V} (h : Vx L k v) : Vx L (L.an k) (Jj v) := by
  refine ⟨HH_J h.1, InP_J h.2.1, ?_, ?_, ?_⟩
  · rw [fm_JX, γan, w_w]; exact h.2.2.1
  · rw [fm_JX, nx_an, γan, w_w]; exact h.2.2.2.1
  · intro c hc hac
    rw [fm_JX] at hac
    have := h.2.2.2.2 _ (w_ne hc) hac
    rw [w_pt] at this
    rw [nx_an, P_an, P_an]
    simp only [cr, Complex.neg_re, Complex.neg_im] at *
    constructor <;> linarith [this.1, this.2]

theorem V_fx (L : Pol A) {k} {v : V} (h : Vx L k v) {n : ℕ} (hn : L.σ^[n] (L.nx k) = L.an (L.nx k)) :
    ∃ c, A.ρ c v = Jj v := by
  obtain ⟨i, hi, hv, _⟩ := orb L h n
  rw [hn, ← nx_an] at hi
  rw [nx_inj L hi] at hv
  exact ⟨_, Vx_unique L hv (Vx_J L h)⟩

theorem E_anti (L : Pol A) {y : V} {k} (hP : InP A y) (h : Et A (L.γ k) y) {c : G}
    (hc : A.ρ c y = Jj y) : L.sp k = L.an k := by
  obtain ⟨e1, e2⟩ := ac_move hP (InP_J hP) hc
  have h1 := act_inv hP (InP_J hP) hc
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [A.one] at hc
    have hh := h.2.1
    have h3 : fm y (A.X (A.w (L.γ k))) = y.1 := by rw [← fm_JX, ← hc]; exact hh
    have h4 := h.2.2 _ (w_ne h.1) h3
    have h5 := congrArg (pt A) h4
    rw [w_pt] at h5
    have h6 := L.sd k
    obtain ⟨_, z, hz, _⟩ := h6
    rw [L.Pγ] at h5
    have h7 : dt z (-L.P k) = - dt z (L.P k) := by simp [dt]; ring
    rw [h5] at h7
    linarith
  have h2 : c⁻¹ = L.γ k := h.2.2 _ (inv_ne_one.2 hc1) h1
  have h3 : fm y (A.X (A.w c)) = y.1 := by
    rw [← fm_JX, e2, inv_mul_cancel, X_one, fm_e0]
  have h4 := h.2.2 _ (w_ne hc1) h3
  apply γinj L
  rw [γsp, γan]
  conv_rhs => rw [← h4, w_w]
  rw [← h2, inv_inv]

theorem anti_E (L : Pol A) {k} (hk : L.sp k = L.an k) : ∃ y, Fx A y ∧ Et A (L.γ k) y := by
  obtain ⟨hg, η, h0, h1, h2⟩ := L.side k
  set g := L.γ k with hgdef
  have hwg : A.w g = g⁻¹ := by rw [hgdef, ← γan, ← hk, γsp]
  have hwgi : A.w g⁻¹ = g := by rw [w_inv, hwg, inv_inv]
  set τ := Jj (A.ρ g⁻¹ η) with hτ
  have ht1 : τ.1 = η.1 := by
    rw [hτ]; change (A.ρ g⁻¹ η).1 = _; rw [fst_move, h1]
  have htX : ∀ h, fm τ (A.X h) = fm η (A.X (g * A.w h)) := by
    intro h; rw [hτ, fm_JX, fm_moveX]
  have h3 : ∀ h, h ≠ 1 → h ≠ g → η.1 < fm τ (A.X h) := by
    intro h hh hhg
    rw [htX]
    apply h2
    · intro h4
      have h5 : A.w h = A.w g := by rw [hwg]; exact eq_inv_of_mul_eq_one_right h4
      exact hhg (by rw [← w_w (A := A) h, h5, w_w])
    · intro h4; exact w_ne (A := A) hh (by simpa using h4)
  have h4 : fm τ (A.X g) = η.1 := by rw [htX, hwg, mul_inv_cancel, X_one, fm_e0]
  have hy0 : 0 < (η + τ).1 := by change 0 < η.1 + τ.1; rw [ht1]; linarith
  have hy1 : (η + τ).1 = η.1 + η.1 := by change η.1 + τ.1 = _; rw [ht1]
  have hac : fm (η + τ) (A.X g) = (η + τ).1 := by rw [fm_add, h1, h4, hy1]
  have hst : ∀ h, h ≠ 1 → h ≠ g → (η + τ).1 < fm (η + τ) (A.X h) := by
    intro h hh hhg; rw [fm_add, hy1]; linarith [h2 h hh hhg, h3 h hh hhg]
  have hP : InP A (η + τ) := by
    intro h
    by_cases hh : h = 1
    · rw [hh, X_one, fm_e0]
    by_cases hhg : h = g
    · rw [hhg, hac]
    exact (hst h hh hhg).le
  have hn := L.norm _ ((L.K _ hy0).2 hP)
  have hfmp : 0 < fm (η + τ) (η + τ) := by
    simp only [zt] at hn
    have h5 := hy0.ne'
    rw [div_pow, div_pow, ← add_div, div_lt_one (by positivity)] at hn
    simp only [fm]; nlinarith
  obtain ⟨c, hc, hH⟩ := normalise hy0 hfmp
  have hfix : A.ρ g⁻¹ (η + τ) = Jj (η + τ) := by
    have e1 : A.ρ g⁻¹ η = Jj τ := by rw [hτ, Jj_Jj]
    have e2 : A.ρ g⁻¹ τ = Jj η := by
      have h5 : A.ρ (A.w g⁻¹) (Jj η) = τ := by rw [A.hw, Jj_Jj]
      rw [← h5, hwgi, ρ_inv]
    rw [map_add, e1, e2]
    simp only [Jj]
    ext <;> simp <;> ring
  have h1s : ∀ v : V, (c • v).1 = c * v.1 := fun v => rfl
  refine ⟨c • (η + τ), ⟨hH, ?_, g⁻¹, ?_⟩, hg, ?_, ?_⟩
  · intro h; rw [fm_smul, h1s]; exact mul_le_mul_of_nonneg_left (hP h) hc.le
  · rw [map_smul, hfix]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Jj] <;> ring
  · rw [fm_smul, hac]; rfl
  · intro h hh hac'
    by_contra hhg
    rw [fm_smul, h1s] at hac'
    exact (hst h hh hhg).ne' (mul_left_cancel₀ hc.ne' hac')

theorem cwmost (S : Finset ℂ) (z p0 : ℂ) (hz : Kp S z) (hp0 : p0 ∈ S) (h0 : dt z p0 = 1) :
    ∃ p, Sd S p ∧ dt z p = 1 ∧ ∀ r ∈ S, dt z r = 1 → 0 ≤ cr p r := by
  classical
  obtain ⟨p, hp, hmax⟩ := Finset.exists_min_image (S.filter fun r => dt z r = 1) (fun r => cr z r)
    ⟨p0, by simp [hp0, h0]⟩
  rw [Finset.mem_filter] at hp
  have hn := nz_of_act h0
  have hc : ∀ r ∈ S, dt z r = 1 → 0 ≤ cr p r := by
    intro r hr h1
    have h2 := hmax r (by simp [hr, h1])
    have h3 := act_id z p r hp.2 h1
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hn h]
  refine ⟨p, ⟨hp.1, ?_⟩, hp.2, hc⟩
  refine perturb S z ⟨p.im, -p.re⟩ p hp.2 (by simp [dt]; ring) ?_
  intro q hq hqp
  rcases (hz q hq).lt_or_eq with h | h
  · exact Or.inl h
  · right
    refine ⟨h, ?_⟩
    have h1 := hc q hq h
    have h2 : cr p q ≠ 0 := fun h3 => hqp (eq_of_cr hp.2 h h3).symm
    have h3 : 0 < cr p q := lt_of_le_of_ne h1 (Ne.symm h2)
    simp only [dt, cr] at *
    linarith

theorem types (L : Pol A) {y : V} (hy : Fx A y) (h0 : ∀ g, A.ρ g y ≠ e0) :
    (∃ k, Et A (L.γ k) y) ∨ ∃ k, Vx L k y := by
  obtain ⟨hH, hP, c, hc⟩ := hy
  have h1 := act_inv hP (InP_J hP) hc
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [A.one] at hc
    apply h0 1
    rw [A.one]
    have e1 : y.2.1 = -y.2.1 := congrArg (fun v : V => v.2.1) hc
    have e2 : y.2.2 = -y.2.2 := congrArg (fun v : V => v.2.2) hc
    have e3 : y.2.1 = 0 := by linarith
    have e4 : y.2.2 = 0 := by linarith
    have e5 := hH.2
    have e6 := HH_ge hH
    simp only [fm, e3, e4] at e5
    exact Prod.ext (by simp only [e0]; nlinarith) (Prod.ext e3 e4)
  have hci := inv_ne_one.2 hc1
  have hK := (L.K y hH.1).2 hP
  have hS := L.acS y hH.1 hP
  have hd := (key_eq hH.1 hci).2 h1
  obtain ⟨p, hps, hpa, hpm⟩ := cwmost L.S (zt y) _ hK (hS _ hci h1) hd
  obtain ⟨q, hqs, hqa, hqm⟩ := ccwmost L.S (zt y) _ hK (hS _ hci h1) hd
  obtain ⟨k, rfl⟩ := L.sds p hps
  by_cases hpq : L.P k = q
  · left
    refine ⟨k, L.γ1 k, by rw [← key_eq hH.1 (L.γ1 k), L.Pγ]; exact hpa, ?_⟩
    intro h hh hac
    have ha := (key_eq hH.1 hh).2 hac
    have e1 := hpm _ (hS h hh hac) ha
    have e2 := hqm _ (hS h hh hac) ha
    apply pt_inj hh (L.γ1 k) (A := A)
    rw [L.Pγ]
    apply eq_of_cr ha hpa
    rw [← hpq] at e2
    simp only [cr] at *; linarith
  · right
    have hfl : Fl L.S (L.P k) q (zt y) := by
      refine ⟨hps.1, hqs.1, hK, hpa, hqa, ?_, fun r hr hra => ⟨hpm r hr hra, hqm r hr hra⟩⟩
      exact lt_of_le_of_ne (hpm q hqs.1 hqa) fun h => hpq (eq_of_cr hpa hqa h.symm)
    obtain ⟨z', hz'⟩ := L.fl k
    have := Fl_unique L.S hfl hz' hqs (L.sd _)
    rw [this] at hfl
    exact ⟨k, ofFl L hH hfl⟩

theorem fixP (A : Act G) : ∃ y1, Fx A y1 ∧ (∀ g, A.ρ g y1 ≠ e0) ∧
    ∀ y, Fx A y → (∀ g, A.ρ g y ≠ e0) → ∃ g, A.ρ g y = y1 := by
  obtain ⟨y1, hH, ⟨h, hh⟩, hn, hall⟩ := A.fix
  obtain ⟨g, _, hg⟩ := Set.exists_min_image {g | fm y1 (A.X g) ≤ fm y1 (A.X 1)}
    (fun g => fm y1 (A.X g)) (finAt hH _) ⟨1, le_refl (fm y1 (A.X 1))⟩
  have hmin : ∀ g', fm y1 (A.X g) ≤ fm y1 (A.X g') := by
    intro g'
    by_cases h' : fm y1 (A.X g') ≤ fm y1 (A.X 1)
    · exact hg g' h'
    · push Not at h'
      exact (hg 1 (le_refl (fm y1 (A.X 1)))).trans h'.le
  refine ⟨A.ρ g⁻¹ y1, ⟨HH_ρ hH _, ?_, A.w g⁻¹ * h * g, ?_⟩, ?_, ?_⟩
  · intro c; rw [fst_move, fm_moveX]; exact hmin _
  · rw [A.mul, ρ_inv', A.mul, hh, A.hw, Jj_Jj]
  · intro c hc; rw [← A.mul] at hc; exact hn _ hc
  · intro y hy hy0
    rcases hall y hy.1 hy.2.2 with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact absurd hc (hy0 c)
    · exact ⟨g⁻¹ * c, by rw [A.mul, hc]⟩

theorem final (A : Act G) : ∃ (E : ℕ) (hE : 1 ≤ E) (sp : Equiv.Perm (Fin (2 * E))),
      let nxt : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩
      let anti : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
      let σ : Fin (2 * E) → Fin (2 * E) := fun k => nxt (sp k)
      let rels : Set (FreeGroup (Fin (2 * E))) :=
        { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (sp k)) ∨
              (∃ k : Fin (2 * E), w = (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
                FreeGroup.of (σ^[i.1] k)).prod) }
      (∀ k, sp (sp k) = k) ∧ (∀ k, sp k ≠ k) ∧ (∀ k, sp (anti k) = anti (sp k)) ∧
      (((∃! e : Fin E, sp ⟨e.1, by omega⟩ = anti ⟨e.1, by omega⟩) ∧
          ∀ k n, σ^[n] k ≠ anti k) ∨
        ((∀ k, sp k ≠ anti k) ∧ ∃ k₀, (∃ n, σ^[n] k₀ = anti k₀) ∧
          ∀ k, (∃ n, σ^[n] k = anti k) → ∃ m, σ^[m] k₀ = k)) ∧
      Nonempty (G ≃* PresentedGroup rels) := by
  obtain ⟨L⟩ := exPol (A := A)
  refine ⟨L.E, L.hE, Function.Involutive.toPerm L.sp (sp_sp L), ?_⟩
  intro nxt anti σ rels
  have hσ : σ = L.σ := rfl
  have hanti : anti = L.an := rfl
  have hspc : ∀ k, (Function.Involutive.toPerm L.sp (sp_sp L)) k = L.sp k := fun k => rfl
  refine ⟨sp_sp L, ?_, sp_an L, ?_, presG L rels rfl⟩
  · intro k hk
    have h1 : L.γ k = (L.γ k)⁻¹ := by rw [← γsp]; exact congrArg L.γ hk.symm
    apply A.tf _ (L.γ1 k)
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by rw [pow_two]; nth_rewrite 2 [h1]; exact mul_inv_cancel _⟩
  · rw [hσ, hanti]
    simp only [hspc]
    obtain ⟨y1, hy1, hy10, hall⟩ := fixP A
    -- vertex cycles that contain their antipode
    have hV : ∀ k, (∃ n, L.σ^[n] k = L.an k) → ∃ l v g, L.nx l = k ∧ Vx L l v ∧ A.ρ g v = y1 := by
      rintro k ⟨n, hn⟩
      obtain ⟨l, rfl⟩ := nx_surj L k
      obtain ⟨v, hv⟩ := exVx L l
      obtain ⟨g, hg⟩ := hall v ⟨hv.1, hv.2.1, V_fx L hv hn⟩ (not_e0 hv.1 hv.2.1 (L.γ1 _) hv.2.2.1)
      exact ⟨l, v, g, rfl, hv, hg⟩
    have hEE : ∀ k, L.sp k = L.an k → ∃ y g, InP A y ∧ Et A (L.γ k) y ∧ A.ρ g y = y1 := by
      intro k hk
      obtain ⟨y, hy, he⟩ := anti_E L hk
      obtain ⟨g, hg⟩ := hall y hy (not_e0 hy.1 hy.2.1 he.1 he.2.1)
      exact ⟨y, g, hy.2.1, he, hg⟩
    have hinv : ∀ {v w : V} {g : G}, A.ρ g v = w → A.ρ g⁻¹ w = v := by
      rintro v w g rfl; exact ρ_inv g v
    rcases types L hy1 hy10 with ⟨k1, hk1⟩ | ⟨k1, hk1⟩
    · left
      have ha1 : L.sp k1 = L.an k1 := by
        obtain ⟨c, hc⟩ := hy1.2.2
        exact E_anti L hy1.2.1 hk1 hc
      have huniq : ∀ k, L.sp k = L.an k → k = k1 ∨ k = L.an k1 := by
        intro k hk
        obtain ⟨y, g, hP, he, hg⟩ := hEE k hk
        rcases E_E hy1.2.1 hP hk1 he (hinv hg) with h | h
        · exact Or.inl (γinj L h)
        · right; apply γinj L; rw [h, ← γsp, ha1]
      have ha2 : L.sp (L.an k1) = L.an (L.an k1) := by rw [sp_an, ha1]
      have hE := L.hE
      have hk1l := k1.2
      constructor
      · by_cases hlt : k1.1 < L.E
        · refine ⟨⟨k1.1, hlt⟩, ha1, ?_⟩
          intro e he
          have hel := e.2
          rcases huniq _ he with h | h
          · exact Fin.ext (congrArg (fun x : Fin (2 * L.E) => x.1) h)
          · exfalso
            have h2 : e.1 = (k1.1 + L.E) % (2 * L.E) := congrArg (fun x : Fin (2 * L.E) => x.1) h
            rw [Nat.mod_eq_of_lt (by omega)] at h2
            omega
        · have hv : (L.an k1).1 = k1.1 - L.E := by
            change (k1.1 + L.E) % (2 * L.E) = _
            rw [show k1.1 + L.E = (k1.1 - L.E) + 2 * L.E by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          have hf : (⟨k1.1 - L.E, by omega⟩ : Fin (2 * L.E)) = L.an k1 := Fin.ext hv.symm
          refine ⟨⟨k1.1 - L.E, by omega⟩, ?_, ?_⟩
          · change L.sp ⟨k1.1 - L.E, by omega⟩ = L.an ⟨k1.1 - L.E, by omega⟩
            rw [hf]; exact ha2
          intro e he
          have hel := e.2
          rcases huniq _ he with h | h
          · exfalso
            have h2 : e.1 = k1.1 := congrArg (fun x : Fin (2 * L.E) => x.1) h
            omega
          · apply Fin.ext
            have h2 : e.1 = (L.an k1).1 := congrArg (fun x : Fin (2 * L.E) => x.1) h
            rw [h2, hv]
      · intro k n hn
        obtain ⟨l, v, g, _, hv, hg⟩ := hV k ⟨n, hn⟩
        exact E_V L hy1.2.1 hk1 hv (hinv hg)
    · right
      constructor
      · intro k hk
        obtain ⟨y, g, hP, he, hg⟩ := hEE k hk
        exact E_V L hP he hk1 hg
      · refine ⟨L.nx k1, ?_, ?_⟩
        · obtain ⟨c, hc⟩ := hy1.2.2
          obtain ⟨n, hn⟩ := V_V L hk1 (Vx_J L hk1) hc
          exact ⟨n, by rw [hn, nx_an]⟩
        · intro k hk
          obtain ⟨l, v, g, rfl, hv, hg⟩ := hV k hk
          exact V_V L hk1 hv (hinv hg)

end geo
end OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H2

open OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H2 in
theorem OMA.solution : OMA.R_mo_442186_c2_R1_H2_R1_H2_R2.H2 := by
  intro Γ _ h1 h2 h3 h4 h5 h6
  obtain ⟨A⟩ := mkAct Γ h1 h2 h3 h4 h5 h6
  exact final A
