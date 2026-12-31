import OMAStatements.S_mo_286098
import Mathlib

-- Problem: mo-286098
-- Upstream: https://mathoverflow.net/questions/286098
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux286098

open OMA.S_mo_286098

lemma nd (p v : ℝ × ℝ) (hv : ‖v‖ ≤ 1)
    (h : ∀ t : ℝ, 0 < t → 2 * t ≤ F (p + t • v) + F (p - t • v) - 2 * F p) :
    ¬ DifferentiableAt ℝ F p := by
  intro hd
  have h1 := hd.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h1
  have h2 := h1.def (show (0:ℝ) < 1/2 by norm_num)
  rw [Metric.eventually_nhds_iff] at h2
  obtain ⟨δ, hδ, h3⟩ := h2
  have hn : ‖(δ/2) • v‖ ≤ δ/2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [norm_nonneg v]
  have ha := h3 (y := (δ/2) • v) (by rw [dist_zero_right]; linarith)
  have hb := h3 (y := -((δ/2) • v)) (by rw [dist_zero_right, norm_neg]; linarith)
  have hc := h (δ/2) (by positivity)
  rw [sub_eq_add_neg p] at hc
  simp only [map_neg, Real.norm_eq_abs, norm_neg] at ha hb
  generalize (δ/2) • v = w at *
  generalize (fderiv ℝ F p) w = d at *
  have ha' := (abs_le.mp ha).2
  have hb' := (abs_le.mp hb).2
  linarith

lemma hx (b t : ℝ) (ht : 0 < t) : 2 * t ≤ F (t, b) + F (-t, b) - 2 * F (0, b) := by
  simp [F, abs_eq_max_neg, max_def]
  grind

lemma hy (a t : ℝ) (ht : 0 < t) : 2 * t ≤ F (a, t) + F (a, -t) - 2 * F (a, 0) := by
  simp [F, abs_eq_max_neg, max_def]
  grind

lemma hd (a t : ℝ) (ht : 0 < t) : 2 * t ≤ F (a + t, a) + F (a - t, a) - 2 * F (a, a) := by
  simp [F, abs_eq_max_neg, max_def]
  grind

lemma pair_bound {k : ℕ} (a b c : Fin k → ℝ) (T : Finset (Fin k)) (hT : T.Nonempty)
    (hc : T.card ≤ 2) : ∃ α β K : ℝ, ∀ z : ℝ × ℝ,
      |(if h : T.Nonempty then T.sup' h (fun i => a i * z.1 + b i * z.2 + c i) else 0) -
        (if h : T.Nonempty then T.sup' h (fun i => a i * (-z).1 + b i * (-z).2 + c i) else 0) -
        (α * z.1 + β * z.2)| ≤ K := by
  have hcard : T.card = 1 ∨ T.card = 2 := by
    have := hT.card_pos
    omega
  rcases hcard with h1 | h2
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨2 * a i, 2 * b i, 0, fun z => ?_⟩
    simp only [Finset.singleton_nonempty, dif_pos, Finset.sup'_singleton, Prod.fst_neg,
      Prod.snd_neg]
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    refine ⟨a i + a j, b i + b j, 2 * (|c i| + |c j|), fun z => ?_⟩
    have key : ∀ A B c d : ℝ,
        |max (A + c) (B + d) - max (-A + c) (-B + d) - (A + B)| ≤ 2 * (|c| + |d|) := by
      intro A B c d
      rw [abs_le]
      rcases max_cases (A+c) (B+d) with h|h <;> rcases max_cases (-A+c) (-B+d) with h'|h' <;>
        constructor <;> linarith [le_abs_self c, neg_le_abs c, le_abs_self d, neg_le_abs d]
    have := key (a i * z.1 + b i * z.2) (a j * z.1 + b j * z.2) (c i) (c j)
    simp only [Finset.insert_nonempty, dif_pos, Finset.sup'_insert (Finset.singleton_nonempty j),
      Finset.sup'_singleton, Prod.fst_neg, Prod.snd_neg]
    have e1 : a i * -z.1 + b i * -z.2 + c i = -(a i * z.1 + b i * z.2) + c i := by ring
    have e2 : a j * -z.1 + b j * -z.2 + c j = -(a j * z.1 + b j * z.2) + c j := by ring
    have e3 : (a i + a j) * z.1 + (b i + b j) * z.2 =
        (a i * z.1 + b i * z.2) + (a j * z.1 + b j * z.2) := by ring
    rw [e1, e2, e3]
    exact this

lemma not_rep2 : ¬ IsMaxPlusRep 2 F := by
  rintro ⟨k, p, a, b, c, S, s, hS, hs, hF⟩
  choose α β K hK using fun j => pair_bound a b c (S j) (hS j).1 (hS j).2
  have hDE : ∀ z : ℝ × ℝ,
      |F z - F (-z) - ∑ j, s j * (α j * z.1 + β j * z.2)| ≤ ∑ j, K j := by
    intro z
    rw [hF z, hF (-z), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have := hK j z
    rw [← mul_sub, ← mul_sub, abs_mul]
    rcases hs j with h | h <;> rw [h] <;> simpa using this
  have hK0 : 0 ≤ ∑ j, K j := (abs_nonneg _).trans (hDE 0)
  obtain ⟨t, htd⟩ : ∃ t, t = 3 * (∑ j, K j) + 1 := ⟨_, rfl⟩
  have ht : 0 < t := by linarith
  have h1 := hDE (t, 0)
  have h2 := hDE (0, t)
  have h3 := hDE (t, t)
  simp [Prod.neg_mk, F, abs_of_pos ht, max_eq_right ht.le, max_eq_left ht.le,
    max_eq_left (neg_nonpos.mpr ht.le), max_eq_right (neg_nonpos.mpr ht.le),
    mul_add, Finset.sum_add_distrib] at h1 h2 h3
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).2, (abs_le.mp h3).1]

lemma rep3 : IsMaxPlusRep 3 F := by
  refine ⟨7, 4, ![1, -1, 0, 0, 1, -1, 0], ![0, 0, 1, -1, -1, 1, 0], fun _ => 0,
    ![{0, 1}, {2, 3}, {4, 5}, {6, 0, 2}], fun _ => 1, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j; left; rfl
  · intro z
    simp [Fin.sum_univ_four, F, Finset.sup'_insert, abs_eq_max_neg]
    congr 1; ring

end OMA.Aux286098

open OMA.S_mo_286098 OMA.Aux286098 in
theorem OMA.solution : type_of% @OMA.S_mo_286098.main := by
  refine ⟨⟨?_, ?_, ?_⟩, rep3, not_rep2⟩
  · unfold F
    fun_prop
  · intro e₁ e₂ e₃ h1 h2 h3
    refine ⟨e₁ + e₃ + (if e₁ = 1 ∧ e₃ = 1 then 1 else 0),
      e₂ - e₃ + (if e₂ = 1 ∧ e₃ = -1 then 1 else 0), 0, ?_⟩
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      norm_num [F, abs_eq_max_neg, max_def] <;> grind
  · rintro ⟨x, y⟩ hp (h | h | h)
    · simp only at h
      subst h
      apply nd _ (1, 0) (by simp)
      intro t ht
      simpa using hx y t ht
    · simp only at h
      subst h
      apply nd _ (0, 1) (by simp)
      intro t ht
      simpa using hy x t ht
    · simp only at h
      subst h
      apply nd _ (1, 0) (by simp)
      intro t ht
      simpa using hd x t ht
