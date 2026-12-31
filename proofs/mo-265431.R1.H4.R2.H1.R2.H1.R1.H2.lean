import OMAReductions.R_mo_265431_R1_H4_R2_H1_R2_H1_R1

-- Credit: @qtyan0721. AI assistance: OpenAI Codex (GPT-6).
-- Tail integral formula from Rockafellar and Uryasev (2002), Theorem 10.
-- The initial lower bound and offset argument reuse our proof in #384369.
open OMA.S_mo_265431 MeasureTheory Set
open scoped ENNReal Real

private lemma excess_integrable {f : ℝ → ℝ} (hf : Integrable f angleLaw) (s : ℝ) :
    Integrable (fun x => max (f x - s) 0) angleLaw :=
  (hf.sub (integrable_const s)).sup (integrable_const 0)

private lemma lower_stop {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {f : ℝ → ℝ} (hf : Integrable f angleLaw) (s : ℝ) :
    p * (∫ x, f x ∂angleLaw) ≤ p*s + ∫ x, max (f x - s) 0 ∂angleLaw := by
  have h := integral_mono (μ := angleLaw)
    ((hf.sub (integrable_const s)).const_mul p) (excess_integrable hf s)
    (show (fun x => p*(f x-s)) ≤ fun x => max (f x-s) 0 from by
      intro x
      by_cases ht : 0 ≤ f x-s
      · exact (mul_le_of_le_one_left ht hq).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_ge ht)).trans (le_max_right _ _))
  change (∫ x, p * (f x-s) ∂angleLaw) ≤ _ at h
  rw [integral_const_mul, integral_sub hf (integrable_const s)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

private lemma stop_bdd {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {f : ℝ → ℝ} (hf : Integrable f angleLaw) :
    BddBelow (Set.range fun s : ℝ => p*s + ∫ x, max (f x-s) 0 ∂angleLaw) := by
  refine ⟨p * (∫ x, f x ∂angleLaw), ?_⟩
  rintro _ ⟨s,rfl⟩
  exact lower_stop hp hq hf s

/-- Exchange the thresholds only when they are in the wrong order.
There is only one excess term even though both ranks move. -/
private lemma cross_stop (x y s t r : ℝ) (ht : s+r ≤ t) :
    max (x-(s+r)) 0 + max (y-(t-r)) 0 ≤
      max (x-t) 0 + max (y-s) 0 + max (x-y-r) 0 := by
  have h1 := le_max_left (x-t) (0:ℝ)
  have h2 := le_max_left (y-s) (0:ℝ)
  have h3 := le_max_left (x-y-r) (0:ℝ)
  have h4 := le_max_right (x-t) (0:ℝ)
  have h5 := le_max_right (y-s) (0:ℝ)
  have h6 := le_max_right (x-y-r) (0:ℝ)
  rcases max_choice (x-(s+r)) 0 with e|e <;>
    rcases max_choice (y-(t-r)) 0 with d|d <;>
      rw [e,d] <;> linarith

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_mo_265431_R1_H4_R2_H1_R2_H1_R1.H2 := by
  let T := fun (p : ℝ) (f : ℝ → ℝ) =>
    sInf (Set.range fun s : ℝ => p*s + ∫ x, max (f x - s) 0 ∂angleLaw)
  let S := fun (p : ℝ) (f : ℝ → ℝ) => if p = 0 then 0 else T p f
  change ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 →
    ∀ f g : ℝ → ℝ, Integrable f angleLaw → Integrable g angleLaw → ∀ r : ℝ,
      S q f - S p f ≤ S q g - S p g + (q-p)*r +
        ∫ x, max (f x - g x - r) 0 ∂angleLaw
  intro p q hp hpq hq f g hf hg r
  let e := fun x => max (f x - g x - r) 0
  let E := ∫ x, e x ∂angleLaw
  have ei : Integrable e angleLaw := excess_integrable (hf.sub hg) r
  have en : 0 ≤ E := integral_nonneg fun _ => le_max_right _ _
  have hn := hp.trans hpq
  have hm := hpq.trans hq
  by_cases qq : q = 0
  · have pp : p = 0 := le_antisymm (hpq.trans_eq qq) hp
    rw [qq,pp]
    simpa [E,e] using en
  have hF (s : ℝ) : T q f ≤ q*s + ∫ x, max (f x-s) 0 ∂angleLaw :=
    csInf_le (stop_bdd hn hq hf) (mem_range_self s)
  simp only [S, if_neg qq]
  by_cases pp : p = 0
  · simp only [pp, if_true, sub_zero]
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply le_csInf (range_nonempty _)
    rintro _ ⟨s,rfl⟩
    have h : (∫ x, max (f x-(s+r)) 0 ∂angleLaw) ≤
        ∫ x, max (g x-s) 0 + e x ∂angleLaw := by
      apply integral_mono (excess_integrable hf _) ((excess_integrable hg s).add ei)
      intro x
      change max (f x - (s+r)) 0 ≤ max (g x-s) 0 + max (f x-g x-r) 0
      apply max_le
      · linarith [le_max_left (g x-s) (0:ℝ), le_max_left (f x-g x-r) (0:ℝ)]
      · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
    rw [integral_add (excess_integrable hg s) ei] at h
    unfold e at h
    linarith [hF (s+r)]
  simp only [if_neg pp]
  have hG (t : ℝ) : T p g ≤ p*t + ∫ x, max (g x-t) 0 ∂angleLaw :=
    csInf_le (stop_bdd hp hm hg) (mem_range_self t)
  suffices hh : T q f + T p g - (q-p)*r - E - T q g ≤ T p f by
    change T q f - T p f ≤ T q g - T p g + (q-p)*r + E
    linarith
  apply le_csInf (range_nonempty _)
  rintro _ ⟨t,rfl⟩
  rw [sub_le_comm]
  apply le_csInf (range_nonempty _)
  rintro _ ⟨s,rfl⟩
  rcases le_total t (s+r) with h|h
  · linarith [hF t, hG s, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hpq)]
  have a : (∫ x, max (f x-(s+r)) 0 + max (g x-(t-r)) 0 ∂angleLaw) ≤
      ∫ x, max (f x-t) 0 + max (g x-s) 0 + e x ∂angleLaw := by
    apply integral_mono ((excess_integrable hf _).add (excess_integrable hg _))
      (((excess_integrable hf _).add (excess_integrable hg _)).add ei)
    exact fun x => cross_stop (f x) (g x) s t r h
  have hab : Integrable (fun x => max (f x-t) 0 + max (g x-s) 0) angleLaw :=
    (excess_integrable hf t).add (excess_integrable hg s)
  rw [integral_add (excess_integrable hf _) (excess_integrable hg _),
    integral_add hab ei,
    integral_add (excess_integrable hf _) (excess_integrable hg _)] at a
  unfold E
  linarith [hF (s+r), hG (t-r)]
