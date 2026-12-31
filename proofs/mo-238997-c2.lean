import OMAStatements.S_mo_238997_c2
import Mathlib

open Set
namespace TwiceMeet
open OMA.S_mo_238997_c2

/-- equal chords -/
def Chord (f g : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  ∃ x u δ : ℝ, a ≤ x ∧ c ≤ u ∧ 0 < δ ∧ x + δ ≤ b ∧ u + δ ≤ d ∧ f (x + δ) - f x = g (u + δ) - g u

lemma chord_symm {f g : ℝ → ℝ} {a b c d : ℝ} (h : Chord f g a b c d) : Chord g f c d a b := by
  obtain ⟨x, u, δ, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨u, x, δ, h2, h1, h3, h5, h4, h6.symm⟩

lemma meets_iff (f g : ℝ → ℝ) (a b c d : ℝ) :
    MeetsAtMostOnce (arc f a b) (arc g c d) ↔ ¬ Chord f g a b c d := by
  constructor
  · rintro h ⟨x, u, δ, h1, h2, h3, h4, h5, h6⟩
    have := @h (u - x, g u - f x) (u, g u) ⟨⟨(x, f x), ⟨⟨h1, by linarith⟩, rfl⟩, by simp⟩,
      ⟨h2, by linarith⟩, rfl⟩ (u + δ, g (u + δ))
      ⟨⟨(x + δ, f (x + δ)), ⟨⟨by linarith, h4⟩, rfl⟩, by
        ext
        · simp; ring
        · simp; linarith⟩, ⟨by linarith, h5⟩, rfl⟩
    have := congrArg Prod.fst this
    simp at this
    linarith
  · intro h v P hP Q hQ
    have key : ∀ P ∈ ((fun p => p + v) '' arc f a b) ∩ arc g c d,
        ∀ Q ∈ ((fun p => p + v) '' arc f a b) ∩ arc g c d, ¬ P.1 < Q.1 := by
      rintro P ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, ⟨hp3, hp4⟩⟩ Q ⟨⟨q, ⟨hq1, hq2⟩, rfl⟩, ⟨hq3, hq4⟩⟩ hlt
      simp only [Prod.fst_add, Prod.snd_add, mem_Icc] at *
      refine h ⟨p.1, p.1 + v.1, q.1 - p.1, hp1.1, hp3.1, by linarith, by linarith [hq1.2],
        by linarith [hq3.2], ?_⟩
      have e1 : p.1 + (q.1 - p.1) = q.1 := by ring
      have e2 : p.1 + v.1 + (q.1 - p.1) = q.1 + v.1 := by ring
      rw [e1, e2]; linarith
    have e : P.1 = Q.1 := le_antisymm (not_lt.1 (key Q hQ P hP)) (not_lt.1 (key P hP Q hQ))
    refine Prod.ext e ?_
    rw [hP.2.2, hQ.2.2, e]

lemma hasDeriv {f : ℝ → ℝ} {a b : ℝ} (hf : DifferentiableOn ℝ f (Icc a b)) {x : ℝ}
    (hx : x ∈ Ioo a b) : HasDerivAt f (slopeAt f a b x) x :=
  ((hf x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

lemma mvt {f : ℝ → ℝ} {a b : ℝ} (hf : DifferentiableOn ℝ f (Icc a b)) {p q : ℝ}
    (hp : a ≤ p) (hpq : p < q) (hq : q ≤ b) :
    ∃ ξ ∈ Ioo p q, f q - f p = slopeAt f a b ξ * (q - p) := by
  obtain ⟨ξ, h1, h2⟩ := exists_hasDerivAt_eq_slope f (slopeAt f a b) hpq
    (hf.continuousOn.mono (Icc_subset_Icc hp hq))
    (fun x hx => hasDeriv hf ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine ⟨ξ, h1, ?_⟩
  rw [h2]; field_simp [sub_ne_zero.2 hpq.ne']

lemma slope_cont {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ContinuousOn (slopeAt f a b) (Icc a b) :=
  hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl

lemma chord_const {f g : ℝ → ℝ} {a b c d : ℝ} (hf : DifferentiableOn ℝ f (Icc a b))
    (hg : DifferentiableOn ℝ g (Icc c d))
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, slopeAt f a b x ≤ slopeAt g c d y) (hc : Chord f g a b c d) :
    ∃ m : ℝ, HasStraightPiece f a b m ∧ HasStraightPiece g c d m := by
  obtain ⟨x, u, δ, h1, h2, h3, h4, h5, h6⟩ := hc
  have hd : ∀ t ∈ Ioo 0 δ, HasDerivAt (fun t => g (u + t) - f (x + t))
      (slopeAt g c d (u + t) - slopeAt f a b (x + t)) t := by
    intro t ht
    have a1 := (hasDeriv hg (x := u + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_const_add u t
    have a2 := (hasDeriv hf (x := x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_const_add x t
    exact a1.sub a2
  have hcont : ContinuousOn (fun t => g (u + t) - f (x + t)) (Icc 0 δ) := by
    refine ContinuousOn.sub (hg.continuousOn.comp (by fun_prop) ?_)
      (hf.continuousOn.comp (by fun_prop) ?_)
    · intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmono : MonotoneOn (fun t => g (u + t) - f (x + t)) (Icc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont ?_ ?_
    · rw [interior_Icc]; exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht
      rw [(hd t ht).deriv]
      have := h (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (u + t)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
  have hconst : ∀ t ∈ Icc 0 δ, g (u + t) - f (x + t) = g u - f x := by
    intro t ht
    have a1 := hmono (left_mem_Icc.2 h3.le) ht ht.1
    have a2 := hmono ht (right_mem_Icc.2 h3.le) ht.2
    simp only [add_zero] at a1 a2
    linarith
  have heq : ∀ t ∈ Ioo 0 δ, slopeAt g c d (u + t) = slopeAt f a b (x + t) := by
    intro t ht
    have e : (fun t => g (u + t) - f (x + t)) =ᶠ[nhds t] fun _ => g u - f x := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hconst s hs
    have := (hd t ht).unique ((hasDerivAt_const t _).congr_of_eventuallyEq e)
    linarith
  have hff : ∀ s ∈ Ioo 0 δ, ∀ t ∈ Ioo 0 δ, slopeAt f a b (x + s) = slopeAt f a b (x + t) := by
    have : ∀ s ∈ Ioo 0 δ, ∀ t ∈ Ioo 0 δ, slopeAt f a b (x + s) ≤ slopeAt f a b (x + t) := by
      intro s hs t ht
      rw [← heq t ht]
      exact h _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact fun s hs t ht => le_antisymm (this s hs t ht) (this t ht s hs)
  have hm : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  refine ⟨slopeAt f a b (x + δ / 2), ⟨x + δ / 3, x + δ / 2, by linarith, by linarith, by linarith, ?_⟩,
    ⟨u + δ / 3, u + δ / 2, by linarith, by linarith, by linarith, ?_⟩⟩
  · intro z hz
    have := hff (z - x) ⟨by linarith [hz.1], by linarith [hz.2]⟩ _ hm
    rwa [add_sub_cancel] at this
  · intro z hz
    have h0 : z - u ∈ Ioo 0 δ := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have := hff (z - u) h0 _ hm
    rw [← heq _ h0, add_sub_cancel] at this
    exact this

lemma no_chord {f g : ℝ → ℝ} {a b c d : ℝ} (hf : DifferentiableOn ℝ f (Icc a b))
    (hg : DifferentiableOn ℝ g (Icc c d))
    (h : (∀ x ∈ Icc a b, ∀ y ∈ Icc c d, slopeAt f a b x ≤ slopeAt g c d y) ∨
      (∀ x ∈ Icc a b, ∀ y ∈ Icc c d, slopeAt g c d y ≤ slopeAt f a b x))
    (h' : ¬ ∃ m : ℝ, HasStraightPiece f a b m ∧ HasStraightPiece g c d m) :
    ¬ Chord f g a b c d := by
  intro hc
  rcases h with h | h
  · exact h' (chord_const hf hg h hc)
  · obtain ⟨m, h1, h2⟩ := chord_const hg hf (fun x hx y hy => h y hy x hx) (chord_symm hc)
    exact h' ⟨m, h2, h1⟩

lemma straight_chord {f g : ℝ → ℝ} {a b c d : ℝ} (hf : DifferentiableOn ℝ f (Icc a b))
    (hg : DifferentiableOn ℝ g (Icc c d)) {m : ℝ}
    (h1 : HasStraightPiece f a b m) (h2 : HasStraightPiece g c d m) : Chord f g a b c d := by
  obtain ⟨p, q, hp, hpq, hq, h⟩ := h1
  obtain ⟨p', q', hp', hpq', hq', h'⟩ := h2
  have hδ : 0 < min (q - p) (q' - p') := lt_min (by linarith) (by linarith)
  have l1 := min_le_left (q - p) (q' - p')
  have l2 := min_le_right (q - p) (q' - p')
  set δ := min (q - p) (q' - p')
  refine ⟨p, p', δ, hp, hp', hδ, by linarith, by linarith, ?_⟩
  obtain ⟨ξ, k1, k2⟩ := mvt hf hp (q := p + δ) (by linarith) (by linarith)
  obtain ⟨η, k3, k4⟩ := mvt hg hp' (q := p' + δ) (by linarith) (by linarith)
  rw [k2, k4, h ξ ⟨k1.1.le, by linarith [k1.2]⟩, h' η ⟨k3.1.le, by linarith [k3.2]⟩]
  ring

/-- near any point there are short intervals on which the slope stays below `m` -/
lemma short {φ : ℝ → ℝ} {a b x₀ m : ℝ} (hab : a < b) (hφ : ContinuousOn φ (Icc a b))
    (hx : x₀ ∈ Icc a b) (hm : φ x₀ < m) :
    ∃ ε > 0, ∀ δ, 0 < δ → δ < ε → ∃ x, a ≤ x ∧ x + δ ≤ b ∧ ∀ t ∈ Icc x (x + δ), φ t < m := by
  have h1 : ∀ᶠ t in nhdsWithin x₀ (Icc a b), φ t < m := (hφ x₀ hx).eventually (gt_mem_nhds hm)
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨min ε ((b - a) / 2), lt_min hε (by linarith), fun δ h3 h4 => ?_⟩
  have h5 := lt_of_lt_of_le h4 (min_le_left _ _)
  have h6 := lt_of_lt_of_le h4 (min_le_right _ _)
  by_cases h7 : x₀ + δ ≤ b
  · refine ⟨x₀, hx.1, h7, fun t ht => h2 ⟨?_, by linarith [hx.1, ht.1], by linarith [ht.2]⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  · refine ⟨x₀ - δ, by linarith, by linarith [hx.2],
      fun t ht => h2 ⟨?_, by linarith [ht.1], by linarith [ht.2, hx.2]⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]

lemma slope_le {f g : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hg : ContDiffOn ℝ 1 g (Icc c d))
    (h : ∀ x u δ, a ≤ x → c ≤ u → 0 < δ → x + δ ≤ b → u + δ ≤ d →
      g (u + δ) - g u < f (x + δ) - f x) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, slopeAt g c d y ≤ slopeAt f a b x := by
  intro x hx y hy
  by_contra hlt
  obtain ⟨m, m1, m2⟩ := exists_between (not_le.1 hlt)
  obtain ⟨ε, e1, e2⟩ := short hab (slope_cont hab hf) hx m1
  obtain ⟨ε', e3, e4⟩ := short (φ := fun t => - slopeAt g c d t) (m := -m) hcd
    (slope_cont hcd hg).neg hy (by linarith)
  have hδ : 0 < min ε ε' := lt_min e1 e3
  have l1 := min_le_left ε ε'
  have l2 := min_le_right ε ε'
  obtain ⟨p, p1, p2, p3⟩ := e2 (min ε ε' / 2) (by linarith) (by linarith)
  obtain ⟨u, u1, u2, u3⟩ := e4 (min ε ε' / 2) (by linarith) (by linarith)
  set δ := min ε ε' / 2 with hdef
  have hδ' : 0 < δ := by rw [hdef]; linarith
  have := h p u δ p1 u1 hδ' p2 u2
  obtain ⟨ξ, k1, k2⟩ := mvt (hf.differentiableOn one_ne_zero) p1 (q := p + δ) (by linarith) p2
  obtain ⟨η, k3, k4⟩ := mvt (hg.differentiableOn one_ne_zero) u1 (q := u + δ) (by linarith) u2
  have q1 := p3 ξ ⟨k1.1.le, k1.2.le⟩
  have q2 := u3 η ⟨k3.1.le, k3.2.le⟩
  rw [k2, k4, add_sub_cancel_left, add_sub_cancel_left] at this
  have := lt_of_mul_lt_mul_right this hδ'.le
  linarith

lemma sign_const {f g : ℝ → ℝ} {a b c d : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc c d)) (hc : ¬ Chord f g a b c d) :
    (∀ x u δ, a ≤ x → c ≤ u → 0 < δ → x + δ ≤ b → u + δ ≤ d →
      g (u + δ) - g u < f (x + δ) - f x) ∨
    (∀ x u δ, a ≤ x → c ≤ u → 0 < δ → x + δ ≤ b → u + δ ≤ d →
      f (x + δ) - f x < g (u + δ) - g u) := by
  let S : Set (ℝ × ℝ × ℝ) := {p | a ≤ p.1 ∧ c ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.2 ≤ b ∧
    p.2.1 + p.2.2 ≤ d}
  let Φ : ℝ × ℝ × ℝ → ℝ := fun p => f (p.1 + p.2.2) - f p.1 - (g (p.2.1 + p.2.2) - g p.2.1)
  have hS : Convex ℝ S := by
    rintro p ⟨p1, p2, p3, p4, p5⟩ q ⟨q1, q2, q3, q4, q5⟩ s t hs ht hst
    have ht' : t = 1 - s := by linarith
    subst ht'
    simp only [S, mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith, by nlinarith⟩
    rcases hs.eq_or_lt with h | h
    · subst h; linarith
    · have := mul_pos h p3; have := mul_nonneg ht q3.le; linarith
  have hΦ : ContinuousOn Φ S := by
    refine ContinuousOn.sub (ContinuousOn.sub (hf.comp (by fun_prop) ?_) (hf.comp (by fun_prop) ?_))
      (ContinuousOn.sub (hg.comp (by fun_prop) ?_) (hg.comp (by fun_prop) ?_)) <;>
    · rintro p ⟨p1, p2, p3, p4, p5⟩
      constructor <;> linarith
  have hord := (hS.isPreconnected.image Φ hΦ).ordConnected
  have h0 : (0 : ℝ) ∉ Φ '' S := by
    rintro ⟨p, ⟨p1, p2, p3, p4, p5⟩, h⟩
    exact hc ⟨p.1, p.2.1, p.2.2, p1, p2, p3, p4, p5, sub_eq_zero.1 h⟩
  by_cases hall : ∀ p ∈ S, 0 < Φ p
  · left
    intro x u δ h1 h2 h3 h4 h5
    exact sub_pos.1 (hall (x, u, δ) ⟨h1, h2, h3, h4, h5⟩)
  · right
    push Not at hall
    obtain ⟨p, hp, hp0⟩ := hall
    intro x u δ h1 h2 h3 h4 h5
    by_contra hcon
    exact h0 (hord.out ⟨p, hp, rfl⟩ ⟨(x, u, δ), ⟨h1, h2, h3, h4, h5⟩, rfl⟩
      ⟨hp0, sub_nonneg.2 (not_lt.1 hcon)⟩)

theorem part1 (f g : ℝ → ℝ) (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hg : ContDiffOn ℝ 1 g (Icc c d)) :
    (MeetsAtMostOnce (arc f a b) (arc g c d) ↔
        ((∀ x ∈ Icc a b, ∀ y ∈ Icc c d, slopeAt f a b x ≤ slopeAt g c d y) ∨
          (∀ x ∈ Icc a b, ∀ y ∈ Icc c d, slopeAt g c d y ≤ slopeAt f a b x)) ∧
        ¬ ∃ m : ℝ, HasStraightPiece f a b m ∧ HasStraightPiece g c d m) := by
  have df := hf.differentiableOn one_ne_zero
  have dg := hg.differentiableOn one_ne_zero
  rw [meets_iff]
  constructor
  · intro h
    refine ⟨?_, fun ⟨m, h1, h2⟩ => h (straight_chord df dg h1 h2)⟩
    rcases sign_const hf.continuousOn hg.continuousOn h with h | h
    · exact Or.inr (slope_le hab hcd hf hg h)
    · exact Or.inl (fun x hx y hy => slope_le hcd hab hg hf
        (fun x u δ h1 h2 h3 h4 h5 => h u x δ h2 h1 h3 h5 h4) y hy x hx)
  · rintro ⟨h1, h2⟩
    exact no_chord df dg h1 h2

/-- if some increasing function of the slopes varies by less than its difference at one pair -/
lemma gap {f g : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hg : ContDiffOn ℝ 1 g (Icc c d))
    {θ : ℝ → ℝ} (hθ : StrictMono θ) {x₀ y₀ A B : ℝ}
    (hA : ∀ x ∈ Icc a b, |θ (slopeAt f a b x) - θ (slopeAt f a b x₀)| ≤ A)
    (hB : ∀ y ∈ Icc c d, |θ (slopeAt g c d y) - θ (slopeAt g c d y₀)| ≤ B)
    (h : A + B < |θ (slopeAt f a b x₀) - θ (slopeAt g c d y₀)|) :
    MeetsAtMostOnce (arc f a b) (arc g c d) := by
  rw [part1 f g a b c d hab hcd hf hg]
  have key : (∀ x ∈ Icc a b, ∀ y ∈ Icc c d, slopeAt f a b x < slopeAt g c d y) ∨
      (∀ x ∈ Icc a b, ∀ y ∈ Icc c d, slopeAt g c d y < slopeAt f a b x) := by
    rcases lt_abs.1 h with h | h
    · right; intro x hx y hy
      have h1 := abs_le.1 (hA x hx)
      have h2 := abs_le.1 (hB y hy)
      exact hθ.lt_iff_lt.1 (by linarith [h1.1, h2.2])
    · left; intro x hx y hy
      have h1 := abs_le.1 (hA x hx)
      have h2 := abs_le.1 (hB y hy)
      exact hθ.lt_iff_lt.1 (by linarith [h1.2, h2.1])
  refine ⟨key.imp (fun h x hx y hy => (h x hx y hy).le) (fun h x hx y hy => (h x hx y hy).le), ?_⟩
  rintro ⟨m, ⟨p, q, h1, h2, h3, h4⟩, ⟨p', q', h1', h2', h3', h4'⟩⟩
  have e1 := h4 p ⟨le_rfl, h2.le⟩
  have e2 := h4' p' ⟨le_rfl, h2'.le⟩
  rcases key with k | k
  · have := k p ⟨h1, by linarith⟩ p' ⟨h1', by linarith⟩; linarith
  · have := k p ⟨h1, by linarith⟩ p' ⟨h1', by linarith⟩; linarith

lemma slope_C1 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ContDiffOn ℝ 1 (slopeAt f a b) (Icc a b) :=
  hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)

lemma second_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hM : ∀ x ∈ Icc a b, |slopeAt₂ f a b x| ≤ M) {x₀ : ℝ} (h0 : x₀ ∈ Icc a b) :
    ∀ x ∈ Icc a b, |slopeAt f a b x - slopeAt f a b x₀| ≤ M * (b - a) := by
  intro x hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have := (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le
    ((slope_C1 hab hf).differentiableOn one_ne_zero) hM h0 hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ hM0)
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2, h0.1, h0.2]

lemma integrand (y s : ℝ) :
    |y| / (1 + s ^ 2) ^ (3 / 2 : ℝ) * √(1 + s ^ 2) = |y / (1 + s ^ 2)| := by
  have h : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have e : (1 + s ^ 2) ^ (3 / 2 : ℝ) = (1 + s ^ 2) * √(1 + s ^ 2) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one]
  have h2 : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 h
  rw [e, abs_div, abs_of_pos h]
  field_simp

lemma curv_bound {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    {x₀ : ℝ} (h0 : x₀ ∈ Icc a b) :
    ∀ x ∈ Icc a b, |Real.arctan (slopeAt f a b x) - Real.arctan (slopeAt f a b x₀)|
      ≤ totalCurvature f a b := by
  have hC := slope_C1 hab hf
  set ψ : ℝ → ℝ := fun x => slopeAt₂ f a b x / (1 + slopeAt f a b x ^ 2) with hψ
  have hψc : ContinuousOn ψ (Icc a b) := by
    refine ContinuousOn.div (slope_cont hab hC) ?_ (fun x _ => by positivity)
    exact continuousOn_const.add (hC.continuousOn.pow 2)
  have hT : totalCurvature f a b = ∫ x in a..b, |ψ x| := by
    unfold totalCurvature curvature
    simp_rw [integrand]
    rfl
  have main : ∀ p q, a ≤ p → p ≤ q → q ≤ b →
      |Real.arctan (slopeAt f a b q) - Real.arctan (slopeAt f a b p)| ≤ totalCurvature f a b := by
    intro p q hp hpq hq
    have hsub : Icc p q ⊆ Icc a b := Icc_subset_Icc hp hq
    have hint : IntervalIntegrable ψ MeasureTheory.volume p q :=
      (hψc.mono (by rwa [uIcc_of_le hpq])).intervalIntegrable
    have hint' : IntervalIntegrable (fun x => |ψ x|) MeasureTheory.volume a b :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab.le]; exact hψc.abs)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
      (f := fun x => Real.arctan (slopeAt f a b x)) (f' := ψ)
      (Real.continuous_arctan.comp_continuousOn (hC.continuousOn.mono hsub)) (by
        intro x hx
        have hx' : x ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        refine (hasDeriv (hC.differentiableOn one_ne_zero) hx').arctan.congr_deriv ?_
        change 1 / (1 + slopeAt f a b x ^ 2) * slopeAt₂ f a b x =
          slopeAt₂ f a b x / (1 + slopeAt f a b x ^ 2)
        ring) hint
    rw [← h1, hT]
    refine (intervalIntegral.abs_integral_le_integral_abs hpq).trans ?_
    exact intervalIntegral.integral_mono_interval hp hpq hq
      (Filter.Eventually.of_forall fun x => abs_nonneg _) hint'
  intro x hx
  rcases le_total x₀ x with h | h
  · exact main x₀ x h0.1 h hx.2
  · rw [abs_sub_comm]; exact main x x₀ hx.1 h h0.2

end TwiceMeet


open TwiceMeet
theorem OMA.solution : type_of% @OMA.S_mo_238997_c2.main := by
  intro f g a b c d hab hcd
  refine ⟨part1 f g a b c d hab hcd, ?_⟩
  intro hf hg x₀ hx y₀ hy
  have hf1 := hf.of_le (m := 1) (by norm_num)
  have hg1 := hg.of_le (m := 1) (by norm_num)
  refine ⟨fun h => ?_, fun M N hM hN h => ?_⟩
  · exact gap hab hcd hf1 hg1 Real.arctan_strictMono (curv_bound hab hf hx) (curv_bound hcd hg hy) h
  · exact gap hab hcd hf1 hg1 (θ := id) strictMono_id (second_bound hab hf hM hx)
      (second_bound hcd hg hN hy) h
