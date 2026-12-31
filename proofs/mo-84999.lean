import OMAStatements.S_mo_84999
import Mathlib

-- Problem: mo-84999
-- Upstream: https://mathoverflow.net/questions/84999
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux84999

theorem kl {X : Type} [Fintype X] (P Q : X → ℝ) (hP : ∀ x, 0 < P x) (hQ : ∀ x, 0 < Q x)
    (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) (hne : P ≠ Q) :
    -2 * Real.log (∑ x, Real.sqrt (P x * Q x)) < ∑ x, P x * Real.log (P x / Q x) := by
  let z (x : X) := Real.sqrt (P x * Q x) / P x
  have hz (x) : z x ∈ Set.Ioi (0:ℝ) :=
    div_pos (Real.sqrt_pos.mpr (mul_pos (hP x) (hQ x))) (hP x)
  have h := strictConcaveOn_log_Ioi.lt_map_sum_iff_of_pos'
    (fun i _ => hP i) hP1 (fun x _ => hz x)
  have e (x) : P x * z x = Real.sqrt (P x * Q x) := mul_div_cancel₀ _ (hP x).ne'
  have l (x) : P x * Real.log (z x) = -(1/2) * (P x * Real.log (P x / Q x)) := by
    unfold z
    rw [Real.log_div (Real.sqrt_pos.mpr (mul_pos (hP x) (hQ x))).ne' (hP x).ne',
      Real.log_sqrt (mul_pos (hP x) (hQ x)).le, Real.log_mul (hP x).ne' (hQ x).ne',
      Real.log_div (hP x).ne' (hQ x).ne']
    ring
  simp only [smul_eq_mul, e, l, ← Finset.mul_sum] at h
  set B := ∑ x, Real.sqrt (P x * Q x)
  suffices ∃ j ∈ Finset.univ, z j ≠ B by linarith [h.mpr this]
  by_contra! he
  have a (x) : Q x = P x * B^2 := by
    apply mul_left_cancel₀ (hP x).ne'
    rw [← Real.sq_sqrt (mul_pos (hP x) (hQ x)).le, ← e, he x (Finset.mem_univ x)]
    ring
  have b : ∑ x, Q x = ∑ x, P x * B^2 := Finset.sum_congr rfl fun x _ => a x
  rw [← Finset.sum_mul,hP1,hQ1,one_mul] at b
  exact hne (funext fun x => by rw [a x,← b,mul_one])

theorem core {W : Type} [Fintype W] [DecidableEq W] (a b g : W → ℝ) (ha : ∀ w, 0 ≤ a w)
    (hb : ∀ w, 0 ≤ b w) (hg : ∀ w, g w ^ 2 = a w * b w) (sa : ∑ w, a w = 1)
    (sb : ∑ w, b w = 1) (π₁ π₂ : ℝ) (h1 : 0 < π₁) (h2 : 0 < π₂) (A : Finset W) :
    min π₁ π₂ / 2 * (∑ w, g w) ^ 2 ≤ π₁ * (∑ w ∈ Aᶜ, a w) + π₂ * (∑ w ∈ A, b w) := by
  have hcs : (∑ w, g w) ^ 2 ≤ (∑ w, min (a w) (b w)) * ∑ w, max (a w) (b w) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun w _ => le_min (ha w) (hb w))
      (fun w _ => le_max_of_le_left (ha w))
      (fun w _ => by
        rw [hg w]
        apply le_of_eq
        rcases le_total (a w) (b w) with h | h <;> simp [h, mul_comm])
  have hmax : ∑ w, max (a w) (b w) ≤ 2 := by
    calc ∑ w, max (a w) (b w) ≤ ∑ w, (a w + b w) :=
          Finset.sum_le_sum (fun w _ => max_le (by linarith [hb w]) (by linarith [ha w]))
      _ = 2 := by rw [Finset.sum_add_distrib, sa, sb]; norm_num
  have hmin0 : 0 ≤ ∑ w, min (a w) (b w) := Finset.sum_nonneg (fun w _ => le_min (ha w) (hb w))
  have hm : 0 < min π₁ π₂ := lt_min h1 h2
  have h3 : (∑ w, g w) ^ 2 ≤ 2 * ∑ w, min (a w) (b w) :=
    le_trans hcs (by nlinarith)
  have hsplit : ∑ w, min (a w) (b w) =
      ∑ w ∈ Aᶜ, min (a w) (b w) + ∑ w ∈ A, min (a w) (b w) :=
    (Finset.sum_compl_add_sum A _).symm
  have hA : min π₁ π₂ * ∑ w ∈ Aᶜ, min (a w) (b w) ≤ π₁ * ∑ w ∈ Aᶜ, a w :=
    mul_le_mul (min_le_left _ _) (Finset.sum_le_sum fun w _ => min_le_left _ _)
      (Finset.sum_nonneg fun w _ => le_min (ha w) (hb w)) h1.le
  have hB : min π₁ π₂ * ∑ w ∈ A, min (a w) (b w) ≤ π₂ * ∑ w ∈ A, b w :=
    mul_le_mul (min_le_right _ _) (Finset.sum_le_sum fun w _ => min_le_right _ _)
      (Finset.sum_nonneg fun w _ => le_min (ha w) (hb w)) h2.le
  calc min π₁ π₂ / 2 * (∑ w, g w) ^ 2 ≤ min π₁ π₂ / 2 * (2 * ∑ w, min (a w) (b w)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = min π₁ π₂ * ∑ w ∈ Aᶜ, min (a w) (b w) + min π₁ π₂ * ∑ w ∈ A, min (a w) (b w) := by
        rw [hsplit]; ring
    _ ≤ _ := add_le_add hA hB

end OMA.Aux84999

theorem OMA.solution : type_of% @OMA.S_mo_84999.main := by
  intro X _ _ P₁ P₂ h1 h2 s1 s2 hne π₁ π₂ hπ₁ hπ₂
  have hsymm : ∑ x, Real.sqrt (P₂ x * P₁ x) = ∑ x, Real.sqrt (P₁ x * P₂ x) :=
    Finset.sum_congr rfl (fun x _ => by rw [mul_comm])
  have hBpos : 0 < ∑ x, Real.sqrt (P₁ x * P₂ x) := by
    have hne' : (Finset.univ : Finset X).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h] at s1
      simp at s1
    exact Finset.sum_pos (fun x _ => Real.sqrt_pos.2 (mul_pos (h1 x) (h2 x))) hne'
  refine ⟨-2 * Real.log (∑ x, Real.sqrt (P₁ x * P₂ x)),
    lt_min (OMA.Aux84999.kl P₁ P₂ h1 h2 s1 s2 hne) ?_, ?_⟩
  · rw [← hsymm]
    exact OMA.Aux84999.kl P₂ P₁ h2 h1 s2 s1 (Ne.symm hne)
  · intro n A
    have he : -((n : ℝ) * (-2 * Real.log (∑ x, Real.sqrt (P₁ x * P₂ x)))) =
        ((2 * n : ℕ) : ℝ) * Real.log (∑ x, Real.sqrt (P₁ x * P₂ x)) := by
      push_cast; ring
    rw [he, Real.exp_nat_mul, Real.exp_log hBpos]
    have hpow : (∑ x, Real.sqrt (P₁ x * P₂ x)) ^ (2 * n) =
        (∑ w : Fin n → X, ∏ i, Real.sqrt (P₁ (w i) * P₂ (w i))) ^ 2 := by
      rw [← Fintype.sum_pow (fun x => Real.sqrt (P₁ x * P₂ x)) n]; ring
    rw [hpow]
    refine OMA.Aux84999.core (fun w : Fin n → X => ∏ i, P₁ (w i))
      (fun w : Fin n → X => ∏ i, P₂ (w i))
      (fun w : Fin n → X => ∏ i, Real.sqrt (P₁ (w i) * P₂ (w i)))
      (fun w => Finset.prod_nonneg fun i _ => (h1 _).le)
      (fun w => Finset.prod_nonneg fun i _ => (h2 _).le) ?_ ?_ ?_ π₁ π₂ hπ₁ hπ₂ A
    · intro w
      show (∏ i, Real.sqrt (P₁ (w i) * P₂ (w i))) ^ 2 = (∏ i, P₁ (w i)) * ∏ i, P₂ (w i)
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => Real.sq_sqrt (mul_pos (h1 _) (h2 _)).le)
    · show ∑ w : Fin n → X, ∏ i, P₁ (w i) = 1
      rw [← Fintype.sum_pow P₁ n, s1, one_pow]
    · show ∑ w : Fin n → X, ∏ i, P₂ (w i) = 1
      rw [← Fintype.sum_pow P₂ n, s2, one_pow]
