import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1
import Mathlib
-- Credit: @drdedge
/- Uniform Picard approximation. The finite index set of terms depends only
on input dimension and depth. It includes repeated exponents. This lets us
control coefficient growth independently of the output dimension. -/
open Finset
namespace QuadJet
noncomputable section
variable {k m : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℂ
def mon (w : Vec k) (e : Fin k → ℕ) := ∏ q, w q ^ e q

lemma linear (L : Vec k →L[ℂ] Vec m) (w : Vec k) :
    (∑ i : Fin k, mon w (fun q => if q = i then 1 else 0) •
      L (Pi.single i (1 : ℂ))) = L w := by
  have aux (i : Fin k) : mon w (fun q => if q = i then 1 else 0) = w i := by
    unfold mon
    rw [prod_eq_single i]
    · simp
    · intro j _ hn
      simp [hn]
    · simp
  simp_rw [aux]
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

lemma quadratic {I : Type} [Fintype I] (e : I → Fin k → ℕ) (c : I → Vec m)
    (B : Vec m →L[ℂ] Vec m →L[ℂ] Vec m) (w : Vec k) :
    (∑ i : I × I, mon w (e i.1 + e i.2) • B (c i.1) (c i.2)) =
      B (∑ i, mon w (e i) • c i) (∑ i, mon w (e i) • c i) := by
  rw [Fintype.sum_prod_type, map_sum B, ContinuousLinearMap.sum_apply]
  simp only [map_sum, map_smul,
    ContinuousLinearMap.smul_apply, smul_smul, mon, Pi.add_apply, pow_add, prod_mul_distrib, mul_comm]

lemma control {M C r : ℝ} {x y : Vec m} {T : ℕ}
    (B : Vec m →L[ℂ] Vec m →L[ℂ] Vec m)
    (hM : 1 ≤ M) (hC : M ≤ C) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hb : ‖B‖ ≤ M) (hy : ‖y‖ ≤ M * r) (hd : ‖y-x‖ ≤ C * r^(T+1)) :
    ‖B y y - B x x‖ ≤ (M*C*M + M*(M+C)*C) * r^(T+1+1) := by
  have hx : ‖x‖ ≤ (M+C)*r := by
    rw [add_mul]
    have a := norm_add_le y (x-y)
    rw [add_sub_cancel, norm_sub_rev] at a
    exact a.trans (add_le_add hy (hd.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr hr' (by omega : 1 ≤ T+1) |>.trans_eq (pow_one r)) (by linarith))))
  have h (a b : Vec m) : ‖B a b‖ ≤ M * ‖a‖ * ‖b‖ :=
    (B a).le_opNorm b |>.trans (mul_le_mul_of_nonneg_right
      ((B.le_opNorm a).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _))
  rw [show B y y - B x x = B (y-x) y + B x (y-x) by
    rw [map_sub, ContinuousLinearMap.sub_apply, map_sub]; abel]
  calc
    _ ≤ M * ‖y-x‖ * ‖y‖ + M * ‖x‖ * ‖y-x‖ :=
      (norm_add_le _ _).trans (add_le_add (h _ _) (h _ _))
    _ ≤ M * (C*r^(T+1)) * (M*r) + M * ((M+C)*r) * (C*r^(T+1)) := by
      have : 0 ≤ M := by linarith
      have pc : 0 ≤ C := by linarith
      gcongr
    _ = _ := by ring

lemma expand (k t : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ (I : Type) (_ : Fintype I) (e : I → Fin k → ℕ) (C : ℝ), M ≤ C ∧
      ∀ (m : ℕ) (L : Vec k →L[ℂ] Vec m) (B : Vec m →L[ℂ] Vec m →L[ℂ] Vec m),
      ‖L‖ ≤ M → ‖B‖ ≤ M →
      ∃ c : I → Vec m, (∀ i, ‖c i‖ ≤ C) ∧
        ∀ (w : Vec k) (y : Vec m), ‖w‖ ≤ 1 → ‖y‖ ≤ M * ‖w‖ →
        y = L w + B y y → ‖y - ∑ i, mon w (e i) • c i‖ ≤ C * ‖w‖^(t+1) := by
  classical
  induction t with
  | zero =>
    refine ⟨Empty, inferInstance, Empty.elim, M, le_rfl, fun m L B hl hb =>
      ⟨Empty.elim, fun i => i.elim, ?_⟩⟩
    intro w y hw hy eq
    simpa using hy
  | succ t ih =>
    obtain ⟨I, fI, e, C, hc, h⟩ := ih
    let D := max M (max (M*C*C) (M*C*M + M*(M+C)*C))
    refine ⟨Fin k ⊕ (I × I), inferInstance,
      Sum.elim (fun i q => if q=i then 1 else 0) (fun i => e i.1 + e i.2),
      D, le_max_left _ _, ?_⟩
    intro m L B hl hb
    obtain ⟨c,hc',happ⟩ := h m L B hl hb
    refine ⟨Sum.elim (fun i => L (Pi.single i (1:ℂ))) (fun i => B (c i.1) (c i.2)), ?_, ?_⟩
    · rintro (i|⟨i,j⟩)
      · refine le_trans (L.le_opNorm _) (le_trans ?_ (le_max_left _ _))
        simpa [Pi.norm_single] using hl
      · refine le_trans ((B (c i)).le_opNorm _) (le_trans ?_
          (le_trans (le_max_left _ _) (le_max_right _ _)))
        have pc : 0 ≤ C := by linarith
        exact mul_le_mul ((B.le_opNorm _).trans
          (mul_le_mul hb (hc' i) (norm_nonneg _) (by linarith))) (hc' j)
          (norm_nonneg _) (by positivity)
    · intro w y hw hy eq
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, linear, quadratic]
      have a := control B hM hc (norm_nonneg w) hw hb hy (happ w y hw hy eq)
      conv_lhs => arg 1; lhs; rw [eq]
      rw [add_sub_add_left_eq_sub]
      exact a.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
        (le_max_right _ _)) (by positivity))

lemma truncate {I : Type} [Fintype I] {T : ℕ} (e : I → Fin k → ℕ)
    (c : I → ℂ) {C : ℝ} (pc : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C) :
    ∃ P : (Fin k → Fin T) → ℂ, (∀ b, ‖P b‖ ≤ Fintype.card I * C) ∧
      ∀ w : Vec k, ‖w‖ ≤ 1 →
        ‖(∑ i, c i * mon w (e i)) - ∑ b, P b * mon w (fun q => (b q).val)‖ ≤
          (Fintype.card I * C) * ‖w‖^T := by
  classical
  let v := fun (b : Fin k → Fin T) q => (b q).val
  refine ⟨fun b => ∑ i, if e i = v b then c i else 0, ?_, ?_⟩
  · intro b
    refine le_trans (norm_sum_le _ _) ?_
    simpa using (sum_le_card_nsmul univ (fun i => ‖if e i = v b then c i else 0‖)
      C (fun i _ => by split <;> simp [hc, pc]))
  intro w hw
  change ‖_ - ∑ b, _ * mon w (v b)‖ ≤ _
  simp_rw [sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin k → Fin T))), ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  by_cases h : ∀ q, e i q < T
  · let b : Fin k → Fin T := fun q => ⟨e i q, h q⟩
    rw [sum_eq_single b]
    · have eq : e i = v b := rfl
      rw [if_pos eq, ← eq, sub_self, norm_zero]
      positivity
    · intro a _ ne
      have hn : e i ≠ v a := fun ha => ne (funext fun q =>
        Fin.ext (congrFun ha q).symm)
      rw [if_neg hn, zero_mul]
    · simp
  push Not at h
  obtain ⟨q,hq⟩ := h
  have hn (b : Fin k → Fin T) : e i ≠ v b := fun ha =>
    (not_lt_of_ge hq) ((congrFun ha q).symm ▸ (b q).isLt)
  simp only [if_neg (hn _), zero_mul, sum_const_zero, sub_zero, norm_mul]
  refine mul_le_mul (hc i) ?_ (norm_nonneg _) pc
  unfold mon
  rw [norm_prod, ← mul_prod_erase _ _ (mem_univ q)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
    (fun a _ => ?_))).trans ?_
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm w a).trans hw)
  · rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w q) _).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hw hq)

end
end QuadJet

open QuadJet

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1.H2 := by
  classical
  intro k T ht M hm
  obtain ⟨I, fI, e, C, hc, f⟩ := expand k (T-1) hm
  let N : ℝ := Fintype.card (Option I) * C
  have pc : 0 ≤ C := by linarith
  have pn : 0 ≤ N := by unfold N; positivity
  refine ⟨C + N, by linarith, ?_⟩
  intro m
  dsimp only
  intro L B d j hl hb hd
  obtain ⟨c, cc, ap⟩ := f m L B hl hb
  let E : Option I → Fin k → ℕ := fun i => Option.elim i 0 e
  let A : Option I → ℂ := fun i => i.elim d (fun t => c t j)
  have ac : ∀ i, ‖A i‖ ≤ C := by
    rintro (_|i)
    · exact hd.trans hc
    · exact (norm_le_pi_norm (c i) j).trans (cc i)
  obtain ⟨P,bp,tr⟩ := truncate (T := T) E A pc ac
  refine ⟨P, fun b => (bp b).trans (le_add_of_nonneg_left pc), ?_⟩
  intro w y hw hy eq
  have h := ap w y hw hy eq
  rw [Nat.sub_add_cancel ht] at h
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, A i * mon w (E i)) _).trans
    (add_le_add ?_ (tr w hw))
  have aux := (norm_le_pi_norm _ j).trans h
  rw [Fintype.sum_option]
  simp only [A, E, Option.elim_none, Option.elim_some, mon, Pi.zero_apply, pow_zero,
    prod_const_one, mul_one, add_sub_add_left_eq_sub]
  simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon,
    mul_comm] using aux
