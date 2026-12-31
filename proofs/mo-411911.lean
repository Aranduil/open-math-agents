import OMAStatements.S_mo_411911
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

open OMA.S_mo_411911

open Real

-- Use the same family at frequencies 1 and 1/2.
lemma second_cos_scale (a t : ℝ) :
    iteratedDeriv 2 (fun x => cos (x/a)) t = -(cos (t/a) * (1/a)^2) := by
  have h (x : ℝ) := (hasDerivAt_id x).div_const a
  have e : deriv (fun x : ℝ => cos (x/a)) = fun x => -sin (x/a) * (1/a) :=
    funext fun x => (h x).cos.deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,e]
  refine (((h t).sin.neg.mul_const (1/a)).congr_deriv ?_).deriv
  simp only [id]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411911.main) := by
  intro h
  have hab : -(π / 2) < π / 2 := by linarith [pi_pos]
  have key := h ℝ (Set.Ioo (-(π / 2)) (π / 2)) (fun _ => 1 / 4) cos
    (fun x => cos (x / 2)) (3 / 4) isOpen_Ioo (isConnected_Ioo hab)
    (Metric.isBounded_Ioo _ _) contDiffOn_const (fun _ _ => by norm_num)
    contDiff_cos.contDiffOn continuous_cos.continuousOn
    (fun x hx => cos_pos_of_mem_Ioo hx)
    (by
      intro x hx
      rw [frontier_Ioo hab] at hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl <;> simp)
    (by norm_num)
    (by
      intro x _
      have hx := second_cos_scale 1 x
      simp only [div_one,one_pow,mul_one] at hx
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real,hx]
      ring)
    (by fun_prop)
    (by fun_prop)
    (by
      intro x _
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, second_cos_scale]
      ring)
  have h1 : sSup ((fun x => |cos (x / 2)|) '' Set.Ioo (-(π / 2)) (π / 2)) = 1 := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨0, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, by simp⟩, ?_⟩
    rintro y ⟨x, _, rfl⟩
    exact abs_cos_le_one _
  have h2 : sSup ((fun x => |cos (x / 2)|) '' frontier (Set.Ioo (-(π / 2)) (π / 2)))
      = √2 / 2 := by
    rw [frontier_Ioo hab, Set.image_pair]
    have e1 : -(π / 2) / 2 = -(π / 4) := by ring
    have e2 : π / 2 / 2 = π / 4 := by ring
    simp only [e1, e2, cos_neg, cos_pi_div_four, Set.pair_eq_singleton, csSup_singleton]
    rw [abs_of_pos (by positivity)]
  rw [h1, h2] at key
  have hs : √2 < 2 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  linarith
