import OMAReductions.R_mo_265431_R1_H4_R2_H1_R2_H1_R1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

-- Credit: @qtyan0721. OpenAI Codex (GPT-6).
-- Cameron-Lyons, board #2952672 (cyclic grids); see also #380061 for
-- grid prices on a different branch. Here there are no unknown prices.
-- Related tail bounds: #384369 and Rockafellar and Uryasev (2002), Thm 10.
-- Board #2952730 also discusses the rank game.
-- A finite matrix test for the rank game of #420196. The row error
-- budget only uses adjacent differences, scale and first harmonic.
namespace OMA.R_mo_265431_R1_H4_R2_H1_R2_H1_R1_H1_R1
open MeasureTheory Set Filter Topology OMA.S_mo_265431
open OMA.R_mo_265431_R1_H4_R2_H1_R2 (tailIntegrable familyIntegral tailFamily)
open scoped Real ENNReal

/-- A family of finite-dimensional games. At mesh n a periodic function
is only read on the n cyclic nodes (including their periodic copies).
No continuity or exact centering is imposed. The test tolerates errors
in the first harmonic, neighboring samples and the scaled maximum.
The ranks are fixed independently of the mesh. Nonnegative mixtures
may equivalently be tested by LP duality on the finite columns. -/
def H1 : Prop :=
  ∃ (N k : ℕ) (p : Fin k → ℝ) (C : ℝ), 0 < N ∧ 0 ≤ C ∧
    (∀ j, 0 < p j ∧ p j ≤ 1) ∧
    ∀ η : ℝ, 0 < η → ∃ᶠ n : ℕ in atTop,
    let x := fun i : ℕ => (i:ℝ)*(2*π/(n:ℝ))
    let M := fun v : ℕ → ℝ => (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, v i
    let u := fun y : ℝ => Complex.exp ((y:ℂ)*Complex.I)
    let c := fun f : ℝ → ℝ => (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (x i) • u (x i)
    let T := fun (r : ℝ) (f : ℝ → ℝ) =>
      sInf (range fun s : ℝ => r*s + M (fun i => max (f (x i)-s) 0))
    let B := fun (b : Bool) r (f : ℝ → ℝ) => if b then T r f else -T r (-f)
    let g := fun (f : ℝ → ℝ) (t y : ℝ) => max (f y) (f (y-t))
    let a := fun f t => (2:ℝ) • c (g f t)
    let H := fun f t y => g f t y - (a f t * star (u y)).re
    let D := fun f => M fun i => M fun l => g f (x i) (x l) - f (x l)
    let Q := fun f => M fun i => ‖a f (x i)‖
    ∀ (I : Type) [Fintype I] (w : I → ℝ) (F : I → ℝ → ℝ),
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ i, Function.Periodic (F i) (2*π) ∧ ‖c (F i)‖ ≤ η ∧
        ∀ l < n, |F i (x l)| ≤ n*η ∧ |F i (x (l+1))-F i (x l)| ≤ η) →
      ∃ j : Fin k × Bool,
        -(C*η) ≤ ∑ i, w i * ((N:ℝ) *
         (M (fun l => B j.2 (p j.1) (H (F i) (x l))) - B j.2 (p j.1) (F i) -
            p j.1 * Q (F i)) - 4 * D (F i) - 2 * Q (F i))

/-- Simultaneous quadrature for a compact family after **any**
nonexpanding transform, allowing perturbed samples. In particular the
bound does not depend on the stop-loss threshold or the order of ties. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → ℝ → E), Continuous (Function.uncurry f) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ t ∈ Icc (0:ℝ) (2*π), ∀ φ : E → E, (∀ x y, ‖φ x - φ y‖ ≤ ‖x-y‖) →
    ∀ (v : ℕ → E) (r : ℝ), 0 ≤ r →
    (∀ i < n, ‖v i - φ (f t (i*(2*π/(n:ℝ))))‖ ≤ r) →
    ‖(n:ℝ)⁻¹ • (∑ i ∈ Finset.range n, v i) - ∫ x, φ (f t x) ∂angleLaw‖ ≤ ε+r

lemma node_mem {n i : ℕ} (h : i ≤ n) (hn : 0 < n) :
    (i:ℝ)*(2*π/(n:ℝ)) ∈ Icc (0:ℝ) (2*π) := by
  refine ⟨by positivity, ?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity :
    0 ≤ 2*π/(n:ℝ))).trans_eq (mul_div_cancel₀ _ (by positivity))

lemma samples {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : H2) {f : ℝ → E} (hf : Continuous f) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (i*(2*π/(n:ℝ))))
      atTop (𝓝 (∫ x, f x ∂angleLaw)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [q E (fun _ => f) (hf.comp continuous_snd) (ε/2) (by positivity)] with n hn
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hn 0 ⟨le_rfl,by positivity⟩ id (fun _ _ => le_rfl)
    (fun i => f (i*(2*π/(n:ℝ)))) 0 le_rfl (fun _ _ => by simp)) (by linarith)

lemma outer (q : H2) {f : ℝ → ℝ} (hf : Continuous f) (v : ℕ → ℝ → ℝ)
    (approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc (0:ℝ) (2*π), |v n t - f t| ≤ ε) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, v n (i*(2*π/(n:ℝ))))
      atTop (𝓝 (∫ t, f t ∂angleLaw)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [q ℝ (fun _ => f) (hf.comp continuous_snd) (ε/3) (by positivity),
    approx (ε/3) (by positivity),eventually_gt_atTop (0:ℕ)] with n hn hv hp
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (hn 0 ⟨le_rfl,by positivity⟩ id (fun _ _ => le_rfl)
    (fun i => v n (i*(2*π/(n:ℝ)))) (ε/3) (by positivity) ?_) (by linarith)
  exact fun i hi => by simpa only [id,Real.norm_eq_abs] using hv _ (node_mem hi.le hp)

lemma admissible (q : H2) (u : ℝ → ℂ) (hu : Continuous u)
    {f : ℝ → ℝ} (hf : Continuous f) (hc : (∫ x, f x • u x ∂angleLaw) = 0)
    (η : ℝ) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let x := fun i : ℕ => (i:ℝ)*(2*π/(n:ℝ))
      ‖(n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (x i) • u (x i)‖ ≤ η ∧
      ∀ l < n, |f (x l)| ≤ n*η ∧ |f (x (l+1))-f (x l)| ≤ η := by
  have tr := samples q (f := fun x => f x • u x) (hf.smul hu)
  rw [hc] at tr
  have K := isCompact_Icc (a := (0:ℝ)) (b := 2*π)
  obtain ⟨B,hB⟩ := K.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (K.uniformContinuousOn_of_continuous hf.continuousOn) η he
  filter_upwards [Metric.tendsto_nhds.mp tr η he,eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (2*π)).eventually (gt_mem_nhds hd),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (B/η))]
      with n hn hp hs hb
  rw [dist_zero_right] at hn
  refine ⟨hn.le,fun l hl => ⟨?_,?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (hB _ (node_mem hl.le hp)).trans ((div_le_iff₀ he).mp hb)
  · rw [← Real.dist_eq]
    apply le_of_lt (hh _ (node_mem hl hp) _ (node_mem hl.le hp) ?_)
    rw [Real.dist_eq,Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left,
      abs_of_nonneg (by positivity : 0 ≤ 2*π/(n:ℝ))]
    exact hs

lemma pass_game {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ)
    (v : ℕ → I → J → ℝ) (u : I → J → ℝ) (C : ℝ)
    (hc : ∀ i j, Tendsto (fun n => v n i j) atTop (𝓝 (u i j)))
    (win : ∀ η : ℝ, 0 < η → ∃ᶠ n in atTop, ∃ j, -(C*η) ≤ ∑ i, w i * v n i j) :
    ∃ j, 0 ≤ ∑ i, w i * u i j := by
  have step (η : ℝ) (he : 0 < η) : ∃ j, -(C*η) ≤ ∑ i, w i * u i j := by
    obtain ⟨j,hj⟩ := frequently_exists.mp (win η he)
    exact ⟨j, le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
      (tendsto_finsetSum _ (fun i _ => (hc i j).const_mul (w i))) hj⟩
  have h : ∃ᶠ m : ℕ in atTop, ∃ j, -(C*((1:ℝ)/(m:ℝ))) ≤ ∑ i, w i * u i j :=
    ((eventually_gt_atTop (0:ℕ)).mono (fun m hm => step _ (by positivity :
      0 < (1:ℝ)/(m:ℝ)))).frequently
  obtain ⟨j,hj⟩ := frequently_exists.mp h
  have ht := ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_mul C).neg
  rw [mul_zero,neg_zero] at ht
  exact ⟨j,le_of_tendsto_of_frequently ht hj⟩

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

private lemma stab {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    let T := fun (p : ℝ) (f : ℝ → ℝ) =>
      sInf (Set.range fun s : ℝ => p*s + ∫ x, max (f x - s) 0 ∂angleLaw)
    ∀ f g : ℝ → ℝ, Integrable f angleLaw → Integrable g angleLaw → ∀ r : ℝ,
      T p f ≤ T p g + p*r + ∫ x, max (f x - g x - r) 0 ∂angleLaw := by
  intro T f g hf hg r
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  change _ ≤ sInf (Set.range fun s : ℝ => p*s + ∫ x, max (g x - s) 0 ∂angleLaw)
  apply le_csInf (range_nonempty _)
  rintro _ ⟨s,rfl⟩
  have hu : T p f ≤ p*(s+r) + ∫ x, max (f x-(s+r)) 0 ∂angleLaw :=
    csInf_le (stop_bdd hp hq hf) (mem_range_self (s+r))
  have e : Integrable (fun x => max (f x - g x - r) 0) angleLaw :=
    excess_integrable (hf.sub hg) r
  have h : (∫ x, max (f x-(s+r)) 0 ∂angleLaw) ≤
      ∫ x, max (g x-s) 0 + max (f x-g x-r) 0 ∂angleLaw := by
    apply integral_mono (excess_integrable hf _) ((excess_integrable hg s).add e)
    intro x
    change max (f x - (s + r)) 0 ≤ max (g x - s) 0 + max (f x - g x - r) 0
    apply max_le
    · linarith [le_max_left (g x-s) (0:ℝ), le_max_left (f x-g x-r) (0:ℝ)]
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  rw [integral_add (excess_integrable hg s) e] at h
  linarith

lemma inf_perturb {F G : ℝ → ℝ} {r : ℝ}
    (hf : BddBelow (range F)) (h : ∀ s, |G s - F s| ≤ r) :
    |sInf (range G) - sInf (range F)| ≤ r := by
  have hl (s : ℝ) : sInf (range F) - r ≤ G s := by
    linarith [(abs_le.mp (h s)).1,csInf_le hf (mem_range_self s)]
  have hh : ∀ x ∈ range G, sInf (range F) - r ≤ x := by
    rintro _ ⟨s,rfl⟩
    exact hl s
  have hb : BddBelow (range G) := ⟨_,hh⟩
  have hu : sInf (range G) - r ≤ sInf (range F) := by
    apply le_csInf (range_nonempty _)
    rintro _ ⟨s,rfl⟩
    linarith [(abs_le.mp (h s)).2,csInf_le hb (mem_range_self s)]
  exact abs_le.mpr ⟨by linarith [le_csInf (range_nonempty _) hh], by linarith⟩

lemma approx_top (q : H2) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (F : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry F))
    (G : ℕ → ℝ → ℝ → ℝ)
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) (2*π),
      ∀ x : ℝ, |G n t x - F t x| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) (2*π),
      |sInf (range fun s : ℝ => p*s +
          (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, max (G n t (i*(2*π/(n:ℝ)))-s) 0)
       - sInf (range fun s : ℝ => p*s + ∫ x, max (F t x-s) 0 ∂angleLaw)| ≤ ε := by
  intro ε he
  filter_upwards [q ℝ F hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with n hn hG
  intro t ht
  have hi : Integrable (F t) angleLaw :=
    tailIntegrable (hf.comp (continuous_const.prodMk continuous_id))
  apply inf_perturb (stop_bdd hp hq hi)
  intro s
  rw [add_sub_add_left_eq_sub,← Real.norm_eq_abs]
  have hh (x y : ℝ) : ‖max (x-s) 0 - max (y-s) 0‖ ≤ ‖x-y‖ := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x-s) (y-s) 0
  refine (hn t ht (fun x => max (x-s) 0) hh _ (ε/2) (by positivity) ?_).trans
    (le_of_eq (by ring))
  intro i _
  exact (hh _ _).trans (by simpa only [Real.norm_eq_abs] using hG t ht (i*(2*π/(n:ℝ))))

lemma rank_limit (q : H2) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (F : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry F))
    (G : ℕ → ℝ → ℝ → ℝ)
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) (2*π),
      ∀ x : ℝ, |G n t x - F t x| ≤ ε) :
    let x := fun (n i : ℕ) => (i:ℝ)*(2*π/(n:ℝ))
    let M := fun (n : ℕ) (v : ℕ → ℝ) => (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, v i
    let T := fun (n : ℕ) (f : ℝ → ℝ) =>
      sInf (range fun s : ℝ => p*s + M n (fun i => max (f (x n i)-s) 0))
    let S := fun f : ℝ → ℝ =>
      sInf (range fun s : ℝ => p*s + ∫ y, max (f y-s) 0 ∂angleLaw)
    Tendsto (fun n => M n (fun i => T n (G n (x n i)))) atTop
      (𝓝 (∫ t, S (F t) ∂angleLaw)) := by
  intro x M T S
  exact outer q (tailFamily p S (stab hp hq) hf) (fun n t => T n (G n t))
    (approx_top q hp hq F hf G hg)

set_option maxHeartbeats 2500000 in
lemma payoff_limit (q : H2) {p : ℝ} (hp : 0 < p) (hq : p ≤ 1) (b : Bool)
    (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    let u := fun y : ℝ => Complex.exp ((y:ℂ)*Complex.I)
    let g := fun t y : ℝ => max (f y) (f (y-t))
    let a := fun t => (2:ℝ) • (∫ y, g t y • u y ∂angleLaw)
    let H := fun t y => g t y - (a t * star (u y)).re
    let x := fun (n i : ℕ) => (i:ℝ)*(2*π/(n:ℝ))
    let M := fun (n : ℕ) (v : ℕ → ℝ) => (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, v i
    let A := fun (n : ℕ) (t : ℝ) => (2:ℝ) • ((n:ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, g t (x n i) • u (x n i))
    let G := fun n t y => g t y - (A n t * star (u y)).re
    let T := fun (n : ℕ) (z : ℝ → ℝ) =>
      sInf (range fun s : ℝ => p*s + M n (fun i => max (z (x n i)-s) 0))
    let S := fun z : ℝ → ℝ =>
      sInf (range fun s : ℝ => p*s + ∫ y, max (z y-s) 0 ∂angleLaw)
    let B := fun n (z : ℝ → ℝ) => if b then T n z else -T n (-z)
    let R := fun z : ℝ → ℝ => if b then S z else -S (-z)
    let Q := fun n => M n fun i => ‖A n (x n i)‖
    let D := fun n => M n fun i => M n fun l => g (x n i) (x n l) - f (x n l)
    let q₀ := ∫ t, ‖a t‖ ∂angleLaw
    let d₀ := ∫ t, ∫ y, g t y - f y ∂angleLaw ∂angleLaw
    Tendsto (fun n => (N:ℝ) * (M n (fun i => B n (G n (x n i))) - B n f - p * Q n)
      - 4 * D n - 2 * Q n) atTop
      (𝓝 ((N:ℝ) * ((∫ t, R (H t) ∂angleLaw) - R f - p * q₀) - 4 * d₀ - 2 * q₀)) := by
  intro u g a H x M A G T S B R Q D q₀ d₀
  have hu : Continuous u := by unfold u; fun_prop
  have hg : Continuous (Function.uncurry g) := by unfold Function.uncurry g; fun_prop
  have hga : Continuous (Function.uncurry (fun t y => g t y • u y)) :=
    hg.smul (hu.comp continuous_snd)
  have ha : Continuous a := (continuous_const (y := (2:ℝ))).smul (familyIntegral hga)
  have hH : Continuous (Function.uncurry H) :=
    hg.sub (Complex.continuous_re.comp ((ha.comp continuous_fst).mul
      (hu.comp continuous_snd).star))
  have close (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) (2*π), ‖A n t - a t‖ ≤ ε := by
    filter_upwards [q ℂ _ hga (ε/2) (by positivity)] with n hn
    intro t ht
    unfold A a
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := hn t ht id (fun _ _ => le_rfl) (fun i => g t (x n i) • u (x n i))
      0 le_rfl (fun _ _ => by simp [x])
    simp only [id_eq,add_zero] at hh
    unfold x at *
    linarith only [hh]
  have hQ : Tendsto Q atTop (𝓝 q₀) := by
    apply outer q ha.norm (fun n t => ‖A n t‖)
    intro ε he
    filter_upwards [close ε he] with n hn
    exact fun t ht => (abs_norm_sub_norm_le _ _).trans (hn t ht)
  have hg' : Continuous (Function.uncurry (fun t y => g t y - f y)) :=
    hg.sub (hf.comp continuous_snd)
  have hD : Tendsto D atTop (𝓝 d₀) := by
    apply outer q (familyIntegral hg') (fun n t => M n fun l => g t (x n l) - f (x n l))
    intro ε he
    filter_upwards [q ℝ _ hg' ε he] with n hn
    intro t ht
    simpa only [id_eq,add_zero,Real.norm_eq_abs,x,M] using
      hn t ht id (fun _ _ => le_rfl) (fun i => g t (x n i) - f (x n i)) 0 le_rfl
        (fun _ _ => by simp [x])
  have hG : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) (2*π),
      ∀ y, |G n t y - H t y| ≤ ε := by
    intro ε he
    filter_upwards [close ε he] with n hn
    intro t ht y
    have t1 := Complex.abs_re_le_norm ((A n t - a t)*star (u y))
    rw [norm_mul,norm_star,show ‖u y‖ = 1 from Complex.norm_exp_ofReal_mul_I y,mul_one,
      sub_mul,Complex.sub_re] at t1
    unfold G H
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact t1.trans (hn t ht)
  have hB : Tendsto (fun n => M n fun i => B n (G n (x n i))) atTop
      (𝓝 (∫ t, R (H t) ∂angleLaw)) := by
    unfold B R
    cases b
    · simp only [Bool.false_eq_true, if_false,integral_neg]
      have hneg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) (2*π),
          ∀ y, |(-G n t) y - (-H t) y| ≤ ε := by
        intro ε he
        filter_upwards [hG ε he] with n hn
        intro t ht y
        simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm] using hn t ht y
      have hlim : Tendsto (fun n => M n (fun i => T n (-G n (x n i)))) atTop
          (𝓝 (∫ t, S (-H t) ∂angleLaw)) :=
        rank_limit q hp.le hq (fun t => -H t) hH.neg (fun n t => -G n t) hneg
      simpa only [M,Finset.sum_neg_distrib,smul_neg] using hlim.neg
    · exact rank_limit q hp.le hq H hH G hG
  have ht (z : ℝ → ℝ) (hz : Continuous z) :
      Tendsto (fun n => T n z) atTop (𝓝 (S z)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [approx_top q hp.le hq (fun _ => z) (hz.comp continuous_snd)
      (fun _ _ => z) (fun δ hd => Eventually.of_forall (fun _ _ _ _ => by simp [hd.le]))
        (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq]
    exact (hn 0 ⟨le_rfl,by positivity⟩).trans_lt (by linarith)
  have hB0 : Tendsto (fun n => B n f) atTop (𝓝 (R f)) := by
    unfold B R
    cases b
    · exact (ht (-f) hf.neg).neg
    · exact ht f hf
  exact ((((hB.sub hB0).sub (hQ.const_mul p)).const_mul (N:ℝ)).sub
    (hD.const_mul 4)).sub (hQ.const_mul 2)

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_mo_265431_R1_H4_R2_H1_R2_H1_R1.H1 := by
  intro game quad
  obtain ⟨N,k,p,C,hN,_,hp,win⟩ := game
  let T := fun (r : ℝ) (f : ℝ → ℝ) =>
    sInf (range fun s : ℝ => r*s + ∫ y, max (f y-s) 0 ∂angleLaw)
  let B := fun (b : Bool) r (f : ℝ → ℝ) => if b then T r f else -T r (-f)
  let u := fun y : ℝ => Complex.exp ((y:ℂ)*Complex.I)
  let X := {f : ℝ → ℝ // Continuous f ∧ Function.Periodic f (2*π) ∧
    (∫ y, f y • u y ∂angleLaw) = 0}
  let g := fun (f : X) (t y : ℝ) => max (f.val y) (f.val (y-t))
  let a := fun f t => (2:ℝ) • (∫ y, g f t y • u y ∂angleLaw)
  let H := fun f t y => g f t y - (a f t * star (u y)).re
  let D := fun f : X => ∫ t, ∫ y, g f t y - f.val y ∂angleLaw ∂angleLaw
  let Q := fun f : X => ∫ t, ‖a f t‖ ∂angleLaw
  let x := fun (n i : ℕ) => (i:ℝ)*(2*π/(n:ℝ))
  let M := fun (n : ℕ) (v : ℕ → ℝ) => (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, v i
  let c := fun (n : ℕ) (f : ℝ → ℝ) => (n:ℝ)⁻¹ •
    ∑ i ∈ Finset.range n, f (x n i) • u (x n i)
  let U := fun (n : ℕ) (r : ℝ) (f : ℝ → ℝ) =>
    sInf (range fun s : ℝ => r*s + M n (fun i => max (f (x n i)-s) 0))
  let V := fun n (b : Bool) r (f : ℝ → ℝ) => if b then U n r f else -U n r (-f)
  let A := fun n f t => (2:ℝ) • c n (g f t)
  let G := fun n f t y => g f t y - (A n f t * star (u y)).re
  let d := fun n (f : X) => M n fun i => M n fun l => g f (x n i) (x n l) - f.val (x n l)
  let e := fun n f => M n fun i => ‖A n f (x n i)‖
  refine ⟨N,hN,?_⟩
  intro I fi w F hw hs
  let v := fun (n : ℕ) (i : I) (j : Fin k × Bool) =>
    (N:ℝ) * (M n (fun l => V n j.2 (p j.1) (G n (F i) (x n l))) -
      V n j.2 (p j.1) (F i).val - p j.1 * e n (F i)) - 4 * d n (F i) - 2 * e n (F i)
  let y := fun (i : I) (j : Fin k × Bool) =>
    (N:ℝ) * ((∫ t, B j.2 (p j.1) (H (F i) t) ∂angleLaw) -
      B j.2 (p j.1) (F i).val - p j.1 * Q (F i)) - 4 * D (F i) - 2 * Q (F i)
  have hc (i : I) (j : Fin k × Bool) : Tendsto (fun n => v n i j) atTop (𝓝 (y i j)) :=
    payoff_limit quad (hp j.1).1 (hp j.1).2 j.2 N (F i).property.1
  have row (η : ℝ) (he : 0 < η) :
      ∃ᶠ n in atTop, ∃ j, -(C*η) ≤ ∑ i, w i * v n i j := by
    have hu : Continuous u := by unfold u; fun_prop
    have hgood : ∀ᶠ n : ℕ in atTop, ∀ i, ‖c n (F i).val‖ ≤ η ∧
        ∀ l < n, |(F i).val (x n l)| ≤ n*η ∧
          |(F i).val (x n (l+1)) - (F i).val (x n l)| ≤ η :=
      eventually_all.mpr fun i =>
        admissible quad u hu (F i).property.1 (F i).property.2.2 η he
    exact ((win η he).and_eventually hgood).mono fun n hn =>
      hn.1 I w (fun i => (F i).val) hw hs (fun i => ⟨(F i).property.2.1,hn.2 i⟩)
  obtain ⟨j,hj⟩ := pass_game w v y C hc row
  exact ⟨p j.1,j.2,(hp j.1).1,(hp j.1).2,hj⟩

end OMA.R_mo_265431_R1_H4_R2_H1_R2_H1_R1_H1_R1
