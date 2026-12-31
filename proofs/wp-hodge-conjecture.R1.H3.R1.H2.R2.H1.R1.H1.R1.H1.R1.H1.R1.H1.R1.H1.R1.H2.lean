import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
-- Credit: @drdedge
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Polynomial approximation on the unit polydisc for the H2 step of
-- @William7743's reduction #400785. All estimates use the sup norm.
namespace WholeDiscSeries

open Metric Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {B : ℝ}

private noncomputable def coeff (m : ℕ) (g : ℂ → E) : E :=
  (m.factorial : ℂ)⁻¹ • iteratedDeriv m g 0

private theorem coeff_bound {g : ℂ → E} (h : DifferentiableOn ℂ g (ball 0 3))
    (hb : ∀ z ∈ ball 0 3, ‖g z‖ ≤ B) (m : ℕ) :
    ‖coeff m g‖ ≤ B * (1/2)^m := by
  have h2 : DiffContOnCl ℂ g (ball (0 : ℂ) 2) :=
    (h.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by norm_num : (2:ℝ)<3)))).diffContOnCl
  have hs := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
      (by norm_num : (0:ℝ)<2) h2 (C := B)
      (fun z hz => hb z (sphere_subset_ball (by norm_num : (2:ℝ)<3) hz))
  have hfac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [coeff, norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [div_pow, one_pow]
  exact le_of_eq (by field_simp)

private theorem tail_bound {g : ℂ → E} (h : DifferentiableOn ℂ g (ball 0 3))
    (hb : ∀ z ∈ ball 0 3, ‖g z‖ ≤ B) (hB : 0 ≤ B)
    (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖g z - ∑ m ∈ Finset.range N, z^m • coeff m g‖ ≤
      2 * B * (‖z‖/2)^N := by
  have hmem : z ∈ ball (0 : ℂ) 3 := by
    rw [mem_ball_iff_norm, sub_zero]
    linarith
  have hsum : HasSum (fun m => z^m • coeff m g) (g z) := by
    apply (Complex.hasSum_taylorSeries_on_ball h hmem).congr_fun
    intro m
    simp only [sub_zero, coeff, smul_comm (z^m)]
  have hest (m : ℕ) : ‖z^m • coeff m g‖ ≤ B * (‖z‖/2)^m := by
    rw [norm_smul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (coeff_bound h hb m) (by positivity)).trans ?_
    rw [div_pow, div_pow]
    exact le_of_eq (by ring)
  rw [norm_sub_rev]
  refine (norm_sub_le_of_geometric_bound_of_hasSum (by linarith : ‖z‖/2 < 1)
    hest hsum N).trans ?_
  apply (div_le_iff₀ (by linarith : 0 < 1 - ‖z‖/2)).2
  nlinarith [mul_nonneg (show 0 ≤ B * (‖z‖/2)^N by positivity) (sub_nonneg.mpr hz)]

-- On each transverse disc, divided Taylor remainders form a uniformly
-- convergent family of holomorphic functions. Only separate regularity
-- of the original function is needed for this induction.
private theorem slices {g : ℂ → ℂ → E} (hB : 0 ≤ B)
    (h : ∀ w ∈ ball 0 3, DifferentiableOn ℂ (g w) (ball 0 3))
    (h' : ∀ z ∈ ball 0 3, DifferentiableOn ℂ (fun w => g w z) (ball 0 3))
    (hb : ∀ w ∈ ball 0 3, ∀ z ∈ ball 0 3, ‖g w z‖ ≤ B) (m : ℕ) :
    DifferentiableOn ℂ (fun w => coeff m (g w)) (ball 0 3) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let Q := fun z w : ℂ =>
      (z^m)⁻¹ • (g w z - ∑ i ∈ Finset.range m, z^i • coeff i (g w))
    have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableOn ℂ (Q z) (ball 0 3) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds (0 : ℂ) (by norm_num : (0:ℝ)<3))] with z hz
      exact ((h' z hz).sub (DifferentiableOn.fun_sum fun i hi =>
        (ih i (Finset.mem_range.mp hi)).const_smul (z^i))).const_smul _
    have hlim : TendstoUniformlyOn Q (fun w => coeff m (g w))
        (𝓝[≠] (0 : ℂ)) (ball 0 3) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have ht : Tendsto (fun z : ℂ => B * ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa using! ((continuous_const.mul continuous_norm :
          Continuous (fun z : ℂ => B * ‖z‖)).continuousWithinAt
          (s := ({0} : Set ℂ)ᶜ) (x := 0)).tendsto
      filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hε),
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ)
          (by norm_num : (0:ℝ)<1))] with z hz he h1
      have hn : z ≠ 0 := hz
      have hpos := norm_pos_iff.mpr hn
      have hle : ‖z‖ ≤ 1 := by
        rw [mem_ball_iff_norm, sub_zero] at h1
        exact h1.le
      intro w hw
      rw [dist_eq_norm, norm_sub_rev]
      have heq : Q z w - coeff m (g w) =
          (z^m)⁻¹ • (g w z - ∑ i ∈ Finset.range (m+1), z^i • coeff i (g w)) := by
        rw [Finset.sum_range_succ, ← sub_sub, smul_sub, inv_smul_smul₀ (pow_ne_zero m hn)]
      rw [heq, norm_smul, norm_inv, norm_pow]
      refine lt_of_le_of_lt ?_ (show B * ‖z‖ < ε from he)
      refine (mul_le_mul_of_nonneg_left (tail_bound (h w hw) (hb w hw) hB (m+1) hle)
        (by positivity)).trans ?_
      rw [div_pow, pow_succ, pow_succ]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ)≤2)
        (n := m)) hB]
    exact hlim.tendstoLocallyUniformlyOn.differentiableOn hd isOpen_ball

end WholeDiscSeries

namespace WholeDiscSeries

open Metric Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {k : ℕ} {B : ℝ}

private def regular (B : ℝ) (f : (Fin k → ℂ) → E) : Prop :=
  (∀ u ∈ ball 0 3, ‖f u‖ ≤ B) ∧
  (∀ u ∈ ball 0 3, ∀ j, DifferentiableAt ℂ
    (fun z => f (Function.update u j z)) (u j))

private theorem pair_mem {w : Fin k → ℂ} (hw : w ∈ ball 0 3)
    {z : ℂ} (hz : z ∈ ball 0 3) :
    (Fin.cons z w : Fin (k+1) → ℂ) ∈ ball 0 3 := by
  rw [mem_ball_iff_norm, sub_zero, pi_norm_lt_iff (by norm_num : (0:ℝ)<3)] at hw ⊢
  rw [mem_ball_iff_norm, sub_zero] at hz
  intro j
  cases j using Fin.cases with
  | zero => simpa using hz
  | succ i => simpa using hw i

private theorem update_mem {w : Fin k → ℂ} (hw : w ∈ ball 0 3)
    (i : Fin k) {z : ℂ} (hz : z ∈ ball 0 3) :
    Function.update w i z ∈ ball 0 3 := by
  rw [mem_ball_iff_norm, sub_zero, pi_norm_lt_iff (by norm_num : (0:ℝ)<3)] at hw ⊢
  rw [mem_ball_iff_norm, sub_zero] at hz
  intro j
  by_cases he : j = i
  · subst j
    simpa using hz
  · simpa [Function.update_of_ne he] using hw j

omit [CompleteSpace E] in
private theorem regular.head {f : (Fin (k+1) → ℂ) → E}
    (hf : regular B f) {w : Fin k → ℂ} (hw : w ∈ ball 0 3) :
    DifferentiableOn ℂ (fun z => f (Fin.cons z w)) (ball 0 3) := by
  intro z hz
  have h := hf.2 _ (pair_mem hw hz) 0
  simp only [Fin.update_cons_zero, Fin.cons_zero] at h
  exact h.differentiableWithinAt

private noncomputable def slice (f : (Fin (k+1) → ℂ) → E) (m : ℕ)
    (w : Fin k → ℂ) : E :=
  coeff m (fun z => f (Fin.cons z w))

private theorem regular.slice_regular {f : (Fin (k+1) → ℂ) → E}
    (hf : regular B f) (hB : 0 ≤ B) (m : ℕ) :
    regular (B * (1/2)^m) (slice f m) := by
  constructor
  · intro w hw
    exact coeff_bound (hf.head hw) (fun z hz => hf.1 _ (pair_mem hw hz)) m
  intro w hw i
  let g := fun t z : ℂ => f (Fin.cons z (Function.update w i t))
  have hd (z : ℂ) (hz : z ∈ ball 0 3) :
      DifferentiableOn ℂ (fun t => g t z) (ball 0 3) := by
    intro t ht
    have hr := hf.2 _ (pair_mem (update_mem hw i ht) hz) i.succ
    simp only [← Fin.cons_update, Function.update_idem, Fin.cons_succ,
      Function.update_self] at hr
    exact hr.differentiableWithinAt
  have hp := slices (g := g) hB (fun t ht => hf.head (update_mem hw i ht)) hd
    (fun t ht z hz => hf.1 _ (pair_mem (update_mem hw i ht) hz)) m
  have hi : w i ∈ ball (0:ℂ) 3 := by
    rw [mem_ball_iff_norm, sub_zero, pi_norm_lt_iff (by norm_num : (0:ℝ)<3)] at hw
    rw [mem_ball_iff_norm, sub_zero]
    exact hw i
  exact hp.differentiableAt (isOpen_ball.mem_nhds hi)

private theorem approx_head {f : (Fin (k+1) → ℂ) → E}
    (hf : regular B f) (hB : 0 ≤ B) (N : ℕ)
    {u : Fin (k+1) → ℂ} (hu : ‖u‖ ≤ 1) :
    ‖f u - ∑ m : Fin N, u 0 ^ (m:ℕ) • slice f m (Fin.tail u)‖ ≤
      2 * B * (1/2)^N := by
  have hu' := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mp hu
  have hw : Fin.tail u ∈ ball (0 : Fin k → ℂ) 3 := by
    rw [mem_ball_iff_norm, sub_zero, pi_norm_lt_iff (by norm_num : (0:ℝ)<3)]
    exact fun i => lt_of_le_of_lt (hu' i.succ) (by norm_num)
  have h := tail_bound (hf.head hw) (fun z hz => hf.1 _ (pair_mem hw hz))
    hB N (hu' 0)
  rw [Fin.cons_self_tail] at h
  rw [Fin.sum_univ_eq_sum_range (fun m => u 0 ^ m • slice f m (Fin.tail u))]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_left₀ (by positivity) (by linarith [hu' 0]) _

end WholeDiscSeries

namespace WholeDiscSeries

open Metric Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem sum_bounds (N : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑ i : Fin N, A * (B * (1/2)^(i:ℕ))) ≤ 2 * A * B := by
  rw [Fin.sum_univ_eq_sum_range (fun i => A * (B * (1/2)^i)),
    ← Finset.mul_sum, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  rw [show ((1/2:ℝ)^N - 1) / (1/2 - 1) = 2 - 2 * (1/2)^N by ring]
  linarith only [show 0 ≤ A * B * (1/2)^N by positivity]

private def attach {k l : ℕ} (n : ℕ) (a : Fin l → Fin k) : Fin (n+l) → Fin (k+1) :=
  Fin.append (fun _ : Fin n => (0 : Fin (k+1))) (fun j => (a j).succ)

private theorem prod_attach {k l : ℕ} (u : Fin (k+1) → ℂ)
    (n : ℕ) (a : Fin l → Fin k) :
    (∏ j, u (attach n a j)) = u 0 ^ n * ∏ j, Fin.tail u (a j) := by
  rw [Fin.prod_univ_add]
  simp [attach, Fin.tail]

omit [CompleteSpace E] in
private theorem assemble {k M N : ℕ} (m : Fin M → ℕ)
    (a : ∀ i, Fin (m i) → Fin k) (v : Fin N → Fin M → E)
    (u : Fin (k+1) → ℂ) :
    (∑ i : Fin N × Fin M, (∏ j, u (attach (i.1:ℕ) (a i.2) j)) • v i.1 i.2) =
      ∑ n : Fin N, u 0 ^ (n:ℕ) • (∑ i, (∏ j, Fin.tail u (a i j)) • v n i) := by
  rw [Fintype.sum_prod_type]
  simp_rw [prod_attach, mul_smul, Finset.smul_sum]

private theorem assemble_error {k M N : ℕ} (m : Fin M → ℕ)
    (a : ∀ i, Fin (m i) → Fin k) (v : Fin N → Fin M → E)
    {η B : ℝ} (hη : 0 < η) (hB : 0 ≤ B)
    (hN : 2 * (1/2:ℝ)^N ≤ η/2) {f : (Fin (k+1) → ℂ) → E} (hf : regular B f)
    (hv : ∀ n : Fin N, ∀ w, ‖w‖ ≤ 1 →
      ‖slice f n w - ∑ i, (∏ j, w (a i j)) • v n i‖ ≤ (η/4) * (B * (1/2)^(n:ℕ)))
    (u : Fin (k+1) → ℂ) (hu : ‖u‖ ≤ 1) :
    ‖f u - ∑ i : Fin N × Fin M, (∏ j, u (attach (i.1:ℕ) (a i.2) j)) • v i.1 i.2‖ ≤
      η * B := by
  have hp := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mp hu
  have hw : ‖Fin.tail u‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr fun i => hp i.succ
  rw [assemble m a v u]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ n : Fin N, u 0 ^ (n:ℕ) •
    slice f n (Fin.tail u)) _).trans ?_
  refine (add_le_add (approx_head hf hB N hu)
    (show _ ≤ 2 * (η/4) * B from ?_)).trans ?_
  · rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
      (sum_bounds N (by positivity : 0 ≤ η/4) hB))
    intro n _
    rw [← smul_sub, norm_smul, norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hv n _ hw)
    exact pow_le_one₀ (norm_nonneg _) (hp 0)
  · nlinarith [mul_le_mul_of_nonneg_right hN hB]

end WholeDiscSeries

namespace WholeDiscSeries

open Metric Filter
open scoped Topology

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

-- The template is shared even across different bounds B. This lets each
-- coefficient slice use the same tail template with its own geometric bound.
private theorem templates (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ (M : ℕ) (m : Fin M → ℕ) (a : ∀ i, Fin (m i) → Fin k),
    ∀ (B : ℝ), 0 ≤ B → ∀ f : (Fin k → ℂ) → E, regular B f →
    ∃ v : Fin M → E, (∑ i, ‖v i‖) ≤ 2^k * B ∧
      ∀ u, ‖u‖ ≤ 1 → ‖f u - ∑ i, (∏ j, u (a i j)) • v i‖ ≤ η * B := by
  induction k generalizing η with
  | zero =>
    refine ⟨1, fun _ => 0, fun _ => Fin.elim0, ?_⟩
    intro B hB f hf
    refine ⟨fun _ => f 0, ?_, ?_⟩
    · simpa using hf.1 0 (mem_ball_self (by norm_num : (0:ℝ)<3))
    intro u _
    rw [Subsingleton.elim u 0]
    simpa using mul_nonneg hη.le hB
  | succ k ih =>
    obtain ⟨M, m, a, ha⟩ := ih (η / 4) (by positivity)
    have ht : Tendsto (fun n : ℕ => (2:ℝ) * (1/2)^n) atTop (𝓝 0) := by
      simpa using! (tendsto_const_nhds (x := (2:ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ)<η/2))).exists
    change 2 * (1/2:ℝ)^N < η/2 at hN
    let e := (Fintype.equivFin (Fin N × Fin M)).symm
    refine ⟨Fintype.card (Fin N × Fin M), fun i => ((e i).1:ℕ) + m (e i).2,
      fun i => attach ((e i).1:ℕ) (a (e i).2), ?_⟩
    intro B hB f hf
    choose v hv hw using fun n : Fin N => ha (B * (1/2)^(n:ℕ))
      (by positivity) (slice f n) (hf.slice_regular hB n)
    refine ⟨fun i => v (e i).1 (e i).2, ?_, ?_⟩
    · rw [e.sum_comp (fun i => ‖v i.1 i.2‖), Fintype.sum_prod_type]
      refine ((Finset.sum_le_sum fun i _ => hv i).trans
        (sum_bounds N (by positivity : 0 ≤ (2:ℝ)^k) hB)).trans ?_
      exact le_of_eq (by ring)
    intro u hu
    rw [e.sum_comp (fun i => (∏ j, u (attach (i.1:ℕ) (a i.2) j)) • v i.1 i.2)]
    exact assemble_error m a v hη hB hN.le hf hw u hu

end WholeDiscSeries

namespace WholeDiscSeries

open Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

-- Subtracting the approximant at zero eliminates exactly the degree-zero
-- slots. Give these unused slots coefficient zero and a dummy variable.
private def word {k : ℕ} : (d : ℕ) → (Fin d → Fin (k+1)) →
    Fin (d.pred+1) → Fin (k+1)
  | 0, _ => fun _ => 0
  | _+1, a => a

private def value (d : ℕ) (v : E) : E := if d = 0 then 0 else v

omit [CompleteSpace E] [NormedSpace ℂ E] in
private theorem value_norm (d : ℕ) (v : E) : ‖value d v‖ ≤ ‖v‖ := by
  cases d <;> simp [value]

omit [CompleteSpace E] in
private theorem word_eval {k : ℕ} (d : ℕ) (a : Fin d → Fin (k+1)) (v : E)
    (u : Fin (k+1) → ℂ) :
    (∏ j, u (word d a j)) • value d v =
      (∏ j, u (a j)) • v - (∏ j, (0 : Fin (k+1) → ℂ) (a j)) • v := by
  cases d <;> simp [value, word, Fin.prod_univ_succ]

private theorem approximation (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (M : ℕ) (m : Fin M → ℕ) (a : ∀ l, Fin (m l+1) → Fin k),
      ∀ f : (Fin k → ℂ) → E, (∀ u ∈ ball 0 3, ‖f u‖ ≤ C) →
        (∀ u ∈ ball 0 3, ∀ j,
          DifferentiableAt ℂ (fun z => f (Function.update u j z)) (u j)) →
      ∃ v : Fin M → E, (∑ l, ‖v l‖) ≤ K ∧
        ∀ u, ‖u‖ ≤ 1 → ‖f u - (f 0 + ∑ l, (∏ j, u (a l j)) • v l)‖ ≤ ε := by
  have hpos : 0 < C := by linarith
  refine ⟨2^k * C, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC, ?_⟩
  intro ε hε
  cases k with
  | zero =>
    refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro f _ _
    refine ⟨Fin.elim0, ?_, ?_⟩
    · simpa using hpos.le
    intro u _
    rw [Subsingleton.elim u 0]
    simpa using hε.le
  | succ k =>
    obtain ⟨M, m, a, ha⟩ := templates E (k+1) (ε/(2*C)) (by positivity)
    refine ⟨M, fun i => (m i).pred, fun i => word (m i) (a i), ?_⟩
    intro f hb hd
    obtain ⟨v, hv, hw⟩ := ha C hpos.le f ⟨hb, hd⟩
    refine ⟨fun i => value (m i) (v i), ?_, ?_⟩
    · exact (Finset.sum_le_sum fun i _ => value_norm (m i) (v i)).trans hv
    intro u hu
    let P := fun x : Fin (k+1) → ℂ => ∑ i, (∏ j, x (a i j)) • v i
    have heq : (∑ i, (∏ j, u (word (m i) (a i) j)) • value (m i) (v i)) =
        P u - P 0 := by
      simp only [P, word_eval, Finset.sum_sub_distrib]
    rw [heq, show f u - (f 0 + (P u - P 0)) =
      (f u - P u) - (f 0 - P 0) by abel]
    refine (norm_sub_le _ _).trans ((add_le_add (hw u hu)
      (hw 0 (by simp))).trans ?_)
    exact le_of_eq (by field_simp; ring)

end WholeDiscSeries

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n k C hC
  exact WholeDiscSeries.approximation (Fin (n+1) → ℂ) k C hC
