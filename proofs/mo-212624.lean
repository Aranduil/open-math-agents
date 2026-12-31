import OMAStatements.S_mo_212624
import Mathlib
open OMA.S_mo_212624
open intervalIntegral Function
theorem OMA.solution : type_of% @OMA.S_mo_212624.main := by
  intro f g x y hf hg _ hbase hzero hode
  let P : ℕ → ℝ → ℝ × ℝ := fun n t => (x n t,y n t)
  have df := hf.differentiable (by norm_num)
  have dg := hg.differentiable (by norm_num)
  have cf := hf.continuous_deriv (by norm_num)
  have cg := hg.continuous_deriv (by norm_num)
  let a : ℝ → ℝ × ℝ := fun t => (f t,1-f t)
  have ha : P 0 = a := by grind
  have ca : Continuous a := hf.continuous.prodMk (continuous_const.sub hf.continuous)
  have cp (n) : Continuous (P n) := by
    cases n with
    | zero => rwa [ha]
    | succ n => exact Continuous.prodMk (continuous_iff_continuousAt.mpr fun t => (hode n t).1.continuousAt) (continuous_iff_continuousAt.mpr fun t => (hode n t).2.continuousAt)
  have step (n) : P (n+1) = b f g + L f g (P n) := by
    have cx : Continuous (x n) := continuous_fst.comp (cp n)
    have cy : Continuous (y n) := continuous_snd.comp (cp n)
    funext t
    have H := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => ((hode n s).1.add (dg s).hasDerivAt).congr_deriv (by ring : _ = 2 * deriv f s * x n s + deriv g s * (x n s + y n s))) (Continuous.intervalIntegrable (by fun_prop) _ _)
    have J := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => ((hode n s).2.add (df s).hasDerivAt).congr_deriv (by ring : _ = 2 * deriv g s * y n s + deriv f s * (x n s + y n s))) (Continuous.intervalIntegrable (by fun_prop) _ _)
    apply Prod.ext <;> simp only [P,b,L, Pi.add_apply, Prod.fst_add, Prod.snd_add] at H J ⊢ <;> linarith [(hzero (n+1)).1,(hzero (n+1)).2]
  have cL {p : ℝ → ℝ × ℝ} (hp : Continuous p) : Continuous (L f g p) := by unfold L; fun_prop
  have add (n : ℕ) {p q : ℝ → ℝ × ℝ} (hp : Continuous p) (hq : Continuous q) :
      (L f g)^[n] (p+q) = (L f g)^[n] p + (L f g)^[n] q := by
    induction n generalizing p q with
    | zero => rfl
    | succ n ih =>
      simp only [iterate_succ_apply]
      have e : L f g (p+q) = L f g p + L f g q := by
        clear cL ih
        funext t
        apply Prod.ext <;> simp only [L, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> rw [← intervalIntegral.integral_add] <;> first | (apply intervalIntegral.integral_congr; intro s _; dsimp; ring) | (apply Continuous.intervalIntegrable; fun_prop)
      rw [e,ih (cL hp) (cL hq)]
  have cb : Continuous (b f g) := (continuous_const.sub (hg.continuous.sub continuous_const)).prodMk (hf.continuous.sub continuous_const).neg
  have eqn (n k : ℕ) : P (k+n) = (L f g)^[n] (P k) + ∑ j ∈ Finset.range n, (L f g)^[j] (b f g) := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rw [show k+n.succ=k+1+n by omega, ih, step, add n cb (cL (cp k)),
        Finset.sum_range_succ,iterate_succ_apply]
      abel
  intro n t
  simpa only [zero_add,ha] using congrFun (eqn n 0) t
