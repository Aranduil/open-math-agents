import OMAReductions.R_mo_421848_R1_H1_R1
import Mathlib

/-!
# Removing the logarithmic weights

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
Adapted to Nat.primesLE and the explicit OMA window hypothesis from
constantterm/gln (Apache-2.0), SatoTate.sum_below.
https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/SatoTate/Means.lean#L11-L53
-/
noncomputable section
open Finset Filter Real Topology
namespace PrimeWindows

def below (P : ℝ) := (Nat.primesLE ⌊exp P⌋₊).filter fun p : ℕ => log p < P

@[simp] theorem mem_below {P : ℝ} {p : ℕ} :
    p ∈ below P ↔ p.Prime ∧ log p < P := by
  simp only [below,mem_filter,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨Nat.le_floor (le_exp_of_log_le h.2.le),h.1⟩,h.2⟩⟩

theorem card_below (P : ℝ) : ((below P).card : ℝ) ≤ exp P := by
  have h : below P ⊆ Ioc 0 ⌊exp P⌋₊ := by
    intro p m
    exact mem_Ioc.mpr ⟨(mem_below.mp m).1.pos,Nat.le_of_mem_primesLE (mem_filter.mp m).1⟩
  exact (Nat.le_floor_iff (exp_nonneg P)).mp ((card_le_card h).trans (by simp))

theorem cut (x y : ℝ) : (Nat.primesLE ⌊exp (x+y)⌋₊).filter
    (fun p : ℕ => x ≤ log p ∧ log p < x+y) = below (x+y) \ below x := by
  apply Finset.ext; intro p
  rw [Finset.mem_sdiff,mem_below,mem_below,Finset.mem_filter,Nat.mem_primesLE]
  exact ⟨fun h => ⟨⟨h.1.2,h.2.2⟩,fun a => h.2.1.not_gt a.2⟩,
    fun h => ⟨⟨Nat.le_floor (le_exp_of_log_le h.1.2.le),h.1.1⟩,
      le_of_not_gt (fun k => h.2 ⟨h.1.1,k⟩),h.1.2⟩⟩

end PrimeWindows
open PrimeWindows

theorem OMA.solution : OMA.R_mo_421848_R1_H1_R1.H2 := by
  intro a m B neg pos le h
  obtain ⟨ε, e, l⟩ : ∃ ε > 0, m + (exp ε - 1) * B < 0 :=
    (ContinuousAt.eventually_lt (f := fun ε => m + (exp ε - 1) * B) (by fun_prop) continuousAt_const (by simpa)).exists_gt
  obtain ⟨c, l, n⟩ := exists_between (mul_neg_of_pos_of_neg e l)
  have step : ∀ᶠ P in atTop, ∑ p ∈ below (P + ε), a p ≤ ∑ p ∈ below P, a p + c * (exp P / P) ∧ 0 < P := by
    filter_upwards [(h ((exp ε - 1) * B) ε e.le).eventually_le_const l, eventually_ge_atTop 1] with P k one
    rw [cut] at k
    refine ⟨?_, by linarith⟩
    rw [← sub_le_iff_le_add', ← sum_sdiff_eq_sub fun p m =>
      mem_below.mpr ⟨(mem_below.mp m).1, by linarith [(mem_below.mp m).2]⟩, ← inv_div, le_mul_inv_iff₀ (by positivity), sum_mul]
    refine (sum_le_sum fun p m => ?_).trans k
    obtain ⟨m1,m2⟩ := mem_sdiff.mp m
    obtain ⟨q,v⟩ := mem_below.mp m1
    have u : P ≤ log p := le_of_not_gt fun t => m2 (mem_below.mpr ⟨q,t⟩)
    have p0 : (0 : ℝ) < p := mod_cast q.pos
    have x : log p / p ≤ P / exp P := by
      simpa using log_div_self_antitoneOn (exp_le_exp.2 one) ((le_log_iff_exp_le p0).1 (one.trans u)) ((le_log_iff_exp_le p0).1 u)
    have y : P / exp P ≤ log p / p * exp ε := calc
      _ = P / exp (P + ε) * exp ε := by rw [exp_add]; field_simp
      _ ≤ _ := by gcongr; exact le_exp_of_log_le v.le
    nlinarith [le p q]
  obtain ⟨P₀, s⟩ := eventually_atTop.1 step
  have bound (j : ℕ) : ∀ P ≤ P₀ + ε + j * ε, ∑ p ∈ below P, a p ≤ exp (P₀ + ε) * B := by
    have base (P) (l : P ≤ P₀ + ε) : ∑ p ∈ below P, a p ≤ exp (P₀ + ε) * B := by
      grw [sum_le_card_nsmul _ _ _ fun p z => le p (mem_below.mp z).1, nsmul_eq_mul, card_below, l]
    induction j with
    | zero => simpa using base
    | succ j i =>
      refine fun P l => (le_total P (P₀ + ε)).elim (base P) fun g => ?_
      obtain ⟨s, p⟩ := s (P - ε) (by linarith)
      rw [sub_add_cancel] at s; push_cast at l
      nlinarith [i (P - ε) (by linarith), div_pos (exp_pos (P - ε)) p]
  have lim : ∀ᶠ P in atTop, ∑ p ∈ below P, a p + exp (P / 2) * B ≤ 0 := by
    have t := ((tendsto_exp_mul_div_rpow_atTop 1 (1 / 2) one_half_pos).const_mul_atTop_of_neg n).atBot_add (tendsto_const_nhds (x := exp (ε / 2) * B))
    rw [← map_add_atTop_eq ε, eventually_map]
    filter_upwards [step, ((tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).atTop_mul_atBot₀ t).eventually_le_atBot (-(exp (P₀ + ε) * B))] with P s t
    obtain ⟨j, l⟩ := Archimedean.arch (P - P₀ - ε) e
    have : exp (P / 2) * (c * (exp (1 / 2 * P) / P ^ (1 : ℝ)) + exp (ε / 2) * B) = c * (exp P / P) + exp ((P + ε) / 2) * B := by
      rw [add_div, exp_add, show exp P = exp (P / 2) * exp (1 / 2 * P) by rw [← exp_add]; ring_nf, rpow_one]; ring
    rw [nsmul_eq_mul] at l
    linarith [bound j P (by linarith), s.1, this.symm.trans_le t]

  have big : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_log_atTop.comp big).eventually lim] with X k
  have q : below (log (X+1)) = X.primesLE := by
    ext p
    simp only [mem_below,Nat.mem_primesLE]
    by_cases hp : p.Prime
    · have p0 := hp.pos
      rw [log_lt_log_iff (by positivity) (by positivity),and_comm]
      simp [hp]
      exact_mod_cast Nat.lt_succ_iff
    · simp [hp]
  simp only [Function.comp_apply,q,exp_half,exp_log (show 0 < (X:ℝ) + 1 by positivity)] at k
  exact k
