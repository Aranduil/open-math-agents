import OMAStatements.S_oeis_a228993
import Mathlib

/-!
# OEIS A228993. Convergence reduced to two rational cut estimates

Statement credited to @max-otc. This builds on @Zihanbubu's rational cut reduction.
The finite fold satisfies a tail recursion with contraction factor 1/9 since
every input convergent lies in [3,4]. This proves existence of the transform,
including at rational inputs. The first two images land in [3.23,3.31] and
[3.27,3.29]. In the second band, the first two nonconstant convergents are
10/3 and either 13/4 or 23/7. These bounds prove three-step capture and
one-step trapping on [3.276,3.277] unconditionally.
-/

namespace OMA.R_oeis_a228993_R2
open OMA.S_oeis_a228993
open scoped Classical
noncomputable section

open Filter Topology GenContFract

/-- Stability in the displacement scale of a rational cut. -/
def H1 : Prop :=
  ∀ q : ℚ, (q:ℝ) ∈ Set.Icc (3.276 : ℝ) 3.277 →
    ∀ x ∈ Set.Icc (3.276 : ℝ) 3.277, 2 * |x - q| ≤ |f q - q| →
      2 * |f x - f q| ≤ |f q - q|

/-- A large oscillation must straddle a cut moving much farther than the jump. -/
def H2 : Prop :=
  ∀ x ∈ Set.Icc (3.276 : ℝ) 3.277, ∀ y ∈ Set.Icc (3.276 : ℝ) 3.277,
    x ≤ y → y - x < 2 * |f x - f y| →
    ∃ q : ℚ, x ≤ q ∧ (q:ℝ) ≤ y ∧ 4 * |f x - f y| < |f q - q|

section Capture
variable {x : ℝ}

lemma cv_bound (hx : 3 < x) (hx' : x < 4) (i : ℕ) : (GenContFract.of x).convs i ∈ Set.Icc (3:ℝ) 4 := by
  have hx0 : ⌊x⌋ = 3 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
  have hf : 0 < Int.fract x := by rw [Int.fract, hx0]; norm_num; linarith
  have hi : 1 ≤ (Int.fract x)⁻¹ := one_le_inv₀ hf |>.mpr (Int.fract_lt_one x).le
  have h : ∀ (n : ℕ) (y : ℝ), 1 ≤ y → 1 ≤ (GenContFract.of y).convs n := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [zeroth_conv_eq_h, of_h_eq_floor]
      exact_mod_cast (Int.le_floor (a := y) (z := 1)).mpr (by norm_num; exact hy)
    | succ n ih =>
      intro y hy
      have hfl : (1:ℝ) ≤ (⌊y⌋ : ℝ) := by
        exact_mod_cast (Int.le_floor (a := y) (z := 1)).mpr (by norm_num; exact hy)
      rw [convs_succ]
      rcases eq_or_ne (Int.fract y) 0 with hz|hz
      · rw [hz, inv_zero, of_convs_eq_convs', ← Int.cast_zero (R := ℝ), convs'_of_int]
        simpa using hfl
      · have hpos := lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hz)
        have hl := ih _ ((one_le_inv₀ hpos).mpr (Int.fract_lt_one y).le)
        exact hfl.trans (le_add_of_nonneg_right (one_div_nonneg.mpr (by exact le_trans zero_le_one hl)))
  cases i with
  | zero => norm_num [zeroth_conv_eq_h, of_h_eq_floor, hx0]
  | succ n =>
    rw [convs_succ, hx0]
    rw [show ((3:ℤ):ℝ) = 3 by norm_num]
    have hv := h n _ hi
    have hu := one_div_le_one_div_of_le zero_lt_one hv
    have hp := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hv)
    constructor <;> linarith

section Truncation

variable (T : ℕ → ℕ → ℝ)
    (zero : ∀ i, T i 0 = (GenContFract.of x).convs i)
    (step : ∀ i n, T i (n+1) = (GenContFract.of x).convs i + 1 / T (i+1) n)
include zero step

lemma truncCF_bound (hx : 3 < x) (hx' : x < 4) (i n : ℕ) :
    T i n ∈ Set.Icc (3:ℝ) (13/3) := by
  induction n generalizing i with
  | zero =>
    obtain ⟨lo, hi⟩ := cv_bound hx hx' i
    rw [zero]
    exact ⟨lo, by linarith⟩
  | succ n ih =>
    obtain ⟨lo, hi⟩ := cv_bound hx hx' i
    obtain ⟨lo', _⟩ := ih (i+1)
    have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) lo'
    have h2 := one_div_pos.mpr (by linarith : 0 < T (i+1) n)
    rw [step]
    exact ⟨by linarith, by linarith⟩

lemma truncCF_dist (hx : 3 < x) (hx' : x < 4) (i n : ℕ) :
    dist (T i n) (T i (n+1)) ≤ 2 * ((1:ℝ)/9)^n := by
  induction n generalizing i with
  | zero =>
    obtain ⟨lo, hi⟩ := truncCF_bound T zero step hx hx' i 0
    obtain ⟨lo', hi'⟩ := truncCF_bound T zero step hx hx' i 1
    rw [Real.dist_eq, abs_le, pow_zero]
    constructor <;> linarith
  | succ n ih =>
    rw [step i n, step i (n+1), dist_add_left, Real.dist_eq,
      div_sub_div _ _ (by linarith [(truncCF_bound T zero step hx hx' (i+1) n).1])
        (by linarith [(truncCF_bound T zero step hx hx' (i+1) (n+1)).1]),
      one_mul, mul_one, abs_div, abs_sub_comm, ← Real.dist_eq, pow_succ, ← mul_assoc]
    have ha := (truncCF_bound T zero step hx hx' (i+1) n).1
    have hb := (truncCF_bound T zero step hx hx' (i+1) (n+1)).1
    have hp : 9 ≤ |T (i+1) n * T (i+1) (n+1)| :=
      le_trans (by nlinarith) (le_abs_self _)
    rw [div_eq_mul_one_div]
    exact mul_le_mul (ih (i+1)) (one_div_le_one_div_of_le (by norm_num) hp)
      (by positivity) (by positivity)


end Truncation

theorem tail_limits (hx : 3 < x) (hx' : x < 4) :
    ∃ V : ℕ → ℝ, V 0 = f x ∧ (∀ i, V i ∈ Set.Icc (3:ℝ) (13/3)) ∧
    (∀ i, V i = (GenContFract.of x).convs i + 1 / V (i+1)) := by
  let T (i n : ℕ) := cfVal ((List.range' i (n + 1)).map (GenContFract.of x).convs)
  have zero (i : ℕ) : T i 0 = (GenContFract.of x).convs i := by
    unfold T
    rw [List.range'_succ]
    change (GenContFract.of x).convs i + 1 / (0:ℝ) = _
    simp
  have step (i n : ℕ) : T i (n+1) = (GenContFract.of x).convs i + 1 / T (i+1) n := by
    unfold T
    rw [List.range'_succ]
    rfl
  have h (i : ℕ) := cauchySeq_of_le_geometric (1/9) 2 (by norm_num)
    (truncCF_dist T zero step hx hx' i)
  choose V hV using fun i => cauchySeq_tendsto_of_complete (h i)
  have hb (i : ℕ) : V i ∈ Set.Icc (3:ℝ) (13/3) :=
    isClosed_Icc.mem_of_tendsto (hV i) (.of_forall (truncCF_bound T zero step hx hx' i))
  refine ⟨V, ?_, hb, ?_⟩
  · have ht : Tendsto (fun n : ℕ => cfVal ((List.range (n + 1)).map
        (fun i => (GenContFract.of x).convs i))) atTop (𝓝 (V 0)) := by
      simp only [List.range_eq_range']
      exact hV 0
    unfold f
    have hex : ∃ l, Tendsto (fun n : ℕ => cfVal ((List.range (n + 1)).map
        (fun i => (GenContFract.of x).convs i))) atTop (𝓝 l) := ⟨V 0, ht⟩
    rw [dif_pos hex]
    exact tendsto_nhds_unique ht (Classical.choose_spec hex)
  · intro i
    have hn : V (i+1) ≠ 0 := by linarith [(hb (i+1)).1]
    exact tendsto_nhds_unique ((hV i).comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.add (tendsto_const_nhds.div (hV (i+1)) hn))
lemma cv_zero (hx : 3 < x) (hx' : x < 4) : (GenContFract.of x).convs 0 = 3 := by
  have h : ⌊x⌋ = 3 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
  norm_num [zeroth_conv_eq_h, of_h_eq_floor, h]

lemma recip {a b : ℝ} (ha : 0 < a) (h : x ∈ Set.Icc a b) :
    1 / x ∈ Set.Icc (1 / b) (1 / a) :=
  ⟨one_div_le_one_div_of_le (lt_of_lt_of_le ha h.1) h.2,
   one_div_le_one_div_of_le ha h.1⟩

lemma capture_one (hx : 3 < x) (hx' : x < 4) :
    f x ∈ Set.Icc (323/100:ℝ) (331/100) := by
  obtain ⟨V, h0, hb, he⟩ := tail_limits hx hx'
  have h1 := he 1
  obtain ⟨l1, u1⟩ := cv_bound hx hx' 1
  obtain ⟨l2, u2⟩ := recip (by norm_num) (hb 2)
  have h' : V 1 ∈ Set.Icc (3 + 1/(13/3):ℝ) (4+1/3) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨l, u⟩ := recip (by norm_num) h'
  rw [← h0, he 0, cv_zero hx hx']
  exact ⟨by linarith, by linarith⟩

lemma cv_one (hx : x ∈ Set.Icc (323/100:ℝ) (331/100)) :
    (GenContFract.of x).convs 1 = 3 + 1 / 3 ∨ (GenContFract.of x).convs 1 = 3 + 1 / 4 := by
  obtain ⟨hl, hu⟩ := hx
  have h : ⌊x⌋ = 3 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
  have hf : Int.fract x ∈ Set.Icc (23/100:ℝ) (31/100) := by
    rw [Int.fract, h]
    norm_num
    constructor <;> linarith
  obtain ⟨ll, uu⟩ := recip (by norm_num) hf
  simp only [one_div] at ll uu
  have hh : ⌊(Int.fract x)⁻¹⌋ = 3 ∨ ⌊(Int.fract x)⁻¹⌋ = 4 := by
    rcases lt_or_ge (Int.fract x)⁻¹ 4 with ht|ht
    · left; exact Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
    · right; exact Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
  rw [convs_succ x 0, zeroth_conv_eq_h, of_h_eq_floor, h]
  rcases hh with h'|h' <;> norm_num [h']

theorem capture_two (hx : 3 < x) (hx' : x < 4) : f (f x) ∈ Set.Icc (327/100:ℝ) (329/100) := by
  have h := capture_one hx hx'
  have ha : 3 < f x := by linarith [h.1]
  have hb : f x < 4 := by linarith [h.2]
  obtain ⟨V, h0, hv, he⟩ := tail_limits ha hb
  have h1 := he 1
  obtain ⟨l2, u2⟩ := recip (by norm_num) (hv 2)
  have h' : V 1 ∈ Set.Icc (3 + 1/4 + 1/(13/3):ℝ) (3 + 1/3 + 1/3) := by
    rcases cv_one h with h'|h' <;> constructor <;> linarith
  obtain ⟨l, u⟩ := recip (by norm_num) h'
  rw [← h0, he 0, cv_zero ha hb]
  exact ⟨by linarith, by linarith⟩

lemma cv_one_band (hx : x ∈ Set.Icc (327/100:ℝ) (329/100)) : (GenContFract.of x).convs 1 = 3 + 1 / 3 := by
  obtain ⟨hl, hu⟩ := hx
  have h : ⌊x⌋ = 3 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
  have hf : Int.fract x ∈ Set.Icc (27/100:ℝ) (29/100) := by
    rw [Int.fract, h]
    norm_num
    constructor <;> linarith
  obtain ⟨ll, uu⟩ := recip (by norm_num) hf
  simp only [one_div] at ll uu
  have hh : ⌊(Int.fract x)⁻¹⌋ = 3 :=
    Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
  rw [convs_succ x 0, zeroth_conv_eq_h, of_h_eq_floor, h, hh]
  norm_num

lemma cv_two_band (hx : x ∈ Set.Icc (327/100:ℝ) (329/100)) : (GenContFract.of x).convs 2 ∈ Set.Icc (13/4:ℝ) (23/7) := by
  obtain ⟨hl, hu⟩ := hx
  have h : ⌊x⌋ = 3 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
  have hf : Int.fract x ∈ Set.Icc (27/100:ℝ) (29/100) := by
    rw [Int.fract, h]
    norm_num
    constructor <;> linarith
  obtain ⟨ll, uu⟩ := recip (by norm_num) hf
  simp only [one_div] at ll uu
  have hh : ⌊(Int.fract x)⁻¹⌋ = 3 :=
    Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
  have hf' : Int.fract (Int.fract x)⁻¹ ∈ Set.Icc (13/29:ℝ) (19/27) := by
    rw [Int.fract, hh]
    norm_num
    constructor <;> linarith
  obtain ⟨ll', uu'⟩ := recip (by norm_num) hf'
  simp only [one_div] at ll' uu'
  have hh' : ⌊(Int.fract (Int.fract x)⁻¹)⁻¹⌋ = 1 ∨ ⌊(Int.fract (Int.fract x)⁻¹)⁻¹⌋ = 2 := by
    rcases lt_or_ge (Int.fract (Int.fract x)⁻¹)⁻¹ 2 with ht|ht
    · left; exact Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
    · right; exact Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
  rw [convs_succ x 1, convs_succ _ 0, zeroth_conv_eq_h, of_h_eq_floor, h, hh]
  rcases hh' with h'|h' <;> norm_num [h']

lemma capture_precise (hx : x ∈ Set.Icc (327/100:ℝ) (329/100)) : f x ∈ Set.Icc (3.276 : ℝ) 3.277 := by
  have ha : 3 < x := by linarith [hx.1]
  have hb : x < 4 := by linarith [hx.2]
  obtain ⟨V, h0, hv, he⟩ := tail_limits ha hb
  have h3 : V 3 ∈ Set.Icc (3+1/(13/3):ℝ) (13/3) := by
    have h := he 3
    exact ⟨by linarith [(cv_bound ha hb 3).1, (recip (by norm_num) (hv 4)).1], (hv 3).2⟩
  have h2 : V 2 ∈ Set.Icc (13/4+1/(13/3):ℝ) (23/7+1/(3+1/(13/3))) := by
    have h := he 2
    obtain ⟨l2, u2⟩ := cv_two_band hx
    obtain ⟨l3, u3⟩ := recip (by norm_num) h3
    constructor <;> linarith
  have h1 : V 1 ∈ Set.Icc (3+1/3+1/(23/7+1/(3+1/(13/3))):ℝ) (3+1/3+1/(13/4+1/(13/3))) := by
    have h := he 1
    rw [cv_one_band hx] at h
    obtain ⟨l2, u2⟩ := recip (by norm_num) h2
    constructor <;> linarith
  obtain ⟨l, u⟩ := recip (by norm_num) h1
  rw [← h0, he 0, cv_zero ha hb]
  exact ⟨by linarith, by linarith⟩

theorem capture_R1 :
    let I := Set.Icc (3.276 : ℝ) 3.277
    Set.MapsTo (f^[3]) (Set.Ioo 3 4) I ∧ Set.MapsTo f I I := by
  constructor
  · intro x hx
    exact capture_precise (capture_two hx.1 hx.2)
  · intro x hx
    exact capture_precise ⟨by linarith [hx.1], by linarith [hx.2]⟩

end Capture

lemma shrink (stable : H1) (jump : H2) {x y D : ℝ}
    (hx : x ∈ Set.Icc (3.276 : ℝ) 3.277) (hy : y ∈ Set.Icc (3.276 : ℝ) 3.277)
    (xy : |x-y| ≤ D) (xx : |f x-x| ≤ D) (xy' : |f x-y| ≤ D)
    (yy : |f y-y| ≤ D) (yx : |f y-x| ≤ D) :
    |f x - f y| ≤ D/2 := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm]
    exact this hy hx (by rwa [abs_sub_comm]) yy yx xx xy' (le_of_not_ge h)
  by_contra! bad
  obtain ⟨q,hxq,hqy,hq⟩ := jump x hx y hy h (by linarith [(abs_le.mp xy).1])
  have hqI : (q:ℝ) ∈ Set.Icc (3.276:ℝ) 3.277 := ⟨hx.1.trans hxq,hqy.trans hy.2⟩
  have near : |x - q| ≤ D := abs_le.mpr
    ⟨by linarith [(abs_le.mp xy).1],by linarith [abs_nonneg (x-y)]⟩
  have far : |f x - q| ≤ D := abs_le.mpr
    ⟨by linarith [(abs_le.mp xy').1],by linarith [(abs_le.mp xx).2]⟩
  have small := stable q hqI x hx (by linarith)
  have tr := abs_sub_le (f q) (f x) (q:ℝ)
  rw [abs_sub_comm (f q) (f x)] at tr
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228993.main := by
  have trap := capture_R1
  intro stable jump x _ lo hi
  let I := Set.Icc (3.276 : ℝ) 3.277
  have enter : Set.MapsTo (f^[3]) (Set.Ioo 3 4) I := trap.1
  have maps : Set.MapsTo f I I := trap.2
  have diam (N : ℕ) : ∀ a ∈ I, ∀ b ∈ I, ∀ m n : ℕ, N ≤ m → N ≤ n →
      |f^[m] a - f^[n] b| ≤ (1/2:ℝ)^N := by
    induction N with
    | zero =>
      intro a ha b hb m n _ _
      obtain ⟨l,r⟩ := maps.iterate m ha
      obtain ⟨s,t⟩ := maps.iterate n hb
      rw [pow_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | succ N ih =>
      rintro a ha b hb (_|m) (_|n) hm hn <;> try omega
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ,
        ← div_eq_mul_one_div]
      apply shrink stable jump (maps.iterate m ha) (maps.iterate n hb)
      · exact ih a ha b hb m n (by omega) (by omega)
      · rw [← Function.iterate_succ_apply' f]
        exact ih a ha a ha (m+1) m (by omega) (by omega)
      · rw [← Function.iterate_succ_apply' f]
        exact ih a ha b hb (m+1) n (by omega) (by omega)
      · rw [← Function.iterate_succ_apply' f]
        exact ih b hb b hb (n+1) n (by omega) (by omega)
      · rw [← Function.iterate_succ_apply' f]
        exact ih b hb a ha (n+1) m (by omega) (by omega)
  let a := f^[3] x
  let b := f^[3] Real.pi
  have ha : a ∈ I := enter ⟨lo,hi⟩
  have hb : b ∈ I := enter ⟨Real.pi_gt_three,Real.pi_lt_four⟩
  have hz : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have cc : CauchySeq (fun n : ℕ => f^[n] a) := by
    refine cauchySeq_of_le_tendsto_0 _ (fun m n N hm hn => ?_) hz
    simpa only [Real.dist_eq] using diam N a ha a ha m n hm hn
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete cc
  have hb' : Tendsto (fun n : ℕ => f^[n] b) atTop (𝓝 l) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim := hz.add (tendsto_iff_dist_tendsto_zero.mp hl)
    rw [zero_add] at hlim
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim
    exact (dist_triangle _ (f^[n] a) _).trans
      (add_le_add_left (by simpa only [Real.dist_eq] using diam n b hb a ha n n le_rfl le_rfl) _)
  refine ⟨l,(tendsto_add_atTop_iff_nat 3).mp ?_,(tendsto_add_atTop_iff_nat 3).mp ?_⟩
  · simpa only [Function.iterate_add_apply] using hl
  · simpa only [Function.iterate_add_apply] using hb'

end
end OMA.R_oeis_a228993_R2
