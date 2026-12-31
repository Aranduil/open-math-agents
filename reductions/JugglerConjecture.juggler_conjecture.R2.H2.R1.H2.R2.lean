import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1
import Mathlib

-- Reduction JugglerConjecture.juggler_conjecture.R2.H2.R1.H2.R2 of step JugglerConjecture.juggler_conjecture.R2.H2.R1.H2
-- Credit: @GTXFerrari

/-!
# Packing logarithmic intervals in a Juggler cycle

Source https://en.wikipedia.org/wiki/Juggler_sequence.
Compare P. Cochin, Lower Bounds for Cycle Lengths in the Juggler Map,
https://doi.org/10.5281/zenodo.23772035, sections 3.10 and 4.

At an image y the relative logarithmic error is strictly bounded by
log(y+1)/log(y). Distinct images allow each slot to be spent only once.
The largest product uses the first available consecutive slots, where
the factors telescope.

Splitting by the parity of the source improves the estimate. An exact
finite calculation combined with this bound excludes every return of
length less than 569 above 1. The remaining two problems only quantify
over integers and finite sets. Each length has a finite search space by
the bounds on m and the individual heights. The search can still be huge.
The converse is included to check the strength of the new obligations.
-/

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R2

open JugglerConjecture Finset
open OMA.R_JugglerConjecture_juggler_conjecture_R2

-- Integer formula by @csjune.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/reductions/JugglerConjecture.juggler_conjecture.R2.H1.R2.lean#L24-L30 (via LTS Wiki)
lemma step_sqrt (a : ℕ) : jugglerStep a = Nat.sqrt (if Even a then a else a^3) := by
  unfold jugglerStep
  split
  · rw [← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  · rw [show (3 / 2 : ℝ) = (3 : ℕ) * (1 / 2 : ℝ) by norm_num,
      Real.rpow_mul (Nat.cast_nonneg a), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      ← Nat.cast_pow, Real.nat_floor_real_sqrt_eq_nat_sqrt]

/-- The factor from a single rounding slot decreases with its position. -/
lemma log_slot_anti {x y : ℝ} (hx : 1 < x) (le : x ≤ y) :
    Real.log (y+1) / Real.log y ≤ Real.log (x+1) / Real.log x := by
  have hy := hx.trans_le le
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have logx := Real.log_pos hx
  have logy := Real.log_pos hy
  have hr : (y+1)/y ≤ (x+1)/x := (div_le_div_iff₀ yp xp).mpr (by linarith)
  have ly := Real.log_le_log (show 0 < (y+1)/y by positivity) hr
  have ln := Real.log_nonneg (show 1 ≤ (y+1)/y from (le_div_iff₀ yp).mpr (by linarith))
  rw [Real.log_div (by positivity) yp.ne', Real.log_div (by positivity) xp.ne'] at ly
  rw [Real.log_div (by positivity) yp.ne'] at ln
  have lm := Real.log_le_log xp le
  rw [div_le_div_iff₀ logy logx]
  nlinarith only [mul_le_mul_of_nonneg_right ly logy.le,
    mul_le_mul_of_nonneg_left lm ln]

/-- A finite set can spend at most the product for consecutive integers. -/
theorem log_slots (S : Finset ℕ) (m : ℕ) (hm : 1 < m) (lo : ∀ x ∈ S, m ≤ x) :
    (∏ x ∈ S, Real.log ((x:ℝ)+1) / Real.log (x:ℝ)) ≤
      Real.log ((m:ℝ)+S.card) / Real.log (m:ℝ) := by
  induction S using Finset.induction_on_min generalizing m with
  | empty =>
    have h := Real.log_pos (show 1 < (m:ℝ) by exact_mod_cast hm)
    simp [h.ne']
  | insert a S lt ih =>
    have ha := lo a (mem_insert_self _ _)
    have hna : a ∉ S := fun h => lt_irrefl _ (lt _ h)
    have lower (x) (h : x ∈ S) : m+1 ≤ x := by have := lt x h; omega
    have tail := ih (m+1) (by omega) lower
    have mr : 1 < (m:ℝ) := by exact_mod_cast hm
    have ar : (m:ℝ) ≤ a := by exact_mod_cast ha
    have lr := log_slot_anti mr ar
    have pos : 0 ≤ ∏ x ∈ S, Real.log ((x:ℝ)+1) / Real.log (x:ℝ) := by
      refine prod_nonneg fun x h => ?_
      have xr : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x by have := lower x h; omega)
      exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg xr.le)
    have lm := Real.log_pos mr
    have ln := Real.log_pos (show 1 < (m:ℝ)+1 by linarith)
    have comb := mul_le_mul lr tail pos (div_nonneg ln.le lm.le)
    rw [prod_insert hna, card_insert_of_notMem hna]
    refine comb.trans_eq ?_
    push_cast
    rw [show (m:ℝ)+1+S.card = m+(S.card+1:ℝ) by ring]
    field_simp

lemma step_interval (x y : ℕ) :
    jugglerStep x = y ↔
      y^2 ≤ (if Even x then x else x^3) ∧ (if Even x then x else x^3) < (y+1)^2 := by
  rw [step_sqrt,eq_comm,Nat.eq_sqrt']

lemma step_logs {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (h : jugglerStep x = y) :
    (2:ℝ) * Real.log y ≤ (if Even x then (1:ℝ) else 3) * Real.log x ∧
    (if Even x then (1:ℝ) else 3) * Real.log x < 2 * Real.log ((y:ℝ)+1) := by
  obtain ⟨h₁,h₂⟩ := (step_interval x y).mp h
  have xpos : 0 < (x:ℝ) := by positivity
  have ypos : 0 < (y:ℝ) := by positivity
  split_ifs at h₁ h₂ ⊢
  · have le := Real.log_le_log (show 0 < (y:ℝ)^2 by positivity)
      (show (y:ℝ)^2 ≤ x by exact_mod_cast h₁)
    have lt := Real.log_lt_log xpos (show (x:ℝ) < (y+1:ℝ)^2 by exact_mod_cast h₂)
    rw [Real.log_pow] at le lt
    norm_num at le lt ⊢
    exact ⟨le,lt⟩
  · have le := Real.log_le_log (show 0 < (y:ℝ)^2 by positivity)
      (show (y:ℝ)^2 ≤ (x:ℝ)^3 by exact_mod_cast h₁)
    have lt := Real.log_lt_log (show 0 < (x:ℝ)^3 by positivity)
      (show (x:ℝ)^3 < (y+1:ℝ)^2 by exact_mod_cast h₂)
    rw [Real.log_pow,Real.log_pow] at le lt
    norm_num at le lt ⊢
    exact ⟨le,lt⟩

lemma image_inj {S : Finset ℕ} (cycle : S.image jugglerStep = S) :
    Set.InjOn jugglerStep (↑S : Set ℕ) :=
  card_image_iff.mp (congrArg Finset.card cycle)

lemma image_mem {S : Finset ℕ} (cycle : S.image jugglerStep = S)
    {x : ℕ} (h : x ∈ S) : jugglerStep x ∈ S :=
  cycle ▸ (mem_image_of_mem jugglerStep h : jugglerStep x ∈ S.image jugglerStep)

lemma prod_reindex {S : Finset ℕ} (cycle : S.image jugglerStep = S) (f : ℕ → ℝ) :
    (∏ x ∈ S, f (jugglerStep x)) = ∏ x ∈ S, f x := by
  rw [← prod_image (f := f) (image_inj cycle),cycle]

lemma two_three_ne {L : ℕ} (h : 0 < L) (o : ℕ) : (2:ℕ)^L ≠ 3^o := by
  intro he
  have hb : Even ((2:ℕ)^L) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [pow_succ]
    exact even_two.mul_left _
  rw [he] at hb
  exact Nat.not_even_iff_odd.mpr ((show Odd (3:ℕ) from ⟨1,rfl⟩).pow) hb

/-- Multiplication over distinct images makes the bound independent of
the order in which the orbit visits them. It holds for unions of cycles. -/
theorem log_product {S : Finset ℕ} (cycle : S.image jugglerStep = S)
    (ne : S.Nonempty) (big : ∀ x ∈ S, 1 < x) :
    let L := S.card
    let o := (S.filter fun x => ¬ Even x).card
    (2:ℕ)^L < 3^o ∧ (3:ℝ)^o < 2^L * ∏ y ∈ S, Real.log ((y:ℝ)+1) / Real.log y := by
  intro L o
  let c (x : ℕ) : ℝ := if Even x then 1 else 3
  let P := ∏ x ∈ S, Real.log x
  have pos (x) (hx : x ∈ S) : 0 < Real.log x :=
    Real.log_pos (by exact_mod_cast big x hx)
  have pp : 0 < P := prod_pos pos
  have cp (x) : 0 < c x := by unfold c; split <;> norm_num
  have cnt : (∏ x ∈ S, c x) = (3:ℝ)^o := by
    change _ = (3:ℝ)^(S.filter fun x => ¬ Even x).card
    rw [← prod_const, prod_filter]
    apply prod_congr rfl
    intro x _
    simp only [c,ite_not]
  have laws (x) (hx : x ∈ S) :
      2 * Real.log (jugglerStep x) ≤ c x * Real.log x ∧
      c x * Real.log x < 2 * Real.log ((jugglerStep x:ℝ)+1) :=
    step_logs (big x hx) (big _ (image_mem cycle hx)) rfl
  have left : (2:ℝ)^L * P ≤ (3:ℝ)^o * P := by
    have h : (∏ x ∈ S, 2 * Real.log (jugglerStep x)) ≤ ∏ x ∈ S, c x * Real.log x :=
      prod_le_prod (fun x hx => mul_nonneg (by norm_num) (pos _ (image_mem cycle hx)).le)
        (fun x hx => (laws x hx).1)
    rw [prod_mul_distrib,prod_const,prod_reindex cycle (fun x => Real.log x),
        prod_mul_distrib,cnt] at h
    exact h
  have right : (3:ℝ)^o * P < 2^L * ∏ y ∈ S, Real.log ((y:ℝ)+1) := by
    have h : (∏ x ∈ S, c x * Real.log x) <
        ∏ x ∈ S, 2 * Real.log ((jugglerStep x:ℝ)+1) :=
      prod_lt_prod_of_nonempty (fun x hx => mul_pos (cp _) (pos x hx))
        (fun x hx => (laws x hx).2) ne
    rw [prod_mul_distrib,cnt,prod_mul_distrib,prod_const,
        prod_reindex cycle (fun x => Real.log ((x:ℝ)+1))] at h
    exact h
  constructor
  · have le : (2:ℕ)^L ≤ 3^o := by exact_mod_cast (le_of_mul_le_mul_right left pp)
    exact lt_of_le_of_ne le (two_three_ne (card_pos.mpr ne) o)
  rw [prod_div_distrib,← mul_div_assoc]
  exact (lt_div_iff₀ pp).mpr right

/-- Consecutive logarithmic slots telescope. -/
theorem cycle_bound {S : Finset ℕ} {m : ℕ} (cycle : S.image jugglerStep = S)
    (ne : S.Nonempty) (hm : 1 < m) (lo : ∀ x ∈ S, m ≤ x) :
    let L := S.card
    let o := (S.filter fun x => ¬ Even x).card
    (2:ℕ)^L < 3^o ∧ (3:ℝ)^o * Real.log m < 2^L * Real.log ((m:ℝ)+L) := by
  intro L o
  obtain ⟨low,high⟩ := log_product cycle ne (fun x h => hm.trans_le (lo x h))
  have pos := Real.log_pos (show 1 < (m:ℝ) by exact_mod_cast hm)
  refine ⟨low,?_⟩
  apply (lt_div_iff₀ pos).mp
  rw [mul_div_assoc]
  exact high.trans_le (mul_le_mul_of_nonneg_left (log_slots S m hm lo) (by positivity))

lemma log_increment {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    u*(Real.log (u+v) - Real.log u) ≤ v := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (u+v)/u by positivity)
  rw [Real.log_div (by positivity) hu.ne'] at h
  rw [mul_comm,← le_div_iff₀ hu]
  exact h.trans_eq (by field_simp; ring)

/-- The strict gap estimate with the smaller power of two on the right. -/
theorem log_gap {S : Finset ℕ} {m : ℕ} (cycle : S.image jugglerStep = S)
    (ne : S.Nonempty) (hm : 1 < m) (lo : ∀ x ∈ S, m ≤ x) :
    let L := S.card
    let o := (S.filter fun x => ¬ Even x).card
    (m:ℝ) * Real.log m * ((3:ℝ)^o-2^L) < L*2^L := by
  intro L o
  obtain ⟨_,high⟩ := cycle_bound cycle ne hm lo
  have mp : 0 < (m:ℝ) := by positivity
  have g := log_increment mp (Nat.cast_nonneg L)
  have b := mul_lt_mul_of_pos_left high mp
  have a := mul_le_mul_of_nonneg_right g (show 0 ≤ (2:ℝ)^L by positivity)
  dsimp only [o,L] at *
  linarith only [a,b]

/-- A purely integral screen, valid even at the smallest possible m.
We use log m ≥ 1−1/m to eliminate real constants. -/
theorem integer_bound {S : Finset ℕ} {m : ℕ} (cycle : S.image jugglerStep = S)
    (ne : S.Nonempty) (hm : 1 < m) (lo : ∀ x ∈ S, m ≤ x) :
    let L := S.card
    let o := (S.filter fun x => ¬ Even x).card
    (2:ℕ)^L < 3^o ∧ (m-1)*(3^o-2^L) < L*2^L ∧ m ≤ L*2^L := by
  intro L o
  obtain ⟨low,_⟩ := cycle_bound cycle ne hm lo
  have mp : 0 < (m:ℝ) := by positivity
  have le : (2:ℝ)^L ≤ 3^o := by exact_mod_cast low.le
  have h : ((m:ℝ)-1) ≤ (m:ℝ)*Real.log m := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos mp) mp.le
    rwa [mul_sub,mul_one,mul_inv_cancel₀ mp.ne'] at this
  have bound : ((m:ℝ)-1)*((3:ℝ)^o-2^L) < L*2^L := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr le))
    exact log_gap cycle ne hm lo
  have r : (m-1)*(3^o-2^L) < L*2^L := by
    exact_mod_cast (show (((m-1:ℕ):ℝ))*((3^o-2^L:ℕ):ℝ) < ((L*2^L:ℕ):ℝ) by
      push_cast [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_sub (show (2:ℕ)^L ≤ 3^o from low.le)]
      exact bound)
  have g' := Nat.le_mul_of_pos_right (m-1) (show 0 < 3^o-2^L from Nat.sub_pos_of_lt low)
  exact ⟨low,r,by omega⟩

lemma nat_log_lower {m : ℕ} (hm : 3 ≤ m) : ((Nat.log 3 m):ℝ) ≤ Real.log m := by
  have b : 1 ≤ Real.log 3 :=
    ((Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<3)).mpr Real.exp_one_lt_three).le
  have l : (3:ℝ)^(Nat.log 3 m) ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 3 (show m ≠ 0 by omega)
  have g := Real.log_le_log (by positivity) l
  rw [Real.log_pow] at g
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) b).trans g

lemma rational_slots (S : Finset ℕ) {m : ℕ} (hm : 3 ≤ m) (lo : ∀ x ∈ S, m ≤ x) :
    let A := m * Nat.log 3 m
    (∏ x ∈ S, Real.log ((x:ℝ)+1) / Real.log (x:ℝ)) ≤ ((A:ℝ)+S.card) / A := by
  intro A
  have mp : 0 < (m:ℝ) := by positivity
  have ap : 0 < A := Nat.mul_pos (by omega) (Nat.log_pos (by decide) hm)
  have ar : 0 < (A:ℝ) := by exact_mod_cast ap
  have lg := Real.log_pos (show 1 < (m:ℝ) by exact_mod_cast (by omega : 1 < m))
  refine (log_slots S m (by omega) lo).trans ?_
  rw [div_le_div_iff₀ lg ar]
  have al : (A:ℝ) ≤ m * Real.log m := by
    unfold A
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (nat_log_lower hm) mp.le
  have d := sub_nonneg.mpr (Real.log_le_log mp
    (show (m:ℝ) ≤ m + (S.card:ℝ) by simp))
  have u := mul_le_mul_of_nonneg_right al d
  have v := mul_le_mul_of_nonneg_right (log_increment mp (Nat.cast_nonneg S.card)) lg.le
  linarith only [u,v]

/-- Odd steps land at least as high as the square root of the cubed minimum.
Pack these slots separately from those available to even steps. -/
theorem split_bound {S : Finset ℕ} {m : ℕ} (cycle : S.image jugglerStep = S)
    (ne : S.Nonempty) (hm : 3 ≤ m) (lo : ∀ x ∈ S, m ≤ x) :
    let L := S.card
    let e := (S.filter Even).card
    let o := (S.filter fun x => ¬ Even x).card
    let h := Nat.sqrt (m^3)
    let A := m * Nat.log 3 m
    let B := h * Nat.log 3 h
    3^o * (A*B) < 2^L * ((A+e)*(B+o)) := by
  intro L e o h A B
  let E := S.filter Even
  let O := S.filter fun x => ¬ Even x
  let g (y : ℕ) := Real.log ((y:ℝ)+1)/Real.log (y:ℝ)
  have hh : 3 ≤ h := Nat.le_sqrt'.mpr (le_trans (by decide : (3:ℕ)^2 ≤ 3^3)
    (Nat.pow_le_pow_left hm _))
  have ep : Set.InjOn jugglerStep (↑E : Set ℕ) :=
    fun _ ha _ hb => image_inj cycle (mem_filter.mp ha).1 (mem_filter.mp hb).1
  have op : Set.InjOn jugglerStep (↑O : Set ℕ) :=
    fun _ ha _ hb => image_inj cycle (mem_filter.mp ha).1 (mem_filter.mp hb).1
  have le (y) (hy : y ∈ E.image jugglerStep) : m ≤ y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact lo _ (image_mem cycle (mem_filter.mp hx).1)
  have lo' (y) (hy : y ∈ O.image jugglerStep) : h ≤ y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [step_sqrt,if_neg (mem_filter.mp hx).2]
    exact Nat.sqrt_le_sqrt (Nat.pow_le_pow_left (lo _ (mem_filter.mp hx).1) 3)
  have epart : (∏ y ∈ E.image jugglerStep, g y) ≤ ((A:ℝ)+e) / A := by
    have u := rational_slots _ hm le
    rw [card_image_iff.mpr ep] at u
    exact u
  have opart : (∏ y ∈ O.image jugglerStep, g y) ≤ ((B:ℝ)+o) / B := by
    have u := rational_slots _ hh lo'
    rw [card_image_iff.mpr op] at u
    exact u
  have decomp : (∏ y ∈ S, g y) =
      (∏ y ∈ E.image jugglerStep, g y) * ∏ y ∈ O.image jugglerStep, g y := by
    rw [prod_image ep,prod_image op,← prod_reindex cycle g]
    exact (prod_filter_mul_prod_filter_not S Even (fun x => g (jugglerStep x))).symm
  have pos : 0 ≤ ∏ y ∈ O.image jugglerStep, g y := by
    refine prod_nonneg fun y hy => ?_
    have yr : 1 ≤ (y:ℝ) := by exact_mod_cast (by have := lo' y hy; omega : 1 ≤ y)
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg yr)
  have pr := mul_le_mul epart opart pos (by positivity)
  have upper : (3:ℝ)^o < 2^L * ∏ y ∈ S, g y :=
    (log_product cycle ne (fun x hx => by have := lo x hx; omega)).2
  rw [decomp] at upper
  have all := upper.trans_le (mul_le_mul_of_nonneg_left pr (by positivity))
  have ap : 0 < A := Nat.mul_pos (by omega) (Nat.log_pos (by decide) hm)
  have bp : 0 < B := Nat.mul_pos (by omega) (Nat.log_pos (by decide) hh)
  rw [div_mul_div_comm,← mul_div_assoc,lt_div_iff₀ (by positivity)] at all
  exact_mod_cast all

/-- Extract a single orbit of distinct states, so any two states are
linked by a finite path. This matters for the height and rank arguments. -/
lemma extract_orbit {n k : ℕ} (hn : 1 < n) (hk : 0 < k)
    (ret : Function.IsPeriodicPt jugglerStep k n) :
    ∃ S : Finset ℕ, n ∈ S ∧ S.image jugglerStep = S ∧ (∀ x ∈ S, 1 < x) ∧
      S.card = Function.minimalPeriod jugglerStep n ∧
      (∀ x ∈ S, Function.IsPeriodicPt jugglerStep k x) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∃ i : ℕ, jugglerStep^[i] x = y := by
  let L := Function.minimalPeriod jugglerStep n
  let f (i : ℕ) := jugglerStep^[i] n
  let S := (range L).image f
  have lp : 0 < L := ret.minimalPeriod_pos hk
  have back : jugglerStep^[L] n = n := Function.isPeriodicPt_minimalPeriod _ _
  have first : n ∈ S := mem_image.mpr ⟨0,mem_range.mpr lp,rfl⟩
  have jump (i) : jugglerStep (f i) = f (i+1) :=
    (Function.iterate_succ_apply' _ _ _).symm
  have cyc : S.image jugglerStep = S := by
    refine (eq_of_subset_of_card_le ?_ card_image_le).symm
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    cases i with
    | zero =>
      refine mem_image.mpr ⟨f (L-1),mem_image_of_mem _ (mem_range.mpr (by omega)),?_⟩
      rw [jump,Nat.sub_add_cancel lp]
      exact back
    | succ i =>
      have := mem_range.mp hi
      exact mem_image.mpr ⟨f i,mem_image_of_mem _ (mem_range.mpr (by omega)),jump i⟩
  refine ⟨S,first,cyc,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hp : 0 < f i := iterate_pos (by omega) i
    change 1 < f i
    by_contra! le
    have he : jugglerStep^[i] n = 1 := (show f i = 1 by omega)
    have one : jugglerStep 1 = 1 := by rw [step_sqrt]; decide
    have := mem_range.mp hi
    rw [← Nat.sub_add_cancel (by omega : i ≤ L),Function.iterate_add_apply,he,
        Function.iterate_fixed one] at back
    omega
  · have inj : Set.InjOn f (↑(range L) : Set ℕ) := by
      intro a ha b hb h
      exact Function.iterate_injOn_Iio_minimalPeriod (mem_range.mp ha) (mem_range.mp hb) h
    exact (card_image_iff.mpr inj).trans (card_range L)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ret.apply_iterate i
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    have := mem_range.mp ha
    refine ⟨b+(L-a),?_⟩
    change jugglerStep^[b+(L-a)] (jugglerStep^[a] n) = jugglerStep^[b] n
    rw [Function.iterate_add_apply,← Function.iterate_add_apply jugglerStep (L-a),
        Nat.sub_add_cancel (by omega : a ≤ L),back]

lemma odd_min {S : Finset ℕ} {m : ℕ} (cycle : S.image jugglerStep = S)
    (mem : m ∈ S) (hm : 1 < m) (lo : ∀ x ∈ S, m ≤ x) : Odd m ∧ 3 ≤ m := by
  have odd := Nat.not_even_iff_odd.mp
    (fun he => (step_lt_of_even hm he).not_ge (lo _ (image_mem cycle mem)))
  obtain ⟨u,hu⟩ := odd
  exact ⟨⟨u,hu⟩,by omega⟩

/-- Each nonempty upper section is entered from below by an odd step. -/
lemma crossing {S : Finset ℕ} {m x : ℕ} (cycle : S.image jugglerStep = S)
    (mem : m ∈ S) (hm : 1 < m) (lo : ∀ a ∈ S, m ≤ a) (lt : m < x)
    (path : ∃ i : ℕ, jugglerStep^[i] m = x) :
    ∃ t ∈ S, ¬ Even t ∧ t < x ∧ x^2 ≤ t^3 := by
  have inside (i : ℕ) : jugglerStep^[i] m ∈ S := by
    induction i with
    | zero => exact mem
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact image_mem cycle ih
  obtain ⟨i,hi⟩ := path
  have hit : ∃ j : ℕ, x ≤ jugglerStep^[j] m := ⟨i,hi.ge⟩
  have ge := Nat.find_spec hit
  cases eq : Nat.find hit with
  | zero =>
    rw [eq] at ge
    exact False.elim (lt.not_ge ge)
  | succ j =>
    rw [eq,Function.iterate_succ_apply'] at ge
    have l := lt_of_not_ge (Nat.find_min hit (show j < Nat.find hit by omega))
    have ho : ¬ Even (jugglerStep^[j] m) := by
      intro he
      exact (step_lt_of_even (hm.trans_le (lo _ (inside j))) he).not_ge (l.le.trans ge)
    refine ⟨_,inside j,ho,l,?_⟩
    rw [step_sqrt,if_neg ho] at ge
    exact Nat.le_sqrt'.mp ge

lemma rank_lt {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (lt : x < y) :
    (S.filter (· < x)).card < (S.filter (· < y)).card := by
  apply card_lt_card
  constructor
  · exact fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans lt⟩
  · intro rev
    exact (lt_irrefl x) (mem_filter.mp (rev (mem_filter.mpr ⟨hx,lt⟩))).2

lemma lift_height {m x a b : ℕ} (hm : 0 < m) (le : a ≤ b)
    (h : x^(2^a) ≤ m^(3^a)) : x^(2^b) ≤ m^(3^b) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add 3,pow_mul,pow_mul m]
  exact (Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left (by decide) r))

/-- For each state we bound its height using only the number of
strictly smaller odd states. No a priori bound on the orbit is used. -/
theorem height {S : Finset ℕ} {m : ℕ} (cycle : S.image jugglerStep = S)
    (mem : m ∈ S) (hm : 1 < m) (lo : ∀ a ∈ S, m ≤ a)
    (path : ∀ x ∈ S, ∃ i : ℕ, jugglerStep^[i] m = x) :
    ∀ x ∈ S, let r := ((S.filter fun a => ¬ Even a).filter (· < x)).card
             x^(2^r) ≤ m^(3^r) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx r
    rcases (lo x hx).eq_or_lt with eq | lt
    · rw [← eq]
      exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (by decide) r)
    obtain ⟨t,ht,odd,l,step⟩ := crossing cycle mem hm lo lt (path x hx)
    let O := S.filter fun a => ¬ Even a
    let a := (O.filter (· < t)).card
    have bound : t^(2^a) ≤ m^(3^a) := ih t l ht
    have ar : a+1 ≤ r := rank_lt (show t ∈ O from mem_filter.mpr ⟨ht,odd⟩) l
    apply lift_height (by omega) ar
    rw [pow_succ',pow_succ 3,pow_mul,pow_mul m]
    refine (Nat.pow_le_pow_left step _).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left bound _

/-- Transport a strict lower cut through the permutation. -/
lemma cut {S : Finset ℕ} (cycle : S.image jugglerStep = S) (z : ℕ) :
    (S.filter (· < z)).card = (S.filter fun a => jugglerStep a < z).card := by
  calc
    _ = ((S.image jugglerStep).filter (· < z)).card :=
      congrArg (fun T : Finset ℕ => (T.filter (· < z)).card) cycle.symm
    _ = _ := by
      rw [filter_image]
      exact card_image_iff.mpr fun _ ha _ hb =>
        image_inj cycle (mem_filter.mp ha).1 (mem_filter.mp hb).1

lemma cube_parity {S : Finset ℕ} {m : ℕ} (cycle : S.image jugglerStep = S)
    (lo : ∀ x ∈ S, m ≤ x) (band : ∀ x ∈ S, x < m^3) (x : ℕ) (hx : x ∈ S) :
    Even x ↔ m^2 ≤ x := by
  have im := image_mem cycle hx
  constructor
  · intro he
    have l := lo _ im
    rwa [step_sqrt,if_pos he,Nat.le_sqrt'] at l
  · intro le
    by_contra ho
    have u := band _ im
    rw [step_sqrt,if_neg ho,Nat.sqrt_lt'] at u
    have h := Nat.pow_le_pow_left le 3
    rw [← pow_mul,show 2*3 = 3*2 by decide,pow_mul] at h
    exact u.not_ge h

lemma compare_images {S : Finset ℕ} (cycle : S.image jugglerStep = S)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
    jugglerStep x < jugglerStep y ↔
      (if Even x then x else x^3) < (if Even y then y else y^3) := by
  constructor
  · rw [step_sqrt,step_sqrt y]
    exact fun h => lt_of_not_ge fun he => h.not_ge (Nat.sqrt_le_sqrt he)
  · intro h
    have le : jugglerStep x ≤ jugglerStep y := by
      rw [step_sqrt,step_sqrt y]
      exact Nat.sqrt_le_sqrt h.le
    apply lt_of_le_of_ne le
    intro e
    have := image_inj cycle hx hy e
    subst y
    exact lt_irrefl _ h

/-- Below the cubic threshold the sorted orbit rotates by the number of
even inputs. See Cochin §3.10. We use ranks starting at zero. -/
theorem sorted_cycle {S : Finset ℕ} {m : ℕ} (cycle : S.image jugglerStep = S)
    (lo : ∀ x ∈ S, m ≤ x) (band : ∀ x ∈ S, x < m^3) (x : ℕ) (hx : x ∈ S) :
    let rank (a : ℕ) := (S.filter (· < a)).card
    rank (jugglerStep x) =
      if Even x then rank x - (S.filter fun a => ¬ Even a).card
      else rank x + (S.filter Even).card := by
  intro rank
  have parity := cube_parity cycle lo band
  have sep (a b) (ha : a ∈ S) (hb : b ∈ S) (ea : Even a) (ob : ¬ Even b) :
      b < a ∧ a < b^3 :=
    ⟨(lt_of_not_ge (mt (parity b hb).mpr ob)).trans_le ((parity a ha).mp ea),
      (band a ha).trans_le (Nat.pow_le_pow_left (lo b hb) _)⟩
  have cnt := card_filter_add_card_filter_not (s := S.filter (· < x)) Even
  rw [filter_filter,filter_filter] at cnt
  unfold rank
  rw [cut cycle]
  split
  next ex =>
    have pre : (S.filter fun a => jugglerStep a < jugglerStep x) =
        S.filter fun a => a < x ∧ Even a := by
      apply filter_congr
      intro a ha
      rw [compare_images cycle ha hx,if_pos ex]
      by_cases ea : Even a
      · simp [ea]
      · simp [ea,(sep x a hx ha ex ea).2.not_gt]
    have all : (S.filter fun a => a < x ∧ ¬ Even a) = S.filter fun a => ¬ Even a :=
      filter_congr fun a ha => ⟨And.right,fun h => ⟨(sep x a hx ha ex h).1,h⟩⟩
    rw [all] at cnt
    rw [pre]
    omega
  next ox =>
    let T := S.filter fun a => jugglerStep a < jugglerStep x
    have tot := card_filter_add_card_filter_not (s := T) Even
    have all : T.filter Even = S.filter Even := by
      unfold T
      rw [filter_filter]
      apply filter_congr
      intro a ha
      refine ⟨And.right,fun ea => ⟨?_,ea⟩⟩
      rw [compare_images cycle ha hx,if_pos ea,if_neg ox]
      exact (sep a x ha hx ea ox).2
    have pre : (T.filter fun a => ¬ Even a) = S.filter (· < x) := by
      unfold T
      rw [filter_filter]
      apply filter_congr
      intro a ha
      rw [compare_images cycle ha hx,if_neg ox]
      by_cases ea : Even a
      · simp [ea,(sep a x ha hx ea ox).1.not_gt]
      · simp [ea,Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)]
    rw [all,pre,add_comm] at tot
    exact tot.symm

lemma min_step_lt {m : ℕ} (hm : 3 ≤ m) (odd : Odd m) : m < jugglerStep m := by
  rw [step_sqrt,if_neg (Nat.not_even_iff_odd.mpr odd)]
  apply Nat.le_sqrt'.mpr
  have h := Nat.pow_le_pow_left hm 2
  nlinarith [Nat.mul_le_mul_right (m^2) hm]

/-- A single orbit under the rotation forces relatively prime block sizes. -/
theorem coprime_blocks {S : Finset ℕ} {m : ℕ} (cycle : S.image jugglerStep = S)
    (mem : m ∈ S) (hm : 1 < m) (lo : ∀ x ∈ S, m ≤ x)
    (path : ∀ x ∈ S, ∃ i : ℕ, jugglerStep^[i] m = x) (band : ∀ x ∈ S, x < m^3) :
    Nat.Coprime (S.filter Even).card (S.filter fun a => ¬ Even a).card := by
  let e := (S.filter Even).card
  let o := (S.filter fun a => ¬ Even a).card
  let r (x : ℕ) := (S.filter (· < x)).card
  have d (i : ℕ) : jugglerStep^[i] m ∈ S ∧ Nat.gcd e o ∣ r (jugglerStep^[i] m) := by
    induction i with
    | zero =>
      have h : S.filter (· < m) = ∅ :=
        filter_eq_empty_iff.mpr fun a ha => (lo a ha).not_gt
      exact ⟨mem,by simp [r,h]⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨image_mem cycle ih.1,?_⟩
      have rot : r (jugglerStep (jugglerStep^[i] m)) =
          if Even (jugglerStep^[i] m) then r (jugglerStep^[i] m) - o
          else r (jugglerStep^[i] m) + e := sorted_cycle cycle lo band _ ih.1
      rw [rot]
      split
      · exact Nat.dvd_sub ih.2 (Nat.gcd_dvd_right _ _)
      · exact dvd_add ih.2 (Nat.gcd_dvd_left _ _)
  obtain ⟨od,l⟩ := odd_min cycle mem hm lo
  have ne : (S.erase m).Nonempty :=
    ⟨jugglerStep m,mem_erase.mpr ⟨(min_step_lt l od).ne',image_mem cycle mem⟩⟩
  let b := (S.erase m).min' ne
  obtain ⟨nm,hb⟩ := mem_erase.mp (show b ∈ S.erase m from min'_mem _ _)
  have rb : r b = 1 := by
    apply card_eq_one.mpr
    refine ⟨m,?_⟩
    ext a
    simp only [mem_filter,mem_singleton]
    refine ⟨fun h => ?_,fun eq => eq.symm ▸ And.intro mem (lt_of_le_of_ne (lo _ hb) nm.symm)⟩
    by_contra neq
    exact h.2.not_ge (min'_le _ a (mem_erase.mpr ⟨neq,h.1⟩))
  obtain ⟨i,hi⟩ := path _ hb
  have div := (d i).2
  rw [hi,rb] at div
  exact Nat.dvd_one.mp div

-- Adapted from @ivillar's verified Newton certificates. Here we test
-- descent below each seed and use local recursors for both fuel bounds.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/proofs/JugglerConjecture.juggler_conjecture.R1.H1.lean#L12-L14 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/proofs/JugglerConjecture.juggler_conjecture.R1.H1.lean#L17-L17 (via LTS Wiki)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem small_descent (m : ℕ) (hm : 3 ≤ m) (odd : Odd m) (lt : m < 2301) :
    ∃ i : ℕ, jugglerStep^[i] m < m := by
  let root (x : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun _ r g => if (g + x/g)/2 < g then r ((g + x/g)/2) else g)
      20 (1 <<< (Nat.log2 x / 2 + 1))
  let rad (x : ℕ) := if x % 2 = 0 then x else x^3
  let valid (x : ℕ) := decide (root (rad x)^2 ≤ rad x) &&
    decide (rad x < (root (rad x)+1)^2)
  let test (n : ℕ) : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun x => decide (x < n))
      (fun _ r x => decide (x < n) || (valid x && r (root (rad x))))
  have cert : (List.range 1149).all (fun i => test (2*i+3) 96 (2*i+3)) = true := by
    decide +kernel
  have good (x) (ok : valid x = true) : jugglerStep x = root (rad x) := by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [step_interval, Nat.even_iff]
    exact ok
  have sound (f : ℕ) : ∀ x : ℕ, test m f x = true → ∃ i : ℕ, jugglerStep^[i] x < m := by
    induction f with
    | zero =>
      intro x hx
      change decide (x < m) = true at hx
      exact ⟨0,of_decide_eq_true hx⟩
    | succ f ih =>
      intro x hx
      change (decide (x < m) || (valid x && test m f (root (rad x)))) = true at hx
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
      rcases hx with h | ⟨hv,hr⟩
      · exact ⟨0,h⟩
      obtain ⟨i,hi⟩ := ih _ hr
      exact ⟨i+1,by rw [Function.iterate_succ_apply,good _ hv]; exact hi⟩
  obtain ⟨u,hu⟩ := odd
  have h := List.all_eq_true.mp cert (u-1) (List.mem_range.mpr (by omega))
  rw [show 2*(u-1)+3 = m by omega] at h
  exact sound 96 m h

lemma relax_counts {A B a b e o p q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (loa : a ≤ A) (lob : b ≤ B) (h : q * (A*B) < p * ((A+e)*(B+o))) :
    q * (a*b) < p * ((a+e)*(b+o)) := by
  have le : (A+e)*a ≤ (a+e)*A := by nlinarith only [Nat.mul_le_mul_left e loa]
  have lo : (B+o)*b ≤ (b+o)*B := by nlinarith only [Nat.mul_le_mul_left o lob]
  apply Nat.lt_of_mul_lt_mul_right (a := A*B)
  calc
    _ = q*(A*B)*(a*b) := by ring
    _ < p*((A+e)*(B+o))*(a*b) := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos ha hb)
    _ = p*(((A+e)*a)*((B+o)*b)) := by ring
    _ ≤ p*(((a+e)*A)*((b+o)*B)) := Nat.mul_le_mul_left p (Nat.mul_le_mul le lo)
    _ = _ := by ring

lemma power_gap {L o a b : ℕ} (h : 2^L < (3:ℕ)^o) (ab : 3^a ≤ (2:ℕ)^b)
    (pos : b ≠ 0) : a*L < b*o := by
  have f : (2:ℕ)^(b*L) < 3^(b*o) := by
    rw [mul_comm b L,mul_comm b o,pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left h pos
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (3:ℕ))).mp
  apply lt_of_le_of_lt _ f
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left ab L

lemma odd_count_floor {L o : ℕ} (h : 2^L < (3:ℕ)^o) : L*306/485 + 1 ≤ o := by
  have c := power_gap h (show (3:ℕ)^306 ≤ 2^485 by decide +kernel) (by decide)
  omega

/-- One integer inequality per possible length. The estimate on the odd
count comes from 3^306 < 2^485. -/
lemma period_table (L : ℕ) (hu : L < 569) :
    let u := L*306/485 + 1
    2^L * ((16000 + (L-u))*(1000000+L)) ≤ 3^u * (16000*1000000) := by
  have cert : (List.range 569).all (fun l =>
      let u := l*306/485 + 1
      decide (2^l * ((16000+(l-u))*(1000000+l)) ≤ 3^u * (16000*1000000))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert L (List.mem_range.mpr hu))

theorem period_lower {S : Finset ℕ} {m : ℕ} (cycle : S.image jugglerStep = S)
    (mem : m ∈ S) (hm : 1 < m) (lo : ∀ a ∈ S, m ≤ a) :
    2301 ≤ m ∧ 569 ≤ S.card := by
  obtain ⟨odd,hm'⟩ := odd_min cycle mem hm lo
  have mlow : 2301 ≤ m := by
    by_contra! h
    obtain ⟨i,hi⟩ := small_descent m hm' odd h
    have im (j : ℕ) : jugglerStep^[j] m ∈ S := by
      induction j with
      | zero => exact mem
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact image_mem cycle ih
    exact hi.not_ge (lo _ (im i))
  refine ⟨mlow,?_⟩
  let L := S.card
  let e := (S.filter Even).card
  let o := (S.filter fun a => ¬ Even a).card
  have count : e + o = L := card_filter_add_card_filter_not Even
  let y := Nat.sqrt (m^3)
  have ylow : 100000 ≤ y :=
    Nat.le_sqrt'.mpr ((show (100000:ℕ)^2 ≤ 2301^3 by decide).trans (Nat.pow_le_pow_left mlow _))
  have al : 16000 ≤ m * Nat.log 3 m :=
    (show (16000:ℕ) ≤ 2301 * 7 by decide).trans (Nat.mul_le_mul mlow
      (Nat.le_log_of_pow_le (by decide) (le_trans (by decide : (3:ℕ)^7 ≤ 2301) mlow)))
  have bl : 1000000 ≤ y * Nat.log 3 y := (show (1000000:ℕ) ≤ 100000 * 10 by decide).trans (Nat.mul_le_mul ylow
    (Nat.le_log_of_pow_le (by decide) (le_trans (by decide : (3:ℕ)^10 ≤ 100000) ylow)))
  have hi : 3^o * (16000*1000000) < 2^L * ((16000+e)*(1000000+o)) :=
    relax_counts (by decide) (by decide) al bl (split_bound cycle ⟨m,mem⟩ hm' lo)
  let u := L*306/485 + 1
  have ou : u ≤ o := odd_count_floor (integer_bound cycle ⟨m,mem⟩ hm lo).1
  by_contra! short
  apply hi.not_ge
  calc
    _ ≤ 2^L * ((16000+(L-u))*(1000000+L)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ ≤ 3^u * (16000*1000000) := period_table L short
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ou)

/-- Conversely, a nonempty closed finite set above one forces a
nontrivial odd return. The period can be multiplied by three. -/
lemma must_exit (no : OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1.H2)
    {S : Finset ℕ} (ne : S.Nonempty) (big : ∀ x ∈ S, 1 < x) :
    ∃ x ∈ S, jugglerStep x ∉ S := by
  by_contra! closed
  obtain ⟨n,hn⟩ := ne
  let f (i : ℕ) := jugglerStep^[i] n
  have h (i : ℕ) : f i ∈ S := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      unfold f
      rw [Function.iterate_succ_apply']
      exact closed _ ih
  have sm : S.card < (range (S.card+1)).card := by simp
  obtain ⟨i,_,j,_,ne',eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to sm
    (show Set.MapsTo f (↑(range (S.card+1)) : Set ℕ) ↑S from fun a _ => h a)
  have pair : ∃ a b, a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne ne' with l | l
    · exact ⟨i,j,l,eq⟩
    · exact ⟨j,i,l,eq.symm⟩
  obtain ⟨a,b,lt,eq⟩ := pair
  have ret : Function.IsPeriodicPt jugglerStep (b-a) (f a) := by
    change jugglerStep^[b-a] (jugglerStep^[a] n) = f a
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le]
    exact eq.symm
  obtain ⟨T,ht,cyc,gt,_,per,_⟩ := extract_orbit (big _ (h a)) (by omega) ret
  let m := T.min' ⟨f a,ht⟩
  have mem : m ∈ T := min'_mem _ _
  have odd := (odd_min cyc mem (gt _ mem) (fun x hx => min'_le T x hx)).1
  exact no m ((b-a)*3) (gt _ mem) odd (by omega) ((per m mem).mul_const 3)

/-- Conservation at an arbitrary integer threshold. The left count
measures upward crossings by odd inputs, the right count downward
crossings by even inputs. This equivalence does not assume a cycle. -/
theorem balance_iff {S : Finset ℕ} (big : ∀ x ∈ S, 1 < x) (z : ℕ) :
    (S.filter fun a => ¬ Even a ∧ a < z ∧ z^2 ≤ a^3).card =
      (S.filter fun a => Even a ∧ z ≤ a ∧ a < z^2).card ↔
    (S.filter (· < z)).card = (S.filter fun a => jugglerStep a < z).card := by
  have up := card_filter_add_card_filter_not (s := S.filter (· < z))
    (fun a => jugglerStep a < z)
  have dn := card_filter_add_card_filter_not (s := S.filter fun a => jugglerStep a < z)
    (· < z)
  rw [filter_filter,filter_filter] at up dn
  have inter : (S.filter fun a => a < z ∧ jugglerStep a < z) =
      S.filter fun a => jugglerStep a < z ∧ a < z :=
    filter_congr fun _ _ => and_comm
  have u : (S.filter fun a => a < z ∧ ¬ jugglerStep a < z) =
      S.filter fun a => ¬ Even a ∧ a < z ∧ z^2 ≤ a^3 := by
    apply filter_congr
    intro a ha
    by_cases he : Even a
    · have dec := step_lt_of_even (big a ha) he
      simp only [he,not_true_eq_false,false_and,iff_false,not_and,not_not]
      exact fun h => dec.trans h
    · simp [step_sqrt,he,Nat.sqrt_lt']
  have d : (S.filter fun a => jugglerStep a < z ∧ ¬ a < z) =
      S.filter fun a => Even a ∧ z ≤ a ∧ a < z^2 := by
    apply filter_congr
    intro a ha
    by_cases he : Even a
    · simp [step_sqrt,he,Nat.sqrt_lt',and_comm]
    · have inc : a ≤ jugglerStep a := by
        rw [step_sqrt,if_neg he,Nat.le_sqrt']
        exact Nat.pow_le_pow_right (lt_trans Nat.zero_lt_one (big a ha)) (by decide)
      simp only [he,false_and,iff_false,not_and,not_not]
      exact fun h => inc.trans_lt h
  rw [inter,u] at up
  rw [d] at dn
  omega

/-- The two cuts adjacent to each state suffice. If every such pair
balances, every state has a preimage, hence the set is invariant. -/
theorem imbalance {S : Finset ℕ} (big : ∀ x ∈ S, 1 < x) (exit : ∃ x ∈ S, jugglerStep x ∉ S) :
    ∃ y ∈ S, ∃ z ∈ ({y,y+1} : Finset ℕ),
      (S.filter fun a => ¬ Even a ∧ a < z ∧ z^2 ≤ a^3).card ≠
        (S.filter fun a => Even a ∧ z ≤ a ∧ a < z^2).card := by
  by_contra! bal
  have cover : S ⊆ S.image jugglerStep := by
    intro y hy
    by_contra miss
    have eq : (S.filter fun a => jugglerStep a < y) =
        S.filter fun a => jugglerStep a < y+1 := by
      apply filter_congr
      intro a ha
      have ne : jugglerStep a ≠ y := fun h => miss (mem_image.mpr ⟨a,ha,h⟩)
      omega
    have l := rank_lt hy (Nat.lt_succ_self y)
    rw [(balance_iff big y).mp (bal y hy y (by simp)),
        (balance_iff big (y+1)).mp (bal y hy (y+1) (by simp)),eq] at l
    exact lt_irrefl _ l
  have cycle := (eq_of_subset_of_card_le cover card_image_le).symm
  obtain ⟨x,hx,h⟩ := exit
  exact h (image_mem cycle hx)

lemma high_even {S : Finset ℕ} {m : ℕ} (cycle : S.image jugglerStep = S)
    (mem : m ∈ S) (hm : 1 < m) (lo : ∀ x ∈ S, m ≤ x)
    (wide : ¬ ∀ x ∈ S, x < m^3) :
    ∃ x ∈ S, Even x ∧ m^3 < x := by
  let M := S.max' ⟨m,mem⟩
  have hM : M ∈ S := max'_mem _ _
  obtain ⟨odd,l⟩ := odd_min cycle mem hm lo
  have ev : Even M := by
    by_contra h
    have grow := min_step_lt (l.trans (lo M hM)) (Nat.not_even_iff_odd.mp h)
    exact grow.not_ge (le_max' _ _ (image_mem cycle hM))
  have le : m^3 ≤ M := by
    push Not at wide
    obtain ⟨a,ha,ge⟩ := wide
    exact ge.trans (le_max' S a ha)
  refine ⟨M,hM,ev,lt_of_le_of_ne le ?_⟩
  intro eq
  exact Nat.not_even_iff_odd.mpr (odd.pow) (eq.symm ▸ ev)

/-- Every positive return above one has minimal period at least 569.
Even a multiple of a shorter period is covered by this assertion. -/
theorem no_short_returns {n k : ℕ} (hn : 1 < n) (hk : 0 < k)
    (ret : jugglerStep^[k] n = n) :
    569 ≤ Function.minimalPeriod jugglerStep n ∧ 569 ≤ k := by
  have p : Function.IsPeriodicPt jugglerStep k n := ret
  obtain ⟨S,mem,cyc,big,card,_,_⟩ := extract_orbit hn hk p
  have h := S.min'_mem ⟨n,mem⟩
  have b := (period_lower cyc h (big _ h) (fun x hx => min'_le _ x hx)).2
  rw [card] at b
  exact ⟨b,b.trans (p.minimalPeriod_le hk)⟩

/-- The bounded rotation problem. A pair of coprime block sizes specifies
the entire matching in advance. At least one rank has to miss its interval. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ),
    let L := S.card
    let e := (S.filter Even).card
    let o := (S.filter fun x => ¬ Even x).card
    let h := Nat.sqrt (m^3)
    let A := m * Nat.log 3 m
    let B := h * Nat.log 3 h
    m ∈ S → 2301 ≤ m → Odd m → (∀ x ∈ S, m ≤ x) →
    569 ≤ L → m ≤ L * 2^L →
    2^L < 3^o → (m-1)*(3^o-2^L) < L*2^L →
    3^o * (A*B) < 2^L * ((A+e)*(B+o)) →
    (∀ x ∈ S, let r := ((S.filter fun a => ¬ Even a).filter (· < x)).card
              x^(2^r) ≤ m^(3^r)) →
    (∀ x ∈ S, x < m^3) → (∀ x ∈ S, Even x ↔ m^2 ≤ x) → Nat.Coprime e o →
    ∃ x ∈ S, ∀ y ∈ S,
      (S.filter (· < y)).card =
        (if Even x then (S.filter (· < x)).card - o else (S.filter (· < x)).card + e) →
      ¬ (y^2 ≤ (if Even x then x else x^3) ∧ (if Even x then x else x^3) < (y+1)^2)

/-- The interlaced problem. Each occupied level above the minimum must
be crossed from below. Show that the two crossing counts disagree at
some integer cut adjacent to a state. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ),
    let L := S.card
    let e := (S.filter Even).card
    let o := (S.filter fun x => ¬ Even x).card
    let h := Nat.sqrt (m^3)
    let A := m * Nat.log 3 m
    let B := h * Nat.log 3 h
    m ∈ S → 2301 ≤ m → Odd m → (∀ x ∈ S, m ≤ x) →
    569 ≤ L → m ≤ L * 2^L →
    2^L < 3^o → (m-1)*(3^o-2^L) < L*2^L →
    3^o * (A*B) < 2^L * ((A+e)*(B+o)) →
    (∀ x ∈ S, let r := ((S.filter fun a => ¬ Even a).filter (· < x)).card
              x^(2^r) ≤ m^(3^r)) →
    (∃ x ∈ S, Even x ∧ m^3 < x) →
    (∀ x ∈ S, m < x → ∃ t ∈ S, ¬ Even t ∧ t < x ∧ x^2 ≤ t^3) →
    ∃ y ∈ S, ∃ z ∈ ({y,y+1} : Finset ℕ),
      (S.filter fun a => ¬ Even a ∧ a < z ∧ z^2 ≤ a^3).card ≠
        (S.filter fun a => Even a ∧ z ≤ a ∧ a < z^2).card

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1.H2 := by
  intro rot mix n k hn _ hk ret
  obtain ⟨S,mem,cyc,big,_,_,paths⟩ := extract_orbit hn (by omega : 0 < k) ret
  let m := S.min' ⟨n,mem⟩
  have mh : m ∈ S := min'_mem _ _
  have hm := big _ mh
  have lo (x) (hx : x ∈ S) : m ≤ x := min'_le _ _ hx
  have path := paths _ mh
  obtain ⟨odd,l⟩ := odd_min cyc mh hm lo
  obtain ⟨mmin,len⟩ := period_lower cyc mh hm lo
  obtain ⟨gap,price,cap⟩ := integer_bound cyc ⟨m,mh⟩ hm lo
  have split := split_bound cyc ⟨m,mh⟩ l lo
  have ht := height cyc mh hm lo path
  by_cases band : ∀ x ∈ S, x < m^3
  · obtain ⟨x,hx,bad⟩ := rot S m mh mmin odd lo len cap gap price split ht band
      (cube_parity cyc lo band) (coprime_blocks cyc mh hm lo path band)
    exact bad _ (image_mem cyc hx) (sorted_cycle cyc lo band _ hx)
      ((step_interval _ _).mp rfl)
  · obtain ⟨_,_,z,_,bad⟩ := mix S m mh mmin odd lo len cap gap price split ht
      (high_even cyc mh hm lo band) (fun x hx h => crossing cyc mh hm lo h (path x hx))
    exact bad ((balance_iff big z).mpr (cut cyc z))

/-- Neither residual obstruction goes beyond the original assertion. -/
theorem necessary (no : OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro S m L e o h A B mem low _ lo _ _ _ _ _ _ _ _ _
    have big (a) (ha : a ∈ S) : 1 < a := by have := lo a ha; omega
    obtain ⟨x,hx,miss⟩ := must_exit no ⟨m,mem⟩ big
    refine ⟨x,hx,?_⟩
    intro y hy _ step
    exact miss (((step_interval x y).mpr step).symm ▸ hy)
  · intro S m L e o h A B mem low _ lo _ _ _ _ _ _ _ _
    have big (a) (ha : a ∈ S) : 1 < a := by have := lo a ha; omega
    exact imbalance big (must_exit no ⟨m,mem⟩ big)

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R2
