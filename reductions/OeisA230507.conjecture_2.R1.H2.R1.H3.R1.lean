import OMAReductions.R_OeisA230507_conjecture_2_R1_H2_R1
import Mathlib

/-!
# A finite circle method criterion for the quartic binary deficit

Work modulo 4X+3 so two inputs in [1,2X+1] never wrap around.
The major arcs need only give a lower bound outside a small exceptional
set. On the minor arcs a uniform bound for a single exponential sum
suffices. Two applications of character orthogonality turn that bound
into a mean square estimate for the missing part of the convolution.
-/

namespace OMA.R_OeisA230507_conjecture_2_R1_H2_R1_H3_R1

open Finset
open scoped ComplexConjugate
noncomputable section

private theorem orth {N : ℕ} [NeZero N] (x : ZMod N) :
    ∑ t : ZMod N, ZMod.stdAddChar (x * t) = if x = 0 then (N : ℂ) else 0 := by
  split
  · subst x
    simp [AddChar.map_zero_eq_one, ZMod.card]
  · rename_i hx
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hx)

private theorem energy {N : ℕ} [NeZero N] {ι : Type} (s : Finset ι)
    (u : ι → ZMod N) (hu : Set.InjOn u s) (w : ι → ℂ) :
    (∑ t : ZMod N, ‖∑ i ∈ s, w i * ZMod.stdAddChar (u i * t)‖ ^ 2) =
      (N : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj, map_sum, map_mul, ← AddChar.map_neg_eq_conj]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have h (j : ι) (hj : j ∈ s) :
      (∑ t : ZMod N, w i * ZMod.stdAddChar (u i * t) *
        (conj (w j) * ZMod.stdAddChar (-(u j * t)))) =
        if i = j then (N : ℂ) * (w i * conj (w i)) else 0 := by
    have he (t : ZMod N) : w i * ZMod.stdAddChar (u i * t) *
        (conj (w j) * ZMod.stdAddChar (-(u j * t))) =
        (w i * conj (w j)) * ZMod.stdAddChar ((u i - u j) * t) := by
      rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    rw [sum_congr rfl (fun t _ => he t), ← mul_sum, orth]
    by_cases hij : i = j
    · subst j
      simp [mul_comm]
    · simp [hij, sub_ne_zero.mpr (fun e => hij (hu hi hj e))]
  rw [sum_congr rfl h, sum_ite_eq_of_mem _ _ _ hi]

private def inputs (X : ℕ) : Finset ℕ :=
  (Icc 1 (2 * X + 1)).filter fun x => (2 * x + 1).Prime ∧ (2 * x ^ 4 - 1).Prime

private def rows (m : ℕ) : ℕ :=
  ((Ico 1 m).filter fun x =>
    (2 * x + 1).Prime ∧ (2 * (m - x) + 1).Prime ∧
      (2 * x ^ 4 - 1).Prime ∧ (2 * (m - x) ^ 4 - 1).Prime).card

private abbrev period (X : ℕ) : ℕ := 4 * X + 3

private def wave (X : ℕ) (t : ZMod (period X)) : ℂ :=
  ∑ x ∈ inputs X, ZMod.stdAddChar ((x : ZMod (period X)) * t)

private def partialSum (X : ℕ) (s : Finset (ZMod (period X))) (m : ZMod (period X)) : ℂ :=
  ∑ t ∈ s, wave X t ^ 2 * ZMod.stdAddChar (-t * m)

private theorem cast_inj {X : ℕ} {s : Finset ℕ} (h : ∀ m ∈ s, m ≤ 2 * X + 1) :
    Set.InjOn (fun m : ℕ => (m : ZMod (period X))) s := by
  intro a ha b hb he
  have h₁ := h a ha
  have h₂ := h b hb
  have e := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by unfold period; omega : a < period X),
      ZMod.val_natCast_of_lt (by unfold period; omega : b < period X)] at e
  exact e

private theorem full_sum {X m : ℕ} (hm : m ≤ 2 * X + 1) :
    partialSum X univ m = (period X : ℂ) * rows m := by
  have hb (x : ℕ) (hx : x ∈ inputs X) := mem_Icc.mp (mem_filter.mp hx).1
  have he (x : ℕ) (hx : x ∈ inputs X) (y : ℕ) (hy : y ∈ inputs X) :
      (∑ t : ZMod (period X), ZMod.stdAddChar ((x : ZMod (period X)) * t) *
        ZMod.stdAddChar ((y : ZMod (period X)) * t) * ZMod.stdAddChar (-t * (m : ZMod (period X)))) =
      if x + y = m then (period X : ℂ) else 0 := by
    have eq (t : ZMod (period X)) :
        (x : ZMod (period X)) * t + (y : ZMod (period X)) * t + -t * (m : ZMod (period X)) = ((↑(x+y : ℕ) : ZMod (period X)) - (m : ZMod (period X))) * t := by
      push_cast
      ring
    simp only [← AddChar.map_add_eq_mul, eq, orth, sub_eq_zero]
    have hxy := hb x hx
    have hyy := hb y hy
    have iffcast : ((↑(x+y : ℕ) : ZMod (period X)) = (m : ZMod (period X))) ↔ x+y = m := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq,
        Nat.mod_eq_of_lt (by unfold period; omega : x+y < period X),
        Nat.mod_eq_of_lt (by unfold period; omega : m < period X)]
    simp only [iffcast]
  let good := (inputs X).filter fun x => x < m ∧ m-x ∈ inputs X
  have hc : good.card = rows m := by
    unfold rows
    congr 1
    ext x
    simp only [good, inputs, mem_filter, mem_Icc, mem_Ico]
    grind
  have hconst : (period X : ℂ) * (good.card : ℂ) = ∑ _x ∈ good, (period X : ℂ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm (period X : ℂ)]
  rw [← hc, hconst]
  unfold partialSum wave
  simp only [sq, sum_mul]
  simp only [mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  unfold good
  rw [sum_filter]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, sum_congr rfl (he x hx)]
  by_cases hxm : x < m
  · have iffsub (y : ℕ) : x+y = m ↔ m-x = y := by omega
    simp only [iffsub, sum_ite_eq, hxm, true_and]
  · rw [if_neg (by simp [hxm])]
    refine sum_eq_zero fun y hy => if_neg ?_
    have := hb y hy
    omega

private def scale (X : ℕ) : ℝ := 1 + Real.log (X : ℝ)

private def cutoff (X : ℕ) : ℕ := (1 + Nat.log 2 X) ^ 40

open scoped Classical in
private def major (X : ℕ) : Finset (ZMod (period X)) :=
  univ.filter fun t => ∃ d ∈ Icc 1 (cutoff X),
    ((d : ZMod (period X)) * t).val ≤ cutoff X ∨
      (-((d : ZMod (period X)) * t)).val ≤ cutoff X

private def bound (X : ℕ) : ℝ := X / (10 ^ 10 * scale X ^ 6)

private def density (X m : ℕ) : ℝ :=
  ∏ q ∈ (Icc 1 (1 + Nat.log 2 X)).filter Nat.Prime,
    if h : q.Prime then
      letI : NeZero q := ⟨h.ne_zero⟩
      let A := univ.filter (fun x : ZMod q ↦ 2 * x + 1 = 0 ∨ 2 * x ^ 4 - 1 = 0)
      let N := (univ.filter (fun x : ZMod q ↦ x ∉ A ∧ (m : ZMod q) - x ∉ A)).card
      (q : ℝ) * (N : ℝ) / ((q : ℝ) - (A.card : ℝ)) ^ 2
    else 1

private theorem minor_energy (X : ℕ) (hX : 500000 ≤ X)
    (h : ∀ t : ZMod (period X), t ∉ major X → ‖wave X t‖ ≤ bound X) :
    (∑ m : ZMod (period X), ‖partialSum X (univ \ major X) m‖ ^ 2) ≤
      (period X : ℝ) ^ 2 * bound X ^ 2 * (3 * X) := by
  have hw : (∑ t : ZMod (period X), ‖wave X t‖ ^ 2) =
      (period X : ℝ) * (inputs X).card := by
    have hi := cast_inj (X := X) (s := inputs X)
      (fun _ hx => (mem_Icc.mp (mem_filter.mp hx).1).2)
    simpa [wave] using energy (inputs X) _ hi (fun _ => 1)
  have hc : ((inputs X).card : ℝ) ≤ 3 * X := by
    have hc' : (inputs X).card ≤ 3 * X := by
      have := card_filter_le (Icc 1 (2*X+1)) (fun x => (2*x+1).Prime ∧ (2*x^4-1).Prime)
      rw [Nat.card_Icc] at this
      unfold inputs
      omega
    exact_mod_cast hc'
  unfold partialSum
  rw [energy _ (fun t => -t) (fun _ _ _ _ he => neg_injective he) (fun t => wave X t ^ 2)]
  calc
    _ ≤ (period X : ℝ) * ∑ t ∈ univ \ major X, bound X ^ 2 * ‖wave X t‖ ^ 2 := by
      gcongr with t ht
      rw [norm_pow, sq (‖wave X t‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (h t (mem_sdiff.mp ht).2) 2) (sq_nonneg _)
    _ ≤ (period X : ℝ) * ∑ t, bound X ^ 2 * ‖wave X t‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = (period X : ℝ) ^ 2 * bound X ^ 2 * (inputs X).card := by
      rw [← mul_sum, hw]
      ring
    _ ≤ _ := by gcongr

private theorem density_lb (X m : ℕ) : 1 / 1000 ≤ density X m := by
  refine le_trans (b := (3 : ℝ) / 1280) (by norm_num) ?_
  exact OMA.R_OeisA230507_conjecture_2_R1_H2_R1.binary_local_bound m
    ((Icc 1 (1 + Nat.log 2 X)).filter Nat.Prime) (fun _ h => (mem_filter.mp h).2)

private def loss (X m : ℕ) : ℝ :=
  max 0 (density X m - 3000000 * scale m ^ 4 / m * rows m) / density X m

private theorem loss_range (X m : ℕ) : 0 ≤ loss X m ∧ loss X m ≤ 1 := by
  have hd : 0 < density X m := lt_of_lt_of_le (by norm_num) (density_lb X m)
  unfold loss
  refine ⟨div_nonneg (le_max_left ..) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  rw [one_mul]
  exact max_le hd.le (sub_le_self _ (by positivity))

private theorem scale_lb {X : ℕ} (hX : 1 ≤ X) : 1 ≤ scale X := by
  exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hX))

private theorem loss_bound {X m : ℕ} (hX : 500000 ≤ X)
    (hm : m ∈ Icc X (2 * X + 1))
    (hmajor : (period X : ℝ) * (X / (10 ^ 6 * scale X ^ 4)) * density X m ≤
      ‖partialSum X (major X) m‖) :
    (period X : ℝ) * (10 * bound X * scale X ^ 2) * loss X m ≤
      ‖partialSum X (univ \ major X) m‖ := by
  obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hl : 0 < scale X := lt_of_lt_of_le zero_lt_one (scale_lb (by omega))
  have hmono : scale X ≤ scale m := by
    exact add_le_add_right (Real.log_le_log hx (by exact_mod_cast hm₁)) _
  have hmx : (m : ℝ) ≤ 3 * X := by exact_mod_cast (show m ≤ 3 * X by omega)
  let a : ℝ := X / (10 ^ 6 * scale X ^ 4)
  let b : ℝ := 3000000 * scale m ^ 4 / m
  have ha : 0 < a := by unfold a; positivity
  have hab : 1 ≤ a * b := by
    unfold a b
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    calc
      _ ≤ 1 * (10 ^ 6 * scale X ^ 4 * (3 * X)) := by gcongr
      _ = X * (3000000 * scale X ^ 4) := by ring
      _ ≤ _ := by gcongr
  let r := ‖partialSum X (univ \ major X) m‖
  have ht : (period X : ℝ) * a * density X m ≤ (period X : ℝ) * rows m + r := by
    have hsum : partialSum X (univ \ major X) m + partialSum X (major X) m =
        (period X : ℂ) * rows m := (sum_sdiff (subset_univ _)).trans (full_sum hm₂)
    have he := norm_sub_le ((period X : ℂ) * rows m) (partialSum X (univ \ major X) m)
    rw [← eq_sub_of_add_eq' hsum, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at he
    exact hmajor.trans he
  have hd := density_lb X m
  have hd' : 0 < density X m := lt_of_lt_of_le (by norm_num) hd
  have hr : 0 ≤ r := norm_nonneg _
  have hper : 0 ≤ (period X : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (period X : ℝ) * (a * density X m) * loss X m := by
      have heq : 10 * bound X * scale X ^ 2 = a * (1/1000) := by
        unfold bound a
        field_simp
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd ha.le) hper) (loss_range X m).1
    _ = (period X : ℝ) * a * max 0 (density X m - b * rows m) := by
      unfold loss b
      field_simp
    _ ≤ r := by
      rw [mul_max_of_nonneg _ _ (mul_nonneg hper ha.le), mul_zero]
      refine max_le hr ?_
      have he := mul_le_mul_of_nonneg_left hab (mul_nonneg hper (Nat.cast_nonneg (rows m)))
      linarith only [he, ht]

open scoped Classical

/-- A lower bound on the major arc contribution, allowing sparse exceptional rows. -/
def H1 : Prop :=
  let period (X : ℕ) : ℕ := 4 * X + 3
  let inputs (X : ℕ) : Finset ℕ :=
    (Icc 1 (2 * X + 1)).filter fun x => (2 * x + 1).Prime ∧ (2 * x ^ 4 - 1).Prime
  let wave (X : ℕ) (t : ZMod (period X)) : ℂ :=
    ∑ x ∈ inputs X, ZMod.stdAddChar ((x : ZMod (period X)) * t)
  let cutoff (X : ℕ) : ℕ := (1 + Nat.log 2 X) ^ 40
  let major (X : ℕ) : Finset (ZMod (period X)) :=
    univ.filter fun t => ∃ d ∈ Icc 1 (cutoff X),
      ((d : ZMod (period X)) * t).val ≤ cutoff X ∨
        (-((d : ZMod (period X)) * t)).val ≤ cutoff X
  let scale (X : ℕ) : ℝ := 1 + Real.log (X : ℝ)
  let partialSum (X : ℕ) (s : Finset (ZMod (period X))) (m : ZMod (period X)) : ℂ :=
    ∑ t ∈ s, wave X t ^ 2 * ZMod.stdAddChar (-t * m)
  let density (X m : ℕ) : ℝ :=
    ∏ q ∈ (Icc 1 (1 + Nat.log 2 X)).filter Nat.Prime,
      if h : q.Prime then
        letI : NeZero q := ⟨h.ne_zero⟩
        let A := univ.filter (fun x : ZMod q ↦ 2 * x + 1 = 0 ∨ 2 * x ^ 4 - 1 = 0)
        let N := (univ.filter (fun x : ZMod q ↦ x ∉ A ∧ (m : ZMod q) - x ∉ A)).card
        (q : ℝ) * (N : ℝ) / ((q : ℝ) - (A.card : ℝ)) ^ 2
      else 1
  ∀ X : ℕ, 500000 ≤ X → ∃ E ⊆ Icc X (2 * X + 1),
    (E.card : ℝ) ≤ X / (2 * scale X ^ 3) ∧
    ∀ m ∈ Icc X (2 * X + 1) \ E,
      (period X : ℝ) * (X / (10 ^ 6 * scale X ^ 4)) * density X m ≤
        ‖partialSum X (major X) m‖

/-- Cancellation for one input on every frequency away from small denominators. -/
def H2 : Prop :=
  let period (X : ℕ) : ℕ := 4 * X + 3
  let inputs (X : ℕ) : Finset ℕ :=
    (Icc 1 (2 * X + 1)).filter fun x => (2 * x + 1).Prime ∧ (2 * x ^ 4 - 1).Prime
  let wave (X : ℕ) (t : ZMod (period X)) : ℂ :=
    ∑ x ∈ inputs X, ZMod.stdAddChar ((x : ZMod (period X)) * t)
  let cutoff (X : ℕ) : ℕ := (1 + Nat.log 2 X) ^ 40
  let major (X : ℕ) : Finset (ZMod (period X)) :=
    univ.filter fun t => ∃ d ∈ Icc 1 (cutoff X),
      ((d : ZMod (period X)) * t).val ≤ cutoff X ∨
        (-((d : ZMod (period X)) * t)).val ≤ cutoff X
  let scale (X : ℕ) : ℝ := 1 + Real.log (X : ℝ)
  let bound (X : ℕ) : ℝ := X / (10 ^ 10 * scale X ^ 6)
  ∀ X : ℕ, 500000 ≤ X → ∀ t : ZMod (period X), t ∉ major X → ‖wave X t‖ ≤ bound X

/-- The exceptional rows cost at most one each. The other rows are controlled
by the energy of the minor arcs, including frequencies of both signs. -/
theorem main : H1 → H2 → OMA.R_OeisA230507_conjecture_2_R1_H2_R1.H3 := by
  intro h₁ h₂
  refine ⟨3000000, by norm_num, ?_⟩
  intro X hX
  let I := Icc X (2 * X + 1)
  change (∑ m ∈ I, loss X m ^ 2) < X / scale X ^ 3
  obtain ⟨E, hE, hcard, hgood⟩ := h₁ X hX
  have hbad : (∑ m ∈ E, loss X m ^ 2) ≤ X / (2 * scale X ^ 3) := by
    calc
      _ ≤ ∑ _m ∈ E, (1 : ℝ) := by
        refine sum_le_sum fun m _ => ?_
        obtain ⟨hlo, hhi⟩ := loss_range X m
        simpa using pow_le_pow_left₀ hlo hhi 2
      _ = (E.card : ℝ) := by simp
      _ ≤ _ := hcard
  let D := (period X : ℝ) * (10 * bound X * scale X ^ 2)
  let f := fun m : ZMod (period X) => ‖partialSum X (univ \ major X) m‖ ^ 2
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl₁ : 1 ≤ scale X := scale_lb (by omega)
  have hl : 0 < scale X := zero_lt_one.trans_le hl₁
  have hb : 0 < bound X := by unfold bound; positivity
  have hp : 0 < (period X : ℝ) := by unfold period; positivity
  have hd : 0 < D := by unfold D; positivity
  have hrest : (∑ m ∈ I \ E, loss X m ^ 2) < X / (2 * scale X ^ 3) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
    calc
      _ = ∑ m ∈ I \ E, (D * loss X m) ^ 2 := by simp only [mul_pow, mul_sum]
      _ ≤ ∑ m ∈ I \ E, f m := by
        refine sum_le_sum fun m hm => ?_
        exact pow_le_pow_left₀ (mul_nonneg hd.le (loss_range X m).1)
          (loss_bound hX (mem_sdiff.mp hm).1 (hgood m hm)) 2
      _ = ∑ m ∈ (I \ E).image (fun m : ℕ => (m : ZMod (period X))), f m := by
        exact (sum_image (f := f) (cast_inj (X := X) (s := I \ E)
          (fun _ hm => (mem_Icc.mp (mem_sdiff.mp hm).1).2))).symm
      _ ≤ ∑ m, f m := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sq_nonneg _)
      _ ≤ (period X : ℝ) ^ 2 * bound X ^ 2 * (3 * X) := minor_energy X hX (h₂ X hX)
      _ < (period X : ℝ) ^ 2 * bound X ^ 2 * (50 * X * scale X) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        nlinarith only [hx, mul_le_mul_of_nonneg_left hl₁ hx.le]
      _ = D ^ 2 * (X / (2 * scale X ^ 3)) := by
        unfold D
        field_simp
        ring
  rw [← sum_sdiff (show E ⊆ I from hE)]
  refine (add_lt_add_of_lt_of_le hrest hbad).trans_eq ?_
  ring

end
end OMA.R_OeisA230507_conjecture_2_R1_H2_R1_H3_R1
