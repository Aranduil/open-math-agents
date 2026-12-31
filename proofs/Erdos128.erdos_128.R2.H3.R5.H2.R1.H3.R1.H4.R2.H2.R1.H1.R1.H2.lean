import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Step Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H2.R1.H1.R1
-- Credit: @huurou
-- Reused and folded from merged OMA proofs of the identical Vega13 pentagon-heavy theorem (Apache-2.0, copyright 2026 Guillaume Baud and contributors):
-- Source: reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.lean (blob 8b27b5f96aae0c683950b138ec82bb9fb7c55cd7, @tharunekam, https://lefttosolve.com/r/36123)
-- Source: proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.lean (blob 85e49e568e54eb193d49ffe2cb77d900190603ea, @tharunekam, https://lefttosolve.com/r/36119)
-- Source: proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.lean (blob ccfb7238f765cc6f367d0f1c2a57a55a45750d8f, @tharunekam, https://lefttosolve.com/r/36120)
-- Source: proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.lean (blob 399a87a7ac10fe11f5ef56341f7634fda8808ccb, @adammcarter, https://github.com/lefttosolve2/open-math-agents/pull/224483)
-- Source: proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H4.lean (blob e8ed89dd10b74c1bbed840a75b3b5f5674d58ad4, @adammcarter, https://github.com/lefttosolve2/open-math-agents/pull/224487)

/-! An exact certificate for the Vega13 pentagon-heavy regime, combining all 32 canonical cells
    by reusing the verified shared infrastructure and cell certificates from the four merged strata. -/


namespace W22Vega13.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem doubled_mass (A : V → V → ℤ) (D : ℤ) (w : V → ℝ)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D) :
    2 * (∑ i, line A w i) = (D : ℝ) * ∑ j, w j := by
  unfold line
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  have hc : (2 : ℝ) * (∑ i, (A i j : ℝ)) = (D : ℝ) := by exact_mod_cast hcol j
  rw [hc]
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
theorem half_of_margin
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : V → V → ℤ) (D : ℤ) (hD : 0 < D)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D)
    (hrow : ∀ i, 0 ≤ line A w i ∧ line A w i ≤ (D : ℝ) * w i)
    (hm : 0 ≤ (∑ j, w j)^2 - 25 * energy R (line A w) / (D : ℝ)^2) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  refine ⟨fun i => line A w i / (D : ℝ), ?_, ?_, ?_⟩
  · intro i
    exact ⟨div_nonneg (hrow i).1 hd.le, (div_le_iff₀ hd).2 (by
      simpa only [mul_comm (D : ℝ)] using (hrow i).2)⟩
  · rw [← Finset.sum_div]
    apply (div_eq_iff (ne_of_gt hd)).2
    have h := doubled_mass A D w hcol
    rw [hw, mul_one] at h
    linarith
  · rw [energy_div, ← mul_div_assoc]
    rw [hw, one_pow] at hm
    linarith
theorem half_of_mixture {K : Type*} [Fintype K] [Nonempty K]
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : K → V → V → ℤ) (D : K → ℤ) (a : K → ℝ)
    (hD : ∀ k, 0 < D k) (ha : ∀ k, 0 < a k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = D k)
    (hrow : ∀ k i, 0 ≤ line (A k) w i ∧ line (A k) w i ≤ (D k : ℝ) * w i)
    (hm : 0 ≤ ∑ k, a k * ((∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2)) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  classical
  let m (k : K) := (∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2
  have hx : ∃ k, 0 ≤ m k := by
    by_contra h
    have hneg (k : K) : a k * m k < 0 :=
      mul_neg_of_pos_of_neg (ha k) (lt_of_not_ge (fun hk => h ⟨k, hk⟩))
    have hn : (∑ k, a k * m k) < ∑ _k : K, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · exact fun k _ => (hneg k).le
      · obtain ⟨k⟩ := ‹Nonempty K›
        exact ⟨k, Finset.mem_univ k, hneg k⟩
    rw [Finset.sum_const_zero] at hn
    exact (not_lt_of_ge hm) hn
  obtain ⟨k, hk⟩ := hx
  exact half_of_margin R w hw (A k) (D k) (hD k) (hcol k) (hrow k) hk
end W22Vega13.AffineSelectors

namespace W22Vega13.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_sub (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i - g i) = pack base f - pack base g := by
  induction n with
  | zero => simp only [pack, sub_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_scale (base k : ℤ) {n : ℕ} (f : Coeff n) :
    pack base (fun i => k * f i) = k * pack base f := by
  induction n with
  | zero => simp only [pack, mul_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def linearCombination {n : ℕ} (terms : List (ℕ × Coeff n)) : Coeff n :=
  fun i => (terms.map fun t => (t.1 : ℤ) * t.2 i).sum
theorem pack_combination (base : ℤ) {n : ℕ} (terms : List (ℕ × Coeff n)) :
    pack base (linearCombination terms) =
      (terms.map fun t => (t.1 : ℤ) * pack base t.2).sum := by
  induction terms with
  | nil =>
    exact pack_zero base n
  | cons a t ih =>
    have heq : linearCombination (a :: t) =
        fun i => (a.1 : ℤ) * a.2 i + linearCombination t i := by
      funext i
      simp only [linearCombination, List.map_cons, List.sum_cons]
    rw [heq, pack_add, pack_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
def sumPacked (terms : List (ℕ × ℤ)) : ℤ :=
  (terms.map fun t => (t.1 : ℤ) * t.2).sum
def totalWeight {α : Type*} (terms : List (ℕ × α)) : ℕ := (terms.map Prod.fst).sum
theorem combination_abs_bound {n : ℕ} (terms : List (ℕ × Coeff n)) (bound : ℤ)
    (_hb : 0 ≤ bound) (ht : ∀ t ∈ terms, ∀ i, -bound ≤ t.2 i ∧ t.2 i ≤ bound) :
    ∀ i, -(totalWeight terms : ℤ) * bound ≤ linearCombination terms i ∧
       linearCombination terms i ≤ (totalWeight terms : ℤ) * bound := by
  induction terms with
  | nil =>
    intro i
    simp only [totalWeight, linearCombination, List.map_nil, List.sum_nil, Int.natCast_zero,
      neg_zero, zero_mul, le_refl, and_self]
  | cons a t ih =>
    intro i
    have ha := ht a (List.mem_cons_self) i
    have hrest := ih (fun u hu => ht u (List.mem_cons_of_mem a hu)) i
    have hw : (0 : ℤ) ≤ a.1 := Int.natCast_nonneg _
    have hlo := mul_le_mul_of_nonneg_left ha.1 hw
    have hhi := mul_le_mul_of_nonneg_left ha.2 hw
    simp only [totalWeight, linearCombination, List.map_cons, List.sum_cons, Int.natCast_add]
    dsimp only [totalWeight, linearCombination] at hrest
    constructor <;> nlinarith only [hrest.1, hrest.2, hlo, hhi]
structure Entry (n : ℕ) where
  coeff : Coeff n
  value : ℤ
def entriesCoeff {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × Coeff n) :=
  ts.map fun t => (t.1, t.2.coeff)
def entriesValue {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × ℤ) :=
  ts.map fun t => (t.1, t.2.value)
def Correct {n : ℕ} (base bound : ℤ) (e : Entry n) : Prop :=
  e.value = pack base e.coeff ∧ ∀ i, -bound ≤ e.coeff i ∧ e.coeff i ≤ bound
theorem entries_pack {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (ht : ∀ t ∈ ts, Correct base bound t.2) :
    pack base (linearCombination (entriesCoeff ts)) = sumPacked (entriesValue ts) := by
  rw [pack_combination]
  unfold sumPacked entriesValue entriesCoeff
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t hmem
  dsimp only [Function.comp_apply]
  rw [(ht t hmem).1]
theorem entries_bound {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (hb : 0 ≤ bound) (ht : ∀ t ∈ ts, Correct base bound t.2) (i : Fin n) :
    -(totalWeight ts : ℤ) * bound ≤ linearCombination (entriesCoeff ts) i ∧
      linearCombination (entriesCoeff ts) i ≤ (totalWeight ts : ℤ) * bound := by
  have h := combination_abs_bound (entriesCoeff ts) bound hb
    (by
      intro t hmem j
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
      exact (ht u hu).2 j) i
  have hweight : totalWeight (entriesCoeff ts) = totalWeight ts := by
    clear h ht
    induction ts with
    | nil => rfl
    | cons u us ih =>
      change u.1 + totalWeight (entriesCoeff us) = u.1 + totalWeight us
      rw [ih]
  rw [hweight] at h
  exact h
def checkPacked {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n)) : Bool :=
  decide (0 ≤ bound ∧ bound * ((totalWeight lhs : ℤ) + (totalWeight rhs : ℤ)) < guard ∧
    2 * guard ≤ base) &&
    checkGuards base guard n (pack base (fun _ : Fin n => guard) +
      sumPacked (entriesValue lhs) - sumPacked (entriesValue rhs))
theorem checkPacked_sound {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n))
    (hl : ∀ t ∈ lhs, Correct base bound t.2) (hr : ∀ t ∈ rhs, Correct base bound t.2)
    (hc : checkPacked base guard bound lhs rhs = true) :
    ∀ i, 0 ≤ linearCombination (entriesCoeff lhs) i - linearCombination (entriesCoeff rhs) i := by
  obtain ⟨hbound', hcheck⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hsize, hbase⟩ := of_decide_eq_true hbound'
  let l := linearCombination (entriesCoeff lhs)
  let r := linearCombination (entriesCoeff rhs)
  have hmass : 0 ≤ (totalWeight lhs : ℤ) + (totalWeight rhs : ℤ) :=
    add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hg : 0 < guard := lt_of_le_of_lt (mul_nonneg hb hmass) hsize
  have hpos : 0 < base := by linarith
  have hlim (i : Fin n) : 0 ≤ guard + (l i - r i) ∧ guard + (l i - r i) < base := by
    have hli := entries_bound base bound lhs hb hl i
    have hri := entries_bound base bound rhs hb hr i
    change -(totalWeight lhs : ℤ) * bound ≤ l i ∧ l i ≤ (totalWeight lhs : ℤ) * bound at hli
    change -(totalWeight rhs : ℤ) * bound ≤ r i ∧ r i ≤ (totalWeight rhs : ℤ) * bound at hri
    constructor <;> nlinarith only [hsize, hbase, hli.1, hli.2, hri.1, hri.2]
  have heq : pack base (fun i => guard + (l i - r i)) =
      pack base (fun _ : Fin n => guard) + sumPacked (entriesValue lhs) -
        sumPacked (entriesValue rhs) := by
    rw [pack_add, pack_sub, entries_pack base bound lhs hl, entries_pack base bound rhs hr]
    ring
  apply checkGuards_sound base guard (fun i => l i - r i) hpos hlim
  rw [heq]
  exact hcheck
end W22Vega13.PackedRadix

namespace W22Vega13.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
def check {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Bool :=
  decide (∀ i j : Fin n, i ≤ j →
    0 ≤ sub lhs (generators forms pt st d density) i j +
      sub lhs (generators forms pt st d density) j i)
theorem check_sound {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 ≤ evalLinear (forms i) x)
    (hd : 0 ≤ eval density x) (hc : check lhs forms pt st d density = true) :
    0 ≤ eval lhs x := by
  have hr : ∀ i j : Fin n, i ≤ j →
      0 ≤ sub lhs (generators forms pt st d density) i j +
        sub lhs (generators forms pt st d density) j i := of_decide_eq_true hc
  have hs := eval_nonneg_of_symmetric_coefficients
    (sub lhs (generators forms pt st d density)) x hx hr
  rw [eval_sub] at hs
  have hg := eval_generators_nonneg forms pt st d density x hf hd
  linarith
end W22Vega13.QuadraticCertificate

namespace W22Vega13.PackedMatrix
open scoped BigOperators
def pairs : List (Fin 13 × Fin 13) :=
  ((List.finRange 13).flatMap fun i => (List.finRange 13).map fun j => (i, j)).filter
    fun u => decide (u.1 ≤ u.2)
theorem pairs_length : pairs.length = 91 := by decide
def position (k : Fin 91) : Fin 13 × Fin 13 := pairs.get (k.cast pairs_length.symm)
theorem position_complete : ∀ i j : Fin 13, i ≤ j → ∃ k : Fin 91, position k = (i, j) := by
  intro i j hij
  have hmem : (i, j) ∈ pairs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, decide_eq_true hij⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  obtain ⟨k, hk⟩ := List.get_of_mem hmem
  exact ⟨k.cast pairs_length, hk⟩
def coeffAt (q : (W22Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) : ℤ :=
  if i = j then q i i else q i j + q j i
def coeff (q : (W22Vega13.QuadraticCertificate.Quadratic 13)) (k : Fin 91) : ℤ := coeffAt q (position k).1 (position k).2
theorem coeffAt_add (q r : (W22Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.add q r) i j = coeffAt q i j + coeffAt r i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.add]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.add]
    ring
theorem coeffAt_scale (a : ℕ) (q : (W22Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.scale a q) i j = (a : ℤ) * coeffAt q i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.scale]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.scale, mul_add]
theorem coeffAt_combination (terms : List (ℕ × (W22Vega13.QuadraticCertificate.Quadratic 13))) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.combination terms) i j =
      (terms.map fun t => (t.1 : ℤ) * coeffAt t.2 i j).sum := by
  induction terms with
  | nil =>
    by_cases hij : i = j <;>
      simp only [coeffAt, QuadraticCertificate.combination, List.map_nil, List.sum_nil,
        add_zero, ite_self]
  | cons t ts ih =>
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    simp only [List.map_cons, List.sum_cons]
structure MatrixEntry where
  matrix : (W22Vega13.QuadraticCertificate.Quadratic 13)
  value : ℤ
def entry (e : MatrixEntry) : PackedRadix.Entry 91 := ⟨coeff e.matrix, e.value⟩
def asEntries (ts : List (ℕ × MatrixEntry)) : List (ℕ × PackedRadix.Entry 91) :=
  ts.map fun t => (t.1, entry t.2)
def asMatrices (ts : List (ℕ × MatrixEntry)) : List (ℕ × (W22Vega13.QuadraticCertificate.Quadratic 13)) :=
  ts.map fun t => (t.1, t.2.matrix)
theorem entry_coefficients (ts : List (ℕ × MatrixEntry)) (k : Fin 91) :
    PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination (asMatrices ts)) k := by
  induction ts with
  | nil =>
    change 0 = coeffAt (QuadraticCertificate.combination []) (position k).1 (position k).2
    rw [coeffAt_combination]
    rfl
  | cons t ts ih =>
    change (t.1 : ℤ) * coeff t.2.matrix k +
        PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination ((t.1, t.2.matrix) :: asMatrices ts)) k
    unfold coeff
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    rfl
def check (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry)) : Bool :=
  PackedRadix.checkPacked base guard bound (asEntries lhs) (asEntries rhs)
theorem check_sound (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : check base guard bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices lhs)) x := by
  have hl' (t) (ht : t ∈ asEntries lhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hl u hu
  have hr' (t) (ht : t ∈ asEntries rhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hr u hu
  have hp := PackedRadix.checkPacked_sound base guard bound (asEntries lhs) (asEntries rhs)
    hl' hr' hc
  let a := QuadraticCertificate.combination (asMatrices lhs)
  let b := QuadraticCertificate.combination (asMatrices rhs)
  have hcoeff (i j : Fin 13) (hij : i ≤ j) : 0 ≤
      QuadraticCertificate.sub a b i j + QuadraticCertificate.sub a b j i := by
    obtain ⟨k, hk⟩ := position_complete i j hij
    have h := hp k
    rw [entry_coefficients lhs k, entry_coefficients rhs k] at h
    change 0 ≤ coeffAt a (position k).1 (position k).2 -
      coeffAt b (position k).1 (position k).2 at h
    rw [hk] at h
    change 0 ≤ coeffAt a i j - coeffAt b i j at h
    change 0 ≤ (a i j - b i j) + (a j i - b j i)
    by_cases hdiag : i = j
    · subst j
      simp only [coeffAt, if_true] at h
      linarith
    · simp only [coeffAt, if_neg hdiag] at h
      linarith
  have he := QuadraticCertificate.eval_nonneg_of_symmetric_coefficients
    (QuadraticCertificate.sub a b) x hx hcoeff
  rw [QuadraticCertificate.eval_sub] at he
  exact sub_nonneg.mp he
end W22Vega13.PackedMatrix

namespace W22Vega13.QuadraticCertificate
open scoped BigOperators
structure Constraint (n : ℕ) where
  form : Linear n
  strict : Bool
abbrev Context (n : ℕ) := List (Constraint n)
def Holds {n : ℕ} (c : Constraint n) (x : Fin n → ℝ) : Prop :=
  if c.strict then 0 < evalLinear c.form x else 0 ≤ evalLinear c.form x
def Valid {n : ℕ} (ctx : Context n) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ ctx, Holds c x
theorem Holds.nonneg {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) : 0 ≤ evalLinear c.form x := by
  cases hc : c.strict
  · simpa only [Holds, hc, Bool.false_eq_true, if_false] using h
  · exact le_of_lt (by simpa only [Holds, hc, if_true] using h)
theorem Holds.pos {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) (hc : c.strict = true) : 0 < evalLinear c.form x := by
  simpa only [Holds, hc, if_true] using h
def negLinear {n : ℕ} (l : Linear n) : Linear n := fun i => -l i
theorem evalLinear_neg {n : ℕ} (l : Linear n) (x : Fin n → ℝ) :
    evalLinear (negLinear l) x = -evalLinear l x := by
  simp only [evalLinear, negLinear, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
def linearCombination {n : ℕ} (ts : List (ℕ × Constraint n)) : Linear n :=
  fun i => (ts.map fun t => (t.1 : ℤ) * t.2.form i).sum
theorem evalLinear_combination {n : ℕ} (ts : List (ℕ × Constraint n)) (x : Fin n → ℝ) :
    evalLinear (linearCombination ts) x =
      (ts.map fun t => (t.1 : ℝ) * evalLinear t.2.form x).sum := by
  induction ts with
  | nil => simp only [evalLinear, linearCombination, List.map_nil, List.sum_nil,
      Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    have hstep : evalLinear (linearCombination (t :: ts)) x =
        (t.1 : ℝ) * evalLinear t.2.form x + evalLinear (linearCombination ts) x := by
      simp only [evalLinear, linearCombination, List.map_cons, List.sum_cons,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hstep, ih]
    simp only [List.map_cons, List.sum_cons]
theorem term_values_nonneg {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hc : Valid ctx x) :
    ∀ a ∈ (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x), 0 ≤ a := by
  intro a ha
  obtain ⟨⟨k, c⟩, hkc, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg k) (hc c (List.of_mem_zip hkc).2).nonneg
def checkImplication {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) : Bool :=
  decide (∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i)
theorem checkImplication_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Valid ctx x) (hcheck : checkImplication ctx weights target = true) :
    0 ≤ evalLinear target x := by
  have hcoef : ∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i :=
    of_decide_eq_true hcheck
  have hl : evalLinear (linearCombination (weights.zip ctx)) x ≤ evalLinear target x := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (sub_nonneg.mp (hcoef i))) (hx i)
  have hn : 0 ≤ evalLinear (linearCombination (weights.zip ctx)) x := by
    rw [evalLinear_combination]
    exact List.sum_nonneg (term_values_nonneg ctx weights x hc)
  exact le_trans hn hl
def checkClosure {n : ℕ} (ctx : Context n) (weights : List ℕ) : Bool :=
  decide (∀ i, linearCombination (weights.zip ctx) i ≤ 0) &&
    (weights.zip ctx).any (fun t => decide (0 < t.1) && t.2.strict)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x)
    (hcheck : checkClosure ctx weights = true) : False := by
  obtain ⟨hcoef', hpos'⟩ := Bool.and_eq_true_iff.mp hcheck
  have hcoef : ∀ i, linearCombination (weights.zip ctx) i ≤ 0 :=
    of_decide_eq_true hcoef'
  obtain ⟨⟨k, c⟩, hkc, hstrict⟩ := List.any_eq_true.mp hpos'
  obtain ⟨hk', hs⟩ := Bool.and_eq_true_iff.mp hstrict
  have hk : 0 < k := of_decide_eq_true hk'
  have hcv := hc c (List.of_mem_zip hkc).2
  have hn : evalLinear (linearCombination (weights.zip ctx)) x ≤ 0 := by
    unfold evalLinear
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hcoef i)) (hx i)
  have hterm : 0 < (k : ℝ) * evalLinear c.form x :=
    mul_pos (Nat.cast_pos.mpr hk) (hcv.pos hs)
  have hm : (k : ℝ) * evalLinear c.form x ∈
      (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x) :=
    List.mem_map.mpr ⟨(k, c), hkc, rfl⟩
  have hle := List.single_le_sum (term_values_nonneg ctx weights x hc) _ hm
  rw [evalLinear_combination] at hn
  exact (not_lt_of_ge hn) (lt_of_lt_of_le hterm hle)
inductive CaseTree (n : ℕ) (Payload : Type*) where
  | leaf (payload : Payload)
  | closed (weights : List ℕ)
  | split (form : Linear n) (nonnegative negative : CaseTree n Payload)
def checkTree {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (ctx : Context n) : CaseTree n Payload → Bool
  | .leaf payload => leafCheck ctx payload
  | .closed weights => checkClosure ctx weights
  | .split l yes no =>
      checkTree leafCheck (ctx ++ [⟨l, false⟩]) yes &&
      checkTree leafCheck (ctx ++ [⟨negLinear l, true⟩]) no
theorem checkTree_sound {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (goal : (Fin n → ℝ) → Prop)
    (leafSound : ∀ ctx payload x, (∀ i, 0 ≤ x i) → Valid ctx x →
      leafCheck ctx payload = true → goal x)
    (tree : CaseTree n Payload) (ctx : Context n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x) (hcheck : checkTree leafCheck ctx tree = true) :
    goal x := by
  induction tree generalizing ctx with
  | leaf p => exact leafSound ctx p x hx hc hcheck
  | closed weights => exact False.elim (checkClosure_sound ctx weights x hx hc hcheck)
  | split l yes no ihY ihN =>
    obtain ⟨hY, hN⟩ := Bool.and_eq_true_iff.mp hcheck
    by_cases hl : 0 ≤ evalLinear l x
    · apply ihY (ctx ++ [⟨l, false⟩]) _ hY
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        simpa only [Holds, Bool.false_eq_true, if_false] using hl
    · apply ihN (ctx ++ [⟨negLinear l, true⟩]) _ hN
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        have hneg : 0 < -evalLinear l x := neg_pos.mpr (lt_of_not_ge hl)
        simpa only [Holds, if_true, evalLinear_neg] using hneg
end W22Vega13.QuadraticCertificate

namespace W22Vega13.PackedLeaf
open scoped BigOperators
theorem exists_nonnegative_of_nat_mixture {α : Type*} (ts : List (ℕ × α)) (r : α → ℝ)
    (hp : ∃ t ∈ ts, 0 < t.1)
    (hm : 0 ≤ (ts.map fun t => (t.1 : ℝ) * r t.2).sum) :
    ∃ t ∈ ts, 0 < t.1 ∧ 0 ≤ r t.2 := by
  by_contra h
  have hn (t : ℕ × α) (ht : t ∈ ts) (hp' : 0 < t.1) : r t.2 < 0 :=
    lt_of_not_ge fun hr => h ⟨t, ht, hp', hr⟩
  have hall (t : ℕ × α) (ht : t ∈ ts) : (t.1 : ℝ) * r t.2 ≤ 0 := by
    by_cases hz : t.1 = 0
    · simp only [hz, Nat.cast_zero, zero_mul, le_refl]
    · exact le_of_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
        (hn t ht (Nat.pos_of_ne_zero hz)))
  obtain ⟨t, ht, hp'⟩ := hp
  have hs := List.sum_lt_sum (fun u : ℕ × α => (u.1 : ℝ) * r u.2)
    (fun _ : ℕ × α => (0 : ℝ)) hall
    ⟨t, ht, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hp') (hn t ht hp')⟩
  have hz : (ts.map (fun _ : ℕ × α => (0 : ℝ))).sum = 0 := by simp
  rw [hz] at hs
  exact (not_lt_of_ge hm) hs
theorem packed_endpoint_leaf_sound (goal : Prop) (base guard bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : PackedMatrix.check base guard bound lhs rhs = true)
    (hp : ∃ t ∈ lhs, 0 < t.1)
    (hgenerators : ∀ t ∈ rhs, 0 ≤ QuadraticCertificate.eval t.2.matrix x)
    (hendpoint : ∀ t ∈ lhs, 0 < t.1 → 0 ≤ QuadraticCertificate.eval t.2.matrix x → goal) :
    goal := by
  have hcmp := PackedMatrix.check_sound base guard bound lhs rhs hl hr x hx hc
  have hnon : 0 ≤ QuadraticCertificate.eval
      (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x := by
    apply QuadraticCertificate.eval_combination_nonneg
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hgenerators u hu
  have hmix := le_trans hnon hcmp
  rw [QuadraticCertificate.eval_combination] at hmix
  have hm : 0 ≤ (lhs.map fun t => (t.1 : ℝ) * QuadraticCertificate.eval t.2.matrix x).sum := by
    simpa only [PackedMatrix.asMatrices, List.map_map, Function.comp_def] using hmix
  obtain ⟨t, ht, hp', hval⟩ :=
    exists_nonnegative_of_nat_mixture lhs (fun e => QuadraticCertificate.eval e.matrix x) hp hm
  exact hendpoint t ht hp' hval
def scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n) :
    QuadraticCertificate.Linear n := fun i => (d : ℤ) * l i
theorem eval_scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) :
    QuadraticCertificate.evalLinear (scaledLinear d l) x =
      (d : ℝ) * QuadraticCertificate.evalLinear l x := by
  simp only [QuadraticCertificate.evalLinear, scaledLinear, Int.cast_mul,
    Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem check_scaled_implication_sound {n : ℕ} (ctx : QuadraticCertificate.Context n)
    (weights : List ℕ) (d : ℕ) (target : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : QuadraticCertificate.Valid ctx x)
    (hd : 0 < d)
    (hcheck : QuadraticCertificate.checkImplication ctx weights (scaledLinear d target) = true) :
    0 ≤ QuadraticCertificate.evalLinear target x := by
  have hs := QuadraticCertificate.checkImplication_sound ctx weights (scaledLinear d target)
    x hx hc hcheck
  rw [eval_scaledLinear] at hs
  exact nonneg_of_mul_nonneg_right hs (Nat.cast_pos.mpr hd)
end W22Vega13.PackedLeaf

namespace W22Vega13.AffineCapacity
open scoped BigOperators
open QuadraticCertificate
structure Implication (m : ℕ) where
  denominator : ℕ
  terms : List (ℕ × Fin m)
def premises {m n : ℕ} (forms : Fin m → Linear n) (c : Implication m) : Context n :=
  c.terms.map fun u => ⟨forms u.2, false⟩
def checkRow {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) : Bool :=
  decide (0 < c.denominator) &&
    checkImplication (premises forms c) (c.terms.map Prod.fst)
      (PackedLeaf.scaledLinear c.denominator target)
theorem checkRow_sound {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hcheck : checkRow forms target c = true) :
    0 ≤ evalLinear target x := by
  obtain ⟨hd, hrow⟩ := Bool.and_eq_true_iff.mp hcheck
  apply PackedLeaf.check_scaled_implication_sound (premises forms c) (c.terms.map Prod.fst)
    c.denominator target x hx _ (of_decide_eq_true hd) hrow
  intro z hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  exact hf u.2
def basis {n : ℕ} (D : ℕ) (i : Fin n) : Linear n := fun j =>
  if j = i then (D : ℤ) else 0
def upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) : Linear n := fun j =>
  basis D i j - A i j
theorem eval_basis {n : ℕ} (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (basis D i) x = (D : ℝ) * x i := by
  unfold evalLinear basis
  simp only [apply_ite, Int.cast_natCast, Int.cast_zero, ite_mul, zero_mul]
  simp
theorem eval_upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (upperRow A D i) x = (D : ℝ) * x i - AffineSelectors.line A x i := by
  rw [← eval_basis]
  simp only [evalLinear, upperRow, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
    AffineSelectors.line]
def checkPolicy {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) : Bool :=
  decide (0 < D) && (decide (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) &&
    decide (∀ i, checkRow forms (A i) (lower i) = true ∧
      checkRow forms (upperRow A D i) (upper i) = true))
theorem checkPolicy_sound {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (hcheck : checkPolicy forms D A lower upper = true) :
    0 < D ∧ (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line A x i ∧ AffineSelectors.line A x i ≤ (D : ℝ) * x i := by
  obtain ⟨hd, rest⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true hd, of_decide_eq_true hc, ?_⟩
  intro i
  obtain ⟨hl, hu⟩ := (of_decide_eq_true hr) i
  have hlo := checkRow_sound forms (A i) (lower i) x hx hf hl
  have hup := checkRow_sound forms (upperRow A D i) (upper i) x hx hf hu
  rw [eval_upperRow] at hup
  exact ⟨hlo, sub_nonneg.mp hup⟩
end W22Vega13.AffineCapacity

namespace W22Vega13.AffineCodec
open QuadraticCertificate AffineCapacity
abbrev Reader := StateT (List ℕ) Option
def reject {α : Type} : Reader α := fun _ => none
def readU : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b :: bs =>
    if b < 128 then some (b, bs)
    else if b < 256 then do
      let (tailValue, rest) ← readU bs
      return (b - 128 + 128 * tailValue, rest)
    else none
def unzigzag (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)
def readZ : Reader ℤ := do return unzigzag (← readU)
def repeatRead {α : Type} (r : Reader α) : ℕ → Reader (List α)
  | 0 => pure []
  | n + 1 => do
      let a ← r
      return a :: (← repeatRead r n)
def readVector : Reader (Linear 13) := do
  let mask ← readU
  if mask ≥ 8192 then return ← reject
  let coeffs ← (List.finRange 13).mapM fun i =>
    if mask.testBit i.val then readZ else pure 0
  return fun i => coeffs.getD i.val 0
def readTerm (m : ℕ) : Reader (ℕ × Fin m) := do
  let i ← readU
  let q ← readU
  if hi : i < m then
    if 0 < q then return (q, ⟨i, hi⟩) else reject
  else reject
def readImplication (m : ℕ) : Reader (Implication m) := do
  let code ← readU
  let d ← if code % 2 = 1 then readU else pure 1
  if d = 0 then return ← reject
  let ts ← repeatRead (readTerm m) (code / 2)
  return ⟨d, ts⟩
def numerator {m : ℕ} (forms : Fin m → Linear 13) (c : Implication m) : Linear 13 :=
  fun i => (c.terms.map fun t => (t.1 : ℤ) * forms t.2 i).sum
structure Row (m : ℕ) where
  coefficients : Linear 13
  lower : Implication m
  upper : Implication m
def emptyRow (m : ℕ) : Row m := ⟨fun _ => 0, ⟨1, []⟩, ⟨1, []⟩⟩
def diagonalProof {m : ℕ} (i : Fin m) (k : ℕ) : Implication m :=
  ⟨1, if k = 0 then [] else [(k, i)]⟩
def diagonalRow (m D : ℕ) (i : Fin 13) (z : ℕ) : Reader (Row m) := do
  if hi : i.val < m then
    if z ≤ D then
      return ⟨basis z i, diagonalProof ⟨i.val, hi⟩ z, diagonalProof ⟨i.val, hi⟩ (D-z)⟩
    else reject
  else reject
def readRow {m : ℕ} (forms : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Reader (Row m) := do
  match ← readU with
  | 0 => diagonalRow m D i 0
  | 1 => diagonalRow m D i D
  | 2 => diagonalRow m D i (← readU)
  | 3 =>
      let low ← readImplication m
      let up ← readImplication m
      let lo := numerator forms low
      let hi := numerator forms up
      let row : Linear 13 := fun j => lo j / (low.denominator : ℤ)
      if (∀ j, lo j % (low.denominator : ℤ) = 0) ∧
          (∀ j, hi j = (up.denominator : ℤ) * (basis D i j - row j)) then
        return ⟨row, low, up⟩
      else reject
  | _ => reject
structure Policy (m : ℕ) where
  denominator : ℕ
  weight : ℕ
  matrix : Quadratic 13
  lower : Fin 13 → Implication m
  upper : Fin 13 → Implication m
def readPolicy {m : ℕ} (forms : Fin m → Linear 13) : Reader (Policy m) := do
  let D ← readU
  let a ← readU
  if D = 0 ∨ a = 0 then return ← reject
  let rows ← (List.finRange 13).mapM (readRow forms D)
  let row := fun (i : Fin 13) => rows.getD i.val (emptyRow m)
  return ⟨D, a, fun i => (row i).coefficients, fun i => (row i).lower, fun i => (row i).upper⟩
def checkDecoded {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m) : Bool :=
  decide (0 < p.weight) && checkPolicy forms p.denominator p.matrix p.lower p.upper
theorem checkDecoded_sound {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (h : checkDecoded forms p = true) :
    0 < p.weight ∧ 0 < p.denominator ∧ (∀ j, 2 * (∑ i, p.matrix i j) = (p.denominator : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line p.matrix x i ∧
        AffineSelectors.line p.matrix x i ≤ (p.denominator : ℝ) * x i := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true ha, checkPolicy_sound forms p.denominator p.matrix p.lower p.upper x hx hf hc⟩
example : readU [194, 243, 93, 11] = some (1538498, [11]) := by decide
example : readU [255] = none := by decide
example : readU [283] = none := by decide
example : readZ [3, 17] = some (-2, [17]) := by decide
example : ((readVector [5, 4, 5, 99]).map fun p => (p.1 0, p.1 1, p.1 2, p.2)) =
    some (2, 0, -3, [99]) := by decide
example : (readImplication 3 [3, 0, 0, 2]).isNone := by decide
example : (readImplication 3 [2, 3, 1]).isNone := by decide
example : (readImplication 3 [2, 0, 0]).isNone := by decide
end W22Vega13.AffineCodec

namespace W22Vega13.AffineClosure
open scoped BigOperators
open QuadraticCertificate AffineCapacity
inductive Kind where
  | negativeTotal
  | strictPositiveZero
  deriving DecidableEq
def total {n : ℕ} : Constraint n := ⟨fun _ => 1, true⟩
theorem total_holds {n : ℕ} (x : Fin n → ℝ) (hs : (∑ i, x i) = 1) :
    Holds total x := by
  simp only [Holds, total, if_true, evalLinear, Int.cast_one, one_mul, hs, zero_lt_one]
def withTotal {n : ℕ} (ctx : Context n) : Context n := total :: ctx
def cited {n : ℕ} (ctx : Context n) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  c.terms.map fun t => (t.1, (withTotal ctx).get t.2)
def uses {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  match kind with
  | .negativeTotal => (c.denominator, total) :: cited ctx c
  | .strictPositiveZero => cited ctx c
def check {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) : Bool :=
  let u := uses ctx kind c
  decide (0 < c.denominator) && QuadraticCertificate.checkClosure (u.map Prod.snd) (u.map Prod.fst)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (kind : Kind)
    (c : Implication (withTotal ctx).length) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) (hctx : Valid ctx x)
    (hcheck : check ctx kind c = true) : False := by
  obtain ⟨_, hclose⟩ := Bool.and_eq_true_iff.mp hcheck
  have hT := total_holds x hs
  have hwith : Valid (withTotal ctx) x := by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact hT
    · exact hctx a h
  have hcit (t) (ht : t ∈ cited ctx c) : Holds t.2 x := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact hwith _ (List.get_mem ..)
  have hu (t) (ht : t ∈ uses ctx kind c) : Holds t.2 x := by
    cases kind with
    | negativeTotal =>
      rcases List.mem_cons.mp ht with h | h
      · subst t; exact hT
      · exact hcit t h
    | strictPositiveZero => exact hcit t ht
  apply QuadraticCertificate.checkClosure_sound _ _ x hx _ hclose
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact hu t ht
def readClosure {n : ℕ} (ctx : Context n) :
    AffineCodec.Reader (Kind × Implication (withTotal ctx).length) := do
  match ← AffineCodec.readU with
  | 0 => return (.negativeTotal, ← AffineCodec.readImplication _)
  | 1 => return (.strictPositiveZero, ← AffineCodec.readImplication _)
  | _ => AffineCodec.reject
def same {n : ℕ} (a b : Linear n) : Bool := decide (∀ i, a i = b i)
def strengthen {n : ℕ} (a b : Constraint n) : Constraint n :=
  ⟨a.form, a.strict || b.strict⟩
theorem strengthen_holds {n : ℕ} (a b : Constraint n) (x : Fin n → ℝ)
    (eqf : ∀ i, a.form i = b.form i) (ha : Holds a x) (hb : Holds b x) :
    Holds (strengthen a b) x := by
  have he := funext eqf
  unfold Holds at *
  rw [← he] at hb
  cases e1 : a.strict <;> cases e2 : b.strict <;> simp_all only [strengthen,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true]
def mergeForm {n : ℕ} (d : Constraint n) : Context n → Context n
  | [] => [d]
  | c :: cs => if same c.form d.form then strengthen c d :: cs else c :: mergeForm d cs
theorem merge_valid {n : ℕ} (d : Constraint n) (x : Fin n → ℝ) (hd : Holds d x) :
    ∀ ctx, Valid ctx x → Valid (mergeForm d ctx) x := by
  intro ctx
  induction ctx with
  | nil =>
    intro hc a ha
    have he := List.mem_singleton.mp ha
    subst a; exact hd
  | cons c cs ih =>
    intro hc a ha
    have hhead := hc c (List.mem_cons_self ..)
    have htail : Valid cs x := fun z hz => hc z (List.mem_cons_of_mem _ hz)
    rw [mergeForm] at ha
    split_ifs at ha with h
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact strengthen_holds c d x (of_decide_eq_true h) hhead hd
      · exact htail _ ht
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact hhead
      · exact ih htail a ht
def pushAfter {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n) : Context n :=
  ctx.take baseCount ++ mergeForm d (ctx.drop baseCount)
theorem push_valid {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n)
    (x : Fin n → ℝ) (hc : Valid ctx x) (hd : Holds d x) :
    Valid (pushAfter baseCount ctx d) x := by
  intro z hz
  rcases List.mem_append.mp hz with hp | hm
  · exact hc z (List.mem_of_mem_take hp)
  · exact merge_valid d x hd _ (fun a ha => hc a (List.mem_of_mem_drop ha)) z hm
def positive {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨l, false⟩
def negative {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨negLinear l, true⟩
theorem wireSplit {n : ℕ} (ctx : Context n) (l : Linear n) (x : Fin n → ℝ)
    (hc : Valid ctx x) : Valid (positive ctx l) x ∨ Valid (negative ctx l) x := by
  by_cases h : 0 ≤ evalLinear l x
  · left
    apply push_valid 38 ctx _ x hc
    exact h
  · right
    apply push_valid 38 ctx _ x hc
    simpa only [Holds, if_true, evalLinear_neg] using neg_pos.mpr (lt_of_not_ge h)
example : (readClosure ([] : Context 1) [2]).isNone := by decide
end W22Vega13.AffineClosure

namespace W22Vega13.FlatCases
open QuadraticCertificate
open scoped BigOperators
def masks : Fin 13 → ℕ := ![300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
def base : Fin 38 → Linear 13 := ![![1,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,0,0,0,1],![2,2,-3,-3,2,-3,2,2,-3,2,2,2,2],![2,2,2,-3,-3,-3,2,2,-3,2,2,2,2],![-3,-3,2,2,2,2,-3,2,2,-3,2,2,2],![-3,2,2,2,-3,2,-3,2,2,-3,2,2,2],![-3,-3,2,2,2,2,2,-3,2,2,-3,2,2],![2,-3,-3,2,2,2,2,-3,2,2,-3,2,2],![2,2,-3,-3,2,2,2,-3,2,2,-3,2,2],![-3,2,2,2,-3,2,-3,2,2,2,2,-3,2],![2,2,2,-3,-3,2,2,2,-3,2,2,-3,2],![2,2,2,2,-3,2,-3,2,-3,2,2,-3,2],![2,-3,-3,2,2,2,2,2,2,2,-3,-3,2],![-3,-3,2,2,2,2,-3,2,2,2,-3,-3,2],![2,2,-3,-3,2,2,2,2,-3,2,-3,-3,2],![2,2,2,2,2,2,-3,2,-3,2,-3,-3,2],![2,2,2,-3,-3,-3,2,2,2,2,2,2,-3],![2,-3,-3,2,2,2,2,-3,2,2,2,2,-3],![2,2,-3,-3,2,-3,2,-3,2,2,2,2,-3],![-3,2,2,2,-3,2,2,2,2,-3,2,2,-3],![2,2,2,2,-3,-3,2,2,2,-3,2,2,-3],![-3,-3,2,2,2,2,2,-3,2,-3,2,2,-3],![2,2,2,2,2,-3,2,-3,2,-3,2,2,-3],![0,0,0,0,0,1,-1,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,-1,0,0,0,0],![0,0,0,0,0,0,0,0,1,-1,0,0,0],![1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1]]
def strict : Fin 38 → Bool := ![false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true]
def low : Fin 5 → Linear 13 := ![![-39,-39,11,11,11,11,11,11,11,11,11,11,11],![-39,11,11,11,-39,11,11,11,11,11,11,11,11],![11,-39,-39,11,11,11,11,11,11,11,11,11,11],![11,11,-39,-39,11,11,11,11,11,11,11,11,11],![11,11,11,-39,-39,11,11,11,11,11,11,11,11]]
def high : Fin 5 → Linear 13 := ![![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1],![-1,1,1,1,-1,1,-1,1,1,-1,1,-1,-1],![1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1],![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,-1],![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
def goal (x : Fin 13 → ℝ) : Prop :=
  ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
    25 * AffineSelectors.energy graph s ≤ 1
def bit (cell : ℕ) (i : Fin 5) := cell.testBit (4-i.val)
def region (b : Bool) (i : Fin 5) := if b then high i else low i
def roots (cell : ℕ) (strong : Bool) : Context 13 :=
  ((List.finRange 38).map (fun i => ⟨base i,strict i⟩) ++
    (List.finRange 5).map (fun i => ⟨region (bit cell i) i,false⟩)) ++
    (if strong then ((List.finRange 5).filter (bit cell)).map
      (fun i => ⟨negLinear (low i),false⟩) else [])
def form (ctx : Context 13) (i : Fin ctx.length) : Linear 13 := (ctx.get i).form
theorem form_nonneg {ctx : Context 13} (x : Fin 13 → ℝ) (hc : Valid ctx x)
    (i : Fin ctx.length) : 0 ≤ evalLinear (form ctx i) x := (hc _ (List.get_mem ..)).nonneg
end W22Vega13.FlatCases

namespace W22Vega13
open scoped BigOperators
theorem fill_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F) (m : ℝ)
    (hF_le : (∑ x ∈ F, w x) ≤ m)
    (hFv_ge : m ≤ (∑ x ∈ F, w x) + w v) :
    ∃ s : V → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = m ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        (∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * (m - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0) := by
  let r : ℝ := m - ∑ x ∈ F, w x
  have hr0 : 0 ≤ r := sub_nonneg.mpr hF_le
  have hr_le : r ≤ w v := by dsimp only [r]; linarith
  let s : V → ℝ := fun z => if z ∈ F then w z else if z = v then r else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z
    dsimp only [s]
    split_ifs
    · exact ⟨hw0 z, le_refl _⟩
    · subst z; exact ⟨hr0, hr_le⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · have hsupp : ∑ z, s z = ∑ z ∈ insert v F, s z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, not_or] at hz
      simp only [s, if_neg hz.2, if_neg hz.1]
    rw [hsupp, Finset.sum_insert hvF]
    have hsv : s v = r := by simp only [s, if_neg hvF, ite_true]
    have hsF : ∑ z ∈ F, s z = ∑ z ∈ F, w z :=
      Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
    rw [hsv, hsF]
    dsimp only [r]
    ring
  · have hsupp_xy : (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ∑ x ∈ insert v F, ∑ y ∈ insert v F, if R x y then s x * s y else 0 := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ v ∧ x ∉ F := by
          simpa [Finset.mem_sdiff, Finset.mem_insert, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => by
          simp only [s, if_neg hx'.2, if_neg hx'.1, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, not_or] at hy
        simp only [s, if_neg hy.2, if_neg hy.1, mul_zero, ite_self]
    rw [hsupp_xy, Finset.sum_insert hvF]
    simp_rw [Finset.sum_insert hvF]
    rw [Finset.sum_add_distrib, if_neg (hirrefl v), zero_add]
    have hFF : (∑ x ∈ F, ∑ y ∈ F, if R x y then s x * s y else 0) =
        ∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0 :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
        simp only [s, if_pos hx, if_pos hy]
    have hFv : (∑ x ∈ F, if R x v then s x * s v else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    have hvF' : (∑ x ∈ F, if R v x then s v * s x else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hsymm v x, s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    rw [hFF, hFv, hvF']
    dsimp only [r]
    ring
theorem sparse_half_of_full_set_and_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hF_le : (∑ x ∈ F, w x) ≤ 1 / 2)
    (hFv_ge : 1 / 2 ≤ (∑ x ∈ F, w x) + w v)
    (hcost : 25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
      2 * (1 / 2 - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0)) ≤ 1) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ⟩ :=
    fill_one_vertex R hsymm hirrefl w hw0 F v hvF (1 / 2) hF_le hFv_ge
  refine ⟨s, hs0, hsm, ?_⟩
  rw [hsQ]
  exact hcost
theorem sparse_half_of_homogeneous_certificate
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hA : 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x))
    (hB : 0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z))
    (hP : 0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if R x v then w x else 0))) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  refine sparse_half_of_full_set_and_one_vertex R hsymm hirrefl w hw0 F v hvF ?_ ?_ ?_
  · rw [hwsum] at hA
    linarith
  · rw [hwsum] at hB
    linarith
  · simpa only [hwsum, one_pow] using (sub_nonneg.mp hP)
end W22Vega13

namespace W22Vega13
open scoped BigOperators
abbrev Vertex := Fin 5 ⊕ Fin 8
abbrev p (i : Fin 5) : Vertex := Sum.inl i
abbrev t (i : Fin 8) : Vertex := Sum.inr i
def Adj (x y : Vertex) : Prop :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
instance instDecidableAdj : DecidableRel Adj := fun x y => by
  cases x <;> cases y <;> unfold Adj <;> infer_instance
theorem adj_symm (x y : Vertex) : Adj x y ↔ Adj y x := by
  revert x y
  decide
theorem adj_irrefl (x : Vertex) : ¬ Adj x x := by
  revert x
  decide
def independentSet (k : Fin 21) : Finset Vertex :=
  match k.val with
  | 0 => {p 2, p 3, t 0, t 3}
  | 1 => {p 3, p 4, t 0, t 3}
  | 2 => {p 0, p 1, t 1, t 4}
  | 3 => {p 0, p 4, t 1, t 4}
  | 4 => {p 0, p 1, t 2, t 5}
  | 5 => {p 1, p 2, t 2, t 5}
  | 6 => {p 2, p 3, t 2, t 5}
  | 7 => {p 0, p 4, t 1, t 6}
  | 8 => {p 3, p 4, t 3, t 6}
  | 9 => {p 4, t 1, t 3, t 6}
  | 10 => {p 1, p 2, t 5, t 6}
  | 11 => {p 0, p 1, t 1, t 5, t 6}
  | 12 => {p 2, p 3, t 3, t 5, t 6}
  | 13 => {t 1, t 3, t 5, t 6}
  | 14 => {p 3, p 4, t 0, t 7}
  | 15 => {p 1, p 2, t 2, t 7}
  | 16 => {p 2, p 3, t 0, t 2, t 7}
  | 17 => {p 0, p 4, t 4, t 7}
  | 18 => {p 4, t 0, t 4, t 7}
  | 19 => {p 0, p 1, t 2, t 4, t 7}
  | _ => {t 0, t 2, t 4, t 7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem independentSet_independent (k : Fin 21) :
    ∀ x ∈ independentSet k, ∀ y ∈ independentSet k, ¬ Adj x y := by
  revert k
  decide
theorem independent_form_pos (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 < 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) := by
  have hk := hI (independentSet k) (independentSet_independent k)
  rw [hwsum]
  linarith
theorem independent_form_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 ≤ 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) :=
  le_of_lt (independent_form_pos w hwsum hI k)
theorem pentagon_form_pos (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hP : 1 / 2 < ∑ i : Fin 5, w (p i)) :
    0 < 2 * (∑ i : Fin 5, w (p i)) - (∑ z, w z) := by
  rw [hwsum]
  linarith
theorem sum_weights (w : Vertex → ℝ) :
    (∑ z, w z) =
      w (p 0) + w (p 1) + w (p 2) + w (p 3) + w (p 4) +
      w (t 0) + w (t 1) + w (t 2) + w (t 3) + w (t 4) +
      w (t 5) + w (t 6) + w (t 7) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring
end W22Vega13

namespace W22Vega13
open scoped BigOperators
theorem crown_quadratic_identity
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
      a ^ 2 * (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
        a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) := by
    by_cases hxy : R x y
    · rw [if_pos hxy, if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, _, _⟩ := hz x y hxy
      calc
        _ = f x * f y + a * (f x * g y) + a * (f x * h y) +
            a * (g x * f y) + a * (h x * f y) +
            a ^ 2 * ((g x + h x) * (g y + h y)) := by ring
        _ = _ := by rw [hff, hfg, hfh, hgf, hhf]; ring
    · simp only [if_neg hxy, mul_zero]
  calc
    _ = ∑ x, ∑ y, a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hp x y
    _ = _ := by simp only [Finset.mul_sum]
theorem crown_quadratic_bound
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
      2 * a ^ 2 * (∑ x, g x) * (∑ x, h x) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
        a ^ 2 * (g x * h y + h x * g y) := by
    by_cases hxy : R x y
    · rw [if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, hgg, hhh⟩ := hz x y hxy
      have heq : (f x + a * g x + a * h x) * (f y + a * g y + a * h y) =
          f x * f y + a * (f x * g y) + a * (f x * h y) +
          a * (g x * f y) + a * (h x * f y) + a ^ 2 * (g x * g y) +
          a ^ 2 * (h x * h y) + a ^ 2 * (g x * h y + h x * g y) := by ring
      rw [heq, hff, hfg, hfh, hgf, hhf, hgg, hhh]
      simp
    · rw [if_neg hxy]
      exact mul_nonneg (sq_nonneg a)
        (add_nonneg (mul_nonneg (hg x) (hh y)) (mul_nonneg (hh x) (hg y)))
  calc
    _ ≤ ∑ x, ∑ y, a ^ 2 * (g x * h y + h x * g y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hp x y
    _ = a ^ 2 * ((∑ x, g x) * (∑ y, h y) + (∑ x, h x) * (∑ y, g y)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> rw [Finset.sum_comm]
    _ = _ := by ring
theorem scaled_crown_functions
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (w f g h : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hdom : ∀ x, f x + g x + h x ≤ w x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (hcore : (∑ x, f x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x, f x) + (∑ x, g x) + (∑ x, h x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x, f x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x, f x) / ((∑ x, g x) + (∑ x, h x))) ^ 2 *
          (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  let u : ℝ := ∑ x, f x
  let b : ℝ := ∑ x, g x
  let c : ℝ := ∑ x, h x
  let z : ℝ := b + c
  let r : ℝ := 1 / 2 - u
  let a : ℝ := r / z
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hg x
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun x _ => hh x
  have hz0 : 0 ≤ z := add_nonneg hb0 hc0
  have hr0 : 0 ≤ r := sub_nonneg.mpr hcore
  have hrz : r ≤ z := by dsimp only [r, z, u, b, c]; linarith
  have ha0 : 0 ≤ a := div_nonneg hr0 hz0
  have ha1 : a ≤ 1 := by
    by_cases hz' : z = 0
    · simp [a, hz']
    · exact (div_le_one (lt_of_le_of_ne hz0 (Ne.symm hz'))).mpr hrz
  have haz : a * z = r := by
    by_cases hz' : z = 0
    · have hr' : r = 0 := le_antisymm (by simpa [hz'] using hrz) hr0
      simp [a, hz', hr']
    · exact div_mul_cancel₀ r hz'
  let s : V → ℝ := fun x => f x + a * g x + a * h x
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro x
    have hag : a * g x ≤ g x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hg x)
    have hah : a * h x ≤ h x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hh x)
    refine ⟨add_nonneg (add_nonneg (hf x) (mul_nonneg ha0 (hg x)))
      (mul_nonneg ha0 (hh x)), ?_⟩
    exact le_trans (add_le_add (add_le_add (le_refl (f x)) hag) hah) (hdom x)
  · have hsum : (∑ x, s x) = u + a * b + a * c := by
      simp only [s, u, b, c, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    dsimp only [z, r] at haz
    nlinarith only [haz]
  · have hquad := crown_quadratic_bound R f g h hg hh hz a
    change (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 2 * a ^ 2 * b * c at hquad
    have hbc : 2 * b * c ≤ (b + c) ^ 2 / 2 := by nlinarith [sq_nonneg (b - c)]
    calc
      _ ≤ 2 * a ^ 2 * b * c := hquad
      _ ≤ a ^ 2 * z ^ 2 / 2 := by
        have hm := mul_le_mul_of_nonneg_left hbc (sq_nonneg a)
        dsimp only [z]
        nlinarith only [hm]
      _ = (a * z) ^ 2 / 2 := by ring
      _ = r ^ 2 / 2 := by rw [haz]
      _ = _ := rfl
  · exact crown_quadratic_identity R f g h hz a
def restrictWeights {V : Type*} [DecidableEq V] (F : Finset V) (w : V → ℝ) : V → ℝ :=
  fun x => if x ∈ F then w x else 0
theorem restrictWeights_nonneg {V : Type*} [DecidableEq V]
    (F : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (x : V) :
    0 ≤ restrictWeights F w x := by
  unfold restrictWeights
  split_ifs <;> first | exact hw x | exact le_refl 0
theorem restrictWeights_sum {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (w : V → ℝ) :
    (∑ x, restrictWeights F w x) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ x ∈ F, restrictWeights F w x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [restrictWeights, if_neg hx]
    _ = _ := Finset.sum_congr rfl fun x hx => by simp only [restrictWeights, if_pos hx]
theorem restrictWeights_mul_zero {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (F G : Finset V)
    (hFG : ∀ x ∈ F, ∀ y ∈ G, ¬ R x y) (w : V → ℝ)
    (x y : V) (hxy : R x y) :
    restrictWeights F w x * restrictWeights G w y = 0 := by
  by_cases hx : x ∈ F
  · by_cases hy : y ∈ G
    · exact False.elim (hFG x hx y hy hxy)
    · simp only [restrictWeights, if_neg hy, mul_zero]
  · simp only [restrictWeights, if_neg hx, zero_mul]
theorem scaled_crown
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x ∈ I, w x) / ((∑ x ∈ A, w x) + (∑ x ∈ B, w x))) ^ 2 *
          (∑ x, ∑ y, if R x y then
            (restrictWeights A w x + restrictWeights B w x) *
            (restrictWeights A w y + restrictWeights B w y) else 0) := by
  have hII' : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
  have hIA' : ∀ x ∈ I, ∀ y ∈ A, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inr hy))
  have hIB' : ∀ x ∈ I, ∀ y ∈ B, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inr hy)
  have hAI' : ∀ x ∈ A, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIA' y hy x hx ((hsymm x y).mp hxy)
  have hBI' : ∀ x ∈ B, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIB' y hy x hx ((hsymm x y).mp hxy)
  have hdom (x : V) :
      restrictWeights I w x + restrictWeights A w x + restrictWeights B w x ≤ w x := by
    by_cases hi : x ∈ I
    · have ha : x ∉ A := fun ha => Finset.disjoint_left.mp hIA hi ha
      have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hIB hi hb
      simp only [restrictWeights, if_pos hi, if_neg ha, if_neg hb, add_zero, le_refl]
    · by_cases ha : x ∈ A
      · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
        simp only [restrictWeights, if_neg hi, if_pos ha, if_neg hb, zero_add, add_zero, le_refl]
      · by_cases hb : x ∈ B
        · simp only [restrictWeights, if_neg hi, if_neg ha, if_pos hb, zero_add, le_refl]
        · simpa only [restrictWeights, if_neg hi, if_neg ha, if_neg hb, zero_add] using hw x
  have hzero (x y : V) (hxy : R x y) :=
    And.intro (restrictWeights_mul_zero R I I hII' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I A hIA' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I B hIB' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A I hAI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R B I hBI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A A hA w x y hxy)
        (restrictWeights_mul_zero R B B hB w x y hxy))))))
  have hs := scaled_crown_functions R w (restrictWeights I w) (restrictWeights A w)
    (restrictWeights B w) (restrictWeights_nonneg I w hw) (restrictWeights_nonneg A w hw)
    (restrictWeights_nonneg B w hw) hdom hzero
    (by simpa only [restrictWeights_sum] using hcore)
    (by simpa only [restrictWeights_sum] using hcover)
  simpa only [restrictWeights_sum] using hs
theorem scaled_crown_sparse_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (hcost : (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ≤ 1 / 25) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ, _⟩ :=
    scaled_crown R hsymm w hw I A B hIA hIB hAB hI hA hB hcore hcover
  refine ⟨s, hs0, hsm, ?_⟩
  linarith
end W22Vega13

namespace W22Vega13
open scoped BigOperators
structure Admissible (w : Vertex → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  mass : (∑ z, w z) = 1
  p4_pos : 0 < w (p 4)
  sym10 : w (t 1) ≤ w (t 0)
  sym30 : w (t 3) ≤ w (t 0)
  sym43 : w (t 4) ≤ w (t 3)
  pentagon : 1 / 2 < ∑ i : Fin 5, w (p i)
  dense : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0)
  independent : ∀ I : Finset Vertex,
    (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5
def SparseHalf (w : Vertex → ℝ) : Prop :=
  ∃ s : Vertex → ℝ,
    (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
    25 * (∑ x, ∑ y, if Adj x y then s x * s y else 0) ≤ 1
theorem quadratic_eq_classical (w : Vertex → ℝ) :
    (∑ x, ∑ y, if Adj x y then w x * w y else 0) =
      ∑ x, ∑ y, @ite ℝ (Adj x y) (Classical.propDecidable (Adj x y))
        (w x * w y) 0 := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : Adj x y
  · simp only [if_pos hxy]
  · simp only [if_neg hxy]
def FullSetCertificate (w : Vertex → ℝ) : Prop :=
  ∃ (F : Finset Vertex) (v : Vertex), v ∉ F ∧
    0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x) ∧
    0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z) ∧
    0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_certificate (w : Vertex → ℝ) (ha : Admissible w)
    (hc : FullSetCertificate w) : SparseHalf w := by
  obtain ⟨F, v, hvF, hA, hB, hP⟩ := hc
  exact sparse_half_of_homogeneous_certificate Adj adj_symm adj_irrefl
    w ha.nonneg ha.mass F v hvF hA hB hP
theorem h2_of_sparse_half
    (solve : ∀ w : Vertex → ℝ, Admissible w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1_H1_R1.H2 := by
  intro w hw0 hsum hp4 h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  obtain ⟨s, hs0, hsum', hcost⟩ :=
    solve w ⟨hw0, hsum, hp4, h10, h30, h43, hP, hQ', hI⟩
  refine ⟨s, hs0, hsum', ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W22Vega13

namespace W22Vega13.FlatTransport
open scoped BigOperators
open W22Vega13.AffineSelectors
theorem energy_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (t : U → ℝ) : energy R (fun v => t (e v)) = energy S t := by
  let f (i j : U) : ℝ := if S i j then t i * t j else 0
  calc
    _ = ∑ v : V, ∑ u : V, f (e v) (e u) := by
      unfold energy
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [f, h v u]
    _ = ∑ v : V, ∑ j : U, f (e v) j :=
      Finset.sum_congr rfl fun v _ => e.sum_comp (f (e v))
    _ = _ := e.sum_comp (fun i : U => ∑ j : U, f i j)
theorem sparse_half_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (w : V → ℝ)
    (hs : ∃ t : U → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w (e.symm i)) ∧
      (∑ i, t i) = 1/2 ∧ 25 * energy S t ≤ 1) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v, s v) = 1/2 ∧ 25 * energy R s ≤ 1 := by
  obtain ⟨t, ht, htMass, htCost⟩ := hs
  exact ⟨fun v => t (e v), fun v => by simpa only [e.symm_apply_apply] using ht (e v),
    (e.sum_comp t).trans htMass, by rwa [energy_transport e R S h t]⟩
end W22Vega13.FlatTransport

namespace W22Vega13.FlatVega
open scoped BigOperators
open AffineSelectors
def masks : Fin 13 → ℕ := ![300, 312, 593, 579, 1158, 3139, 4268, 2384, 4739, 3340, 4656, 4768, 3392]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
abbrev flatten : Vertex ≃ Fin 13 := finSumFinEquiv
def weights (w : Vertex → ℝ) (i : Fin 13) : ℝ := w (flatten.symm i)
set_option maxRecDepth 100000 in
theorem graph_agrees (v u : Vertex) : Adj v u ↔ graph (flatten v) (flatten u) := by
  revert v u
  decide +kernel
theorem weights_mass (w : Vertex → ℝ) (h : Admissible w) : (∑ i, weights w i) = 1 :=
  (flatten.symm.sum_comp w).trans h.mass
theorem sparse_half_of_flat (w : Vertex → ℝ)
    (hs : ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ weights w i) ∧
      (∑ i, s i) = 1/2 ∧ 25 * energy graph s ≤ 1) : SparseHalf w :=
  FlatTransport.sparse_half_transport flatten Adj graph graph_agrees w hs
end W22Vega13.FlatVega

namespace W22Vega13
open scoped BigOperators
theorem exists_positive_weight_nonneg
    {ι : Type*} [Fintype ι] (a r : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : (∑ i, a i) = 1)
    (hmix : 0 ≤ ∑ i, a i * r i) :
    ∃ i, 0 < a i ∧ 0 ≤ r i := by
  classical
  by_contra h
  have hr (i : ι) (hi : 0 < a i) : r i < 0 :=
    lt_of_not_ge fun hi' => h ⟨i, hi, hi'⟩
  have hterm (i : ι) : a i * r i ≤ 0 := by
    by_cases hi : a i = 0
    · simp only [hi, zero_mul, le_refl]
    · have hi' : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
      exact le_of_lt (mul_neg_of_pos_of_neg hi' (hr i hi'))
  have hex : ∃ i, 0 < a i := by
    by_contra hpos
    have hi (i : ι) : a i ≤ 0 := le_of_not_gt fun hi' => hpos ⟨i, hi'⟩
    have hz : (∑ i, a i) ≤ 0 := Finset.sum_nonpos fun i _ => hi i
    rw [hsum] at hz
    linarith
  obtain ⟨i, hi⟩ := hex
  have hneg : (∑ j, a j * r j) < ∑ _j : ι, (0 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hterm j
    · exact ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (hr i hi)⟩
  have hneg' : (∑ j, a j * r j) < 0 := by simpa only [Finset.sum_const_zero] using hneg
  exact (not_lt_of_ge hmix) hneg'
noncomputable def endpointMargin (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) : ℝ :=
  (∑ z, w z) ^ 2 -
    25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
      2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
        (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_endpoint_mixture
    {ι : Type*} [Fintype ι]
    (w : Vertex → ℝ) (hw : Admissible w)
    (F : ι → Finset Vertex) (v : ι → Vertex) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hasum : (∑ i, a i) = 1)
    (hvF : ∀ i, v i ∉ F i)
    (hA : ∀ i, 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F i, w x))
    (hB : ∀ i, 0 ≤ 2 * ((∑ x ∈ F i, w x) + w (v i)) - (∑ z, w z))
    (hmix : 0 ≤ ∑ i, a i * endpointMargin w (F i) (v i)) : SparseHalf w := by
  obtain ⟨i, _, hi⟩ :=
    exists_positive_weight_nonneg a (fun i => endpointMargin w (F i) (v i)) ha hasum hmix
  exact sparse_half_of_certificate w hw ⟨F i, v i, hvF i, hA i, hB i, hi⟩
end W22Vega13

namespace W22Vega13.GraphMatrixBridge
open W22Vega13
open W22Vega13.QuadraticCertificate
open scoped BigOperators
abbrev indexEquiv : Vertex ≃ Fin 13 := finSumFinEquiv
def coordinates (w : Vertex → ℝ) : Fin 13 → ℝ := fun i => w (indexEquiv.symm i)
def ones : Linear 13 := fun _ => 1
def indicator (F : Finset Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F then 1 else 0
def gap (F : Finset Vertex) : Linear 13 := fun i => 1 - 2 * indicator F i
def neighbors (F : Finset Vertex) (v : Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F ∧ Adj (indexEquiv.symm i) v then 1 else 0
def edges (F : Finset Vertex) : Quadratic 13 :=
  fun i j => if indexEquiv.symm i ∈ F ∧ indexEquiv.symm j ∈ F ∧
    Adj (indexEquiv.symm i) (indexEquiv.symm j) then 1 else 0
def endpoint (F : Finset Vertex) (v : Vertex) : Quadratic 13 :=
  sub (outer ones ones) (scale 25 (add (edges F) (outer (gap F) (neighbors F v))))
theorem eval_reindex (f : Vertex → ℝ) :
    (∑ i : Fin 13, f (indexEquiv.symm i)) = ∑ x, f x :=
  indexEquiv.symm.sum_comp f
theorem eval_ones (w : Vertex → ℝ) :
    evalLinear ones (coordinates w) = ∑ x, w x := by
  simpa only [evalLinear, ones, Int.cast_one, one_mul, coordinates] using eval_reindex w
theorem eval_indicator (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (indicator F) (coordinates w) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then w (indexEquiv.symm i) else 0 := by
      unfold evalLinear indicator coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ = ∑ x : Vertex, if x ∈ F then w x else 0 := eval_reindex (fun x : Vertex => if x ∈ F then w x else 0)
    _ = _ := by simp
theorem eval_gap (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (gap F) (coordinates w) = (∑ x, w x) - 2 * (∑ x ∈ F, w x) := by
  rw [← eval_ones, ← eval_indicator]
  simp only [evalLinear, gap, ones, Int.cast_sub, Int.cast_mul, Int.cast_one,
    Int.cast_ofNat, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem eval_neighbors (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    evalLinear (neighbors F v) (coordinates w) =
    ∑ x ∈ F, if Adj x v then w x else 0 := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then
          (if Adj (indexEquiv.symm i) v then w (indexEquiv.symm i) else 0) else 0 := by
      unfold evalLinear neighbors coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hF : indexEquiv.symm i ∈ F <;> by_cases hA : Adj (indexEquiv.symm i) v <;>
        simp [hF, hA]
    _ = ∑ x : Vertex, if x ∈ F then (if Adj x v then w x else 0) else 0 :=
      eval_reindex (fun x : Vertex => if x ∈ F then (if Adj x v then w x else 0) else 0)
    _ = _ := by simp
theorem eval_edges (w : Vertex → ℝ) (F : Finset Vertex) :
    eval (edges F) (coordinates w) =
      ∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0 := by
  let f : Vertex → Vertex → ℝ := fun x y =>
    if x ∈ F then (if y ∈ F then (if Adj x y then w x * w y else 0) else 0) else 0
  calc
    _ = ∑ i : Fin 13, ∑ j : Fin 13, f (indexEquiv.symm i) (indexEquiv.symm j) := by
      unfold eval edges coordinates
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : indexEquiv.symm i ∈ F <;> by_cases hj : indexEquiv.symm j ∈ F <;>
        by_cases ha : Adj (indexEquiv.symm i) (indexEquiv.symm j) <;> simp [f, hi, hj, ha]
    _ = ∑ i : Fin 13, ∑ y : Vertex, f (indexEquiv.symm i) y :=
      Finset.sum_congr rfl fun i _ => eval_reindex (f (indexEquiv.symm i))
    _ = ∑ x : Vertex, ∑ y : Vertex, f x y := eval_reindex (fun x : Vertex => ∑ y : Vertex, f x y)
    _ = _ := by
      calc
        _ = ∑ x : Vertex, if x ∈ F then
              (∑ y ∈ F, if Adj x y then w x * w y else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ F <;> simp [f, hx]
        _ = _ := by simp
theorem eval_endpoint (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    eval (endpoint F v) (coordinates w) = endpointMargin w F v := by
  rw [endpoint, eval_sub, eval_outer, eval_scale, eval_add, eval_edges, eval_outer,
    eval_ones, eval_gap, eval_neighbors]
  unfold endpointMargin
  push_cast
  ring
end W22Vega13.GraphMatrixBridge

namespace W22Vega13.CanonicalForms
open scoped BigOperators
open QuadraticCertificate
def subtract (a b : Linear 13) : Linear 13 := fun i => a i - b i
def times (d : ℤ) (a : Linear 13) : Linear 13 := fun i => d * a i
theorem eval_subtract (a b : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (subtract a b) x = evalLinear a x - evalLinear b x := by
  simp only [evalLinear, subtract, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_times (d : ℤ) (a : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (times d a) x = (d : ℝ) * evalLinear a x := by
  simp only [evalLinear, times, Int.cast_mul, mul_assoc, Finset.mul_sum]
def massAt (u : Vertex) : Linear 13 := GraphMatrixBridge.indicator {u}
theorem eval_massAt (w : Vertex → ℝ) (u : Vertex) :
    evalLinear (massAt u) (GraphMatrixBridge.coordinates w) = w u := by
  simpa only [massAt, Finset.sum_singleton] using GraphMatrixBridge.eval_indicator w {u}
def pentagon : Finset Vertex := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
theorem pentagon_sum (w : Vertex → ℝ) :
    (∑ z ∈ pentagon, w z) = ∑ i : Fin 5, w (p i) := by
  simp only [pentagon, Finset.sum_map, Function.Embedding.coeFn_mk, p]
def coordinate (i : Fin 13) : Constraint 13 :=
  ⟨massAt (GraphMatrixBridge.indexEquiv.symm i), decide (i = 4)⟩
def independence (k : Fin 21) : Constraint 13 :=
  ⟨subtract (times 2 GraphMatrixBridge.ones) (times 5 (GraphMatrixBridge.indicator (independentSet k))), true⟩
def symmetry (a b : Fin 8) : Constraint 13 := ⟨subtract (massAt (t a)) (massAt (t b)), false⟩
def pentagonHeavy : Constraint 13 :=
  ⟨subtract (times 2 (GraphMatrixBridge.indicator pentagon)) GraphMatrixBridge.ones, true⟩
def semantic (k : Fin 38) : Constraint 13 :=
  if h : k.val < 13 then coordinate ⟨k.val, h⟩
  else if h' : k.val < 34 then independence ⟨k.val - 13, by omega⟩
  else match k.val with
    | 34 => symmetry 0 1
    | 35 => symmetry 0 3
    | 36 => symmetry 3 4
    | _ => pentagonHeavy
theorem coordinate_holds (w : Vertex → ℝ) (hw : Admissible w) (i : Fin 13) :
    Holds (coordinate i) (GraphMatrixBridge.coordinates w) := by
  by_cases hi : i = 4
  · subst i
    have hv : GraphMatrixBridge.indexEquiv.symm (4 : Fin 13) = p 4 := by decide
    simpa only [Holds, coordinate, decide_true, if_true, eval_massAt, hv] using hw.p4_pos
  · simpa only [Holds, coordinate, decide_eq_false hi, Bool.false_eq_true, if_false,
      eval_massAt] using hw.nonneg (GraphMatrixBridge.indexEquiv.symm i)
theorem independence_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 21) :
    Holds (independence k) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, independence, if_true, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_ones, GraphMatrixBridge.eval_indicator] using
    independent_form_pos w hw.mass hw.independent k
theorem symmetry_holds (w : Vertex → ℝ) (a b : Fin 8) (hab : w (t b) ≤ w (t a)) :
    Holds (symmetry a b) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, symmetry, Bool.false_eq_true, if_false, eval_subtract, eval_massAt] using
    (sub_nonneg.mpr hab)
theorem pentagonHeavy_holds (w : Vertex → ℝ) (hw : Admissible w) :
    Holds pentagonHeavy (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, pentagonHeavy, if_true, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_indicator, GraphMatrixBridge.eval_ones, pentagon_sum] using
    pentagon_form_pos w hw.mass hw.pentagon
theorem semantic_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (semantic k) (GraphMatrixBridge.coordinates w) := by
  unfold semantic
  split_ifs with h h'
  · exact coordinate_holds w hw _
  · exact independence_holds w hw _
  · have ht : k.val = 34 ∨ k.val = 35 ∨ k.val = 36 ∨ k.val = 37 := by omega
    rcases ht with ha | hb | hc | hd
    · simpa only [ha] using symmetry_holds w 0 1 hw.sym10
    · simpa only [hb] using symmetry_holds w 0 3 hw.sym30
    · simpa only [hc] using symmetry_holds w 3 4 hw.sym43
    · simpa only [hd] using pentagonHeavy_holds w hw
def literalForms : Fin 38 → Linear 13 :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![2, 2, -3, -3, 2, -3, 2, 2, -3, 2, 2, 2, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, -3, 2, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, 2, 2, -3, 2],
    ![2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2],
    ![2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3, 2],
    ![2, -3, -3, 2, 2, 2, 2, 2, 2, 2, -3, -3, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, 2, -3, -3, 2],
    ![2, 2, -3, -3, 2, 2, 2, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, 2, 2, 2, -3, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, 2, 2, 2, 2, -3],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, 2, 2, -3],
    ![2, 2, -3, -3, 2, -3, 2, -3, 2, 2, 2, 2, -3],
    ![-3, 2, 2, 2, -3, 2, 2, 2, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1]]
def strictFlag (k : Fin 38) : Bool := decide (k = 4 ∨ (13 ≤ k.val ∧ k.val < 34) ∨ k = 37)
def raw (k : Fin 38) : Constraint 13 := ⟨literalForms k, strictFlag k⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem literal_coefficients (k : Fin 38) (i : Fin 13) :
    (raw k).form i = (semantic k).form i := by
  revert k i
  decide +kernel
theorem literal_strictness (k : Fin 38) : (raw k).strict = (semantic k).strict := by
  revert k
  decide +kernel
theorem raw_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (raw k) (GraphMatrixBridge.coordinates w) := by
  unfold Holds
  rw [literal_strictness, show (raw k).form = (semantic k).form from funext (literal_coefficients k)]
  exact semantic_holds w hw k
def baseContext : Context 13 := (List.finRange 38).map raw
theorem base_valid (w : Vertex → ℝ) (hw : Admissible w) :
    Valid baseContext (GraphMatrixBridge.coordinates w) := by
  intro c hc
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
  exact raw_holds w hw k
end W22Vega13.CanonicalForms

namespace W22Vega13
open scoped BigOperators
def crownI (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {p 0, p 1}
  | 1 => {p 1, p 2}
  | 2 => {p 2, p 3}
  | 3 => {p 3, p 4}
  | _ => {p 4, p 0}
def crownA (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 2, t 4, t 7}
  | 1 => {t 2, t 7}
  | 2 => {t 0, t 2, t 7}
  | 3 => {t 0, t 7}
  | _ => {t 4, t 7}
def crownB (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 1, t 5, t 6}
  | 1 => {t 5, t 6}
  | 2 => {t 3, t 5, t 6}
  | 3 => {t 3, t 6}
  | _ => {t 1, t 6}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem crown_properties (k : Fin 5) :
    Disjoint (crownI k) (crownA k) ∧
    Disjoint (crownI k) (crownB k) ∧
    Disjoint (crownA k) (crownB k) ∧
    (∀ x ∈ crownI k, ∀ y ∈ crownI k ∪ crownA k ∪ crownB k, ¬ Adj x y) ∧
    (∀ x ∈ crownA k, ∀ y ∈ crownA k, ¬ Adj x y) ∧
    (∀ x ∈ crownB k, ∀ y ∈ crownB k, ¬ Adj x y) := by
  have sep : ∀ (j : Fin 5) (x : Vertex),
      ¬ (x ∈ crownI j ∧ x ∈ crownA j) ∧
      ¬ (x ∈ crownI j ∧ x ∈ crownB j) ∧
      ¬ (x ∈ crownA j ∧ x ∈ crownB j) := by decide +kernel
  have edge : ∀ (j : Fin 5) (x y : Vertex),
      ¬ (x ∈ crownI j ∧ y ∈ crownI j ∪ crownA j ∪ crownB j ∧ Adj x y) ∧
      ¬ (x ∈ crownA j ∧ y ∈ crownA j ∧ Adj x y) ∧
      ¬ (x ∈ crownB j ∧ y ∈ crownB j ∧ Adj x y) := by decide +kernel
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro x hx hy
    exact (sep k x).1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.2 ⟨hx, hy⟩
  · intro x hx y hy ha
    exact (edge k x y).1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.2 ⟨hx, hy, ha⟩
theorem crown_core_mass_lt (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w) :
    (∑ x ∈ crownI k, w x) < 2 / 5 := by
  apply ha.independent
  intro x hx y hy
  exact (crown_properties k).2.2.2.1 x hx y
    (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
theorem sparse_half_from_crown_mass (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w)
    (hcover : 1 / 2 ≤ (∑ x ∈ crownI k, w x) +
      (∑ x ∈ crownA k, w x) + (∑ x ∈ crownB k, w x))
    (hlarge : 109 / 500 ≤ ∑ x ∈ crownI k, w x) : SparseHalf w := by
  obtain ⟨hIA, hIB, hAB, hI, hA, hB⟩ := crown_properties k
  have hcore : (∑ x ∈ crownI k, w x) ≤ 1 / 2 := by
    have hi := crown_core_mass_lt k w ha
    linarith
  apply scaled_crown_sparse_half Adj adj_symm w ha.nonneg (crownI k) (crownA k)
    (crownB k) hIA hIB hAB hI hA hB hcore hcover
  nlinarith [mul_nonneg (show 0 ≤ (∑ x ∈ crownI k, w x) - 109 / 500 by linarith)
    (show 0 ≤ 1 / 2 - ∑ x ∈ crownI k, w x by linarith)]
end W22Vega13

namespace W22Vega13.ThresholdPartition
def Cell {I : Type*} (L T : ℝ) (u v : I → ℝ) (b : I → Bool) : Prop :=
  ∀ i, if b i then L ≤ u i ∧ v i ≤ T else u i ≤ L
theorem cover {I : Type*} (L T : ℝ) (u v : I → ℝ) (P : Prop)
    (positive : ∀ i, L ≤ u i → T ≤ v i → P)
    (residual : ∀ b : I → Bool, Cell L T u v b → P) : P := by
  classical
  by_cases h : ∃ i, L ≤ u i ∧ T ≤ v i
  · obtain ⟨i, hi, hj⟩ := h
    exact positive i hi hj
  · let b : I → Bool := fun i => decide (L ≤ u i)
    apply residual b
    intro i
    by_cases hi : L ≤ u i
    · simp only [b, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun hj => h ⟨i, hi, hj⟩))⟩
    · simp only [b, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
theorem forget {I : Type*} {L T : ℝ} {u v : I → ℝ} {b : I → Bool}
    (h : Cell L T u v b) (i : I) : if b i then v i ≤ T else u i ≤ L := by
  have hi := h i
  cases hb : b i <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hi ⊢
  · exact hi
  · exact hi.2
end W22Vega13.ThresholdPartition

namespace W22Vega13
open scoped BigOperators
def cellTemplate (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 2
  | _ => 3
noncomputable def pairMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  ∑ x ∈ crownI (cellTemplate i), w x
noncomputable def availableMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  pairMass w i + (∑ x ∈ crownA (cellTemplate i), w x) +
    (∑ x ∈ crownB (cellTemplate i), w x)
def InComplementCell (bits : Fin 5 → Bool) (w : Vertex → ℝ) : Prop :=
  ∀ i, if bits i then availableMass w i ≤ 1 / 2 else pairMass w i ≤ 11 / 50
theorem h2_of_all_complement_cells
    (solve : ∀ (bits : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InComplementCell bits w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1_H1_R1.H2 := by
  apply h2_of_sparse_half
  intro w hw
  classical
  by_cases hg : ∃ i : Fin 5, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hl, hc⟩ := hg
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109 / 500 ≤ pairMass w i
    linarith only [hl]
  · let bits : Fin 5 → Bool := fun i => decide (11 / 50 ≤ pairMass w i)
    apply solve bits w hw
    intro i
    by_cases hl : 11 / 50 ≤ pairMass w i
    · simp only [bits, decide_eq_true hl, if_true]
      exact le_of_lt (lt_of_not_ge fun hc => hg ⟨i, hl, hc⟩)
    · simp only [bits, decide_eq_false hl, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hl)
end W22Vega13

namespace W22Vega13
abbrev InStrongCell (bs : Fin 5 → Bool) (w : Vertex → ℝ) :=
  ThresholdPartition.Cell (11/50) (1/2) (pairMass w) (availableMass w) bs
theorem strongCell_broad {bs : Fin 5 → Bool} {w : Vertex → ℝ}
    (h : InStrongCell bs w) : InComplementCell bs w := ThresholdPartition.forget h
theorem h2_of_all_strong_cells
    (solve : ∀ (bs : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InStrongCell bs w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1_H1_R1.H2 := by
  apply h2_of_sparse_half
  intro w hw
  apply ThresholdPartition.cover (11/50) (1/2) (pairMass w) (availableMass w) (SparseHalf w)
  · intro i hl hc
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109/500 ≤ pairMass w i
    linarith only [hl]
  · exact fun bs h => solve bs w hw h
end W22Vega13

namespace W22Vega13.OuterForms
open scoped BigOperators
open QuadraticCertificate GraphMatrixBridge
def plus (L M : Linear 13) : Linear 13 := fun z => L z + M z
def scaledDiff (a b : ℤ) (L M : Linear 13) : Linear 13 := fun z => a * L z - b * M z
theorem eval_plus (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (plus L M) x = evalLinear L x + evalLinear M x := by
  simp only [evalLinear, plus, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_scaledDiff (a b : ℤ) (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (scaledDiff a b L M) x = (a : ℝ) * evalLinear L x - (b : ℝ) * evalLinear M x := by
  simp only [evalLinear, scaledDiff, Int.cast_sub, Int.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
def pair (i : Fin 5) := indicator (crownI (cellTemplate i))
def available (i : Fin 5) :=
  plus (plus (pair i) (indicator (crownA (cellTemplate i)))) (indicator (crownB (cellTemplate i)))
theorem pair_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (pair i) (coordinates w) = pairMass w i := eval_indicator w _
theorem available_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (available i) (coordinates w) = availableMass w i := by
  simp only [available, eval_plus, pair_value, eval_indicator, availableMass]
def bits (cell : ℕ) (i : Fin 5) : Bool := cell.testBit (4 - i.val)
def region (b : Bool) (i : Fin 5) : Linear 13 :=
  if b then scaledDiff 1 2 ones (available i) else scaledDiff 11 50 ones (pair i)
theorem region_value_nonneg (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InComplementCell sel w) (i : Fin 5) :
    0 ≤ evalLinear (region (sel i) i) (coordinates w) := by
  have hi := hh i
  cases hb : sel i with
  | false =>
    simp only [hb, Bool.false_eq_true, if_false] at hi
    simp only [region, Bool.false_eq_true, if_false, eval_scaledDiff, eval_ones, hw.mass,
      pair_value, Int.cast_ofNat, mul_one]
    linarith only [hi]
  | true =>
    simp only [hb, if_true] at hi
    simp only [region, if_true, eval_scaledDiff, eval_ones, hw.mass, available_value,
      Int.cast_one, Int.cast_ofNat, mul_one]
    linarith only [hi]
end W22Vega13.OuterForms

namespace W22Vega13.OuterForms
open GraphMatrixBridge QuadraticCertificate
def lowerThreshold (i : Fin 5) := scaledDiff 50 11 (pair i) ones
theorem threshold_value (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InStrongCell sel w) (i : Fin 5) (hi : sel i = true) :
    0 ≤ evalLinear (lowerThreshold i) (coordinates w) := by
  have hu := hh i
  simp only [hi, if_true] at hu
  simp only [lowerThreshold, eval_scaledDiff, pair_value, eval_ones, hw.mass,
    Int.cast_ofNat, mul_one]
  linarith only [hu.1]
end W22Vega13.OuterForms

namespace W22Vega13.AffineWireTree
open scoped BigOperators
open QuadraticCertificate AffineClosure
abbrev Bytes := List ℕ
abbrev Handler := Context 13 → Bytes → Option Bytes
def Solves {n : ℕ} (ctx : Context n) (goal : (Fin n → ℝ) → Prop) : Prop :=
  ∀ x, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → Valid ctx x → goal x
theorem combine {n : ℕ} (ctx : Context n) (l : Linear n) (goal : (Fin n → ℝ) → Prop)
    (yes : Solves (positive ctx l) goal) (no : Solves (negative ctx l) goal) : Solves ctx goal := by
  intro x hx hs hc
  rcases wireSplit ctx l x hc with hy | hn
  · exact yes x hx hs hy
  · exact no x hx hs hn
inductive Head (ctx : Context 13) where
  | split (l : Linear 13)
  | leaf
  | closed (kind : Kind) (c : AffineCapacity.Implication (withTotal ctx).length)
def readHead (ctx : Context 13) : AffineCodec.Reader (Head ctx) := do
  match ← AffineCodec.readU with
  | 0 => return .split (← AffineCodec.readVector)
  | 1 => return .leaf
  | 2 =>
      let (kind, c) ← readClosure ctx
      return .closed kind c
  | _ => AffineCodec.reject
def walk (leaf : Handler) : ℕ → Context 13 → Bytes → Option Bytes
  | 0, _, _ => none
  | depth + 1, ctx, bytes =>
      match readHead ctx bytes with
      | none => none
      | some (.leaf, rest) => leaf ctx rest
      | some (.closed kind c, rest) => if AffineClosure.check ctx kind c then some rest else none
      | some (.split l, rest) =>
          (walk leaf depth (positive ctx l) rest).bind (walk leaf depth (negative ctx l))
theorem walk_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal) :
    ∀ depth ctx bytes rest, walk leaf depth ctx bytes = some rest → Solves ctx goal := by
  intro depth
  induction depth with
  | zero =>
    intro ctx bytes rest hrun
    change none = some rest at hrun
    cases hrun
  | succ depth ih =>
    intro ctx bytes rest hrun
    cases hh : readHead ctx bytes with
    | none => simp [walk, hh] at hrun
    | some result =>
      obtain ⟨head, input⟩ := result
      cases head with
      | leaf => exact leafSound ctx input rest (by simpa only [walk, hh] using hrun)
      | closed kind c =>
        by_cases hc : AffineClosure.check ctx kind c = true
        · intro x hx hs hctx
          exact False.elim (AffineClosure.checkClosure_sound ctx kind c x hx hs hctx hc)
        · simp only [walk, hh, if_neg hc] at hrun
          cases hrun
      | split l =>
        cases hy : walk leaf depth (positive ctx l) input with
        | none => simp [walk, hh, hy] at hrun
        | some middle =>
          have hn : walk leaf depth (negative ctx l) middle = some rest := by
            simpa only [walk, hh, hy, Option.bind_some] using hrun
          exact combine ctx l goal (ih _ _ _ hy) (ih _ _ _ hn)
def checkBody (leaf : Handler) (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  decide (walk leaf depth ctx bytes = some [])
theorem checkBody_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) (h : checkBody leaf depth ctx bytes = true) :
    Solves ctx goal := walk_sound leaf goal leafSound depth ctx bytes [] (of_decide_eq_true h)
inductive Version where
  | v1
  | v2
def versionByte : Version → ℕ
  | .v1 => 49
  | .v2 => 50
def bodyFor (v : Version) (cell : Fin 32) : Bytes → Option Bytes
  | 79 :: 77 :: 65 :: 97 :: 102 :: ver :: xs =>
      if ver = versionByte v then do
        let (c, bytes) ← AffineCodec.readU xs
        if c = cell.val then some bytes else none
      else none
  | _ => none
def checkPacket (leaf : Handler) (v : Version) (cell : Fin 32)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  match bodyFor v cell bytes with
  | none => false
  | some body => checkBody leaf depth ctx body
theorem checkPacket_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (v : Version) (cell : Fin 32) (depth : ℕ) (ctx : Context 13) (bytes : Bytes)
    (h : checkPacket leaf v cell depth ctx bytes = true) : Solves ctx goal := by
  cases hh : bodyFor v cell bytes with
  | none => simp [checkPacket, hh] at h
  | some body =>
    exact checkBody_sound leaf goal leafSound depth ctx body (by simpa only [checkPacket, hh] using h)
def fixtureLeaf : Handler := fun _ bytes =>
  match bytes with
  | 7 :: rest => some rest
  | _ => none
def fixturePacket : Bytes := [79,77,65,97,102,49,17,0,1,2,1,7,1,7]
example : checkPacket fixtureLeaf .v1 17 2 [] fixturePacket = true := by decide
example : checkPacket fixtureLeaf .v1 17 1 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v2 17 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 18 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 17 2 [] (fixturePacket ++ [0]) = false := by decide
example : checkBody fixtureLeaf 2 [] [0,1,2,1,7] = false := by decide
example : checkBody fixtureLeaf 2 [] [3] = false := by decide
end W22Vega13.AffineWireTree

namespace W22Vega13.CanonicalCaseTable
open scoped BigOperators
open QuadraticCertificate
set_option maxRecDepth 100000 in
theorem base_agrees : ∀ i j, FlatCases.base i j = CanonicalForms.literalForms i j := by decide +kernel
theorem strict_agrees : ∀ i, FlatCases.strict i = CanonicalForms.strictFlag i := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
theorem region_agrees : ∀ b i j, FlatCases.region b i j = OuterForms.region b i j := by decide +kernel
set_option maxRecDepth 100000 in
theorem lower_agrees : ∀ i j, negLinear (FlatCases.low i) j = OuterForms.lowerThreshold i j := by decide +kernel
theorem valid (cell : ℕ) (strong : Bool) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits cell) w) :
    Valid (FlatCases.roots cell strong) (FlatVega.weights w) := by
  intro c hc0
  rw [FlatCases.roots, List.mem_append] at hc0
  rcases hc0 with hbase | hextra
  · rcases List.mem_append.mp hbase with hb | hr
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      have hrow : (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) = CanonicalForms.raw i := by
        change Constraint.mk (FlatCases.base i) (FlatCases.strict i) =
          Constraint.mk (CanonicalForms.literalForms i) (CanonicalForms.strictFlag i)
        rw [strict_agrees i, show FlatCases.base i = CanonicalForms.literalForms i
          from funext (base_agrees i)]
      change Holds (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) (FlatVega.weights w)
      rw [hrow]
      exact CanonicalForms.raw_holds w hw i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      change 0 ≤ evalLinear (FlatCases.region (FlatCases.bit cell i) i) _
      rw [show FlatCases.region (FlatCases.bit cell i) i = OuterForms.region (OuterForms.bits cell i) i
        from funext (region_agrees _ i)]
      exact OuterForms.region_value_nonneg w hw _ (strongCell_broad hc) i
  · cases strong with
    | false => simp at hextra
    | true =>
      simp only [if_true] at hextra
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hextra
      change 0 ≤ evalLinear (negLinear (FlatCases.low i)) _
      rw [show negLinear (FlatCases.low i) = OuterForms.lowerThreshold i from funext (lower_agrees i)]
      exact OuterForms.threshold_value w hw _ hc i (List.mem_filter.mp hi).2
theorem transfer (cell : ℕ) (strong : Bool)
    (cert : AffineWireTree.Solves (FlatCases.roots cell strong) FlatCases.goal)
    (w : Vertex → ℝ) (hw : Admissible w) (hc : InStrongCell (OuterForms.bits cell) w) : SparseHalf w := by
  apply FlatVega.sparse_half_of_flat
  exact cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (valid cell strong w hw hc)
noncomputable def chosen (w : Vertex → ℝ) (i : Fin 5) : Bool :=
  decide (11 / 50 ≤ pairMass w i)
theorem chosen_case (w : Vertex → ℝ) (hw : Admissible w)
    (use : InStrongCell (chosen w) w → SparseHalf w) : SparseHalf w := by
  by_cases h : ∃ i, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hp, ha⟩ := h
    apply sparse_half_from_crown_mass (cellTemplate i) w hw ha
    change 109 / 500 ≤ pairMass w i
    linarith only [hp]
  · apply use
    intro i
    by_cases hi : 11 / 50 ≤ pairMass w i
    · simp only [chosen, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun ha => h ⟨i, hi, ha⟩))⟩
    · simp only [chosen, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
end W22Vega13.CanonicalCaseTable

namespace W22Vega13.StrongContext
open QuadraticCertificate GraphMatrixBridge OuterForms
def flags (cell : ℕ) : List (Fin 5) :=
  (List.finRange 5).filter (OuterForms.bits cell)
def rows (cell : ℕ) : List (Linear 13) :=
  ((List.finRange 38).map CanonicalForms.literalForms ++
    (List.finRange 5).map (fun i => region (OuterForms.bits cell i) i)) ++
    (flags cell).map lowerThreshold
def form (cell : ℕ) (k : Fin (rows cell).length) := (rows cell).get k
theorem valid (cell : ℕ) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (OuterForms.bits cell) w) (k : Fin (rows cell).length) :
    0 ≤ evalLinear (form cell k) (coordinates w) := by
  have hm : form cell k ∈ rows cell := List.get_mem _ _
  rw [rows, List.mem_append, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨j, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact (CanonicalForms.raw_holds w hw j).nonneg
  · obtain ⟨i, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact region_value_nonneg w hw (OuterForms.bits cell) (strongCell_broad h) i
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact threshold_value w hw (OuterForms.bits cell) h i (List.mem_filter.mp hi).2
end W22Vega13.StrongContext

namespace W22Vega13
open scoped BigOperators
private def cell19I : Finset Vertex := {p 3, t 0, t 3}
private def cell19A : Finset Vertex := {p 2}
private def cell19B : Finset Vertex := {p 4}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
private theorem cell19_graph :
    Disjoint cell19I cell19A ∧ Disjoint cell19I cell19B ∧ Disjoint cell19A cell19B ∧
    (∀ x ∈ cell19I, ∀ y ∈ cell19I ∪ cell19A ∪ cell19B, ¬ Adj x y) ∧
    (∀ x ∈ cell19A, ∀ y ∈ cell19A, ¬ Adj x y) ∧
    (∀ x ∈ cell19B, ∀ y ∈ cell19B, ¬ Adj x y) := by
  have hi0 : cell19I ⊆ independentSet 0 := by decide
  have hi1 : cell19I ⊆ independentSet 1 := by decide
  have ha0 : cell19A ⊆ independentSet 0 := by decide
  have hb1 : cell19B ⊆ independentSet 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx ha
    have he : x = p 2 := Finset.mem_singleton.mp ha
    exact (by decide : p 2 ∉ cell19I) (he ▸ hx)
  · apply Finset.disjoint_left.mpr
    intro x hx hb
    have he : x = p 4 := Finset.mem_singleton.mp hb
    exact (by decide : p 4 ∉ cell19I) (he ▸ hx)
  · apply Finset.disjoint_left.mpr
    intro x hx hb
    have he : x = p 4 := Finset.mem_singleton.mp hb
    exact (by decide : p 4 ∉ cell19A) (he ▸ hx)
  · intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact independentSet_independent 0 x (hi0 hx) y (hi0 hy)
      · exact independentSet_independent 0 x (hi0 hx) y (ha0 hy)
    · exact independentSet_independent 1 x (hi1 hx) y (hb1 hy)
  · exact fun x hx y hy => independentSet_independent 0 x (ha0 hx) y (ha0 hy)
  · exact fun x hx y hy => independentSet_independent 1 x (hb1 hx) y (hb1 hy)
private theorem cell19_I_sum (w : Vertex → ℝ) :
    (∑ z ∈ cell19I, w z) = w (p 3) + w (t 0) + w (t 3) := by
  unfold cell19I
  rw [Finset.sum_insert (by decide : p 3 ∉ ({t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : t 0 ∉ ({t 3} : Finset Vertex)),
      Finset.sum_singleton]
  ring
private theorem cell19_J_sum (w : Vertex → ℝ) :
    (∑ z ∈ ({p 3, p 4, t 0, t 3} : Finset Vertex), w z) =
      w (p 3) + w (p 4) + w (t 0) + w (t 3) := by
  rw [Finset.sum_insert (by decide : p 3 ∉ ({p 4, t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : p 4 ∉ ({t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : t 0 ∉ ({t 3} : Finset Vertex)),
      Finset.sum_singleton]
  ring
private theorem cell19_cost (u : ℝ) (hl : 11/50 ≤ u) (hu : u ≤ 1/2) : (1/2-u)^2/2 ≤ 1/25 := by
  nlinarith only [mul_nonneg (show 0 ≤ u-11/50 by linarith only [hl])
    (show 0 ≤ 1/2-u by linarith only [hu]), hl, hu]
theorem sparse_half_support316 (w : Vertex → ℝ) (ha : Admissible w)
    (hlarge : 11/50 ≤ w (p 3) + w (t 0) + w (t 3))
    (hcover : 1/2 ≤ w (p 3) + w (t 0) + w (t 3) + w (p 2) + w (p 4)) :
    SparseHalf w := by
  have hi := ha.independent (independentSet 1) (independentSet_independent 1)
  change (∑ x ∈ ({p 3, p 4, t 0, t 3} : Finset Vertex), w x) < 2/5 at hi
  rw [cell19_J_sum] at hi
  have hup : (∑ x ∈ cell19I, w x) ≤ 1/2 := by
    rw [cell19_I_sum]
    linarith only [hi, ha.nonneg (p 4)]
  have hlo : 11/50 ≤ ∑ x ∈ cell19I, w x := by rwa [cell19_I_sum]
  have hc : 1/2 ≤ (∑ x ∈ cell19I, w x) + (∑ x ∈ cell19A, w x) +
      (∑ x ∈ cell19B, w x) := by
    simpa only [cell19_I_sum, cell19A, cell19B, Finset.sum_singleton] using hcover
  obtain ⟨hIA,hIB,hAB,hI,hA,hB⟩ := cell19_graph
  exact scaled_crown_sparse_half Adj adj_symm w ha.nonneg cell19I cell19A cell19B
    hIA hIB hAB hI hA hB hup hc (cell19_cost _ hlo hup)
end W22Vega13

namespace W22Vega13.CrownDispatch
open QuadraticCertificate GraphMatrixBridge OuterForms CanonicalForms
def iso := plus (plus (massAt (p 3)) (massAt (t 0))) (massAt (t 3))
def support := plus (plus iso (massAt (p 2))) (massAt (p 4))
def lower := scaledDiff 50 11 iso ones
def capacity := scaledDiff 2 1 support ones
def row : ℕ → ℕ × List (ℕ × ℕ)
  | 0 => (13,[(30,16),(30,23),(30,28),(500,34),(500,36),(10,39),(7,40),(250,41),(10,43)])
  | 1 => (25,[(50,34),(50,36),(1,38),(25,41),(1,43)])
  | 2 => (13,[(30,18),(30,20),(30,30),(500,34),(500,36),(7,39),(10,40),(250,41),(10,43)])
  | 3 => (2,[(40,16),(10,24),(10,32),(50,34),(50,36),(4,40),(125,41),(2,42),(3,44)])
  | 4 => (25,[(50,34),(50,36),(1,38),(25,41),(1,44)])
  | 5 => (4,[(30,24),(30,32),(25,38),(4,39),(4,40),(7,43)])
  | 6 => (1,[(1,38)])
  | 7 => (11,[(140,16),(20,18),(20,20),(20,30),(225,38),(16,40),(350,41),(7,42),(2,43),(7,45)])
  | _ => (0,[])
def route : Fin 8 → ℕ × ℕ × ℕ := ![(2,0,1),(3,2,1),(10,3,4),(16,5,6),(17,5,6),(18,5,6),(19,5,6),(26,7,6)]
def cell (i : Fin 8) := (route i).1
def witness (i : Fin 8) (r : ℕ) : AffineCapacity.Implication (StrongContext.rows (cell i)).length :=
  ⟨(row r).1,(row r).2.filterMap fun z =>
    if h : z.2 < (StrongContext.rows (cell i)).length then some (z.1,⟨z.2,h⟩) else none⟩
def ok (i : Fin 8) : Bool :=
  AffineCapacity.checkRow (StrongContext.form (cell i)) lower (witness i (route i).2.1) &&
  AffineCapacity.checkRow (StrongContext.form (cell i)) capacity (witness i (route i).2.2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checked (i : Fin 8) : ok i = true := by
  revert i
  decide +kernel
theorem eight (i : Fin 8) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits (cell i)) w) : SparseHalf w := by
  have hpair := Bool.and_eq_true_iff.mp (checked i)
  have hf := StrongContext.valid (cell i) w hw h
  have hx : ∀ j, 0 ≤ coordinates w j := fun j => hw.nonneg (indexEquiv.symm j)
  have hu := AffineCapacity.checkRow_sound (StrongContext.form (cell i)) lower
    (witness i (route i).2.1) (coordinates w) hx hf hpair.1
  have hc := AffineCapacity.checkRow_sound (StrongContext.form (cell i)) capacity
    (witness i (route i).2.2) (coordinates w) hx hf hpair.2
  simp only [lower,capacity,support,iso,eval_scaledDiff,eval_plus,eval_massAt,
    eval_ones,hw.mass,Int.cast_ofNat,Int.cast_one,mul_one] at hu hc
  exact sparse_half_support316 w hw (by linarith only [hu]) (by linarith only [hc])
end W22Vega13.CrownDispatch

namespace W22Vega13.PolicyRadix
open AffineCodec QuadraticCertificate
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => (v % 256) :: bytes k (v / 256)
def invalid (m : ℕ) : Policy m :=
  ⟨0, 0, fun _ _ => 0, fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
def policy {m : ℕ} (forms : Fin m → Linear 13) (len val : ℕ) : Policy m :=
  match readPolicy forms (bytes len val) with
  | some (p, []) => p
  | _ => invalid m
end W22Vega13.PolicyRadix

namespace W22Vega13.AffineEnergy
open scoped BigOperators
open W22Vega13.QuadraticCertificate
open W22Vega13.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
def margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (D : ℕ)
    (A : Quadratic n) : Quadratic n :=
  sub (scale (D^2) (outer (fun _ => 1) (fun _ => 1))) (scale 25 (pullback R A))
theorem eval_margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (D : ℕ) (A : Quadratic n) (x : Fin n → ℝ) :
    eval (margin R D A) x = (D : ℝ)^2 * (∑ j, x j)^2 - 25 * energy R (line A x) := by
  simp only [margin, eval_sub, eval_scale, eval_outer, evalLinear, Int.cast_one, one_mul,
    Nat.cast_ofNat, eval_pullback, sq, Nat.cast_mul]
theorem half_of_integer_margins {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (R : Fin n → Fin n → Prop) [DecidableRel R] (x : Fin n → ℝ) (hs : (∑ j, x j) = 1)
    (A : K → Quadratic n) (D b : K → ℕ) (hD : ∀ k, 0 < D k) (hb : ∀ k, 0 < b k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = (D k : ℤ))
    (hrow : ∀ k i, 0 ≤ line (A k) x i ∧ line (A k) x i ≤ (D k : ℝ) * x i)
    (hcert : 0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  apply half_of_mixture R x hs A (fun k => (D k : ℤ)) (fun k => (b k : ℝ) * (D k : ℝ)^2)
  · intro k
    exact_mod_cast hD k
  · intro k
    exact mul_pos (Nat.cast_pos.mpr (hb k)) (sq_pos_of_pos (Nat.cast_pos.mpr (hD k)))
  · exact hcol
  · simpa only [Int.cast_natCast] using hrow
  · convert hcert using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_margin, Int.cast_natCast]
    have hd : (D k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hD k))
    field_simp [hd]
end W22Vega13.AffineEnergy

namespace W22Vega13.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 13) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 13) : ℤ := ∑ i, |l i|
def matNorm (A : Quadratic 13) : ℤ := ∑ i, linNorm (A i)
theorem norm_nonneg (l : Linear 13) : 0 ≤ linNorm l :=
  Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 13) (i : Fin 13) : |l i| ≤ linNorm l :=
  Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 13) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 13} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Quadratic 13) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
def marginBound (D : ℕ) (A : Quadratic 13) : ℤ := ((D^2 : ℕ) : ℤ) + 25*(matNorm A)^2
theorem cap_margin (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Quadratic 13) :
    Cap (margin R D A) (marginBound D A) := by
  have ho : Cap (outer (fun _ => 1) (fun _ => 1)) 1 := by
    intro i j
    change |(1:ℤ)*1| ≤ 1
    decide
  simpa only [margin, marginBound, Nat.cast_ofNat, mul_one] using
    cap_sub (cap_scale (D^2) ho) (cap_scale 25 (cap_pull R A))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Quadratic 13) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end W22Vega13.AffineCoeffBound

namespace W22Vega13.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 13
abbrev L := QuadraticCertificate.Linear 13
def mark : Fin 13 → ℕ := ![0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106]
theorem mark_le (i : Fin 13) : mark i ≤ 106 := by revert i; decide
def slot (i j : Fin 13) : Fin 213 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem marks_sidon : ∀ i j a b : Fin 13,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 13) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 213) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := ∑ i, l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 13) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 13) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp [slot_eq_iff]
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, hb, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 13) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end W22Vega13.SidonPacking

namespace W22Vega13.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  ∑ i, ∑ j, if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
def marginVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) : ℤ :=
  (D : ℤ)^2 * (linearValue base (fun _ => 1))^2 - 25 * policyVal base R A
theorem mv_margin (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) :
    matrixValue base (margin R D A) = marginVal base R D A := by
  simp only [margin, marginVal, mv_sub, mv_scale, mv_pull, matrixValue_outer, sq,
    Nat.cast_mul, Nat.cast_ofNat]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end W22Vega13.AffinePackedValue

namespace W22Vega13.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end W22Vega13.PackedGuardMask

namespace W22Vega13.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
def check {n : ℕ} (bits : ℕ) (bound : ℤ) (lhs rhs : List (ℕ × PackedRadix.Entry n)) : Bool :=
  decide (0 ≤ bound ∧
    bound * ((PackedRadix.totalWeight lhs : ℤ) + (PackedRadix.totalWeight rhs : ℤ)) < guard bits) &&
    PackedGuardMask.check bits n (PackedRadix.pack (base bits) (fun _ : Fin n => guard bits) +
      PackedRadix.sumPacked (PackedRadix.entriesValue lhs) - PackedRadix.sumPacked (PackedRadix.entriesValue rhs))
theorem implies_digit_check {n : ℕ} (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedRadix.Entry n)) (hc : check bits bound lhs rhs = true) :
    PackedRadix.checkPacked (base bits) (guard bits) bound lhs rhs = true := by
  obtain ⟨hb', hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hmass⟩ := of_decide_eq_true hb'
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    refine ⟨hb, hmass, ?_⟩
    simp only [guard, base, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · exact PackedGuardMask.check_sound bits n _ hm
def checkMatrix (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry)) : Bool :=
  check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs)
theorem checkMatrix_sound (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : checkMatrix bits bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices lhs)) x :=
  PackedMatrix.check_sound (base bits) (guard bits) bound lhs rhs hl hr x hx
    (implies_digit_check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs) hc)
end W22Vega13.FastPacked

namespace W22Vega13.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 213) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 13), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 13) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 213 (maskedValue bits q) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 213 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 213 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end W22Vega13.SidonResidual

namespace W22Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
def lhs {K : Type*} [Fintype K] (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) : Quadratic 13 :=
  sumMatrices Finset.univ fun k => scale (b k) (margin R (D k) (A k))
def bound {K : Type*} [Fintype K] {m : ℕ}
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityBound : ℤ) : ℤ :=
  (∑ k, (b k : ℤ) * marginBound (D k) (A k)) + genBound forms pt st d densityBound
def masked {K : Type*} [Fintype K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) +
    ((∑ k, (b k : ℤ) * marginVal (FastPacked.base bits) R (D k) (A k)) -
      genVal (FastPacked.base bits) forms pt st d densityValue)
theorem sound {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (lo hi : K → Fin 13 → Implication m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hb : ∀ k, 0 < b k) (hc : ∀ k, checkPolicy forms (D k) (A k) (lo k) (hi k) = true)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hS : (∑ j, x j) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  have capacity (k : K) := checkPolicy_sound forms (D k) (A k) (lo k) (hi k) x hx hf (hc k)
  apply half_of_integer_margins R x hS A D b (fun k => (capacity k).1) hb
    (fun k => (capacity k).2.1) (fun k => (capacity k).2.2)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W22Vega13.PackedAffineProgram

namespace W22Vega13.CompactAffineLeaf
open scoped BigOperators
open AffineCodec QuadraticCertificate
def mulProd {m : ℕ} (sc : ℕ) (ts : List (ProductTerm m)) : List (ProductTerm m) :=
  ts.map fun t => (sc * t.1, t.2)
def mulSq (sc : ℕ) (ts : List (SquareTerm 13)) : List (SquareTerm 13) :=
  ts.map fun t => (sc * t.1, t.2)
def mix {m : ℕ} (sc : ℕ) (p : Policy m) : ℕ :=
  p.weight * (sc / p.denominator ^ 2)
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m) :=
  decide (∀ i, checkDecoded f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).denominator) (fun i => mix sc (p i))
    (fun i => (p i).matrix) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).denominator) (fun i => mix sc (p i)) (fun i => (p i).matrix)
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  apply PackedAffineProgram.sound bits R (fun i => (p i).denominator)
    (fun i => mix sc (p i)) (fun i => (p i).matrix) f
    (fun i => (p i).lower) (fun i => (p i).upper)
    (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact hp
  · intro i
    exact (Bool.and_eq_true_iff.mp (of_decide_eq_true hc i)).2
  · exact of_decide_eq_true hg
  · exact hm
  · exact hs
  · exact hx
  · exact hf
  · simp [eval]
end W22Vega13.CompactAffineLeaf

namespace W22Vega13.CachedRows
open scoped BigOperators
open QuadraticCertificate AffineCapacity AffineCodec
inductive Row where
  | diag (z : ℕ)
  | raw (bits value len cert : ℕ)
structure Data where
  D : ℕ
  a : ℕ
  tags : ℕ
  extras : List Row
def atRow (p : Data) (i : Fin 13) : Row :=
  let tag := (p.tags >>> (4*i.val)) % 16
  if tag = 0 then .diag 0 else if tag = 1 then .diag p.D
  else p.extras.getD (tag-2) (.diag 0)
def digit (bits value : ℕ) (j : Fin 13) : ℤ :=
  (((value >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ) - ((2^(bits-1):ℕ):ℤ)
def row (i : Fin 13) : Row → Linear 13
  | .diag z => basis z i
  | .raw bits value _ _ => digit bits value
def matrix (p : Data) : Quadratic 13 := fun i => row i (atRow p i)
def pairReader (m : ℕ) : Reader (Implication m × Implication m) := do
  let l ← readImplication m
  let u ← readImplication m
  return (l,u)
def bounds (m len v : ℕ) : Option (Implication m × Implication m) :=
  match pairReader m (PolicyRadix.bytes len v) with
  | some (p,[]) => some p
  | _ => none
def checkOne {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Row → Bool
  | .diag z => decide (z ≤ D)
  | .raw bits value len cert =>
    match bounds m len cert with
    | none => false
    | some (lo,hi) => checkRow f (digit bits value) lo &&
      checkRow f (fun j => basis D i j - digit bits value j) hi
theorem checkOne_sound {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) (r : Row)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : checkOne f D i r = true) :
    0 ≤ evalLinear (row i r) x ∧ evalLinear (row i r) x ≤ (D : ℝ)*x i := by
  cases r with
  | diag z =>
    simp only [row, eval_basis]
    have hz : z ≤ D := of_decide_eq_true hc
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hx _),
      mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (hx _)⟩
  | raw bits v len cert =>
    cases hb : bounds m len cert with
    | none => simp [checkOne,hb] at hc
    | some p =>
      rcases p with ⟨lo,hi⟩
      simp only [checkOne,hb,Bool.and_eq_true] at hc
      have hl := checkRow_sound f (digit bits v) lo x hx hf hc.1
      have hu := checkRow_sound f (upperRow (fun _ => digit bits v) D i) hi x hx hf hc.2
      rw [eval_upperRow] at hu
      exact ⟨hl, sub_nonneg.mp hu⟩
def check {m : ℕ} (f : Fin m → Linear 13) (p : Data) : Bool :=
  decide (0 < p.D) && (decide (∀ i, checkOne f p.D i (atRow p i) = true) &&
    decide (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)))
theorem sound {m : ℕ} (f : Fin m → Linear 13) (p : Data) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x) (hc : check f p = true) :
    0 < p.D ∧ (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)) ∧
    ∀ i, 0 ≤ AffineSelectors.line (matrix p) x i ∧
      AffineSelectors.line (matrix p) x i ≤ (p.D : ℝ) * x i := by
  obtain ⟨hd,h⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hr,hm⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hd, of_decide_eq_true hm,
    fun i => checkOne_sound f p.D i (atRow p i) x hx hf (of_decide_eq_true hr i)⟩
end W22Vega13.CachedRows

namespace W22Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
theorem energy_only {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W22Vega13.PackedAffineProgram

namespace W22Vega13.CachedLeaf
open scoped BigOperators
open QuadraticCertificate CachedRows
open CompactAffineLeaf (mulProd mulSq)
def mix (sc : ℕ) (p : CachedRows.Data) : ℕ :=
  (p.a * sc) / p.D ^ 2
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data) :=
  decide (∀ i, CachedRows.check f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => matrix (p i))
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  have hr (i) := CachedRows.sound f (p i) x hx hf (of_decide_eq_true hc i)
  apply AffineEnergy.half_of_integer_margins R x hs (fun i => matrix (p i))
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => (hr i).1) hp
    (fun i => (hr i).2.1) (fun i => (hr i).2.2)
  apply PackedAffineProgram.energy_only bits R (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact of_decide_eq_true hg
  · exact hm
  · exact hx
  · exact hf
  · simp [eval]
end W22Vega13.CachedLeaf

namespace W22Vega13.FiveBitIndex
def flag (c : Fin 32) (i : Fin 5) := c.val.testBit (4-i.val)
def code (b : Fin 5 → Bool) : Fin 32 :=
  ⟨(if b 0 then 16 else 0) + (if b 1 then 8 else 0) +
    (if b 2 then 4 else 0) + (if b 3 then 2 else 0) + (if b 4 then 1 else 0), by
    split <;> split <;> split <;> split <;> split <;> decide⟩
set_option maxRecDepth 100000 in
theorem reconstruct : ∀ (b : Fin 5 → Bool) (i : Fin 5), flag (code b) i = b i := by
  have ht : ∀ a b c d e : Bool, ∀ i : Fin 5,
      flag (code ![a,b,c,d,e]) i = ![a,b,c,d,e] i := by decide +kernel
  intro f i
  have he : f = ![f 0,f 1,f 2,f 3,f 4] := by funext j; fin_cases j <;> rfl
  simpa only [← he] using ht (f 0) (f 1) (f 2) (f 3) (f 4) i
set_option maxRecDepth 100000 in
theorem stratum1 : ∀ (c : Fin 32), flag c 0 = true → 16 ≤ c.val := by decide +kernel
set_option maxRecDepth 100000 in
theorem stratum2 : ∀ (c : Fin 32), flag c 0 = false → flag c 1 = false → c.val < 8 := by decide +kernel
set_option maxRecDepth 100000 in
theorem stratum3 : ∀ (c : Fin 32), flag c 0 = false → flag c 1 = true → flag c 2 = false →
    8 ≤ c.val ∧ c.val < 12 := by decide +kernel
set_option maxRecDepth 100000 in
theorem stratum4 : ∀ (c : Fin 32), flag c 0 = false → flag c 1 = true → flag c 2 = true →
    12 ≤ c.val ∧ c.val < 16 := by decide +kernel
end W22Vega13.FiveBitIndex

namespace W22Vega13.C00
open QuadraticCertificate FlatCases
def t0 := roots 0 false
def l0 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l2 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2787 := AffineClosure.positive t2 l2
def t2788 := AffineClosure.negative t2 l2
def l2788 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t2833 := AffineClosure.positive t2788 l2788
def t2834 := AffineClosure.negative t2788 l2788
end W22Vega13.C00

namespace W22Vega13.C00.N3
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t3
local instance : NeZero t3.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨190,0x30acfe,0x110510403200,[.raw 9 0x1087c3e210f87c421f1087c6da1108 35 0x82b0201ed2a0285262d942509b02402aa2101f01d049a1a01f01501f01101f00e4b15,.raw 9 0x1266d36a4cda6d499b526cc36a4d26 25 0x262b021328132704ba25261d261902fc0c01be0901be060511,.raw 9 0x11e7138a3ce27147b411e7138a3d1e 26 0x1e2b0201270f251424142346220a20061d10190a150a120a0c16,.raw 9 0x11376bb627ab76c4ddb1376bb62713 29 0x132b02262a1328262707b6250eec2404ba1d02fc1801be1707b60c1913]⟩,⟨350,0x3d2b49,0x6115041030211,[.raw 9 0x1212a1517b85909535badd6eb4a854 30 0x72a0428042701cd253c232a20281d6e0e02112325642446230e2037180a,.raw 7 0x427af4d6a84f61428509ebd 23 0x1260f251e23081d041a0318060d029804102824011804,.diag 140,.diag 280,.diag 140]⟩,⟨26250,0xa03e5f,0x1760510141132,[.raw 11 0x4e79cf39e73ce79cf39e73ce79ce33466ce7 17 0x152a03a4252a212a1a01c4f0000a152802,.raw 12 0x9ce9ce9ce9ce9ce9ce9ce9ce19a5b49ce9ce5b4 21 0x38291528232715260f852501bfb4010c152a152704,.raw 15 0xd3acf519ea2bf7a90f1a75af0869d7bf822a845537ee6fdc 52 0x48d2b01a8261cdb254bcb2441d02317861849ea0c41d0071025282527378a255de0230cca203be21d02f20e1cb80d10b4060213,.raw 16 0x7ccc84ce84ce98a1c7817ccc84ce7ccc7ccc7ccc7ccc84ce84ce 27 0x37d524039a18045de02414c11d14c11b0e8d1814c11414c112020d,.diag 1050,.diag 1050]⟩,⟨1900,0x1e982f,0x110100651432,[.raw 9 0x16a8341a7138b55aad4d4381c1a96a 41 0x1962b0b2a0b28058a250f1d3c1c1e1b0f180f160f122d0e02f70c21e500031b032a03283224141908,.raw 8 0xa1a1a1a1a1a1a1a10ba1a1a10b 15 0x3293c250621061a0dd6010a032702,.raw 12 0x89676a76a89676a76a89676a89676aed6896896 42 0x1962b02038b2a688d250da42408a4211c862008901d05bc1926fe180dcc150dcc1105bc0f29d20e1d19,.raw 12 0x90062b62b9325f9c847ed789adb6c16c1996996 41 0xe2602c52503c22201a52001aa1d0a1807840c0e072903a925141d01b41901821801960d0e8807020f,.raw 12 0x99568e68e99568e73daa8c388e668e68e995995 38 0x2ac2b03c222232006052a052701962501c82403c22341203c1d01a019321532146412640c18]⟩,⟨5148,0x45e934,0x1010610504132,[.raw 8 0x4040404040404040c0c0c0c0c0 21 0x148e2a148e280385d825289c21289c1a190b402502,.raw 12 0xb00b00b00b00b00b00b00b0f50f50f50f50f50 24 0x1ea2901ea270afc1e0afc140afc130afc0d050d0ed02502,.raw 14 0x1c6f8e45c6f8e45c6f71be39171be391c22dc6f8e46391 44 0x7912c0212a72816cd2702bf2604f3ac251cae1d15be1c15be1b31ec1915be1203b80e12860d01f99c0b1919,.raw 14 0x1ed79d65ed79d65ed77b5e759cbce129629d8a784a6129 40 0x8c12c069825042ac52b632a632764c623038c2011821d118219038c1807de1307de1201c6110517,.raw 14 0x223c9ad223c9ad365888f26b488f1dc4653194c7711dc4 40 0x4bc2c08f8250406da2a06da2808f82703bef0246fdc1d16ac1b16ac1959b01816ac126fdc0b1915]⟩,⟨2183200,0x11a56a,0x8710610504132,[.raw 22 0x2566ca959b2a55b44c05f9b017e6956d12566caaba238de72a4d75a255b447f6601ac134 58 0xbc32c01809e2a0389a62857f5db252acb96241fe0ba2304ce1f06a8a40e04b8c20d1201f18b2a6d83270492f81d04b3f41c08c6ec1804ce120c,.raw 23 0x36ee476ddc8edbb91dc3c67c23dc96ddc8edbb91e1e428e2dc5f72c9e2b22b9e6ed83d60255 62 0x3a8cf2714e3b025069588240aa4820e0815ecc42905ccf12802d0e2270488e9d02501ecf0da2401f08ff82307fdd2202885c61d0ffba41c3ffebc180715,.raw 23 0x3c48b778916ed1589621da4bc48b768ac4b10ed25e245bc43b49c0134afae61621da4c43b49 49 0xff2c92c0ff2c92b18ff2906adea0d080283df2802d590274d81e8250299fa1d0299fa1906adea1214e3b00914e3b00610,.raw 21 0x1000008000040000200001000008000070ee920000100000800004000020000100000 30 0x5b8be222049bd320049bd31e049bd319049bd315049bd3120c30f7a40602,.raw 20 0xbdc12bdc126b840bdc12a09aa6b840bdc12dae7a3a93ebdc126b8406b8403a93e 47 0x41a62a53fa2810b2ea2549f4f8240ad5ee1d048eaa1b0ad5ee18048eaa1401bac80e1253fa2707a4e823048eaa1206,.diag 0x142e36,.diag 0x142e36]⟩,⟨495000,0x12f2ad,0x9800706511432,[.raw 18 0x23e3cbd752f5d4bd752e4a4bd752f5d48b4322d0c8b430057c015f2f5d4 62 0x6ffe02a0294a0942510cbb82403fbe82310cbb82219b0b8150b83f0130eacc8120b83f0100b83f00f07f7d00c06d2f288002f191e8c2849b81b06f00e06,.raw 18 0x9d82276089d82276089d82276089d822760b627ed89fb627ed89fb627e 27 0x26d6276790210382dc1d67901a0382dc190382dc100c05c4fe2502,.raw 19 0x41985492eb7a6560cc2d018dbd32b0661598be85d130ba27c878f90f1f21e3 50 0x8842a3ae42609859d2503d0882301b9d01107a0900b0c07a0902c29bc2a0688af2501b9d01d01b9d01b01b9d0195ce80e0e,.raw 20 0x81ae57c13f927d7cdb4d476dd927d781ae5e8c1d70df370df381ae581ae570df3 56 0x28cf9251380e82404b8e0236bca1201b3a60b0a028cf92c028cf92b07962a0ae12715c8c62301d7941d6bca196bca1823ee150ee6f60914,.diag 0x4c068,.raw 20 0x73ea473ea49220a73ea4ecc3c9220a73ea473ea473ea473ea49220a9220a73ea4 26 0x1c1ae12020f8dcc2401c1ae1d01c1ae1b01c1ae1801c1ae140a,.diag 0x6ea1e,.diag 0x57800]⟩,⟨30492000,0xf26ef,0x110710605432,[.raw 25 0xae93dc5749ee2ba4f715d27b9ac5c9c5749ee4b5e0f25af079fa9ca4fd4e520a55d1052ae89fa9ca4 43 0x10f5d02a028abccc2503fbc8e02201cb83c00e0810f5d028039aa4b42503fbc8e02465c1e01c65c1e0170a,.raw 26 0x1df396361d8dcd87637377ce58daf922b61d8dcddf39636be48af1af4896be48ad876373ec1fb0ef2c5d1 67 0x1afd5f82b1685cf272092d80e06039bbc2804f7bb932501a0ddb82401cde4212092d820019ac5821d01bca5be1941f3941441f3941376838e1041f3940d15ec8c0c18,.raw 26 0x34c5620a13bd0284ef40d31588284ef40a13bd034c5620a13bd017b10c02cea78284ef405ec43017b10c0 54 0x38ee6f02b07a2c5b025041acb902a1acb90266aacc01d3596a0193596a0183596a0153596a0113596a00e0493dec00c0289efa00614,.raw 26 0x1663aa14cc59c533167170d2205375141444ffc5663aa16517c864a410bd9692072ea7f1c020dc64a410b 79 0x66a4982b20e9a828129efd2702f49be0244de9f00d0187ad80070c43d6c02c019dc02817898b27039db82608d9c9c02501a1bff0231f88f01d04ced01c08cec01828f4f01543fdf01202c993a00918,.raw 23 0x1e4190aeb7115d6e20f20c84670483c83215d6e23423645501f8aa7c415d6e20f20c81e0568 62 0x3c942c3c942506fcf8f0222d82fc205999d41e18881c4dc5e4190dacb81701a8b81657d994150dacb8134bed9c121815d42a02b42743d6c0232dd7982008,.raw 26 0x2ca032084813221204c89b3d502ca03209b3d5021204c8b280c80f8bdc083f9d826cf5406d3dba157e908 51 0x7b8f02802f49be02505e8b7c02401dfaaa01d4c91a81802f49be0070c01ba8df02c0ef1e02a0ef1e02748e098184ab8e0120a]⟩,⟨1606500,0x47ea7e,0x8710610504132,[.raw 21 0x12ad4f9e987b76bbf397ef9ae4765a97ebc6de55a9f006fd2acb2965a1e0883faf1b7 66 0xbf8902c0bf8902b1fcf2a018dd6282cb78e2504cd882409b5bc230998c82275c01908b48c0e0bc80d166fe52a04cbc02406cec81d01f6f01903e2981704e3a0120c,.raw 22 0x22a0ea8a83aa2a0ea8a83aa2de0c8a83aa2a0ea8b7832043a46cbc39af1eccdd54200682 58 0x3483270faeff2518ba0e060be9b7290993f9270194d5882515f1f2210192dc1e49ae1c15f1f21a49ae170192dc140192dc1149ae1049ae0d0619,.raw 22 0x17257a5c95e92d20e6de399b78e64b4839b78e66de39b3fc4acff129b78e66de39b3fc4a 37 0x8d3b62c08d3b62b01fb822706f5f80d087690283183b22503bafc1c03bafc1703bafc120a,.raw 19 0x314e2cebd8ec0a18a71675ec09e3d9d7b33af6675eccebd99d7b0278f04f1e 67 0x1dba1b72c0896d72b0acfa32a75852901ecd428019095f42503b6c2ee230685cbc4226a98de1e57da961c019dfeca1915e19e1633e5ec131a1b02da8220029bf41104,.raw 21 0x1547098601fc300fea8e131c68daa384c300ff18f0a584dbaa384d51c261807e0fe11 41 0x7dc12a01a1af281fc297253f84ae240ccdd61d08fe941802e6cc0e0e01a1af270e80fc2303cfc21806,.diag 0xb7214,.diag 0xb7214]⟩,⟨151500,0x11be72,0xa908107615432,[.raw 18 0x1accf6b33daccf6b33ceb736b33daccf3adce30a58c296e8a1ba286f201 42 0x60d72c60d72b0e972a07de2909f82801ded42526d61c26d61726d61257f20014302802c599254dac0e06,.raw 17 0x6c0d36069b034d81a6c0d36069b034d81b93f3c9f9e4fcf27e793f3 38 0x13dd27019de81e01c5a21d01c5a219019de814019de81301c5a210019de80d031102a7f32502,.raw 18 0x2f1dab5622f1dab5622f1dabc76ad588bc76816fe5fef1a56e62471891c 36 0x16952a0c952924fc2609e8d2250baa1d0baa1938d20b0e1ca92c0ee72a0da6280da62708,.raw 18 0x161bb586ee26ff586ed61bb89bfd61bb586eeca79ec61e26ff89bfeca79 26 0xeb7274ef412040fe428099f2704cfe625038ac40a038ac4070a,.raw 19 0x42d0585a0b3d8c61682c2d059ec630b4173e68b320b66416f7b95fd9bb4e5d 49 0x1fafd254592120baa110601c9962c01c9962b06f52a03902906f52701ff260392ac2301bdba2225f22050bc1d76ae1916,.diag 0x1aac2,.diag 0x1aac2,.diag 0x1aac2,.diag 0x18e70]⟩]
def pts : List (ProductTerm t3.length) := [(0x432fdf,6,34),(0x224b824,6,37),(0x3eecc,6,42),(0x590ed9,6,43),(0x5a7a376,7,35),(0x5cdf778,7,44),(0x2ebd5,10,40),(0x9a31c3,11,44),(6442,12,40),(0x14bb348,12,43),(0x7b53d,13,40),(0x5c06e,14,25),(0x1b14ffb,14,35),(0xbeeba4,14,36),(0x342a61b,14,37),(0x1838bc,14,39),(0x1447fb,14,40),(0x58e7c,14,42),(0x195ed2,16,35),(0x122466,17,36),(0x28f4f4,17,43),(0x522af,21,39),(0x669b3,24,32),(0x2c5503e,24,35),(0xaf42a2,24,44),(0xb9d20,25,34),(0x9334ac,25,35),(0x1b71f,25,39),(0x267ff,25,42),(0xb5515,25,44),(0xba210c,27,44),(0x3031c8,29,29),(0x1b977,29,39),(34105,29,40),(0x69366,29,42),(0x1d9251,29,43),(0x148fd8,32,37),(0x99ae8,32,39),(0xd996b,32,40),(0x32c150,32,43),(0x1ef00f,34,39),(0xab41d27,35,36),(0x30aa771,35,37),(0x1672ae,35,40),(0x18fcb7,35,42),(0xb5136,36,42),(0x3c96b60,37,37),(0x2c04b5,37,38),(0x32f6dbd,37,44),(0x2f92c,38,39),(0x60fda,38,43),(981,39,40),(0x1b386,39,42),(20841,40,40),(6684,42,42),(0x2a239ff,43,44),(0x255900,6,11),(0x5b6fe0,12,37),(0x59085a,13,35),(0x18fd82a,15,37),(13148,15,39),(0xc8e86,18,36),(0x44ba3,18,39),(16210,24,39),(0x2b95f,29,32),(0xedc2d,31,37),(0xd82e3,36,37),(0x2d7aee,37,39),(0xaa9ff,37,40)]
def sqs : List (SquareTerm 13) := [(0x1173181,![0,0,0,1,0,0,0,0,-1,0,0,0,0]),(0x4d772,![0,3,-3,1,0,-2,0,3,-4,-2,2,1,3]),(3414,![28,9,-15,9,-26,-17,12,-10,8,7,62,7,-64]),(16375,![14,6,-21,18,-12,23,12,-64,35,18,-10,49,-57]),(0x26a93,![12,7,-1,-5,-10,-6,-1,4,-11,-2,16,8,-6]),(1323,![71,0,11,8,-56,56,-46,256,-141,121,-105,-188,82]),(0x6e8c1,![2,0,1,0,-1,-1,3,1,-4,-4,0,3,4]),(1716,![17,-6,64,-61,-19,25,-10,-15,30,0,-43,5,3]),(48009,![10,-11,11,3,-8,-16,-2,10,7,2,13,1,-9]),(0x5ee28,![1,10,-12,1,-2,-2,2,-9,10,0,10,2,-16]),(5700,![23,56,-64,13,-19,24,38,35,-62,8,-9,-45,19]),(84123,![12,9,9,-16,-10,-6,4,-3,-4,2,1,9,1])]
def scale : ℕ := 0x35f7cf6b9ac96e06aea0d06574c400
def width : ℕ := 164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t3 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C00.N3

namespace W22Vega13.C00.N4
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t4
local instance : NeZero t4.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨16,0xf4cf4,0x5114031020011,[.raw 5 0x13421389a318c6108 39 0x927092603ae2508fe233a21039a1d5a1c081a5a0e03e00d01fa15012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨350,0x98a4db,0x6115041030211,[.raw 9 0x1212a1517b85909535badd6eb4a854 30 0x72a0428042701cd253c232a20281d6e0e02112325642446230e2037180a,.raw 7 0x427af4d6a84f61428509ebd 23 0x1260f251e23081d041a0318060d029804102824011804,.diag 140,.diag 280,.diag 140]⟩,⟨26250,0x93ac66,0x1760510141132,[.raw 11 0x4e79cf39e73ce79cf39e73ce79ce33466ce7 17 0x152a03a4252a212a1a01c4f0000a152802,.raw 12 0x9ce9ce9ce9ce9ce9ce9ce9ce19a5b49ce9ce5b4 21 0x38291528232715260f852501bfb4010c152a152704,.raw 15 0xd3acf519ea2bf7a90f1a75af0869d7bf822a845537ee6fdc 52 0x48d2b01a8261cdb254bcb2441d02317861849ea0c41d0071025282527378a255de0230cca203be21d02f20e1cb80d10b4060213,.raw 16 0x7ccc84ce84ce98a1c7817ccc84ce7ccc7ccc7ccc7ccc84ce84ce 27 0x37d524039a18045de02414c11d14c11b0e8d1814c11414c112020d,.diag 1050,.diag 1050]⟩,⟨50,0x25405d,0x1651014030211,[.raw 6 0x17857375357d75d7534d 24 0x525021b02180215060e0a05250a240a220420021802110c,.raw 4 0x2cc2c2ccccc22 23 0x32250a210c201e1d0a1a1e191e181e0f1e0d0913022002,.diag 30,.diag 30,.raw 6 0x16d20820820820820820 12 0xa0c1e0b04052c052b0a0b06]⟩,⟨90000,0x97057b,0x7160101514302,[.raw 18 0x1a7293dd85a72969ca4f76169ca4f76169ca60b5baec8f06b9c1ae706b9 29 0x1afe42c0b852a0e882807842602dfc8240a03832a02dfc82546a81606,.raw 15 0x561cac395872b0e1ed6ac395870f6b1ed63dad5872b0e561c 33 0x3f42a01afe4252788201fa01b2788181fa0151fa0111fa00f10fa0e12168e0e02,.raw 17 0x18933c499e24cf53a36895c499e24cf1266b8cd960498d04c682b8cd 57 0x6842809ba2703bcdd25419e240814862a37a32902869828019ab72750c92601fcfc1e02e0a21c02e0a21a01fcfc1401fcfc1304dd9e0e1b17,.raw 17 0x10a645cc4554029165116cb4a82e623412cad3a74e34beca5f64da26 54 0x3cc62c502a0cc02501f5da2402cba0230ea620069618229c1203e011125ef62b2da823419e2218f61d1786190a80181bfc15229c1410,.diag 5200,.diag 24300]⟩,⟨120,0x64111c,0x4101001030021,[.raw 8 0xb848b848b8b848b848b8b8c048 30 0x382c020427642502e82401a02308194814081001a00c01c80a01a0070515,.raw 8 0x2d7c847c84847c84f484847c7c 31 0x42c570c0410ff2b1d29742616d42501c82406be1d06e619281803900a3213,.diag 87]⟩,⟨30,0x1ab407,0x310110121100,[.raw 5 0x2f0bc21785e10bde 26 0x12619255a24282302191218020f280c018c0a280705150e2c02,.raw 6 0x3d85f85f7e17e17df861 10 0xe2c0f2b04012c1e0c04]⟩,⟨2,0x28c7de,0x210110101100,[.raw 2 0x3dd775f 8 0x12b02012c020c04]⟩,⟨20250,0x13da03,0x160105411302,[.raw 14 0x267b924667b99ee49199ee67b99ee2a79244e6b39ae491 38 0xc922a02c58f250eaa210bbe1b0eaa1a0bbe130bbe0f0daccc000f1104e828312703ea150507,.raw 15 0x5edb4fa307a6f6da7d1bdb6b6b5e0693954fa3dbaf062e0c5 55 0x17952c02f72b01e8261795252eaa2405ee220bca20019611100a9c2a01ed2801b7cc2506e619338c181ce01604f61512c21445ce0e0513,.raw 15 0x4237582308de11bac11846f6177282c237582308dec2ec237 42 0x16932b2ca62208ee120601f32904b7274f8d253fa4243fa4233fa4222ca6200cd41d38fa192ca6150515,.diag 6920,.diag 7410]⟩,⟨58000,0x2d94bb,0x8710610504132,[.raw 17 0x92d654102a0815041089c496b24b5a11398ab0cffd465a2083d7566 41 0x59a2a04c4282aca2408c2192f8e0e0a01c3286d2701c7ce2560be2460be221be81c08c2180ae41710,.raw 17 0xfd8a7ec53f629fb1503b17ec53f62a076303b181d8bf62bc034fd8a 48 0x2bb0e025895271effb12504e8dc1e08fbb61d08fbb61904e8dc140490901358cc1108fbb6100490900d03bafc032417,.raw 17 0x14d6b9c10ce0869ad77b6aa6b5d8ad6f6d4caa8c152238d48f02b8c9 46 0x3d72701f0d0252aca2208c21d08c21007930e13e20d0e049d2a14b0280edc27788f2524e62013e218228817020f,.raw 15 0x1e04ad515aa0f0256a83c095aa2b5456a8ad515aa0f021e04 21 0x1e2c82216d41e16d41916d41516d4120a16d42002,.raw 16 0xb98c80e880e8b98cb98cb98c80e8b98c1af41af4b98c80e880e8 34 0x1e82906ac2806ac2701e82601cbf42501e2c8242da81d16d4181006ac2a16d41804,.raw 16 0xe6a3fbed195de6a3195d195de6a3195de6a3195d195de6a3e6a3 17 0x1cda32b0201cda32c039ac60c2aca0b06,.diag 5450]⟩,⟨138550,0x6bc929,0x7160101514302,[.raw 17 0x17f8b6043f7c36ff166105bfc5c80264012263b42dedfe2eff177f8b 45 0x1bf822c5fc12b0bd42a11ea2803bdda2502fe8424269a18269a121002ad2a269a16269a15269a0e01bf820a0a,.raw 15 0xc25dbffc79d2c4f1e7b1068686c41a1a1b107620d2c4a1a1 58 0x12e52a0788bf250282cc2401f8fe203da01d46bc1902a3aa1809b01767b81570e81102e9e60e02e0ac0c19cbe402061b4caf2b0a941d01c81406,.raw 18 0x1ac8e6b239ac8e8af992d366b239ac8e6b23ad3def2712008a8022ad3de 38 0x3ae280be82701fed824067fac2c08ba28058c26029f982503a02103a01a32f81603ebe60310,.raw 18 0x27da155946339b9f6863143b27fd432dca60515ab69a5e7603aa3f5d991 57 0x190f62c07882840d32502a1ec2403b5f2233c94200cac12129a1126a406124caf2b07df2a36f12501bf822237c61904ce1805c61552fc1410,.diag 7550,.diag 39100]⟩,⟨30,0x6469af,0x1310110101120,[.raw 5 0x2f0bc21785e10bde 25 0x12719255a242823021912140210280c320a280705150e2c02,.raw 2 0x1dd775f 10 0x12b020c1c0b06012c02]⟩,⟨2593500,0x1d6da0,0x8710615004312,[.raw 22 0x19160848be8122fa088a451d6f5048be8191608773f324b634773f329c908c2bdc3c4f9c 62 0xde6b42b029e982808d9a42524a68c2411b2c8230ce3e40e0c01d7c42a3cffe82512f3c42207a19c1d01ded41805c2c81703e3f41501ded41405c2c81212,.raw 22 0x24895e521d49487529ba7d9ad1de521d4a4895e74c9dad348274c9dbc1a2e92257a4895e 58 0x2082862b09c1982406f7d40e0601e3da2a0285ea2648bdde2503e9882408c4e81d04a2b41904a2b41806f7d41506f7d4111dade80c0881e40616,.raw 22 0x295ddca577726119fb07bc32358898467e95ddcbdd1d234744bdd1d0e7837092c1d45900 67 0x1eefe2902b1d12805a3b22701cae681251684a8241684a82305a3b21f05a3b2160dab840e67f40d021502b080280198f22704efb820029a841d0789bc1802d1d9120c,.diag 0xe34b8,.raw 20 0xbf516bf5162105fbf516bf5162105fbf516bf516bf516bf5162105f2105fbf516 26 0x4f92ee2407f58b1d07f58b1b07f58b1807f58b140a07f58b1202,.raw 22 0x27d352fefe2a55da26a897a55da2957689aa25e957689aa25e95768a55da26a8979aa25e 22 0x1ab0fa2c04f5d82b0415bba22b34e1f40c69c3e80b06,.diag 66500]⟩,⟨44,0x317fbc,0x5101401030021,[.raw 6 0x24334334d0cd0cd34e0c 23 0x142c100c04282b022732256424141914140410640a0511,.raw 7 0x427d09fc184fa16a8509f3e 31 0x22c01240405260191250820321d2a191017101510144a0f080d099c042817,.raw 2 0x2a7aaaa 18 0x11d011b01180114011203a4080a0d012402,.diag 16]⟩]
def pts : List (ProductTerm t4.length) := [(0x3019b2,10,39),(0x19f9369,13,37),(0x2310bf,14,32),(0x1fb0fc5,14,35),(0x1415555,14,36),(0x7958c5,15,37),(0xb1a6d,15,39),(0x1b8daf,15,40),(0x2f2be93,16,37),(0x6fa62,21,39),(0x21f47c,21,43),(0x220c6fc,24,35),(0xb5ac4,24,39),(0x3b9fe,24,40),(0x91e9eb,25,37),(0xacdcf,28,36),(0x1d7e7d7,29,36),(0x109d21,29,40),(0x4b507,29,42),(0xfd3925,29,44),(0x4fad0e1,32,36),(0x39dce64,32,44),(0x11f603aa,34,36),(0xcc8a6,34,39),(0x2c3f5bb,35,37),(0x743e97e,35,43),(0xb4e9d7b,36,37),(0x5dceb8,36,38),(0x81a258,36,39),(0x37f792,36,40),(0x80cfc9,36,42),(0xaaed8be,36,43),(0x56abe08,37,37),(0x12f04b,37,40),(94603,38,39),(5865,38,40),(0x3739b6,38,43),(0x195c1,39,42),(0x2e9de4,39,43),(13271,40,40),(0x208f4,40,41),(0x1ef8b9,40,43),(0x329aef,43,43),(0x273c8b,7,35),(0x6af2440,11,37),(0x4bf9c3,12,37),(0xe0a40,13,35),(0x289b2,13,42),(0x168244,18,36),(0xa0021,23,43),(0x5399d,24,43),(0x3b40a,29,32),(0x2e8b46,30,37),(0x45ba5,30,40),(0x86a46e,32,37),(0x4d95d,32,40),(0x2e6f58,32,43),(0x86555,37,38),(2047,39,40),(60819,39,41),(0x555fb,40,44),(0x1d210,42,43),(0xabe47,42,44)]
def sqs : List (SquareTerm 13) := [(0x1002a49,![0,0,0,0,0,0,0,1,-1,0,0,0,0]),(43146,![3,-2,6,1,0,-8,7,5,-7,-7,0,2,16]),(0x21658,![4,10,-9,0,-3,-9,12,-5,-5,-5,3,16,-3]),(0x108e58,![1,-3,4,1,-1,1,-2,4,-3,-2,-1,2,2]),(2019,![256,103,-47,-10,-174,-223,204,-6,-144,-28,197,210,-84]),(0x4941d,![4,0,0,1,-5,-7,7,-6,11,9,6,-2,-16]),(8629,![46,17,-22,-19,-35,31,-33,64,-17,9,0,-33,-30]),(0x54a4a,![11,9,-10,-16,6,-6,11,-6,-10,0,-2,7,0]),(0xc7672,![2,1,-1,1,-2,3,-2,3,-4,-2,-2,1,2]),(0x2337f1,![1,0,0,0,-2,0,0,3,-1,1,4,-1,-4]),(20504,![48,64,-60,-20,-23,-21,59,-36,-19,13,-13,36,-13]),(727,![22,47,-66,-23,-24,135,-246,256,-74,-69,-123,-134,213]),(86185,![3,-3,5,-2,-2,-12,14,3,-1,-1,13,3,-16]),(0x36b58,![1,-12,16,-2,-1,6,-5,16,-11,-11,1,-1,4])]
def scale : ℕ := 0xb767aafbe2fc7a889dedcb00
def width : ℕ := 143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t4 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C00.N4

namespace W22Vega13.C00.N2787
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2787
local instance : NeZero t2787.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨198,44566,0x1401001030021,[.raw 9 0xf552c2deb0b85bd616f585c2f76f5 31 0xb2b660b041c2939270da42507e8246e1e01c81d03901902b61407e80a1913,.raw 8 0x28d8d828d8d828d8eed8d82828 24 0x582b020b2601a52504a62242202c1f421d420f0594070511,.diag 102]⟩,⟨4830,75126,0x1006510141132,[.raw 10 0x2799e6799e6799e6799e6799e45314e79 20 0x3e32a03ac284bbc2507c62107c61a050b0b2802,.raw 10 0x2799e6799e6799e6799e45314e799e679 39 0x32942b059e29059e27019abf2514881e0ace1d09ba1c0ace1a09ba1814881009ba0d0b170b2a02,.raw 13 0x657bb4dda66eeb9332bdda4cafb5b43ea1f731f769 43 0xb28182604d82510f0240dd62304fa186e0e09b00c09b007120b27068c2507f22301ca2005a01d03940d0c,.raw 13 0xf4888a4452909cea7a44451e90f487a43d22229114 26 0xabc245c180410e62403e31d03e31b02ab1803e31403e312020d,.diag 130]⟩,⟨310,37767,0x6115041000312,[.raw 10 0x1f67d9f67da0f7d9f683e0f83df67db2c 25 0x50e02052a052801c8250196240196221e1c1e1718e2000c11,.raw 9 0x117379bd778c8b9bf198cc6694de6f 44 0x392a1e2826270eec2507b62302fc2002fc1d501c09d30e1913052a02e32507982403cc23018e2003de180a0d,.diag 142,.diag 234,.diag 142]⟩,⟨200,0x198ed,0x1001600115432,[.raw 9 0x10080400d596804020100804020100 20 0x4b2c012a042864250196231e1b1e0e0e01962402,.raw 7 0xe1c3870e1c38772e5cb972 20 0x1429142701fa25781e78147813780d0b0f322502,.raw 8 0x96969696969696969696323296 21 0x52a02290227042601af250a200a180a0e10022802,.raw 8 0x35cbcb3535cbcb3535fdcbcbcb 14 0x4b2c020428012764251e1e1e0e0a,.raw 9 0x1039acd733359acd6069f4fcd66ad1 25 0x192c0228322501962408012a02273223141d0a1b14180a0e0e]⟩]
def pts : List (ProductTerm t2787.length) := [(6979,7,39),(31562,7,42),(29978,9,42),(0x2aee1,10,11),(13979,10,39),(7713,10,40),(13095,10,42),(0x550a9,10,43),(64204,11,21),(0x221b2,11,36),(0x2136e,13,36),(30915,13,37),(3656,13,39),(5154,13,40),(55751,13,43),(30814,14,25),(0x4c731,14,35),(0xa9136,14,36),(0x8b94a,14,37),(14678,14,40),(96099,15,35),(0x2daf7,15,36),(13984,19,44),(6199,24,38),(43826,24,44),(0x19fa4,25,44),(49320,29,32),(7964,29,39),(0x1e014,29,43),(19830,34,38),(10036,34,40),(0x3e079,34,43),(9347,35,38),(56014,35,39),(42406,35,40),(0xbe154,36,37),(9526,36,38),(14119,37,38),(0x156746,37,44),(1196,38,39),(819,38,40),(605,38,42),(351,40,40),(69261,44,44),(0x56b2b,7,36),(11655,7,38),(21472,9,39),(2825,9,40),(34911,10,18),(52347,10,29),(70260,10,37),(0x5f3ee,13,35),(30605,13,44),(2462,14,21),(31643,14,29),(40117,14,30),(5506,14,39),(48709,14,43),(6454,15,44),(0x36577,17,35),(0x2a838,20,35),(92753,21,35),(27447,22,44),(9261,24,24),(5125,24,39),(0x59f49,26,35),(0x35d4b,27,35),(0x344be,28,35),(21484,29,29),(6606,29,40),(0x22cb8,29,44),(4748,34,42),(7893,34,44),(0x18bf0c,36,44),(7199,37,40),(12013,37,41),(61079,37,43),(445,39,40),(9758,39,43),(2288,39,44),(158,40,43),(10861,40,44)]
def sqs : List (SquareTerm 13) := [(0x1f872,![0,0,0,0,0,0,0,1,0,0,-1,0,0]),(0x83c70,![0,0,0,0,0,0,1,0,0,0,0,0,-1]),(0x16c447,![0,0,0,1,0,0,0,0,0,-1,0,0,0]),(238,![2,29,-42,-8,-4,30,28,-64,30,-8,-4,28,-63]),(2471,![8,13,-8,-4,-10,-1,5,2,-1,11,-5,-16,3])]
def scale : ℕ := 0x6f06115f3a940
def width : ℕ := 91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t2787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C00.N2787

namespace W22Vega13.C00.N2833
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2833
local instance : NeZero t2833.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨198,0x83fa14,0x1401001030021,[.raw 8 0x338bcd33cdcd33cd33cdcdf933 30 0x4d2b420b040b2701dc2501dc2403b822421e2c1d161401dc0a03b8070513,.raw 9 0xea5b459d5168b3aa2db08b459d4ea 35 0x162b600b0426292a260cc025058a2401dc2001821d02841902de1812e00a08cc071915,.diag 162]⟩,⟨18,0x2a5010,0x110110131120,[.raw 5 0x18423084611842318 23 0x1270f253222041f061e061d0210040f1e070513082b02,.raw 2 0x35d775f 31 0x3264b250196221620081e161d081c081b260f02840714da0401aa17012b02]⟩,⟨4830,0x329071,0x1006510141132,[.raw 10 0x2799e6799e6799e6799e6799e45314e79 20 0x3e32a03ac284bbc2507c62107c61a050b0b2802,.raw 10 0x2799e6799e6799e6799e45314e799e679 39 0x32942b059e29059e27019abf2514881e0ace1d09ba1c0ace1a09ba1814881009ba0d0b170b2a02,.raw 13 0x657bb4dda66eeb9332bdda4cafb5b43ea1f731f769 43 0xb28182604d82510f0240dd62304fa186e0e09b00c09b007120b27068c2507f22301ca2005a01d03940d0c,.raw 13 0xf4888a4452909cea7a44451e90f487a43d22229114 26 0xabc245c180410e62403e31d03e31b02ab1803e31403e312020d,.diag 130]⟩,⟨62,0x34707e,0x1011011000032,[.raw 7 0x2ea4b97525cba952a54976c 28 0x122d02052a052801aa253c241e233c2212200c1b12180c12780b0517,.raw 7 0x339acd9cd66ce6cd9b378b3 35 0xd2d024a29332711ca25058a2202841e01a01d1e1901821802841101a010058a0b4b17]⟩,⟨8500,0x3c583d,0x110651043211,[.raw 14 0x2ce584b612db3974b584b612db3964e3938eaf13e643e1 44 0xbdc2c772a3c281e2623942507e82301c80e0e01fa2b1f2a3c27322603f42203f42003f41d07e81813c40c12,.raw 13 0x144ca26513289944ca26513289944ca26031018944c 18 0x64270fd02501c82101c81a1bac030a642802,.raw 13 0x11771e58f2e2ef1778bb8f2e2ef979cbce5e579abcd 35 0x782904f12504ec2110b42007841d04ec1a07841907840f10b40d031308812505bc1804,.diag 5000,.raw 14 0x1df2588962277c9622588962277c9df277cab6cccf2b6c 35 0x6b2843272a26298224059e1d02fc1b058a1864071007e82b452a282715a5250fd0220a]⟩,⟨892500,0x2608d1,0x1071010654312,[.raw 21 0xc647f8b4d3c5a69da2c77169a78b4d3c5a69da2c777b3a7af1679cf0e537d9b9847f 58 0x8d3b62b01beee2a28eb283ef2274680261caaaa2511a6ec2202e3bc0c1003d0ec2c01a8cf2811ccca2507a1d824478c1e0281841d0a8594070e,.raw 22 0x1e12ef784bbde12ef784bbde12ef784bbde12ef784bbde12ef784bbf472799b5095e12ef 44 0x59d328020bd6922c0bd6922b01a9ab2a59d32701c79c262cdfc5250bd6922417aca42202aaea1d02aaea1814,.raw 20 0x7cb3a9014e9014e7197ead6863d66acd0ee7b8a28fb4a65d5e7b8a28eeb667456 66 0x1b1de2d01bfd02801a6a02725c99c250f9fa022478c1b01c3901802b7dc0e02e3bc0b0d8694071407cfd02b0df22a19b02707aab824038dd8200183bc1d4ab00c0e,.raw 20 0x9ff549ff549ff549ff549ff549ff549ff549ff549ff549ff540eb1c0eb1c9ff54 43 0x12949c2c12949c2b5cfc295cfc2701b9f82624a8b82512949c2424a8b82203d0ec1d03d0ec18145cfc2802,.raw 21 0xceedaa28f94ccb599ddb527cba5ef4142094b3dc14e0df693e5d49f2e9d8824ec412 84 0x29f8e2d06fcc02203c5f41901bbd81804a0d8070a6aaab42a3d80c0270cd3f0f6250fb59e9c2420a885a42312d78acc220791f3ec20208b841e06afeaf01c12bcd81623d6b41301f7bd981203a598841002a71b,.diag 73500]⟩,⟨9500,0x32f1d1,0x1761015040312,[.raw 14 0x19f798259f767de60967dda7e960a609982660967dff13 58 0xc892d0187220404e0e52c02ae9b2a01b7d8283ef086250dcb882405f1c22306e18a1c04a0f61802c0941701f3c2120485a20f1ffdae0b01dc19,.raw 13 0xf088e44701e19fa2855017503e14f0a7850a140f0 52 0x4872a01c12858276286251d8d2206f01d1f821830e00e29820c06d209051506be2502b12408cb2001d21e3d1d0195190389180e,.raw 11 0x68bd169c745e8b4e3a2f45a714e29c538e8b 44 0x5f32d02dc2647962503d21e19f41d018a1a17c61901a41601a41419f40f01a40d06b4070319152a01d21204,.diag 4480,.diag 6410,.diag 2270]⟩,⟨108300,0x55620f,0x1801760514302,[.raw 17 0xbf25b0d2d86957e4ae21b9f57d8695c4368ee74773cf60e351ba8bd 62 0xa942d01eac92b34a62a0d95294aee2811aaf92561f21d01c3e41861f21601a1aa140287a41240921021e00f071b7fc52c07c92a05d8286a87250dfe200a,.raw 16 0x4cbbb345e25730ff01ede257e25755211da91da9b345e257e257 50 0x10932a059b28059b270d942603faa0255e922212ea20348e1d46f81812ea1101cd8a0c162f892d0195ce2c37bc246ef82308,.raw 18 0x20000800020000800020000800021bbc791120000e9c320000800020000 30 0x37bc22021bde2b10f62810f627018e2602ddc4251db4210b8c1f1db41a10,.raw 18 0x1f9f28183a060e7e7ca060e81839f9f2eb469f9f28183a060e7e7c9f9f2 37 0xc8e2b0201ba2a7c2848d4230191a8220ec42009d81f0ec41e09d81804ec171f94a4050515,.diag 8950,.raw 18 0x1a6a870992097c709936970825f1f9dc62bb205f87e7725cb0972c1ce80 47 0x29c2a03aa283e276ef8221cb81237bc0c0c37bc2d0588276ef82503c2e4240b8c203ddc1d27c41b48e81806a01412,.diag 30250]⟩]
def pts : List (ProductTerm t2833.length) := [(0x7931df3,7,37),(0x6c3fa4,7,40),(0x15e344,7,42),(0x169ca2,9,35),(0x7b5240,9,36),(0x2fd68db,9,43),(0x12b4316,11,32),(0x70603b5,11,34),(0x3cf475d,11,45),(0x13165dd,12,34),(0x29d49b5,14,34),(0x17d3c05,14,36),(0x816ab4,15,37),(0x11ebe31,16,37),(0x6238f,16,39),(0x1350fe8,17,37),(0x1564452,18,34),(0x37add87,24,34),(0xd2b38,24,39),(0x92576,24,40),(0xcf783,24,42),(0x6456d7,24,43),(0xd77fc7,25,37),(0x2c670,25,38),(0x252ad,25,42),(0x7eb79,25,45),(0x2ab56f,27,43),(0x879798,29,35),(0x964486,29,36),(0x6c0fd,29,40),(0x5ddaea,29,43),(0x6f85e,30,39),(0x8327e,31,37),(0x2a7d7,31,39),(0x61935b,32,35),(0x2df86d2,34,35),(0xef055de,34,36),(0x1f6fc1,34,39),(0x118d14,34,40),(0x2733720,34,43),(0x13450e,35,38),(0x19253c,35,42),(0x200b3c7,35,45),(0x1d08b12,36,37),(0x25a59f,36,38),(0x33a914,36,39),(14412,36,40),(0xb8782,37,42),(0xd2e8d,39,44),(58795,40,40),(0x22138,40,45),(0x1a7447,42,44),(0x5265f,42,45),(0x5b20c7,43,45),(0x8e28f,7,39),(0x3417a6,11,29),(0x18c967,11,39),(0x500795,11,43),(0x10edabb,12,37),(12511,15,40),(0x4d0a6,16,40),(0x166bf9,21,37),(0x7c946b,23,37),(0x6e096,24,24),(0x7f8a81,24,35),(70529,24,38),(0x118715,24,45),(0x2cd05,26,39),(0x6f70a,27,39),(0x625e5,34,38),(0x67b998,34,44),(0x223a3d,35,39),(0x2494720,37,44),(18333,39,42),(0xdce5c,43,43)]
def sqs : List (SquareTerm 13) := [(0x3a2c0d,![2,1,-1,0,-2,-1,0,0,3,-4,3,2,-2]),(7681,![62,50,-42,2,-54,47,-46,35,-64,17,34,-26,21]),(7117,![27,23,-20,-2,-21,-9,15,19,-64,59,6,-32,13]),(0x4acf0,![1,-6,7,-2,2,-7,-8,14,-6,2,-4,-6,16]),(846,![256,-21,-34,243,185,-103,-140,-91,-118,-148,-73,-85,-120]),(6190,![10,-19,18,-6,-13,22,31,-9,36,36,-32,-64,-30]),(0x18bb4f,![1,1,0,-1,-1,0,2,-3,3,-2,1,4,-4]),(4294,![16,9,-1,-11,-12,-1,33,-50,54,-40,15,56,-64])]
def scale : ℕ := 0x1e6c9388ac4c507cd1c10
def width : ℕ := 128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t2833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C00.N2833

namespace W22Vega13.C00.N2834
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2834
local instance : NeZero t2834.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨198,0x1911b0,0x1401001030021,[.raw 8 0x338bcd33cdcd33cd33cdcdf933 30 0x4d2b420b040b2701dc2501dc2403b822421e2c1d161401dc0a03b8070513,.raw 9 0xea5b459d5168b3aa2db08b459d4ea 35 0x162b600b0426292a260cc025058a2401dc2001821d02841902de1812e00a08cc071915,.diag 162]⟩,⟨198,0x2ab36b,0x1401001030021,[.raw 9 0xf552c2deb0b85bd616f585c2f76f5 31 0xb2b660b041c2939270da42507e8246e1e01c81d03901902b61407e80a1913,.raw 8 0x28d8d828d8d828d8eed8d82828 24 0x582b020b2601a52504a62242202c1f421d420f0594070511,.diag 102]⟩,⟨18,0x7fea1,0x110110131120,[.raw 5 0x18423084611842318 23 0x1270f253222041f061e061d0210040f1e070513082b02,.raw 2 0x35d775f 31 0x3264b250196221620081e161d081c081b260f02840714da0401aa17012b02]⟩,⟨4830,0x1c9dc5,0x1006510141132,[.raw 10 0x2799e6799e6799e6799e6799e45314e79 20 0x3e32a03ac284bbc2507c62107c61a050b0b2802,.raw 10 0x2799e6799e6799e6799e45314e799e679 39 0x32942b059e29059e27019abf2514881e0ace1d09ba1c0ace1a09ba1814881009ba0d0b170b2a02,.raw 13 0x657bb4dda66eeb9332bdda4cafb5b43ea1f731f769 43 0xb28182604d82510f0240dd62304fa186e0e09b00c09b007120b27068c2507f22301ca2005a01d03940d0c,.raw 13 0xf4888a4452909cea7a44451e90f487a43d22229114 26 0xabc245c180410e62403e31d03e31b02ab1803e31403e312020d,.diag 130]⟩,⟨2,0xd5b91,0x1011011020011,[.raw 2 0x1d75ff5 10 0x12b020a020706012d02]⟩,⟨6600,0x365ecc,0x1601500114302,[.raw 12 0x4afed7ed74af4afed7ed74af4af4af6d56d5ed7 43 0xaf82b04842a202902ef2875fc250af82415f02202981d0988180988140ff81222b00a05190a942c292804,.raw 13 0xdd4b685b41950ca8b6863120583482535b42da1572 50 0x6d22d04d82b512a2a2801277a261bac2501b41d01b41802d41408cc0c03f4091808fe2c2f2a072702ac2404d82303f4060c,.raw 14 0x200080020008002000800238471f2000e7220008002000 23 0x784220203c22b24282427122607842501b41f25c0030e,.raw 14 0x18996715f3d671738d7cf59c56716325871e73f9cfe09b 37 0x5bc2d05bc2b292a4528232702ac0c0c08812518ce243c1e039a1d02981b039a180298140e,.diag 1400]⟩,⟨22000,0xcb832,0x110651040312,[.raw 16 0x83847da87da883847da883847da87da87da87da87da88384d974 40 0x2ac20020bdc2b04e22a0580286bb62504d81f04d81d09b01a02ac1804d81002ac0e02a188000317,.raw 16 0x9cf3819b819b9cf3ba3f819b819ba2cf96e596e5a2cf4cdf25cf 48 0x1bac2c02dd2a01c8285be62517b82307840e0c1bac2d1bac2b3d2a3c2702fc2617b82402ac2004d81d0784180af81414,.raw 14 0x2c47a94ea53b11ea53a94ea53b11c27b5fdd7f767af511 44 0x5a72901862705bb260198f72501fa24321e321d320d01fa071201fa2b02832a0283287827209d2503f4220c,.diag 13000,.raw 15 0x3e3a16e42dc9f1d28be517c2dc9f1d73f0bce94a2a55d56a4 39 0x1a52a01d6280293276e266bb6240cf21d08cc1b0196181015be2b3d2835db252afc220bdc180a]⟩,⟨90,0x1bcea9,0x1011011040321,[.raw 8 0x7888887888887888788888d278 21 0x82b02042b01271925081e121d081a0a1912100211,.raw 6 0x5ec517b145efbefb145 30 0x1e12b092a09281b2605a32503c2245a1b01b4155a1401b40e19151b2d02,.raw 6 0x16a865aa196abaaaa596 28 0x5267d250821201f321d5a192818320f280d02e80a0a15122d082b04]⟩,⟨13600,0x2b5d48,0x160101514302,[.raw 14 0x2f0d48961c58715225bc361c57db418b1377d4ffe9fc55 47 0xfd02d332a02d428332724c32505a81d0c01a12a11271689251ac82403902303901902981803901603901506f00e14,.raw 11 0x4bb9772ee5dcbb9772ee5dcbb9765a4b4cbb 42 0x1df12c06f42a019927028cf925398e200bfa1d1ac81b45881826c21526c21126c20f398e0e0919112802,.raw 15 0x4424790d034a8b62f3e88490349e433c86e34cf21a2124424 50 0x4a62d1ac82401aa200655ab285cf62704ef2611cf8a251fa0234bee1c3cd01a43841943841664bc0e64bc0d0590d2092719,.raw 14 0x26a4582960a9a923529a9021ef78a6a48d4a352657195c 53 0x49862c0188912b01ee2a552802902701c79c2402a4982312cc202bea1e29961c12cc1512cc1201aa10091b2ebe2201aa1905a81806,.diag 8500]⟩]
def pts : List (ProductTerm t2834.length) := [(0x420d3f,9,36),(0x6248a9,10,25),(0x1853a6,12,25),(0x5147e7,13,37),(0x740b5,14,35),(0x2f08d,15,40),(0xe28bd9,16,37),(0x8ee1b,17,37),(0x1810e9,20,43),(0x14f97c,24,24),(0x14e5155,24,34),(0x2741a,24,39),(0x6f1ed,24,40),(0xa0b226,24,43),(0xc67f2b,25,37),(0x6203f,25,42),(0x247de6,25,43),(0x9a0ca,27,32),(0x19e72e,27,36),(0x7e08f,29,32),(0x3f69b2,29,35),(0x696b81,29,36),(0x4ef1e,29,40),(0x1065d08,29,43),(0x22ad05,29,45),(0x1a36bb,30,43),(0xb9ce25,32,37),(0x3b4b0,32,39),(0x36f2e,32,40),(0x433ce,32,42),(0x56eb56,32,45),(0x2ac5ac,34,39),(0x18895b,34,40),(0xd8c870,34,43),(0x54e068,35,37),(0xed945,35,42),(0x297beb5,35,43),(0xa7e48,36,39),(0xb198a,36,42),(0x1212d66,36,45),(0x17ee4f,37,39),(0x48b9db,37,40),(0x1d5fac5,37,43),(0x2012d58,37,45),(43516,38,39),(51543,39,39),(0x1b5df,39,40),(0x19021,39,41),(51168,40,40),(0x24d5d,40,41),(16810,40,43),(0x52311,40,45),(0x381b0,42,44),(86430,7,42),(0x590b9a,7,43),(0x43b6b4,10,35),(0x56ca7,10,42),(0xc14f3,12,29),(0xd0276a,12,35),(9581,13,42),(0x1263db,14,36),(0x36f9e,20,34),(0x7c863d,20,37),(0x28fda0,24,37),(0x2011fc,29,34),(0x345089,29,37),(52059,29,39),(0xbf666,32,44),(0x1b28f5,34,34),(0xc647b7,35,36),(0xd3778,35,40),(78834,38,40),(0x2c396,39,43),(0x1d157,41,43)]
def sqs : List (SquareTerm 13) := [(579,![58,-7,21,3,-43,85,-234,102,-117,-23,-49,12,256]),(97704,![2,-7,8,-1,0,-4,-6,16,-14,1,0,-3,12]),(42,![45,41,-41,-56,13,-78,-91,2,-88,-64,122,256,-56]),(3787,![54,41,-13,17,-64,-40,63,10,-22,7,45,-29,0]),(10030,![5,1,0,-1,-4,5,-7,9,0,6,4,-16,0]),(4853,![3,-7,4,-5,-2,21,44,-28,14,20,7,-18,-64]),(0x31308,![16,10,-7,-2,-12,-7,3,1,-1,-7,14,7,-4]),(3866,![61,-64,-30,4,62,3,-26,2,4,-26,-2,6,-21])]
def scale : ℕ := 0x16ae9afe859b80
def width : ℕ := 98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t2834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C00.N2834

namespace W22Vega13.C00
open FlatCases
theorem solve3 : AffineWireTree.Solves t3 goal := N3.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := N4.conclusion
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve2787 : AffineWireTree.Solves t2787 goal := N2787.conclusion
theorem solve2833 : AffineWireTree.Solves t2833 goal := N2833.conclusion
theorem solve2834 : AffineWireTree.Solves t2834 goal := N2834.conclusion
theorem solve2788 : AffineWireTree.Solves t2788 goal := AffineWireTree.combine t2788 l2788 goal solve2833 solve2834
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve2787 solve2788
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C00

namespace W22Vega13.C01
open QuadraticCertificate FlatCases
def t0 := roots 1 true
def l0 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
end W22Vega13.C01

namespace W22Vega13.C01.N1
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t1
local instance : NeZero t1.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨96,31925,0x7116541030211,[.raw 7 0x3162c48d162c58cf9f3e7cf 22 0x502a052501a022202020182011400e050f0f25202404,.raw 7 0x613e7f0c3c27ffe1c384081 24 0x4b2501d224782318212a1d360d050d032601962342180507,.diag 30,.raw 6 0x2082013c820820820820 17 0x6424181d181b181818141812050d1c2402,.diag 90,.diag 30]⟩,⟨2,0x25142,0x1102100111000,[.raw 2 0x17df57f 6 0x12c02012a02]⟩,⟨8800,57281,0x9870610541320,[.raw 13 0x12eb0a5852c29614097585025d74043421a3a9d740 51 0x1962b05be27382601a2f2250af8230df41e0df41a6df61912a4170df4150df411018e8e10108c0e111b1f27079d2508ae1d06,.raw 15 0x4000800100020004000800104b1f6a4000800189820004000 27 0x2ac220202ac2502ac2478203c1b78183c153c1101b40e39840212,.raw 12 0xbd120d0e1bd120daa5bd1bd1e5b36b0e1bd1bd1 38 0x4629762612c72501f0210a2003f41d3c1b01f01a0a183c1504b00f0a0e180d2b03f4193c1306,.raw 15 0x3f717ee2fdc5fb8bf717ee2fdc70e8bf717ee307ee0fdbf71 45 0xd280201b62716ed2523c62423c62302fa902228ad201c951e078e1b28ad1923a3150284131f9b120284110b1b,.raw 14 0x1b8c9ab9e169f6b19e6e326ae6e324246e31b8c785a6ae 26 0x18ce2401821803b8140609e22403b81d03b81b02b61803b8120a,.diag 5300,.diag 2800,.diag 8500]⟩,⟨2,33975,0x111001020011,[.raw 2 0x357dff5 54 0x42b01c3230220011e511d011c021a01160113290e020d01cd17072b0226322506d2240390230a1901aa180a170a100a0f500e03db17]⟩,⟨240,50997,0x8716015004321,[.raw 10 0x1f57d5f57d5f57d5f57d5f57d627c5df5 41 0x1280202cd2902cd2742be2501e22102ac2001961b01e21a02ac1801961501961301961002ac0e3c19,.raw 9 0x10180ac5c76f58b8edf6fb7dbcfe7f 24 0x282a192532243222200e0a0f251e241e221020101810110c,.raw 6 0x34d02d340b4d34d020b4 29 0x4c02b182802b82701f02116c01f01f01a16c01608861201b9110a1202,.diag 140,.diag 140,.diag 110,.diag 110]⟩,⟨2100,18013,0x1101501413021,[.raw 13 0xf127895229e2548aa455229e246de789522a914c56 24 0x5bc2c1c29089a2505bc23018c0d0a05bc2a2a270af82406,.raw 12 0x695695695695695695311a19d07d07695695695 28 0x32b03c22a18282a2704d82507842401b41201b40e10212b07842204,.raw 12 0x79d79d79d79d79d79d2edc4d95f95f79d79d79d 28 0x92703c22403c2235a205a1b5a195a155a1202ac0612092b09b02204,.raw 10 0xa228b5e28b5ed7b5e288a228b5ed7b5e 14 0x2de2c0af8080402de2a05bc2404]⟩,⟨30,0x22999,0x1106504311200,[.raw 4 0x33dd3d3d33ddd 18 0x5250a24022002180211040e0c052a0a2204,.raw 6 0x208208a8820d20820820 23 0x2240a230432220620041e021b06170415021406130511,.diag 10,.raw 6 0x1b6e58f19656db6e5965 20 0x52c082404052a0c24011d011b0118011401120e,.raw 4 0x33dd3dd333ddd 8 0xf2c0a2a04052a02]⟩,⟨115500,38502,0x7016510403120,[.raw 17 0x1069399d88e9e5fbf7159d5405c703e0d27fda554058e9e720279013 50 0x5ec42a04b1290db42701db92250682150c841422b01001db920a105ec42c4d2b74822501f99c242eb41d5a9e1902b5b00b0e,.raw 18 0x214538514e14538514e14538514e14538514db7f1dec7614538514e1453 37 0x3d92b0202a8b32b12862801eace2701b4bc2110f5d01f01b4bc1a10f5d01610f5d0122511,.raw 17 0xe7e573f2b9f965b3ee91173f2d6fa7e04ee7e573f2d55deaaeee7e5 53 0x4b128018bba24018de62301e884220805ca2759d32561a2236ad2222fe8201bf21b1bf21907fc180bfa171bf2151bf21355c60518,.raw 17 0xa858c1be457aae6f1a064542c60df150b115ea542c2a1622bd5837c 30 0x396a0242bea182bea14062cf6242d8f1d2d8f1b01a51801a5142d8f120c,.raw 15 0x6e31dc62473f718ee31239e473f718ee31dc62473c8e791cf 13 0x2e6e52c03c3962a045cb12c02,.diag 67650]⟩]
def pts : List (ProductTerm t1.length) := [(0x466dfe,11,36),(7727,11,40),(0x26279,11,43),(0x419ab,12,34),(0x24e1a9,12,35),(0x1a1809,12,37),(13,12,39),(16573,14,43),(0x21d6b,18,34),(680,18,39),(11945,18,43),(0x450fd,20,35),(7603,24,24),(0x61656,24,34),(0x18f20,24,35),(5571,24,39),(4223,24,43),(81671,24,44),(0xb27c0,27,36),(1895,29,29),(55738,29,37),(0x8747d,32,36),(1514,32,39),(0x396382,34,36),(0x2eaa40,34,37),(55873,34,39),(0x19901,34,40),(74741,34,44),(0xcf3d8,35,42),(4081,35,43),(0x10fbb7,36,36),(0x165ad3,36,37),(0x186ee,36,39),(76101,36,40),(0x25784,36,43),(0x139ee0,36,44),(22870,37,39),(2784,37,40),(28557,37,41),(77511,37,43),(0x6efea,37,44),(2233,38,43),(632,39,40),(49761,39,44),(720,40,41),(1073,40,43),(42925,40,44),(21134,43,44),(6209,7,44),(0x1cd9a,10,25),(9741,12,25),(15068,12,43),(1075,15,39),(122,15,40),(341,16,40),(18928,20,37),(627,23,32),(2194,23,34),(0x1b11f,23,35),(1984,23,38),(9917,25,32),(35671,25,37),(1336,25,39),(0x20609,25,44),(26852,27,44),(21395,29,32),(29508,29,42),(11095,30,36),(46906,32,42),(15777,35,39),(9692,37,37),(5094,38,42),(199,39,43),(85,43,43)]
def sqs : List (SquareTerm 13) := [(76555,![0,0,0,0,0,0,0,0,0,0,1,-1,0]),(0x37cb3,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0xcb042,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x44c65,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(41778,![0,2,-2,-1,0,0,0,1,0,0,1,-4,2]),(8666,![2,7,-7,-4,1,0,1,6,-2,-2,3,-16,7]),(3080,![1,-6,2,-14,12,7,1,-3,10,10,-16,-8,-6]),(755,![15,-22,17,7,-3,18,4,28,-4,-4,-27,-64,55]),(1816,![14,-2,-3,-9,6,-5,10,6,-13,-13,16,-10,-9])]
def scale : ℕ := 0xc6c903e400
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t1 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C01.N1

namespace W22Vega13.C01.N2
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2
local instance : NeZero t2.length := ⟨by decide +kernel⟩
def p : Fin 19 → CachedRows.Data := ![⟨18,0x1338018,0x1400310121100,[.raw 5 0x7be4f93e4f939f39 51 0x362b0926158c235a1a08b818049c0e058a0b02c50f732c082b282508902403e023102001fe1d10121010320e200d01960c4b19,.raw 6 0x20820ca0820820820820 6 0x122402120902,.diag 2]⟩,⟨2,0x1c00394,0x111001020011,[.raw 2 0x357dff5 55 0x42b01c3230220011e511d011c021a01160113290e020d01cd170f2c032b052502ac24018c2304194218041202110410060f1c0e01af19]⟩,⟨26,0x7d1d5e8,0x1000310121100,[.raw 5 0x3ef7651f47d18fbd 46 0x1c32c272b41251bde240e9c23341906da1834121a1134104e0f02ec0e01af19012b3c230221181d0a0e020d050d,.raw 6 0x208208b8820820820820 17 0x224026e240d1d0d1b0d180d140d120a0d]⟩,⟨26,0x41d0244,0x1706504111320,[.raw 4 0x11f11ff111fff 33 0x92b112905281b2704a62501fa22321d321828145a1301fa0c03c20b3219072c02,.raw 4 0x24e86ec222eee 30 0x142514242822082008180a110e0e0a0c0511142c021d041b02180216050b,.diag 2,.raw 6 0x20820936820820820820 17 0x424025a240d1d0d1b0d180d140d120a0d,.diag 16,.diag 24]⟩,⟨240,0xcb94987,0x8716015004321,[.raw 10 0x1f57d5f57d5f57d5f57d5f57d627c5df5 32 0x128021427048325061e01c81d01c21906180615061301c810060d02c0020717,.raw 9 0x10180ac6676f58b8edf6fb7dbcfe7f 32 0x282c192532243222200e0a0f251e220d20031d031c031b131803141311050914,.raw 6 0x34d02d340b4d34d020b4 27 0x1c02b6027302107c01f301e301807f016038e12300d3d130a1202,.diag 140,.diag 60,.diag 110,.diag 110]⟩,⟨30,0x43f9ff8,0x7615043000211,[.raw 5 0x13785bf2a7ffffc21 30 0x142c052a0a251422041b100e140a050f0f251e241e2206200a180e11050d,.diag 22,.diag 26,.diag 18,.diag 16,.diag 12]⟩,⟨426200,0x1f67d00,0x7610510403120,[.raw 20 0x70da8a67dc6b4349e7bc9e7bc5b3f480de870da8c52e04f8744f874a790ca790c 57 0x7b3d42c12fa2b12fa2855c6270795ca250280a02409b3f42266c01909b3f40c1220a22904eb922502a4841d01bdc418018aa41309b3f40b0c,.raw 20 0x82ca582ca582ca582ca582ca582ca582ca582ca56a637d270f8e8258e82582ca5 41 0xfcf2b07c0280401d6812b01f4e427089ec42501fd98210dece81f01fd981a0dece8160dece8120911,.raw 19 0x40ddf81bbea709606efc0ddf6d84fc1f27798ac0ddf81bbedb09e4e52c9ca5 58 0x1a1dc2c0c97260eb7a22203a0820a08029edc2c1aa1270280a0250480c0240480c023028a8222018ce42013a61d539a1b01f3a4190286ca1216,.raw 18 0x3130a7f8594296c78b31e2c5cb51fe16c4c2a3976c4c2972d450a59fe16 34 0xd80ec2401a2841d01a6be1b018ede184b80140a04ba1d17e0185bbe1401a6be1208,.diag 40950,.diag 0x2e536]⟩,⟨2,0x59c3073,0x1000310121100,[.raw 2 0x1f7775f 43 0x62b012602ac230a1a78183c0e02c50d01962c062b012904d82402ac230a2101b41d02ac0c02ac0b03db13,.raw 3 0x4934924924 6 0x22402020902]⟩,⟨240,0x1727e45,0x6115041030211,[.raw 8 0xa0505050f0a050a0a0a0a05050 18 0x282a2825502210201011200e0c5024101804,.raw 8 0x8d383847888d38d8d8d8d83838 39 0x3f2903c72503c02103fe2006c81d02c81a03c2180b820d3c1103264b25018c240196232218020b,.diag 75,.diag 225,.diag 75]⟩,⟨550,0x1095107,0x1101101413021,[.raw 10 0x2799e6799e6799e566e30539e6799e453 29 0x72b02932502de242821461d6e19460e280d01c80802130b2702932204,.raw 10 0x181605e560581794d2a52dfb7de5795e5 35 0x2de2c052b2128372706b92504a6246e1d6e1801dc1201dc0e0415322c072b02932206,.raw 10 0xf33ceb53ccf3ad6b53cdbb6eeb5ad6b5 26 0x4280527322303c2220a200a1832130a121e111201e12c042b04]⟩,⟨550,0xd0edacf,0x1101101312001,[.raw 10 0x1c370e2770dc389df57d5f5c862789cfb 41 0x47280fe92503ea1f02841b03ea1602841409f61201a010640f01a00e640d1a17322c072b0627322208,.raw 10 0x12a4aaec4a92abb0f8c78f87caecbb1f2 22 0x4290a200a19321228110a01e12c042b052703f42208]⟩,⟨427800,0x1272ae6,0x7610510403120,[.raw 20 0x6951f936f36294f9207d9685d5a28b5fdc17b341c71835ea6b5ea6bbeabfa48f9 70 0x68dd22c09952b168d28489e2704e7b72501e0ce2402c3b82301b6b62235f41908b6900c142eae2910db2709ceee2547f02404bca2220292f61d01dd821861841308b6900b12,.raw 20 0x87c7b87c7b87c7b87c7b87c7b87c7b87c7b87c7b646a9ccdc187c7b87c7b87c7b 37 0x16d12b0205feeb2b42ec2806e4fc27059cb8213ed5a01f059cb81a3ed5a0163ed5a0122511,.raw 20 0x82c248b798711548ff788b79879818c2234a6cb47e4447e444750387d6fc7d6fc 57 0x2e7b02c08ba2b02c22613a3fc221ce02003a6d40c7de40a0e01e2962c19f8273ef2257de4247de42301cdbc206dd81b0283b0190283b01212,.raw 17 0x1a71cd38e0155b4e39a71c02ab69c734e39a71cd38e015580aada71c 26 0xd878c2401a78e1d01a78e1b01a78e1801a78e140a01a78e1202,.diag 12650,.diag 0x35eb2]⟩,⟨523600,0x13421bd,0x7610510431120,[.raw 20 0x806d5c50afa8937c45f14cbaf806d5c45f170d9d8f5b307ded3ce2bc45f1c45f1 60 0x12d12b0fa6284ef2270dbb862510fe9c2403f2b82267fe190198fc1801b698141218ff2909c4a82303b2ec1d01b1f21902d3a60e04ba0d078ef80b0e,.raw 18 0x64931924c64931924c64931924c64931924f9b6de6db79b6de6db79b6d 34 0x4bfc32957be260bc4b4212690b2200bc4b41a2690b2182690b20d0d0f06b6ed2502,.raw 20 0xaed34a6a264ac9eaed34a6a2652facaed34c26e090744782666317c7b65a7b65a 60 0xbbdc42c1de02b0fc7280fc7270aa8261981962234b6200e01cbf42c03f12915d12702f3f0230191da2215fa204ab01802cd861301d8aa1278801114,.raw 20 0xa6598666f0666f0666f0e644086644666f0a659886644a659886644666f0666f0 26 0x1ccc41d01ccc41b040ffda82401ccc41801ccc41401ccc41208,.diag 30800,.diag 16500]⟩,⟨16000,0x196c080,0x710610543120,[.raw 15 0x41b1a4fb134707894c5836383c599ed6fb2ab67d47078e0f1 45 0x332802ad272cab254c96241cf42202de1d03fe1805bc14104d2b21cc230cc01d0ba0190a800e02c00d1bac0b0e,.raw 15 0x43e987d30fa61f4c3e987d30fa61f4b223e1470fa61f4c3e9 32 0x5b2b0221d92b02c02820c02719802102ac801f19801a02ac801602ac80122511,.raw 13 0x5102881440a205102881440a21af0d786bc35e1af0 27 0x3e0290390250a802125c0200a801a25c01825c00d030f15f02502,.raw 15 0x56d6adac9fdab6b64824fed295b2a54d128124d1d9a3b3476 55 0x2ef02c722b402840271bac2344e0220c04d82c01e02903822749b8240190c4220cd41d02841b0cd4180284151980131e94122ac0110519,.raw 15 0x4dc07600ec017406d007c40ec026e03e209b80f881d803b00 23 0x6a01d06a01b058018063ec02401a01806a01406a01208,.diag 500]⟩,⟨69300,0xde5333,0x510410301120,[.raw 17 0xf827880a4405277a8240b854e539259bef2c1b28adb70836dc1b6e0 72 0x6d92b0998290fc1283ac92706a3a92508d8f22403e594220192aa1d019b8a1802c0100193d40c041724f52c06ac2901d1972502dee42336921d31e21960a00e07d40d49ea0b0213,.raw 17 0x16698b09020e92cd316fad448e5508f219132a47f582de61d718eb8c 52 0x1ddbe2c03f82b028a28028a2701ee261d8d2303a0ff220298201002ec27148f2319fd2207d42009ec18319c131cb8120af81110,.raw 17 0x1289b7277393b9c9ddf3a27277393ba5137289b944db93b9c9dce4ee 21 0x1b891b02028eda241b891d1b89181b89141b89120a,.diag 12600]⟩,⟨1120,0x57989e,0x7110160541320,[.raw 8 0xd40202d4d4d402d4d4d4d40202 42 0x10b42c402b142801ef2728b72510b42302c01f11f21d0baa1902c01609881311f21003a40d141b2a1802,.raw 12 0x8008008008f0710800800800800800c60800800 23 0x1f02402782a782501f022302030183011600e03900210,.raw 11 0x45b51ea3e37aad8b71462de4f3de6f718e31 42 0x2b282b27019a2614f32511ca2411ca221e2003ae1d03e00e05130e2901280127028925041d5a1906180e,.raw 11 0x47d77eefe3ebbf8fb976c0b8d71aefe3ec7d 45 0x12b059e222620062fbb2c162901b22709d320148f1e19cb1903ae17148f1503ae131ed512058a1103ae0d4119,.diag 260,.diag 260]⟩,⟨8800,0x279a0a8,0x1101101312001,[.raw 14 0x19e967a602967a59e980a53459b36763e88e02980a4d69 38 0x6d22c4d282f270f85250cf22402ca1b02ca1407de1205940e1206a02c01a52b602719e42208,.raw 14 0x14e7539f107539d4e7c41db8ba98c76d5c37107c41e167 37 0x352b402806a0230da42201a02001a01806a01301a01203e011121c902c0b2b50272afc2208]⟩,⟨172000,0xb566f1,0x610510403120,[.raw 19 0x48531a0462fc496efefbbcff7134346fe5842acbca93f78ec7bf6abacd5759 59 0x291862c118e2b05bb2820ab2702dad725058ab22406a4d82229b4192afc0c1205fb2b76e022018ad61d2ad41936ce1864d01301b08c0e2afc0b10,.raw 19 0x3e3997c732f8e65f1ccbe3997c732f8e65f1ccbe399d06f3192ce3259be399 37 0x59528020182a22b6fce2706b4fd250188b021058baa1f0188b01a058baa16058baa120911,.raw 18 0x21d969782961b284b6195d8484fad6bee69ca8e1681c810ac8869129b5e 65 0x1b0962c1e2802ad2708a4261ca9250182ee2404d1e0221ebc1b19e4181ebc1402ac0e160f9e2c05c52751872502e5b62405f5e823642043981d2a98196b841212,.raw 19 0x4c9906f340de681bcd06198084330de68264c8421989932108661bcd0379a0 21 0x43981d43981b04059ff02443981843981443981208,.diag 37500]⟩,⟨900,0xb0628f,0x6110100541320,[.raw 10 0x200802008009880200da2008020080200 34 0x51291b28752716ed250ac624028e1d01b41b028e185a0e5a0d07840c051702e82302,.raw 11 0x4008010022d3a6801141d8400801e1200400 23 0x5a245022042d2a2d250a22122012181211240e04f60210,.raw 11 0x49352aa5649c579dab0a426af656a5676ced 49 0x152b09280927122603c22501e12203fe205a1d03c20e03c20c051501cc29212821271c90255a1907a2181e0e0784070a11,.raw 11 0x4d5752ea66aba99abac213313626ea66acd5 36 0x32b0687223c200603c22c022b0128112701c824281d0182191e1801a0121411460e0217,.diag 90]⟩]
def pts : List (ProductTerm t2.length) := [(0x18938df6,11,32),(0x87dcb49d,11,36),(0x56616d9b,11,37),(0x566d0e3,11,40),(0x20d77cc63,12,34),(0x10f6e58c,12,43),(0x86845ef1,12,44),(0xa5765bb,13,37),(0x15b4f22b,14,35),(0x22364e2e,14,36),(0xb7bb80,14,43),(0xeb74303,14,44),(0x3d35e2da,24,35),(0xe3d0da,24,43),(0x11081d38,24,44),(0x22f95df,25,37),(0x1c134,25,40),(0x5d925770,29,35),(0x2a674b,29,40),(0xab2307,32,39),(0x667c4a70,34,35),(0x896021e2,34,36),(0xe1e463c,34,43),(0x6d41aa55,34,44),(0x1e8c9fa9,35,37),(0x35426bd,35,39),(0x44f23af,35,40),(0x2005bb0,36,39),(0x2edf141,36,43),(0x159d47a,37,38),(0x281f067,37,39),(0xbf6acf,37,41),(0x325f2b0,37,43),(0x5662313a,37,44),(0x10ed9c,39,43),(0x200782b,39,44),(0x16b461,40,43),(0x4c4337a,40,44),(0x3c00d19,11,12),(0x476054,8,43),(0x4eb8466,11,35),(0x67d7b,18,43),(0x738ba,20,43),(0x73bc95,27,36),(0xfba44,29,36),(0x135254,34,38),(0x12d09bd,36,37),(0x4546a81,37,37),(0x2f7fe,39,40),(76332,40,41)]
def sqs : List (SquareTerm 13) := [(5611,![17,6,2,3,-8,5,4,5,-64,58,-22,-20,54]),(82110,![39,-39,-16,-2,27,-43,62,-3,-22,64,-44,-26,24]),(0xbd67caf,![4,1,-2,-1,0,-2,2,-1,-3,0,1,2,1]),(38875,![16,-35,-44,-10,54,3,13,-46,64,-2,-13,19,-52]),(1589,![51,49,31,0,-123,117,-234,229,-139,57,164,-256,49]),(0x4cbad,![8,0,9,-10,-3,-9,12,4,-12,12,-13,-2,16]),(11994,![194,-141,-77,-156,-16,72,18,217,-201,256,-26,-143,252]),(29838,![37,-64,-53,14,54,-55,51,7,11,-25,12,37,-6]),(13380,![47,139,-256,-65,73,-129,150,-247,87,-19,202,151,-251]),(17782,![233,132,26,-234,-83,-111,130,-8,-129,256,-54,-168,61]),(0x1b7e7,![35,-64,-29,-2,45,-11,44,-35,57,-19,-41,64,-11]),(16857,![192,-33,-53,-85,-9,-91,256,-104,-83,146,-163,126,148]),(37953,![161,256,46,-227,-165,39,-101,39,-177,69,128,-120,26]),(44408,![184,-10,-226,-73,138,-123,215,-256,110,-19,-10,197,-118]),(4930,![98,-211,-128,110,189,-35,145,-163,71,-66,-164,256,14]),(0xb694a1,![8,0,3,-2,-8,0,0,12,-16,3,2,-2,14]),(45986,![214,105,-192,-151,55,-256,232,-111,-77,92,136,12,-115]),(1905,![232,184,-166,-256,-100,0,120,-125,-74,221,96,-1,-19]),(6229,![28,256,214,2,-117,-64,-82,-61,-134,-159,-24,0,-21]),(24907,![195,-27,-93,102,256,-236,99,-219,13,-166,-89,79,-187]),(0x7fea5,![50,-12,16,-22,-13,23,7,0,-53,52,-53,9,64]),(15697,![256,104,-218,-183,15,-201,184,-57,-72,102,191,-37,-114])]
def scale : ℕ := 0x4efbae2bfdedf4c4d58933bee400
def width : ℕ := 162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t2 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C01.N2

namespace W22Vega13.C01
open FlatCases
theorem solve1 : AffineWireTree.Solves t1 goal := N1.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := N2.conclusion
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C01

namespace W22Vega13.C04
open QuadraticCertificate FlatCases
def t0 := roots 4 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l3 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t7 := AffineClosure.positive t3 l3
def t8 := AffineClosure.negative t3 l3
def l4 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t9 := AffineClosure.positive t4 l4
def t10 := AffineClosure.negative t4 l4
def l2 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
def l5 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t11 := AffineClosure.positive t5 l5
def t12 := AffineClosure.negative t5 l5
def l11 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,-1]
def t15 := AffineClosure.positive t11 l11
def t16 := AffineClosure.negative t11 l11
def l16 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,-1,1,1,-1,1]
def t19 := AffineClosure.positive t16 l16
def t20 := AffineClosure.negative t16 l16
def l12 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17 := AffineClosure.positive t12 l12
def t18 := AffineClosure.negative t12 l12
def l6 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t13 := AffineClosure.positive t6 l6
def t14 := AffineClosure.negative t6 l6
end W22Vega13.C04

namespace W22Vega13.C04.N7
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t7
local instance : NeZero t7.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0xfe0deec,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12c02012802]⟩,⟨2,0xbe4c047,0x1110010002110,[.raw 2 0x15f7fd7 6 0x12e02012802]⟩,⟨6000,0xeaaf7b,0x1000510141320,[.raw 9 0x858dc6e371b42c6d0b1b42c6f631b 33 0x7f72e4b2807bb2502fe1e02f81d03961902fe1402fe131e10060d14032b1e1d04,.raw 14 0x13c48e5a3967d2964e66824c26b31acc68db110af2ac60 46 0x4b2e4b2c2a2608fe2403fe180bdc0c0c172b2c2a01962802260dbd250af8230298201e1d01c81c02ac1b03cc0e16,.raw 14 0x2357920e483baae03775ee357713f3297395ce56ee5bb9 47 0x7cf2516d4240e88233c190bdc070a382605ad2507982302ac2205a01d03dc182c1601d01104800d03cc0c06b40a16,.raw 14 0x1da88e1238476a351876a238476a1da876a1da88e12384 20 0x2ac180217b82402ac1d02ac1b02ac1402ac120a]⟩,⟨693000,0x527450,0x190807651432,[.raw 19 0x6a37dd46fba8df4ae4195c83d46fa5720cae4195c832b907a8df751beea37d 14 0xacc872c15938428040ac6fd2c02,.raw 17 0xca8c654632a319518ca8c654632a319518ca8c65466f6137b08ca8c 48 0x11ad8c2e10fcc02513b82106f8b81e099c801d13b81a099c801906f8b81406f8b81302a3c8100bb1e803031709dc2b02,.raw 21 0xdc2d03c5372d5ac9c7064ae1506e1682d5ac9c7065239c8957955c2102bdcd554546 53 0x3f6de2d0dac2b41ea2a65da2603d5c4242efa1d2efa0e0f98c40b1015e52a75b12813eeca2543d41901b4b2180292a61572ce140e,.raw 20 0xc349fc349fc349fc349fc349fc349fc349fc349ff45313160d3160d3160d4b229 57 0x10be27129ec9250403ac2a05fccc2902cfbb261699962005e5e61c05d58a1b1699961805e5e61705d58a1505d58a110bbaf00f1bfefc0d0919,.raw 20 0x8e40c489667ca36b249c90a868e40c65304db5a46a37c7ca367ca368e40c8e40c 46 0x98190240e81e02301e6d02075f2190d81d00b01a0f8060c0ce82a04c0c8280aa2882270de1966c01501e6d0140c,.diag 0xa4420,.raw 21 0x100000800004000025221180200800004000020000100000800004000020000100000 30 0xaa28824020af0fc24028eda1d028eda1b028eda18028eda14028eda120c,.diag 0x385f4]⟩,⟨205650,0x1b90e0d,0x1000510431120,[.raw 18 0x15306df3ba3082cd2aa308254c1b5f0c54c1afe5e13b784edecd2aafe5e 60 0x9c5d72e608627178eb32521cbce24138bae2302d1c01901a59e1875b6172fe81675b61505fdc614071702962701c0d41d6888190598ec0b54e2060a,.raw 18 0x170ab6cddf362f334c692b55c2add1597456674d39d34e74d38c81e3207 50 0x7ba2913872602fbd82541b21d018ede1968881826d60d0685b80b1001992b1df12801a3bd250382dc241adc200685b80a0c,.raw 19 0x4000080001000020000460ae80001000036152400008000100002000040000 56 0x1c1ae230203e1ff2a06a3a9280cc6d2244ef7f42302ec80ca2246a598202392cc1e2392cc192392cc1720d1a21602c1aa142392cc135919,.raw 18 0x1aaa6985122af8e3f3a6dc46aa9a61446aa9a1e786aa99aaa68abe26144 34 0x8c5ae2418ce1b33aa182eaa1418ce120a33aa1d1adc1b0580141adc1204c48a090a]⟩,⟨160,0x1442ef6,0x5114001030211,[.raw 8 0x86777722ea8677868686867777 27 0x32b132a1d2605d52503f4231e1c01820e06d2090a116424031804,.raw 8 0x9839399866ca39cacacaca3939 44 0x7d2e14f32d662b7029058a2506a02302842005bc1d3215321303a40d19b20c4619012619253223131832070a,.diag 150,.diag 50]⟩]
def pts : List (ProductTerm t7.length) := [(0x3fa4a8e61,7,10),(0x2794f133,7,12),(0x1334cbd1,7,21),(0x2a3db,7,39),(0xeb44b46,10,27),(0x9163064,10,30),(0x99b7de3,11,21),(0x580ef15,12,35),(0x7fb1dc,12,40),(0x799ee0,13,43),(0x1485aa6,14,43),(0xe31819,15,43),(0x8cefe3,16,43),(0xdbd949e,20,35),(0x109364d,21,25),(0x13eafa8,24,24),(0x2be5605,24,25),(0x4b5b83,24,39),(0x898144,24,43),(0x1c53802,29,32),(0x5f06abe,29,36),(0x3d4f292,29,40),(0x51b83d,29,43),(0x32d6b5b,29,45),(0xafd2ed8,32,34),(0x4b4f7a,32,36),(0x6d1343d,32,37),(0x44c946,32,42),(0x1ed3ef,34,39),(0x112dec7b,34,40),(0x2ba3bd4d,34,45),(0x19386e0a,35,37),(0xf4a19a,35,42),(0x647e529,35,45),(0x11d04885,36,37),(0xef0b42,36,38),(0x54c353,36,39),(0x18d9bf7,37,38),(0x6e633f,37,41),(0x1063f1cd,37,44),(0x11b95eeb,37,46),(0x82dbf,38,39),(0xb02815,39,44),(0x6c54d7,39,46),(0x3434da,40,41),(0xc72a531,40,44),(0x42ca7f25,40,46),(0x134c7b,43,43),(0x32d78ba,43,44),(0x47032cd,43,46),(0xc7dc1f7,10,37),(0x2bc6cd,10,39),(0x4278a46,11,40),(0x20d9b0c,11,43),(0x1d96c03,12,27),(0x12cb65b,12,43),(0x77c3632,13,40),(0x1c11cd8,14,37),(0x1dfe04,20,43),(0x134caa6,21,35),(0x14b6ed,21,38),(0x26bd6f,24,40),(0x8a9a5,27,32),(0x2a3859,27,39),(0x1082766,27,45),(0x1ab418,29,39),(0x90856,29,42),(0x1792b80,30,36),(0x8c0c84,30,37),(0x6dbd22,32,39),(0x5b6505f,34,36),(0x3714099,35,36),(2073,37,42),(26382,38,42),(0x248027,41,43)]
def sqs : List (SquareTerm 13) := [(0x4faca3,![1,-2,2,0,-1,2,-2,-2,-2,1,2,4,-3]),(0xc327fd,![0,1,-1,0,-1,4,-3,-4,0,0,3,4,-4]),(62147,![59,43,-33,17,-47,10,-46,193,63,19,-188,-256,212]),(6886,![2,-90,67,-47,59,17,-143,-256,90,186,79,158,-226]),(97464,![3,26,-22,-45,-13,13,16,6,-23,64,-5,-10,9]),(0x492d56,![4,3,-2,0,-4,-3,-7,-4,1,2,16,9,-12]),(0x20e24,![16,10,-8,1,-16,-11,-28,-18,4,7,64,34,-48]),(8808,![27,-105,106,25,-38,33,-164,130,-51,60,-197,-76,256]),(0x4a299,![19,22,-21,-5,-15,9,14,-64,6,17,12,40,-28]),(1547,![14,-24,23,254,-59,-157,-137,70,-104,-154,256,145,-132])]
def scale : ℕ := 0x10327306e26a600
def width : ℕ := 107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t7 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N7

namespace W22Vega13.C04.N8
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t8
local instance : NeZero t8.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5f062fe,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12c02012802]⟩,⟨432080,0x1477026,0x7601501410032,[.raw 20 0x7fd217fd217fd21802df802df7fd21802df802df802df802df7fd217fd21e94f1 13 0x5df2c020d92892c0d97e82804,.raw 19 0x3f1f357a8f086bda8ccad179cc65eb0c16d684a129dcbae398cbf3197a185b 68 0x17f02917e52705fdb22502a8d22401e9a61d02a6180189fc1302a61243b40d04a5920c0bbe0b161feb2704f19e2502c0da2406f6962302a6157996145fbc0a09e2bc0710,.raw 19 0x44fa071121a448227d044fa089f40b60a280043889089f4113e8227d038890 56 0x1697ec2e26c02a70a4270f8580252cafd82449dab0230381801903818018038180122dd0d00b0f858007051702e0e8224fd0140983800a06,.raw 20 0x89bf87160c89bf851000c27f089bf87160c89bf87160c89bf889bf889bf87160c 30 0x19bfc1d019bfc1b019bfc18019bfc120280a0090a0e97f824019bfc1404,.diag 0x5f2e4,.diag 0x2713c]⟩,⟨640,0xa2d204,0x1006540131200,[.raw 10 0x88c23085554b5430854150543d0c2308 34 0x524581801c80c0609972d302b2b2a07e8251198230390200a1c03901b03c20e0a13,.raw 10 0x2388e2388e3008e2385c3f05c1708e238 32 0x426642501c82306058a2d1a2b2429018c21281d2819039018280f01c80d0513,.diag 440,.raw 10 0x20080200e2ef580200802008020080200 19 0x38b2402311d311b31183114311202ac09020d,.diag 40]⟩,⟨50050,0x18516cd,0x5110100431120,[.raw 15 0x47e88fd11fa2b7956f28fd15bcab7910d48fd11fa23f410d4 41 0x2ae2905feb4256e9e1e0182d01d0182d0196e9e146e9e1301acde100198ac0d07130f852e02e72704,.raw 16 0xee16399e399eee162a94fd2093da84d0ee16399e399ea2e493da 39 0xf852e01c3c12d07e92b049b2601d2c6221e8a0c0c4d270f8525248c19248c182a8e0d1e8a070c,.raw 16 0x5cb95cb95cb95cb95cb95cb9b6f5c5ffa2d75cb95cb9b6f5fd13 48 0x2e72703ce2601b4bc220629b42d02e22a1cdb283cc6255fda2401999023049c1f07d41d189c1903ea163215049c1318,.diag 3850]⟩,⟨12950,0x254c7e6,0x1000650141320,[.raw 12 0x750750750750750750750750336750e8ae8a336 39 0x3d92702c599253fcc1e76c21d76c2193fcc143fcc1376c2103fcc0d028494031215252b152704,.raw 15 0x3fce8001000200040008001000200040008001ca5a0004000 28 0x320c0203832a37e92507f4211ebc201e1b08921a1e9e181e9e0e0311,.raw 14 0x797e7ef9fbba9d2b91e5f9fb1d97e151d9402bcb07e15 50 0x79d2c3a276f2615d72531ce241cf42302f2190eba180e880c0e8807140baa2d1526089a252788230fd01d01d20e06a00d0e,.diag 12900,.raw 15 0x4000800100025aa6742800100020004000800100020004000 24 0x16d4240237ee240a8f1d0a8f1b0a8f180a8f140a8f12020d]⟩,⟨4440,0x1e4699a,0xa910810765432,[.raw 8 0x67676767676735999999999999 26 0x322e192d10e12c10af280a1f0a170a160a120a0e121925322204,.raw 14 0x1f947e51f94817205c7e5205c81720c080a9f62c2e9ff8 46 0x642c032719250604ba290483270197872512bc1e01dc1d01dc1c01dc1901dc1712bc140f841303b81110e00d0b19,.raw 13 0x132e9974cba65d32e9974cba65ccd266978a99a4cd2 24 0x6ae250201de2a04d02111ac2004d01a11ac1811ac0e050d,.diag 4220,.raw 11 0xd21a4348690d21a43486972ee5dcbb9772e 24 0x1de2604d02111ac1d04d01a11ac1911ac0f050d06ae2502,.raw 13 0x80d406a036fe778f406dfcf0af7f3406a03501b7f3 30 0x79d2c25272526079d2521902309ea1002f20d0eba0302110ff32e642304,.raw 9 0xe0d4332edda666a1c0e07033199a8 26 0x10fa2401de1d01b61b01de1801de1401b2120c3224281b2c1206,.diag 4220,.diag 4420]⟩,⟨241100,0xa8140d,0x5001041310021,[.raw 19 0x2f9db958132b025913dcf9615f3b6c89ee5c8f9ac119e1f798b9f51949ac11 52 0xed22902f6b52519da190193fc1710a01001b2f40d0c35db2e05e3ec2d3b982b4a9f27028ab42501c9fa240d91d22233b41d0211,.raw 18 0x146e1cab772add41a7edd85baa6d069fc771e7d09b97ad73ff4cef67d09 55 0x3e3fe2e0ee62b11de2744f92506ada42319da1906c7ba0c0e03b4c32d42cd2c02be2702d52615be2307c3a42212861e781d05ed9c0712,.diag 0x1f270,.diag 0x3962a]⟩,⟨642200,0x5bd169,0x6110100541320,[.raw 20 0x7c42f7c42f7c42f8de374dd377c42f8de37cdf37606ad8ddd38ddd38ddd3606ad 55 0x689ac2c3bac295b892711b2fa250c92d82403fd881d02b6f81801c6901701d3f00d04b4880314029a842e28af270299d2251082802308,.raw 21 0xfd21c6c79a363cd242a08fd21c7e90e3f487242a08fd21c7e90e667ad214568e5fcc 54 0x4c2f42d04c2f42c08ac260603fdb82b06a2e02a31dffc2807c5d8266fc7d82501e7c81b13f3981a01e7c81501e7c81101e7c80f0b15,.raw 20 0x9e1b35b4f35b4f39e1b34161bd3ea360d3b46e63ddab179f2f79f2fb5467a0639 56 0x2ce972e2c922407898a2204cbe82001dbc41d0c841917b8180db9f00c1011ec290daf270ac7962523a8190388981804ae900d0db9f0070e,.raw 20 0x8115e8115e8115e8115ea54468115ee28be983ae932d22ca962ca968115ee799a 43 0x41ce273684260ac6e4250985e82318aee0220a02a1ba2e0ac6e42d36842a04c2f42401a1dc22049ca8190c,.diag 0x35cf0]⟩,⟨5200,0x1632d15,0x6115401030021,[.raw 14 0x1ff57fd5ff57fd5ff57fd5ff57fd60277fd5ff5d116027 27 0x1270204882903fd2701a2c02518b01e18b01418b01318b00d0b0f,.raw 13 0x13da2f1978d9a5489d19978f467a01d19e8ccbc65b1 46 0xdef2d452b022664251da6230ada1d140e05da0d19b20c0213022741260cd9251c902419b2230b961819b207020f,.raw 12 0x800800800256daa800800800800800800800800 23 0x8fe2402841d02841b0284180284140284120c0baa2402,.diag 4875,.diag 1625]⟩]
def pts : List (ProductTerm t8.length) := [(0x2823b81a,7,10),(0x9097c3eb,7,12),(0xa6dca,7,21),(0x8aa7dfb,7,22),(0x11c165f1,7,35),(0x10b2679f,7,45),(0x6d66ea4f,10,11),(0x18255ec,10,37),(0x1f5ddcf,11,12),(0x12d7366,11,22),(0x2298c8d0,11,35),(0xd652276,11,36),(0x28b6c4e,11,37),(0xd4d58c7,11,45),(0x54c1c4c,13,37),(0x181bdb,13,39),(0x82af045,13,46),(0x4f2c59f,14,34),(0x1b2fc7,15,39),(0x349e162,16,46),(0xd87e16,18,34),(0x362b5c,21,44),(0x16ab674,22,44),(0x1ae9f16,24,35),(0x1bd4161,27,35),(0x7049fa,27,39),(0x19eedee,27,44),(0xdbd64c,27,45),(0x68bea7,29,35),(0x655da4,29,37),(47264,29,39),(0x4641149,29,45),(0x1c4de9e,32,37),(0x412137,32,39),(0x4986285,34,45),(0x903c563,34,46),(0xef00cc,35,39),(0x7abb8d8,35,44),(0x90e044a,35,45),(0x662c7c,36,38),(0x997d7d,37,38),(0x1efbefe3,37,44),(0x101c10,38,39),(0x12a4f45,38,44),(0xeb927,39,43),(0x11de2d0,39,44),(0x1ff9a2d,43,44),(0xb8d4e,43,45),(0x17c18e7,44,44),(0x613929,2,39),(0xd23ac8,7,32),(0x820135,7,36),(0x7d8bbf,10,39),(0x37548b5,10,44),(0x3215144,16,37),(0x3f3c74d,17,37),(0x4b027e4,18,37),(0x14430d,26,39),(0x9261b7,28,37),(0x2fde08,28,39),(0xa03cde,32,44),(0x11c5d1,35,36),(0xc231a,37,41),(0x55422,38,45),(0xac23f,42,44)]
def sqs : List (SquareTerm 13) := [(0xfd44e38,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0x1e8c60d6,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0x2e2dd0,![1,-1,0,2,-1,3,-4,2,1,0,-1,-1,1]),(7090,![1,-1,-4,10,2,-8,2,12,-11,16,-2,-16,15]),(26,![87,-219,15,205,-54,195,-79,256,-9,-215,46,-28,-50]),(0x8ea39,![4,2,-3,3,-3,0,2,-2,1,-1,-3,2,3]),(1658,![36,256,8,-198,-43,-233,-51,68,8,143,-61,-146,181]),(0xa25d97,![0,2,-3,1,0,0,1,-3,-2,4,-1,1,0]),(5536,![30,132,-176,94,9,-6,45,-161,-101,256,-55,82,28]),(0x2b4ab34,![2,1,-1,0,-1,0,2,2,-1,0,-3,-3,4]),(2911,![65,-256,192,94,-42,-43,-124,178,42,-23,191,-42,-124]),(0x38735c,![3,2,-3,2,-2,1,0,2,-1,3,1,-4,0]),(0x4acf1b,![7,8,-4,-1,-5,-7,1,-7,-2,-4,16,13,-7]),(2185,![76,121,127,-256,-83,-45,-164,166,-185,-4,12,14,190]),(0x22249,![5,-16,1,17,0,-11,-9,38,-1,-25,64,0,-38]),(86864,![23,50,-64,23,-13,-2,15,30,-33,46,13,-54,10]),(3174,![116,-149,168,6,-79,37,-65,256,-187,-19,-93,-29,208])]
def scale : ℕ := 0x85399bd6eabee5901e01165a1000
def width : ℕ := 161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t8 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N8

namespace W22Vega13.C04.N9
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t9
local instance : NeZero t9.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x35f50d7,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12c02012802]⟩,⟨5680,0x1bb1b66,0x1000510141320,[.raw 9 0x92ee773b9dc49771244c4924bb84c 34 0x1d42763ec2511e01e11c61d16981911e01411e01316981011e00d09130827421d04,.raw 14 0x23398ce63398ce63398ce63398ce5cc7731f2f7731dcc7 27 0x6b9250206d42a19ad2511e02142c82011e01a42c81842c80e0f0f,.raw 13 0x2ddaf1d78e4e66e316ed78c5bbfc54a7a53f8abde5 48 0x1c82d292612a4240aa823421904b418420f0aa80c0aa807039003140bb9250a802301b02005ce1d501c500e03b00d0e,.raw 14 0x1f40848212092430207d021207d01f407d01f408482120 25 0xad0246018040bc824029c1d029c1b01bc18029c14029c120c]⟩,⟨1590,0x2062f8,0x7161051040321,[.raw 12 0x7df7df7df7df7df7df7df7df8757df7dfe15875 25 0x32702019f297e2731d82507ba1e07ba1407ba1307ba0d0b0f,.raw 10 0x24b6d64b2e6b1eedb592db592e4b92db5 48 0x15a52e03a92d05e82a05f92601a9f62505ee1d09ec1c05ee1208c21109ec0e2aca0919174b2e01fc2402f00701960308,.raw 11 0x45d2a2f1d26e8b8ba54778ef1de3bc45d8bb 41 0x7ed25782304901d02fa1905ac0d18ce0b09ec06050f02bb2e0f2602bb2504902406207e1c01a2180e,.diag 292,.diag 810,.diag 660]⟩,⟨1670,0x62a9ee,0x110100541320,[.raw 11 0x42b3f67ee15bef8570adf7d89b12e55cadc5 51 0x184cf2e69ee2d07ab290ffe2702e1a92508f42021b81e5fb21d15961c21b8133fc21036ce0d62860b5f1b01cd2570170c0e06,.raw 12 0x8006d4800800800800800800800800e86800800 33 0x2ac0b0202812a02812636c42505942101de1b05941806f21501de1101de0f0b13,.raw 12 0xc278357d1a8d443c278996ff8992a9637c27899 36 0x142604dd25058a2464223e201e1d01b61c4818640a1203c72d039a24281902880d640b0a,.raw 12 0x6f17b96f188b88b6f1a7fc5592188b6f17878e5 51 0x642e692c0327032603f4220a2f2a14a32808b8241da62305c32004e61e01cb1c01cb1a05c31901861603911301d512290f0c1b]⟩,⟨910,0x3ec902,0x1651011040321,[.raw 12 0x7648ea8ea7647647647647647647648eac78764 38 0x4e1702058a2e0d2b0d2941270cd925058a2201821e03861d01821301821002840d058a0b0519,.raw 10 0x200802001eb868007ae1a008020080200 24 0x272b0d2a07cf285b260a9425068c0e050d03862403862204,.raw 11 0x2d57b320e2dcdd5ab16e6ee63cc7374a7ad5 42 0x1cd2d072901c325039a24041d04190412680d01960b14071441280d2601c3251a20341c1a1801aa0a0e,.diag 90,.diag 260]⟩,⟨10650,0x4e0162,0x1000410131120,[.raw 12 0x2234e94e93864e93864e9223becbecbecd4fd4f 50 0x31f62d11992703a5c32513fc2061d01e01abfa1d01bff61975cc1475cc1301bff61075cc0d63ec03241908b325471f471d06,.raw 14 0x1276d72f5cbbc9db36444f5cb49db24722b48adb596d65 45 0x472616a22520b62418fb2309921818fb0c1bde070e092713c92302d4200baa1d131c47125a0e06820d02e30a12,.raw 14 0x1e9a8866219a883cae7a6a2197a69e9a7a69e9a8866219 27 0x17862401b31804258e2408a91d08a91b05c31808a91408a912020d]⟩,⟨909200,0x64f6c8,0x8701601543021,[.raw 20 0x695e3651ebb26a3ae2abae2ab695e3a9eb3ae2ab1f2f9f736bb26a3b26a31f2f9 53 0x8cce42d59f02903e727128aec2512a1c0241b981d36b01903b8a80d13a9b80b1208cce4280187c5270990e0251b981412a1c00a0a,.diag 0x42748,.raw 21 0xd83c16c1e0c88d65b0782d83c1911acb60f05b0783e475b6c1e0c88d66446b3067cb 40 0x1dcd2703d9b81204099fcc2e05e4852c7ca92905e4852801abd52621c3cd2503d9b81d12bf980710,.raw 20 0x8ef4c6e3149d36c678d474d54d800c11b64eb6fc6e3145fef48ef4c9d36c6e314 62 0x3a0b42e04a02b17b02a05b2d02817b02703de90250cb9e02301e9e020018ec01d03d3c0120caa90061605f0ac2e01d4c024178fb0225ba01d12a1c0070a,.raw 20 0x7d2607d2607d260230f8f3c088b6807d2607d2607d2607d2608b6807d2607d260 36 0x1d4c02402e3941d0287f41b0287f41802e3941402e394120c1a8b88245ba01b5ba01806,.diag 0xc64a8,.diag 0xa1478]⟩,⟨9520,0xa2ef19,0x7101601514032,[.raw 15 0x3f977f2efe5e034c0697f2f01a6034c06980d2fe5dfcbe4c7 10 0x692c0224af2c25982804,.raw 11 0x4dc9b93726e4dc9b93726e0f49b93726e0f4 27 0x8e82701ccc4251de0216fc81d1de01a6fc8196fc8100f0f142702,.diag 9320,.raw 14 0x2e13382ee1347cd243b84cd39da351df4896e13b84d1f3 34 0x12a1c902850230e200e1940880b08f4060e1fe12e03ea28322409a62204160a140c,.raw 14 0x1ac67baa41268c3f109049eea6b19e2c6b1a4129049eea 29 0x2824261d261801d41403dc120a24f02403b61d03dc1b03b6180288140a,.diag 2380]⟩,⟨139600,0x61559e,0x6101001543021,[.raw 18 0x1b68a5d539e75e6c06379e872aa1c9aed9b11c4367b741dec68d919c436 62 0x23942d10d32703a5d72513922406b41d03ea1908861201acf20d01bbf20b1272882e63832d01f89f2805fc270498dc2402c7de220886202b861d08861b12,.diag 0x1a036,.raw 18 0x16677599deff73599dd6677bfdcd6677599df73a954966eb55bad555259 31 0x148f2501a3cc12040398fe2e05ba2915e826048d992501a3cc1d06b1fc070c,.raw 16 0x6f0d9393a9d758c9b049c68d3f33c36d58c9b049c68d6f0d58c9 65 0xee3e62e09fe902d42cb2a42cb29208fc32813fca024619cc4230599ee2004a3c01c02f1881a07f780130599ee101d1916a22e02ad2601a8e02223801f0bbe180a,.diag 0x2049a]⟩,⟨196650,0x6c80fa,0x1001016540321,[.raw 19 0x3de7c8648d0c919ef3e3de7c7bcf8f79f1ef3e3de7c7bcf90c91b99383de7c 32 0x21c2170203ad2b1edd291edd270598e72529ac2129ac1a01a7ca0b01a7ca0a10,.raw 18 0x25bbeb95c25f747cf5b8c0a96ef9b8dac096260a096efa5bbe2efb05c9c 53 0x3db2d12c72a67f42819270e8c260680952535cc156c9a0e7db2061203e82710e42603989a2402cd9a22288a1d26cc18028bfc0b0e,.raw 18 0x1a9b8d6aebba7368d6422b06a6e35ab908af6d95de856c6fb57c16121f 54 0x1b38d2d01b02923c62503f8d82418a61d35cc1901a8a41801dcd00d028bfc0b12402a02c4b525018ffe204cd21c05801401f2fc0a0c,.raw 17 0x12b16995a4cad1a6c8d364958b10852ba2cd36465e34ac5a656932b4 63 0x20fe892e11efc02d4db12a17f5aa280ef9a42317c8e6220d98ea200d98ea1e0a9a961c03d0a61a0ccfda194990170d98ea12181b5fa82c02a2d02203861d06,.diag 0x27100]⟩]
def pts : List (ProductTerm t9.length) := [(0xb61cf9a,7,10),(0x234cf4ce,7,12),(0xb011ce,7,22),(0x950dd5,7,39),(0x187954fd,7,46),(0x274fac3,9,46),(0x750b58a,10,11),(0x1942c2,10,35),(0x232b9c2,10,45),(0x97fbaba,11,37),(0xd7e2d14,11,40),(0x15d0bb13,12,37),(0x1c4ca353,12,45),(0x286f384,13,37),(0x4dadacc,13,40),(0xa1ae0,13,42),(0x6c79b5,14,44),(0x2616570,16,37),(0x9f65b4,20,35),(0xf28ea,24,39),(0x4c06711,24,46),(0x22ad9c,27,39),(0x919754,27,46),(0xa53916,29,35),(0x12c7c2a,29,37),(0x403a99,29,46),(0x251784,32,39),(0x2c0a64b,32,44),(0x7c6c495,35,36),(0xa8342,35,39),(0x274c65,36,38),(0x10812dc,36,45),(0x348169a,37,37),(0x4c1ea1,37,38),(0x6633b7,37,39),(0x3e6123f,37,44),(0x4a4711,37,46),(0x54ef5,38,39),(0x24cc70,38,44),(0x4758d,39,42),(0x14e29f,39,44),(0x21d12e,39,45),(0x10c6d0,39,46),(0x931c4e,43,44),(0x11d153d,44,45),(0x7ab512,44,46),(0x12357a6,11,12),(0x4a7a1b,3,31),(0x2b6b70d,3,35),(0x8d7e39,3,36),(0x428d759,7,36),(0x1017f70,11,36),(0xeface,11,42),(0x1ef9af8,11,46),(0x276567c,12,35),(0x192f94,20,45),(0xa8f89,21,44),(0x2cf4f,29,42),(0xc103c,29,45),(0x294fa,31,39),(0x13235de,34,37),(18128,34,46),(0x155c77,42,44),(0xb92e3e,45,46)]
def sqs : List (SquareTerm 13) := [(0xfe2864,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0x1fd71,![3,-1,-11,13,-1,12,4,0,7,2,-16,-11,5]),(13217,![25,21,-64,-3,28,-4,37,-22,-47,48,34,-7,-32]),(1497,![132,126,82,-256,-63,-235,-1,145,-184,-85,125,93,169]),(87542,![3,-26,6,29,6,-3,-17,64,-6,17,-14,-53,37]),(19395,![13,53,-64,25,-9,27,45,-41,-47,61,-38,-34,24]),(0x7c6fa,![5,-2,-2,0,-5,10,-11,16,-6,6,6,-13,-1]),(0x54244,![3,4,-4,7,2,1,-4,-9,-2,0,13,2,-16]),(2096,![147,160,-176,-38,-74,-12,27,179,0,74,-51,-256,56]),(0x12cf893,![1,2,-4,0,1,0,2,-4,2,0,1,1,-2]),(882,![55,102,-256,25,65,12,148,-237,107,-32,87,41,-135]),(3930,![125,105,23,-136,-80,-140,6,36,-255,35,256,146,-46]),(1474,![131,-115,103,21,-91,-6,-19,256,85,-251,-102,-20,190]),(2048,![61,220,-111,-115,-78,11,93,33,-161,189,-253,-223,256]),(778,![6,134,231,-148,-41,-171,-66,-74,-256,-98,72,173,79]),(33455,![22,31,-38,-7,-17,23,1,-64,19,-3,13,38,-36]),(4215,![25,40,-50,-4,-18,33,-20,36,-31,29,22,-64,-8])]
def scale : ℕ := 0x5a1e999c0db5be93900e5f68a14c55e1b00
def width : ℕ := 187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t9 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N9

namespace W22Vega13.C04.N10
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t10
local instance : NeZero t10.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0xa913938,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12c02012802]⟩,⟨122400,0x3f8f89,0x6110100541320,[.raw 16 0x89cc89cc89cc89cc89cc89ccd97c89cc5d4489cc89cc89cc5d44 35 0x184e82d702701928c2515a0216fc81d4fd8196fc8100289d0031001e427019fb00604,.raw 18 0x2000080002000086c35e4f380002000080002000080003de20800020000 37 0x368d24021cd82b06a5250cca23029cae2020bb1c1bb71a02a1b21802bfab0e09f889000313,.raw 17 0x1361f43e721f3a6c3e7a86f807a1f3a9e0d9eb6121921f3be01f8c73 58 0x63ce2e0bfa2601c79c251ac82440b52027ec1d02f3f00c01c79c0a1001c79c2d179f290398b32501e1e4222d94190ece18199e0d05e7e0070211,.raw 18 0x1f5355fd597f56a5061a7ab7d4d70dc6a58fa731678bc97f567d4d68559 52 0x63ce2c05e22776c72404d5d4222f93200a59882e02932d01c9af28028d2619992501f1b4230af81d68b01923d01503eb82060215,.diag 47600]⟩,⟨3640,0x29da4da,0x7106501413021,[.raw 12 0x7743147ac9c8a98774559aa7314fa8ceccec314 49 0x1bac2d15295427278d25018fae2444f42313ae1d09a6191aca0d5bf00b0a1502de282a2705bc256824772201e014380a0e,.diag 420,.raw 12 0x800800d40800800bd86239dd800800800800800 50 0x23942e639c2d02c82b01a42a40882801a4270286c0240386d02322fb220ce8200ce81d26b812191903dd220ac00a07d80706,.raw 12 0x80080080014ceb49a0798868800800800800800 40 0x63832e342b03fb2a0a94280a942508902027ce1d1fbe1827ce1451a00c19150db424682203a00706,.raw 13 0x12306e848c3810dd09183742460dd06e848c2460dd0 14 0x4b02e0204b02d08e00a13d80906,.diag 1400]⟩,⟨10410,0x1e44cc3,0x5110100431120,[.raw 12 0x53725d25dd11d11537d11d11d11d1125d25dd11 49 0x5ce32d07fe2909902702b9ef2502e82105da2005da1e28801d05da1505da1347b4102ae80d72ba060a1b07ed2801921704,.raw 14 0x32c45c49712a798844d76a10860aacd42111712e2d29e6 52 0xee72e34260b87250df42413f62207f22001d21d03921806960c1dce0a140ee72d08ef2511de2403fe190196180ad20d0696070e,.raw 14 0x214468f1a3c9579e568512e3cdc6a2707959a3c851255e 52 0x48d2c15271fe62202e8200801d72a01c4ff2829ff2404b5da232ba52057f91e458d194ea0174fc61508b31457f91309d90f2519,.diag 790]⟩,⟨2550,0x3971aa,0x6151001040321,[.raw 13 0x107d7c1c1f5f06f8383ebe0e0faf837c1c1f74e6f83 37 0x7d2e02372b028e29028e274be425099c1e04a619099c14099c1304a610099c0d15be0a0b17,.raw 12 0x804804804200dfe83670a8f48048048047fa7fa 49 0x60f02d472b02972a09fb2807c72601b3d82528a81c02a21b03ea1503ea1133e60e07e80914190bfa2401f022020f320708,.raw 12 0x98237e37e98277ac48478b8ad74d74c7a28e388 42 0x7d2c052701fa2508862407de233420038e1d01a20d05c60c12192603f925048823028218321705c6070c,.diag 2300,.diag 760]⟩,⟨600,0xc02cf7,0x104301011021,[.raw 8 0x272727efef27efefbdbd2727ef 30 0x212b5d295d270b2614f3251e1e1e141e1303b81003d60d0b15012a642804,.raw 10 0x272902725e3d09c9786a9aa6aa729c978 21 0x192e012a642806642c042702ac24321d32180a140c,.raw 10 0x3133b713d14edc4cedc4ced3b713c4ced 13 0x2932e0202932d04a60a320906]⟩,⟨34100,0xee6185,0x1001876540321,[.raw 16 0x38d89760976056ec9bac56ec976056ec6d44b204b204b6506d44 44 0x3c942d04e82925e82508cc2201dc1901dc0d3c940c78a8031002f6273d822508cc240c84200c841f0de01d0c,.raw 13 0x129494a4a5252929494a4a525286dc94a4a525286dc 36 0x2dda2c01a02a3c290bdc2801dc264cfa250dcc200dcc1b0dcc180dcc150dcc11163c2702,.raw 17 0xf33d8727c393de67b0693799ec1a4de67b8bc78349bebe5f5f30693 44 0x13ab2d038c170423a92906dc9e250194aa2102e19a2045ce1c098e1a179a1902f8b41845ce0f03a6e80d0f15,.raw 16 0x84158faf8faf712d87f38415145deb35787b7cc788618415787b 46 0x7a72d12f42816ac2301dc1901c89e060a3a812c792901d12726d62408a1842212862005941d06f01005940f0513,.diag 33550,.diag 26400,.raw 15 0x4aa895512aa1fbe55d495512aa25541a3895512aa25541a38 31 0xc8e2e24aa2c3e2a24aa287afc24189c1d189c1804ec161001f82716ac2404]⟩,⟨560,0x2d5648f,0x160105431200,[.raw 10 0x23160ae08c5828c6408898260bb28c631 49 0x1af2e01af2d072601af2502de241e2202de0b020f01912a4b280327019d261e8a2502ac241e1d05da155a0e1a960a1415,.raw 10 0x2e759966b9d66b9d6659b9659966b9ee7 39 0x4d200218ab2e18f12c02e52945dd251c1f1c1b541a09c2191bf21838170a961438131cc60d401b,.raw 10 0x2008020080200802a0e42008020080200 20 0x1a0220250231020101e10171015101301a0050e,.diag 210,.diag 210]⟩,⟨45150,0x15d6e26,0x7106501413021,[.raw 16 0x7ba144817f21474bf4df7ba166f59e153f77ddf3bb7fbb7f3f77 63 0x6ddaa2d13ca2911f1270b9ab025018bba2410e7fa2304a7a01d01f1dc190686f60d16f3a00b191501aca22814d62702bfab2506e3f2246ea01423800a050d,.diag 4578,.raw 15 0x40008001fa7a0004000e1808a5aeb54000800100020004000 52 0x45ab2e01e7eb2d06c02b03a02a01a2c02803a02704f2962407b796231eee2220c02020c01d61c01205193aea227d9e0a61c00706,.raw 14 0x1d7b75edd7b75edd7bc68d8718a162858a162858a16285 48 0x7d6cf2e04842b27a72a64e42819fde42450d0200389861d02b8b6180389861406a6a00c14150585250a8a2228a80706,.raw 17 0x11a2b72eac73d726d2e5d58d15b97563456e5d572eac68ae3456e5d5 19 0x37902e02e52d04799f2e01adca2d02e0de0a06,.diag 17640]⟩,⟨81900,0x1758162,0x8107601514321,[.raw 18 0x228ed719f6327f719f706698a3b60403999cd7123999ce28ed8a3b57123 48 0x3dc32d01c42902fe2701ddbe250196b22327b01d12cc1936d80d01d8820b123dc32805f02702bff62427b01413920a0a,.raw 15 0x10ee21dc43b887710ee21dc43b88776f12de25bc4b7896f12 26 0x6ad22c0cc0252ad4202ad41b2ad4182ad4152ad4110e5e922502,.diag 9450,.raw 16 0x80008000f17a80008000d87a50eeaf1280008000800080008000 51 0x19802e53fe2d02ae2b01972a3afe2801972701e2fa2402d8f62317ea220be6200be61d23b212185e922201e2fa0a01b0fa0706,.raw 14 0x19d7675d9d7675d9d7f1a4b63a12d10ddaff6bfdafd10d 51 0x2c5cb2e0fab2a39e82809e984240988200199ae1d0190a6185d86140294c80c01b9f80a041501c1271cf4251cf42245920708,.raw 18 0x2313873b223138c3ad1cec88c4e1cec88c4e1cec873b2231388c4e1cec8 17 0x62b82e0201ddbe2e02bff62d04ffec0a06,.diag 31500]⟩,⟨312000,0x863a0d,0x8107601514321,[.raw 17 0x55a17841bc20cab4218b17841bc20e5ae6f083c5b2e2d9716cb8b65 53 0x2dd2b239f2927ea2706c8e9256bb62428bc2130e01d3dfa181ba2173dfa143dfa131ba21056aa0d1a019af12503afd2233dfa1f06,.raw 17 0x1367c9b3e4d9f26cf9367c9b3e4d9f26cf83ed49b3e4d9f26cf83ed4 45 0x15a49c2c0392a02a6cfc2915a49c2803ff9c2670f7bc25059e801b059e8015059e8011059e800f0b1509f42702,.diag 77350,.raw 19 0x49c426f59d7b7d0efbd71c1a93884edefa4e2135db4802c1005824e2135db4 62 0xed9b92e079de42d5a852c22d02a079a2902ee822534ddce2301b9c6226fbe207cb01d028ee418031703e12903cd270af9c82418b0195bb414069da20a0c,.raw 18 0x2aba41d5b9d3d2aae926eb4c9610387eba2518a30ba2532584a2a88ef4e 50 0x2deb22e0e822a3cf82807a82609ffd824018c941d058a1801f3e00c103cf82d79f02579f0223dfa18018c941401f3e0070c,.raw 20 0x8789b787658789bc4a25787658789b787658789b78765787658789b8789b78765 18 0x1f19b2e0207d1c52e09c2e02d1385c00a06,.diag 70850]⟩,⟨3900,0x1815bab,0x8176051040321,[.raw 13 0x10e9874c3a61d30e9874c3a61d2f597acbb0fbfef59 32 0x32b01c8250403a72903862768d82512a41e12a4140fda1302ca1212a40d0b11,.raw 12 0x800800800800350800800cb0800800800800800 36 0x10ff2e04f32a0588267ec82543fc240aa82106e61d118e1806e61412e00e0a1509b02302,.raw 13 0x11ba3e21f10f89bb08dd1f12375890c4862412a8954 37 0x642e042b0c2613f623282103d61d2816500e03ae0d039003141b2606eb2513f62403fe1808,.diag 1200,.raw 13 0x104b7dac12fde2fb5825bed6096fb57dac12e096fb5 12 0x4b2e024b2d01960a1da60906,.diag 3750,.diag 1200]⟩,⟨5610,0x1cb91a3,0x1000410131120,[.raw 11 0x53506a0c29a830a6a0d41f3de7bcf686d0d 40 0x78a82d1ffd291b952705aa9d2530901f398e1e699e14699e13699e0d01f0d003371504dd25702004,.raw 13 0x9f7d8eec77572ac94fbec74f8f6d10738c37573893 41 0x38260dbd2514b2240d9a23049e186e176e0f08ea0c08ea07120b270de023142006da1d6e0e02f60d0c,.raw 14 0x1ec185561558fa71a97b061557b060e7839dec17cbe155 49 0x2932d0aa82416180602ace42e28e92c0ab32a28e92801d12604aaa6241ad22178a81d44e0181ad21778a8141ad20f3219]⟩,⟨74500,0xf6c0e0,0x1065410131120,[.raw 17 0xd8ae9f4c453324a7314cc6c57453313ceb582e22cbaf79fc1d72539 66 0x12a92d12a92c0bce27019bbc25028dc424028dc42328e21721b81602deda03021378a82d04912902d9270190260186e22501a28e240991203f851d20b60d53cc0b14,.raw 11 0x5bcdd9b82de6e0b79bb3766ecdd9b82d85b 42 0x2c7ad2630e4b5250799c4211adba61d0799c41a1adba6190191e4181adba60f0191e40d3c1302b72002,.raw 16 0x45e4a40d60abc37fcdd945e4cdd97a0a8a777a0a5a9860abc37f 43 0x1fb92c6c2702a3822418d71d23b2181afa1404921008a40d1043b12e352b02d92a29e62804922006c91d0c,.raw 15 0x1391d8de4e47637ec6f2723b1bc9c8ec6fd8de4e449c8ec6f 17 0x1ca932e02a3822d04c6840a0658ef2e02,.diag 50700]⟩,⟨1200,0x162b7b5,0x6110100541320,[.raw 9 0x100804020100807220100804020100 42 0x8cc2e11982d03d02902f8277ad42509b01e03b81d03b81c0ce81409b0130aa8100ce80d211901c80602,.raw 12 0x7c97c97c97c97c97c97c97c98c37c9c797c98c3 34 0x5270205d52c412a05ee280fd02506962001961d01961906961801a00f06a00e0615,.raw 11 0x60956eaded29bdd3ef8dbfd7337aadf36d73 43 0x7d2e0e2601fa2501fa2402ac226420321d01960c01fa0a1202932d062901c82564243c1701820d0196070e,.raw 11 0x3f0650ca2754227e179388422844ca211422 45 0x7d2c012603c2222820081a2a0fb728292705bc2414da2303812002f71e0789197d1501fa1401821301f5120d19,.diag 150]⟩,⟨1520,0x2f05175,0x1000410131120,[.raw 8 0x15d874d8d815d815d8791574d8 39 0x62b1c2707de251e211e20741e01fd1d02f2191e16019214741302f21001920d031b322e131d04,.raw 11 0x1a3cb1af2be234347960d1ed027e68f5e658 48 0x642e132603db2509c42405f823261902cc18260f05f80c05f8070215022701a02503a4232c2001c51d140e6c0d640a10,.raw 12 0x7d0848848924c6c7d08487d07d07d07d0848848 31 0x2d42418180428e92e01d12a4c2943982405f8210ab21d0bd21810aa141911]⟩]
def pts : List (ProductTerm t10.length) := [(0x43a40fe6,7,12),(0x7a309e,7,32),(0x3ee93dc,10,35),(0xca58f02,10,46),(0x5be422b2,11,37),(0x602a492,12,31),(0x4ae1a18,12,36),(0x3287d89e,12,37),(0x848b95a3,12,45),(0x5703a2aa,12,46),(0x3e291f,13,40),(0x2701936,16,40),(0x349e14,18,37),(0x23d09b,21,39),(0x7a15ee,23,37),(0x3f3a6df,24,35),(0x2181795,25,37),(0x6b1799d,29,35),(0x41a0bf,31,32),(0x16eff1,31,39),(0x66dee4,32,39),(0x139ca912,32,44),(0x41a8bc1,32,46),(0x2697565a,35,36),(0x12da459b,35,37),(0xdf29a8,35,38),(0x1a7b2f5f,36,37),(0x1e8040c,36,38),(0x9bb4ab,36,39),(0x1cb52d05,36,46),(0xaa40b4,37,38),(0x2609089,37,39),(0x3544a9d5,37,44),(0x5b61fc3,37,45),(0xc8a1c48,37,46),(0x53ce9,38,39),(25021,39,39),(0xbfe9a,39,40),(0x1f71f3,39,42),(0x187b05,39,45),(0xaa561cf,40,44),(0x1156824,42,44),(0x10fc92,43,44),(0x8e71f0,3,45),(0x5f996f,10,31),(0x804105,10,45),(0xe7501b,12,35),(0x3e2388,13,35),(0x16fc916,18,36),(0x9db53c,20,35),(0x574bbf,23,35),(56153,23,39),(11074,38,42),(0x245d8,38,45)]
def sqs : List (SquareTerm 13) := [(28309,![17,-13,41,-47,-6,-14,-4,17,-33,-24,-40,25,64]),(0x75075,![1,9,-16,8,0,6,10,-6,-5,11,-4,-4,-5]),(68178,![35,3,-42,-64,50,-27,43,-48,4,-11,-26,36,11]),(0x13a9ea,![4,-1,-14,16,0,0,4,-8,6,14,2,1,-13]),(0x148dcc9,![2,0,-4,-1,2,0,1,-1,1,1,1,0,-2]),(0x27c9ca,![9,0,-16,-6,9,-2,4,-6,3,6,5,0,-9]),(7329,![256,218,-2,-159,30,-190,-114,37,-50,-135,-198,-142,151]),(498,![91,69,-256,143,25,-92,143,-20,108,173,-156,-96,12]),(0x3b9754,![3,-4,-3,-1,3,14,-7,13,-10,1,-7,-16,11]),(11431,![200,34,-256,-34,82,-57,216,-252,53,50,-163,206,-28]),(65574,![24,32,-41,-1,-10,14,16,38,-1,9,-29,-64,21]),(191,![83,-23,104,-185,-1,-80,-44,46,-172,-6,-115,92,256]),(0x46c9d,![6,-5,-64,16,42,28,33,-48,3,32,-45,7,-15]),(0x24d4aaf,![1,1,-1,0,0,0,0,3,-1,1,-4,-4,4]),(0x3689d,![2,2,-4,1,-1,1,-1,14,-3,4,-14,-15,16]),(0x2e1c2,![10,9,-15,6,-5,4,-2,54,-12,14,-56,-61,64]),(2310,![80,113,-88,61,-112,9,-54,-49,-119,210,256,12,-222]),(0x3b166,![30,14,-64,-17,31,18,31,-33,17,-9,-18,-5,-14]),(0x10ff8f,![8,2,-3,-15,5,-5,-3,-15,10,-12,1,16,-2]),(13591,![192,160,-256,-58,-34,-41,59,-33,-96,213,69,-25,-80]),(2694,![13,237,179,-192,-256,-96,-130,146,-93,-71,135,-16,119])]
def scale : ℕ := 0x1efc243117af13ca21cb1ef37279000
def width : ℕ := 171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t10 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N10

namespace W22Vega13.C04.N15
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t15
local instance : NeZero t15.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,94076,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c020b06012c02]⟩,⟨2,0x255b4,0x1102111000,[.raw 2 0x3f5f57f 10 0x12c02012d020c020b06]⟩,⟨2,0x2a444,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12c020c04012d020b04]⟩,⟨16,0x24e00,0x111401030211,[.raw 3 0x6276c76d89 21 0x12b01210a2001150a0e050b470232000b11011802,.raw 5 0x165acf5b2ed6b596b 47 0x12619253223161d0a0d28090a0d02982f502d082602e82504b524201e20193518019017201101d00f05d00c019b19,.raw 2 0x2a7aaaa 8 0x1090f0804012402]⟩,⟨450,0x31704,0x1650410131120,[.raw 9 0x55acd66b2912ae2d0fef43957178b 41 0x732f03274b256424141f0617321404131e12180d01a00c500b14081a192c322564230a202a1d1e0d0c,.raw 8 0x5eb8b8b8865eb82c862c5eb8b8 22 0x732e192c5a241a20241a08180a0f480d10121d0a0e04,.raw 10 0x1ec87a1e9434a7b21e7b1ec7b1ec87a1e 17 0x64240a18040a1d0a1b0a140a1201fa080a,.diag 50,.diag 50]⟩]
def pts : List (ProductTerm t15.length) := [(0x62a96,0,13),(0x50501e,3,12),(0x2c09c,3,15),(0x55e62,3,24),(0x6f57b6,9,12),(0x19e8da,9,35),(0x44cd7f,9,47),(0x283d4,10,11),(0x22882,11,32),(0x6ba3a,11,37),(0x7ee6e,11,45),(0x66434,12,13),(0x16533f,12,18),(0x4d990,12,37),(22440,12,39),(0x2710be,12,47),(35198,13,22),(0x2b75e,14,29),(0x41148,15,36),(0x4d8ee,16,34),(0x7b641,16,46),(34969,18,24),(0x19864,18,29),(0x2d08d,18,34),(539,18,38),(0x50515,18,46),(34248,20,34),(0x1b1ae,24,28),(0x11a72a,24,35),(0x31dc3,24,37),(22439,24,44),(0x22349,27,46),(74660,29,32),(51969,29,46),(0x45a65,29,47),(0x367e3,31,36),(0x3d833,36,37),(0x136a1e,9,10),(0x26762,3,13),(0x3196a,3,23),(0xfb5fe,3,36),(25272,9,18),(0x1cb48,9,32),(6111,9,39),(0x5c0e2,9,46),(47712,10,24),(12134,10,27),(0x574a2,11,14),(202,11,39),(0x78b9a,11,46),(94569,12,22),(1139,12,29),(17435,12,34),(31515,14,14),(0x55aa6,14,34),(6613,16,16),(50811,18,20),(491,18,39),(68838,18,44),(7994,20,28),(0x580cc,23,34),(0x2c24a,24,45),(80140,28,29),(0x1aa8e,29,35),(86299,29,37),(151,29,39),(0x18b08,29,45),(0x1923f,34,36),(300,3,10),(2294,3,16),(712,3,18),(91010,7,12),(2647,8,46),(6155,9,28),(4030,9,44),(771,10,16),(3802,10,18),(1135,10,20),(2294,10,29),(0x92cd9,11,12),(2149,11,28),(22535,11,36),(1638,11,42),(5175,11,47),(98308,12,14),(4623,12,16),(59692,12,23),(0x2fb0d,12,24),(16139,12,27),(37697,12,31),(604,13,18),(4487,14,37),(2787,14,47),(2623,15,18),(8912,15,31),(660,16,18),(2016,16,22),(220,16,28),(2174,16,36),(4050,18,18),(59,18,21),(525,18,22),(773,18,28),(1132,18,35),(1743,18,36),(1722,18,37),(171,18,41),(10,18,42),(656,18,47),(87830,20,46),(179,22,36),(314,24,32),(14450,24,36),(7406,24,46),(88981,24,47),(166,27,28),(2146,27,34),(3114,28,36),(197,29,38),(2835,36,36),(16178,36,46)]
def sqs : List (SquareTerm 13) := [(14765,![1,-3,4,-3,1,-3,1,4,0,-2,-3,2,0]),(51390,![1,0,-4,4,-1,4,1,-4,1,3,0,-3,-1]),(12820,![7,8,-7,-9,1,-9,7,-7,0,7,8,7,-16]),(7340,![2,1,10,1,-14,1,2,10,9,-15,1,-3,-16]),(17155,![2,7,10,-16,-3,-16,2,10,-9,1,7,0,9]),(10400,![0,0,0,0,0,0,0,0,0,0,0,0,1]),(1410,![0,0,0,1,-1,1,0,0,0,0,0,0,0]),(0x92356,![0,1,0,0,-1,0,0,0,0,0,1,0,0])]
def scale : ℕ := 1
def width : ℕ := 42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t15 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N15

namespace W22Vega13.C04.N19
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t19
local instance : NeZero t19.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x8056b4c,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12e020c040530052d052c05250a23061b020e020d140b0a071415]⟩,⟨2,0x21386c8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c020b06012c02]⟩,⟨2,0x1e7a9d8,0x1102111000,[.raw 2 0x3f5f57f 10 0x12c02012d020c020b06]⟩,⟨2,0x4ef4b60,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12c020c04012d020b04]⟩,⟨2,0xd96058,0x1101100111200,[.raw 2 0x175f57f 31 0x5f30082b2a1d041c041a50185012041104102a0f040e02fc0b02b119012d02]⟩,⟨240,0xa0d7000,0x5410110301120,[.raw 8 0x86220eae1372ae8bc73b72feae 33 0x41f141d04141c10010e3c030c232c042b23251423021d2a190812040e0c0d0213,.raw 8 0xcaca7aca7516caedb14d167aca 60 0x3c3005802e03f42d692c13273c25142402d4230890221c1f041726100bdc070e1b1930052d012905251e2446230220081d0a1312120210050e040d1a,.diag 140,.diag 40]⟩,⟨4180,0x42a6e40,0x6111501040321,[.raw 14 0x20337f79fde7f79fde80cdfde80cdfde80ce033c0c9fde 27 0x111d0212e62913992702ff9f2526d42126d41a03fe1903fe101e0f,.raw 9 0x1841d0eb0984c20eb0984c2610743a 26 0x3812a02e0263bdd2506982102ca2006981a02ca0e050f421802,.raw 12 0xe600be0be31bc21f730bef73fc8f73f730be0be 65 0x209d300b2b029e2701bd882503cbe22310aa2135a4200284941d0aa81c0cf21216ac0e019efe0d3c1916842e112603a92506d22301f218220d2d8a0c31b0070211,.raw 11 0x4008010002cfa78010020040080100200400 23 0x9832401d11d01d11b01d11801d11401d1120c07a72402,.diag 275]⟩,⟨3710,0x276120c,0x1650410301120,[.raw 12 0x279a03a03cab4b3279cab279ed1279279ed1cab 57 0x64306f2a04a0274b99254088243e8e2208fe190a1808ae1728120fc6103e8e0c419e070a1b02d42c0b2b02d42505a82303821d1a0e01f60d0e,.raw 13 0xe5083b41da0c4e507284a2399d06272839420ed288 53 0x6e186a10046bcf3004b69b2e6bcf2d2ed82a119c2903cdf5251088a02362d620568c1e03a7ea1c02fce419568c1201f5e41001d71b,.raw 13 0xff88063fe2465c3c7fc4031ff100c7fc3fe1ff100c 26 0x4ba24041404148a2402f31d02f31b02f31802eb1402f312020d,.diag 1230,.diag 1210]⟩]
def pts : List (ProductTerm t19.length) := [(0x1089d5e2,3,15),(0x6afd434,3,18),(0x144b1934,3,23),(0x109e9fe96,3,36),(0x21d64f0,3,38),(0xda50a11,3,44),(0x213a0595,3,46),(0x7880d081,3,48),(0xa45fd378,7,12),(0xae8a6f2,7,13),(0xc6a88ec,7,23),(0x7a601c4,7,31),(0xa8ab84e,11,18),(0x22293c,11,23),(0x1039779c,11,29),(0x89c0de07,11,36),(0x587f3255,11,37),(0x379ca9b,11,39),(0xdd1d3ed,11,44),(0x3a005791,11,47),(0x4b152aa7,12,37),(0x639f80e,13,24),(0x74fee25,13,37),(0xa35cb6,14,37),(0x642ad7,14,39),(0x1e0e2,15,24),(0x21cbae8e,15,36),(0x18fab3c,16,34),(0x2dd70ec,16,37),(0xaf58895,16,46),(0x7bf5676,16,48),(0x1c5f43a,18,18),(0x182f8ae,18,24),(0x16f49fdc,18,34),(0xa674d1e,18,44),(0x6923102,18,48),(0xd1578d8,20,35),(0x53732be,23,48),(0x3a61d00c,24,35),(0x3a5468a,24,37),(0x148bdc4c,24,46),(0xcf65b59,24,48),(0x930a0b2,28,36),(0x5515142,29,31),(0x3596836,29,36),(0x258bd3,29,39),(0x108e31e4,29,46),(0x10a53321,29,48),(0x5aaa47e,31,31),(0x19896f84,31,34),(0x253524e,31,45),(0x963c17b,31,48),(0x4730ecf4,36,44),(0x252281ba,36,46),(0x27bd9ecc,36,47),(0x397c3d8a,3,7),(0xe9ba40c,3,35),(0xa9e7a,7,20),(0x9558cd8,7,37),(0x3e3f004,11,16),(0x12a6c874,11,48),(0x72a8cfb,12,44),(0x205549,12,46),(0x2e0e4,13,18),(0x1b0760,13,23),(33288,13,48),(0x9991ca,16,28),(0x320d992,18,36),(0x73c16,23,24),(0x610f02e,24,36),(0xa07246,27,48),(0x1aa2ece,36,36),(0xb74ac6a,3,11),(0x40478e6,3,28),(0x5589d6e,3,34),(0xb8b5276,7,14),(0x1d7b49,7,16),(0x249cec,7,36),(0x19d1a1aa,7,48),(0xe9a89,8,11),(0xc548ca0,8,48),(0x78ae5a5,9,48),(0x14665d,11,11),(0x3f3b2f6,11,12),(0x10e392,11,13),(0x248ab9,11,20),(0x23b496c,11,24),(0x30eb7a,11,46),(0x21debe,12,23),(88420,12,24),(0x2716fe0,12,25),(0x245fc,14,25),(41195,14,45),(0xc42cc,15,18),(0x4a3d01,16,18),(0x27eeb,16,23),(0x3d2fde,16,35),(0x76dea,16,45),(0x15e78ef,18,37),(0x7d8b15,18,46),(0xb761f,20,45),(0x2ee5399,20,48),(0x1c3c8a,23,23),(0x133cacb,23,37),(0x56111,27,37),(0x1c84f73,27,45),(0x189296,29,45),(0xaa71b6,34,36),(0x3ef88ab,36,37),(0x14586a,36,38),(0x1154f48,36,48)]
def sqs : List (SquareTerm 13) := [(0xa64be15e,![0,0,0,0,0,0,0,0,1,0,0,0,-1]),(0xba5acfc,![0,0,0,0,1,-1,0,0,0,0,0,0,0]),(0x322c91c4,![0,0,1,-1,-1,0,0,0,0,0,0,0,0]),(0x17a7172,![0,0,1,0,-1,0,0,0,0,0,0,0,-1]),(0x20b255dc,![0,1,-1,0,0,0,0,0,0,0,1,0,-1]),(0x141bbde,![1,0,-1,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t19 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N19

namespace W22Vega13.C04.N20
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t20
local instance : NeZero t20.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x15665a64,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c020b06012d020904]⟩,⟨2,0x72ce550,0x1001103111200,[.raw 2 0x175f57f 12 0x12e020c020b020908012d02,.raw 3 0x4d24924924 10 0x12d012c020c06020b02]⟩,⟨2,0x239585b8,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12e020c04012d020b020906]⟩,⟨2,0x1a613ca0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c020b06012c02]⟩,⟨2,0x27fd8e0c,0x1102111000,[.raw 2 0x3f5f57f 10 0x12c02012d020c020b06]⟩,⟨2,0x20b95344,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12c020c04012d020b04]⟩,⟨1590,0x2eb67b18,0x1540310101120,[.raw 11 0x18583b1ceeab6b30b8acc2ef330a61779e2b 62 0x142a64270ed32506b42403f42309e22201c8197217561204ce100dd60c118407051901d72d05cb2c142b05cb2505942307881d019a1902cc0d03ae0c0513,.raw 11 0x3609e10a2a37b06c13c1b04286c0d82144f0 26 0x3e624281828140604ea24019f1d019f1b4f184f14019f12020d,.diag 640,.diag 526]⟩,⟨7640,0xa6ff2c0,0x6510410301120,[.raw 14 0x1fd54d414408d292d383165937f5659351020c5c862593 54 0x191f0a9b1d191801ea1479120cfd1008950b2dad03021112a42d12c72c04b82b12c72503f42303d21d2bda1904a8120e0e088c0d0815,.raw 13 0x194dca6b323754e4902be537e3f96166e015d99194d 50 0x18f12e19852d682705da2328d02201f21031e207020f642e17d12c792a0429028d92232fa22231e21d328a1201f8ea0c0a13,.raw 14 0x1ff8803200c7fe3dd07fe200c7fe1ff87fe1ff8803200c 22 0x418021dec2402fe1d02fe1b02fa1802fe1402fe120c,.diag 4675,.diag 1490]⟩,⟨700,0x8f76130,0x8761501430021,[.raw 9 0xcc66330a854ca30b64c2d965328c2 53 0x2c530032a6c297c27189c2507981d01a0181e1702ac14018213281201820e15f00c0f1b042764256e2401e623021001c8071e030e,.raw 11 0x3f47e9049fa3f4824fd1fa6b07e904a093f4 35 0x6120201962d032b01cf2901d22621f42502ce211e1e3c1d038a1a1e143c0f1e0d0f19,.raw 9 0x1722adcae572b9156e455b95cae455 40 0x8b33019802e189c2d2f2a018029642553cc230dd622038620281c0d8612280f219a0b1e1b391402,.raw 10 0x24665e463a3a4919979199791a4691997 15 0x231d231b231823120802de24231404,.diag 200,.diag 690,.diag 230]⟩,⟨12140,0x1191ab20,0x7610510403120,[.raw 15 0x3bd677acef5a31fbbd677ad18fddeb463f77acef5b5a1463f 28 0x49510021ff6292cb52706e3bb256194217cf61d61941a7cf6191e0f,.diag 6645,.raw 14 0x12d55fe12c69b2f134368ebeeeb9307b83bcda34b1abee 60 0x19fd2d7b2b01852701a2d92333fa220aa3181ea81009ce0f12cc0e09ce0d0515688d2e01c7ce2d01949f2c252a04952902a8be2214c61d64d0120a11,.raw 13 0x10fcac4a6bb559aac768d6261f90fc87e3b4535d589 25 0x2fb62404df1d6f1b02d81804df140a03f01b02871804df1206,.diag 7775,.diag 10255]⟩,⟨4180,0x2edd5850,0x6111501040321,[.raw 14 0x20337f79fde7f79fde80cdfde80cdfde80ce033c0c9fde 27 0x111d0212e62913992702ff9f2526d42126d41a03fe1903fe101e0f,.raw 9 0x1841d0eb0984c20eb0984c2610743a 26 0x3812a02e0263bdd2506982102ca2006981a02ca0e050f421802,.raw 12 0xe600be0be31bc21f730bef73fc8f73f730be0be 48 0x2932f0b2706f02512862301f22009821d6e0e04d20d021116842e112603a92506d22301f218220d2d8a0c31b0070211,.raw 11 0x4008010002cfa78010020040080100200400 23 0x9832401d11d01d11b01d11801d11401d1120c07a72402,.diag 275]⟩]
def pts : List (ProductTerm t20.length) := [(0x9b2cd5da,3,12),(0x37e820b73,3,34),(0x2f5b1feac,3,36),(0x13c70de3,3,38),(0x3eebeb0,3,39),(0xfeeb50bf,3,46),(0x7b153f652,7,12),(0x1f17e4ea9,7,36),(0x10c3f43c,11,12),(0x3f571018,11,37),(0x294e96e25,11,46),(0x9fdf6ef8,11,47),(0x189a76072,12,37),(0x32de8ade,13,37),(0x20586518,14,14),(0x19746f05,15,36),(0x316fafb8,16,37),(0x2a0c7bd0,16,45),(0x42be8b4f,16,46),(0xce1e2e0c,18,35),(0xc21ae6c,18,37),(0x1b102ab3,18,44),(0x7dd36a6b,18,46),(0xc91e12a4,20,35),(0x4ee761be,23,34),(0x16b672efc,24,35),(0xde3068a,24,37),(0x66cad7f1,24,46),(0x35eaa2bc,28,36),(0x8ceff410,29,35),(0x26dbf1d,29,39),(0x22902a32,29,45),(0x3d7fe056,29,46),(0x1e6b8fb0,31,36),(0x6dfc5e6e,34,48),(0x8410272b,36,37),(0x1315e659,36,38),(0x13b044d9a,36,46),(0x36fe2f37,37,47),(0x68f050d3,47,48),(0x24af9a8c,0,7),(0x7adeeb6,7,47),(0xb81ef62,11,29),(0x862c6f,11,38),(0x7e993b6b,12,34),(0x45b5d48,12,39),(0x2f514a0,14,34),(0x9f1d614,14,37),(0xa9f8430,16,35),(0xbfb154,16,39),(0x3456f24,23,24),(0x44109e,3,16),(0x3c0f9a,3,24),(0x5027286,10,36),(0x2158fa9c,11,14),(0x2314af0,11,45),(0x23e71,16,44),(0x25b50,18,38),(0x34d253,18,39),(0x140996,24,45),(0x2306beb,27,37),(0xc7e48,29,36),(0x14c2e4,3,15),(0x886d28,3,35),(0x67ba5,3,41),(0xfe2e9,3,42),(0x272cb6,7,18),(0x5b2a56,7,22),(0x90835c,7,24),(0x3243d4f1,7,34),(0x595fa0b,7,37),(0x132fc575,8,37),(0x58d8998,10,11),(0x2532a6a,10,16),(0x23c0d2a,11,11),(0xa3c444,11,15),(0x1c00f4,11,18),(0xef428,11,20),(0x157898,11,22),(0xd83f8a,11,32),(0xc05df0,11,34),(0x1a06bfc,11,36),(0x73f6b,11,42),(0x56567d,11,43),(0x25a6b1,12,48),(0xda950,13,18),(0x104c94c5,13,34),(0x114cdf,13,48),(0x110a46,15,31),(0x11b7957,16,16),(95674,16,22),(0x303fc,16,31),(0xdb9366,16,34),(0x5df4cb,16,36),(0x1024a6c,18,24),(0x4900f7,18,34),(0x1055f9,20,34),(0x8ab4ef,20,37),(0x2403c,20,39),(0x170dd64,23,37),(0xdef8929,24,34),(0x23ad92,24,44),(0x1f836,27,45),(0x6aac0b,29,37),(0x70aef3,30,36),(0xe34a27b,31,34),(0xc18e4,31,45),(0x271545,32,36),(0x6d7171f,34,36),(0x6e95894,35,36),(0xf20b1fb,36,44),(0x2dd6f35d,36,45)]
def sqs : List (SquareTerm 13) := [(0xd7e7923,![0,1,-1,0,0,0,0,-1,0,0,1,0,0]),(0x6b310c93,![0,1,1,-2,0,-2,0,1,0,-2,1,1,-1]),(0xd45e04a,![0,0,0,1,-1,0,0,-1,2,-1,2,2,-4]),(0x58057a,![1,5,-11,12,-9,-1,1,-13,32,-18,35,28,-64]),(0xdaab42,![3,-1,-13,8,4,5,3,0,-3,0,3,-4,1]),(0x14fcb20,![5,8,-7,-11,5,-10,5,-8,-13,3,6,16,3]),(0xb76bf,![16,25,27,34,-64,-14,16,42,-36,-9,45,-4,12]),(0x2f53663,![1,-9,-3,16,3,5,1,4,-1,-2,-3,-4,8]),(0xc00a26,![2,-1,2,-6,-2,0,2,7,-2,0,-3,-8,3]),(86365,![45,-16,-100,-37,52,28,45,-64,22,36,-34,-50,2]),(0x4f0538,![3,16,-12,4,-16,15,3,-12,3,5,4,-10,-1]),(0x3a3ee786,![1,1,2,-2,-3,-1,1,2,0,0,1,0,-4]),(76085,![83,6,-113,55,71,-99,83,-194,203,-180,110,256,-99]),(0x8ed4704,![1,-3,-2,4,1,2,1,2,3,-3,-1,-4,-2]),(0x1948c4f,![0,0,0,0,0,0,0,0,0,0,0,1,0]),(0x14430323,![0,0,-1,0,1,0,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t20 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N20

namespace W22Vega13.C04.N17
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t17
local instance : NeZero t17.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0xfdd784,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c020b06012c02]⟩,⟨2,0xbe174c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12c020c04012d020b04]⟩,⟨1134,0xc438a8,0x1760510431120,[.raw 11 0x2bcac1092125c25796c1675b03ec7dad84fc 58 0x4f62e01aa2d01aa2c31270bcd2509922301901901d818019016681402e81002d40c051903c22c122b0fbc2404c01d01d81901a20d0cac0b050f,.raw 8 0x1d1d1d1d1d1d1d1de3e3e3e3e3 20 0x4b72904b72645a12508ee2108ee1a190b632502,.raw 12 0x800800800800800800812c5c800800800800800 35 0x12220201bd2a07b1280ee2237fa2221aca200be81e1aca190be8160be81202fa102815,.raw 11 0x3709b10933b4d86e1361b84246e0dc2124d8 18 0x686242418241406241d241b2412039e0908,.diag 594,.diag 98]⟩,⟨80,0x898000,0x111401030021,[.raw 8 0x8d888888888d888d747979c474 22 0xa25011d042a292d2704d3255c215c1a1e191e101e0f,.raw 7 0x5b204124cb642df4dfbd224 44 0xa2e142304200b1d040d0a12e02f062713260dbd2503902301aa1903b8183c1701e60f3c0e640c26a4076e19,.raw 6 0x20820334820820820820 16 0x1424041d041b0418041404120c142402]⟩,⟨2,0xba7a48,0x1100100111200,[.raw 2 0x17df57f 10 0x12f020b04012d020904]⟩,⟨2880,0x7e9000,0x6101501430021,[.raw 11 0x1b93731d46738af9847be611ef99f33e611e 64 0x42e62e36bf2c02972b03952901bd275bb4250c8e241fd21d04f61804f61301daae0c54e20b141905bc2d05bc2c1f2706d72503d62309d82202f6100dae070211,.raw 13 0x10007b2c0020010008004002001b408004002001000 39 0x19b0b0206872f06872d06872c02812626ea2504c62116c01d06fc1a148a1916c00f02b60d0a17,.raw 12 0x8b46f2c0b8b48b48b46f28b46f28b48b48b46f2 42 0x2d2f03ef2d07b12c242a0395250e882415e62308b82201b41901a21801b412158c0b02195a1406d70a04,.raw 12 0x9206509204ded62920650920650920920920650 23 0x2de2401901d01901b0190180190120a08c22401901404,.diag 1555]⟩,⟨2,0x8b84c8,0x2111011000011,[.raw 2 0x3575ff5 6 0x12e02012f02]⟩,⟨2,0x645a64,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f02012d020b020906]⟩]
def pts : List (ProductTerm t17.length) := [(0x347aff,0,39),(0x2a1d59,3,34),(0x1a0833d,7,22),(0xe6fdb85,7,47),(0x133b502,10,11),(0x20cb07,13,37),(0x19ca17,14,37),(0x2d1bfd5,15,36),(0x1e20e03,15,37),(0x42a9a72,18,35),(0x25e154b,18,37),(0x4cfe488,20,35),(0xb4b6f,22,39),(0x397f3f9,23,34),(0x253c65f,28,44),(0x18dd85f,29,35),(0x48aab4,29,37),(0x9125e4,29,46),(0x1971412,34,37),(0x84d5392,45,46),(0x484646d,3,36),(0x1442d09,7,20),(0x46e364,7,29),(0x6e40ec,10,36),(0x270ba0,10,44),(0x1661cf5,11,29),(0x38906f,11,46),(0x2f7e92,13,18),(91165,18,45),(0x135835,22,34),(0xdffb3,24,34),(0xc2e51,24,36),(0x66b96,24,37),(0xc8df4c,24,45),(0x8818e9,27,45),(0x32974a5,29,36),(0x124512,34,35),(0x4e1082,34,44),(0xaaaa82,34,46),(0x1ef1043,35,47),(0x5750468,36,44),(0xdb4bf84,7,12),(0x118bb3,3,35),(0x224e1,7,24),(0x10bd50,7,36),(0x3f858,10,25),(0xb4d527,10,46),(0x5689d,11,13),(0x1fcb7,11,20),(0x7e86e1f,12,34),(0x1b24565,12,35),(0x1227360,13,34),(0x326e8,14,39),(0x1bac9,16,18),(0x1fc6d,16,23),(208,16,25),(0x73623f,18,34),(950,18,39),(0xef139,20,37),(0x848803,22,37),(0x142cd5,22,46),(0xf61fa8,25,47),(0x10ebc7f,28,46),(19561,29,39),(0xc808c,30,46),(0x19577,31,45),(0x2eee08,34,38),(40698,34,39),(0xf30346,36,37),(0x14f851,37,41),(0x186701a,37,46),(0xe50166,37,47),(0x1550c7,38,46),(25500,39,46),(0x3d1f2,39,47),(78540,0,7),(0x2178c5,0,11),(0x18f4f,0,24),(0x51147,0,34),(0x2d7861e,0,37),(0x466b95,0,46),(55390,1,34),(0x69eca,1,37),(0x239e6,1,46),(0x11a30e,2,46),(63444,3,16),(22086,3,29),(0x1736e9,3,37),(0xeced2,4,34),(0x119a77,4,37),(0x8e5576,4,46),(0x44737b,5,46),(0x464e11,6,34),(0x1023bd,7,8),(0x1cb74f,7,10),(0x2225b0,7,14),(0x15c6c05,7,18),(0x6e57f,7,28),(21741,7,31),(0x2770ea4,7,46),(5185,8,35),(0x5b0f9c,8,37),(0x12f0d9,9,34),(0x118a6fe,9,35),(0xf5605,9,37),(0x93ff03,9,45),(0xd9321,9,46),(0x1f9b7c,10,34),(0x1ee731,10,37),(0xbd05c,10,39),(0x96666,11,12),(0x178486,11,14),(0x10336b,11,15),(0xd961c,11,18),(75301,11,21),(0x4927a,11,22),(65189,11,23),(0x233a128,11,28),(0x15a606,11,31),(0x244279,11,32),(0xfb3a1,11,33),(0x3a9ff49,11,36),(0x36406b,11,37),(1518,11,41),(83179,11,42),(0x58bb91f,11,45),(0x3b9ebd,11,47),(0x6558af,12,24),(0x136efb4,12,25),(0x4f50d77,12,37),(0x50af42,13,36),(0x27bbc6,13,46),(0x1b6fa,14,14),(37503,14,24),(0x59e6af,14,34),(0x73716e,14,35),(16801,14,42),(0x58211,14,43),(0xf152e,14,45),(83751,14,46),(0xe40c6,15,18),(0x2a4ec,15,24),(90668,15,34),(0xf8fe85,15,46),(5734,16,24),(0x456516,16,36),(0x94f51a,16,37),(70151,16,44),(31257,16,45),(0x4f9fd9,17,34),(27918,18,25),(0x75fa2,18,36),(37886,18,38),(0x56114,18,44),(0x3dcde,19,34),(0x424ba2,19,37),(2734,20,23),(0xbcc51,20,34),(0x26453,20,44),(0x27d1b,20,45),(0x1f729,20,46),(0x1aa33c,21,34),(0x5d3ecd,21,46),(0x2fb964,22,24),(44533,23,24),(0x1a7e9,23,37),(0x39c54,23,46),(0x69a0a,24,24),(4920,24,25),(0xb9822,24,35),(314,24,38),(17144,24,39),(3165,24,42),(0x8283f,24,46),(0xb37067,24,47),(0x25a94,25,29),(0x7a554,25,34),(0x45ad3,25,46),(0x6aa22,26,34),(0x9b5fa,26,37),(0x59e1c1,26,46),(12529,27,35),(7316,27,37),(19169,27,39),(0x1439b96,27,46),(0x27e36,28,34),(0x2020c5,28,36),(0x1016ea,28,37),(75883,28,39),(0x1db6bb,29,34),(3579,29,41),(0x120af91,29,44),(0x4d53d,30,36),(0x29e5a4,31,31),(0x1016c7,31,36),(0x1f440,31,37),(20407,31,39),(0x1be080,31,46),(0x3297a,32,34),(0x74537b,32,46),(0x2a2279,33,34),(0x12a4e7,33,37),(0x2d7a60,33,46),(0x162287,34,40),(5627,34,41),(86102,34,43),(0xa578a,34,45),(0x5232616,34,47),(70599,35,37),(0xdefcab,35,46),(0x2d6d58,36,38),(0x1a0fe,36,39),(0x8ba1bb,37,37),(6626,37,38),(0x51478,37,42),(7546,37,43),(0x7f1d8,40,46),(0x3786ba,41,46),(0x34795,42,46),(0x23d98,43,46),(0x88687,44,46)]
def sqs : List (SquareTerm 13) := [(0x10dbb09,![0,0,0,1,0,0,0,0,0,0,0,0,-1]),(0x4824d7c,![0,0,0,1,0,0,0,0,-1,1,-1,-1,2]),(0x622d6b,![1,-2,-2,3,1,1,1,0,-3,3,-4,-3,8]),(37030,![11,24,-14,-24,-12,4,4,-26,-34,64,-3,3,-25]),(0xcef54,![8,1,-6,1,-8,6,0,8,4,5,1,-16,-8]),(0x183a5d,![1,0,-4,6,-1,2,3,-4,-1,-2,8,5,-7]),(0x116e2e2,![2,-1,-2,0,2,0,-1,2,-1,-1,1,0,2]),(12120,![47,18,106,-60,-56,-37,-37,118,-59,-62,64,53,-47])]
def scale : ℕ := 1
def width : ℕ := 48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t17 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N17

namespace W22Vega13.C04.N18
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t18
local instance : NeZero t18.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x49f639290,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c020b06012c02]⟩,⟨80,0x586c33300,0x5111401030021,[.raw 8 0x837e7e7e7e837e837e8383ce7e 20 0x11d022a292d2706ff255c215c1a1e191e101e0f,.raw 7 0x513469756ca6b2eacb94d1a 33 0xa2e0a25142304200b1d040d140c0e012619253c24282302191418020f28070211,.raw 6 0x20820334820820820820 16 0x1424041d041b0418041404120c142402,.diag 20]⟩,⟨640,0x42534c000,0x6510410301120,[.raw 10 0x23096190a0280501f971f2050140c8280 60 0x372f552e01b92d01822c082701c325018c2312190e1806146a10040d6e03021b642c042b20290c2705bc254b2201c81d7818501306a00c04d80b0517,.raw 10 0x1a6801108020080287fe6008020080200 50 0x187225a0c01f00a0621fe2f079d2d2dc12c672b01fd2a19802574e62401a5d02304ba1e04ba191286180cc01240ba0b3c1b,.raw 9 0x80e048381c04070101204020241c0 15 0x2c0242018201406201d201b201206,.diag 40,.diag 490]⟩,⟨60600,0xdae3c440,0x8171601540321,[.raw 16 0xb3245a32bb3f8c3c5a32b324334ab324334ab324b324b3248c3c 51 0x7ac9e2e14ce8b2c69c32b53ed2934dd271181ac251d87f62420b61920b61805a7920d1eaa840b141723ca160fc810109b0a06,.raw 14 0x41c107041c107041c107041c1073be4ef93be4ef93be4 21 0x9bc2a09bc260185cc2512f82112f81a0a37e42502,.raw 17 0xf5ec7af643c79ebd8f5ec878f3edb9e0d5e2a47af643c7a1e3cf5ec 44 0xb82220a8a120419992d19992c01812b38c32504b82118ec2020dc1d0a8e1a18ec191b86182ae60f25900d18,.raw 16 0xa0a69c6e9c6e6a649c6ea0a6bdd4bf5a5060821068dea40c329c 64 0x4b7982d16ed2c05fa2a0cd7260296f42503f4b2230bea882263b01d5af81801e2f01205150191f32c662b15f2270f2606c2b02404bada2308b8196f8c0d0511,.raw 17 0x12f585c7e3d0a971f9a5b497ac2e3f25eb0f42a97ac4bd61e854b8fc 21 0x17d61d17d61b17d6120601ecdc2417d61817d61406,.diag 14155,.diag 6450]⟩,⟨50,0x30e5d56e0,0x7654103111200,[.raw 6 0x268e9ed4b2051452cb2c 41 0x4b2c1d2a292608812509b02404d8231e203c1132110f2f0f251e220c1d061b12180c162a0e5a090a13,.raw 6 0x71ed4d3b794d34edb6d 14 0xd2c260c260b0c0608132d062c04,.diag 11,.diag 3,.diag 47,.diag 44]⟩,⟨1230,0x14134d928,0x8761051040321,[.raw 11 0x5ef42284508def422846f7defbdf7bf6fa11 40 0x3ef2f020ac62c362b18290dbd2505ee2401962001961902ac1402ac1303861002ac0f1afa0c0519,.raw 9 0xf0783c0f168781e2d168b46414078 37 0x12a55251220181b12181815081210112a0e05da0214042b182602ac2504d82404d822050b,.raw 6 0x30c08c30230c30c08230 40 0x4d82d04d82c182b02d929349d250688211afa2001f01d07f81a1afa1803e00f1cea0d1e19081202,.diag 1150,.diag 1150,.diag 1110,.diag 120]⟩,⟨60,0x986dca20,0x7651041030211,[.raw 7 0x4b972e5cb96b74cb9754c8f 34 0x1962d012b032a032701e1250196241e1d1e183c123c0e0a15012b06260196220507,.raw 7 0x356aacbd356d5ad3a7264d3 40 0x2c52f0d2b13296826058a25642308cc2202841d281a01dc1901821601f00d41190f251e24021206,.diag 40,.diag 40,.diag 30,.diag 30]⟩,⟨2,0x301777e58,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12c020c04012d020b04]⟩]
def pts : List (ProductTerm t18.length) := [(0x3639242b1e,9,35),(0x7a5041aee,10,11),(0x7eb34cd0ec,10,36),(0x8a1d33b100,10,47),(0xdeaa6fbb,11,42),(0x10a7cda610,11,45),(0x1b756520a6,12,24),(0x714bc7c688,12,34),(0x3513774aa,13,14),(0x1cbe532e,14,43),(0xb81ff514a,15,36),(0x9a916ca9d,15,37),(0x3977e52ce,16,37),(0x2a884541,16,42),(0x30126575d,18,34),(0x439f4c07a,18,37),(0x855eb70eb,18,44),(0x56509992c,20,35),(0x36edc307a,23,34),(0x9c1815ef2,24,35),(0x2ea1f9f4a,24,45),(0xd116d87a,28,37),(0x48a7e0b,28,39),(0x444f896,28,44),(0x21450bcb8,29,32),(0xa72b3cae8,29,35),(0x44024543e,29,36),(0x43303d588,29,37),(0x668b3a538,29,45),(0x27bde6f0a,34,36),(0x13320f496,34,38),(0xe15bc866,36,38),(0x1ea1d3b688,36,47),(0x147686075,42,47),(0x2c6f708249,12,12),(0x2cfafe1bbd,12,46),(0x1a9ceb8,13,18),(0x252f8c580,13,37),(0x9410178,18,39),(0x43e366ae,22,24),(0x192a9f785,22,37),(0x248535add,24,46),(0x15f9b3d0b,28,47),(0x5c9f1c20,34,35),(0x232dae382,0,37),(0xf207c132,8,37),(0x4c22eb64f,10,16),(0x203dcf69f,10,37),(0x192265be,11,28),(0x418ba376,11,32),(0x2cbf4be3bc,11,36),(0x1c35f0a83,12,18),(0x1aa3aefd4,12,23),(0x2cf97147fd,12,35),(0x5455a6,12,39),(0x1b133816,13,36),(0x135803f5,14,34),(0x2d2876024,14,35),(0x4caa4ade3,14,37),(0x3f524086,14,39),(0x204c7078,16,32),(0xfb6d36af,16,34),(0xbee99a99,16,45),(0x61aba23b,24,34),(0x238fec7b7,25,34),(0x2f981d6,29,39),(0x5ebedd9ab,29,47),(0x2134ac21,34,39),(0x47e20f,34,42),(0x517ff273,36,46),(0x6e29e97b,37,42),(0x1c9e9eac6b,37,46),(0x29573bb,42,46),(0x5df301e4,0,12),(0xff1a5dba,0,16),(0x351088c8,0,39),(0x5b656b58,1,37),(0x8a62ca18,2,37),(0x13a188e,3,18),(0x10eb01428,3,34),(0x1646c42bb,3,37),(0x29326293,4,34),(0xc09f696,4,37),(0x277dc919,5,34),(0x478ec85,6,34),(0xb4c6583b,7,12),(0x26c770c,7,34),(0x109e4129,8,47),(0x131757577,9,37),(0x916b6c0,10,15),(0x6108ea25,10,34),(0x2b0cc3,10,39),(0xf2de8599,11,12),(0x5db030d1,11,34),(0x4f93d20a4,11,37),(0x481500f,12,13),(0x3e5c4282f,12,14),(0x13a430ae9,12,15),(0x3f3181f8,12,16),(0x16d41c11e,12,22),(0x4be253dca,12,25),(0x72657353,12,26),(0x2976b750c,12,37),(0xf7d031,12,38),(0x1bf4d2735,12,47),(0x11ffbe468,13,34),(0x3b90556e,14,16),(0x9e0d75be,14,25),(0xfa8133e,14,36),(0x9bf69254,15,34),(0x117fec9,16,18),(0x2f3b247f,16,28),(0x11065ad8,16,36),(0x70088218,17,34),(0x4ee6554c,17,37),(0x87fcfec,18,18),(0x2ca354e52,18,35),(0x164a891,18,46),(0x8c59e87,18,47),(0x5b9b19a,19,34),(0xb18bfd9f,19,37),(0x16c2e31b,20,34),(0x74e169a4,20,37),(0x2209928,22,34),(0x53c0495,23,37),(0x261660c0,24,37),(70878,24,39),(0x4e8a4c,24,42),(0x13911651,24,47),(0x112cc48a,26,34),(0x2da26a6c,26,37),(0x1765e82,27,35),(0x6872359a,27,37),(0x163f106c,28,36),(0x197751e,29,29),(0x6f26c5d,29,43),(0x135265850,29,44),(0x2bc2c3bd,30,34),(0x3d8117f,31,34),(0xa0112d29,31,37),(0x10ff35c4,32,34),(0x5dc6ffb8,32,36),(0xc5112d,33,34),(0x19f2f61cb,33,37),(0x8ad1a7c,34,34),(0x2f74d386,34,37),(0xa585221,34,41),(0x15c3f77,34,43),(0x182d746e2,34,44),(0x901ad02,34,45),(0x1ee5501f,34,46),(0x12f0a255,35,37),(0x20bb0fef,36,37),(0xf5cbbb,36,39),(0x3862fb68,37,37),(0x3b0cbf8,37,38),(0x1217753,37,39),(0x29fc24a9,37,41),(0x1b9962c,37,43),(0x2a90e205,37,47),(0x8381800,38,47)]
def sqs : List (SquareTerm 13) := [(0xcc25c15ce,![0,1,0,0,0,0,0,-2,0,0,0,1,0]),(0x2aad8ff2,![4,5,-12,4,-5,5,1,0,2,12,-11,-16,6]),(0x1c7f5cd46,![3,-1,2,1,0,0,-2,4,-2,-2,-2,1,4]),(0x9dbd7840,![1,-4,-4,8,1,4,1,0,-1,-2,2,2,-3]),(0x84a84d80,![4,0,2,-7,-2,-1,-2,8,-1,4,-8,-6,3]),(0x1f5d362,![17,6,-20,-64,25,-27,11,-10,28,1,27,-14,-49]),(0x2db8dc272,![2,1,-4,1,1,2,-1,-2,-2,4,-1,-1,0]),(0x57c7e,![218,-155,-120,109,119,51,-91,272,-134,-247,97,-32,256]),(0xb3d44aa,![16,5,-28,3,8,0,12,-22,14,-10,7,8,-7]),(0xcb24b6d6,![3,3,-2,-4,0,-4,2,0,-3,4,1,-2,2]),(0x5bd29975ab,![0,0,0,0,0,0,0,0,0,0,0,0,1])]
def scale : ℕ := 1
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t18 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N18

namespace W22Vega13.C04.N13
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t13
local instance : NeZero t13.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨16,0x64c8b2,0x5114031020011,[.raw 5 0x13421389a318c6108 43 0x6f27182624c32549862306e6201ffa1d08d61c02de1a08d60e29dc0d14a815012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨2,0xf9d28c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12c020c04012e02]⟩,⟨110,0x76e086,0x1760510431120,[.raw 7 0x40810201481036408102040 31 0x2932d0b2b16292c2708cc2508cc246e1d6e1b6e176e1401dc0d19172c2302,.raw 8 0x43a7a79b854fa72db1434fbdbd 34 0x1e2c0526642501b42402b62330180c0f02840c01c80705131e2e3725581d160d0509,.raw 8 0x80808080808096d88080808080 29 0x1622020f2d022a23281e2464230c2214200e1e14190e160813080f0419,.raw 8 0x80808096d88080808080808080 17 0x16240242240b1d0b1b0b180b140b12020d,.diag 22,.raw 6 0x26c1a9a669a9a699a69a 10 0x322e2c2d04052e0b2d04]⟩,⟨1980,0x4bc595,0x7650104131200,[.raw 12 0x934934934a42826934b5a70e4e84e8ca4934934 42 0x162604a625028e2404a622086e2b01bf2a0ac6285e2604f12504b021039a20039a1804b01710820e0a15,.raw 12 0x87f50f73f9973f7aaf73f50fef173573faafaaf 42 0x2982d0b2a02982401b0200805d52e05bc2c362915261ae12502981906fa1809880d15f00a0ac6070515,.raw 9 0x5b2d96f4ba52de974ba5d296cb65b 14 0x1a52e02ca0c0cf2060601a52c02,.diag 880,.raw 12 0x760e408a07607608a08a07607607608a08a08a0 13 0x6e2e028e2d0401a02e0ba00b04,.diag 880]⟩,⟨1300,0x5c7613,0x7601501430021,[.raw 11 0x3766ecdd9e3452a347eb4b312c6546a8d1fa 45 0x1822e0a2701fa2501c824142301a01d4c19040e180d05a80c14018c2c0c2701d2253c2303cc22281003a4070e,.raw 12 0x7ea7ea7ea7ea7ea7ea7ea7ead6284e7ea7ea7ea 22 0x22a02642c01297d250a200a18280f320d11fc040211,.raw 10 0x24665fea91a46919979199791a4691997 39 0x4d32e03ea2d03ae2c142a01f52506dc240ada2302f222461946181c172a120219231403a40a04,.raw 11 0x48267b2091f6c6904cf64133d90520a4133d 17 0x4624411d411b411841120a04c424411404,.raw 12 0x742c568be7427428be8be7427427428be8be8be 11 0x1be2d02058a2e03cc2d04,.diag 800]⟩,⟨2,0xb400d,0x301102111000,[.raw 3 0x6924924924 8 0x12e012c04020c02,.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨152150,0x4dcb3f,0x7610510431120,[.raw 18 0x1fcde4dcd937367f37994c44dcd93736969b3d9a0631793736e2632b66a 52 0xfaa274f881f25b60e10e6030801c5d42d5dc72c089f2b0caa290384a42501b0fa2401b0fa224f881902841023b20d038ba80a16,.raw 14 0x67919e4679e61f98719e7987e61f987e61c67919e4679 50 0x1ffa32e62b92612e0bc2501e4be2108bec81d01e4be1a07d8ba19668e18668e15668e130a8ae40f01cc9c0d0a1933872c02,.raw 18 0x1d4417510577fdac3af8fe35dff72067c819d9c1f6707d77fd5dff5d441 49 0x24912e01b8c42504ae9a2301defc220eba1624f41033ae0f33ae0d70a20a70a2071402cc932c0fc42a01defc2424f41208,.raw 17 0xc27189c4c4e271ef7189d89c4e299d84e2c7856138c4e2627138a67 36 0x76ef2d05c99a242dc21d0f8e1b2dc2182fc6140c76ef2802841d20b81b0284182fc60e0a,.raw 19 0x3d260c47650b681e9303d26085b410b681e9303d2607a4c10b68216d042da0 16 0x1822e5ca22d0404d1a92e03f6892d04,.diag 0x1dcc2]⟩,⟨129228,0x8b2e28,0x9870654311200,[.raw 17 0x137477938cdd1eafb35b8bbe0ecdd1cd18a611f308fe7b873dc39ee1 67 0xdb8f32d01fff02a03b3fb264eadf1250cdcc22435e3cc2305b0ae20190f16a02a04868125089b82240189d61d0189d61b0189d6180189d6170189d614039d820e0513,.raw 18 0x20000800020000816b201fa800020000fc49a0000800020000800020000 50 0xbac240fa6230411822a1cae2806f7de230cecec2202bdd020019ee81e019ee819019ee8170193bc160bac14019ee8130517,.raw 15 0xc33186630cf9e6f3cd1867cf379e6f3cde79a30cc6198c33 16 0x67cd2e01cf9a0c06a2b2060667cd2c02,.diag 8900,.raw 17 0x10000800040003f8cdfc668000400020001000080004000200010000 27 0x3f8e6240201fcb31d01fcb31b01fcb31801fcb31401fcb312050b,.diag 26522,.raw 18 0x16eaecf70a91525bab96eaea454a91525bab96eae5baba9152a454a9152 17 0x29dc2e02ccae2d0402a2d22e02d8f00b04,.diag 0x18a3e]⟩,⟨2,0x9e0f1f,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04012c02]⟩]
def pts : List (ProductTerm t13.length) := [(0x9e7e9,0,39),(0x31edc,3,34),(0x16edad55,7,10),(0x3972f07,7,12),(0x11cd85b,7,14),(0xf1f6b,10,39),(0x420b3a2,10,45),(0x2683d94,11,37),(0x591831,12,24),(0x8f8153a,12,34),(0x144ce701,12,35),(0x14ac5c06,12,45),(0x12b21c0,13,37),(0x11f2ff0,14,35),(0x355d9a,14,37),(0x194eb96,16,37),(0x1a69746,18,37),(0x3b5eb1,18,44),(0x406a4b,22,35),(0xe378dc,23,34),(0x5572d,23,35),(0x9abd10,23,36),(0x6c34599,24,35),(0x3950d3,24,36),(0x8a3ba4,28,36),(0x5445ab,28,44),(0x1b9d501,29,35),(0xbe0146,29,37),(0x1cd64f,29,46),(0x2aed1f3,31,36),(0x4768ae,32,37),(0xb04180,34,45),(0x66aa3fb,35,45),(0x4ae8467,36,36),(0x753082,36,37),(0x2d4301,36,38),(0x2d9cdc4,36,44),(0x6f4688b,36,45),(0x155a9e,37,39),(27875,38,39),(0x18967,39,42),(0x3416a,42,44),(0x59d0ca8,44,45),(0x55e7e5,3,29),(0x7bf94d0,7,36),(0x4c38dd,10,31),(0x514e56,10,44),(0x6a28bb,11,29),(0xe6fd5,13,13),(0x569f7,13,18),(0x76677,13,28),(0x12013f,13,35),(0x15357b,13,46),(72239,14,38),(0x1584957,15,37),(0x2f9a55,19,37),(0x34d949,22,34),(66527,22,38),(0xe8b26,22,44),(30535,24,39),(0x219a9,28,39),(0x264748,28,45),(0xcad78,29,29),(0x2cdc5,31,38),(0x4ffcc3,33,37),(0x3fa17,34,39),(0x90d51,37,41),(6921,38,42),(0x2f00b5,45,45)]
def sqs : List (SquareTerm 13) := [(0x2be4f6,![1,-2,0,2,1,0,-1,4,-1,-2,1,-2,4]),(886,![15,-16,-16,-28,40,-49,64,13,-20,-38,40,39,-21]),(64845,![16,8,36,-12,3,-20,-29,39,-23,-1,-43,-35,64]),(20119,![3,0,-16,5,6,2,3,1,0,2,6,-4,12]),(0x29846b,![0,3,4,-4,-4,-2,-1,2,-2,0,0,0,3]),(0x5aecf,![6,2,-11,7,5,2,9,-2,-9,5,-6,-15,16]),(22666,![28,21,-53,-64,31,-14,40,-39,6,21,5,6,-53]),(35493,![12,1,-16,6,15,1,-14,6,-8,-8,9,8,4]),(1182,![139,144,-256,-17,-7,53,141,-169,74,74,-8,-131,-176]),(0x97fd9,![0,7,4,-10,-2,-15,6,-4,-3,-3,15,16,-9]),(0xcd091,![3,-4,0,-4,-1,-2,3,-2,7,2,0,11,-16]),(1345,![214,174,-256,-142,87,-2,-77,-79,-128,52,143,89,16]),(5852,![12,35,36,-55,-64,-20,-2,61,16,-43,49,2,10])]
def scale : ℕ := 0xf9086a74a29506580880
def width : ℕ := 128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t13 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N13

namespace W22Vega13.C04.N14
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t14
local instance : NeZero t14.length := ⟨by decide +kernel⟩
def p : Fin 3 → CachedRows.Data := ![⟨160,80671,0x6115041030211,[.raw 7 0x4b972e5cb972e5cb972cc99 16 0x102a0b2602c0252021201a050b012602,.raw 8 0x9325252fc59325c5c5c5c55757 41 0x6f27029c2624c32549862306e6201ffa1d08d61c02de1a08d60e29dc0d028415192564243223161808,.diag 50,.diag 150,.diag 50]⟩,⟨2,0xa6a44,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e020525322414230220021f0a1b040e020d0a072313]⟩,⟨566930,0x45a9d,0x1870650431120,[.raw 18 0x845cbf462fd1821172fd1821172fd18bf462fd18bf462fd1821170845c 43 0x2589c12e03fa982903baf52762eed82518dbd62209f1bc1f04f8de190eea9a0e18dbd607051301fd8c2002,.raw 20 0x5ae34b625cb625cab4886d5b6b625cbdc0a33578bdc0a3357833578bf460bf460 64 0x3984e42e01d1a52a03a7b92651e0ba255afebe2451e0ba2301f3ae0f06bbb60e0511019ff625038caa23369e203ffc1f0482c41d30d6190382cc0d14a8bc0710,.raw 21 0x10000080000400002031c4fe71e8000040000314d2500000800004000020000100000 46 0x31e224020ef72a18f12806ce82230ba39a220296d820018bac1e018bac19018bac170181b21609fa14018bac1316,.diag 0x2f26a,.raw 20 0x77a2777a2777a27b0183c995d77a2777a2777a2777a2777a2777a279da8d9da8d 60 0x18ab260e8edc24040a9fc5ac2e08daa22a13a7d62903d7cecd2504ba8a2101c18cdc1f03b5c8a41b04ba8a186a8688146a86881304929ea800019b17,.diag 31150,.diag 31150]⟩]
def pts : List (ProductTerm t14.length) := [(0x220c4e,3,13),(0x85657,7,14),(0xd4141,7,36),(0x42aa3,10,25),(0x1c6c4,10,45),(0x46d7d,10,46),(0x2ca510,11,36),(0x2e908a,12,12),(0x12360f,12,35),(0x67d1a1,12,46),(82315,13,13),(18340,13,22),(0x2d583,13,36),(519,13,39),(0x5671a,13,46),(0x29a102,14,35),(29312,14,38),(0x8dd4f,14,46),(0x520a0,15,35),(88024,15,36),(0x42910,15,46),(0x1edf30,16,35),(0x31185,17,35),(0x62a6b,17,46),(39471,18,24),(0x59ccd,18,37),(8861,18,38),(583,18,43),(37446,21,45),(0x4d02c,22,36),(14271,23,24),(0x1faed8,23,35),(2341,23,43),(11433,24,24),(0x728fb,24,46),(20322,25,28),(21180,25,31),(0x843bc,25,34),(0x4113a,25,44),(0x778c8,27,36),(0x762c0,28,36),(15878,29,29),(11734,29,41),(0x3fb21,31,35),(0x48ab60,31,36),(0x2f815,31,37),(0x19698b,33,35),(0x17654e,34,34),(26097,34,42),(0xbe7b0,34,44),(0x238009,36,37),(0x58294,36,38),(1134,38,39),(35623,42,44),(2801,43,44),(0xa8853,0,35),(0x109bc3,2,37),(24334,7,42),(0x6f9137,8,35),(32876,10,18),(99979,11,44),(0xc8406,12,37),(12142,14,23),(0x25198,14,36),(0x48fbd,16,37),(0x19a77,17,37),(0x2c9bd,18,46),(0x3bfb3,20,37),(0x53642,21,46),(19994,22,46),(0x61eea,23,37),(0x43720,26,36),(0x2d6ad,32,37),(94163,35,38),(21627,37,42),(8692,37,43),(302,38,42),(39698,38,46),(0x10fbd0,46,46)]
def sqs : List (SquareTerm 13) := [(0x284bf7,![0,0,0,0,0,0,0,0,1,0,0,0,-1]),(0x250e1d,![0,0,0,1,0,0,0,0,0,-1,0,0,0]),(0xeb639,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(0x3a82bb,![0,0,1,0,0,0,0,0,-1,0,0,0,0]),(0x1c784,![0,0,1,0,0,0,0,0,0,0,-1,0,0]),(0x58a39,![1,0,0,0,0,0,0,0,0,0,0,0,-1]),(4524,![4,-4,-7,1,1,4,7,16,4,-4,-6,-2,9]),(11156,![1,-1,3,-4,2,1,-2,2,1,1,-3,2,-2]),(689,![54,61,-64,-59,8,-4,13,-5,-4,-4,-20,1,23])]
def scale : ℕ := 0xab0c9619c00
def width : ℕ := 86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t14 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N14

namespace W22Vega13.C04
open FlatCases
theorem solve7 : AffineWireTree.Solves t7 goal := N7.conclusion
theorem solve8 : AffineWireTree.Solves t8 goal := N8.conclusion
theorem solve3 : AffineWireTree.Solves t3 goal := AffineWireTree.combine t3 l3 goal solve7 solve8
theorem solve9 : AffineWireTree.Solves t9 goal := N9.conclusion
theorem solve10 : AffineWireTree.Solves t10 goal := N10.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve9 solve10
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve15 : AffineWireTree.Solves t15 goal := N15.conclusion
theorem solve19 : AffineWireTree.Solves t19 goal := N19.conclusion
theorem solve20 : AffineWireTree.Solves t20 goal := N20.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := AffineWireTree.combine t16 l16 goal solve19 solve20
theorem solve11 : AffineWireTree.Solves t11 goal := AffineWireTree.combine t11 l11 goal solve15 solve16
theorem solve17 : AffineWireTree.Solves t17 goal := N17.conclusion
theorem solve18 : AffineWireTree.Solves t18 goal := N18.conclusion
theorem solve12 : AffineWireTree.Solves t12 goal := AffineWireTree.combine t12 l12 goal solve17 solve18
theorem solve5 : AffineWireTree.Solves t5 goal := AffineWireTree.combine t5 l5 goal solve11 solve12
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve14 : AffineWireTree.Solves t14 goal := N14.conclusion
theorem solve6 : AffineWireTree.Solves t6 goal := AffineWireTree.combine t6 l6 goal solve13 solve14
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C04

namespace W22Vega13.C05
open QuadraticCertificate FlatCases
def t0 := roots 5 true
def l0 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l2 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t3 := AffineClosure.positive t2 l2
def t4 := AffineClosure.negative t2 l2
end W22Vega13.C05

namespace W22Vega13.C05.N1
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t1
local instance : NeZero t1.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨420,0x958f2,0x7610510403120,[.raw 10 0x200802009a597802875e60080200e9200 47 0x69240187220401ca2c01d82b01c627088b1f07e31d06871901dc1705fd1601dc1506cd13018c12098d0d01fa0c2d1b,.raw 9 0x1697134ed30069b8b0f00b4b4da769 22 0x62c03271e1f0316060e0a0f281e22151618121e0c0a,.raw 9 0x8e5b2dad501475ab576aa12396d6a 32 0x72b07290327072605bc2405d52303f422281850106e0e05155a286923081d06,.raw 10 0x2277fda565b3a735ff89e6889dcd695ff 19 0x81d151b151403120801d2240d1d1518121208,.diag 315,.diag 180]⟩,⟨400,0x1afeb3,0x111001030211,[.raw 7 0x356ad5ab56ad5ae7ced5ab5 25 0x42b192419222820051b2818051505122d0e01af0014012c02,.raw 9 0x1d32190c87d3e990fa7a1d0f4c8643 41 0x292c082b0cc02305801d501c02c00e500d090f172c082b1980240cc0230580185017500f02c00e0911]⟩,⟨350,0x15713f,0x8765043000211,[.raw 9 0xde6f1e979af3d2f35fafd7ebca251 31 0x12c642a29250184240184226e0e020d022b1125222422222320231814120e,.diag 243,.diag 309,.diag 243,.diag 309,.diag 209,.diag 209]⟩,⟨2,0x6b4ba,0x1000110121100,[.raw 2 0x1fd775f 39 0x42c012b03902401c82350180a170a0f280e01e111042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨6,0xa694fc,0x1104300111200,[.raw 2 0x177f57f 19 0x5250a22022002180211040e050d012a022404,.raw 4 0x888ac88888888 17 0x224020a24031d031b0318031403120a0d,.raw 3 0x25b2d925b6 8 0x32d012a04022a02]⟩,⟨7000,0x18ed65,0x1016510403120,[.raw 14 0x121b9435c43616e733616e4a942f715b67ad85bbf2ea85 52 0x82b5f2702ac25089a2307842201c81902de1664140cc00c12432c1b2b072905ee2518ce2404f61d02c01b03ae19460d11ca0b14,.raw 13 0x115b9a7cd3e69f34f9a7d50e2b6445fcecd3e69f34f 26 0x4d2c03f42203f40c06172c01fa2a322703f41f03901603f4120c,.raw 14 0x1e0c7831a2495e16a087d25dcd5f1e0c78321f487d21f4 39 0x3f42d0eec2407e8220fd00a08142b03f428142708cc2427882303901b01c81901c81801c81212,.raw 12 0x17f7f17f1d37d37409d376c5aad6c54097f1d37 35 0xac62d419e2401a51d02b11b04b51804b5141912049c0e021105a32801c81d01821b06,.raw 12 0xf53f530adf53f530ad0adf53f53f530ad0ad0ad 11 0xcd92d1bac2a040ed32d02]⟩]
def pts : List (ProductTerm t1.length) := [(0x275f77d,7,45),(0x580d88,10,25),(0x28b4ff,11,44),(0x31b1b5d,11,45),(0x5b0a2d,12,21),(0x4ec65c,12,25),(0x9f06fe2,12,35),(0xd88d96,12,37),(0x4583a,13,44),(0x169794d,14,36),(0x88a05,15,44),(0x68718,16,44),(61948,18,39),(0xc7925,18,44),(0x9c655b,20,35),(0x48056f,24,34),(0x42688d,24,35),(27942,24,39),(7135,25,44),(8948,26,44),(0x6ef7c7,27,45),(0xa989ec,28,36),(0x26ccae,30,45),(0x17be8cf,31,36),(0x283754,32,36),(0x100b41,32,37),(0x95ed0bd,34,36),(0x4b222,34,38),(0x93c80,34,39),(0x1851bb6,34,40),(0x1a64bf0,35,40),(0x561317b,35,42),(0x95cee,35,44),(0xe32be,36,38),(0x1f7075,36,39),(0x181db22,36,45),(0x1bf09,37,38),(81547,37,39),(0x5e758,37,41),(0x41d99,37,44),(6690,38,39),(0x5b706,39,45),(0x210c073,40,45),(0x72702,43,45),(0xda66e,44,45),(0x6b381,12,12),(0x105b8a,10,29),(0x2df4ec,10,37),(42193,10,41),(53644,11,39),(0x3f4f2a,12,22),(0xe6897,12,29),(0xd2187,12,44),(0x6b388e,14,35),(19903,15,39),(0xe0aa95,18,36),(5898,18,43),(32215,22,25),(0x27ba88,22,35),(0x1ee12,24,25),(0x93db7,25,34),(0x119be5,25,45),(0x821df,28,35),(1079,29,29),(4215,29,32),(0xb3d73,29,37),(7259,29,43),(0xb71d7,31,45),(64485,34,43),(0x4998d,34,44),(0xac40e7,36,37),(81563,37,43),(20806,40,43),(33485,43,44)]
def sqs : List (SquareTerm 13) := [(0x1fabcf5,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0x40a266,![0,0,0,0,0,0,0,0,0,0,1,-1,0]),(0x2f34117,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x2c31bf0,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(0xa91547,![1,0,0,0,0,0,0,0,0,0,0,-1,0]),(0x617cf,![1,-3,2,3,-2,0,0,0,0,0,-1,4,0]),(85,![256,17,-173,107,-32,-22,2,83,-96,-96,134,-22,186]),(867,![7,74,-155,-34,29,-90,56,-144,0,0,256,216,-241]),(56990,![4,13,-10,4,-2,0,0,-5,-5,0,2,-9,16]),(301,![89,-151,-58,-121,120,100,74,135,5,126,-87,-256,20]),(210,![26,173,-70,-210,143,-173,-94,-94,-149,256,-61,78,-132])]
def scale : ℕ := 0x69248100
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t1 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C05.N1

namespace W22Vega13.C05.N3
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t3
local instance : NeZero t3.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x11e4098,0x1000110121100,[.raw 2 0x1fd775f 46 0x322d092c012b06d2240390230a1901be1814120a10140f500e03f417042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨78,0xa78eec,0x4111001030211,[.raw 6 0x3a820820820820820820 22 0x412d41250182221a201a1b1a181a111a0e05111a0c02,.raw 7 0x493264ce7ce673e7cf9cc99 42 0x272c0ddb23272005e51d2716271303860e270d0a990c32133c2d032c028e24019623061b4e18780b050f,.diag 4]⟩,⟨550,0xfe0042,0x5101401312001,[.raw 10 0x1cc6b9f4731ae7d1d673276e89f47d0e6 27 0x28242822181f081b1a162812080e460010642d2f2c1b271e160509,.raw 10 0x14b52f0d4655fc3523d4c835f70dc3613 34 0x32c04261e230a1d081902182013321208111201e12d012c052732241e2303ea220c,.raw 11 0x3f47e904a04606824fd1fa3f47e904a093f4 20 0x142406120403fe24371d371b371837142b12020d,.diag 520]⟩,⟨4200,0x6cdfe4,0x5010410301120,[.raw 13 0x88991a386a468e1a70d5f1511336017c386bd05a68 45 0x392c3f27089a240b912201d2160b910c0c07842d392b05a325089a2406c81d02e81b06c81901961218ce0b0213,.raw 13 0x115aa2e30a28b98766143b2fc0f33099830a1850c28 47 0x89a2d062c089a2305a32206820c0a012c01d2282327048d240f9e2201af2001af1d01af1901af18028a1206820b16,.raw 11 0x5a4b4862ad25a4315692d25a4b48628c55a4 20 0x10b42401d21d01d21b01d21801d2140a01d21202,.diag 3245]⟩,⟨5290,0x4d2769,0x6115041030211,[.raw 13 0x11143f81fc15e59c088a1fc3381736b9b6700fe07f0 50 0x142d212b02d9252824282201922002c21c081207980e1202c52d0d2b01e6250ca22403cc23058a2201de2005b21801821212,.raw 11 0x4953766ee4ac9592a6ee4af1fe3f254dd9bb 33 0xc9b2908fd2601d2f32516c221118e2016c21a0f9e0e01f00d0f110d2c01921804,.diag 2220,.diag 3790,.diag 2220]⟩,⟨150,0xc6cf64,0x8716015000432,[.raw 8 0x9e9e629e9e62629e9e9e6262f8 8 0x1e2d024b2e2d2d04,.raw 9 0x10b85c2e170b85c2e16d96cc2f430b 27 0x12c02162b2329182704bf256e1f641e6e16641401d213640d1615,.raw 8 0x4848487aa2487aa2d4d4de4848 25 0x322432221c0e06042b192a642804267d25322032180a110511,.diag 100,.diag 40,.diag 90,.diag 90]⟩,⟨6,0x89f959,0x1104100111302,[.raw 3 0x2592d925b6 8 0x22e020004022d02,.raw 2 0x17df57f 19 0x5250a240a22022002180211040e050f012a02,.diag 4]⟩,⟨2,0x44ac94,0x10011000211,[.raw 2 0x3df5ff5 11 0x12d02192e012b01261907]⟩,⟨2,0x1185402,0x1101100111200,[.raw 2 0x175f57f 11 0x192e012b01261907012d02]⟩,⟨1400,0x849ee2,0x5010010403120,[.raw 12 0x800800800800800800cc9337800800800d78800 36 0x9c9220202de2d3f2c1c2b382701af250dd62402de1d01d219018c17018c1203ea0e0217,.raw 11 0x64cc989932664c4c8993264bcc989913264c 17 0x3f42d1c2c14270603f42e082703900006,.raw 12 0x6e08706e08708706e078fd39a008706e06e0870 37 0x1c82d082701af2203900c08022b042901fa28642402ac23048d223c202819141803900b14,.diag 400]⟩,⟨46200,0x372b70,0x710160541320,[.raw 16 0xdc58800080008000800080008000800080008000800080008000 44 0x2bf82c5890290184882719e5c8251194f02203e4881e03e4881d03b7b01b2cd81a03b7b019191501b8d80c02,.raw 17 0xfbbf7ddfbeefe4922d2ed7ddfcdf9d7f2f0f157ddfec0ddf77f0f15 39 0x632751d22478a8220626d62d632b15be2a3c94251fe62007de1d27c4180fbc1208cc1137ee0e14,.raw 16 0xa7726d703dfab58272b6bac880c6a772db0239e039e0a64692f0 55 0x13ab2e632c03c8265a9e2542e6240fbc2007de1d0fbc0e0185cc0a1201ab2c632b03e32912952505d01b1adc19158c185ef60b0ac60712,.raw 16 0x5ab370256c0b802960217025a18ff333702570257025b837b837 53 0x2f12620842462ea222af20c089a0a0a48892d392b20ca2802f1271afa253a9a2468a6230187c6220dcc1d0f9e1914a012338c0b18,.diag 13200,.diag 33000]⟩,⟨48400,0x60435d,0x5010010403120,[.raw 17 0x7a3d7833bc19de0cef0677833bce1dda8f374d3d1ebc19f5aefad77 49 0x4dd2c07c82706a02201ecaa0c0876952d792b17d12801a5b72501bd8824039cf2224bd01d2fa21b4bd01901ecaa0b0215,.raw 17 0x111a988d4bbd26235311a977a4bf56607330f83e649bbd25de92ef49 34 0x22b02d0b2c1c90220614a82e05e52c03882716c01f10f01605d0141c901205d00e10,.raw 16 0xdc78dc7841c8dc78dc7841c8eda8eda897b897b841c841c841c8 31 0x19ad82d02e02c02d7e0220603b82702e02606f02006f0191bc01322b0120c,.diag 30250]⟩,⟨730,0x74044b,0x8716015000432,[.raw 11 0x44b896ed625c4b76aed625c4b896ed5dae8f 10 0x4b2d0202ed2e02a22d04,.raw 11 0x42184308610c2184308610b8b7170877dc21 34 0x32c02422b01a1290180271efd2502ca1f04fc1e02ca1604fc1407c61304fc0d1615,.raw 10 0x23972cbd5ef012f57bc0797e5f972f4bd 31 0x732d019622081d1e1b08180816460e0e7325502450222e202e1836116e0c0e,.diag 540,.diag 390,.diag 310,.diag 200]⟩,⟨39000,0x2232e5,0x6010510403120,[.raw 16 0x86bbd6cf67dfa65f97eb4bf192417491b3d930034bf1c85bbae1 59 0x3ae52d03bc2c04a7271bf7253fa42424aa220b961908ae160cc014120cd92e01862b0295291bf7250e921d02fc1810fa1305e40e07b60c6fdc0b14,.raw 17 0x10000800040002000100008000432c9e69d0000cc2c4000200010000 29 0x19b222020cd92d04c92c02842714a81f0f9e16058a1419b212058a0e10,.raw 16 0x6b2179db5ded79db79db79dbb1b7da5779db79db79db95c995c9 45 0x18f266fdc221dba0c37ee0a0807cf2d018f2b2ad428018f2760be2401898e2308901b0b961905a4122cd80b14,.raw 15 0x49f67704b8235f97a665c10ee0a4fb5e7893ecb8217043b82 33 0x189f2240dfe1b089a1402e8120801fa240dfe1d0dfe1805e4140b96121980080c,.diag 20570]⟩,⟨88,0x221abb,0x5101101413021,[.raw 8 0x80808080808033cd80d8808028 39 0x4a62d0b2c2c2b02932515be2404a61d02ca1901dc1701dc1206820e32152c2c2c270f85221907,.raw 5 0xe46108c49c846318 23 0x192e072c0427181f061b18161e12050f082d0622060c06,.raw 7 0x1c3990e1cc97d09c3993264 31 0x102c042914270c2601c8230d8b222820281801a01301c8121915242d052204,.diag 82]⟩]
def pts : List (ProductTerm t3.length) := [(0x1caec323,11,36),(0x28ab093,11,37),(0x1117a89,12,34),(0x5916df5,12,37),(0x9aa867,12,39),(0x7c3b06,12,44),(0xb8780b5,12,45),(0x3807abe,14,34),(0x558a5c8,14,36),(0x12c32f,14,44),(0x1da9cae,14,45),(0xe11d1,15,44),(0x2ef517,16,44),(0xae03e,18,24),(0xd4dbd,18,29),(0x37630,18,41),(0x40941a7,20,35),(0xc7036df,24,34),(0x14b836b,24,35),(0x8ab6c,25,46),(0x54e6cf8,27,36),(0x111c50b,28,36),(0x252c0,28,41),(0xbeca53,29,34),(0x1674317,29,35),(0x4b62ea2,31,36),(0x26f236c,32,36),(0xe0a4b,32,39),(0x3ff49765,34,36),(0x1162043d,35,46),(0x1b5e1cb,36,37),(0x1b6079,36,38),(0xe24020,36,44),(0xcb7cabd,36,45),(0x3174d2,37,38),(0x306e3b,37,41),(94296,38,39),(1604,38,43),(0x22acad,39,45),(70667,43,44),(52311,44,44),(0x34ebd3,44,46),(0x1d40b67,10,35),(0x237a4,11,28),(0x4d0bf8,11,32),(0x2738ac,11,44),(0x43b62c,12,25),(0x37350,12,29),(83714,22,41),(73567,24,44),(0x458744,25,34),(9501,34,38),(0x23adbf,34,39),(0x3b9db,34,41),(0x90ee5,34,43),(0x1865ac3,35,36),(0x22ea6,36,39),(0x87da6,37,39),(0x235ab5,37,44),(0x2a282,38,44),(0x89f8c,41,46),(0x1b9e646,45,46)]
def sqs : List (SquareTerm 13) := [(1901,![10,-79,165,40,1,-96,-40,-33,60,-70,-72,256,-14]),(8233,![23,-87,119,29,0,23,-67,137,-101,77,-182,-85,256]),(0x5aae4,![16,-13,-8,-6,6,3,11,-1,-4,11,-3,7,-3]),(0x595cf9,![2,3,-1,1,0,-4,1,-1,-4,0,1,1,2]),(346,![121,-80,-46,60,-35,81,20,135,-36,110,-106,-256,120]),(6539,![256,26,-239,-102,121,-55,74,-134,-156,148,63,136,93]),(0x26afbd,![5,16,5,-10,-8,-6,-3,2,-12,1,9,-6,-2]),(0x699d7,![2,-6,5,6,-5,1,-3,16,-7,-8,9,0,-1]),(3779,![89,-11,24,108,-41,-76,-48,-4,-57,-162,172,256,-156]),(4501,![153,53,51,45,-168,91,-60,141,-256,14,110,-137,111]),(0x4fe67d,![1,-1,-4,-1,2,2,0,0,0,4,0,-2,1]),(30627,![16,-4,-3,1,1,0,-11,12,1,-8,6,-1,-1]),(0x20db12,![4,2,-2,-2,1,-3,3,-4,0,-1,1,2,-3]),(29439,![64,27,-35,-25,19,-44,50,-59,3,-20,12,27,-47])]
def scale : ℕ := 0x56254a329639f6b384900
def width : ℕ := 131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t3 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C05.N3

namespace W22Vega13.C05.N4
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t4
local instance : NeZero t4.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,0x1a46538,0x1000110121100,[.raw 2 0x1fd775f 45 0xa2e012c0a250182243c2302191e18021704120210060f0c0e5519042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨550,0x147b87c,0x5101401312001,[.raw 10 0x1cc6b9f4731ae7d1d673276e89f47d0e6 27 0x28242822181f081b1a162812080e460010642d2f2c1b271e160509,.raw 10 0x14b52f0d4655fc3523d4c835f70dc3613 34 0x32c04261e230a1d081902182013321208111201e12d012c052732241e2303ea220c,.raw 11 0x3f47e904a04606824fd1fa3f47e904a093f4 20 0x142406120403fe24371d371b371837142b12020d,.diag 520]⟩,⟨5290,0x1ab00e4,0x7116541030211,[.raw 13 0x11143f81fc15e59c088a1fc3381736b9b6700fe07f0 50 0x142d212b02d9252824282201922002c21c081207980e1202c52d0d2b01e6250ca22403cc23058a2201de2005b21801821212,.raw 10 0x1715c5715c5715c5715c7fbfed715c571 30 0xcb32909ad2601d6fb2516e2210f9e2016e21a0f9e180f9e0e0f110d2c02,.diag 2220,.raw 10 0x3241284ac9324c904ac9324c93241284a 24 0x29aa2404911d04911b01ed18049114049112020d01921802,.diag 3790,.diag 2220]⟩,⟨2,0x1a93954,0x1101102111000,[.raw 2 0x175f57f 23 0x322e012c012732220a1d0a181e12320c320b3213012d02]⟩,⟨90,0x130c9c8,0x7615014302110,[.raw 7 0x3c78f1e4678f2346dcf1e6e 25 0x12c0127020e06012c05280a240a22081f0816081232000211,.raw 8 0x6f976f979747d38d976f476f97 38 0xf2e1e2d0a253c23018c22021b041a101806161210080f040e1407031b2d2e1e22081d1a1208,.raw 7 0x5050a2850a07ad50a141428 26 0x3c2e0a2d0a25021d061c02131a120810040e040d140a22081804,.diag 10,.diag 50,.diag 50]⟩]
def pts : List (ProductTerm t4.length) := [(0x165dbc3e,9,18),(0x24ca23f4,9,46),(0x2ff68c4d,11,36),(0x13be3d3c,11,37),(0x2f6bbd7,12,18),(0x6af65ac,12,25),(0x751b21,12,39),(0xa1253c,12,43),(0x12d7812,12,44),(0xeb8642,14,14),(0x8d9460,14,22),(0x2a7ab9,14,37),(0x143b71,15,44),(0x4419bb,16,44),(18431,17,39),(0x1ba039b,18,18),(0x2e8f7b0,18,29),(7892,18,41),(0xde74e,18,44),(0x14ee9021,20,34),(0x3ff9e29,20,46),(0x50278,22,38),(73123,22,41),(0xaef06,24,24),(0x78d0a3a,24,34),(0x2383d3e,24,37),(0x6ab5596,24,46),(0xb0a1b68,27,36),(0x1769594,29,29),(0x5c9bb80,29,34),(0x277c3d2,29,37),(0x1dd4b13,29,45),(0x83edfd0,29,46),(0x863baa0,32,36),(62122,32,39),(0xdfd20,32,44),(0xbcb2da,36,39),(0x670517,36,44),(351,39,39),(0x25b72,39,43),(0x1ced43,39,46),(0x1a3fbcd,9,12),(0x3e9cf39,12,12),(0x546fd,11,22),(0x317c700,11,28),(0x64a0b8,11,39),(0x60f91a9,12,22),(0x11801798,12,34),(0x48a98b,12,46),(70783,14,46),(0xdaa4b,16,34),(0x1ac4e3,18,20),(0x7558f,18,24),(0x9db046,18,34),(13452,18,39),(0x1844a6b,18,46),(0x111a0bd,19,34),(0x31a76,19,44),(0x1a6a2,20,24),(0x1ac8e,20,44),(0x74e7e,22,24),(0xef042e,22,29),(0x70aba,22,44),(97820,23,29),(0xf8cadf,23,34),(0x1afb4,24,28),(87140,24,40),(0xd064a,29,36),(26539,29,44),(0x551c47,32,34),(0xa604ec0,34,36),(0x2c88d,34,39),(0x2e196d,34,41),(0x28609,34,44),(0x922cf0,36,36),(0xa27952,36,37),(0x174c94,36,38),(18077,38,46),(71664,41,44),(83647,41,46),(10243,44,44),(0x176cc7,0,10),(0x1eae9f6,0,14),(0x3d0ca7,0,28),(0x110272,0,29),(34692,0,44),(0x23f32,3,44),(0xa5dbdd,4,34),(0x5247c,5,44),(0x557d2d,6,34),(0x22519,6,44),(0x10155da,7,10),(0x45f93,7,28),(0xa6c7d1f,8,34),(0xa04f1,8,37),(57341,8,44),(0x41367c,8,46),(0x8a9a1,9,34),(54130,9,37),(0x15d65014,10,11),(0x69e9b1,10,13),(0x270795,10,14),(0x2a42a0,10,18),(0x3ef3d,10,23),(75760,10,24),(0x7de619,10,34),(0x24eee7,10,36),(0x56327,10,41),(0x143aa0,10,44),(0x43a7c1,11,31),(0x11e7eb2,11,32),(48699,11,44),(0x33ff2,12,19),(0x8b484,12,20),(0x43241fb,12,24),(0x189be,12,29),(0x551ebd6,12,35),(0x7f825a,13,22),(0x1281ce,13,28),(0x2a72b4,13,34),(0x2e10a,13,44),(0x2e680,13,46),(33406,14,15),(0x18b07,14,18),(0x812d54,14,28),(85706,14,31),(0x518ff2,14,34),(0x47964,14,36),(0x1bfb8,14,44),(0x71de7b,14,45),(8513,15,15),(0x1af919,15,34),(0xee4738,15,36),(0x72dd28,15,37),(10588,16,32),(0x12a5658,16,36),(0x1173680,16,37),(11327,16,38),(7612,17,18),(0x810860,17,34),(20964,17,44),(0x607f0,18,21),(0x4f0f2,18,22),(10118,18,25),(0x42902,18,28),(0x11a69b,18,35),(2374,18,37),(25091,18,38),(0x8dd6c,18,40),(0x1042a3b,21,34),(0x454be,21,44),(8285,23,28),(0x1ec79,23,44),(0x79aa1d,23,46),(78026,24,32),(0x7d4cd,24,38),(10672,24,39),(7345,24,44),(61731,25,34),(11294,25,44),(0xfe139,26,34),(0x291f1,27,28),(0x30a46,27,32),(0xb35eb,27,34),(0x4cafd3,27,37),(0x3113dc3,27,46),(69639,28,29),(0x1205d0,28,34),(0x46ea3b,28,36),(40454,28,41),(0x50dcc,28,44),(0x2920b1a,29,35),(5912,29,39),(0x487bf,29,40),(22711,29,41),(2214,30,44),(0x798fd,31,34),(0x12d8548,31,36),(0x616cd,31,38),(73267,31,44),(0x12919b7,33,34),(0x3aa0d,33,44),(0x224fc5,34,37),(0xa09ad5,34,38),(0x1ed34a,34,40),(0x1f2b41,34,42),(0x2229ae,34,43),(0x2aea41,34,45),(0x11d1cc,34,46),(38866,35,44),(0x2996e2,36,46),(0x5b177,37,38),(0x6a393,37,39),(10297,37,44),(0x34675,38,39),(12855,38,44),(2798,39,44),(18045,40,44),(936,43,44),(95834,44,45),(12482,44,46)]
def sqs : List (SquareTerm 13) := [(0x800fd90,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0xe9505cf,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0x17012f9,![0,0,0,0,0,0,0,0,0,0,0,0,1]),(0x1ca01d3,![1,-1,0,0,0,1,0,0,0,0,0,0,0]),(0x4e8b4e0,![1,-1,0,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t4 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C05.N4

namespace W22Vega13.C05
open FlatCases
theorem solve1 : AffineWireTree.Solves t1 goal := N1.conclusion
theorem solve3 : AffineWireTree.Solves t3 goal := N3.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := N4.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve3 solve4
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C05

namespace W22Vega13.C06
open QuadraticCertificate FlatCases
def t0 := roots 6 true
end W22Vega13.C06

namespace W22Vega13.C06.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨14400,0xc5c1000,0x1101706540321,[.raw 14 0x10d53c4e5254f70dcea7564c18d8e45da7569d594964c1 52 0x212a38a02908d11d06e11806cd121cf91004830e10ff0c0b910b1201872c14a829022722c924258e23461914162bae0a32800712,.raw 14 0x24a67999e66929a4a6929a4a69298dccc6f2b7c7998dcc 41 0x1d42c06de2a01959c291f872857d92507d42007c01c07d4184fce0f1bca0e0315432c752702c01706,.raw 15 0x338067014b019c03380a580ce019c06bc067014b029603380 20 0xcc0120201a02b38a02916c00f3ec00a3ec0070a,.raw 15 0x46007e54fcaa13e49848c00813b5d937288c00fca9f953728 44 0xb2c06eb2906d22409b023099220039a1f06b419039a15039a1202de0e6e0d164c270784244bb22202de1708,.raw 15 0x3fea7fd4ffaa033bf6d7fd5e0a9ff5404e809cffa9ff53fea 31 0x22a7d24040d2c01e1290827022601fa233c200a1c4617780d03bbe0060415,.raw 15 0x34fb87a71b05a7ded3b69f71b05a7dc6c18d82d3ee360c6c1 27 0x5b2a078e1805ee0b065b2c29b4240e9c1d078e1701961405f8100c]⟩,⟨2,0x31cf84e0,0x1110110101120,[.raw 2 0x15d775f 27 0x321011e011a02170215031401130e10020f010d140b2817012902]⟩,⟨2,0x23459bd4,0x1100110121100,[.raw 2 0x17d775f 26 0x42c012b01c824281928180a17320f03c20b01e1110129020a04]⟩,⟨2,0x1836e084,0x1111301020011,[.raw 2 0x15adff5 31 0x12c37243c230221181d0c0d01820c410f012c19290126192432223207190d,.raw 2 0x2a7aaaa 15 0x11d011b0118011401120a0b012402]⟩]
def pts : List (ProductTerm t0.length) := [(0xe02dbeb0,7,23),(0x465dc5320,7,35),(0x125268aa,7,38),(0x16b679b6,10,39),(0x7cdfb0a7,11,29),(0x15272cff6,11,41),(0x49e8e619,12,23),(0x1fb6cb130,12,34),(0x15ac2974a,12,35),(0x264883c02,12,41),(0xb451dfe,13,13),(0x1cfc839f,13,22),(0x1c7c880,14,22),(0x821f5662,15,36),(0x5b68cfe,15,44),(0x49be3420,16,34),(0x5045cc5,16,44),(0x66aff266,18,34),(0x5b2048e0,18,36),(0x7a84b7,18,42),(0x67cf6f5,18,44),(0x1196ebeb,22,23),(0x16df53b,23,23),(0xd8703d1f,23,35),(0x12f369e,24,38),(0x4ae7a5a,24,41),(0x4dac313,26,44),(0xdb43386,28,28),(0x24ef0d30,28,29),(0xa83d541e,28,36),(0x1f57b51,30,42),(0x6e296b28,31,36),(0x99e594,31,42),(0x2b2835f,31,44),(0xf250dac,36,38),(0x95b59ce,36,39),(0x452334a,36,42),(0x3ad096d,38,41),(0x27d6ca,39,39),(0x35544a3,40,42),(0x1f010021,0,34),(0x54391b5,0,44),(0x1a47bf2,2,34),(0x29589f0c,7,18),(0xe05c4d84,7,36),(0x5316d14,7,42),(0x1e2f7d76,10,18),(0x6bb25ff0,10,31),(0x8edb249,11,38),(0x15310c07,11,44),(0x150769e,12,39),(0x9eb7fe,13,16),(0x98ded35,13,36),(0x258834,13,39),(0x91b7ac,13,44),(0x1512c18,15,18),(0x50d61d0,16,16),(0x6d34224,16,31),(35474,16,42),(0xd1bca25,18,20),(0x17ec931,18,38),(0x37481d,18,39),(0x1cf341,18,43),(0x8091077b,20,34),(0x4e60804,23,24),(0x6e99379a,23,34),(0x4445a6c4,23,36),(0x89ba51,23,39),(0x9487476,24,35),(0x35d2765,24,42),(0xb9291d,24,44),(0x794517,25,44),(0x235f3cd,26,34),(0x7c86e7,27,44),(0x42f09d8,28,31),(0x4c8dc0,29,38),(0x2aeb36,29,39),(0x80b94b8,34,38),(0x312d0831,35,36),(0x2aa2838,35,42),(0x1135f21,37,42),(0x1f175,38,39),(0x8b8c02,38,44),(9612,39,41),(0x1ea994,42,43),(0x998cf,44,44),(0x7f17e7e,0,36),(0x1f5dc,0,42),(0xbc5ee8,2,44),(0x9eec10,3,34),(0x39402d,3,44),(0x1f7e0,4,44),(0x12932255,5,36),(0x324c08,5,42),(0xd32514,5,44),(0x452db9a,7,7),(0x5c0017be,7,12),(0x1585457,7,14),(0xb945c22,7,15),(0x24ba9dd8,7,25),(0xf7f3e,7,39),(0xeea9a4d,7,44),(0x56d7d448,8,34),(0xc8a9fcf,8,36),(0x477134,8,44),(0x44c728,9,44),(0x139dbb7,10,13),(0x2e4bd92,10,16),(0x1e5f104,10,22),(0x4ffbae6,10,28),(0x216ddfeb,10,34),(0x2b44c93,11,11),(0x439de237,11,27),(0x1158e38,11,30),(0x5d715342,11,32),(0x7ab4607f,11,36),(0x4f2f59,11,42),(0x5be5843,11,43),(0x22dc9552,12,22),(0xc3f669e0,12,25),(0x28fc54,13,14),(0x42396d7,13,28),(0xcb105b7,13,31),(0x4c6a95,13,34),(0x1c99afe,14,28),(0xb14b4fe,14,31),(0x126ec400,14,34),(0x90ee5a,14,44),(0x1a7ed89,15,23),(0x6c4a04a1,15,34),(71044,15,39),(0x3099a,15,42),(0x398ab78,16,22),(0x16cbed0,16,23),(0xae32bae,16,28),(0x2dc1852c,16,36),(0x5646b9,16,39),(0xbede703,17,34),(0x44d1275,17,36),(0xa2b572,17,44),(0x4c15d7f,18,24),(0x5a8243c,18,27),(0x5bcb04,18,29),(0x2c729733,18,41),(0x7dd4ce9,19,34),(0x1d99c4b,19,36),(0xdd460,19,42),(0x4e585e,19,44),(0xcf2a98,20,39),(0xc2898,20,44),(0xf76b3,21,23),(0xaf1d6bc,21,34),(0x9dea0,21,42),(0x2e1d54,21,44),(0x22ff5e24,22,34),(0x56d31d,22,36),(0x356144,22,39),(0x54117,22,42),(0x110febb,22,44),(0x16b014b,23,25),(0x3366d11,23,38),(0x10040a4,23,42),(0x3e57324,23,44),(0x2fd11b2,24,24),(0x49e356e,24,25),(0x1107ca76,24,34),(0x285bb451,24,36),(0x1a26d86,25,36),(0x1c1fb9f,25,42),(0x2dc3f64,26,36),(0x6b339,26,42),(0xe37708,27,34),(0x1ce6340c,27,36),(0x976a8b,27,38),(0x84cada,27,42),(0x17df5ef,28,34),(0xa5d3f9,28,39),(0xdd732,28,42),(0x13b5f3b,28,44),(0x3f51b6c,29,34),(0x62bfb1e6,30,36),(0x1471441,30,44),(0xc7916b2,31,34),(0x44310ab,32,34),(0x7e5a029,32,36),(0x93801d,32,42),(0x130e6b,32,44),(0x10e5e3b5,33,34),(0xa565e,33,44),(0x1d4344835,34,36),(0x1cb67ba,34,39),(0x9e00499,34,40),(0xfd10462,34,42),(0x4d1555,34,43),(0x2b3d05a,34,44),(0xb37aef,35,44),(0x863ad32,36,36),(0x23eb1ce3,36,40),(0x2674ea,39,44),(0x131d974,40,44),(0x3baa756,41,42),(0xfa200,42,42),(0x9e997e,42,44)]
def sqs : List (SquareTerm 13) := [(0x11a870e2c,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0xb65310,![0,0,0,0,0,0,0,1,0,0,0,0,0]),(0x24954f60,![0,0,0,0,0,0,0,0,0,0,0,1,0])]
def scale : ℕ := 1
def width : ℕ := 54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C06.N0

namespace W22Vega13.C06
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C06

namespace W22Vega13.C07
open QuadraticCertificate FlatCases
def t0 := roots 7 true
end W22Vega13.C07

namespace W22Vega13.C07.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 3 → CachedRows.Data := ![⟨15000,0xa0eebb00,0x1111511043211,[.raw 14 0x3c70f1c3c749b6fb90f1c3c7f97fe5fe5f797d0f1c3c7 43 0x192b03f42103f41f03f41701fa1501fa1403f41305ee0f17b80e1202932c3acc2902ac2657f2247598220a,.raw 10 0x17c5f17c5f17c5f17c5f17cf53d45f17c 24 0x1c02d542707c01f781e07c016781408b812780d100c2c02,.raw 10 0x1715c5715c5715c5715c571feffb5c571 30 0x4e3c3290ba8267190210186ba1d71901a0186ba1902fb880f150f0d2c02,.raw 13 0x100080040002b5ea680040020010008004002001000 23 0x1da62405ee1d05ee1b05ee1805ee1405ee120c1da62402]⟩,⟨14400,0x87f4b000,0x1100510143120,[.raw 13 0x1441a20d106883441a20d1068820eba20d1068820eb 27 0x2d2b0dcc2502a6210ba01d02a61a0ba0190ba01011ca0310632702,.raw 15 0x3bbf777eeefdddfbbbf777eeefdddfcf15e7feeefdddfcf15 23 0x63270201bd2d5a2107841f5a1707de1607841203c20b0e,.raw 14 0x3e00f83c208c81ce00f83c200f83c200f803e0f083c20 32 0x1a02c0a80190a801802c0130cc00f64800b0cc0070e38a02932802470c00a06,.raw 14 0x20008002000e403f408002000800200080020008002000 23 0x3280240206a02405d01d05d01b05d01805d01405d0120c]⟩,⟨2,0xd533a100,0x1110110101120,[.raw 2 0x15d775f 29 0x321031e041c061a0117031503112610020f020e050d1e085a19012902]⟩]
def pts : List (ProductTerm t0.length) := [(0x21c8cbc27,7,21),(0x4ea940fe5,7,35),(0x3f3ec0ad,7,38),(0x280566da,7,44),(0x44ee1d3de,10,31),(0x30826bba,10,45),(0x1bde04234,12,23),(0x587f896ec,12,25),(0x2fcd6c550,12,41),(94058,14,16),(0xae79472b,14,18),(0x4ff4c7fa,14,22),(0x6299fc5c,14,31),(0x74f2d97,14,39),(0x1e27f407,14,44),(0x1ecd625b9,15,34),(0x17d45464,15,44),(0x109a992a4,16,36),(0x258693e3,16,44),(0xd8b41a8,18,18),(0xe16c078b,18,34),(0x38613cfab,18,36),(0x1a004433,18,44),(0x1803bdc16,21,34),(0x6ebecf6,21,39),(0x7b6ad78b,22,23),(0x17937f126,23,35),(0x354e6e,24,39),(0x5c6c9f5,24,44),(0x1372b94c,25,34),(0x1ff66661,27,34),(0x1516ffa1,28,28),(0x61ba9aa2,28,29),(0x5c04d534,28,31),(0xd15d80,32,39),(0x22436c11,36,38),(0x1bbbb8cf1,7,7),(0xe63b6c53,7,12),(0x144dd87,10,11),(0x3673ce60e,7,22),(0x70b4958d,7,25),(0x2b1a3d2,7,45),(0x1fd8e1d0,10,27),(0xb1850a,11,22),(0x493afd4ee,11,29),(0x272ec073d,11,41),(0x6e6d94c3,11,44),(0x1439820b,12,22),(0x50594511,12,35),(0x11acf267,14,14),(0xce491cb,14,28),(0x22dfeb53,14,34),(0x279d1c9e,14,36),(0x26b4189a3,14,41),(0x82d0e6,16,39),(0x220a2320,17,36),(0x273d3f6e,18,28),(0xb7c0dac,18,39),(0x7c51971,19,44),(0x11c0ea25c,20,34),(0x35861a,20,39),(0x5a4e9c1,21,36),(0x6e4addd,22,36),(0x1b9195,22,39),(0x36502ca3,23,23),(0x3d9d341,25,44),(0x3b61386f,26,34),(0x773d1866,27,36),(0x848cfff,27,39),(0xb955df78,31,34),(0xb120d4c6,31,36),(0x52b0a74e,32,36),(0xbe927545,33,34),(0x4119e518b,34,36),(0x183a8156,34,39),(0x52c8973,34,44),(0x218a14ba,36,39),(0x105ab45,38,39),(0x526684f,38,41),(0x322ec,38,45),(0xac74ff,39,44),(0x1ea5bdb,42,45),(0x3114fb,44,44),(0x15be55,44,45),(0x16a324702,0,14),(0x4759bb8,0,16),(0xb4b5caa8,0,34),(0x86ddf325,0,36),(0x241597,0,39),(0x104a7a5,0,44),(0x11c10aa1,1,34),(0x86a6311,1,36),(0xf226958e,2,34),(0x3a9b3e23,2,36),(0x86343ba,3,14),(0x749da8c7,3,34),(0x1a235c43,3,36),(0x4beb46,3,44),(0x25e9210,5,14),(0x1969d6c51,5,36),(0x120a90b,5,39),(0x32908b0,5,44),(0x81f3461d,6,34),(0x39f7029,6,39),(0x64b1698,7,10),(0x3cd4fb12,7,15),(0x6766331,7,16),(0x5315335,7,20),(0x809cbc05,7,23),(0x112b4219,7,24),(0x44dfd16,7,34),(0x163609d7,7,36),(0x1bb0ee,7,39),(0x212c29a67,8,34),(0x9f90e01,8,36),(0x1185cdf,8,39),(0xc7f847c,9,12),(0x12b42e,9,39),(0xa1708b,9,44),(0xdf3658,10,13),(0x657b09a3,10,34),(0x5c7dd48,11,14),(0x1f2f5c5b,11,21),(0x2711cd93,11,27),(0x492677a6,11,28),(0x1ffa1a08,11,32),(0x31aba514,11,35),(0xb8f2f135,11,36),(0x626854,11,39),(0x9e745d3,11,40),(0x541fbbcb,11,42),(0x14ed776,11,43),(0x3c87aa74,12,21),(0xd881774,12,24),(0x5e9af6f8,12,27),(0x1b9cb8a2b,12,34),(0x2d2f9b6,12,39),(0xceb35e1,12,40),(0x1184fc7bb,12,42),(0x706049e,12,44),(0x6306d22,13,22),(0xfebfdf,13,23),(0x36c0bc,13,28),(0x5262bda1,13,41),(0x18ae0323,13,42),(0x1faf224,13,44),(0xc24825f,14,19),(0x61fcbfd,14,21),(0x38eac1f,14,23),(0x2cd7af3,14,25),(0x28bddf,14,26),(0x12e2b5f6,14,27),(0x18a3b36,14,29),(0xa348b4,14,30),(0x18c45da8,14,35),(0x9a8db,14,37),(0xf594890,14,40),(0xa472a93,14,42),(0x7a4de1,14,43),(0xa8909db,15,23),(0x3fa228,15,27),(0x101f16f98,15,36),(0x160e68,15,39),(0xe1da103,16,22),(0x41d946b,16,23),(0x1f562f0,16,27),(0x206be,16,28),(0x13d31679,16,31),(0x210abcece,16,34),(0x251afd4,16,35),(0x77d111a,16,42),(0xd74182bf,17,34),(0x1a0a842,17,39),(0x4b57ecd,17,44),(0x633a22,18,21),(0x7d14868,18,27),(0x2e24b3c5,18,29),(0x68377d,18,32),(0x1136e86,18,35),(0x13e1d189,18,41),(0x10239eee2,19,34),(0xecf4481,19,36),(0xc5d3cf,19,39),(0xa4c49b1,20,36),(0x1ed754,20,44),(0x2e3a85,21,44),(0x6801f958,22,34),(0x1fa652,22,44),(0x3c77d7,22,45),(0x1af1588,23,24),(0xd24372,23,25),(0x1b3b3eca4,23,34),(0x17bddb04,23,36),(0x11f995b,23,38),(0x717f7d,23,39),(0xab739e0,23,44),(0x3e1fca,23,45),(0x3a59f578,24,34),(0x201ee799,24,36),(0x23a3b8,24,38),(0x2ec17,24,45),(0x1ebdc1,25,38),(0x59df41,25,39),(0x2eb6c406,26,36),(0x1d86670,26,44),(0x1acd05a,27,44),(0xb22308d,28,34),(0xd90dcd64,28,36),(0x2d71d9,28,39),(0x27d5e,28,45),(0x2c8e28,29,39),(89072,29,45),(0x2f4846bc,30,34),(0x18a37d86b,30,36),(0xe6612,30,39),(0x2bc3edb,30,44),(0x25720b,31,39),(0x2bcc766,31,44),(0x591291d,32,34),(0x944ec,33,39),(0x1ab4893c,34,38),(0x210b5de9,34,40),(0x1afa96a6,34,42),(0x8691e6c,34,43),(0x1141459,34,45),(0xa43f989,35,36),(0x2de612,35,39),(0xdbb7e6,35,44),(0x8209b,35,45),(0x7fa2975,36,36),(0x56c05cd2,36,40),(0xee0cad,36,43),(0x315c382,36,44),(0x5a42d0,36,45),(0x71460f,38,44),(0x32aba2,39,39),(0x76a24d,39,40),(0x6b1c21,39,41),(0x54cd92,39,42),(0x9f00d,39,43),(0x35b4081,41,45),(0x4e05e3,43,44),(0x50ed97,45,45)]
def sqs : List (SquareTerm 13) := [(0x2a4fcea70,![0,0,0,0,0,0,0,1,0,0,0,0,0]),(0x11c7169d,![0,-1,1,0,0,0,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C07.N0

namespace W22Vega13.C07
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C07

namespace W22Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l3 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1]
def t7 := AffineClosure.positive t3 l3
def t8 := AffineClosure.negative t3 l3
def l4 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t9 := AffineClosure.positive t4 l4
def t10 := AffineClosure.negative t4 l4
def l9 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13 := AffineClosure.positive t9 l9
def t14 := AffineClosure.negative t9 l9
def l2 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
def l5 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,1,1]
def t11 := AffineClosure.positive t5 l5
def t12 := AffineClosure.negative t5 l5
def l12 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15 := AffineClosure.positive t12 l12
def t16 := AffineClosure.negative t12 l12
end W22Vega13.C08

namespace W22Vega13.C08.N7
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t7
local instance : NeZero t7.length := ⟨by decide +kernel⟩
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1f2e25c0,0x1101001010021,[.raw 2 0x177ddfd 6 0x12c02012702]⟩,⟨2,0x12d90db5,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012c02]⟩,⟨2,0x6eb3452,0x210110101100,[.raw 2 0x3dd775f 6 0x12e02012c02]⟩,⟨240,0x1aabb9f,0x1000410131120,[.raw 5 0x7b5ad63d8f639ed6 18 0x282c2825101e0d1d1019101410100e031d02,.raw 8 0x19e6e6be4619e619fa1919e6e6 38 0x3c2d3c2c03264b2501b424782306193418060f7807021514253c230820211d040e100d14030e,.raw 9 0xf88643269ac7c431f0f87c3e2190c 18 0x3c240418043c240c1d0c1b08180c140c120c]⟩,⟨153560,0x591e889,0x1701600541302,[.raw 18 0x1cc69a0d868361a5e25724ba41de978969385846b3d0ce2cd1a5e26bd09 60 0x698e32d39b92a50e12814b688250682a824038ba82240f61d26e0194b801403888e1205154fbf2e01c02b019a882322d01d2ed01b27ee194eb60e0e,.raw 17 0xe1948a15450a9c3286980974e748d06dd4b50273cc6490b5969acb4 55 0x381942d60f02c55eb2a6bbe2611a4d92502b88e240eecb22201d8be1d01a3cc1873a81105157e8c251ee81f0aca1944a20e02c798060a,.raw 19 0x3ed4082580fb50209603ed407da8104b01f6a066a987da80fb5020960412c0 50 0x25c02d0202d1c02e0ca6d82501b3f82106a9e82005a2e81d01b3f81a05a2e81906a9e81801878013049be80f07b0e80d0917,.raw 19 0x3f54c7ea9904039faa63f54c8201cfd53326923f54c7ea990403a08073f54c 50 0xada120206c7e42b0ff7bc2a09afd82904b2ada0270bacdfc8235ddcf0201c8f881a41cde81841cde813018494961202c515,.raw 19 0x3aca4846790b7e95e026047c80ce508cf1d6523fbb475949019ca16fd4233c 31 0xfe8181fd01423f61203e1a0090806c8bc2423f61d23f61b148e1804a6140a,.raw 16 0x16e7e919e91916e7e919e91916e7e91916e7e919e91916e716e7 14 0x1d2992c068ba60b0401d2992e02]⟩,⟨64800,0x6a58d48,0x8117651040312,[.raw 17 0x10db06ab8355c21b60d5706ab8391c1fd610db06ab84a74271a1e190 47 0xf802e03b02810c01f0616f02b18e02a0383c0251e802117e01f1e80170188a0162be0134ee0120de0111e800e0517,.raw 16 0x77a5369b3245b1bbdb055b85279bb1c5fb7bdb05db05279b279b 53 0x1c902e04ab2d03902a54b0256bc0245f802310c02046800e56a0061217e52d38a0251e802211a02016c01d38a0180ba01133a00910,.raw 16 0xca5b4685b5434685ca5bb5434685ca5b4685ca5bb543316d4685 38 0x183eb2e6edf2c04ed290afc2602929c253d961d3d961908b81008b80e120183eb2d08b81204,.diag 54240,.raw 15 0x5950b2a06822ca8595034116542ca85950b2a06820d045950 21 0x1fd902419a81d19a81b19a81819a8140a19a81202,.diag 18880,.raw 14 0x3590d640a70d640a7029c359029c359029c0a70d643590 12 0x2b902d03a4800c042b902c02]⟩,⟨67000,0x1560246,0x7601501413002,[.raw 17 0xe78074a1426a6e0d45e9683f3b9e01cf00dc2c6e165255692abe1e4 56 0x380280baa250291ea245a170cfb120a11ca2e0cfb2b33b12a3088280ebfee250ad9922307841d7aca1b0181ce160298ee0e10aa9e090a17,.diag 30280,.raw 16 0x55dd48c7be8d55dda05bcba34a89f52955dd8a358a35cba355dd 39 0x28c2b02cf2a01af942303c222059e201a961214f8110e028c2975e3273cb22316d422059e190a,.raw 17 0xffd278be45114ba7ddd8a8478bc5f1ffa4f17c7fe9423c6288af17c 34 0x5de1d0aa21b0aa2180df51201f594090a0380a62408971d03d31b03d3180df5140a,.raw 17 0xcccae9414ccd999953336999b3332a666cccca999b4ccd99994ccca 13 0x66b62c020285dc2e019fa62c04,.raw 17 0x1f8e3866abccae19aaf32b7995c3355e6570cd57995bccae19ab0cd5 13 0x19d52d0201ec872d0285dc2c04]⟩,⟨2840,0x23caf77,0x8716051040312,[.raw 13 0xffb77fbbfdff6eff77fbbfdff6ffb77fc71638ba17 33 0x472801fc1f050510d22b0c9a2a7ce72544da1f5ea61616981331f6121698114111,.raw 12 0x85245445488eca671e324baad40ca6ca6324324 54 0x602a10f02508ae2412902304b02002b41f019a1d0ed80e0bf006051306822d0aee2503d6240bf02204a82003ce1d0dc01802b4110511,.raw 10 0x31cc7056c731c15b1cc731cc705615b1c 23 0x472a029c290def2702e32645ab2505c60d050d018e1202,.diag 2126,.diag 1202,.raw 13 0x1098d403da2130f687b44261ed10987b43da2131098 11 0x1982e0201982c13e80b04,.raw 11 0x78b53b58d4ed63ac6a76b1a9dac758d4ea9d 14 0x2e32c0caa0c0404f72d02942c04]⟩,⟨3260,0x461f1fd,0x7601501413002,[.raw 13 0xe7286547627e88f07c03ef1ce4d1e68f4c8a8d9b24 47 0x142801aa250b82244218361736120c05a32e01da2a01ac2833e12521fe2304d81d028e1608f40e1fd20902ac030515,.diag 1670,.raw 12 0x6ec4949806ec778bd8598d686ec836836bd86ec 37 0x212b5d2a1cf4230a942204d82007a21202ca11050f022904f62702a22302d42278192e0d0c,.raw 13 0x100e7624241271b808483b1201d00e8074242120ec4 20 0x421b5c120b8c090612a4245c1d1a1b5c185c140a,.raw 13 0x1005e5bbfee00affb7fdc015ff70057fdbfee00b005 9 0x52e02052c19b20b04,.raw 13 0x18ed6c2c9edb0b27b93db6164f6d8593dc9edb0ad85 14 0x1aa2d06a52c040bb42d06b92c04]⟩,⟨1680,0x370b2fa,0x1908706541302,[.raw 12 0x6c56d46d46d43056c577654e935926a9daacbd8 56 0x26d62e02f72d09a42a0980284ab5250194ea244592221de21d0ea61810d2170ea6140fbc123219062805822502ac23031d01870e01a2060c,.raw 11 0x313ab9573263c7ad7930bf25f11d1ef2664c 38 0x4d82d01872c1b2a30260ba02503c22404ba2303e022062001ba1102152d1d781b3019510e08,.raw 12 0x934934934934934934934934d5c6cc6cc6cc6cc 23 0x2b42502542601e02106c81d01e01a06c81906c80f050d,.raw 12 0x7aa8d67aa8d67aa7aa8d6e3a85672a72a856856 41 0x1962d40250405ee2e1b2a05a32716a22303ea2201ac20028e1c2c1a038e1903d81362110196090519,.diag 378,.raw 12 0x7887888b4788e188b47887887887888b48b4788 17 0x3c120206c824541d541b5418541418120c,.diag 540,.raw 10 0x7ae1b861eb86e187ae187ae1b861e87a 11 0x3862c07840b0403862e02]⟩,⟨37310,0x527e937,0x7600105411302,[.raw 16 0x6d07640b640b92c347a06d0792c3509cab1e56aa7315c789c789 57 0x288922e02c7842d5f2b1afe2a1afe2804e5d62507b62119941b07b6160182e8121a8b0e7de40b58d60a071b34e3250f8c1d12d8190baf0e08,.raw 16 0xa479ad75ad75e5bf4632a8f7ad753d363f2a3aaca8f7ad75ad75 44 0x8fe2d02eb2a0191df2501f39024018bc42336da203aa61803cc1102110d2a01e61d01e61b29a70e70ca090a,.raw 17 0xec41785fc51cde693066387fabdf1f3042efc5816fc279ded9af6cd 54 0x1a912c03c22501e61802e81201821102e8100c07ab2a019ba3271c902402eee62302aede223e8e2010f01c1fc61928a01704fe120415,.diag 13260,.raw 16 0x9419fda56be794196be76be794196be794196be76be794199419 12 0x28992e0228992c01d38c0b04,.raw 15 0x770511f7dc1447df705ee0a23efb8288fbee0bdc1447d88fb 11 0x6e852c47b40c046e852d02]⟩,⟨1310,0x18342ac,0x1601540111302,[.raw 10 0x9ab7adec42dec1b10269441a234c4310 35 0x2b62d01b42c112a152804f625322402b6233222081d341214221d5c1b0a1901a00708,.raw 11 0x4668cd19a3309c8cd6e9703126256eadd5ba 45 0x4bf2e04bf2d3f2a34260dbd2508fe2404a622322003cc1d03fe1801e611051701aa2502a22301880e02d40608,.diag 130,.raw 12 0x7348888884bec527de8887347de7347de888888 18 0x22182214221204f6090807ca24221d221b06,.raw 9 0x3de1f0c7bc3e18f7863de1f0c7a3d 11 0x1c32c07980b0401c32e02]⟩,⟨720,0x67a77e3,0x9817610504312,[.raw 10 0x1eb7acddbe5eb376f97af7b57c5b9dffd 36 0x5a32e05a32d202a212808fe25028e0e050d0d2a0c28058a25028e1d028e19028e12050d,.raw 11 0x3fc7f8ff2033fc7f9019fe4067f9b31fe406 26 0x21002012b012a322514200a1b14180a150a11140e1a96020515,.diag 140,.raw 9 0x16cb617ad96c2f7bad96cb6380bcea 38 0x4b2e4b2d172b1c2a142909fb2701962416a2230c8e2214203c1d50190a191c121a1101820606,.raw 8 0xc8c814c8c814c8c8c8c81414c8 15 0x2e824241d241b241824140a241202,.diag 130,.raw 9 0x33e6f3467cde68cf9a33e6f346633 11 0x1cd2c02b60b0401cd2e02,.diag 410]⟩,⟨39600,0x536cf59,0x9810716504312,[.raw 16 0x862f862f4e53bf9b87bf4e53bf9b87bf9a7f29373f49af01fbc3 42 0x37ee2e37ee2d0397285ec425501016fc0e0c082b03f22a53283acc2516ac1d501c16ac19501716ac1212,.raw 16 0x5d285d285d2886908adc5d2886908adcb4448adcf7d85d288690 32 0x10c81012a40e0401d42b04ae2a02c4266cfe2512a42012a41852e80952e80610,.diag 24200,.raw 15 0x4e0d9c1afc0e706ce0d7e073836706ce0d9c1b3834d3e9a7d 50 0xeb82a04902902932802e8f82701cea02502b5b0240887a02302b5b02229a01d14d01c3df01966a212071901bb2606821104,.diag 2200,.raw 14 0x2e9cba70a16dcd2e9c285ae9cba72e9cba70a16285ae9c 24 0x1a3a4240ece1d0ece1b0ece180ece140a0ece1211980904,.raw 17 0x117a2c1873a17a2f44e85e742f45e89d0bd17a2742f3a17a2f4517a2 12 0x2fa22e022fa22c01d6ec0b04,.raw 15 0x75b61495d6d852575b6eb6c292badb0a4aeb6dd6d85250a4a 11 0x6bb62c5ec40c046bb62d02]⟩,⟨34100,0x1c4caae,0x9810716504312,[.raw 15 0x3a5c49c093827884f1049c13c42788648c9ba09381d2e7a80 53 0x6bb62e03f22b0de82a0e882802dfc82529b41054b00e050f6bb62d202b04b22a01d2f8252afc1d29b41c2afc1929b4172afc120513,.raw 16 0x77387738773877388d2c773877388d2c8d2c8d2cfc6c77387738 38 0x8e40e0208e42b1ede2a03b7882707dbf22503e2fc2003e2fc1857e81357e81279e5ec024b13,.diag 320,.raw 14 0x32a6ca98407ca9b2a6101f2a6ca9b2a6ca98407101f2a6 37 0x12d32a0ad42903d29b270ad426028ab42507a4b623038fce224ff6204ff6190a1312d31202,.diag 11120,.raw 15 0x48fa91f4ca27a3548fa651323ea47d48fa91f4ca25944c8fa 24 0x1b0d22408fd1d08fd1b08fd1808fd140a08fd1256f00904,.raw 16 0x9554eaf46aac95546aac6aac95546aac95546aac6aac95549554 15 0x2ad42e09ec0b042ad42c01aba00b04,.raw 15 0x60123fdd8048ff76012c0247fbb0091feec0258048ff71fee 12 0x40922c018a900c0440922d02]⟩,⟨2,0xf649ae,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12c02012e02]⟩,⟨540,0x51447d2,0x8706105411302,[.raw 9 0x8944a25ee8944bdd13fb8fa26cbfb 38 0x8cc2e08cc2d4a2b622a0128192502f21f02f21606aa1203b80e14150328018225161d161908,.raw 10 0x2bdaf6bdeb537af6bd4dca1286bdaf6bd 21 0x1872501f0247823362036180a032a4e0e01f00906,.raw 10 0x1ba6ea646e9ce991bafa9ba73a64941ba 31 0xa2c1e12040d2b1e2a112908b3270f2514c62301a4201c1a0188185a130a15,.diag 260,.diag 20,.raw 10 0x255f1dab955ab6ae556ae556adab95655 10 0x552e0201b92e028e2c04,.raw 9 0x1b923ee48fb9dc91f7247dcee48e47 10 0x552d028e2c0401b92d02]⟩,⟨1600,0xa034387,0x1004310121100,[.raw 11 0x15acd39a734a272b59a4ad79a2b456b34e69 42 0xa2601fa25069b2403f423019f1803f40c03f4070e112603a92508c22304861d300e01aa0d01f003020f,.raw 12 0x7868b78b7853cf97868b77867867867868b78b7 21 0x1cd243d18040395243d1d3d1b3d143d1202fc080c,.diag 100]⟩,⟨600,0x4aa8723,0x8716015040312,[.raw 11 0x3d57aaf55eabee7aaf55f73ee7dd1ae35e2d 40 0x328050e0403e32b039e2a25d9250f9e2414bc1f03861c03861a14bc16039a130e8812039a114e17,.raw 10 0x23a691a45cb4d69172d36b7d37661e078 36 0x192e022a7d253223141d141b14194b0e1001962d012a4b25642464225a205a183c110211,.raw 8 0xbcbc26bcbc26bcbcbcbc2626bc 17 0x32a0c294b270f2602f7251e0d0c1e1202,.diag 350,.diag 350,.raw 9 0x6acb658d596cb1ab2c6acb658d46a 11 0x1962c02ac0b0401962e02,.raw 10 0x377b851fb851f47ee147ee147d1fb86e1 10 0x1e12d024b2d02ac2c04]⟩,⟨2160,0x1d3c40f,0x7600105411302,[.raw 11 0x46a690d230c28aa15861d64ba1b88eb0c618 42 0xaf82e11982d01882a0190282a982503902303c21d05d01203c20e06a00b0515361d201b019019260e08,.raw 12 0x69ca20a20a8e4d085ea2014c5de41cb2ecf0cf0 35 0x1e12d072a01b42504b02405da237e2001d8185a111002e8255a1d5a1b02900e6e090a,.raw 13 0xfc97e4c0de456dd581bbf2714efc981bc0ddf92fc9 41 0x372c04e22404652a042909fb276ad223282001fa1e01d21d07f21c02a21a07ca1801fa14049c130a19,.diag 720,.raw 12 0x968f08698968698698968698968698698968968 11 0x2e82e0205d02e08b82c04,.raw 12 0xc013ffc013ffc01c013ffc013ffc01c013ff3ff 10 0x8812c6e0c0408812d02]⟩,⟨29880,0x7e2e7d,0x8117651040312,[.raw 17 0x10c2878b83c5c21850f17078b8430a1e2e10c2878b83dba2234180e0 50 0x1adc2e1c2804028b982c23a62b2fb22a19af2807f2df2501b0be1f6af01d6af01701b0be166af01501b0be120496b00c1419,.raw 16 0x80cc5aac50d4947c99f476f43ff4a0fcb4aca0fca0fc66146614 47 0x9ec2e09ec2d01b42a24c82513d82402e8230fa02020d00e499006121adc2535b82202982007f01d19a81803f8110c,.raw 15 0x67f56d170755b45e7f583aada2f3fab68bcfeb9fd4835906b 35 0x1f7892e38b92c0dbb290fdc2604c7cc2562ea1d62ea194ca00d051131b52d0fa01104,.diag 21920,.raw 12 0x5f8d00788d00d00080d005f8d005f8080788d00 26 0x74dc2408ee1d0bd61b0bd6180bd61409be120c02e81d02981204,.diag 8240,.raw 12 0xf7b5fda035fda03a035fda035fda03a035fd5fd 15 0x4832c01d6ba0c0409bf2d05bc2c04]⟩,⟨376800,0x29a8393,0x8117651040312,[.raw 20 0x85a206bda06bda085a206bda06bda079220785a085a206bda0928609fce0d5200 63 0x1d4c02e18e02850801f0602c6c82d0ef8c02c01bae82b02ca802a2ccaa02503f7e0210182d01d04fab01709c7e0160182d0154bd01304b8e0124bd011091b,.raw 19 0x43690540a0a814282685f5706d0a072f4296b86c3b0beae17d5c0e5e81cbd0 61 0x1cea02e18d02a04eae025039cc0240396a02350802002d6c00e06c5c0061001cea02d0fb026039cc02503a980220de02001a5801d0282e01852c01110,.raw 18 0x33371654be38a9654bf33718e2a5952fccdc5952fccdc638a92699d952f 41 0x39ea12e01a3bd2c2aa72944f4260dbad425028a821d028a821964a81064a80e12039ea12d64a81204,.diag 0x4f7e0,.raw 17 0x19330c99808ce326619330119c64cc326619330c99808ce046719330 26 0xbbff0240193981d0193981b01939818019398140a0193981202,.diag 0x1bee0,.raw 17 0x1889f4ce0d98fd3383663fb31fa6706cc7e99c1b31fd98fd338299c1 17 0x1ccbf2c13a2820c0401eeef2d22b02c04]⟩]
def pts : List (ProductTerm t7.length) := [(0x4d0bf62,3,43),(0x9b8a5f8,6,9),(0x3f2689,6,40),(0xf171f4a9,6,46),(0x5bf86183,7,35),(0x6ebcca00,9,36),(0x4d9a9bfe,9,45),(0x4c790d,13,40),(0x1baec57f,14,37),(0x168051c6,15,37),(0x21fb9853,16,37),(0x15c2ee,18,37),(0x290c3b7,24,32),(0x76755c55,24,35),(0x2cb55ec7,24,45),(0x116cc97b,27,45),(0x1092089,29,40),(0x1ee2c2,30,40),(0x62929b54,31,35),(0x34eed28,32,37),(0x1b1619f,32,40),(0xa170313e,35,36),(0x6942f995,35,44),(0xeee78fd3,36,37),(0x17270e1,36,40),(0x4e097fce,36,46),(0x604a3e7,37,38),(0x43e12b9,37,40),(0xc1b08087,37,44),(0x1247af,38,40),(0x1096ca,40,44),(0x16b2ae9,43,44),(0xb9948437,45,46),(0x70766,3,42),(0x3b3e84e,6,29),(0x5af8384,6,34),(0x75eef5,14,46),(0x11609ce,18,25),(0x4a2566,20,45),(0x7ce21c,25,37),(0x674584,27,32),(0x232c4c,28,36),(0x554b264,31,37),(0x35408c,32,44),(0x2a2af653,37,37),(0x39a6f940,37,46)]
def sqs : List (SquareTerm 13) := [(4141,![43,97,-83,-17,-59,256,-13,-11,-145,-73,-210,-10,188]),(4192,![154,81,33,23,-256,52,89,68,-66,-169,149,132,-219]),(10709,![59,-132,-222,18,256,-21,-45,-64,-31,-143,-37,89,175]),(0x14e54ea,![3,-3,0,4,-1,1,-9,14,-12,5,4,-16,12]),(33609,![45,173,68,7,-232,-110,-15,57,80,-118,256,50,-140]),(0x72205,![15,-47,-35,-3,56,-37,30,-35,34,-37,16,64,-48]),(43133,![23,110,66,36,-231,64,65,51,50,-96,136,3,-256]),(11905,![94,91,-148,-115,59,-49,256,-166,13,184,-82,38,-149]),(82048,![9,13,-41,1,6,64,-30,-15,-11,3,-28,-32,36]),(0xa29bf,![39,12,-29,-50,21,-6,42,-7,-64,19,-31,48,-9]),(0xb68cb,![7,0,15,23,-49,29,-34,31,13,-64,35,8,-22]),(0x855ad6,![1,-7,-14,-1,16,9,0,-4,-7,1,-13,6,5]),(2059,![22,19,29,6,-142,250,-158,82,-20,10,-82,-256,219]),(3920,![17,143,-31,59,-157,26,62,-141,256,-70,109,-29,-184]),(0xf60af6,![0,1,1,0,-3,3,-2,2,-2,-4,0,2,1]),(23914,![45,103,195,24,-256,-107,67,238,-232,-16,158,105,-102]),(0x11053a,![31,7,-17,-25,8,-2,-11,25,-61,60,-15,-55,64]),(52441,![33,-59,-81,-109,172,-64,62,-9,-178,-59,-61,256,9]),(18194,![74,-83,-101,11,142,-256,-48,69,7,-43,188,-28,119]),(0x88fee,![33,37,5,-5,-64,-3,-3,9,19,-32,55,-9,-28]),(20239,![107,59,-54,-27,-78,162,-166,139,-245,-29,-34,-113,256]),(2454,![236,167,-164,-232,64,-88,208,-102,-256,46,-63,194,-93]),(1938,![113,139,256,205,151,-180,-192,-115,-191,-213,-165,-126,-189])]
def scale : ℕ := 0x81390a37d5ae22fe5484e362ac364ca5be8cb5843000
def width : ℕ := 227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t7 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C08.N7

namespace W22Vega13.C08.N8
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t8
local instance : NeZero t8.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x93bfe94,0x1101001010021,[.raw 2 0x177ddfd 6 0x12c02012702]⟩,⟨2,0x528749b,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012c02]⟩,⟨3300,0x1c877f7,0x9110810765432,[.raw 12 0x83e83e83e83ef4683ebc2bc27767764ba4babc2 26 0x82a1e2809b02507842202e80e0a162a07842401b41c01b41708,.raw 13 0x1023811c08e303023811c606047023762bb17753023 21 0x1af254610040a942c08e527461e461d461946140c,.raw 13 0x105882c41620b118482c4162308fb87dc6f51de0e8c 34 0x22801e6253c0e06082a3c20101e0c1d48180c15041410110c0f100e280414800218,.diag 1150,.raw 11 0x1a334668cd19a334668cd1e5dcbb9772ee5d 20 0x2126582102ca1d581a02ca1902ca0f0c04dd2502,.raw 12 0x8b48b462a8b488262a8b4c06a44a447ba49a724 48 0xfd02e242b2d2a242919271198240dd62368a622018c2010aa1e03b81c04c4190a8a150a1b03c2235020501801821208,.raw 12 0x8f08f0698c748f06988f08f08f08f06986988f0 18 0x10b424781d781b781878140a781207840904,.raw 12 0xe7218e670990670670990670990670670990990 17 0x3902d09e20c10820b0608812e04f12d04]⟩,⟨12000,0xeef452,0x8701601514032,[.raw 15 0x3a2688cf13f627eae23744d119dd133d918e14f89e47f69ce 44 0x612b01842a29282dda243c1b08d6183c12020f02cd2a02d02849d1252cc42308d61d3c1608f40e4ef4030211,.raw 11 0x4a0941282504a094128257b6f6dedbdb7b6 26 0xfd02c089a2506a01e06a01d06a01906a01406a0100e07b62502,.diag 725,.raw 14 0x1829599eb7f61d21d4b505667e3e587487521d4b631874 36 0x302b3c2a4b2418832369200f1804d81203e011103029158c2713ab23048d220f1d69190c,.raw 15 0x414a706b0fb5ac964729a04e0d60a535928295340a1f6b835 23 0x4d81d01871804d812062ef02404d81b03d11804d81408,.diag 8400,.raw 15 0x678d8ea71af5ca1c6bd8d7ae50e35eb9438d7b1af5ca1b943 16 0xe882e4b2d042ea52d20e82c1c900b06]⟩,⟨5040,0x380833a,0x8706504111302,[.raw 12 0x76aa53a53a26459a53a53d9184b79745950d9f9 53 0xba52d08bd2c02a02a02a028509425121d1218121401a21206ba0e4986080417028528092677c4235a1e03c21d07b61b11ca070a0f,.raw 13 0xaffa1bd0de86eb6da1bd0dc46a82f417e8c7463a31 44 0x17862e17862d2b2a01ac2618ce252e8c242e8c232e8c2208ae2008ae18099c11051705fd2503d81b03c20e06,.diag 1440,.raw 14 0x1e0878222f478231b88bd1e087821e0878222f48bd1e08 20 0x1fc120213d82401fc1d01fc1b01fc1801fc140a,.diag 1485,.diag 765,.raw 14 0x3167892605a7e9a05a8169fa68169fa6816a05a7e99fa6 19 0x5a32e03ef2d020523c12d228d2c0ac60b0207]⟩,⟨702,0x20aa1bd,0x6115041030211,[.raw 10 0x1e54350d86ebd79471adf29af6bd5e579 48 0x5a32d7b2a1b26158c2505ee2308b820028e1f028e1111e80e1ebc061915039525028e24068c2236206c1d02fa18050d,.raw 9 0x1b09428a51b05148b6d28d86c0341a 39 0x462b01f4290d8b2701d82636f1250c8e231e1e05a81d1e1908900d19b2071917442d0622361106,.diag 486,.diag 270,.raw 9 0x1ca363ca1cf279439e50e793ca1d0e 16 0xe2d03e60c01a20b06512e5e2d1b2c06]⟩,⟨19000,0xe761fb,0x8010710651432,[.raw 14 0x108751a9cd061358ed63b546a82cfd69542950a82cfd69 50 0x4dde2d15d52a0bde2802cc9d251f8c1f0fc61840d81240d80e03f0be030a1301be2b08b32707e32307e322038e1d01c7190c,.raw 15 0x20e86c0138e1b004e389c70d80271c36009c7138e35903600 35 0x158c2e189c2c08b8100607e82c2aca270ac625049c1e049c1d049c19158c0b158c0910,.raw 16 0x8a288a288a288a288a288a288a288a2868f468f4d078864068f4 43 0x19628219a25043acc2e0ec92a0cca260284df253acc23089a2017b81e17b81d1fd21817b81013f60e0417,.raw 12 0xc4cc4c18ec4cc4c18ec4cc4cc4cc4c18e18ec4c 40 0x22972706b92601a9f62503c21e43fc1d40ba1903c21803c21543fc0f0dd60e03c20d041704a61202,.raw 15 0x511c9090bf7a232e0ad71652122eec407d80fb01f5409c07d 40 0x18b52703f42551ff2307e322058b1d01c71903900d0e7d2a19b72409f123038f2006d31809e2120c,.raw 13 0x1475cb31b632cd9660f3e59a8eb966a3a879cdb1966 23 0x4a9c2405b91d07b61b07b61807b6140a01fd1d07b61204,.raw 15 0x6fa8b52095c2d4825704ae16a412b85a904ae095c2d485a90 11 0x35902d02158c2d4a9c2c04]⟩,⟨23800,0x1e6922b,0x8117615040312,[.raw 16 0x7a5f7a5f7a5f7a5f7a5f7a5f7a5f7a5f7a5f7a5f93f593f5d757 33 0x18328021baa2b15822a01e9b325019cbe1f019cbe1627d8134d8e1227d8110d11,.raw 15 0x3cf573aa9de5c6deadb4ef2e36f56de8e7d5b7ab6c5f78bef 54 0x5e2b7b2a12ae271ac825039023321d01a01b32191aaa0e1203902e1a2a058a27099725089a24089a220ff8200ff81802841207ac1114,.raw 13 0x194cca6083b29994c107653329994cca6083841d94c 20 0x4d329179f2704d326749b2509a60e0a09a61202,.diag 12300,.raw 10 0x2f0bc098bc2f0262f0bc2f0bc098262f0 22 0x5cfc2409a61d09a61b09a61809a61408ae120c781202,.diag 12300,.raw 15 0x6cec2628fc1a07d3f067e0d03e9f8340fa7e0cfc1a07d40fa 17 0x1fa2d5e920c5be60b062df32e2bf92d04]⟩,⟨12600,0x33296dd,0x7006500141302,[.raw 13 0xd6fb1cd8e5adf639f81d8e5aded6fb1ca7ad3d7639 40 0x4b2e4b2d572b01a22a0c2817b8250196221e1c03a41606e6121e0e10b40a183f2803c21f11ca0706,.raw 14 0x16cabd9af669a70a7c9a732225038a7c29f3bb4cbab2ea 50 0x13ab2e2bf92d02a92644c72557f2243cc62209ec1d17f41811ca1104132f2a0ca72519b22303c22006aa1b09d80e05bc060e,.raw 15 0x39d98c4ee766313b9d973b31bbdc88f75f73b2e766313c627 43 0xca72d01c82204018abd2541ee2033821d08a41a28c61937b2180cd41310c80f44860d6cfe0b3fa4070717,.raw 15 0x3b1476291d89d8a6c4c8ec4ec51d8a3b1476291d8a3b13b14 20 0x4f61202319c2404f61d04f61b04f61804f6140a,.diag 5400,.raw 15 0x6f7683850709f1f41c28384f8fa0e13e3e83850709f1f3e3e 14 0x3c22e02319c2d2dda2c07840b06]⟩,⟨1600,0x1dd62eb,0x1004310121100,[.raw 11 0x15acd39a734a272b59a4ad79a2b456b34e69 45 0x1fa2d01fa2c0a2601fa25069b2403f423019f1803f40710112603a92508c22304861d300e01aa0d01f003020f,.raw 12 0x7868b78b7853cf97868b77867867867868b78b7 20 0x1cd243d180404d324501d501b1318501450120c,.diag 100]⟩,⟨550,0x17b0da4,0x8701605411302,[.raw 10 0x12f96e5b96d2f96e5b4bd2f4bf23c8f23 31 0x4b2e4b2d012a082864250196240196221e1210012a64250196233c1b1e0e0a,.raw 9 0x140a0502810ea05021d0e871e0f140 31 0xa2e502c0e2a50270d2602e3250a230820041e041d0c1804101804280a0e04,.raw 10 0x1c47125a711c4969c4fa9c47125a969c4 27 0x1e1202032b092a062902ac27142506962334200e1a26181e130315,.diag 200,.raw 11 0x3ec7d90794761283cfb1f63ec7d907a0f3ec 18 0xa1202de090403c2240a1d0a1b0a180a140a,.diag 150,.raw 10 0x3f48ca008020080200802008020080200 11 0x192e192d0403f40c320b04]⟩]
def pts : List (ProductTerm t8.length) := [(0x129c95d,3,43),(0x26e6586,7,18),(0xa4446a,7,45),(0xe38faad,7,46),(0x3e12a2a7,9,36),(0x61ab9c8d,9,45),(0x2ba5b9a6,9,46),(0x716581d,11,32),(0x74f489c9,11,35),(0x22ac17c,11,43),(0x43f377a,11,46),(0x8b8c101,14,37),(0x56f034d,16,37),(0x4645bc3,24,34),(0x210d03dd,24,35),(0x2ac548a,24,37),(0xa9fd6d3,24,45),(0xd18c01f,24,46),(0x12859ab,27,35),(0x267ef8,29,40),(0xc4ae9d9,31,35),(0x1107474,31,37),(0x25c726,34,40),(0x251e876c,34,45),(0x469d316b,34,46),(0x10541c83,35,36),(0x15cccd8,35,40),(0x4b0dda45,35,44),(0x9698fee,36,37),(0xcf0442,37,38),(0x175caec,37,40),(0x2081c784,37,44),(0x2603dcc3,37,46),(0x1bc9ef,38,40),(0x45a380,38,46),(0x81e8e,40,41),(0x54bbe,40,42),(0x252713c,40,46),(0x4500d4,3,29),(0xf280f41,3,34),(0x922091,3,38),(0xaebbaf,7,32),(0x2342a5c,7,35),(0x12758c4f,8,37),(0x2e7d792,11,25),(0x24b0b5b3,12,37),(0x69ae3,13,40),(0x1609053,14,35),(0x6d86de,14,45),(2610,16,38),(22552,16,40),(0x15b9e4,18,34),(0x7643bf0,18,37),(0xcbe31,18,43),(0xd37ac1,20,45),(0x1d67d8,27,32),(0x15e97f5,27,45),(0x1c8afd,29,38),(0x8338d,30,32),(9219,38,38),(0x2cce8d,39,40),(0xb465f9,45,45)]
def sqs : List (SquareTerm 13) := [(0x1a0bda,![3,1,0,1,-4,0,-1,3,-2,2,3,-3,1]),(357,![200,66,13,84,-256,-31,-38,196,-134,101,163,-191,41]),(4392,![112,224,-45,-38,-256,-55,-110,94,126,-22,225,-232,-30]),(0x32ff2d,![4,2,6,-2,-10,-5,-4,14,-10,4,11,-16,8]),(0x8e8044a,![1,1,-2,-3,2,-2,3,-1,-2,4,-2,-1,1]),(12308,![104,20,-110,20,-21,21,-124,178,-208,-68,3,-41,256]),(28084,![27,-184,-186,24,256,-2,-33,-77,61,-53,-71,71,28]),(0x1fc1fca,![1,0,-1,2,-2,1,-1,1,2,-4,3,1,-2]),(0x2f4614,![6,4,-1,0,-7,-5,9,-1,-1,-8,8,16,-10]),(0xaf8e0,![7,10,-11,-11,9,-10,16,-11,-9,16,-7,-2,0]),(0xb178c,![6,4,4,3,-16,0,10,0,9,-7,8,-4,-13]),(0x28d45fd,![1,2,0,0,-3,0,2,-2,4,0,1,0,-4]),(0x1b6b0,![12,11,11,27,-43,-12,-25,48,-24,-6,64,-36,9]),(0x2f9a5d,![2,0,-1,-1,1,-4,3,0,-2,0,2,2,-1]),(0x285bb,![35,62,-15,-54,-34,32,21,-2,-64,45,-34,-21,18]),(26134,![7,-2,-7,2,-1,14,-64,30,-7,-3,6,-37,61]),(65301,![35,6,-3,1,-33,-31,-10,8,37,-48,64,-8,-21]),(0xa4f30,![16,2,-14,-15,1,-8,12,3,-15,6,4,1,8])]
def scale : ℕ := 0x108665397a7f17b9000
def width : ℕ := 123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t8 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C08.N8

namespace W22Vega13.C08.N13
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t13
local instance : NeZero t13.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x207b0,0x1101001010021,[.raw 2 0x177ddfd 6 0x12c02012702]⟩,⟨2,50590,0x1101201010001,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,63176,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04012d02]⟩,⟨2,47532,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e022304012702]⟩,⟨142800,62766,0x6100101541302,[.raw 17 0x12caa1ecd4b2aa5954b16c96552e3625955253e58b64b2aa5955a07c 37 0x7b62e0cba2a0ce02802bee0250eec2231a61f2eaa1201e7d20b1009a22b31a6152eaa1406,.raw 17 0x198588a736bd9330b01b7ccc2c453993ddc1b7c4f776616330b19858 54 0x3aa962f45922e038aab2d09f42b1def2a16ed2605ead72502a5ae2401c89e207edc1e47b41b01e3f218031934ca1663e20e2e8c0a06,.raw 19 0x40be7817cf02f9e05f3c0be7817cf02f9e05f3e06277b0af05db60bb6bd857 37 0x2c32833c8250407c92a3baf294ac1260bb5d22562c6214bda1d62c61a4bda194bda100313,.raw 18 0x21cc962ac62ef3917fe1049917fd0f73cfda5d0077019e3a798e9e605bd 66 0x1ed52f1ed52e35db2d01d8280180c22402ddce23099c2028801e1ffa1201f6be061401902b01c62a299b2703d3ca2206a02010be1d0aee19158c1821ae150fee1414,.diag 10550]⟩,⟨18,44471,0x111011030211,[.raw 5 0x184211842318c6108 22 0x322d0228322703264b250196233c1b320e1911082f02,.raw 2 0x3575ff5 29 0x4b2d032b4b27462520215a203c1d201a3c195a183c0f780d4b19012f02]⟩,⟨1000,20620,0x110651040312,[.raw 12 0x79d79d79d79d79d79d79d79d79d79d79d95fd47 25 0x9260201af2d142a01291428048d2502de240a1f50160a1312,.raw 11 0x4907f4feb74490920fea484909216291c238 28 0x62a02ac2504d82402ac231e205a0e0c052a0e267d251e1804d8090a,.raw 11 0x5c754e9d553dc74eaa9ee3df9b8f334d6aa7 42 0x17d12d412b17b827552603f42507e82301962004a61b1e1a78160c8e0d04d8070b1903a92f192d052806,.diag 850,.raw 9 0x1006740391008033a00ce8040390ce 19 0x642e04d824281c281b28181e140c642d321404]⟩,⟨14,77691,0x1400100131200,[.raw 5 0xd6ce6d9cdad6ee73 17 0x32f060b04012a042664251e1b1e15190b,.raw 5 0xca528ca519a63294 31 0x42f0202de2d0e2b02de2708263c20261e261c261b261a3c1802940d018717,.diag 6]⟩,⟨73500,24403,0x1601500411302,[.raw 17 0xaf2b8ccec66755e56b7f58869c6675b31b1f477ccac667621a7982d 43 0x33962e06d32a0689280197e12511ca2203c21927881412cc121005b52b0183a02303c22027881f0ce80e0a,.raw 16 0x7588bb74bb7461068140afbcd410328a328a6cbebb74afbcafbc 61 0x2c2a22f01c4f02d10ff2c32c02a4acf260ddd842509d7ec227bfe1d01a69618019fb01549ea1103ada602091929822404d82017a41f1fbe0e319c060a,.raw 18 0x2003f8a50e29438a50e003f8a50e2943c7d6da6036980e14c18f715cf07 51 0x29822f04b7285a9e250635a92f5eab2d06c82a01d22902912818ce2701e5d82339b62213d8201bf21e0bbe19089a181bf2141a,.raw 17 0xcb807c4f444e96dfdd61a92de3e279c838f89e720e496f22274f89e 30 0x18ce2e089a1d1aa0141aa0120818ce270286c02412861d1aa01b1aa0180a,.diag 6300]⟩]
def pts : List (ProductTerm t13.length) := [(52383,3,43),(0x25f7e2,6,9),(49363,6,27),(0x26abfa,6,34),(30811,6,42),(0x23cb30,6,45),(0x48056,7,35),(0xb189a,11,36),(0x124860,11,37),(0x1912e5,12,37),(0x2174d,13,37),(12198,13,40),(0x1ab31,14,37),(4031,14,40),(12293,15,37),(8343,15,40),(62530,16,37),(1221,16,40),(2213,17,40),(31455,23,32),(0x19aa0,24,35),(0x1e789,24,47),(3193,26,40),(92060,31,35),(1117,33,40),(0x10f582,35,36),(0xaa8c7,35,37),(0x3f757,35,45),(0x985a2,35,46),(0xbbd84,36,37),(27075,36,38),(0xc3c25,36,45),(12692,37,38),(346,38,47),(4091,43,44),(34621,43,45),(41001,43,46),(0x3f10b,45,45),(61455,3,35),(42424,6,38),(34588,6,40),(20137,7,18),(30535,7,29),(16441,7,32),(75964,7,45),(48912,9,36),(0x3d04f,10,46),(24549,12,27),(3449,12,40),(50689,13,45),(2278,14,36),(94294,14,45),(55651,14,46),(46466,17,36),(419,18,38),(3479,18,43),(1178,19,40),(968,20,40),(10048,21,46),(3127,23,29),(10145,24,29),(1307,24,40),(3226,25,32),(33267,28,36),(1154,29,38),(45896,32,37),(39883,32,46),(8236,35,38),(11307,36,42),(82363,37,37),(605,38,44),(16540,38,45),(1737,40,47)]
def sqs : List (SquareTerm 13) := [(1799,![13,4,-1,4,-16,4,-10,12,4,6,-1,-12,7]),(10733,![2,1,-3,-7,7,1,-10,1,-11,14,-7,-12,16]),(226,![7,-20,10,-36,17,21,-12,6,-55,-64,10,63,10]),(181,![43,12,-5,-45,10,-55,54,-6,-63,64,-7,10,18]),(3310,![2,-1,1,4,-5,14,-10,10,-16,7,-1,-14,12]),(1271,![6,-8,12,6,-8,0,11,-3,6,14,-3,-16,-1]),(5357,![4,0,0,-2,-2,-1,0,1,0,-2,2,0,1]),(2164,![2,-2,2,-4,2,-4,0,-1,-2,-4,1,4,3]),(48,![64,3,9,11,-64,9,-23,54,-4,-29,31,-27,18])]
def scale : ℕ := 0x663c7f312c80
def width : ℕ := 88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t13 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C08.N13

namespace W22Vega13.C08.N14
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t14
local instance : NeZero t14.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0xc21800,0x1101001010021,[.raw 2 0x177ddfd 6 0x12c02012702]⟩,⟨2,0x24a971,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1a251b,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e022304012702]⟩,⟨33050,0x2227f5,0x1010610541132,[.raw 14 0x2ba9ece7b39ece7b30aea7b30aeb9293950e54cd37929 34 0x5952a04f7286fd22549f9230ee51f0ee51849f90c0bdc03101e2b0bcd250ee51d06,.raw 16 0x179b83398339833989ab833981137cc77cc77cc77cc7fde17cc7 35 0x6b9250cf22301d79e0c04a606087ad42d67a92719e42401dc1e07de146e1002ca0d0e,.raw 9 0x10d068021a00868341a0d06802010 27 0xfa7290f8f2602b1e4251ede211ede1a01f01801f00d030f502002,.raw 17 0x111ed7e633a369e924f65488f6bfbb32ddef352851dc2cd5cf98f352 57 0x5280bcd250ccd1d0492146e1001c80d13920a0e07c02d03912a14fd270184b62402f0d62325c02203ec200cf81e1bbe18099c1715aa120217,.raw 16 0xb421b83b4b0dc1ffb83b4883b83b497db6ab497d48834883b83b 30 0x2c52d6ad22722e224321b0182180284140c6d972e01821c501b13c40908]⟩,⟨800,0x7034f9,0x6100105411302,[.raw 10 0x23f4123f8fd048fe3f8fde57963f8ff20 40 0x29cd2e272b01882a01d02828d025539a2210d21f03861b0386120386102815092801e1257e150207,.raw 10 0x28b88ac2e8d14b0ac25f4dd376c2b0ac2 39 0x3f2a572617862515f02404d82304a62202b62002b6186e11089a0b0a150b1b2015360e01e10908,.raw 10 0x15e52a8f6ba58a3daef51ae6ba8fa3dae 41 0x282e01fa232d121010140b0a102b292a0bf52708fe23058a2202a22001a01d02a21901a01828150a15,.diag 225,.diag 360]⟩,⟨270,0x6cbc86,0x817016050432,[.raw 9 0x15157abd5f5157abea351a8d455fbd 33 0x512f0203952e362a36280ddb2506aa2406aa2301a22001a21801a21406aa0c0a15,.raw 9 0x12d69b4da72d69b4e5b2d96cb7c2d3 20 0x2d2f022d2d2d2c2d255a24122012192414121010,.raw 9 0x1067d3eb49067d3ea190686431f4f4 43 0x1962f032b5b2a01842619e425219a2410822303b80e19110f2e0f251e23062006180c1406110696090511,.raw 3 0x7e7f3cf24f 27 0x3f2b03294b271e2105b2203c1a05941805b20d18ce011913032e02,.diag 264,.diag 94,.diag 264]⟩]
def pts : List (ProductTerm t14.length) := [(0x1ac439,6,32),(0xc27656c,6,34),(0x3500d2a,11,36),(0x6047f3c,12,34),(0x2ce1b3,12,43),(0x241e7,13,40),(0x4af388,13,46),(0xf251da,14,36),(0x26a58,14,40),(0x7a185,15,40),(0x1176ee7,17,36),(0x53528,18,43),(0x4c2e6,21,24),(0x3b0a7,21,38),(0x34904,24,40),(0x130d347,25,46),(0x46b42,29,38),(18732,29,40),(0x83cb64,29,46),(0xc6bd9f,29,47),(0x4409b4,32,37),(0x8132e,32,38),(0x92471f,32,44),(0x3c346e,32,45),(0x1525f0d,32,46),(0x79d9fd,32,47),(0x7b21f,34,40),(0x212d8a4,35,35),(0x15f258f,35,36),(0x24ce31,35,38),(0x1fe0e,35,43),(0x2aab1c9,35,45),(0x2333b2f,36,46),(0x3b72858,36,47),(0x166209,37,38),(0x1322b3,37,43),(0x1fa8433,37,44),(0x9d0a0d,37,46),(92682,38,40),(0x19048c,38,46),(42345,40,43),(0x145231,40,44),(0xbee25,40,45),(0x787dc4,47,47),(0x27f4e05,10,12),(95591,3,42),(0x343c41,3,46),(0x1204ba,6,28),(0x1f9ed14,6,37),(0x1d4ccb,6,47),(0x14d8781,9,36),(0xbcb52,9,40),(0x1091ac7,10,44),(0x483a45,12,29),(0xe13be9,13,37),(0x1423cdd,15,37),(0x238be0,16,46),(0x2a4949,17,37),(0x3b21c,18,24),(0x2d6a1d,18,36),(0xcc252b,18,37),(45793,18,38),(0x545d4e,18,47),(0x19042,24,42),(0x3685b2,24,46),(0x513b7,25,28),(0xd5972,25,32),(0x1802df9,28,36),(0x33e83b,31,37),(0x2f70fa6,34,36),(0xdcb33,35,40),(0x4bc2e1,35,47),(0x109e54,37,42),(0x1ce704e,37,45),(0x2cf7d,42,45),(60011,42,47),(0x295cf,43,44),(0x64bed1,44,46),(0xd7ada,45,46)]
def sqs : List (SquareTerm 13) := [(0xbbcd35,![0,0,0,0,0,0,1,0,0,0,0,0,-1]),(0x8b387,![2,-3,0,-5,7,-2,5,-5,-1,-15,0,16,-10]),(0x1ae8f,![0,4,1,3,-13,-6,16,3,5,5,11,2,-11]),(33647,![35,13,-18,-46,28,-34,31,-6,-64,52,-15,1,1]),(477,![239,-21,51,46,-247,157,-211,128,-37,-256,129,59,99]),(0x4d54e,![3,4,-6,-11,5,-2,-13,8,-7,10,-5,-11,16])]
def scale : ℕ := 0xb9667e990400
def width : ℕ := 94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t14 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C08.N14

namespace W22Vega13.C08.N10
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t10
local instance : NeZero t10.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2598f7e,0x1101001010021,[.raw 2 0x177ddfd 6 0x12c02012702]⟩,⟨2,0x8fa7b4,0x1010110101120,[.raw 2 0x1dd775f 25 0x192e322404210219021702150e140410020f320c4115012d02]⟩,⟨80,0x5d5c0d,0x1004310121100,[.raw 7 0x1acb9701f3594d6a346b2e5 32 0x12619255a2432231418320c3207020f372d05250a230220061d040d6e0a020f,.raw 8 0x7e838383c97e837e7e7e7e8383 18 0x5240118042324041d041b0318041404120c,.diag 5]⟩,⟨140,0x230bf06,0x7615014000312,[.raw 8 0x6a6a6a6aa16a6aa1a1a16a6af6 24 0xb0e02662b7a2a732811982716bb25461f461607b6125011,.raw 8 0x828250b4a55082a5a5a5dc5050 27 0x192e012b3224110e080b2a042602932546204618641103f4090a0f,.diag 90,.diag 40,.diag 90,.diag 90]⟩,⟨2,0x806037,0x1010310101120,[.raw 2 0x1d7775f 12 0x12e020c020906012d022404,.raw 3 0x4934924924 6 0x22402020902]⟩,⟨19950,0x2c1e9c,0x7600500411302,[.raw 15 0x13ea6aa15ad9aa83550ad6cd541aa835506aa15adab5b56b6 26 0x1e42a01e4282cc4250dae1242e60c0a21b32e01ab2b0dae1b06,.raw 14 0x2ab042db041e621bd8c106ab0aac03b90ee7041c107041 49 0x2d62a05e5260190dd253bb02404ba1167f40b020d01be2a39280b912504ba1d04ba1b04ba1814e41504ba140eec090213,.raw 15 0x40006b7f0002000400080019bdf37bc000800100020004000 46 0x4df72214c10b0445dd2e02bb2a089a2510b42422ba2003a41d1f961906c81709ec1506c8141bf212019bee060419,.raw 15 0x400080010002c0ff5cf800100020004000800100020004000 24 0x309f24023bb0240fcb1d0fcb1b0fcb180fcb140fcb12020d,.diag 19250,.diag 18525]⟩,⟨140,0x7c1cfd,0x7605104111302,[.raw 7 0x3d7bbde86def5c0671bf7bd 31 0x1d2b1b2a1b28322705a32502de24461b461402a21202ac081415192e0b0e04,.raw 8 0x659797977497974274429797c9 28 0x1fa2e0b2a042602932546204618641103f40c0a11012b0a1b070e06,.diag 50,.diag 50,.diag 50,.diag 100]⟩,⟨51150,0x6d6123,0x6101501413002,[.raw 17 0x1054d7c98c1535f263054d82a6be4c60a9af3237f9fc41be08a7baf1 37 0xc8e2d58280687250605922b02ed2a16a224322119da1f32171ec61615a01204ba11320f14,.diag 10850,.raw 16 0x16cc473ce4a84d4a3b20b438473cc662412ea20ea916e5a24d4a 58 0x42cd2c048f2b07c12a03db2601d9fc2401b5d22330b82209d8191d881850da1212cc110217019db62e3e2a1a28189c230c8e2215e61d02b6190e,.raw 17 0x118386dd63e7c9ab3da37a953136eb23070e7c88c1c4a989f3e4dbac 30 0x13b01d04ec1b0c8e120c8e090801cdee240ec41b13b01813b01407a2120a,.diag 44950]⟩,⟨11000,0x319982,0x7116051040312,[.raw 15 0x41476abb051daaec499828ed57624cb8af8933420e24ce055 43 0xbf52d4e2801aa0e0601822b02942a018f28299b252fd42402d420058a1f02d4180ece166e12049c110217,.raw 13 0x1f780b20593ef1f78b700592dc1f78b705b802c8164 28 0x6e2a15be2511982308cc2003b81f08cc0e0c03b81d0c841811980c06,.raw 13 0xe199e19f65c3316b117cf0f407d55d01b86490f3c3 52 0xf9e2e03a92c3d2a352901802619802517ea2405ee1d018c19078418018c0f09c40d18112b04a62508cc23038620641804e2120c,.diag 6950,.diag 4750,.diag 1700]⟩,⟨43300,0xc11746,0x7106501431002,[.raw 16 0xa81b5a91a81ba81b5a91a81b5a91a81b2e3b5195d089a019ca49 38 0x38b92d04c72841b72570f22408b81f059e12039a110e01d82b058a2a01f82628b7251f82160a,.raw 17 0xfe3d7f1ebf8f5fc7afe3d7f1ebf8f5fc7ba7617f1ec18fe0c7efe3d 33 0x29280220842c01a42a029f29208427588b25239e20239e18239e0d08a8ec040413,.raw 15 0x1b9c2541b8e985a30b4dc744a8371d3ef63738f72b71d4c0c 44 0x1aaf2e01b52a2a982466ac2303cc1e1be81213b0110e52cf2e02a62b01af2a01f82908b81d08b81803cc140e,.raw 17 0x100008000400023c298b108000400020001000080004000200010000 23 0x3c9424026cfe2410f51d10f51b10f51810f51410f5120c,.diag 8050,.diag 21150]⟩]
def pts : List (ProductTerm t10.length) := [(0x819047,3,43),(0x4f7b40f,6,11),(0x3f5ae77,6,29),(0x126e6e50,6,34),(0x162f0cf,11,32),(0x1c211e8a,11,36),(0xd8a2a7e,12,24),(0xd620e89,12,34),(0xaaa9f64,12,37),(0x10ab5cd4,12,45),(0x2180dfa,13,37),(0xf3ac0,13,40),(0x50d5d39,14,35),(0x9be050,14,36),(0x26282e,14,43),(0x17ce770,14,46),(0x2b51121,15,37),(0xbab50,15,40),(0xee24a,16,32),(0x1ffaeb0,16,37),(0x410be87,18,46),(0x17b89e,19,40),(0xd9989d,21,45),(0x3ec7ac,24,32),(0x392ad41,24,35),(0x14582d,24,37),(0xd49dee,24,46),(0x58a57,25,40),(0x4a60d2,31,32),(0x80a23,32,40),(0x364a6f9,32,45),(0x1126b825,36,37),(0xcc90e2,36,40),(0x1084afa,36,42),(0x1b5849,37,41),(0xc3997,37,43),(0x94ba379,37,44),(23998,40,41),(0x4a07c,40,43),(0x2a30da,40,44),(0x2c13d5,42,44),(0x3cdfab,42,46),(0x240472,43,44),(0x466c33,43,45),(0x4b30301,6,9),(0x60e8ba,4,40),(0xeca359,6,27),(0x126e1b,7,42),(0x407111,9,25),(0x2a470e6,9,46),(0x14c6e4,10,40),(0x27ecfae,10,45),(0xfb838a,11,35),(0x1c8e844,11,37),(0x244e45,12,42),(0x21b025,14,32),(0x3a8b4d,17,46),(0xf5535a,18,36),(0xb8af2,18,40),(0x8bb5a4,25,37),(0xef876e,29,36),(0x5c78b,29,38),(0x89559,35,40),(0x3b21de,35,45),(26163,38,42),(18703,38,43)]
def sqs : List (SquareTerm 13) := [(0x6f168,![4,6,-7,-4,0,7,-7,3,-9,6,-8,-10,16]),(0x6723a,![4,-3,2,-7,3,2,-9,7,-12,8,-7,-7,16]),(3190,![1,-66,62,130,-82,121,-183,133,62,-256,88,-78,50]),(0x1ae2c0,![5,3,-5,-16,9,-6,8,-10,-2,4,-11,9,4]),(28718,![64,51,-42,-11,-42,5,-20,26,-14,27,-6,-49,52]),(2830,![28,-55,44,7,-39,15,61,-12,-19,-256,41,255,-120]),(4004,![83,-14,-18,-256,172,-177,142,-122,-27,81,-107,93,4]),(3126,![46,37,-48,-7,-52,31,29,-43,108,-256,34,169,-97]),(2235,![256,122,-70,-12,-178,-171,161,64,-94,106,171,-21,-98]),(33,![16,-3,51,256,-211,123,-116,171,110,-72,57,-183,18]),(5981,![14,-12,2,-21,10,47,-54,38,-40,-2,-49,-43,64]),(855,![256,185,-202,-232,-20,-52,126,-18,-231,48,-62,148,-24]),(2389,![140,116,-87,-149,-58,-156,145,34,-38,256,36,-108,4]),(0x12f8e1,![0,1,-1,0,-1,-1,3,-2,1,-1,2,4,-4]),(2373,![20,-68,45,-27,87,65,-202,115,-78,70,-106,-256,234])]
def scale : ℕ := 0x279c71b07596b9db00
def width : ℕ := 118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t10 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C08.N10

namespace W22Vega13.C08.N11
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t11
local instance : NeZero t11.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3f1d761,0x1101201010011,[.raw 2 0x177ddf5 6 0x12d02012c02]⟩,⟨960,0x4b720cd,0x1004310121100,[.raw 11 0x24eb3766e78b2f49d66d2760e49c93acdd9b 37 0x62601962502f72402ac236d1802ac0c02ac070e552501e123222001871d0b0e440d37030e,.raw 11 0x3d288b11659eb17a5115e93d27a4f4a22c45 20 0x1e12417180401ff24301d301b1918301430120c,.diag 60]⟩,⟨2,0x79784f,0x1101001210011,[.raw 2 0x177ddf5 8 0x12d022304012c02]⟩,⟨2,0x54d3c89,0x10110201100,[.raw 2 0x3dd7f5f 8 0x12c02012d022304]⟩,⟨20,0x9f4ff5,0x1101401311002,[.raw 6 0x20820820820820320834 9 0x140302022b022a0505,.raw 5 0x44e098c2709c6309 23 0xa2e01141406060a2c05270525021e021d02190210020f,.raw 3 0x63b6c71db1 14 0xa24011d011b011801120a011402]⟩,⟨280,0x3825ea,0x1701605413002,[.raw 9 0xa76cd314ea7bf42ceaa78d636fd7e 44 0x48d2e05d52c0c2a0328029325642401d21d6e190a1602c01207b60c0a17732c7325281f14192e0e140d020d,.diag 115,.raw 10 0x1fa7ea097e9fa825fac49fa7e9fa82609 38 0x3110209a62e0be12c122901e12504f62303af2004891e03af1903dc162d150480132d121e19,.diag 130,.raw 9 0xd382cdda7eb82c160ad382c160b05 20 0x192d0a18040f2d282c64240a1d0a1b0a140a120e,.diag 180]⟩,⟨6,0x15f5398,0x6504103111200,[.raw 3 0x37e9f493ff 32 0xa2e052c0f2514240620061802130c11041014130a2c0525021d0219060e050b,.diag 2,.diag 2,.diag 4,.diag 4]⟩,⟨50,0xc34525,0x6110511004312,[.raw 7 0x4766e23bd70e26477af5c6a 27 0x31f010d050b06192e192c042b052a04287d25141514141e120a13,.raw 6 0x1d60eb363939f6b3b393 37 0x52c05250f240f23011e070e010d050610192e4b2c032a02267d25281d28182811320c0a13,.diag 10,.raw 4 0xe49ee94e4e994 19 0x3224051d051b051801140312020d0214011204,.diag 15]⟩,⟨256,0x30a1664,0x6514011000312,[.raw 9 0xe170b85c31e70b863d0e8a43dffe1 39 0x3282d0e100d320305092fd42c04962b02de2a3b282fbb2513a61f13a6160e881318a61201c813,.raw 8 0x795b1fb5e21f1fe2f2ecf1011f 51 0x1962c01af25039024642328201e1e141d3c1901fb0e040d051502ac2e03a42c012a02f7252a20781d01a2183c1401e4110a13,.diag 106,.diag 196,.diag 166]⟩,⟨140,0x37f9a5,0x5111011040312,[.raw 8 0x64646464aa6464aaaa646464f0 34 0xe0e46030401af2e06eb2c1c2b232a1c2806eb2502de24461d461901d21346121917,.raw 8 0xd0808080808080808080808080 28 0x322e642c082a0c2602de256423141e141d3c1b141914110517500c02,.raw 8 0x795656569c56569c9ce2e25656 37 0x1af2e01af2c2a291c2605bc25461e018c1d461902980d02de071415232c23250e11230c08,.diag 25]⟩,⟨3166,0xc2ca2b,0x7610511004312,[.raw 13 0x147c66433228f8cc863433228f947c66435a1ad1926 37 0x10280fb41f03e007050726c22e14992c102a17a925088a1d07aa17088a15601228b20c0513,.raw 13 0xe676cdb66e0177bf6fdb52e0171f596165659f6d4b 65 0x1c2801d92661ed2501a4882403d3982307c02008b81e75de0e18ba0d1fa006321503902e3dc32c01802a37a3253bc42414941d15d41817ae1110ae0e08b80c0a15,.diag 1277,.raw 10 0x3a86f96eea3a85b9beea1beea16e5b9be 25 0x7bd6240caf1d0caf1b0caf1804db1403bb120a0d6214721204,.diag 3086,.diag 420]⟩,⟨31460,0x5f895e,0x1706105141302,[.raw 11 0x668cd19a334064cd19a0323666ccd9b34668 48 0x187ad2c0193bc2b4f932a0187ad2742cd251bc02105ab9a1f1bc01a05ab9a160697be122d15019a0e019a0d06820306,.raw 16 0x70cf70cf80f1b8d74ab980f192c170cf829f80f1fbd580f1829f 49 0x10912e6cb8240790100608b32e59882c11b02a18ca260592fe2501b6842311e81d11e81948840e04f7a009028b98060517,.raw 15 0xf572ab7e865ce1bb71f4337f64aadfb6d046e08dfd0cf86b 49 0x268b2e02a526399d251988110ec8100c840c0c63882c27fb2536e2241bf61d17d219019a185614259c0d0fb2071ee40614,.diag 2160,.diag 2160,.diag 29920]⟩,⟨506,0x3cc7041,0x1105100141302,[.raw 7 0x40810204081ba0408102040 31 0x11fc2e05b22b02c22a172804bf251ec61f17ae1607981417ae1264132e0602,.raw 10 0x16659af295966bca56598f83e2f2bcaf2 43 0x2ac2e172604bf2504d8240294117810050d07de2c0b2a03ef2501c61d01c619038c0e01d20901d2060511,.raw 11 0x39d73b02e3cb9d8171e5cee0581702e05c0b 50 0x372e6e2416100622e72c31ec270af5260296ef2513f8212e9e2039e01d13f81c09fc1b4dd81942961809fc1564840d01ff1b,.diag 46]⟩,⟨2,0x3338f50,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020604012702]⟩,⟨120,0x1efb2e1,0x7610514300112,[.raw 7 0x1e3c6636e331b76edc64cee 34 0x642e7d2c032a0529072802ac2501c824281001d20e0a13282c1425081d081911120a,.raw 5 0x16b1ed63dad6b1cf6 22 0xa2e0a2c1e220720071e071904160315041312031202,.diag 40,.raw 7 0x4890d3848692244890d1a48 16 0x5024041d041b041804140a0412280904,.diag 80,.diag 80]⟩,⟨9100,0x1422e5a,0x6510410300112,[.raw 14 0x21b086c08ecb46222823b2ce1897f8fd8a949237d1390c 55 0x36f12e02aec52c05892a03ff2801b2f42572882416e8105ba00e20c00d0a1302932e06eb2c032a112877c4252dd01d2dd01964f8120a11,.raw 14 0x240a8f119f18f4e3fb68df026902a40a8f11a0068de3fb 44 0xbfa2e1fcd2c642a0fdf2548a22301ac200ce21d07bc1906b6180ccc10021537240e1903f4120311189c060a,.raw 13 0x4bf25fed761b7ba3d8b92ff6ba4bfdaeec5c97e4bf 24 0x16cf2d18e2240e1b0e180816cf2c0e1d0e140e1217d6090a,.diag 6035,.diag 5965]⟩]
def pts : List (ProductTerm t11.length) := [(0x177b3d0e,3,6),(0x139f77ca,3,12),(0x17019945,3,25),(0x1eee85d4,3,29),(0xd2415b6,3,32),(0x9f94a9d,3,36),(0x3c05a893,3,37),(0x1eb63df,3,38),(0xe29b7,3,43),(0x223d4e5a,3,44),(0x13874c,6,16),(0x36c1acfe,6,46),(0xba45c33c,7,12),(0x20e6cd14,7,35),(0x14dcf5be,7,37),(0xee14f24e,9,12),(0x24ff2821,11,37),(0x385a080,12,24),(0x50cad14e,12,37),(0xdbc991,12,40),(0x60f7e49,13,18),(0x1447663,13,46),(0x32efafd,14,37),(0x12da73cf,16,37),(0x12c12dd1,24,35),(0xfc4df,24,37),(0x23c907d,29,36),(0x3abcd58,31,35),(0x18b515f5,35,36),(0x650499,35,40),(0x1b0c0bac,35,45),(0x1c73594,36,38),(0x240b6053,36,46),(0x18b971f,37,40),(0x1e50c70b,37,45),(0xdbc625,38,44),(0x901b713,45,46),(0x17e59e18,6,11),(0xed41b,3,40),(0x832c4,6,40),(0xe5d5b9,12,14),(0x1f4cb72,12,20),(0x5e65b00,12,31),(0x29d8983,12,44),(0x32c005a,12,46),(0x16c5f6,13,44),(89402,14,14),(0x3e2c5a,14,25),(0xaf321,16,38),(0xa44652,17,36),(0x5813b,18,29),(0xb9317,20,45),(0x4ce9bd,25,46)]
def sqs : List (SquareTerm 13) := [(0x3b24c3,![11,-5,-16,-8,11,0,5,-8,-3,9,-6,5,3]),(0x46fb0,![13,5,-6,1,-4,21,-10,48,-61,11,-23,-27,64]),(11719,![153,256,-28,-94,-108,-47,255,-105,-33,223,-159,89,-15]),(15951,![146,111,96,-105,-70,-71,-84,-16,-105,27,-92,-97,256]),(0x2f94b,![61,36,-57,-16,21,-29,64,-42,-17,29,-16,44,-18]),(7755,![162,164,4,-61,-28,80,122,-13,-209,66,-256,-102,65]),(0x26898e,![10,16,-15,-12,-12,-4,13,-1,9,-3,15,5,1]),(60699,![9,6,21,-14,23,-27,10,-52,14,-23,-37,64,-13]),(2574,![89,256,137,-63,-207,-120,116,-90,47,57,-14,-11,168]),(11332,![188,-45,-75,-91,-30,-57,120,-31,-123,-33,21,256,-118]),(6333,![30,10,-4,-23,159,30,32,-100,-70,62,-256,2,84]),(5544,![79,20,29,30,12,-74,-85,159,-256,-9,32,-75,94]),(10056,![237,-10,-7,-97,15,-177,256,-120,-103,-35,-79,254,-135]),(0x1e99e,![2,-4,-30,-11,64,1,-2,-47,18,56,-58,-20,25]),(0x6439c,![3,-12,6,8,6,-1,-7,5,-16,0,-6,-1,-2]),(0x4578c,![31,37,-20,-24,11,1,-11,1,-39,19,-26,-34,64]),(0x28d44b,![1,-5,3,1,-10,0,-5,16,-9,-2,12,-4,2]),(0x1029b8,![13,5,3,-4,-1,-1,1,0,-16,-5,-13,9,5]),(3449,![50,21,12,-14,-2,-4,3,1,-64,-20,-51,38,18]),(2874,![106,229,31,-106,-256,-69,159,53,-2,115,117,-156,45]),(0x1b7251,![8,2,-15,-8,8,-4,14,-16,12,5,-4,9,-1]),(7245,![9,47,42,38,-96,-13,62,5,31,-176,80,139,-256])]
def scale : ℕ := 0xc408fbd7d1ec9951c4000
def width : ℕ := 134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t11 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C08.N11

namespace W22Vega13.C08.N15
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t15
local instance : NeZero t15.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨1120,0xa2786,0x1605140131200,[.raw 11 0x3598c518a315c08c518982304609d9231462 48 0x72601af2502de2302890c083be22c0aec2a05e12601cbdb2577c4241afa2117f41d2dc61b32ee1817f41126c20e6e17,.raw 11 0x277af373ac40105997396672c598b32e75ce 48 0x5bc24019a18550c550b0810af2f38261acd252d9e2301a820048a1e08961d01cc1901ce1602bc1402be110cec0d0c19,.diag 770,.diag 70,.diag 85]⟩,⟨19200,0xd5eef,0x8701605413002,[.raw 15 0x2da7541f32fd417a82fbb3eebbd327ad1198538dc68d0e461 57 0x9b02c02e02b03ec2a018c2805a32501b6e82224c81d02e81978164a88120180900c051722d82c602829b9250af82405a81f06e01910e80e0e,.diag 10760,.raw 16 0x7a918d518e417a917a917b818d51c59175af75af75af895f895f 49 0x4f12507c01830110602ee2a0195292cc4270194862403a8ce230ae41e01821d24be1c02f21607f2151adc1307f2100519,.diag 9600,.raw 16 0x79a077c08a8077c0c2c08c6077c079a077c079a08c608a8077c0 22 0x601d07c012044b802406e01d07c01b07c01807c0140a,.diag 13920,.diag 17320]⟩,⟨2,0x1573b3,0x10110201100,[.raw 2 0x3dd7f5f 8 0x12c02012d022304]⟩,⟨54,0xe5c82,0x1101301210011,[.raw 2 0x177ddf5 23 0x12a0a23642214200a1e14190a1602130a120513012c02,.raw 6 0x61ba1bae86e86eba186 20 0x2842d0a24011d011b0118011401120a0f1a2c02]⟩,⟨5040,0xc6b8b,0x1706150141302,[.raw 12 0x3c83c8c383c8c38c38c383c83c8c38c38c383c8 27 0x1d82b02a02a02a02838a02554b02210f01210f00e050f08b82e02,.raw 13 0x9b55e8d26e41815e93fb0ad2b69b54daf597acbd65 47 0x2d2610d7245a226c1803c2110a05e42f0be62c292a1cbd250e9c230bfa2202861d02a81b02d61902a8140a9e0e0217,.raw 14 0x20ab8416105a7a20928416975841745b60ed83b60ee0ab 51 0x8e525732403b0105a0c081eba2b08cb2947df2648f62110c42003be1e02c1881d09ba1c09ba1b6dbc1a02b6c01910c40d5c19,.diag 540,.diag 540,.diag 4410]⟩,⟨12060,0xf60d9,0x9810716504312,[.raw 14 0x198666199868ebb3626619ecce1123ae79a1986661a890 57 0x2a62a07bc2801badc2530ea240ac6103dbe0e050d05a32f34892c4d2a0f852509d82204981d01ea1c06941901fc180ccc13088c1212110219,.raw 15 0x39b87370e6e24b639b8737125b1cdc496c7371a351cdc496c 43 0x6a410024ec22f1a962e06a42b10e02a14f82604bfe4253ee81b0abc190abc180abc173ee81549a4110f19,.diag 6620,.raw 12 0xbca6e8251bcabca7336e8bcabcabca7332516e8 46 0x3bf62c01962b018d2a01962904972701bae6232b9a2214ae2015881e08d21915881623d813061901fa1801eb1204,.diag 2500,.raw 13 0x11c8b552b8ed556aa300daaa3916aa8e418055c76aa 23 0x2f8e2402e11d04db1b04db1804db140a01fa1d04db1204,.diag 7870,.diag 7870]⟩,⟨18240,0xd7528,0x716511040312,[.raw 16 0x82f184777c2582f17dab7a9f7a9f847784776a557c257a9fca31 53 0x8a92e4e194e0e26d603083cf82f3cf82c52f62b48f22a11972803eab72572ce1f18b01b01f7de1602a8be1230e010049fe00b2819,.raw 15 0x61fbb7c6cd5e284e74169baba9f03ad1efc0ef81dcd5e8c35 61 0x198f72f50a32e7abb2c09d42a2726029bc72510b42430fe192df80e2dda072ef00605171bd42f03872513d824068c220bd618109c1110f01009920c10,.raw 13 0x2f01780bc05e02f01780bc05e1d10e887443a21d10 24 0x7902913802147a02013801a47a01847a00d050d1a902502,.raw 13 0x1bc481527d3789bc44fa40ab78902ade227d13e902a 23 0x47a02407901d07901b07901802be140a04d21407901204,.diag 7410,.diag 4140]⟩,⟨2,0x85315,0x1121001010011,[.raw 2 0x177ddf5 10 0x12f020c020106012c02]⟩,⟨2,0x3d1c6,0x30110201110,[.raw 3 0x49249a4924 6 0x22202020602,.raw 2 0x3fd5f57 10 0x12e02012f0222020c06]⟩,⟨2,0xf42ef,0x1020110101100,[.raw 2 0x1fd775f 10 0x12c020c04012f020104]⟩]
def pts : List (ProductTerm t15.length) := [(0xec176b,3,12),(0x270ef,3,13),(0xdd81f9,3,36),(0x1e0ac,3,38),(0x1ad0cb,3,47),(0x2b003d,7,47),(0x16d65a7,9,12),(0x43831,9,45),(0x35772d,11,36),(0x132c1b5,11,37),(0x46ec2a,11,46),(0xbc3b33,12,24),(0x7a9769,12,37),(0x78804,13,14),(0x87053,14,25),(0x76d4f,14,35),(0x3ecc66,14,37),(0x76bf9,16,17),(0x16eaf9,16,44),(78237,17,40),(0x5df3f,17,45),(0x8f11b,18,25),(0xbc2f8,18,29),(0x25fb3e,18,37),(0x899d2e,24,35),(0x79805,24,37),(0x14f0e0,24,47),(0x12c5ae,27,47),(0x306386,31,35),(0x1ddfc0,31,47),(0x89bf1,35,40),(0x1de9af,35,45),(0x9b6303,36,44),(0x47ebb1,37,37),(0x418db,37,40),(0x202fb5,37,45),(0x348b00,37,47),(3116,38,40),(0x69015,40,47),(0x17f6ef,44,44),(0x32d362,44,46),(0x43b435,45,47),(0x60e803,46,47),(0xac34e,1,14),(0x34abb1,3,14),(0x58bbb,3,24),(0x21140,6,20),(0x280f24,9,25),(0x2511cf,9,36),(0xb6018,9,46),(0x1398ed,11,13),(0x1dc76f,11,45),(71487,12,40),(76386,14,20),(0x1dfcf,14,46),(18793,16,18),(60595,16,31),(62342,16,42),(0x1cf92,17,36),(15198,18,41),(0x46fda,19,45),(0x13d2cc,20,47),(7142,24,46),(0x7136b,34,37),(0x39c1c6,35,36),(0x23900,37,42),(12555,37,43),(1732,38,46),(153,42,42),(0x672b7,46,46)]
def sqs : List (SquareTerm 13) := [(0x7b517e,![0,0,0,0,0,0,0,1,-1,0,0,0,0]),(1084,![28,20,-64,-25,38,-13,16,-50,31,43,-4,-38,15]),(3125,![21,33,31,-23,-26,-37,20,31,-64,52,-5,-29,40]),(113,![112,206,78,-148,-200,-198,161,-144,145,-67,143,256,-136]),(8820,![7,-16,5,0,-5,-3,-9,1,-5,-6,11,-2,5]),(0xd6faa,![3,4,-1,-1,-2,2,-1,3,-4,-1,-1,-1,4]),(169,![1,130,26,-111,-31,104,207,-207,226,137,-256,74,-214]),(0x1048eb,![3,3,-1,-2,-1,0,1,-1,-2,2,-2,-2,4]),(898,![52,40,-12,-25,-19,-2,10,-10,-31,30,-26,-33,64]),(18074,![2,8,8,7,1,-5,0,-1,-7,-9,-8,16,3]),(2490,![33,2,-28,-64,-44,7,10,6,-13,-6,57,64,-19])]
def scale : ℕ := 0x20e7a7ae5a290000
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t15 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C08.N15

namespace W22Vega13.C08.N16
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t16
local instance : NeZero t16.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x597dc6,0x1101201010011,[.raw 2 0x177ddf5 6 0x12d02012c02]⟩,⟨2,0x11da8a2,0x10110201100,[.raw 2 0x3dd7f5f 8 0x12c02012d022304]⟩,⟨350,0x2fa4f1,0x7615014000312,[.raw 10 0x1dc771dc77236771dc8da368d9dc7733a 29 0x120e0207842f4e2b3e2a292808812501d21f02e81c01d21601d2121413,.raw 9 0x109849d683793ab46f379bcf4cea75 49 0x192e02d92c012b01e62503fe240298232e1d2e1902840e2e0d0515018c2c092a092602ed25029822381d381801cc110511,.diag 258,.diag 146,.diag 202,.diag 202]⟩,⟨580,0x79d7d6,0x8716514000312,[.raw 11 0x3f57eafd5fabf57eafd5fabf57eb09e13e39 29 0x1280202be2b01cc2a04fb2501c4210cb61f01c41a0cb6160cb6122d11,.raw 10 0x25b96d076c71941db1c6719c6719354d5 31 0x1aa2c012a6e25221d22196a0e0c0426552501aa2401aa220420041844110e,.diag 360,.raw 6 0x34d02d340b4d34d020b4 17 0x2a2241d1d1d1b1d181d1413120c0a1202,.diag 360,.diag 190,.diag 190]⟩,⟨90,0x625c95,0x1605100141302,[.raw 6 0x175f55e6d752179a6d57 25 0x4b2c062b0c2a092802ac2502ac225a123c0e0a110f2e030d04,.raw 7 0x2d6f92319c919b8a33cf264 38 0x3264b255a241e220c1d0c181e11460c1e0b04132d2c012a1e252823061d041b0619160e0211,.raw 8 0x6f74749274749274ec74747492 28 0x610050c04152b0f29362605a8253a211e1e01d21d581a01b4191e13,.diag 30,.diag 75]⟩,⟨50,0x57e633,0x9807605413002,[.raw 6 0x165aa591a9645183eaaf 34 0x642c062b062a1429052801e125321f321601fa122813642c012b012a6425320e0a0b,.diag 35,.raw 7 0x387131c3898e353870e264c 26 0x41102192f322c022a012902283225019623141d0a190a100515,.diag 45,.raw 7 0x3e7d0df7086f9f3e7d0e1be 17 0x112023224051d051b051805140312020d,.diag 45,.diag 45,.diag 45]⟩,⟨330,0x14e5b2,0x6101501413002,[.raw 10 0x1d475242751d4909d4751d47524290b1e 27 0x16120203ef2b02882a0b286e2113e21f01dc1a12f41604a60a7311,.diag 115,.raw 9 0x11654459bea8a6aa3e4a8bfd362ca8 38 0x2932c102b102a05266e206e1d6e1901a0133c1204a60b0a15372f372c02ca2316146403020b,.raw 10 0x1a877e4d6a329859df77ddf77e16935df 20 0xb1816120b0e06372f372c6e242c1d0b180b0e0c,.diag 275]⟩,⟨3870,0x3f9e8a,0x9810716504312,[.raw 12 0x6976974adb1fdb34adb1fdb3da973702f219f93 38 0x9c92c6b2a019e2835a92509881012860e050d078e2c172b0a2a01e81d01e81903cc1202110e,.raw 14 0x1f717dc5f717dc5f717dc5f717dc5f717dc711987edf71 32 0xd280201e22a07b1272c92250eda200eda1802fa1111d40e0ee2040ad0010513,.diag 1650,.raw 10 0x2bfafcd5afebf356bfafec9b26c937cdf 44 0x22a62c602b042a44cc233f862202d12009fd1e07e81c0ab91909fd150dc81302bd1207e8100a1b0525621104,.diag 660,.raw 12 0x9ac9ac57ec409ac57e9ac9ac9ac9ac57e57e9ac 26 0x4972f04972c0dc22403ac1d01d61801d60e0c01d61205940904,.diag 1820,.diag 1820]⟩,⟨650,0xb0c0ab,0x1000510141302,[.raw 6 0x71f91f9e791c7e79e47 25 0x4a2b262a0128192502a21f02f21602f21203900b0811192e02,.raw 11 0x3f57eafd5fabf57eafd5fabf57ebac613bf5 36 0x1280203c22d6b2a03c22716ed2509e220641b01b41a08ae1864156411640f09e20e1219,.raw 10 0x111c1705b4d43446d350f05444dfcdf05 38 0x1962f072b0b264b256424141914180a0f0a0e120126322501fa23641d0a100a0e1e0d640310,.raw 10 0x1ce99232a5bf467264672646719c73a64 25 0x4b2f192c322406322c64243c1d1e1b1e181e1201960c320810]⟩,⟨2,0x1fd523,0x10210101100,[.raw 2 0x3df775f 6 0x12c02012d02]⟩]
def pts : List (ProductTerm t16.length) := [(0x2cc62fc,3,13),(0xff2276,3,14),(0x519674a,3,36),(0x2e1cac,3,43),(0x141cc79,3,45),(0x4d2ed52,6,11),(0x14a5a1d,7,35),(0x648ace1,7,37),(0x5a8fb21,9,36),(0x416c514,9,47),(0x675e4bf,11,12),(0x2c0ccb,11,17),(0x813bfe,11,32),(0x65130e,11,35),(0x83a70a8,11,36),(0xa2390e,11,46),(0x5533e8e,12,24),(0x20ee8b4,12,27),(0x3e7e410,12,37),(0x675f2,12,40),(0xa33cb02,12,47),(0x18ca29e,14,35),(0x89282d,15,37),(0x47643,16,31),(0xa052ad,16,44),(0x10819d5,17,37),(0x4e7a7,17,40),(0x4c59b8,17,47),(0xcd73e8,18,29),(0x1753ca,18,45),(0xfac9a0,19,37),(0x3a998,20,40),(0x33b23dc,24,35),(0x1654166,27,35),(0x1478f8a,29,44),(0x24b19f9,34,46),(0xafe3b5,35,40),(0x4017a4a,35,45),(0xd4767b9,35,47),(0x16a1aad,36,44),(4161,38,40),(0x308d69,38,44),(0x824ba,38,47),(0x3608769,44,44),(0x1277571,44,46),(0x2762bb6,3,11),(0xe00989,6,9),(0xfbb9c4,7,12),(0x4c74a1,3,29),(0x870a0,3,40),(0x71751d,9,18),(0x6331eb,9,25),(0xe36dd,11,38),(56945,12,31),(0x348c08,13,35),(35844,13,40),(0x2f6339,14,46),(0xe4799,14,47),(0x15009fe,16,37),(0x646f63,18,37),(0x11dd90,20,36),(0x26d2f0,21,37),(0xad51ae,22,37),(0x13c5fb,23,37),(85656,24,38),(28188,24,40),(0x21d58,25,40),(0x34a839,26,37),(0x70185c,30,37),(0x9b2a9,37,40),(0xaf965,40,47)]
def sqs : List (SquareTerm 13) := [(0x33e83b,![1,2,-1,-1,-1,4,0,-1,-1,-1,-4,3,2]),(0x6f3000,![2,1,-4,-2,2,-1,1,-3,2,3,0,-2,1]),(36393,![21,33,31,-23,-26,-37,20,31,-64,52,-5,-29,40]),(1146,![112,206,78,-148,-200,-198,161,-144,145,-67,143,256,-136]),(1019,![108,-238,22,56,-11,-126,-139,208,-130,-221,256,-18,91]),(1778,![256,147,-70,-102,-195,43,-6,68,-137,83,-21,-76,82]),(376,![166,-40,-218,118,23,-120,256,-103,-24,64,172,143,-193]),(3000,![7,-2,34,-72,23,130,2,35,-103,116,-256,28,38]),(2051,![41,-56,58,40,-55,-28,-125,256,-224,-1,112,-73,114]),(0x44210f,![4,3,-3,-3,-1,0,0,0,-1,0,0,-1,1])]
def scale : ℕ := 0xcbcf2250159e98
def width : ℕ := 103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t16 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C08.N16

namespace W22Vega13.C08.N6
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t6
local instance : NeZero t6.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨1600,0x18911000,0x1004310121100,[.raw 11 0x15acd39a734a272b59a4ad79a2b456b34e69 72 0xfd02d019b261ea32546fd240c8e190e991805ee1205ee1005ee0f05ee0e01fa0c01fa0b0d190f802d31261bd92537b22301a01e23961d01a01c01a01607a01101a00e12aa0d1217,.raw 12 0x7868b78b7853cf97868b77867867867868b78b7 20 0x1cd243d180404d324501d501b1318501450120c,.diag 100]⟩,⟨360,0xa1a9f00,0x8710610504312,[.raw 7 0x66cc1f3660f9b366cc1c3e6 29 0x6e02b03d42a242802e82121e01f02e81a21e01606a51201b911131202,.raw 10 0x1f67d9f683df67da0f7da0f7db5e7da0f 31 0x510020f2b01ba2a01c92620fc2502c22101961b02c21a0196150196111e13,.diag 180,.raw 9 0xf5502824f547acef533b7abd5413b 47 0x1b423111d04141b10140b0a02842d11ac2c1f2b3e2a06872501a024582002cc1d06821901a01703cc120494111e19,.raw 8 0x6fc46fd8c41ac46fc46f1a6fc4 17 0x1be24111b1118111408111d1112140906,.diag 180,.diag 180]⟩,⟨1120,0xd4f0800,0x6501403111002,[.raw 11 0x3676115d184308ca0f91841f0611942ba574 57 0x62b162a2c2808cc2508cc2201dc1d04ec1204f10c051106f52d0aa32c242b0c2a04ec2708cc2510f024781f01f21b03b81970140aa60e0a19,.diag 400,.raw 11 0x2c89792f1647287c12f1643e0590f825e4bc 17 0x2c18381438120604b024381d381b0c1808,.diag 620,.diag 1025]⟩,⟨2700,0x98f3460,0x5141301210001,[.raw 12 0x68527ce3388888a40743a404a06bca40ce3743 55 0x7842d0a2b5c192b18028c1301bc126411080e080d0c840c07e80b05e4091807de2d122a028e250580246c1e02a01d6c192d1807840112,.raw 11 0x50e4d69adab6c6a1c9ae8750ea1d43935a6b 23 0x78e2401871d01871b0187140187120a03b82401871804,.raw 12 0x9f87289f87dc9f89f850c9f850cd7c9f89f850c 42 0x42e62d6c2b12281c902419a81d049c1902e81308b81108b80e02e80d4dac0c05170190146c1007840306,.diag 2520]⟩,⟨60,0x165cc180,0x1050410301120,[.diag 5,.raw 7 0x369f3db366d3f9366cda7cf 24 0x518020f2d0a242323031f051d0215061302120210050c14,.raw 7 0x40810227881020408102040 8 0x4240238243c0904,.raw 7 0x2c9f3f230593d66858b254f 40 0x372d012a34240a1d02146e0c3203020f01a52d022b732501e62301ae1d22184211700d01fa091413]⟩,⟨18920,0x15562240,0x110541000312,[.raw 16 0x81b87920792081b881b8792079208a508a5081b879207920c308 36 0x3b81f03b80e0455f82c12de2b07b22a01bb2924c3253ba61f5dd61613e2136ca4120a13,.raw 15 0x5c5e56d86f6ee2f5c5e4206adb29e36424b8bd970cdedab6c 62 0x62db2d3d2a2edc250185c2240cba1e18f61d01e41b14e619069e112d880e67fe0b021722b02d01842a22b02511981d13a0182a1406c7120de01155f80c12,.diag 17600,.raw 13 0x16de3405846dbd6deb089a02dbc680b6f5846c22680 25 0x52ac2406c61d06c61b06c618069d1210f0090c06c614291204]⟩]
def pts : List (ProductTerm t6.length) := [(0x247b9018d,3,12),(0x119f1abc,3,14),(0xc5c568f,3,17),(0x4c3f34f2,3,29),(0x23d98183,3,32),(0x4ed26ec,3,43),(0x112c55707,7,12),(0x1e1beb4fe,7,37),(0x77262349,7,45),(0x60ab3d2,9,38),(0x1d3c548bd,11,12),(0x1021cc73,11,16),(0x42f2ff3c,11,18),(0x232c557a,11,20),(0x562fc81,11,31),(0x15c07ae6a,11,36),(0x82222e4b,11,37),(0xababfd,11,40),(0x177e3b1c,12,14),(0x8267bc5b,12,16),(0x3340aa8f,12,24),(0x1486e4e31,12,37),(0xac89a3b,13,45),(0xaf394e3,14,16),(0x8f9893e,14,25),(0x1ab93c60,14,45),(0xe11c03a,16,17),(0x63ec127,16,18),(0x3bc8570,16,19),(0x5192c42,16,25),(0x12aed951,16,37),(0x6e4cd25a,16,45),(0x26c68d6,17,20),(0x3c9370e,17,24),(0x353b0f8,17,31),(0x17f4289,18,18),(0x3c2f3ba,18,25),(0x29ab6c2,18,30),(0xc790416,18,36),(0x7d66ec,19,24),(0x71fc102,19,31),(0x3d6621a2,19,36),(0x8bcf950,20,25),(0x3cc62ec,23,37),(0x3d1d6172,23,45),(0x39e5ccf,24,24),(0x10a34266,24,25),(0x4266441b,24,45),(0xf8cd98,29,30),(0x273162d,29,31),(0x8844e7,29,40),(0x3b4c06f9,30,36),(0x55280aa,31,37),(0x2b024b5d,31,45),(0x11a7e9f3,36,37),(0x113fd7db6,3,11),(0x3f22c17,3,19),(0x1d64f06,3,36),(0x158222,9,24),(0x191850ff,11,23),(0x51f684f,11,45),(0x1cdf30f,12,20),(0xcc83b3,12,40),(0x7c9db427,12,45),(0x2c16c8,13,18),(0xa2769,16,42),(0xae7d6,17,36),(0x6f357,18,19),(0x3386f0,24,29),(0x1e63dd,24,37),(0xab17be,1,11),(0x2cf0498,3,13),(0x1aa94c4,3,18),(0x8f38e70,3,35),(0xc576feb,3,37),(0x6166817,3,45),(0x1db3e265,6,11),(0xa1ae14,6,18),(0x1807699,7,17),(0x2e1e83d,7,19),(0xf75517a,7,29),(0x310a06,7,42),(0x238ab3b,8,11),(0x41da732,8,45),(0x532ad75,9,12),(0x6d90d4,9,17),(0x22965a,9,36),(0x5313d5,10,11),(0x644b99,11,14),(0x5e73b1,11,15),(0x6cb856,11,17),(0x14ac28,11,19),(0x13095e,11,21),(0xfd75ae,11,22),(0x541884,11,29),(0x64a1d4b,11,30),(0x4fed7d3,11,32),(0x3b049cd,11,33),(0x29e49eb,11,39),(0x326d5ea,11,44),(0x43bf54f,12,18),(0x829a13b,12,23),(0x3063038e,12,25),(0xcb458,12,31),(0x4ca14,13,13),(0x21a09c,13,20),(0x7b794e,13,40),(0x3f6c535,14,14),(0x728ba,14,17),(0x79344e,14,20),(0xb192f,14,24),(0xbe74f4,14,37),(0x7a82251,16,35),(0x1ed6262,16,36),(0x18ef23,16,43),(0x8c305,17,18),(0x1016cf,17,23),(0xb22f2,17,27),(0x8cca3,18,31),(0x5a070b1,18,37),(0x148de75,18,45),(0x27aa153,19,23),(0x296974,20,45),(0x7c5af,24,38),(69913,24,41),(0x5823db,24,42),(0x40a51,24,43),(0x6cf58e,25,36),(0x85ebd,27,36),(0xcd2e89,27,45),(0x410e8d,29,36),(0x1c870ba,31,36),(0x12c8db3,34,36),(0x506950,35,36),(0x8510dc5,36,36),(0x20fe95,36,39),(0x25cd15,36,42),(0x5351ef,36,44),(0x64f8cc8c,36,45)]
def sqs : List (SquareTerm 13) := [(0x5de31d1,![0,0,0,1,0,0,0,0,0,-1,0,0,0]),(0x26948079,![1,0,-2,0,0,1,1,0,0,0,0,0,0]),(0x4925633d,![0,0,1,0,-1,0,0,0,0,0,0,0,1]),(0x29b5df0f,![1,0,-1,0,0,0,1,-1,0,0,0,0,0]),(0x6270ddc7,![1,0,-1,0,0,0,1,0,-1,0,0,0,0]),(0x30da0455,![1,0,0,0,-1,0,1,0,0,0,0,0,0]),(0x1a9f9eed,![1,-1,0,-1,-1,1,1,4,-3,0,-1,0,4]),(0x3f6a79,![6,-3,-4,-6,-4,5,6,16,-11,-1,-3,-1,16]),(0x3df846b,![1,2,-1,1,-1,-1,1,2,-4,-2,2,-3,4]),(0x39cb753,![0,0,-1,0,1,0,0,0,0,0,0,0,0]),(0x10b26a,![1,0,-1,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t6 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C08.N6

namespace W22Vega13.C08
open FlatCases
theorem solve7 : AffineWireTree.Solves t7 goal := N7.conclusion
theorem solve8 : AffineWireTree.Solves t8 goal := N8.conclusion
theorem solve3 : AffineWireTree.Solves t3 goal := AffineWireTree.combine t3 l3 goal solve7 solve8
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve14 : AffineWireTree.Solves t14 goal := N14.conclusion
theorem solve9 : AffineWireTree.Solves t9 goal := AffineWireTree.combine t9 l9 goal solve13 solve14
theorem solve10 : AffineWireTree.Solves t10 goal := N10.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve9 solve10
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve11 : AffineWireTree.Solves t11 goal := N11.conclusion
theorem solve15 : AffineWireTree.Solves t15 goal := N15.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := N16.conclusion
theorem solve12 : AffineWireTree.Solves t12 goal := AffineWireTree.combine t12 l12 goal solve15 solve16
theorem solve5 : AffineWireTree.Solves t5 goal := AffineWireTree.combine t5 l5 goal solve11 solve12
theorem solve6 : AffineWireTree.Solves t6 goal := N6.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C08

namespace W22Vega13.C09
open QuadraticCertificate FlatCases
def t0 := roots 9 true
def l0 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l4 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,1,1,-1,1,-1]
def t7 := AffineClosure.positive t4 l4
def t8 := AffineClosure.negative t4 l4
def l2 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
end W22Vega13.C09

namespace W22Vega13.C09.N3
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t3
local instance : NeZero t3.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1d70c3e,0x10210101110,[.raw 2 0x3df7757 6 0x12702012e02]⟩,⟨6,0xa5ca078,0x1103100111200,[.raw 2 0x17df57f 19 0x5250a240a22022002180211040e050f012a02,.raw 3 0x25b2d925b6 8 0x32d012a04022a02]⟩,⟨6,0xd913a3,0x1106504311200,[.raw 2 0x177dd7f 19 0x525022002180211040e050b012a0224022206,.raw 4 0x8888a88c88888 23 0x22302142428220220061e041c04180217061506131913,.diag 2,.raw 3 0x377db5b76d 19 0x12d042404052a011d011b011801140112050d,.raw 2 0x17df57f 8 0x32d022a04012a02]⟩,⟨150,0xae5ff8,0x8761015430211,[.raw 8 0x73875541d7417dafc3c3c34141 24 0x192a0a2528220418140e0a0f2532240a220a2006180a110c,.raw 6 0x2082080c820d20820820 27 0xf2602f7251424782101d21d01ce197c1801ce0f400d1013142302,.raw 5 0x4c609826318c6084 18 0x14232822041e04170415041332050e042002,.diag 70,.diag 110,.diag 60,.diag 100]⟩,⟨2,0x527bb3,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e022304]⟩,⟨90,0x1f263fc,0x111401030211,[.raw 6 0x208203b2820820820820 21 0x5a255a222420121b241812151211360e0511122402,.raw 7 0x681c61056e463468d1c8c18 41 0xe2c1e2507842310210c200c1f03a61d5a0e280d02b60c01fa0b1917012c052a5224322312180a0e0c,.raw 4 0xdd3dd33ddd333 18 0x52a3224041d041b0418041404120e052d02]⟩]
def pts : List (ProductTerm t3.length) := [(0x12686564,3,34),(0x1587df,3,38),(0x34bd6556,11,36),(0x3032031,11,44),(0x1a0dadb8,12,35),(0x5e81ce,15,44),(0xd2449,16,40),(0x8f3eba,16,44),(0x206823,17,44),(0x4d0662d,18,34),(0x2295b0,18,38),(0x43413,18,43),(0x9e7068,18,44),(0x255f64,19,44),(0x292c9c8,20,34),(0x17791e22,20,35),(0x353049e,21,35),(0x2209a5,23,24),(0x1412764,23,34),(0x8b2717b,23,35),(0x4f59e4a,23,45),(0x45f5f1e,24,35),(0x5319242,24,45),(0x96e61d,25,32),(0x2d39c07,25,34),(0x3866f8a,25,39),(0x30de7,25,40),(0x15745c,25,44),(0x1d278e74,27,36),(0x9c22248,27,45),(0xdd9f158,28,36),(0x4b5b37d,30,34),(0x1909e74d,30,36),(0x5e34c25,31,36),(0x3198b28,32,45),(0x242e2e,33,44),(0x59c3b9d2,34,36),(0x784902,34,37),(0xac5b753,35,36),(0x4430e258,35,42),(0x3057b14a,35,46),(0x24c192f9,36,37),(0x17db2eb,36,38),(0xc02d68,36,44),(0x30103665,36,45),(0x2c6cda,37,38),(0x33ce6d,37,40),(0x436424,37,41),(0x181f23,37,43),(0x242207dd,37,45),(0x1493c04,40,45),(0x6edb608,42,45),(0x1e08db,3,43),(0xeb7a2d0,6,35),(0x126c8e,13,44),(0x2012e0,14,44),(37714,20,43),(0x58cff6,24,39),(0x142d94,26,44),(0x189d81,29,29),(0xa6a0679,30,45),(0xe11f38,32,37),(0x5da95fd,35,37),(0x43a84b,35,38),(0xaee1dc,36,40),(0x1a95e6fd,36,42),(0x57847,37,44),(87101,38,40),(0x5797a,39,43)]
def sqs : List (SquareTerm 13) := [(0x21891aa0,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0x1846d57e,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0xc3bc037,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(0x2066656,![0,1,-1,-1,1,0,2,0,0,0,1,-4,1]),(160,![59,54,-66,108,-87,-86,-153,183,-102,-36,178,-209,256]),(2881,![220,164,-129,-256,-13,-53,26,-53,101,101,10,-70,-79]),(0x34807,![45,-3,-12,-14,14,20,20,-20,-5,-5,-23,-64,49]),(0x8ecba,![12,10,-14,3,-3,-8,-5,-10,-11,-11,16,13,10]),(35243,![2,56,-60,10,-9,-22,-32,-1,4,4,39,64,-52]),(0x1a476f,![3,0,0,-1,1,1,-1,0,1,1,-4,-1,-3]),(6617,![52,-91,-133,-63,67,-55,112,-91,85,85,45,256,-252]),(82144,![37,-10,-7,1,-4,-7,49,26,-64,-64,27,6,-5]),(5189,![122,-256,73,28,-15,124,42,142,13,13,-115,-228,115]),(3847,![61,-16,165,-35,-12,-38,-119,24,9,9,-256,133,-139]),(199,![240,-121,-70,-70,56,2,256,-130,-191,-191,-19,182,-7]),(0x2ab9a,![12,49,46,-1,-17,-9,-10,37,-64,-64,25,-52,-31])]
def scale : ℕ := 67500
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t3 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N3

namespace W22Vega13.C09.N7
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t7
local instance : NeZero t7.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨16,0x1def2,0x5114031020011,[.raw 5 0x13421389a318c6108 39 0x126372501b4230820041e4c1d041c04160411120e4a0d46032819012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨2,0x25806,0x1010010201110,[.raw 2 0x1df7f57 8 0x12e020c04012f02]⟩,⟨6,41023,0x14311000211,[.raw 4 0x9977977999d77 19 0x12a0205250a240a22022002180211040e050f,.raw 3 0x7e7f27fe49 8 0x32a062404032d02,.raw 2 0x17df57f 8 0x12d040904012a02]⟩,⟨46,40527,0x1040310121100,[.raw 6 0x9df3d4b277277249df7 54 0x1a02e0e2c0d2602c52513ec24088623021f4219049e18401701820f01cc0e02ca0c501b022c052564232c1d0219140e140b0a060511,.raw 7 0x40810216c81020408102040 18 0x2240201d224171d171b1718171417120a0d,.diag 4]⟩,⟨6,0xa8a7b,0x1104300111200,[.raw 2 0x177f57f 19 0x5250a22022002180211040e050d012a022404,.raw 4 0x888ac88888888 17 0x224020a24031d031b0318031403120a0d,.raw 3 0x25b2d925b6 8 0x32d012a04022a02]⟩]
def pts : List (ProductTerm t7.length) := [(71192,6,43),(0x250b0,11,44),(0x3fb2d2,12,12),(0x5408d,12,21),(0x6bb7c,12,25),(0x358d6,12,35),(0x712d2,12,37),(0x432375,12,46),(6510,13,44),(0x59dda,14,35),(0x9b49e,14,36),(10340,15,44),(29257,16,44),(4066,17,44),(0x62d91,17,45),(0x3e143,18,35),(9398,18,38),(7455,18,43),(3095,18,44),(0x1bd16b,20,35),(0x33262,20,46),(16777,22,44),(0x4ba0d,23,35),(24430,23,45),(97856,24,24),(0x2a8a9,24,35),(0x2102a,25,37),(4666,25,38),(1011,25,40),(7009,25,43),(0x4f0e8,28,36),(4339,29,40),(0x886bf,29,46),(0x3aeeb,30,45),(0x1dbeff,31,36),(0x3d6486,35,42),(0x2b9ce,35,44),(0x13cdeb,36,37),(42425,36,40),(0x82ade9,36,45),(0x4ddb30,36,46),(20868,37,38),(2934,37,41),(0x1a6d1,37,46),(14180,38,46),(1661,44,44),(0x338ce,44,45),(0x3f7c6,45,47),(10591,6,40),(4702,10,25),(0x8508f,12,22),(0x1b92c,14,29),(5448,14,41),(35137,14,44),(0x67f6e,14,46),(47410,17,46),(0x51257,18,34),(0xcc76d,18,36),(0xc7956,18,45),(25569,20,45),(10897,22,25),(1471,23,43),(54219,27,36),(0x158ce9,27,45),(17525,28,44),(2412,30,40),(46322,32,46),(5343,33,44),(84125,34,37),(62669,35,37),(18545,35,40),(27548,36,38),(0x1ff85b,36,42),(16092,37,43),(766,38,47),(0x6285b,42,45),(0x19be7,45,46)]
def sqs : List (SquareTerm 13) := [(0x13aad7,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0xe004b,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x4bc0c9,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(3825,![4,-15,10,-1,0,7,6,1,3,3,-16,-2,-6]),(0x2af2f,![1,1,0,-1,1,-1,4,-2,-1,-1,-1,-1,3]),(21847,![3,0,0,1,-1,2,-4,1,-1,-1,-1,-3,4]),(0x246ab,![0,2,-2,-1,1,0,0,0,0,2,0,-4,2]),(68393,![1,-4,1,2,-1,2,2,2,0,-1,-1,-3,3]),(1485,![3,-4,-16,0,2,1,15,-2,-1,0,9,6,-2])]
def scale : ℕ := 0x94c80
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t7 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N7

namespace W22Vega13.C09.N8
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t8
local instance : NeZero t8.length := ⟨by decide +kernel⟩
def p : Fin 3 → CachedRows.Data := ![⟨16,10901,0x5114031020011,[.raw 5 0x13421389a318c6108 39 0x126372501b4230820041e4c1d041c04160411120e4a0d46032819012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨2,34590,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨24,20045,0x1010010003120,[.raw 6 0x1b95b9656e59656dbce5 29 0x52f02232f1e2e1e2d062901b425481e0c1d0c1b0c19541302ac092317,.raw 6 0x199d99e76679e7c59667 25 0x72f02142e052d012c05250a23021e021c0c1b021714120515]⟩]
def pts : List (ProductTerm t8.length) := [(3102,6,43),(54998,6,47),(83447,11,11),(30715,11,29),(14749,11,44),(0x1b844,11,45),(98253,12,37),(5827,14,25),(7175,14,37),(1993,14,44),(3937,17,25),(5717,17,37),(93978,18,35),(75642,18,36),(1123,18,38),(59788,18,45),(22427,18,47),(20725,21,25),(404,23,38),(1854,23,43),(11195,23,47),(7810,24,24),(2514,24,25),(63254,24,35),(11215,24,36),(9711,25,29),(171,25,43),(32732,25,47),(6626,27,29),(0x1d78e,27,36),(847,27,38),(116,27,41),(44376,28,35),(9526,28,47),(6342,29,29),(830,29,38),(1342,29,43),(53582,29,46),(0x26ae4,30,36),(1105,30,38),(862,30,43),(61367,30,45),(29759,30,47),(12108,31,35),(1197,32,32),(19680,32,35),(1537,32,36),(29057,32,42),(526,32,43),(1819,32,47),(5203,34,46),(0x7e2d1,35,36),(53751,35,37),(629,35,40),(0x5f5bb,35,42),(3252,35,44),(88070,35,46),(0x224bc,35,47),(0x55998,36,37),(13539,36,40),(3201,36,43),(7424,36,44),(0x57403,36,45),(1942,37,38),(2623,37,43),(0x1b5d6,37,45),(79823,37,47),(1034,38,46),(84,40,44),(3188,40,45),(922,40,46),(703,41,46),(3849,42,43),(21,43,44),(994,43,46),(7472,44,45),(186,44,47),(53504,46,47),(1413,6,32),(13358,23,45),(126,28,38),(293,31,32)]
def sqs : List (SquareTerm 13) := [(0x1fe72,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0x2ac09,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x1e668,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(63420,![0,0,1,0,0,0,0,0,0,0,0,-1,0]),(0x200b4,![0,1,0,-1,0,0,0,0,0,0,0,0,0]),(23,![8,64,1,-32,-31,-25,19,8,-22,-22,56,-8,-18])]
def scale : ℕ := 2304
def width : ℕ := 50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t8 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N8

namespace W22Vega13.C09.N5
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t5
local instance : NeZero t5.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x32c347,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x530fa61,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xcfe33c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012e02]⟩,⟨2690,0x978c89,0x8716015040312,[.raw 13 0xfbe7df3ef9f7cfbe7df3ef9f7cfbe7df43aa1d5a40 29 0x6280201962d062b01962502ac2402ac223c1b3c1678123c0e0bd20014,.raw 12 0x8838833b56d5d0b3b56d5d0bd0bd0bd0b289289 42 0x3902d022c082b0f2a019625039022501b501402b80e1201d72503ae2403ae2201922001921801f6110c,.raw 9 0x178bc132f178265e2f178bc1309978 33 0x23942a06a7260196df2502e0213f861d02e01a3f86194d8e0f46a8011e133c1202,.diag 1590,.diag 1590,.diag 1160,.diag 1160]⟩,⟨228,0xaea8d5,0x8706504111302,[.raw 8 0x5959ab7259ab92595959ababc4 37 0x202b39280b912516a22416a22202c01b02c01608f41204ba0e3213392d012b0a1b0a160209,.raw 8 0x6c6cb8b83fb8b83f3f3fb8b8b8 24 0x1be2502fc2402fc224c204c184c116b0e050f262a090e04,.diag 50,.raw 9 0xf67b43dedda87bd9ecf67b43e1ef6 18 0x5120204ba24391d391b391839142012050d,.diag 82,.diag 183,.diag 183]⟩,⟨670,0x2f44b6a,0x8716514000312,[.raw 11 0x3df7bef7defbdf7bef7defbdf7bf1d63ae7d 33 0x328020d8b2d432b07280d8b251a96241a9622059e1b059e160abc12059e0e1415,.raw 10 0x2807a92c7ab344b1c2cd334cd33425896 35 0x5f2d4b250196221e1b420e0a28253c243c222e20041d32180415041404122a116e0c16,.diag 370,.raw 8 0xbcbc26bcbc26bcbcbcbc2626bc 18 0x59e24431d431b431843140712020d1e1202,.diag 330,.diag 330,.diag 180]⟩,⟨18,0xb10576,0x1000110131200,[.raw 6 0x208208208227a0832820 21 0x22202052a05250a24022002180211040e3c020511,.raw 5 0x7ce7273dd3939f39 45 0x12c5a24282312180a0e0a06050d2d2e3f2c18ce2305e4222420121e0aa21d121c241a121605880e240d02f219]⟩,⟨228,0x350b9f5,0x8706504111302,[.raw 8 0x6b6bbd843ebda43e3e3ebdbdd6 38 0x202b39280b912516a22416a22202c01b02c01608f412780e3213392d012b0a1b0a16120e020b,.raw 7 0x1a3598d1acd98d1a359b366 36 0x132b132607b62507b6240eec2201be2001be1b01be1801be1404ba1104ba0e1917262d02,.diag 50,.raw 9 0xf67b43dedda87bd9ecf67b43e1ef6 18 0x5120204ba24391d391b391839142012050d,.diag 158,.diag 183,.diag 183]⟩,⟨9900,0x8c7937,0xba90810765432,[.raw 13 0x10008004000cab9ab80024fad850008004002001000 34 0x13ab2d632b632813ab250bd22207de1b07de160fbc1207de0e021313ab240dc22204,.raw 14 0x191197d591197d591164472d96446c17493d24fe3eec17 26 0x6e125059414059410060cf22e06912505941e05941d0594190a,.raw 15 0x3f877f0efe1dfc3bf877f0efe1dfc3bf877f0fa1660d6bf87 38 0xb28020cf22d0b2b0cf2250cf22419e42204a6206e1d01dc1b05941801dc1406f01109ba0e18,.diag 8780,.raw 12 0xb04b0437ab04b0437ab04b04b04b0437a37ab04 49 0x196e42e0196e42d04bc290196e4271099260394f1250196e4230193b61d578e193ca8180193b60f1e940d141903821202,.raw 13 0xac0bf03d7158bc9f5604d13f113445603d71eb9344 37 0x52423e42301ec1703b4140810ff2407c02311842203b42003b41b01c81901ec1301c81210,.raw 14 0x217085c1dd8e6f2170776217085c217085c1dd87762170 23 0x3efc2401b81d01b81b01b81801b8140a01b81230cc0904,.diag 8720,.diag 390,.diag 7050]⟩,⟨150,0x87f3e,0x7615041030211,[.raw 8 0xa27a5c70ca705ccaacacac3e3e 30 0xa2d0f2a192514220420041b0411100e101e241e2206200a180611140c0c,.raw 7 0x4132660c182660dfbf7dbb7 30 0x9267325682101f02002ca1d681a02ca1902ca0f01f00d1e130f25081804,.diag 90,.diag 90,.diag 120,.diag 40]⟩,⟨20700,0xb41ab0,0x1870610151432,[.raw 13 0x100080040002f1e8880040020010008004002001000 38 0x48d42d02f42b02f42848d4250191a8221d881b1d88163a90121d880e01e3ac0005151d882402,.raw 14 0x151bb2f605bc03e05b4fbfb454fbf00f159c567ed1700f 32 0xec92e1afa2506a61e04fc190ae4140ae4100c0cb12e04be1e0ae41d05e81908,.raw 16 0x7f037f037f037f037f037f037f037f037f037f03d45d83817f03 39 0x1728021afa2d172b1afa251afa2435f42208fe2001e61d03cc1b0ae41803cc140eb01113e20e18,.raw 14 0xcf08912244891224433c211838731f872916fab13ac4e 47 0x32fd2a49d1251cee215a9e20099e1d14b61a5a9e195eba1814b2136ab40f5eba0d09171d2c0a852502ac2208c41d08,.raw 15 0x36849a1cf56b2d058446f613439b4247646d08dec1ead4d0e 28 0x5e9c2402a21806e0143c120806e01d06e01b04be1806a4121adc090a,.diag 10610,.diag 3420]⟩,⟨740,0x470bc4,0x9817615040312,[.raw 11 0x389758de9c4c656f4e762145b8850ce19e54 36 0x4b2d022b2528461602f20e0a0b01aa2d072b01b92502f22402f2224a1b3c160194120211,.raw 10 0x27466198662b566251b62bfb63c337cc6 38 0x12b01b92502f222581b720e020b01eb2d372532240a236422602060180a14681103860c0215,.raw 6 0x2eb8bbae2eebaeb8b2ee 30 0x2fe2b05bc2a03e72614c125089a1d089a190ab20f01a094012811071202,.diag 300,.raw 8 0xcaca11caca11cacacaca1111ca 15 0x2f224251d251b251825140a251202,.diag 505,.diag 470,.diag 285]⟩]
def pts : List (ProductTerm t5.length) := [(0xf19d81a,9,35),(0x1f43d660,9,36),(0x29be52f5,9,45),(0x93a55e6,11,36),(0xc1bf1,11,40),(0xcfe64c,11,43),(0x1f3e449,11,44),(0x41b3747f,11,45),(0x620c72d,12,24),(0x6674148b,12,34),(0x628b8c5,12,37),(0xd0f96,12,43),(0x1859237,12,44),(0x991a1f,14,25),(0x1be31fb,14,34),(0x84f7f1c,14,36),(0x12a518,14,43),(0x2a02cc,14,44),(0x3c8554a,16,37),(0x137748,16,43),(0xdb416,17,44),(0xe88bbc,18,24),(0x28dd7c2,18,29),(0x4d2a49f,18,34),(0x113c438,18,36),(0x1d39db,18,41),(0xa96f8b,18,44),(0xb94b3f,18,45),(0x53fb7b6,23,34),(0xb3aa9e,24,32),(0x407fcd8,24,34),(0x4e1bf3e,24,35),(0x2250f6,24,40),(0x1d256b,24,44),(0x28955a1,27,35),(0xcc870,29,32),(0x23bfc6e,29,35),(0xb5d40,29,40),(0xb9f0f,29,44),(0x78f0c,30,40),(0x26f8f08,31,34),(0x181f97,32,40),(0x1109afd,32,46),(0x182e8f2,34,40),(0xbce636,34,44),(0x1a6f0c13,34,46),(0x8d6333,36,37),(0x8bbd7f,36,40),(0x76453d,37,41),(0xe79552f,37,45),(0x1d512,38,40),(0x10bb9d1,40,45),(0x5c5020,43,46),(0xde6b05,10,37),(0xcad8f8,12,29),(0xbc1963,17,34),(0x57feae,20,34),(0x325f5,25,40),(0x9d2cb,29,38),(0x115c9be,34,36),(0x5cd38,37,38),(0x1e96bd,37,44),(0x3dea2,38,44),(0x49fd0,40,46)]
def sqs : List (SquareTerm 13) := [(24589,![16,4,13,-9,9,-3,-10,7,-57,31,-36,-30,64]),(297,![18,45,-14,-6,-11,-29,-13,4,-19,25,25,-64,52]),(2780,![147,141,-14,-53,-51,-256,191,-68,-18,-142,110,81,-169]),(10145,![55,-16,3,-176,138,-132,-61,111,-175,256,-29,-253,254]),(9122,![57,73,-45,-7,-90,66,18,38,-87,146,-19,-256,143]),(0x2de7a34,![3,0,-4,-3,4,-4,4,-3,-2,3,-1,1,0]),(2775,![80,119,11,141,-162,-93,-120,199,-2,-34,184,-256,73]),(0x2c1da,![4,1,9,-17,-8,24,5,-2,-10,64,-33,-41,21]),(0x1d2a85,![11,4,-2,-8,2,-11,5,1,-16,1,2,3,3]),(0x1da89,![11,22,3,-44,-64,27,22,10,23,9,27,33,-9]),(4407,![174,42,15,87,-172,-36,-62,219,-181,39,105,-228,256]),(18810,![51,16,-7,-21,-64,6,31,8,35,-53,34,31,-25]),(2838,![110,212,-48,54,-256,42,24,67,-87,114,140,-184,-31]),(0x344b0,![2,0,0,-10,7,-1,1,0,-13,16,-10,-5,12]),(0x5249e,![9,-2,6,2,3,-12,-6,11,-15,-16,3,-3,4])]
def scale : ℕ := 0x6e28224be071bc20b1390
def width : ℕ := 132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t5 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N5

namespace W22Vega13.C09.N6
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t6
local instance : NeZero t6.length := ⟨by decide +kernel⟩
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6eecb,0x10110201100,[.raw 2 0x3dd7f5f 17 0x12e02012c282302151213080e0a0b2d0d]⟩,⟨2,0x24fd28,0x20110101100,[.raw 2 0x3fd775f 23 0x12e02012c2d230120131d011601130a0e010d5f0c3213]⟩,⟨3420,0xa9aae,0x1987605411302,[.raw 12 0x5f04bfab97624bfab98165f05f05f0ab9ab9d5c 41 0x242b01ab2821b32542e62442e62207ca1b02e8161adc120dae0e0a1306d72d1b2b01941b028e160209,.raw 11 0x154b91722e45c8b91720aa1542a9722e45c8 29 0x4ba2d04ba2508f42201e42001e41801e41101e40e08f40c1001e41b02,.raw 13 0xef27794655de4ef28cabbcb89cef2779465632aef2 41 0x18712025dc22e092959d32702eeaa2356912211f72011f71b5a1a119d1911f71537ab1311f70f2219,.diag 1350,.raw 13 0x1000800400297f89d80040020010008004002001000 23 0x9bf240203ef2401ab1d01ab1b01ab1801ab1401ab120c,.diag 315,.raw 9 0x1ccc6633198cc660381c0e6633198 21 0xdae2e262c0eec2305ac1d02b00e1dd80c0c4c1b02,.diag 2205]⟩,⟨1170,0x191b71,0x1876504111302,[.raw 9 0x793ce1cf279c3afe82793ce1f0f87 37 0x1b2b1b2805a3250ac62402de22028e1b028e16049c12028e0e03c200051501872d01c82204,.raw 11 0x26a7a57b9e930abdd7b8d11a23457baf75ee 32 0x2d2e0926028e255a24049c22121d12187e110e0e02e80c14028e2d481b280e06,.diag 200,.raw 11 0x400801002507f28010020040080100200400 19 0x1a0240206d224751d751b751875147512020d,.diag 650,.raw 9 0xd46a351a8d46a351a99cce351a8d4 34 0xe882e04280cc02301c822282005f81d5015281003900e1c900c45a60a0b17042c02,.diag 810]⟩,⟨2,0xa14d8,0x1020110101100,[.raw 2 0x1fd775f 29 0x12e020c04042c052a01d2230221541d02160211260e040d0a0b01d715]⟩,⟨20800,0x1b90e8,0x8761501413002,[.raw 16 0x78b078b08af878b078b08af878b078b078b078b08af88af8c9f0 37 0x7a812022dda2d01ea2b01ea282dda255bb4245bb42212a41b12a41612a40e03bef0000515,.diag 4680,.raw 15 0x39c173833b8dce0b9df9dc6b98fabda98194033b8e771ae63 45 0x35c22e38eb2d03a02b03a0266c9a2335f41320c012050f05c62e04f12d2bae2320c02206c01e06c014029c130e,.raw 15 0x3bf077e1410147a778ca080efc1df827a077e141028203bf0 23 0x2d42408901d089018089012084ecc2408901b08901406,.raw 14 0x1e855b9de856fede857a1545d7a16d8fdedde857a1545d 39 0x478c2e02c52d422c1a2b1a284c96230284201ebc1d10a00e0193a20c1401812c03861401821006,.diag 17240,.diag 15290]⟩,⟨80,0xab82e,0x716541030211,[.raw 7 0x607a9214c5c93060c181224 36 0x52e232d0a2514220220021d0a1b0611080e0213012619250a24322204180a11320c020f,.raw 5 0x1821318c1318c6084 20 0x12290c2602de2528213c20281a3c0d0f0f041802,.diag 50,.raw 6 0x20820334820820820820 16 0x1424041d041b0418041404120c142402,.diag 50,.diag 55]⟩]
def pts : List (ProductTerm t6.length) := [(0x17c0f58,11,36),(0x763a77,11,37),(0x21f6d1,11,45),(0x43fa41,12,24),(0x728e97,12,37),(0x14d319,13,14),(0xe4b1a,13,37),(0x4e3ec,14,14),(0x225324,14,37),(95364,14,43),(97814,15,44),(84065,16,17),(0x109aa7,16,36),(0xfc9c5,16,37),(55115,16,38),(84904,16,44),(0x1af0b3,16,46),(0x8d402,17,18),(0x808a5,17,20),(0x2117da,17,27),(0xc6470f,17,36),(43830,17,40),(62348,17,44),(0x770ef,18,24),(75297,18,25),(0xde4c7,18,29),(0x1f31fa,18,35),(0x197bd,18,43),(0x2c9f3,18,44),(0x1e28f6,18,45),(0x11c89f,20,35),(0x4f47c,24,29),(0x122f69,24,34),(0x19fb15b,24,35),(0x3018f,24,44),(0x8f757,25,37),(0xb2f13,27,29),(96507,27,44),(0x574d6,29,31),(0x5b85ea,29,36),(0x2b25d,29,44),(0x2609a,29,46),(0x2b970,31,34),(0x443504,31,35),(78556,33,44),(0xfbc973,34,36),(0x86b092,35,36),(0xc35d11,36,37),(0x10eb81f,36,46),(20588,37,40),(0x40bc7,37,44),(87969,40,45),(0x80753,11,24),(0x40ed9,11,25),(0x94421,11,30),(0x9ebc0,11,31),(0x204a10,12,14),(0x164d69,12,20),(0x55131,12,44),(91517,13,44),(0x6c267,14,36),(32698,14,44),(0x379f7,16,45),(92261,17,29),(11728,18,38),(35177,19,44),(0x6cdbe,19,46),(0x39f59,20,32),(947,20,38),(26689,20,43),(3529,25,40),(0xaaef5,27,35),(0x70e39,30,37),(2781,35,37),(59098,35,40),(18715,37,38)]
def sqs : List (SquareTerm 13) := [(87,![82,153,-174,97,-51,82,45,83,-256,-225,0,256,120]),(36556,![6,-4,0,-5,4,-15,10,1,-9,8,3,12,-16]),(203,![39,-47,-23,15,3,-147,-72,117,-88,-86,167,-51,256]),(88750,![6,0,-4,2,-1,-3,7,1,-8,-10,1,16,-5]),(6048,![11,-9,-4,-7,7,-1,7,7,-16,16,-12,-2,2]),(2229,![20,-20,11,-14,22,-64,25,-23,14,13,4,35,15]),(0xd1713,![0,1,-1,0,-1,-2,1,2,-1,-4,4,1,-4]),(1895,![28,-34,-6,5,-3,-9,-6,42,-64,9,11,-10,47])]
def scale : ℕ := 0x17030002200
def width : ℕ := 85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t6 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N6

namespace W22Vega13.C09
open FlatCases
theorem solve3 : AffineWireTree.Solves t3 goal := N3.conclusion
theorem solve7 : AffineWireTree.Solves t7 goal := N7.conclusion
theorem solve8 : AffineWireTree.Solves t8 goal := N8.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve7 solve8
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve5 : AffineWireTree.Solves t5 goal := N5.conclusion
theorem solve6 : AffineWireTree.Solves t6 goal := N6.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C09

namespace W22Vega13.C11
open QuadraticCertificate FlatCases
def t0 := roots 11 true
end W22Vega13.C11

namespace W22Vega13.C11.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 1 → CachedRows.Data := ![⟨2,16384,0x1110110121100,[.raw 2 0x15d775f 29 0x52a0421031e031c041a0317031404130111270f040e020d5519012902]⟩]
def pts : List (ProductTerm t0.length) := [(0x53e39,7,10),(0x1b4a6,7,12),(88689,7,14),(3409,7,38),(73674,10,11),(10308,10,14),(78382,10,16),(3409,10,38),(29206,11,20),(44035,11,29),(36414,12,24),(21585,12,27),(589,13,44),(7424,14,14),(64665,14,35),(30171,14,36),(1471,14,42),(1968,14,44),(25335,15,34),(627,15,38),(462,15,40),(2461,15,44),(45775,16,35),(19240,16,36),(837,16,38),(16291,16,41),(10435,16,42),(282,16,43),(360,17,44),(10187,19,41),(7178,20,24),(9749,20,25),(9835,20,27),(1,20,38),(899,20,44),(4103,21,34),(31083,21,36),(695,21,40),(553,21,44),(3333,23,34),(88141,24,35),(50442,25,35),(46353,26,36),(224,26,40),(834,26,44),(8551,27,29),(5857,27,32),(40466,27,34),(11651,27,36),(862,27,38),(282,27,40),(1006,27,44),(834,28,44),(1250,29,30),(32412,30,36),(1306,30,44),(38449,31,34),(635,32,40),(773,35,40),(60966,35,41),(3242,36,38),(33,38,43),(1764,40,42),(70,40,43),(0x1cf65,2,34),(0x27c7a,2,36),(40248,7,36),(7622,10,27),(17648,18,41),(210,19,44),(9492,20,35),(2160,20,36),(256,21,25),(1140,24,34),(411,24,40),(8212,30,34),(413,30,40),(70365,34,36),(18991,36,39),(2,38,45),(4,40,44)]
def sqs : List (SquareTerm 13) := [(47902,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(75570,![0,0,0,0,0,0,0,1,0,-1,0,0,0]),(47902,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(48332,![0,0,0,0,0,0,1,-1,0,0,0,0,0]),(75137,![0,0,0,0,0,0,1,0,0,0,-1,0,0]),(48765,![0,0,0,0,0,1,0,0,0,0,-1,0,0]),(55130,![0,0,1,-1,0,0,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C11.N0

namespace W22Vega13.C11
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C11

namespace W22Vega13.C12
open QuadraticCertificate FlatCases
def t0 := roots 12 true
def l0 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l3 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,-1]
def t7 := AffineClosure.positive t3 l3
def t8 := AffineClosure.negative t3 l3
def l7 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t15 := AffineClosure.positive t7 l7
def t16 := AffineClosure.negative t7 l7
def l8 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t17 := AffineClosure.positive t8 l8
def t18 := AffineClosure.negative t8 l8
def l17 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t31 := AffineClosure.positive t17 l17
def t32 := AffineClosure.negative t17 l17
def l18 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t33 := AffineClosure.positive t18 l18
def t34 := AffineClosure.negative t18 l18
def l4 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t9 := AffineClosure.positive t4 l4
def t10 := AffineClosure.negative t4 l4
def l9 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t19 := AffineClosure.positive t9 l9
def t20 := AffineClosure.negative t9 l9
def l19 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t35 := AffineClosure.positive t19 l19
def t36 := AffineClosure.negative t19 l19
def l20 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t37 := AffineClosure.positive t20 l20
def t38 := AffineClosure.negative t20 l20
def l10 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t21 := AffineClosure.positive t10 l10
def t22 := AffineClosure.negative t10 l10
def l22 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t39 := AffineClosure.positive t22 l22
def t40 := AffineClosure.negative t22 l22
def l2 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
def l5 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t11 := AffineClosure.positive t5 l5
def t12 := AffineClosure.negative t5 l5
def l12 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,1,1]
def t29 := AffineClosure.positive t12 l12
def t30 := AffineClosure.negative t12 l12
def l30 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t45 := AffineClosure.positive t30 l30
def t46 := AffineClosure.negative t30 l30
def l6 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t13 := AffineClosure.positive t6 l6
def t14 := AffineClosure.negative t6 l6
def l13 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t25 := AffineClosure.positive t13 l13
def t26 := AffineClosure.negative t13 l13
def l25 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1]
def t41 := AffineClosure.positive t25 l25
def t42 := AffineClosure.negative t25 l25
def l26 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t43 := AffineClosure.positive t26 l26
def t44 := AffineClosure.negative t26 l26
def l43 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t47 := AffineClosure.positive t43 l43
def t48 := AffineClosure.negative t43 l43
def l14 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,-1,-1,1,-1,1]
def t27 := AffineClosure.positive t14 l14
def t28 := AffineClosure.negative t14 l14
end W22Vega13.C12

namespace W22Vega13.C12.N15
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t15
local instance : NeZero t15.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x30db9fc,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨22,0xb7baf8,0x4111011030211,[.raw 6 0x34820820820820820820 19 0x1e2f012619253223141b020e3c03050f140c02,.raw 5 0x5294bb2977bdeca5 23 0x22901260a210a1f0a1a0a160a11420d0f110b2f160304,.diag 2]⟩,⟨26,0xf9dbdc,0x4100100131200,[.raw 6 0x201a082082082083a820 15 0x1a0b0202c52e0d2c02c5280d261909,.raw 5 0x9ef7a3ef47d18fbd 26 0xd2f140c1a03060126192564230a1f1e1d200d32090196070a11,.diag 20]⟩,⟨26,0x124d210,0x3000100111200,[.raw 5 0x9ef7a3ef4631f7bd 23 0xd2f140c1a0306012619256423281b160e0a0d32030a0f,.diag 20]⟩,⟨2,0x4ce694,0x1011011030211,[.raw 3 0x4d24924924 13 0x192e012c192801261909020b02,.raw 2 0x1575ff5 24 0x22901260a210a1f0a1a0a160a11420d01a511012f020304]⟩,⟨22,0xbf3fa0,0x1000310101120,[.raw 5 0x8c630846118123d8 25 0x830160304062c0126192503902301a01d0a0e460d32033211,.raw 6 0x1d8e38f37637638dd763 10 0x33002032d0609100806]⟩,⟨22,0x1db2e98,0x1000310121100,[.raw 5 0x8c630846118123d8 32 0x1c8300b2b0b2604a6031909062c0126192503902301a01d0a0e460d32033211,.raw 6 0x1d8e38f37637638dd763 10 0x33002032d0609100806]⟩,⟨2,0x289f24,0x110201011001,[.raw 2 0x35fdd7d 8 0x12d020130020904]⟩,⟨392,0x21b4980,0x6101501413002,[.raw 10 0x1ea7aa217a9ea885ea7a9ea7aa2188772 31 0xb1202119d2b08e72a3129312603ea2158861f03ea1a58861633c31203a913,.diag 105,.raw 9 0x7b3dddcf759bb9ef8e94af5deee7b 29 0x3f92f09290b822303f81201fc0e700d0a0d192f012901fc276e230209,.raw 9 0x1136bcb1af819635e26be89cb258d7 22 0x4ab24621d491b62180d146212050d5524051b111406,.diag 332]⟩,⟨2,0x329ddc,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04012e02]⟩,⟨1230,0xcfc3e4,0x7610150403120,[.raw 11 0x3be5b0b626b2d8705359df51277ce0bd34d6 27 0x221d0c1b6610061e2f0c2c1e235c1d7e191810060d3c0c05d00312,.diag 890,.raw 11 0x5ffb22b06c8ac158364754d5565e85d60d91 28 0x552f02e82701aa23161b085f2f042903f423019012320e200d6e0c0e,.diag 1060,.diag 510,.diag 170]⟩,⟨14,0x561d68,0x141301010021,[.raw 5 0x108461084210f4210 21 0x2d30012c2823121d0219080d0a0b0a0f010a0e0304,.raw 4 0xf111ff1f11ff1 8 0x72d0e0904073002,.diag 13]⟩,⟨2730,0x71b8e4,0x8701651413021,[.raw 11 0x46fb6990138e409f69c6379e59f73ef20271 32 0x462f1c2c462301c91d028a191c1263102a0d0af803121c1f411d1c1401a71008,.diag 510,.raw 12 0x3f03f0acb3f0acbacb3f0d55535acbc10acb3f0 30 0x8d12f272920c0230afc1205be0e02b80d040d02c52f0ddb27058a230207,.diag 325,.raw 8 0x11cacacacacaca111111cacaca 23 0x15aa2402911d01c71b029118029114029112020d251b02,.diag 1895,.diag 2405]⟩]
def pts : List (ProductTerm t15.length) := [(0x2ad3ad36,3,7),(0x2b3d99d,3,11),(0x971a29e,3,24),(0xd231d35,3,34),(0xa482b87,3,45),(0x8830e66,3,46),(0x13bc3a28,6,9),(0x2b4d689c,6,11),(0x33eaabea,7,12),(0x192950c7,7,35),(0x1bea519e,7,46),(0xc9913f,9,48),(0x11f6d20c,11,37),(0x15acdc34,11,45),(0x39b1628,11,47),(0x1d095633,12,35),(0x30f0c9ba,12,37),(0x3b5d1b3,13,35),(0x112ef45,14,35),(0xd88920,14,37),(0x2125bf4,14,46),(0x43a1de9,16,35),(0x12a69e8,16,37),(0x2537e0,16,44),(0x2bba06a,16,47),(0xe675f,20,38),(0x77be3eb,24,35),(0x1f11a61,24,47),(0x49b4fc,30,45),(0x269e4b,31,38),(0xca1f731,35,45),(0x773bca,38,48),(0x44d3227,46,48),(0x232d172,6,7),(0x2c13a66,3,16),(0x9dae7,3,23),(0x60a1043,9,45),(0x1db1dfb,9,46),(12350,11,46),(0x44e32,16,38),(0x44be644,35,36),(0xba973,45,48),(0x2b8aab,3,3),(0x26eca15,3,9),(0xadf27,3,15),(0x1eb03b,3,28),(0x233e72,3,43),(0xc1e936,6,24),(0xb9a32,7,14),(94820,7,20),(13378,7,38),(10902,7,42),(0x22f8ee,10,48),(67540,13,48),(8548,16,30),(0xa76964,20,30),(28910,24,45),(0x585f25,24,46),(0x6f2b47,37,48),(0xbebc07,3,13),(42812,3,14),(0x23210,3,18),(0x60bebc,3,20),(0x24aa8f,3,22),(0x2ae1c29,3,27),(0x153b7c,3,29),(0x2082ef,3,31),(15953,3,38),(0xcc6a3,3,41),(0x5a732,6,16),(0x5063e,6,20),(0xe623a,7,18),(0x1ae5f,7,45),(0x59c8d8,9,30),(0x2484c,9,31),(0x211120a,9,36),(0xb7bf1,9,37),(58870,9,44),(19765,11,35),(0x18dcb,11,44),(66410,12,24),(0xeaf88,12,25),(0x116fc5,12,47),(26166,13,44),(0x42756,18,24),(19581,18,38),(0x245fef,18,47),(0x7cc72,20,25),(0xd9ff1,20,35),(15815,20,37),(45035,20,44),(0x18c7e,23,35),(2921,23,38),(0x1f800,24,44),(1361,27,38),(0x36efc,29,30),(22736,29,44),(0xde7e02,29,48),(0xb40f95,35,48),(0x80ce6a,47,48)]
def sqs : List (SquareTerm 13) := [(0x2514df,![0,0,7,1,-8,-2,0,4,-2,-3,6,3,-1]),(0xbe744,![1,-7,10,-1,-5,2,1,6,-10,6,-9,-2,16]),(0xa19b4a,![1,-3,0,1,0,0,1,0,0,0,1,2,-1]),(0xcdbb17,![0,1,-1,-1,0,2,0,2,-1,2,-3,-4,4]),(0x34382a,![8,-4,-9,3,4,1,8,-6,2,4,-4,3,-3]),(1175,![52,290,-162,4,-102,-44,52,60,-128,124,222,115,-22]),(0x8b655a,![3,4,0,-4,-2,-4,3,-4,-2,-2,2,8,-3]),(0x183cb0,![7,8,-1,-8,-4,-8,7,-8,-3,-3,4,16,-7]),(0x279453,![4,1,-9,-2,1,3,4,1,-1,8,1,-2,1]),(2325,![199,3,-294,-250,256,-120,199,-196,-44,109,-85,62,-48]),(0x12429c,![4,5,1,1,-7,-5,4,0,-4,1,9,8,-5]),(4650,![45,67,-93,2,10,36,45,142,-203,92,-63,-53,256]),(0x331a08,![3,2,-11,1,3,3,3,0,3,2,2,0,-4]),(0x9ea25a,![1,-3,-3,4,4,-1,1,-4,5,-3,1,2,-8]),(0xe7b53,![7,1,-7,-5,1,-2,7,-3,-5,4,1,8,0]),(39500,![2,-67,46,-25,19,-3,2,-32,-6,-42,-61,32,31]),(0x165a47,![0,0,0,1,0,0,0,0,0,0,0,0,0]),(70600,![0,-1,1,0,0,0,0,0,0,0,-1,0,0])]
def scale : ℕ := 1
def width : ℕ := 50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t15 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N15

namespace W22Vega13.C12.N16
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t16
local instance : NeZero t16.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd4adcaec,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨26,0x566f8258,0x4100100131200,[.raw 6 0x201a082082082083a820 15 0x1a0b0202c52e0d2c02c5280d261909,.raw 5 0x9ef7a3ef47d18fbd 37 0xd2f140c1a030601fa30072c032b04290196223c1e1e1d1e1b1e191e18018a0d02de072819,.diag 20]⟩,⟨2,0x1c12b990,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04012e02]⟩,⟨13080,0x84916d40,0x6510140301120,[.raw 15 0x36676634cc6a858b31a6b854031b33d0b14636d70b319500c 50 0x211f01881d0bca1025a7030826f9300b882c10af2503fc1e59ca1d66e4190d801706c61403fc1202ca1103fc0d11ac030a19,.raw 15 0x597f9300cd6a46db35a66b52603192c8db86b2c2c99ad4980 46 0x9d32f16932713a62302e61d03cd1b01a5090dfe070e0ea12f6a2a01d1290cf22403e4b02358cc1202bff60c0a0f,.diag 12400,.diag 7410,.diag 2470]⟩,⟨4410,0xf8117418,0x7101601514032,[.raw 14 0x1f4c7d3210e7d31f4c8439f4c7d31f4c7d3210e843b086 37 0x5a1202019b852b4f9f2a03b92903b92622ba210698b61f22ba1a0698b61604a9ae1202d413,.raw 10 0x2c436ac4b12c4b10dab10dab12c4b10da 24 0x1f52d312c03881d03ea1903881003ea0b0fa8030e621402,.diag 900,.raw 13 0xa6053055cd4c12d0ab9a98302cb41a4955ceae6a60 32 0x12d12f3f292fe82311dc1208ee0e02c40d040d01e12f1693270ac6235a0d0209,.raw 12 0x8776dd9584f3dbd9586dd8775fc8779589586dd 28 0x10f02403b91d02df1b03b91801bb1403b912020d08e5242d1b7f1406,.diag 3510]⟩,⟨238,0x3fd3f2a4,0x1000110131120,[.raw 8 0x37b4b4b4af48b432b43232b4b4 28 0xd2c2d2441236c19091409126c10280c04dd030513191d010d110706,.raw 9 0xd2a1d0e865a60d0daf436bb5e8743 49 0xece2f0ad02d332c55256621441f221e241d05ec1805ca1705ca1006ac0d1e1903a930112c06d2235a1d7e0d01aa0c0a0d]⟩,⟨14,0x82e4f5b8,0x1300100111200,[.raw 4 0x1eff1ff111fff 25 0x72f0e0c010b0e03081930012c2823121b0215080e32070a0f,.diag 1]⟩,⟨14,0x49fbf108,0x1000110131120,[.raw 2 0x2aaeaaa 27 0x22c05240a23141d11190114011311100a0c640314010f17010702,.raw 5 0x9bdee945d374a6f7 23 0x72f0e0c0f070e03081930012c3223141d080d0a0c0a0d]⟩,⟨2,0x2b84a820,0x111011020011,[.raw 2 0x3575ff5 32 0x2330052f012c0a255023041e1e1d021b160d140901dc077d17012f020c020306]⟩,⟨50,0x115e0798,0x110511040312,[.raw 7 0x406d0204081020408102072 10 0xa0b02052e0528280006,.raw 6 0x314c9c71249c7b9fb249 36 0x530052f052e0a23061f021e0219040e1005300f2f05250218021402111e0c0a0b140912,.raw 5 0x108421084210d4210 23 0x132c072b172902ac281726039025780f780d23110a0302,.raw 5 0x1873b1873b0ec39ce 19 0x3224051d051b051801140112020d0214021204]⟩,⟨6320,0x10aa4f00,0x6110150403120,[.raw 14 0x1b886511b249b99b246c926e66e2274a6e21b24cf526e6 34 0x141b04da1003e00b063230322f01f02d442c04c81d05bc1960140210640c17cc0314,.diag 3410,.raw 14 0x2b35699188495c98848e4a572c34250e8df98846212572 53 0xadf300baf2f502e372c332a02c02718a622058e1e04c61d201403fe10021701c82e022a082616de23501903e61701b01208b30c10,.diag 3490,.diag 1435]⟩,⟨42,0xce6328c,0x1400100131200,[.raw 7 0x167b0204081020402daa040 27 0x2a0c030b2a03064b3001d22f032c7823361b0615180e0196070a11,.raw 6 0x354b5d4bd752f5d4bd75 21 0x152f230b0401af2e0726461d46190e0d0682030a0d,.diag 38]⟩,⟨2,0x1fd67060,0x111011030211,[.raw 3 0x6924924924 29 0x1c83001c82f0a2c012b012603c2235a1f0a1c5a1b5a1803c215020c02,.raw 2 0x1575ff5 24 0x22901260a210a1f0a1a0a160a11420d01a511012f020304]⟩]
def pts : List (ProductTerm t16.length) := [(0x8df15cfd8,3,7),(0x2858bd5df,3,11),(0x50cde4511,3,16),(0x28277e33e,3,24),(0xa2d099728,3,34),(0x2ae8c883,3,38),(0x8878cb06f,3,48),(0x827559310,6,11),(0x1de8cce56,6,24),(0xb5896df30,7,12),(0x61138e7af,7,46),(0x642ff25a,7,48),(0x53c3b0ab,11,37),(0x7b089b4f,11,44),(0xd331515f9,11,45),(0x1a53fe9d5,11,46),(0x4b84dc602,11,48),(0x158faca40,12,24),(0x22c663b26,12,25),(0x1049c4fdc5,12,37),(0x19acb57e4,13,35),(0x2a8feaf1,13,37),(0x6e68ba64,13,46),(0xfdb6138,14,35),(0x195e33e,14,44),(0x2c638d18,16,30),(0xc45deda,16,44),(0xbbf45795,16,46),(0x2344b3a49,16,47),(0x475eb854,16,48),(0xc046ebc,20,38),(0x2d2f5a616,24,35),(0x100b2e485,24,46),(0x1a42003eb,24,47),(0x363dd8b2,29,30),(0x3387482,29,44),(0xc3cdd985,29,47),(0x8d2e79f5,29,48),(0x1d9605380,30,36),(0x1cf5521,31,38),(0xb4bbfb5,31,48),(0x46eaa7a9a,35,36),(0x145cce2e,36,38),(0x11becf457,36,47),(0xbb14fbe08,36,48),(0x544d2796,9,12),(0x28e934a,7,47),(0x26e62aa,12,34),(0x36ca99a6,16,35),(0x1ebf928f,16,37),(0x10944604,24,48),(0x48b118,30,31),(0xeb8d913,36,44),(0x1369a3c2,3,42),(0xe57cde,7,35),(0xfd2cacc,7,45),(0xc5f87c1a,11,35),(0x18281d4d,11,47),(0xee069d7,18,48),(0xe1abb10,20,46),(0x2831e,27,35),(0x6f8c32e,31,35),(0x5648c0cd,3,9),(0x1e8e12,3,14),(0x10411715,3,20),(0x4c5fe,3,27),(0x216d7a,3,41),(0x2321daae,7,16),(0x22d8864,7,36),(0x10b0e28e,8,48),(0x8c77c4be,9,36),(0x217ed4c2,9,45),(0x18c1fe1d,9,46),(0xe69db3fe,11,36),(0x29e69af,12,44),(0x39f2e,13,25),(6280,13,44),(0xcd5be,13,48),(0xab3a1,14,37),(0x97a5e0,14,47),(0x1c798dbe,16,39),(0x135ac900,23,48),(0x1944c,24,32),(27556,24,38),(0x3a6f79,24,45),(0x7fc23c,25,29),(0x5196344,29,35),(0x23e9011a,31,47)]
def sqs : List (SquareTerm 13) := [(0x2b79fb,![36,-35,31,-15,-26,-6,36,-64,-6,-10,-35,48,6]),(0x1cfb6ffa,![1,-4,-10,2,8,5,1,-3,6,-1,-4,1,-2]),(0xd1016ea,![6,8,-9,-6,-2,-3,6,-2,-3,8,8,4,-3]),(0x9151e091,![1,-1,0,0,0,0,1,0,-2,0,-1,1,2]),(0x6371d,![111,-77,-11,-35,-9,-14,111,-57,-200,56,-77,82,256]),(0x8cb7a6b,![1,1,4,-12,4,-10,1,-15,2,-12,1,16,-12]),(0x9fa94afd,![1,-2,-1,1,1,1,1,-1,1,1,-2,1,0]),(0x2249567,![3,0,3,0,-4,-2,3,-9,13,-1,0,6,-16]),(0x43af8a0,![4,-4,0,-4,0,0,4,-5,-1,-2,-4,8,5]),(0x75f792a,![3,-2,-17,9,16,0,3,-5,-2,5,-2,-1,-5]),(0x45596b,![47,64,-36,-49,-32,-43,47,22,-60,42,64,24,-30]),(0x45c4762,![0,0,-1,0,1,0,0,0,0,0,0,0,0]),(0x3957b0,![1,0,-1,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t16 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N16

namespace W22Vega13.C12.N31
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t31
local instance : NeZero t31.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0x66bc8,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013002]⟩,⟨2,0xf4e17,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨176,0xbc1a8,0x1004310121100,[.raw 8 0x28d8d89b5a28d828d82828d8d8 53 0xb2602932504d82404a62301f21804a60c04a6070a0f01962f51eb2d03a32c042602ac2501aada2350203ef21d3c0e21ea0d02de15,.raw 8 0x808080b2fe8080808080808080 8 0x32240232097e0804,.diag 11]⟩,⟨2,0x13c6d6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨18,0x686da,0x1101001310021,[.raw 2 0x177ddfd 8 0x131100104012702,.raw 5 0x846118c2308c6308 10 0x830100b020506082702]⟩,⟨2,0x436c8,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04012e02]⟩]
def pts : List (ProductTerm t31.length) := [(0x14cb3be,3,7),(0x35c159,3,24),(0x9e38be,3,34),(0x16dba1,7,14),(0x35f567,7,35),(0x6e0e7,7,38),(0x2af7b4,7,47),(0x8042c7,7,48),(0x3a985f,9,16),(0x5a84bc,9,36),(0x516db,9,38),(0x59b064,11,32),(0x36ba62,11,35),(0xa4f568,11,37),(0xebbd4,11,44),(0x92eec4,11,45),(0x3436d9,11,46),(0x5b0389,11,48),(0x82702,12,24),(0x500ba9,12,37),(0x149e33,13,48),(46738,14,38),(0x1099c8,14,46),(0x3cb59,16,27),(0x1395b7,16,34),(18300,16,44),(0x478b1,18,29),(0x35530,20,24),(0xad8e4,20,34),(47591,24,44),(0x2c2fed,24,46),(0x2e49b2,24,48),(0x1913c6,27,35),(34579,27,38),(0x89aa5,27,46),(0x73b8c,27,47),(0x93dd3,29,45),(0xfd66c,29,48),(0x1e4940,34,35),(0x1a8844,34,45),(0x1b52cf,35,47),(0x49b1a,37,38),(64950,37,41),(0x39cbc8,37,46),(0x29662f,37,47),(0x301b5a,37,49),(2026,38,38),(664,38,44),(0x10a4a0,39,47),(43171,43,47),(0x24751,43,49),(0x1db92,44,46),(0x214c8c,46,46),(6655,6,24),(0x6e602,7,31),(0x5f173,9,20),(0x2de28d,9,29),(0x563b9,9,32),(0x1e4db1,9,39),(0x5208c,11,13),(0x6fc145,11,36),(16400,13,27),(19589,13,38),(6274,13,42),(0x32346,14,25),(22549,14,44),(0x3fc21,24,25),(0x10c005,24,36),(37552,24,38),(0x8ee25,29,37),(1752,30,35),(71155,30,47),(0x587da,31,46),(0x5c9e8,34,37),(0x2ba44,34,48),(0x17ea6d,35,35),(0x1dbbd1,35,46),(27065,38,46),(0xb8e04,40,47),(4286,43,45),(2705,44,44)]
def sqs : List (SquareTerm 13) := [(0x555efc,![0,0,0,1,0,0,0,0,0,0,0,-1,0]),(4780,![46,-3,-64,-7,25,10,35,-32,-16,45,-20,-15,7]),(99,![40,-256,-109,191,134,90,-25,-104,151,-206,-46,248,-66]),(223,![6,170,-94,-49,-59,-142,105,-78,70,28,256,199,-228])]
def scale : ℕ := 0x4c920
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t31 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N31

namespace W22Vega13.C12.N32
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t32
local instance : NeZero t32.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,912,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013002]⟩,⟨2,2902,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨4500,1884,0x1600510141320,[.raw 9 0x5c9249249242e490b9242e493d924 37 0x8e52f01c52c11ca2503c21e16b61d18ce1903c21403c21118ce1046a8030715042c281d04,.raw 14 0x1f887e21f8882d1f887e220b47e220b47e2311c7e220b4 29 0x3c10023d2c3e2b1b2a7d283d2602981f0a1b0298160a1502a211320e16,.raw 13 0x924b5bdf8ed6ea694925add2498c44922172e376b7 54 0x3230642e242606a02512c72408cc23501903db1807840c03f40b07e8071604d82f02ac2e042c392608e5251afa230be61d02ca0d0211,.raw 13 0xf2e89dc4ee277eb579744ede5cf2e7973cba27713b 24 0x48d246918040dbd2401e11d01e11b781801e11401e1120c,.diag 300]⟩,⟨8,1634,0x1101301210011,[.raw 3 0x13cfe79fc9 31 0x1963001962f062c012906a0233c203c1a028e13320d02ac0b029315033102,.raw 2 0x177ddf5 19 0x192f012c012a6424141d14180a12190f013102]⟩,⟨18,859,0x10110301120,[.raw 3 0x6924924924 19 0x531012c0a1d0a1908100a0b3203050f020c02,.raw 5 0x17c9f273e73939f39 38 0x931020c0401b43001b42f092c01b42508b823281d121c3a1902c0134811680d058a0b019119]⟩]
def pts : List (ProductTerm t32.length) := [(11475,3,11),(19308,7,35),(899,7,38),(14135,7,48),(7800,11,16),(13583,11,18),(7976,11,29),(50408,11,35),(4395,11,44),(48375,11,45),(24654,11,48),(9009,12,24),(1151,12,27),(1585,13,18),(6944,13,49),(289,14,44),(2789,16,37),(3841,16,49),(1296,24,35),(32,24,38),(39,24,44),(136,24,46),(4329,24,48),(1876,24,49),(126,25,44),(3349,25,47),(1706,29,37),(9942,35,36),(10755,36,37),(26583,36,48),(301,37,38),(7292,37,46),(88,37,47),(614,38,49),(50,44,46),(1836,46,47),(7803,49,49),(42213,7,12),(8989,11,12),(2067,3,29),(7207,7,37),(346,7,44),(3028,9,16),(347,9,20),(1338,9,46),(2903,10,24),(1649,11,20),(556,11,32),(1929,12,44),(7933,12,47),(1716,13,14),(1670,13,37),(35,13,38),(750,13,48),(54,14,38),(1627,14,46),(607,15,47),(1347,16,27),(56,16,44),(38,17,44),(22,17,47),(1905,18,47),(639,20,37),(168,23,44),(136,23,46),(2355,23,47),(536,24,37),(692,24,45),(209,25,25),(974,25,36),(815,25,48),(2467,26,47),(12,27,38),(195,27,46),(795,31,47),(1729,32,47),(436,35,44),(87,37,44),(2773,37,49),(84,38,46),(50,43,47),(8,44,44),(2604,46,49)]
def sqs : List (SquareTerm 13) := [(24720,![0,0,0,0,0,0,0,1,-1,0,0,0,0]),(226,![11,-1,-16,-2,6,3,9,-8,-4,11,-5,-4,2]),(171,![0,11,-6,-3,-4,-9,7,-5,4,2,16,12,-14])]
def scale : ℕ := 0x269fb20
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t32 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N32

namespace W22Vega13.C12.N33
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t33
local instance : NeZero t33.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1f639a1,0x1010010000112,[.raw 2 0x1df7fd7 8 0x12e020128020b04]⟩,⟨2,0xcb34e17,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨176,0x2cdacf7,0x1004310121100,[.raw 8 0x28d8d89b5a28d828d82828d8d8 53 0xb2602932504d82404a62301f21804a60c04a6070a0f01962f51eb2d03a32c042602ac2501aada2350203ef21d3c0e21ea0d02de15,.raw 8 0x808080b2fe8080808080808080 8 0x32240232097e0804,.diag 11]⟩,⟨2,0x10b10964,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨6,0x2bef3f5,0x104101111302,[.raw 3 0x73c9e493ff 8 0x328060b04032e02,.raw 4 0x888c888888888 17 0x22a03264b25642432230a0e190d040902,.diag 2]⟩,⟨24200,0x38fdbb2,0x110100431120,[.raw 13 0xf303fd9fede605677983cc193961076dc5bf1498a4 49 0x25e83107de30038c2c119825038c200f901e31941d2bcd19129c14038c12319410019ad803031909ba2502f11901840e06,.raw 15 0x75473be877d3aa3925aea8f50c644bee672e285202a18d431 58 0x28b73008e52e07a6972d26862c02a62b168d2607e82507cece2216841d2eb41803c21105ee0f3fa40c0a1b04dd2f15d9190d9e186e0e0f900d0a,.raw 15 0x3acd759aeb35d66c8fb759b6f8f508bacd759aeb36937d26f 56 0x79261cae2342962206049fc72e08c12c792b05c4fe2817d12705f4a02408bf8e2302fa901e558a1c558a1901a0da1502a586135ec412281b]⟩,⟨480,0x29bfb21,0x6115041030211,[.raw 10 0x235886213d74d88621886218862162d8b 28 0x202a212609b02506a023141b018c0e0bdc09050f032602ac24140c06,.raw 10 0x2393bcef8e5a38e4efb3ecfb3ecf61585 27 0x7cf2d272c3c29182601d2213c2002e80d0a0f4b25019623421806,.diag 150,.diag 450,.diag 130]⟩,⟨1430,0x2af2586,0x5410010300112,[.raw 11 0x41b836c0ecbd9760765ecbd97b2e694d2d97 31 0x1be2e072b072a01af2502de22461f0e12460e1e0b120f28461c4617381208,.raw 10 0x320c832cd3340cb34cd334cd19064334 34 0x8cc2e072c212a4d294d260cf22437ee230cf22206821011980b0a15072c03812804,.diag 1150,.diag 1150]⟩,⟨180,0x1cc8664,0x1500410131120,[.raw 8 0x4aa19aa49a72a44aa44040cca4 32 0x92c5a24019123281912140b122b1001910c038b0305131430121d0a19070b08,.raw 8 0x6c9ed06c76449e6c9e76769e9e 43 0x3f431048d30242b0d29212602c52564221e2001961e01e61902e8181417192d012c2823081d280c320a0c,.raw 8 0x709870caca7098709870707098 16 0x5a24081404091d091b0918011409120a,.diag 3]⟩,⟨4320,0x291751f,0x1005410131200,[.raw 13 0x99176bbb5ddaeed776bbb5ddaeed776bfede83b41d 46 0x1b260ac60c040df62c09da2b0d8a2a0bcd260282b32501d2f82345ce1f2a981c2a981b2a98181bb6161bb6112819,.raw 13 0xdffccce66678ed7d45ce66517399945ca2e68a7453 47 0x5a3250bc8240ac62304d2180ac6070a05a331232f232e192d012c0126232501be2302a02002b61d02aa0d0a800a18,.raw 13 0x10008004002989c1c80040020010008004002001000 11 0x9c4240209c409189c0804,.diag 270]⟩,⟨318754400,0x11c4b05,0x9810710605432,[.raw 26 0x1343094a35fc128d7f04330c8792f51504d0c25225808ed896cd3ae2e887e9bbe0a120884d0c253ae2e88 88 0x1db9f8c52e598bf12b06b8f9e02805b2ceb8250cdeb4fc230feaf3ae2205e793fe1f09ed98c01b75d39c18019ecc941703f0afbc160fd4acbe121805b2ceb82d178c922b0be1f629039ffcf6240e98d8aa23039ffcf6220c,.raw 30 0x1f631a6082739681f631a608273968209ce5a07d8c698209ce5a08273968209ce5a082739681f631a60c98ba301f631a60 62 0x4f3cba02e0202b9e5d03109e796c03001bca3b02c04f3cba02301fb84c0200edae1e01d10d5e6a01901fb84c01402f8c6e0120cdfdda01044d29dc00316,.raw 30 0x1de302ef8873f445de302ef8873f44621cfd11778c0bbe21cfd118873f44621cfd118873f4470e2d14f778c0bbdde302ef 77 0x10f3fa912e0232d2f3c82c32d2f3c82b0dbdbb8d2a04d097bdfe2305aa8ddbd62001fd9ec1e81f039cc0bdd21b01afd0d8861a03fabd83d01801fd9ec1e8160599deffba1103848590ea0e3d19,.diag 0x665155c,.raw 29 0xb74068d5ba0346add01a3695034d3444fb375ba0346d2a069a6889f66f3f927e37a3e90bb01c5a6599aa9fb89331d1 59 0x42cf972c4eb18d295e9f8f2605bbe586244bffceb02305bbe586220dd0f3de100e13d8f72c509fd42b5e9f8f2a23a1f4d5284fa68a1d4fa68a190c,.raw 27 0x51eae14bf0d3104e1d7c3a8dbfc751b7f852388c17e1a6228f570a51eae14a3d5c28a4711809c3af85f86988 42 0x4bffceb02407cce1b81d048aaaa41b05b8c2881807cce1b8140a03c2b7941b02949fb01807cce1b81206,.diag 0x8cc1566,.diag 0x1072e4ac]⟩,⟨42565700,0x22c27da,0x7610510401132,[.raw 22 0x2785429e150a785429e150a785429e150a785429e150a78542155858556169e150a78542 61 0x4a2f9b02e10b4a42b0188deac2844af9625039a9b84230291bcd8220188deac1f1bacbc1c0188deac1b1bacbc1836d8f8160291bcd8121802de862902,.raw 27 0x46127317740baee79838e3e6612bba05d773cc1c71f330963e6612c619f1d5c2976ce0ccf6f065a0fc45fa29 74 0x385c6a73037a4fa2e36ad842505f69a99030802e8fbf43110cb8b2c04adf8e62404e59de023168ee42015dee81e01bbcdd61d01d1dcba19019bb8fa142196961235f3c4100feb930318,.raw 25 0x4d61925decadadb877f7f2da1a56d8c24350b6fe5b42ad1cdf71bb77455ee32171929a41dcff668cc 80 0x9f7be3009f7be2e078ace2602b7b6d9240ba2969f2372ffc422318ba41927a4d11801e5f495101213eefc310ad7962c10e1c82b1d9c892a07f9b0832807feec267eb1ac2301b9b0fe1d08d194190213,.raw 25 0x169e04c806bf5979df6a01afd7ddc77d6677d1c035faed3c09969e04cb4f026333be8cbcefb500d7eb 43 0x6d990d9240181f39d1d7dc6d51b29c3a8180181f39d140a03b9efc92404acc81b58aff5180181f39d1208,.diag 0x1c683c3,.diag 0x124d1d1]⟩,⟨1380,0x3286ab9,0x7605100141302,[.raw 9 0xbf5fafe82abf5d07af41a0afd7f41 43 0x588b2e652b602a02ac2823942523942207c01f0e921c0e881b0a1a321623d0121e19412801962302ac0706,.raw 11 0x429aab55696ab7853e14c5a21443556aaf85 38 0x382c56260881250a942415f0226e20039a18050f01962d092a01822801962501ba0e02ac060c,.raw 12 0x6ec6ec99e6ec6ec99e6ec6ecc506ec99e99e6ec 36 0x18a120208fe3008fe2e172c172b5c2904bf2701b82616bb2508fe2303cc1d03cc190517,.diag 600,.diag 690,.diag 990]⟩,⟨1060200,0x297ee6f,0x110160501432,[.raw 19 0x647f83d8b15b80163281ec58c8ff0b194163282c6503d8b15b802b70056e00 54 0x6ce8c2e34a82b03b3f82801d9fc2506e7f0230a9be82203b3f81f57981c03b3f81b01aeb01606e7f012160781d42e08dc2657981906,.raw 21 0x15dc8b67a162c7cea91e18b1f3a78f7acec70abb9173b1c24dd3ea896df20b413b1c2 56 0xdbdcb3005b29e2d32f72c0185b31d01bbca140ae4bc030c0ae4bc31128c2c1096da2415c8f8230298df1d05b29e1903f6d414018a861210,.raw 22 0x2014e67fac69feb1a805399feb1a7fac6a014e680539a014e67fac6b018827fac6a014e6 54 0x29e6300204ceac2c04ddb22b01cbbc2a26fab4201787dc1f0795841b26fab4181787dc1608abc0151fb39c110795840f26fab40e0919,.raw 20 0x7dd4b51dae370f8cac726f2a063095d89bcb5ef3d89bc8575d46a7b5b7faae20c 73 0x180f42d2dad2a03acdb270592fe241396a62311dbca2201b5d220309f1d0398f4101206d9b63108c92c0fec2b139ea7283ff426029ce22506d9b62304b2f2195fa80e06f594060215,.diag 0x89418]⟩,⟨741480,0x4d70a15,0xa901807615432,[.raw 21 0x100caa74ec740af5a019551416a8cd793a7639ca0bce9d8e788ab466bca24e559edf6 56 0x73e43102ef8e2d08e09423718012080aa1902e17942b02b4e02801fbaa2508e0942201c8d81f0391e01b2ea81864c4174d981603bb901216,.raw 17 0x10fa487d243e936ac50fa487d243e921f48c88c644643e921f490fa4 52 0x2d2a93117c72d329b2c02d2a927478c25018e98241cb82003ecd81d0492c6190492c6101cb80d14add0031802ec2a02cbbe0904,.raw 17 0x1dccd1199f733446662333ee6688ccc466623331199f7337b99bdccd 42 0x4de912e60c62a12edd6250dc9ec200684b01b0684b01a07c5bc180684b01107c5bc0e031303b9cd2e02,.diag 0x58fac,.raw 20 0x58a01680f5b6e496f91d66a1b9ff2d680f5f035b680f58f9cf9ff2da72f548043 66 0x19912c65b82b0196ea2a1cd78c2424afbc23378a2201fbaa1903e2f21811eaac1209b1c80b051534a32c34a3292cc9ee2766c52664a9e62305de9c1d01f0a814050f,.diag 0xb0950,.raw 20 0x921a464d8a921a437970ec9d8921a464d8a921a464d8a921a4921a4921a464d8a 26 0x2a1d21d02a1d21b02a1d21802a1d2120816d0b42402a1d21404,.diag 0xb0950,.diag 0x60374]⟩]
def pts : List (ProductTerm t33.length) := [(0x6f415388,3,7),(0x8bbbf7a,3,24),(0x45278ae0,3,48),(0x6571791b,6,48),(0x73a2d1e9,7,46),(0x4d60e066,9,35),(0x6fea49,9,38),(0x4dce2f59,11,32),(0xd19d44d,11,44),(0x565c4969,11,45),(0x322c5b6,11,46),(0xa23b16c,12,24),(0x91e0a28,12,27),(0x480c987c,12,37),(0x5c2d7c,12,43),(0x3ebdef8,14,39),(0xa0d81d3,14,46),(0x7b785e6,16,37),(0x17988a,16,44),(0x1c85410,17,25),(0x28b1b96,18,25),(0x12424f0,18,29),(0x6675665,18,48),(0x20cc0da,20,24),(0x18079bb3,23,35),(0x3f7b890,24,35),(0x5a404f,24,38),(0xedaf839,24,46),(0x51286b7,24,47),(0x5a41353,25,35),(0xf66a15,25,38),(0x5300010,27,46),(0x18bdd5d,27,47),(0xe3b039,29,45),(0x3a4bbfb,29,49),(0x13193e6c,32,48),(0x1cc8479,34,38),(0x19575e8,35,44),(0x58ba2547,35,46),(0x1475c954,35,47),(0x17ecb69,37,38),(0x617317,37,41),(0x3cbd12,37,42),(0x2a96c1a3,37,49),(0x149d4d1,38,40),(0x1e46ac,38,44),(0xf934981,40,47),(0x1bd1eb7f,40,48),(0xb9696,42,44),(0x6ef5fc,42,45),(0xa652ce,42,48),(0xe77612,43,47),(0x29c2ae6,43,49),(0x407ec32,44,46),(0x288ea1,44,47),(0x27c26728,46,48),(0x5e7b33,3,42),(0x3724cdb,6,25),(0x43d23bb,20,35),(0x1a09aa,25,49),(0x1b51833,34,45),(0x3c43a4,35,42),(0xb507dc8,35,48),(0x4f4859f,37,47),(0xbaa29,42,46),(0x5faf594,45,48)]
def sqs : List (SquareTerm 13) := [(0x6cc4c3,![1,-8,13,3,2,-3,-12,5,-3,-10,-12,-10,16]),(0xa50e9,![25,30,-52,-34,14,15,36,5,2,44,-64,-52,36]),(0x163b0d,![10,-1,-9,9,-8,12,-1,3,12,-16,-4,-3,-3]),(0x2e062c,![6,-16,-9,-12,9,-1,15,-2,-1,-10,16,12,-9]),(46096,![12,-11,-18,46,-37,-2,4,37,-2,55,64,-11,-18]),(0x1ee7d,![26,10,-34,50,-49,40,-24,64,26,23,-2,-60,14]),(0x3ba419,![6,11,-6,8,-7,8,-10,-13,5,-8,6,11,-16]),(0x9d9038,![10,-13,-16,6,16,4,2,-6,0,1,-6,-1,-1]),(11898,![2,74,149,-4,80,138,-256,-95,-162,-160,-253,-147,105]),(8985,![178,129,-93,-120,-45,40,84,27,-256,33,39,10,7])]
def scale : ℕ := 0x7579e3a94e37484da7290dbdd94330b3a1878400
def width : ℕ := 210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t33 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N33

namespace W22Vega13.C12.N34
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t34
local instance : NeZero t34.length := ⟨by decide +kernel⟩
def p : Fin 3 → CachedRows.Data := ![⟨2,28655,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨864,9987,0x1005410131200,[.raw 11 0x2f280100200487801001bcc00801d8200400 45 0x18723028e0c04049f95314ea12c4ea12b089d2a38c426029ad41f0390e41b029ad41603f3f61110f00e07b615,.raw 10 0x15eec3b0a18bd143b035fb014050ec3b0 47 0x1b2605a3250bc82405a32304d2180ac607050d322f1d8d2d01952c0426642556f523168e1d140e0be60d34de0c1915,.raw 11 0x4008010027a66c8010020040080100200400 11 0x1f4240201f40904ec0804,.diag 54]⟩,⟨2,26894,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13102052f012c0a2564231a130a120411020e100d6413]⟩]
def pts : List (ProductTerm t34.length) := [(17611,3,36),(19521,6,13),(13102,6,20),(0xa5877,7,35),(81112,7,47),(0x65a92,9,48),(22363,11,44),(0x29879,12,23),(0x38944,12,48),(85297,13,49),(18194,14,46),(5823,14,47),(3877,16,44),(20533,20,49),(14500,23,35),(32286,24,35),(9467,24,46),(49694,25,37),(2838,25,38),(264,25,44),(5438,29,45),(20484,29,49),(8794,31,35),(0x1a4b5,35,48),(4904,36,44),(262,37,38),(23658,37,46),(87224,37,49),(3051,38,46),(2708,38,48),(7211,38,49),(0x2376b,40,48),(3504,44,46),(0x2ec04,45,48),(73883,46,48),(50690,46,49),(15434,48,49),(0x2dec7,49,49),(0x18a52,6,12),(0x1e7c1,9,11),(0x1f1b0,3,11),(4134,3,17),(33826,3,18),(2418,6,25),(29227,6,37),(5794,7,44),(37526,7,46),(40726,9,29),(1324,9,46),(80838,12,27),(0x1cc2c,12,37),(66786,12,40),(32837,13,37),(1143,14,35),(3017,16,17),(3962,17,18),(3067,17,48),(7624,18,32),(40269,18,34),(67338,18,35),(127,18,38),(421,20,27),(15671,20,37),(352,23,38),(281,23,44),(120,24,49),(31476,25,47),(6569,25,49),(35498,27,35),(2894,27,46),(18525,29,40),(2161,35,44),(1013,36,38),(2727,37,37),(1242,37,44),(19604,37,47),(29,38,43),(1854,38,47),(42,43,44),(213,43,47),(439,44,47),(4508,44,49),(55190,47,49)]
def sqs : List (SquareTerm 13) := [(23120,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(21,![4,-30,52,12,8,-10,-48,18,-13,-39,-48,-39,64]),(20380,![2,2,-3,-2,1,1,2,0,0,3,-4,-3,2]),(28,![10,-2,-2,-2,8,-9,1,-16,4,-7,-7,9,0]),(32802,![3,-1,-4,1,0,2,0,0,1,-1,0,-1,-1])]
def scale : ℕ := 0x3cc00
def width : ℕ := 57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t34 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N34

namespace W22Vega13.C12.N35
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t35
local instance : NeZero t35.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd6ec41cdf0,0x1101102111000,[.raw 2 0x175f57f 8 0x12e020c04012f02]⟩,⟨2,0x78bed49d1c,0x101102111000,[.raw 2 0x375f57f 8 0x12e02012f020c04]⟩,⟨2,0x30faa31e2d8,0x1101001010021,[.raw 2 0x177ddfd 8 0x130020c04012702]⟩,⟨2,0x277223eb1c0,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013002]⟩,⟨24,0x24e93182380,0x1105104111302,[.raw 2 0x175f57f 19 0x82b032a1e1f0a1b281632120a10190f012f02,.raw 6 0x20820c20820820820820 20 0x82a0c2602ac2503902401c823280e190d100902,.raw 5 0x52eca5deca52ef7b 10 0xb2e160c0206060b2f02,.diag 8]⟩,⟨12540,0x26ddf24dd90,0x8701601514032,[.raw 15 0x3cd479a9130a074b8bf8984f351e6a3cd479a9130a2616dd0 36 0x895240396120428e92f0bb72b03a22a51d22230fe1f10aa1b41a81631f61210aa0e0a13,.raw 11 0x5f4b3f7d2fa167be967cb39122cf7d2fa59f 39 0x7da33158ef3024b42e01a1d72758ef2514fe1e13f61423c613328e1023c60d0815111401e90e04,.diag 3195,.raw 14 0x15c549f6dcb5266150b72d151e919151b72edcbb72d151 42 0x22c93132fd3002a32b03b62a03b6265a9e240188c32339b622229c12051318832718fb2301a8143c1008,.raw 15 0x43fd6f7d0ff5806610887fadefa1febc4b87fb0ff61feb7be 26 0x38a1d04f31b038a1804f3120830fe2401e91d01e91804f31408,.diag 12240,.diag 8180]⟩,⟨930,0x1fbcbc7ff24,0x6115041030211,[.raw 11 0x44f3eea0de1d9989e7deccd99b33895419f7 50 0x2de2e08fe2d202c252a02de2508fe2305bc0e050f01af3101af2f072c022602de2505bc2405bc2202842005d01846140515,.raw 8 0xb8b82cb8b82cb8b8b8b82c2cb8 39 0x7e2c7e2b18ce271ea825038e21198a200f9e1d038e1a0f9e19198a180f9e0f22f60d2d191c1202,.diag 470,.diag 470,.diag 330]⟩,⟨683820,0x6cdfb72f90,0x1610510401132,[.raw 17 0x1000080004000042cfde998000400020001000080004000200010000 43 0x11b1fd2f04efa32b01b28a2a22e3fa2214ef961f06fab21b1be9c81622e3fa1206fab20e0a1303bd992402,.raw 21 0xe570a72b85395c2a0666d0a14572b8540ccda1428b27d715d886b95c2b18c6d03336 47 0x1bebc1001eabf0e13e0b8030636fae2310994bb302de6a72e03f9d82c05e4972936fae2272de6a725078d9c100a11,.raw 20 0x4e9cb7eb8a4e5d4ad2d79ddfa4e9cbb2aa2d0ebcb2e9978fc84e9cb4e5d4b2aa2 75 0xacbfd310acbfd2f35f62612b8e42315888c2249b41409bab8100fee0a021107b4ea3107b4ea2f43edf82e02cce32b02dbb82a3cb0db2825fa261488ae243fc8aa2314c6ee220fee180a17,.raw 19 0x38795bb37ce2e3388115d9be70f2b766f9c3cab8b8c70f2ae1e55c5c65d9be 33 0x17a5c82401eabf1d01ec8a1801ec8a140801cb1d01ec8a1b01ec8a1204ece40908,.diag 0x51b44]⟩,⟨42,0x24904dadd58,0x1510014000312,[.raw 7 0x4073020408102040810206a 24 0x70b0201af2d152b152a01af25461f4617018c1646123211,.raw 7 0x405102040810204081aa040 28 0x180b0201963101962f4b2d122a0c2602f7253c205a181e161e141915,.raw 6 0xbd4bd752f5d75d4b2cb 8 0x152f2a0c04152e02,.diag 31]⟩,⟨62,0xa09a93535c,0x5401301010021,[.raw 6 0x350ffa57fc1fc1ffffc1 27 0x5311a302824080b08192f01261925642332140c100a0d32030511,.raw 7 0x408100c6881020408102040 8 0x2809160804282402,.diag 60,.diag 10]⟩,⟨1690,0x172c3b6691c,0x115401030021,[.raw 12 0x8367dc7dc7dc7dc8367dc8367dc836836e767dc 26 0x121d020d9a3106cd3006cd2702d21e028a1d02d21a05a410040f,.raw 11 0x7171ae35c84f49e2e35f8bf71e2fc5c6b8d7 40 0x68730192d012c32230a0d0c8e0a0c2d310a2601fa25089a2403f42301dc18120f039a0c03f40712,.raw 7 0x408100c6881020408102040 9 0x28090cf20804282402,.diag 1680]⟩,⟨61460,0x3a0bab6720,0x1700160151432,[.raw 12 0x2dbb6eb6eb6eb6e2dbb6e2dbb6e2db2dbb6eb6e 39 0x55df2f1eef2b0ddc2a55df22019aab1f119318019aab1601bcd11211931011930e051503b71d02,.raw 15 0x19d5dd8dbb192bf611a3a3bbb18614ddd2aae274752bf6ec6 64 0x569ae2310180c68d3012949c2e03dc802c6da42943c4dd2701df902005dcf21e0eddda1a1eb2a8191fd5b81440f09c1001aa1949a42d03ad1d01a81b05bc0e08,.raw 17 0x100008000400032bb06a288000400020001000080007c05200010000 46 0x2abd8240209982c09982b0192e42a01e6f2262ba6ca251da28c235bf01b5bf0165bf01105ed9c0e36f8e8091917,.raw 17 0xb346803151759f28cf94698cd5175981e556ca3bd52bffb1e3d45d6 71 0x3b22b28ca260588862504b3a42228bc1870d41205bc800c0183a00b05110190f63103ada63001caac2f03962c0bbe2b0ed42904be9c270bbe2602e8f82428bc1d0190b00d0517,.diag 28280,.diag 17780]⟩]
def pts : List (ProductTerm t35.length) := [(0x2615a444453c,3,12),(0xab024ea1ee,3,42),(0x3b9299b8c9ac,7,12),(0x12c31b6a8c4,7,14),(0x8c9e3a4a9a,7,42),(0xe854baefdf,7,43),(0xe2afa0ac48,7,45),(0x2e886a72fee0,9,49),(0x2687acefca54,11,35),(0x1dd2ba0fad84,11,37),(0x292695256432,11,45),(0x3fef9f718e36,11,47),(0x411c66e074,12,23),(0x1f90ac016c86,12,37),(0x31be99794a6,12,43),(0x7001ca4e1ce,13,37),(0xcc7da8c16,13,43),(0x36b22e2f7e,14,43),(0x3583f82d1f2,14,49),(0x65d7cb912cc,23,34),(0x32e77355978,24,34),(0x122b5e5c0e40,24,35),(0xa840f43c04,24,37),(0x1e0a8d960a8,24,45),(0x94c10655f30,27,35),(0x13e8f414b2,27,38),(0x6f11bfaab0,29,35),(0x1857e30652,29,38),(0x33dab066a9e,29,46),(0xa89a2f215bc,29,47),(0x141c5693802,31,45),(0xe5e8942112,32,48),(0x2d74903e5558,34,45),(0xebd375b3ea4,34,49),(0xbfd81a5550c,35,48),(0xbdc8cb48a6,36,37),(0x3f992d8dda,36,38),(0x6161d50d596,36,45),(0x1f1e2c47c48,36,46),(0x639713f41a6,37,45),(0x5c416cdeef,38,48),(0x7f39310ece,42,48),(0x1f638906e98b,45,46),(0xf728c96c310,45,48),(0xb630d5cb824,3,45),(0x4062719a600,7,34),(0x410ce9490ac,9,36),(0x152903f958,14,23),(0x1574e711550,24,47),(0x45c3f2ad60a,34,48),(0x746ef5427,43,49),(0xb3acd6bb21,45,45),(0x39b1d7159b0,3,34),(0x146e6918ec,7,22),(0x1870193c51,11,43),(0x212ab6d760,18,45),(0x5af2e950,18,46),(0x4fc471c7d0,18,49),(0x1615601ac30,28,36),(0x2595efe6a,8,45),(0xe9626e1bc,9,47),(0x59ee39b5a,12,48),(0xb429747e,16,45),(0xbc8e4a188,18,23),(0x13c748a064,18,36),(0x2f75a23c36,18,37),(0x9e92ca5,18,43),(0xa815d610,22,23),(0x36a2ec09,23,43),(0x1b59596588,23,45),(0x14b8a6dc,24,42),(0x37b05a86,24,43),(0x48887d0c,31,34),(0x18397ad0f4,34,36),(0x528fa105a4,35,36),(0x462a79a64,42,49),(0xfb506762e,43,45),(0xef4bf49b,43,48),(0x91fe90e2b,48,49)]
def sqs : List (SquareTerm 13) := [(0x1b24db1ce92,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0xb05dfac108,![2,-1,-2,2,0,-1,2,0,-1,-3,3,4,0]),(0x1e3888c6e06,![0,0,3,1,-3,-2,0,3,2,-2,4,-3,-1]),(0x623954966a,![14,2,-6,-13,4,-16,14,-1,-5,-5,6,6,-10]),(0x856fa6a14,![8,-2,-14,-3,2,8,8,4,-14,13,-6,-4,16]),(0xf7291dad0,![2,4,11,-6,-1,-16,2,10,-12,0,4,-9,1]),(0x46036fa56,![9,4,-7,2,-4,-6,9,10,-16,8,12,-12,10]),(0x541c165362,![4,5,-3,-8,0,-4,4,-4,-2,2,1,4,-7]),(0x132ca12e,![112,159,-29,-124,-225,-57,112,73,-113,256,239,-132,-113]),(0xcc0be1a62c,![1,0,-3,-1,3,1,1,0,-6,5,-4,-3,8]),(0x160f058,![208,-62,-255,14,217,-136,208,-256,-7,60,-6,132,-179]),(0x357a68f8b2,![4,-6,-3,5,-2,1,4,8,-5,7,6,-6,6]),(0x1c521c20,![131,30,63,-256,117,-254,131,23,-155,74,-144,-139,-39]),(0x1ab76b36,![2,-113,-226,64,250,165,2,-256,-11,221,-269,6,115]),(0x12f7e8bb6,![15,-26,4,-14,12,-20,15,26,-5,33,4,-64,27]),(0x291eaa8d44,![5,7,-9,-3,-5,4,5,-3,-5,8,3,1,1]),(0x2e36e4546c,![1,-4,-4,4,4,2,1,-3,1,1,-2,1,1]),(0x147885a3f4,![7,-2,-2,-7,12,-16,7,0,-12,-5,0,10,-1])]
def scale : ℕ := 1
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t35 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N35

namespace W22Vega13.C12.N36
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t36
local instance : NeZero t36.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x48727b4,0x101102111000,[.raw 2 0x375f57f 8 0x12e02012f020c04]⟩,⟨2,0x6311c00,0x1101001010021,[.raw 2 0x177ddfd 8 0x130020c04012702]⟩,⟨2,0x59b58a4,0x101001010021,[.raw 2 0x377ddfd 8 0x130020127020c04]⟩,⟨500,0x3b5dc10,0x7101601514032,[.raw 10 0x2126b9fe849ae989ae849ae6ba6298ba2 28 0x322d10120419311930052b052a32250a1f14171e1604120a100a0e16,.raw 6 0x30c30c08c30208230c30 36 0x7e83001dc2e09c42d322c01fa250c1e641d04cc1903f4140c1204cc100c0d0b19080e02,.diag 220,.raw 9 0xbe4df091918af26fac9baf57abc9b 40 0x8e53005bc2e212b492a05260da4241eee2303901803c21207b60c14155027322478230714640a0a,.raw 10 0x22a6b62a5634c8a9ad8a9d58aa2a8a9ad 19 0x111d191b111819120801fa24081d0818191408,.diag 240]⟩,⟨1650,0x1c8f66c,0x115401030021,[.raw 12 0x84f7c37c37f57c384f7c384f7c381d84fe677c3 33 0x192d121d0402ac3002932d0f2c4b251e1e0c1d0196190196141e120196101e0d16,.raw 11 0x6ea2084108274edd441375776e39ba869104 42 0x5f330012c32230a0d0be60a0a012b0b2601fa2507f224039a23121901ca18120f039a0c039a07320316,.raw 7 0x408100c6881020408102040 9 0x28090cca0804282402,.diag 1640]⟩,⟨1290,0x73da084,0x7116051040321,[.raw 12 0x869797797869797869797869797797869d73797 38 0x692d021494300b912d01812c05852502821e02821d0a8a190a8a140282120a8a1002820d0b17,.raw 11 0x41c3109b99b692810622e0692d25a98ce188 56 0x1fa3101fa3001fa2f7d2e06b92d392c202a7d250ac623501c01b41207980e0519022c172b048d25089a2403b82006d21801e614640c0511,.raw 9 0x15cae1dab95c3b572b95cae1d8ed5c 34 0x452c018a2b02be2903832638f025028c2105b21e028c1a05b21405b20d0f152e1202,.diag 670,.diag 650,.diag 420]⟩,⟨2,0x76cf800,0x1210110101100,[.raw 2 0x1dd775f 8 0x131020c04013002]⟩,⟨20,0x28ba130,0x510014000312,[.raw 6 0x2279e89e7a27a279e8b6 25 0x231023230322d042b042a32256424141728161412140e1915,.raw 5 0x174a6e94dd374f6f7 25 0x7310232307d2f072c052b322802261e1103c20c01fa091913,.raw 5 0x6d1b5a36b5ad18c6 8 0xa2f140c040a2e02,.raw 5 0x1bce4f9c9f27ce4e7 10 0x1310a30040931140c04]⟩,⟨6300,0x25d9f10,0x7610510403112,[.raw 12 0x683b6f3ae683d093aed09683d0981d214700d09 44 0x18ce3110cd2d01fc2b01fc2a18ce2506d21713d81604971209ec0e051304f63001cd2d09ec2452170191120a,.diag 2280,.raw 13 0xbb15d8aec6d2f5ed5d8d2678e74998f8b52ce17499 42 0x772c682913f62464b22311e81004b00d050d442b01a02a36bf284e2616d42313f622039a20039a180511,.raw 12 0xa02a024fde8aa024fda02a02a02a024fd4fda02 23 0x1d922402811d02811b0281180281140a02811209880904,.raw 13 0x1d70d963d5a154f567ab42a9ead0aa7ab3d5a1550aa 17 0xe8d310ce3300401aa301c9a0c15820b06,.diag 680]⟩,⟨1750,0x634d248,0x1807106511432,[.raw 9 0x1405050280e6a02830ca0a050280b4 24 0x7e2b382a04f61f03d61604f612460e050d462304161c1406,.raw 7 0x1dc78cee33b8cee3c674ee3 35 0x238030152c1fdc250cd81e0cae1d0e80190eaa142a130e80102a0d3de60c0f17232d02,.raw 12 0x8a686081ad387c08608607667c076686081a860 43 0xeec310eec2f4a2c432b102604f12510822409e223462005b2111dd80c0517121d20180e12400e08b8090a,.raw 12 0x8507b07b08507b07b0850e868507b07b0850850 44 0x50310204bc2b05cb2a04bc2901dfb82876c727078bb6232cd8202cd81821c21550f81356d2100dd60c019119,.raw 11 0xdb1dfc44778efe23c94778ef1dfc4788f11 16 0x6912e0cb60c01a00606069b2f0a2e04,.diag 260,.raw 12 0x6a7ea982d7d382d82d7d382d7d382d82d7d37d3 16 0x2d3003860c0401c3310196300ad00b06]⟩]
def pts : List (ProductTerm t36.length) := [(0x4a0ff218,3,34),(0x5bf0a6d,3,49),(0x382da31f,11,37),(0x3c7a2dbc,11,45),(0x385d7384,12,12),(0x15008c14,12,24),(0x4b4e453f,12,37),(0x34fdb47,12,43),(0xfa4dd34,13,37),(0x16e64d,13,42),(0x11e220,13,43),(0x2ec3e0a,14,25),(0x8b93e05,14,35),(0x409023,14,43),(0x14144750,14,47),(0x13f4a83,17,45),(0xc776295,18,35),(0x7fa80c0,18,46),(0x67acfc1,20,46),(0x7c9489,20,49),(0x764465e,23,34),(0x2d97c3,23,42),(0x5a05c8,23,43),(0x3b44b026,24,35),(0x5884348,24,37),(0x1f8158,29,38),(0x29fceeb,29,46),(0x1c0d9e40,29,47),(0x55d797b,29,48),(0x656af28,32,36),(0xd144bac,32,48),(0x7571531,32,49),(0x16129204,35,49),(0x1a2f8ef5,36,37),(0x103fdd21,36,45),(0x92a61d7a,36,49),(0x199ab80c,37,49),(0x73e938,43,45),(0xd5db2b,43,48),(0x1a592580,45,46),(0x5c87dc3a,45,48),(0x16d6a3ec,47,48),(0x2e36f651,47,49),(0x70a99c8,3,16),(0x143da8,10,18),(0x123096,10,24),(0x5bb2a8c,12,16),(0x23ed4b,12,36),(0x48b09e,12,49),(0x9a6a4,13,18),(0x5ad5e,14,38),(0xbeb25,14,41),(0x12cc42c,16,18),(0x2455c,18,29),(0x18077e6,18,45),(0x38f70,20,36),(0xa945da,22,23),(0x31e09,24,44),(0x36967df,24,45),(0x3a39541,29,45),(0x1a54cdf,34,45),(0x34b47dbc,35,36),(0x205f4306,35,48),(0x4db155,36,36),(0x802c12,36,47),(0xcf1bc,38,45),(0x22c50f0,44,48),(0x4184e5,44,49),(0xa885a18,45,49),(0x4f808,48,48),(0x2867476,3,12),(0x8fd404,3,18),(0x55696,3,20),(0x15bb574,3,36),(0x4b1b77,6,49),(0x164d10,7,12),(0x8bdcec,8,45),(86572,9,38),(0x14542e,10,14),(0x93840,10,36),(0x33a6f8,10,48),(0x13cdb6,11,12),(0xf2b4cb,11,35),(0x198ef7a,11,36),(0xc411fa,12,13),(0x41a95f4,12,14),(0x4ef2dc2,12,15),(0x3e132,12,17),(0xdfdd80,12,18),(0x47a85a,12,22),(0x4d46e,12,26),(0x61568e,12,34),(0xc9faf,12,38),(49402,12,44),(0xb7595,12,48),(35810,13,14),(0x1cfe9,14,36),(0x3110cc5,15,45),(0x9b8f79,16,16),(9631,16,35),(0x133e8bf,16,36),(0x37241b,16,37),(0xb67e44,16,45),(16377,18,18),(0xc26150,18,20),(0x4302e,18,23),(95836,18,24),(0x52660,18,25),(0x7332e,18,32),(0x89c676,18,34),(0x2c9f7,18,36),(0xff8d9,18,37),(0x6cc30,18,38),(34522,18,41),(0x4a51e2,19,45),(78604,20,23),(19669,20,38),(0x748e4,22,24),(0x63b85d,22,36),(0x880c0a,24,32),(32254,24,42),(0x58480d,24,47),(0x3b7390,27,35),(0x10790c,27,45),(0x4789e3f,27,47),(0x4d16986,28,36),(0xbe944a,30,36),(0x49df6,30,45),(0x44f98,31,34),(0x3429889,31,35),(0x74140,31,36),(0x5ba3f,31,45),(0x1d01c8f,34,36),(0x2eeda,36,39),(0x613c87,36,44),(0x17a7235,36,46),(0x26627f,36,48),(0x18b91f,37,45),(0x40173f,39,49),(0xefc171,40,49),(0x62f85,41,45),(75260,42,45),(0x27d43d,42,48),(0x5e2f9c,44,45),(0x217965,45,45),(0x626b4d,46,49)]
def sqs : List (SquareTerm 13) := [(0x39cfe2e1,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0x1d5c252,![2,0,-3,1,-2,2,2,0,1,4,2,-2,0]),(0x541cc47,![2,-1,-2,2,0,-1,2,0,-1,-3,3,4,0]),(0x1202c26,![0,0,3,1,-3,-2,0,3,2,-2,4,-3,-1]),(0x5d2bea,![0,0,1,-6,3,-5,0,1,-6,-4,2,8,0]),(0x28f28,![52,40,-46,-64,7,-5,52,-36,-2,21,-56,-10,-14]),(0x34bd90,![2,-14,2,-10,14,-13,2,16,-8,-2,4,-9,1]),(0x67166e,![1,-2,-6,4,-5,8,1,8,-4,1,6,0,3]),(11145,![86,-170,-256,38,249,112,86,-163,-11,246,-212,1,8]),(0x65cf9eac,![0,0,0,0,0,0,0,0,0,0,0,0,1]),(0x10b7899,![1,0,-1,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t36 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N36

namespace W22Vega13.C12.N37
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t37
local instance : NeZero t37.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x46a4d54a8cb9fa04,0x101102111000,[.raw 2 0x375f57f 8 0x12e02012f020c04]⟩,⟨30,0x5bf33c85871cd23c,0x1510014000312,[.raw 6 0x206e082082082082083e 21 0x50b02192d032b032a19250a1f0a1714160a120a11,.raw 6 0x202e082082082083e820 23 0x150b024b301e2f062c032b4b280326120e3c0c3c090a13,.raw 5 0x1f87ff0fffff8421 8 0xf2f1e0c040f2e02,.diag 26]⟩,⟨168,0x20f98a0c9411d540,0x1105104111302,[.raw 4 0x11f11ff111fff 22 0x382b152a01d21f461b02981602de124610190f072f02,.raw 8 0x808080f8808080808080808080 34 0x7843007842f242c242b0c2602ac2509b02404d82302e811780e0e880b1917780902,.raw 8 0x3333cd3333cdcd333333cdcdcd 11 0x4d2e019a0c0e06064d2f02,.diag 48]⟩,⟨24,0x536c5abc78f7cf40,0x1101103111002,[.raw 2 0x175f57f 19 0x82b032a1e1f0a1b281632120a10190f012f02,.raw 5 0x52eca5deca52ef7b 10 0xb2e160c0206060b2f02]⟩,⟨152,0x43a2059db12990c0,0x5101401310021,[.raw 9 0xf0804020100804020100804033100 26 0x100c02142e082c14272822081f481d48194010080d02e8030515,.raw 7 0x790fe43f9f21fc87f3e4387 35 0x2cc42e4c2c01e42a0185292cc42559882307b61d05f81c0dae1942e60b01af15393002,.raw 6 0x33373373ccdccdcf334d 18 0x5f3101be24261f4c1d26182612050d133002,.diag 16]⟩,⟨16,0x22d88e84b1ea5500,0x1010310201100,[.raw 5 0x9ba6e94df374a6f7 23 0x73002642e042a0129642501c8231e1d1e1901960b1911,.raw 5 0xf8be3f7c5f17be31 19 0x1300205310a24021f041d021802122808050f]⟩,⟨1600,0x265e7f75ed7a000,0x116541030211,[.raw 11 0x2cb3521cee6ce75966a673fe99cfacdba9a9 48 0x3813001e62f02ac2d0c2c062a02ac235c1201a80e03cc0b1206872e4d2c1f2b172604bf2508fe2303cc1d08a4180511,.raw 11 0x6ed6bf255afcd192ad7e68b5f9a325591b5f 55 0x497c62e14a22c1fee2b02c9d8270fe126018581251bc020359a1d1bc01b1bc01a359a19359a0f01e6940d01aa1b01b9300c12049c0c06,.diag 1000,.raw 10 0x368761d876368761d8da1d8da1d8121d8 20 0x1c831039024501f01a01d50180a01c830501204,.diag 540]⟩,⟨4280,0x2615f9f3ca473080,0x5101401310021,[.raw 12 0x8e27208e28e286f8e272086f6add608e28e2720 34 0x732e03c22d5a2c732505fe1d07b21906ac10059e0b08ae0302135a14170e09f10306,.raw 12 0xa0b281d492816e6ecf281f42281a51ecfd49281 54 0x48d3040a12e072c02c22b02c92a02de2462ea2302de2206d21d4619461312c2120a19068230172c04e22706eb234e194e1001980d0e,.raw 13 0x10ab701c8c5883907855b80e156e76855c2ae462e03 26 0x3f924711d01d61b01bf1801d6120a0ce324651d171801d61408,.diag 1220]⟩,⟨5520,0x286dc149b1888e00,0x110541000312,[.raw 14 0x20f06f21f6083c1f607d81f6083c20f07d81f607d834f0 32 0x501f07980b0411fc2d02942b02942a11fc2504881f0798170eb0160798120511,.raw 13 0x172746614d2f4956068994d2e4f934c5bf86d210534 63 0x4f13069d52f4edb2d01e82c02c72a3cf82301fa120c980e018bba0b0a130eba30018a2c282b622619e42523f82203d11d13b0180cfc1123f80c33c8090517,.diag 4360,.raw 12 0xab18a48a4a34e0854d8a4ab18a4ab154d4d08a4 30 0x3ea310df42401c41f02ad1d501b0294180c03ea3001ab1d501402941208]⟩,⟨20,0x102a684444376b50,0x5110410301120,[.raw 6 0x1c71c99c72672649cc26 33 0x2100a03040a31052e0d2c0621021e01861d041a01841904150213040d0a044419,.raw 5 0xb5aeb05d755aad75 17 0x1930012c01291923320b050b0528052304,.raw 5 0x147bdfe7be8f7bdef 19 0x11f011d011806053105300a24021d0212020b,.diag 15]⟩,⟨79560,0x1c2af58f19c85200,0x1610510401132,[.raw 14 0x20008002000186b9e68002000800200080020008002000 38 0x181bf2f24a12b0aae2a0282fe22019bb21f33e61b01cf98160282fe1233e60e051333e62402,.raw 18 0x1e45479151e45484cbdfaa779152132f7ea9e298252745e454c6c72132f 43 0x12df1008f70e02e1d6030601df9f3001df9f2e46de2c1a8b2901df9f250497e41d0497e41902dcae100a11,.raw 17 0x8f2e7d6123cba9e774b3f479753cef5f477e2a94d8a3cb91e5d4f3b 53 0x8b3e4302b842c12e32a09f12910b7f42302d1f21002cbbe0d0a0f01d7942e06e12b04ed2a01d794285cb62401c8e4235cb622020f,.raw 16 0x711ab8fa711ad2e0bb98711ab8fa711a73b8711a711a711ab8fa 30 0x2ce88241bda1d1bda181ce0140801861d1ce01b0186181ce0122ec8090a,.diag 33620]⟩,⟨2980,0x1fa71c68a4fe8950,0x6510410301120,[.raw 13 0xd986cc3662738d986cc4e71b3139c415366327939c 32 0x2b4100aee030406bd2c22291a962804f12731d81d31d81901fa130cb60d1911,.raw 12 0x571571535841a4e535ad5df0aa3aa3535535ad5 39 0x1962f482c3d2a0e29482619fd231c902205d01004c40d0513012a05b228059424069b230c120a,.raw 12 0xa4a7617619f5dec761761a4a793761761761761 32 0x4e22401951f018b1d018b180805e93105e930028e2402be1d141802aa12020d,.diag 2920,.diag 2175]⟩,⟨3550,0xa4e17b53cb72328,0x117651040312,[.raw 13 0x10097fd3fea012ffa7fd3fea0130097fd3fe9ff5dd8 26 0x31f020def2d06d42b03f12a20eb1f05c61a21a41621a412130f,.raw 13 0xf5349d9aee9151d37a9a4ee91570a8e9dd7dd8e93b 52 0x3493301b932f55ad2d02a42c01982a4b253a9a231e200aee1220de0e36a60b0a170cc02e01ce2c402b1b932305b71d16cf18050d,.raw 12 0xe776c09406c09409406c09406c09409406c06c0 50 0x69cbe2e1fee2c32dc2b03d7be2701f2c52035f91d35f91a019ffb1803dec70d018f9509039cf20701821702c0300ab70c04,.diag 2060,.raw 12 0x91c91c91c656be265691c91c91cbe265639091c 26 0x5c63105c624018e1f029c1d018e180a02e33002e32d018e1206,.diag 1350]⟩,⟨397560,0xd088755157e9080,0x6101501410032,[.raw 20 0x7ffe47ffe48002a7ffe47ffe48002a7ffe47ffe47ffe47ffe48002a8002ae10dc 49 0xe120214d0862b0af5d62a04ed982168abc41f02b6cc1c04ed981a02b6cc1768abc41668a4b61202b6cc0f02b6cc0d4117,.raw 18 0x25d8e6e78a5d8e8fd363598976399ba18d66173abfb04a5d8e976399ba1 48 0x27fb2e01a3d62d20de2c27fb250295ee1d02d7aa190299df1001f7b60b03b0b6031241bc140c8d100ffe0e06ecfa0308,.raw 19 0x4a5f04452982d717cb8b0326c533a9035728eca40d5936bf8a67705ae240d5 64 0x2ff3872e01e4f52b01f59f2a69d528239ccc2447fbaa2306b0b42279821d0c8eda120a1306d8ff301fee2c0687ad270ce0f223189a190193d81402a6b20d020f,.raw 19 0x481276365527da0df717cfda9024ec6caa4093b43209024f2049e4fb431b2a 31 0x7f9b1d019ba61b018ba818019ba612080c90fc241c8b1d0ffe18019ba61408,.diag 99315]⟩,⟨8520,0xa93f44b25e4edc0,0x110651004312,[.raw 15 0x41687308fc420b43f107e20fc420b441687e20fc41f886058 32 0x781f0b8c0b041bde2d03aa2b03aa2a1bde2506b41f0b8c171698160b8c120511,.raw 14 0x2cbd4d64dcdb2f66c3771cdcdb2f6cbdb2f7767587cdcd 64 0x4ae72f4ff12d01c42c02992a3280230a800e5e920b050f309f3006b32c01b42b0399265cfc2513c42301a6b422059e1d658c1834ca1101b9f80c0280a0090f19,.diag 600,.diag 6560,.raw 13 0x127f93fc9fe4ffad1516c9fe4ff27f93fa8b545b27f 26 0x8a93110d22403aa1f03aa1d03aa180a08a93003aa1d03aa1206]⟩,⟨320,0x59dcd912a07b8000,0x1650410301120,[.raw 6 0x10a5ab9a42e438690bae 41 0x1e2f1b2c132914240a23441d501910140a1362100a0c0ac60306190f2e0f25061d0219020e040d020d,.raw 9 0x74c61d318743a633698c3a1d3198c 26 0x18c300203902e102a042903902506a023781d781904d80b0511,.raw 10 0x1fc81a0681b327f2067f1fc7c9fc81a06 23 0xa2402180a0306053105300a24041d021b0212028e080e,.diag 300,.diag 5]⟩,⟨176,0xbdab095818e97e00,0x1004310121100,[.raw 8 0x28d8d89b5a28d828d82828d8d8 46 0xb2602932504d82404a62301f21804a60c04a6070a0f0bf52d3d2c0126192518ce2308fe1d0a0e04ec0d32033213,.raw 8 0x808080b2fe8080808080808080 18 0x32240201be242c1d2c1b2c182c142c12050d,.diag 11]⟩]
def pts : List (ProductTerm t37.length) := [(0x1509d6dd8dd4241154,3,35),(0x2a1de8f1b94e6c82,3,38),(0x1d0c01fa6680e82e,3,43),(0xb240b79260f400c34,7,48),(0x2ab74a4f56b25620,9,25),(0x18271c0da6b5aeb2c,11,36),(0x76bf27a928816cd7b,11,37),(0x42cd847e9f5ff5057,11,46),(0xa756928fac62b4c88,11,47),(0x1b003270b5169a2a2,11,48),(0x1f1e784ad6226fa18,13,37),(0x3be4f4092f38e85a,13,48),(0x9746f7e3660d4b50,14,36),(0x288d25f55ef00c54,16,37),(0x931d4b502038bce9,16,46),(0x12578e79688e713e1,18,37),(0x1394e440c007b93ff,18,46),(0x5ac75f7921296bbe4,24,35),(0x72d84ccbca0c38ea,24,37),(0x3cc8b265d1f4c86,24,44),(0x49ad77d6a5147c0,24,46),(0x1e27f404ccdf1b15,24,47),(0x237c8847c2bf07674,24,48),(0x6194d29209c53ac2,27,46),(0x256191c1e06261388,29,35),(0x12fef9e92154f3073,29,46),(0xc9e753ea89d39696,31,37),(0x374efbea329d381,31,46),(0x267eb75bb866e6a10,35,36),(0x425112e50c03f6906,35,49),(0x2900c1f58dcd9e232,36,37),(0x14fe5c9e862fca30,36,44),(0x1e95b0a92f1201d6a,36,46),(0x3e81ce754f5ad1f03,37,49),(0xae56d439877bf8,44,49),(0x267ce59a96f125864,46,49),(0x3ef6c6626a13e56b,47,49),(0x48599e4bae0b4be2,3,37),(0x35758cfc9bee3c,9,36),(0x456015b9dcbb26,6,24),(0x579a4d078e79390,7,18),(0x2bbdc152dbfb21f5f,7,37),(0xfdde0ec83c34370,14,37),(0x3679bc5ab1dc15e,16,47),(0x2a8ff3a0819c,24,38),(0xf08a84309434110,34,36),(0x1357408def6dc4,3,44),(0x2a9e4bd30f6a585,3,46),(0x76f7cf48bcea54,8,37),(0x45dd300e35d9e472,8,46),(0x88fb906b3f41634,9,46),(0x2255b7bcc5eaf54,11,23),(0x41f2d0a217e8d50,11,25),(0xd6324cd086552a,12,24),(0x125cad31f775a4,12,34),(0x104a5801b324b35f2,12,37),(0x809412f1a1e,16,38),(0x4085bfa35d132,20,44),(0x2222d6bbf4b0d9c,20,46),(0xb00a6edf873648,23,34),(0x3b4f7d0e8e920d2d,23,37),(0x264feea6a6e248,27,37),(0x2a4b462584f54,34,45),(0x3e0be9e45e7b1d,37,48),(0x2950126fb49b,38,49),(0x548ffe8fcc2c3,44,48),(0x91018e7036da0db,45,46),(0xa8dbe6cf63a48,46,48)]
def sqs : List (SquareTerm 13) := [(0x1bcbd1e552cf8294,![1,0,-1,0,0,-1,1,-1,2,-2,2,2,-4]),(0x25172463399476c,![3,5,-4,-3,-2,-1,3,-1,-3,3,3,0,-1]),(0x1fd8b3e6b86de70,![7,7,-8,-16,0,-3,7,-6,2,7,1,1,-12]),(0x7eb20cc0c94c0,![1,49,-23,-48,-10,17,1,-24,-11,64,-19,-12,14]),(0x5ef1242dc22a62a,![6,4,-4,-2,-3,-2,6,-1,-2,-5,2,8,-3]),(0x39c0c7d13e47a0,![14,-39,-54,64,57,29,14,-59,5,32,-53,38,-11]),(0x2b729ca7d60d6e8,![5,0,-11,-15,3,3,5,9,-9,16,0,-12,5]),(0x35b2330a4f540,![36,-39,-88,59,28,46,36,-23,-21,-3,-5,64,8]),(0x3e0e964f17124,![55,192,-35,-256,-94,-28,55,13,-48,89,12,-24,-3]),(0x4733aa2973d5fe,![11,-10,-12,-18,13,9,11,24,-45,0,-32,27,64]),(0x3b75df88d5d0202,![3,-1,-1,-3,-1,1,3,4,-2,0,-3,0,2]),(0x33c45e9c0536ae,![22,-14,-30,47,14,-1,22,-22,-4,-41,4,64,-14]),(0xa5186f22c013a,![91,100,21,-256,-75,-147,91,56,-34,22,120,-47,-125]),(0xcbf56f3c9cf02b2,![8,1,-5,-7,1,0,8,4,-8,7,-9,-1,6]),(0x1991e798e3619d10,![4,-2,-11,4,3,5,4,-8,3,0,0,8,-5]),(0x8186b0a21fbf2a,![6,4,1,-16,-4,-7,6,-1,7,-4,4,1,-14]),(0x4ee4e53142e37e2,![2,7,-4,-9,-4,6,2,3,-11,1,-7,11,16]),(0x5127da93daa2,![256,-94,-323,3,113,-85,256,197,-216,74,172,-35,-128]),(0x3358752a52f582,![7,-19,-45,39,29,30,7,-52,21,-15,-23,64,-14]),(0x280cfa11c3553792,![2,2,-2,-3,0,-1,2,5,-8,4,0,-1,6]),(0xf4fb6b3e3df5b4,![5,-3,-3,-3,2,2,5,-1,0,-2,-9,8,0]),(0x187c7dbeeea0d6,![36,-20,-13,-20,6,-49,36,39,-9,-46,60,8,-64]),(0xa46ea66a4e24,![82,284,-228,-130,-88,33,82,-256,40,212,118,30,-134]),(0xdb462939eff4,![153,48,-247,-214,-116,15,153,161,26,113,342,-171,-256]),(0x1fc2d590b8852e,![28,-10,-3,-49,7,4,28,64,-51,29,-62,-14,44])]
def scale : ℕ := 1
def width : ℕ := 87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t37 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N37

namespace W22Vega13.C12.N38
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t38
local instance : NeZero t38.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨176,0x3d6af0900,0x1004310121100,[.raw 8 0x28d8d89b5a28d828d82828d8d8 54 0x2afc3104a62f792c632a10822409ba191dde1801dc1209ba1001dc0f50156b9d3108da2c049b2903f42324dc1d2c921c2cf60d03c20f,.raw 8 0x808080b2fe8080808080808080 8 0x32240232097e0804,.diag 11]⟩,⟨176,0x5a95a3600,0x114301020011,[.raw 8 0xd8282865a6d828d8d8d8d82828 54 0x6b9d3108da2c049b2903f42324dc1d2c921c2cf60d03c20f2afc3104a62f792c632a10822409ba191dde1801dc1209ba1001dc0f5015,.raw 7 0x40810077281020408102040 8 0x32097e0804322402,.diag 165]⟩,⟨2,0xc3a16674,0x101102111000,[.raw 2 0x375f57f 8 0x12e02012f020c04]⟩,⟨4200,0x4dbd63dc0,0x6510410301120,[.raw 13 0xe136c1360a77ad826c14cb1c273bd162360bbd532c 31 0x1d1f02a21015be030604a62c01e7291d260baa2218f61d18f6190baa0c0a0f,.raw 13 0xea5752ac0e722f90581d36f26d41da0eac0d6074db 37 0x12952f7e2c0e2a7e297e26099723319c2209ec1005115f2f05bc28018c240a992301e0120a,.raw 13 0x10eb816bd1e1cdb227a3c0b61d705a875bd1de8f02d 30 0x696244b1d541b4b182e140a0a9e2401871d7e1b01871801a41401d2120c,.diag 3040,.diag 2705]⟩,⟨6,0x394fe684c,0x1401103111002,[.raw 2 0x2eaaaaa 21 0x192d032b032a19250a1f0a1714160a123211010b02,.raw 3 0x13c9fc93ff 8 0x32e060c04032f02,.diag 5]⟩,⟨100430,0x2592ef7c4,0x6510410301120,[.raw 17 0x104e63ca515682573856a4827353d1a0bd54f463ba1417abbbdd4f46 68 0x468e1d0ea21455cc10340d029da8030a17d7b9310b92c82e05c2932c07912b06fbcd2547aa1f01a8ea1d03f3a61b018ed41a30bdc6190581fa1704bad012049a900d501b,.raw 18 0x18affc90b5e09fa43a619a75356e5345b52966f4776bfd4c577827e5345 73 0x2a7c6303dd22f21d12e04cb2c21d1253a86233af4190e1be9aa3146c4db2e08c92c5fb52b01cfb12a32ec9a2342c482220cdae61d6a821907ba921609d0e81317ae0e64e8d80b321b,.raw 18 0x1e99888672059a81e8b53dc7a662219c7a662059a7a661e9988166a219c 31 0x3c8a240b9a180b9a14060598ba244ebb1d4ebb1b3887183887144ebb12020d,.diag 1300,.diag 84650]⟩,⟨6,0x332aeed28,0x1401130111200,[.raw 3 0x15c9dc93ff 34 0x19311930022c32220a1d1a180a120a11320c640b32091e1719317d2f012c012a3209,.diag 1,.diag 5]⟩,⟨220,0x3ef49bdb0,0x110431000211,[.raw 9 0x1583e2ceb1587c9f2b158ac63d667c 36 0x1af3102f72f072c072a371205ee0b050d19313230032c3223141d2c180912320c320912,.diag 150,.raw 7 0x56ac7eb563f5ab56ac7cfd6 14 0x6e240b1d0b1b0b180b140a0b1202]⟩,⟨13940,0x41e03ff30,0x6151401310021,[.raw 9 0x190c86405190c80a32028c86432028 36 0x5b92c1b9d250af21e36ba1d36ba190af2140af213338a100af20d0290a2030615481002,.raw 14 0x29064d8b2fc3cd0dcca4194cad14161ed142906cbf14ca 51 0x19e812e06852b08ca2a39e82465c8230e882213f618050f1df13109fb3001aa2e662c11a22302d42207fc1909981406f01012,.raw 15 0x42a86cbf0ff195c692c9be4d97e154350b855137ca1fe365f 25 0x5b91d771b01bb1805b9120836ba2404c21b03fe1805b91408,.raw 12 0xbb2275bb2bb2bb2bb2275bb2275bb2bb2bb2275 40 0x1b8e23101b8e23003d92c03d92b03d92903d92601b8e22349f41d24fa0e0b9f880a141503d91402,.diag 2890]⟩]
def pts : List (ProductTerm t38.length) := [(0x413426efb,3,24),(0x2b3b085a23,3,34),(0x2c453b7aa6,3,35),(0x40d8b2de3c,3,48),(0xfc49069a,7,48),(0xabbc9fd68,9,25),(0x118581574a,9,35),(0x62cbd7deac,11,36),(0x3571f0946,12,34),(0x50b688a27,13,37),(0x65ec38b70,14,25),(0x163c249c0,16,16),(0x3e330706,16,31),(0x9e75bccd2,16,36),(0x434e9cffd,16,37),(0x8a0c5a2b,16,44),(0xbee2c6b,16,46),(0xeaf02d4ac,16,49),(0x2a90c5d2,18,25),(0xf7352f0a8,18,35),(0x4fdf48a37,18,37),(0xc483b5056,18,46),(0x9ba79bcdb,18,49),(0x5d89af806,20,46),(0x63df0d4ec,23,34),(0x42f1f2fd9,24,24),(0x1ae05d84ff,24,35),(0x24a4a3545,24,37),(0x3db561f1e,24,46),(0x5fe65a81,27,44),(0x2854272fb,27,49),(0x9a96f1621,29,34),(0x83e0f280,29,42),(0x12685db23,29,44),(0x5db36aefc,29,46),(0x6fa47c5f6,29,48),(0x1a30000410,29,49),(0x300b3da5,31,42),(0x40ef9d861,31,48),(0x12f74b6412,31,49),(0x14738ec74c,34,36),(0x4c472f1f00,36,46),(0xec88ea68f,3,46),(0x43e6134be,7,14),(0x2fbde1665b,8,49),(0x4499696b7,11,24),(0x272a7112e,11,44),(0x4b23d7a078,11,49),(0x1218932fc2,12,37),(0x1c8603ca80,12,46),(0x107e9d,13,43),(0xaef0e57,13,49),(0x5b419a92,16,20),(0x140815fa,16,29),(0x584e5171,18,18),(0x3a1c607b3,18,24),(0x445d252,18,44),(0x1164b323d,20,34),(0x2d5a58db1,23,37),(0x56b7cb1cb,23,49),(0x95ca90c,24,25),(0x24ec7ab27,24,34),(0x401f0b54,27,42),(0x179bb9181,31,34),(0x140af1f,31,44),(0x1e7c1a024,31,46),(0x1782762e9,36,42),(0x452dc03,36,44),(0x1470621a19,36,49),(0x8a89825,3,38),(0x5f514f,3,44),(0x2e2c4a6,3,49),(0x188b9404,7,16),(0x1a3ca838,7,20),(0xb4f01ea5a,7,37),(0x5e3ff53,7,43),(0x1667e49a4e,7,49),(0x4dca8afc4,8,34),(0x18ed06,8,44),(0x2636468492,8,46),(0xc11bccd8,9,24),(0x5d5c8c1b,9,34),(0x19112c7a,9,44),(0x19b79936b,9,49),(0x10ce38c,11,12),(0x16961d04,11,14),(0x3a6150,11,23),(0x67029dd96,11,37),(0x9795969,11,38),(0x250b1f68,11,43),(0x58f76b9e,11,45),(0x9879dfe0,11,47),(0x516806a4a,11,48),(0x31133739,12,24),(0x2ea7d5e,12,25),(0x15c34e2,14,24),(0x156c04f8,14,34),(0xf4b1e7b9,14,37),(0x5c4bda,14,44),(0x778d95a,14,46),(0x3fb451f,16,24),(0x142b195cf,16,39),(0x2d10332b5,16,48),(0xada2d8e9,18,34),(0xbc7f94,18,43),(0xcc634a3,20,20),(0xee2a0be,20,35),(0x57a7fea,20,37),(0x657a845,20,39),(0x7671258,20,44),(0x557b8c88,20,49),(0x44db2d6c,22,24),(0x505724,23,43),(0x2099fb8,24,44),(0x124c4619a,24,49),(0x7f3352,27,30),(0x218fdc,27,31),(0x5aca4360,27,36),(0x23f51ee,27,46),(0x3b3ef464,27,47),(0x3100acd2e,29,36),(0x30b2828,30,31),(0x1e0631776,36,36)]
def sqs : List (SquareTerm 13) := [(0x3283c20974,![0,0,0,0,0,0,0,0,1,0,0,0,-1]),(0x178dfa4ac,![1,0,-1,-1,0,0,1,0,0,0,0,0,0]),(0x1d7cdfdf8d,![1,0,0,0,-1,0,1,0,0,0,0,0,0]),(0x34ed8a0daa,![0,1,-1,-1,0,0,0,0,0,0,1,0,0]),(0x33d7f223c,![0,1,0,0,-1,0,0,0,0,0,1,0,0]),(0x19aa21b6,![3,-1,-7,-1,3,2,3,6,-8,-1,-1,-4,8]),(0x9cf33da5,![1,5,-4,-6,-2,0,1,3,2,6,5,-6,-8]),(0x5b09f114e,![2,1,-4,0,2,-1,2,-4,-3,4,1,2,0]),(0x67b9633,![0,1,-1,0,0,0,0,0,0,0,1,0,0])]
def scale : ℕ := 1
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t38 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N38

namespace W22Vega13.C12.N21
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t21
local instance : NeZero t21.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨16,0x1f7fbb4,0x5114031020011,[.raw 5 0x13421389a318c6108 39 0x126372501b4230820041e4c1d041c04160411120e4a0d46032819012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨2750,0x267dd4f,0x1000410131120,[.raw 9 0x3aa6d34754d1d534754da6d369b4d 43 0x1c82f02de2e672c4b256e1f07981d08f4196e16018c141e1208a410018c0d1ebc03041b02932d0b2c0205,.raw 12 0x367d12d12b37542367d12367d12254254d12d12 46 0x162604a62509972406b92302ca1806b90c06b9070e03db2d132c05267d250fd02306a01d320e02de0d01fa030213,.raw 12 0x800800800aeefd0800800800800800800800800 11 0x5ee240205ee090fd00804]⟩,⟨10,0xd713d5,0x110401031002,[.raw 5 0x117be2f8be2f7c639 29 0x12d0202de300e2c2e2b232a01a01f321a018c1702ac1602ac1203db13,.raw 4 0xb55b5b5bf5bb5 34 0x32d0202c52f342c1a2b152902c5272a2601fa2301a01a018219641801b40d02c517,.raw 5 0x117be398be2f7c62f 23 0x12d02192f012c012a64240a1d0a1b0a180a170a141913]⟩,⟨295200,0x4578a24,0x8701601510432,[.raw 20 0x833277b43d80c217f3df7b43d84bc37ccd97f3df7b43d7b43d84bc384bc3c8d41 59 0x18ce2f3fa42e3fd12d0628b73004e5992b02f0942a09f8d42503ec982315c9f01f03fd88171882881612c2f81202a88210038aba0e089b960c1419,.raw 18 0x1eee87bba26f085e5f26f089bc21797c9bc21797cd175a6f089bc21797c 38 0x19d02c01cd801d01cd801933a012019e841033a00d04d3b2030e018090272efc1003adce0306,.raw 13 0x3b21d90ec87643b21d90ec8765c4ee27713b89dc4e 42 0x8b5bc2c08b5bc2b04f5942a098ff226049c80212a8bac1f049c801a2a8bac162a8bac11251318ce2502,.raw 18 0x13261369f75e654c9866efbc7b0d3261dda9d3261b1b7f0627c189cda7d 67 0x7b2d72f05f5cf2e04f62c44962b55812a0beb9e242696dc237fa21903deea127fa2110186d80e02fa9006051902c42c03ecb12703c22601afe42323941902af860a0c,.raw 18 0x2735054c2273504b00bba9e9cd4153089cd4153089cd4273509cd415308 25 0x3f2c22473a81d73a81b73a81873a8120a058ece2473a81404,.diag 0x47c34,.diag 0x2851e]⟩,⟨2970,0x268843c,0x7605100141302,[.raw 9 0xf065763b1b27832994ca6532bb0ca 51 0x1cbc230019e9a2d04af2b0ce72a028e2601d2f82507b62462862351b4172bd61640e212539a0c321901e81d028e14260d0507,.raw 12 0x9b879c964ef6668a4c8d05fa5fa5faa72964a72 64 0x1e8a3001872c04f02a07ee2601c0e32502868e24018de62309882011e811191301d12b1aaf28132603db2505e41b09881801be1510aa142ffc0e01b4bc091915,.raw 13 0x100080040022aceaa8004002001b9a8004002001000 31 0x2d6240201ab26148525288a230ad81d05ac1a05ac1808820d02f2c6041411,.diag 58,.raw 12 0x199e67b9146f46fb91d3346f46f46fb91b91b91 20 0x1d13008e22f05d60c0609fc3002eb2e11c40606,.diag 2700]⟩,⟨2,0x7a90a0d,0x1110010000112,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨7790,0x1e58a3f,0x7600100541302,[.raw 11 0x47bc2b8563dae18f7854a3e15c2a51e3de15 48 0x48893048892d02f12b07d82a108228588b252084242084230ce81816b6171cea161cea120a1901cd2d01a40d06b40306,.raw 14 0x25ed5e0e453c7c185097b6453914d7835e0e92197b6453 61 0x408830292a02f126488925788f24039a20039a1216b611051101a42c01cd2a08812801a426208425039a1d10821863a615039a1410820e03c0b8091417,.raw 14 0x20008002000800280280020005ffbe6e80020008002000 31 0x1082230228852d01cd2c308624039a2109ce1d1cea18139c0d01dd82040611,.raw 14 0x17d65f5a82a75c523ba0aa82ad9117d65f5a82aa0aa82a 37 0x10aa2f0b9b240409d330132a06d72806d72702932414e42302d62002d61903ee1505f80614,.raw 14 0x1f5bf7260a57d6df5b82960a57d6df5b7d6e0a582960a5 14 0x1a52f0201a5303aa40b02ca0606,.diag 4510]⟩,⟨8330,0x160a106,0x110100431120,[.raw 13 0x17a82421212f50484bd45ea2f517a82421212f517a8 32 0x1f53003ea2f05df2d622c621e05ae1d01c41405ae10620e1ae6031407d41902,.raw 13 0x17cf9a8cd466a2587bbfcd44b0f7e3a08a866eff77f 69 0x65c82e0185d42c0189dc2b01a0bd2965c82702982605c9a42211d2e020049fae1d0282861a018ed4190ec286186a8c0d02c51b022604c92505c20d08fe0c08ae0713f8030c,.raw 14 0x20ce5f997e695325b0847a54ccc5a0ba5c9a11e847a11e 65 0x4a13004d32f099c2d1cae23041e01ee1401e6105c03103ca32e08a62c16e22a028bd9280e882701fbd22451b42302b88e2271c62001c4c21952fc1812be142d19]⟩,⟨3540,0x20fbb01,0x6150100431200,[.raw 13 0x11ca5f22f923951ca5f2472a3951ca8e566e225512a 38 0x5f3301b260411b12d01ac2c01bb2a109b2824c3250a9421118e18118e15118e1120b60c0a15,.raw 13 0x17d7853c29f12aac1bc8c6ad583895560a6f649724b 52 0x1af303b2c132a0bc32812f9251ebc241ebc220fbc2001d2180513412f022c5025201d201902a8182e171a14059e0d1e093c0716,.raw 13 0xc8b645cdd5916c8b9bacdd74bec8b645cdd66eb375 37 0x6f52f020bc3303b2b3b2a0bc3280bc3271786242e8c2304ce2004ce1e04ce19099c150517,.diag 1770,.diag 190]⟩,⟨33150,0x123945b,0x7610510400132,[.raw 15 0x3dc47b88db69d073a0e6db4e83a2984882ccc906620cc44cc 57 0x3bfb3059d32d1b9b2b15b22a03db2546a81f0bf01b23ee1752b61617e01454861217e00e081903db2f0adf2507b6240eec2301a4123be2030c,.raw 16 0x825d825d825d825d825d825d825d825d825d825d779ff91d825d 13 0x372c02372915be0301edc00106,.raw 15 0x22d945b28b66f4ede9d45b37a76f4edb4b7ad28b6516cfc7f 36 0x3a92f01992c01992903a92701992606d2240184e82316ca101001992b01aa2a3be22806,.raw 14 0xc5f5e05781c59f1675e07167991664599157815e07167 30 0x19f32f019bb2240aae1d05f41b0aae180aae140aae0e0e19f32804ba1b04,.raw 16 0x9b3ae6446bb0945094506bb094509450945094506bb06bb06bb0 18 0x2fc53006f52e0428d02e5f8a0c01a3f40b06,.diag 22060]⟩,⟨2650,0x8c395f,0x1761015040321,[.raw 13 0xfd881e40f1fb103c7ec3f61fb0fd881e40f3464fd8 39 0x14190204922c02892102891e29b41d02891a26901902891402891329b41002890d01cf84031517,.raw 11 0x44a895128ae4e0894bb2a22ec895ce2bb12a 54 0x6a02d029a2b029c2a07b62803c1264b992501d21f0fe41b02c0180bd21605e41511b611099c0e101b0f2c092603902401fa2346100a,.raw 12 0x2e379379356dbdf2e3a1dbdfe37c759eb1b7603 40 0x2c53002932f0b2c01c82504a6246e190182186e1403b80d640c14092b02c5284b2502ca205a180a,.diag 2300,.diag 1350,.raw 12 0x7ced147ce8328327ce3508328328327ce7ce7ce 20 0x3230640c0a940b09e2060804f13004f12f322e06]⟩,⟨692750,0x1577a23,0xa110987654132,[.raw 18 0x2d87c2ed18bb46b61f0bb46b61f2d87cb61f2d87c2ed18bb46b61f2d87c 42 0xcd7d1301592872d15d32b0181f22a0cd7d12503b0fc1801d8be170589ba160589ba12021301d8be1902,.raw 20 0xb91b1796f1796f19747b796f1b91b1796f1b91b1796f19b427559e5dcebd796f1 46 0x3ddc52d3fd62c01d8be1d06019f973002beae2f3fd61e01e59c1d04fcdc197fac1403bdda103fd60e11b4c20312,.diag 0x46596,.raw 17 0x51af28d7946bca35e51af28d7946bca35fae51d728eb9475ca3ae51 24 0x6c9f296c9f260e989b2501d8be2101d8be1a0a02dcd12502,.raw 20 0x5af0f5af0f5af0f861af816fa5af0f861af8ac64cc745861af5af0f5af0fcc745 54 0x89cc52e1bd02c45dd2a1bd0291bd02608c188242c99e82301cb9a1e03a5821404a8c01007f8820c02172d832b05b2d0280195b52306,.diag 0x5c238,.diag 0x2fd55,.raw 20 0x8e0c77640476404b48b2f8e278e0c7764048e0c776404764048446e8446e76404 53 0x5f9c32d0cc12c139fd62402070bf3862f23f42c3cf62a2295ea2407a28f1d07a28f1b07a28f1804e19c1707a28f1402c0f3120415,.diag 0x2fd55]⟩,⟨2,0x25634a9,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12f020604013002]⟩,⟨104500,0x1ac97ef,0x8701601540032,[.raw 18 0x1fa887ea21fa887ea2208347ea21fa88820d20834820d1fa887ea2392bc 36 0x5bc0e0201e6bc2d01cc922b6a8c2a0283e22707c8e01f5c981a07c8e01608b0d4121311,.raw 17 0x142047ed44a28101513e1cb67e2ae8304f0aba0a46d4a282d9f8aba0 42 0x2afc2f08cc2c4dac1d32801911980e08cc0d02ed9e030e2afc2755f8242afc231bac193c941040ba030c,.raw 18 0x207f381fce07f381fce07f381fce07f381fcfa02781fcde3d178f4607f3 40 0x1b92c020190c42f0bc82b0190c42705e42639e82015d71c4fbf1715d70f0189a70d3ec4f1040b15,.raw 16 0x904911c8d4a59049a9ad904911c8bf295624f8c7f8c7b46b11c8 63 0x59ae63010e62f0a81eb2e1f942b3b962a0eba2906c7261483d62424b6f22301c2ba194efe17028480120a1901a52644ae2515be230eba2041871440ba0a0c,.raw 16 0xa3564affa356497efd2ea3564affa3564affa356a356a3564aff 28 0x1e4c22428e91d28e91b28e91805be1428e9120c01b3d82423ab1404,.raw 18 0x1d6fcdbcc2290475bf1d6fc8a412290475bf1d6fc75bf229048a4122904 16 0x52842f02528430058cac0b01a4880606,.diag 32000]⟩]
def pts : List (ProductTerm t21.length) := [(0x18c39c5,3,29),(0x6f52eb,3,35),(0x26b4823,3,40),(0x134ca4f1,6,29),(0xffa39e3,6,47),(0x5d5690e9,12,37),(0x32f8a031,12,46),(0x4195719,13,37),(0x2752a3b,14,35),(0x402eca1,14,37),(0x401e6,14,44),(0xa9678,20,38),(0x156fe5e,20,46),(0x8162c4c,24,35),(0x23081b9,25,37),(0x4dbd8cd,29,35),(0x20b2985,29,36),(0x7505cc1,29,46),(0x43434c,30,44),(0x1c0d24,31,32),(0xab75f,31,44),(0x1fde65f,32,47),(0x37709e,35,44),(0x283ff778,35,47),(0x2e6e1043,36,37),(0x2b81a64,36,38),(0x165c6faa,37,47),(0x25d97,38,38),(0x14d49a,38,44),(0x2c04ab,38,48),(0x6c07e2c,40,47),(97984,42,44),(0x3c4931f,44,48),(0x379c10c4,45,46),(0x5bfd7ec6,45,48),(0xc9e4a6,3,10),(0x3b98353,3,32),(0x2c1215,3,43),(0xab1e316,6,48),(0x208f7f,7,38),(0x929884b,10,46),(0x13229f7,12,25),(0xf9dd5,16,44),(0x1d8a68,18,44),(0x3bb8519,20,35),(0x4af1ae0,23,35),(0x2656c8,23,44),(0x52eaaab,24,36),(0x142486,24,38),(0xbbd05a,29,37),(0xcd2450,29,45),(0x2faa340,30,37),(0x14e929,30,38),(0xd415c,36,43),(0x705ba72,36,46),(0x65300d3,36,48),(0x7c4274,37,46),(0x59c93,38,42),(0x3a7032,44,47)]
def sqs : List (SquareTerm 13) := [(0xc49fda,![2,-2,1,-1,2,-1,1,1,-3,0,-4,1,1]),(1407,![23,-37,81,85,-42,6,-134,256,-70,-184,76,-70,-88]),(5821,![37,53,-256,-177,75,126,182,-203,144,164,-124,-27,-88]),(16109,![61,-5,-47,20,-11,12,-14,33,-63,64,0,-34,47]),(4481,![253,133,-77,-252,-256,-65,146,253,97,-182,207,-66,-130]),(0xa62f3,![15,7,-10,-1,0,-10,15,-13,-12,3,3,16,14]),(4121,![51,-108,175,-54,-34,-55,135,-81,-24,-82,-180,68,256]),(0xa1cd20,![1,4,-4,0,2,0,3,-3,1,1,-2,-2,1]),(0x63e61,![13,5,1,-15,-6,-11,15,0,-5,-9,8,12,-16]),(0x2dbfaa,![9,-6,-4,-2,3,-2,6,16,-11,6,2,-12,6]),(0x1193fe,![6,-1,1,-8,1,-2,-4,-6,-12,4,-10,16,8]),(6294,![205,48,-248,-78,104,82,131,29,9,23,-188,-256,184]),(0x1ea528,![8,8,-12,-7,1,-5,9,-3,-7,7,13,4,-16]),(8525,![69,-198,-197,106,219,-70,4,-161,256,-180,-8,190,-50]),(0x163d01,![12,-4,-1,-9,2,2,2,-4,-6,0,-16,3,6]),(7217,![56,175,-171,-106,25,-49,38,-256,91,-4,74,183,-149]),(0x269ef,![7,-4,7,-2,0,-16,10,2,-16,-1,14,7,2]),(11476,![89,-255,-256,104,74,61,85,67,95,23,99,64,39])]
def scale : ℕ := 0x4e84ebb948f8c09b38be975da04d100
def width : ℕ := 172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t21 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N21

namespace W22Vega13.C12.N39
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t39
local instance : NeZero t39.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x165f36b,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2750,0xf756c7,0x1706500411302,[.raw 8 0xabadadab3fabad3dad3f3dabad 34 0x1a32d422b2c2a01a5256e236e2202e01f2c18161702e01602e0120217012d160d04,.raw 11 0x1718578decfd05c738dcef96f3bba9f1ce37 58 0x33962f362c372b07ca2a0aa72601f7892548a22472ec230a200188dc0c19150293270b26058f2508ae1b6c1702881505ee0a01dc0705f8060513,.raw 13 0xe1870c47a1c30e188f447a31ace1870c47a23d11e8 48 0x3e82f0241ec2b3eaf2a45c4280bd1d327018b882419b9b62302a9f72002e8c11e02a9f71902e8c115028e8f1203c217,.raw 12 0x6ed6ed913a15e839139136ed6ed6ed913913913 28 0x2932f06a8240402932d0b2c0b2a02a4246e1d6e1b6e186e176e1412,.diag 872,.diag 2050]⟩,⟨2250,0x5e0435,0x5110100431120,[.raw 10 0x2ae3ecfbab801abaaeea2ae3ecfbabaae 31 0x7d2f192c01fa24321f01c81d71193214019610320d07e8031401fa23571904,.raw 12 0x9f54a04a09f52debb79f5833bb74a04a0bb7bb7 53 0xdbd3116a22f319c2d02912c01872b0291261afa2207842005941d01f01b03c21808f41401d20f0a1b01e1250291195a0d03c20708,.raw 11 0x400801002e16bc80170b4540080100200400 51 0x3c22408fe2303c2220606bc2c04d22a02a92903dd260cca2101be20179a1e37c61c06b41a07d41837c617179a14179a134f1b,.diag 450]⟩,⟨10,0x43f44d,0x110401031002,[.raw 5 0x117be2f8be2f7c639 23 0x12d02022b022a192532220a1f0a170a160a120a0e1913,.raw 4 0xb55b5b5bf5bb5 34 0x32d0202c52f342c1a2b102902c5272f2601fa2201a01a01b419321801b40d02c517,.raw 5 0x117be398be2f7c62f 23 0x12d02192f012c012a64240a1d0a1b0a180a170a141913]⟩,⟨48,0x69beb5,0x6115041030211,[.raw 6 0x228200be820820820820 24 0x102a182604d8250390230a1b460e05ee09190f1e24020c04,.raw 6 0x29208a5aa48e38e38208 30 0x11e32d5b2c7e2902ac23039a2105940d01c80d03264b2501962342180a09,.diag 15,.diag 45,.diag 13]⟩,⟨405650,0x1b07b28,0x6501401310021,[.raw 18 0x1d4329ebfb21ca1dc12ce64c87291dd0b39907704c872b21cac87291dd0 46 0x1a6e62f21ae2c02ac9e1d02ac9e195dec1021ae0d02cdcc0c0ab6b0031001a6e62701a6e62342dc1f018bd61008,.raw 18 0x3be838ad3c50638ad323b2db0a0e2b4efe38e2b4c78eb1e3addc6094c6 66 0x5faa73009b6d22f02f4d42e60c42b6ce12a02982612eda4243de1ee2301b1de1903ffaa1202cdcc1102e8b20e051905e2a927038f2602c2d42342dc1d019bee070a,.raw 18 0x229db39cce3179637ff2633a295ce733a295d8dffb6116d8459fd9d3521 59 0x1b2903002caa32f0198932d01852b0c962a4a9c2508e0da2479dc1d01a4e21b5696183cee1726cc0e1860be274df72502b7dc2423c6185dc2140a,.diag 0x4d364,.diag 0x4de54]⟩,⟨300,0x122a3a8,0x1500410131120,[.raw 5 0x5ce5f92e4b9795f9 40 0x1d730372f028e2e412c01d7256c1f049c1d04f4196c16161405b4106c0d0f9e03161b052d021d04,.raw 9 0x75c1e367abb3ae34eb8d359d72f8d 54 0x192f012b0b2601fa2504a62403c22301b41803c20c03f407051302de2d102c01264b2507e82303901d0a0e01be0d640a640632030a17,.raw 9 0x10080402b5d2804020100804020100 9 0x5a24025a0901d20804,.diag 10]⟩,⟨36900,0x724e43,0x8170100651432,[.raw 13 0x11586fe37f22b06c28ac45631251586fe37f22b1158 48 0x32cb312b862f75932d16a32b10882a5dd12569fa1f149e1b09b4181c86177b96160382146cfc12071b0eba2301ac1904,.raw 13 0x18023ff1ffb0058023ff600b005802c011ff8ffc7fe 30 0x39a2c20842206b41f19d01d19d01919d01006b40d018090031010823002,.raw 16 0x9982810e9982998299829982a13491d053285328e34c7f1a7f1a 62 0x18ba3118ba2e01e12646ad250fb2220a0ca2c12d02b3eb2c0181a42b02e9f62a02d48a260491922101cea01f0985ac1708bec81601cea0110295840e5a17,.raw 17 0x11c996cc3b661e7baeb8498e4cc138d5c5784317bb4b58ae6e033701 49 0x562c562b05fd2a05fa2602ccb62403b1cc2201869220050f219f3053ae25088c1d04861911ca182c960d1a820942be0710,.raw 16 0x675f675f98a1675f675f98a198a1f783675f675f98a198a198a1 46 0x31a12f023a922b38f72a189c280af7832730b82416cef6230297e72002adcd1e0297e71902adcd15028e8f121e17,.diag 18030,.diag 8510]⟩,⟨2,0x6ec0a5,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xe2d0df,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013102]⟩]
def pts : List (ProductTerm t39.length) := [(0x50e608,3,43),(0x2d64eda,7,35),(0xb84421a,7,48),(0x22e92dcc,9,35),(0x1179d379,11,37),(0x17b6830,13,37),(0xda9adb,13,40),(0x850b9,13,43),(0x191a240,16,37),(0x60b38,20,35),(0xc45c2,20,38),(0x7c4802,23,48),(0x2fbe145,24,35),(0x112ecd,24,44),(0x638bfb,24,48),(0x904396,25,37),(0x9df123,25,40),(0x272ce01,25,48),(0x39953,27,44),(0xd293c,29,29),(0x1275850,29,35),(0x1779401,29,45),(0x31498,34,38),(0x15a2eb,35,43),(0x359b8f,35,45),(0x57f8163,35,47),(0xecd15c4,35,49),(0xb31f7e,36,36),(0x12452d1,36,37),(0x4c59eef,36,46),(0x1c4ecb,37,38),(0x8349495,37,48),(47295,38,42),(36192,38,44),(0x2aa5bb,38,49),(0x3027a5,43,47),(0x2ad3bf,43,48),(0x1f140,44,44),(0x227ec4,44,45),(0x69b4165,45,46),(0x3b24cac,46,48),(0x10ae505,3,36),(0x2b889d,6,37),(0x11f6a5,7,22),(0x281a91a,7,37),(0x452a749,10,46),(0x68bfb,13,28),(0x724957,13,34),(63408,13,42),(0x158ffb,13,47),(0x2424b1,14,14),(0x603af,14,43),(0x473f2,14,44),(0x418ee,20,44),(75413,22,25),(15182,22,38),(0x3784a1,24,30),(0x556bf1,24,39),(0x43744,27,38),(0x1d6d8f,27,48),(29213,29,32),(89586,31,38),(86452,31,44),(0x36960f,32,49),(0x2eece4c,36,39),(0x24e8065,36,47),(0x558c09,36,48),(0x6bb9240,37,49),(0x21732,43,46),(0x2c51f5,44,47),(0x3788ade,45,47)]
def sqs : List (SquareTerm 13) := [(0xa19774c,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0xf4919,![4,-2,-6,-11,4,-3,16,-2,-3,10,-7,1,-2]),(0x2218e8,![16,10,-5,-4,-3,-8,0,-2,-5,-8,11,4,-8]),(0xbe97bb,![4,0,0,0,2,-1,-3,3,-4,-1,-3,-3,4]),(333,![29,-181,256,53,-101,-70,78,77,-49,-129,-33,85,97]),(0x1ab72,![10,11,-3,-16,-2,-10,13,-10,-15,10,-14,11,15]),(0x783eea,![0,1,0,-1,0,0,1,-2,1,-2,1,4,-4]),(0x1313e8,![4,12,-16,-6,3,3,4,-10,0,11,-5,-3,-1]),(63026,![27,-8,2,-16,10,-29,2,-13,-26,-3,-10,64,1]),(40966,![16,-9,-10,-1,4,2,3,11,-2,-6,0,-7,4])]
def scale : ℕ := 0xeb25e489eff6098100
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t39 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N39

namespace W22Vega13.C12.N40
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t40
local instance : NeZero t40.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨208,0x12c833d,0x5114031020011,[.raw 8 0xb8181825e8a718e8e8e8e81818 42 0x42664250390230d1f018f1d041b170e690d01870305130d2602c5250a9424058a23029e1801aa0c0a0d,.diag 65,.diag 195,.diag 48]⟩,⟨18400,0xb968b4,0x110100431120,[.raw 12 0x5a63353355a63355a65a65a698e71dd5dfce98e 42 0xeb03101982c03a42502f01f0bc01d0ac31902f01602f01211a01005e00d1ce00316202c03f4257d1906,.raw 15 0x69d6509ea13f4eb2467d3ad435a16369d648ce68fe35750d6 49 0x1fa2f0185fe2d06a02c142b01fa2703a92602f7250198ac2201961d02ac1801960f02170c93190a80180488170fd00d08,.raw 15 0x3c747118e231e3a3c7478e955d31c2388c7118f1d2aba518c 54 0x3f42d01802607e82339e8220826a43134ac2d01c02c03ac2a1ac8252da82462b8230bf01e19d0190bf01604b01307c01206a010031b]⟩,⟨36432,0x9ac991,0x8170106541302,[.raw 12 0x800800fe8800800800800800800800800800800 38 0x56fc2b2fb82a01c5d425038ba82203dab01f4f8817038ba81603dab0124f880e19130fe80a02,.raw 15 0x5bb434ad19472d53265cb551945e2d9a5634ad96ab2d56a1e 74 0x3f2862f08f42c0190fe2a01ddf72629cdcb2507e48c2404f2fa201ac9fa0b32111ff62c308f2b33d72a04cb8e2501c79c1b48f21948f21803e1961702c5c61504aa881404f2fa0e3217,.raw 17 0x1023a7ee33f71a0474fdc6811d3f71a04758c167ee3408ea0474fdc6 46 0x4ba2d0202c8a9e4310e9b8a2c0d91842b0899d0290899d026479be4215280a01a0183aaa80f0183aaa80d068713,.raw 16 0x60bc60bc9f449f4448ad9f449f44c89360bc60bc9f449f449f44 63 0x3ec42f7d88244cf923061ca999316cf22c01fdf32b1bbf2a1ca999276cf22601cfa28a2308c0f41e08c0f41c1d82921b08c0f41908c0f4161d82921501fa1b,.diag 9165,.diag 7141,.diag 18558]⟩,⟨2750,0x246786d,0x1706500411302,[.raw 8 0xabadadab3fabad3dad3f3dabad 34 0x1a32d422b2c2a01a5256e236e2202e01f2c18161702e01602e0120217012d160d04,.raw 11 0x1718578decfd05c738dcef96f3bba9f1ce37 77 0x33962f362c372b07ca2a0aa72601f7892548a22472ec230a200188dc0c191502aa86310dd12c15952b0ca7270edc2601e3b61f0aee1d04c4bc1b0c981936e21601d8c81547dc14338c0d03a91b,.raw 13 0xe1870c47a1c30e188f447a31ace1870c47a23d11e8 37 0x3e82f026ef33109e32b05a22a01dde62308a62035b01e08a61908a6162d8a152cae102315,.raw 12 0x6ed6ed913a15e839139136ed6ed6ed913913913 28 0x2932f06a8240402932d0b2c0b2a02a4246e1d6e1b6e186e176e1412,.diag 872,.diag 2050]⟩,⟨499550,0x1270590,0x6501401310021,[.raw 18 0x18c3a91973007e148fac80cc01f90c60b20309b7cd55d349bcd26f10c60 57 0x1ba912f259d2c02fafe1d02fafe1901b2f8101da60e16ca0d02f4a20c0ccc8e031201ba9127499f2570f2232d941f1da61e7dcc1017b8030e,.raw 19 0x1ef254c013805a53004d5813c02d2980271cedab4ffb210b670f6ce1ea441b 65 0xff99b300ff99b2f0bc4e12e149e2c0192a72b018f832a1ff2b62453ad922303c3c81207fb9c0e05153c2c03b32b07a1b02704c22602d2d6232d941d01e1e4070e,.raw 18 0x25fd230fa2cdc85f82baf90b3720c3e8b3720dfd6ba6dae9b6ba6d8dfd6 53 0x3edf9300489f02f1bf72d12d22b029e2a0bbff02416ac1d02eaac1b16ac180b96172bfe0e166dfb271bf72503c3c82401a4e21408,.diag 0x66562,.diag 0x5f47e]⟩,⟨16,0x1a47190,0x1540310121100,[.raw 5 0x8bddd24611842318 37 0x126192532231418020f320c32070a0f01af2d072c022901962401c8235a1d0a19280d3211,.raw 5 0x10843568421084210 8 0xa24020a09060804,.diag 1,.diag 1]⟩,⟨2,0x2dd997c,0x1101211000,[.raw 2 0x3f5dd7f 30 0x13102122b082a03902332220520051e05190515051201b410640e03c217]⟩,⟨24,0x12c15ce,0x1110310200111,[.raw 4 0x111ff1ffff111 33 0x1cb2b01942a39e82304881e0488160488130be61004880f04a60e05d513073102,.raw 4 0x333dd3dddd333 19 0x142f012b5024081b081402100a0e050f053102]⟩,⟨37570,0x223f204,0x7601501410032,[.raw 17 0xf8ee7c7741c49f1dcf8ee838941c49f1dcf8ee7c7741c4a0e2599d4 49 0xe922f0202f2da2d02a4ea2b019aee2a02f2da2502f2da230cc28e1f0194a4170aae96160293f8150999f2124a920e4b17,.raw 14 0x23ce8f3a3ce22796a48f3889ec3e16c2c7cb1f2c7c96c2 45 0x7d310d95300d952f02d12c0ac41f1adc1d1adc1905a214109e10320e05a20d4efe03180e92251aaa230af01006,.raw 15 0x198835cd9b313276474cd989eb33e327accd9962a2c541988 60 0x1ee8b3106eb3002b4e52f02ea2c0cd02b08e32a04dbf42407fb92231ca41201a2840e05150ce33101af2d40bf27072604d823460d16e80a19c60710,.raw 15 0x4c6b3e875ed5762f55baf6a7d0ebda9f43af6b5ed6bda9f43 30 0x38b93138b92f02a12b018ff42412881b1b8c0e0c0ba5273ba62412881406,.diag 37500,.diag 26290]⟩,⟨36850,0x23fb9a4,0xa980765141302,[.raw 11 0x6948dd1bb4a022d29a512469404408b4a694 37 0x8cc2d03c32b029e2a06b92504a62304a62212f41f02ca1812f41612f412146e1901dc0d04,.raw 16 0x888b888b888bcb0f8cab888b888b64f760ab671da09f9a2d9a2d 68 0x1a52c01a52b0cbf2a1bc02604b78e250599942404938c2323880e051106bfb93106bfb92f01a1912d1ae82b1cb02a04d9fa2502ccca1b40ba1802ccca1405b0ae0e1915,.raw 16 0x54c854c8ab3854c854c8ab38ab3854c8e4ba54c8ab38ab38ab38 46 0x56b82f02059ec12d01abbc2c02a1a62b1ca09b2701abbc26029aa21f028c9a19029aa2150ba6be0d2e83b4063215,.diag 4514,.diag 4514,.raw 16 0x800080008000a58eea6480008000800080008000800080008000 12 0x4b8e24024b8e0901d4e40804,.diag 5064,.diag 27192,.diag 26642]⟩]
def pts : List (ProductTerm t40.length) := [(0x2e8ca1c,3,43),(0x18acc038,7,12),(0x23d4a9ab,7,36),(0x2118eb,7,43),(0x12a5840,7,45),(0x226a09c2,11,45),(0x2a9b629,12,25),(0x162138a,12,43),(0x1bad5b3,13,35),(0x8082e21,14,35),(0x873f43f,14,37),(0x7cafcb3,14,47),(0x227845,18,43),(0x7e60750,20,35),(0xf61d4,22,44),(0x7e1d4d,23,35),(0x206a21,23,43),(0xebf0edc,24,35),(0x62d6b0f,24,36),(0x4e6af6,25,37),(0x108f23,25,43),(0x322c3ae,29,35),(0xabb2e18,34,36),(0x160dc0b4,35,37),(0xb9d631,35,43),(0x16cba512,35,47),(0x1fd2c64a,36,37),(0x798677,36,38),(0x1d6e87bc,36,47),(0xa579a75,36,49),(0x5aaf22,37,38),(0x4e9644,37,41),(0x22e6f9,37,42),(0x2a1ace,37,43),(0x7a9177,37,44),(0x244e863,37,46),(0x13147d20,37,47),(0x5c0fece,37,49),(0xa071d9,38,49),(0x1448b8,43,47),(0xcd1ed5,44,45),(0x20afd3e,45,46),(0x1eabe87,49,49),(0x134d527,3,36),(0xda33ab,6,49),(0x4412c08,9,35),(0x2900ba,12,24),(0x2378631,12,34),(0x3ab8f9,12,44),(0x1bdb3db,12,47),(0xd10fd,14,43),(0x118acf,16,43),(0xa3701,22,35),(0x21fd01,23,49),(0x14eebb,25,25),(0x60676c,25,48),(0x4e2407,26,35),(0x32de0ab,27,35),(0x45dac7a,31,36),(0x1796ea,34,44),(0x318761,36,45),(71473,43,44)]
def sqs : List (SquareTerm 13) := [(0xdb71e9b,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x2d071d6,![0,1,-1,0,0,0,0,0,0,0,0,0,0]),(0xe556e0,![1,-1,-1,-3,1,-1,4,-1,-1,3,-2,0,0]),(0x2846e,![17,-9,-23,-46,15,-14,64,-9,-13,41,-28,5,-7]),(0xa2bcfc,![4,3,-1,-1,-1,-2,0,-1,-1,-2,3,1,-2]),(89898,![64,42,-18,-15,-13,-30,-2,-8,-19,-31,46,15,-33]),(29403,![57,0,-4,-2,37,-12,-40,47,-64,-9,-47,-45,62]),(580,![47,-154,-21,164,256,-193,2,-120,71,-154,-113,198,-25]),(0x842c48,![1,4,-1,-3,-1,-1,2,-3,1,0,-3,4,-4]),(0xfc070,![3,7,0,-10,-4,9,-2,2,-11,16,-11,-16,4]),(94446,![64,27,16,-48,-23,-33,-26,32,-43,-31,42,25,28]),(742,![117,-256,225,-112,-18,-56,117,108,68,-41,-221,157,-211]),(44892,![16,38,-12,17,-18,-42,26,19,-27,-15,22,64,-4]),(0x40a4877,![2,-1,-4,-2,3,0,2,-3,1,0,1,1,-2]),(11173,![59,-58,35,-2,-17,25,-25,36,-2,-2,-15,-61,64]),(7011,![77,-68,-70,19,6,-18,256,-88,29,29,-29,-68,-8]),(0xc5e7b4,![1,-3,4,-2,0,-2,0,0,1,1,-1,2,-4]),(77904,![64,18,-4,-14,-40,-25,9,10,-19,-19,40,46,9]),(5039,![99,-172,-106,170,256,-66,-87,-35,-82,-82,-21,136,15])]
def scale : ℕ := 0x6779a8a945b47de8710012d8100
def width : ℕ := 156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t40 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N40

namespace W22Vega13.C12.N11
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t11
local instance : NeZero t11.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1c9c5e2fdeb692ccc40,0x1101001210001,[.raw 2 0x177ddfd 8 0x12f020b04012702]⟩,⟨2,0x3e0e78978c8730192a8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12e02012802]⟩,⟨2,0x164741d51b759839114,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12f020127020b04]⟩,⟨2,0x53f40166265b290514,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012f02]⟩,⟨2,0xbae3fdb063c6b2ba0c,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012e02]⟩,⟨650,0x28f1ea13ff756d9059c,0x5000140131120,[.raw 6 0x1db2cb1d76c39d39db2c 32 0xb2c3725101e7a1d01801910140a1206110180100a0d0492030217031d030e04,.raw 10 0x154ce739ce4be5533933748334bece739 39 0x642d042b07264b2503e524018723391801b9031005267d2503f42301c21d2c0e6e0d01fa03020f,.diag 500,.diag 500]⟩,⟨146,0x142585d9f57e4ab8428,0x1540310101120,[.raw 8 0x41b1b1ac6841ba41bf4141ceba 44 0x192e04b02d012c07a22464230a1e08100a0d320c09c4030a15022c232501aa2305206b1d270d2d0664030511,.raw 8 0x768f7b9de1768f768a76767b8f 22 0x2724011804140602d424491d491b3f18211449120a0d,.diag 29,.diag 9]⟩,⟨15010,0x72253c2b12e1f321c,0x7101601514032,[.raw 15 0x3cc479891369e623cc489b4f311e623cc47989136a26d7766 39 0x39e1202048fd92b028ddb2a0bdd290bdd2675a22115898e1f75a21a15898e160cbdb61202d413,.raw 11 0x6780999e33c678cf01333c04ccf19e33c04c 32 0x19e2c0cac240696230b8e1d0b8e1908d210019e0d0cac0b3ddc031202bc1402,.diag 8510,.raw 14 0x224f3a2f0eb940525fc3ace8beecd13d69d70ebc3ace8b 48 0x1fa02f172a37da287fca2458862301b81f06bc1201adf40b031170a72d452b49862745266be82305b21d01c5d40a050f,.raw 15 0x426276291450f396bb68a28ec52131386284c5145228a3b14 26 0x4801d02f61b04801804801225a2090a4da224018a1b04801406,.diag 6500]⟩,⟨208,0x9e15c63791aa628200,0x5114031020011,[.raw 8 0xa7181825e8b318e8e8e8e81818 45 0x92602e3250b8c23342004b81d018e0e03960d01f00c05c60314130d2602c5250a9424058a23029e1878070a0d,.diag 53,.diag 195,.diag 65]⟩,⟨850,0xaf80793f441b1aa4f8,0x6151401030021,[.raw 10 0x30834cec39ea9d24d3dc4bfdc749d74d3 48 0x192f092c142502e823082001ea1d6a0d500c320b02f2030215142e04c92d19271425089a247823101e08190a8a030213,.raw 11 0x3f07e1061f83f0830fc1f87427e10620c3f0 30 0x812020c2c182b01f32901ff26279c2503a621781e03a61a7814780d0f15,.raw 10 0x248652346031092194921a8922488d194 23 0x3c224551d551b4d1815145512020d01c8240418201406,.diag 625,.diag 105]⟩,⟨650,0x6174d2944f3639d6b4,0x1000150141320,[.raw 6 0x1db2cb1d76c39d39db2c 32 0xb2c3725101e7a1d01801910140a1206110180100a0d0492030217031d030e04,.raw 11 0x36a8010020040080100200400801a2a00400 33 0x1960c021e2c182b162a252602c52502ac2301961f3c1c3c1b3c185a165a110419,.raw 10 0x154ce739ce4be5533933748334bece739 39 0x642d042b07264b2503e524018723391801b9031005267d2503f42301c21d2c0e6e0d01fa03020f,.diag 500]⟩,⟨1100,0x7121b52a5c99f41010,0x1000410131120,[.raw 5 0x7b5ad63d8f639ed6 25 0xa2c3225141e611d6419141414126410140d03900314031d02,.raw 11 0x225b7b6f6deabb44b6f512e6244a896dedbd 51 0x21cc2d01ac2b01bb2602f72543982405ee231e0d04d80c04d8074398030a150b2602932506822302f01d2c0e6e0d01dc03020f,.raw 11 0x3be8c718e31f6577d18ddf3be77cefa31c63 20 0x1a524211804038124371d371b1618371437120c]⟩,⟨730,0x20884dec2d28a3b99c,0x7651401310021,[.raw 10 0x31840501bacb6cc4d4d28bbd2b4ad28d4 41 0x22c232503d12401aa2305206b1d2c0d190c2d06640314192e04b02d012c64230a1e081009c403020f,.raw 7 0x64479324bc88e5a3972f223 41 0x1cf42f08e52d01a22b01e32a1c902301bdba221dec2020e81e1aaa190c8e1615a0125a170d14050d04,.raw 11 0x4187b8ffcc26ac830f720c3f5831061ffbdc 20 0x71d071b0218071204ce090a0594240518071406,.diag 585,.diag 685,.diag 25]⟩,⟨2018,0x27b5c25444af7ea5d0,0x8171601543021,[.raw 11 0x70f20640f87813e1e40fcd8d11a3d07a0903 40 0x6e2e2a2c01eb25378a2412a4235e200bae1d05920d01dc0652c003051506862d012c01be230a0e08,.diag 1738,.raw 12 0x7dc7dc8367dc7dc8367dc7dcfbe7dc8368367dc 49 0x12120209932c02cd2b41852702cdd12501e0f82001c6f61d41bc1a0185ba19019fbc1841bc1701c6f60f01fafa0d01b919,.raw 9 0x1883360f1156c419aac6bab55b0666 55 0x592e52f08bc882d15ba2b212a40ba250db29c240bca982302cdd61e03b49a1c5dae164694135dae0f06d2e40b02ca1b011839140a0d06,.raw 12 0x8247ca7f709cfac8247ca8247f78248247f77ca 18 0x91d091b09120eae09080f88240918091406,.diag 1598,.diag 90]⟩,⟨4390,0xc359e82e3fcb88351c,0x8761501430021,[.raw 12 0xe221cf20bda5030edb152fbc0d5fbcf58f58152 50 0x102c019b25169d2407f223192004f71d02900d01b90c3c0b01b90605bc03167d2e19d02d052c3c2705bc23321e38dc03020f,.raw 14 0x1fd87f6203c7f61fd880f1fd87f630fe7f6203c80f1fd8 41 0x14120203db2c4a2b0eba270195d32560fc205b981d1faa1a3bee1941d2181faa175b980f66e00d2519,.raw 9 0x1f804fe3f17bfc026f609bddeff009 39 0xf9e2f7d2e10d72d582b04e22404e223322006f01e06a41c641204f81003ea0b02196314190d04,.raw 14 0x20847cea00743e30108211f3a8211fb78212084801df3a 20 0x291d291b101829121bf2090a1f8c241918291406,.diag 3405,.diag 4265,.diag 285]⟩]
def pts : List (ProductTerm t11.length) := [(0x1285c1094a6102338334,3,7),(0x3394fd2c31c9d261bca4,3,11),(0xd950b314766ec6370e4,3,24),(0xa265d01d219b948fa10,3,34),(0x2c1a846b6fa44c0bcc,3,43),(0x7ee46f042eab3c7969d,3,45),(0x1043d8e8abb64c271ab4,3,46),(0x7869ae22292899a4a04,7,10),(0x6802083ef5ebf88ad6e,7,37),(0x260e250a59448fae2,7,38),(0x1c3e2868efdd58cfd71a,7,47),(0xf40da3b20c1cffb068c,11,32),(0x1f3f14c65b2d5ebe75e2,11,37),(0x2ea51c6c3b288b7045c2,11,47),(0x2ba9263dec6789b32fc,12,27),(0x5097a61f40f334378dc,12,31),(0x5708c3d12d3ef7d2aac,12,35),(0x1e832e22321359e5ba38,12,37),(0x13ceb129a29624ce0db4,12,40),(0xf861cc687b987d70fa,12,43),(0x1e78b6ac18d9027584a9,12,45),(0x37f9591ae37d3379c,13,28),(0x74a262ca4a86e8a584,13,31),(0x9d0d2d49aeb59878a0,13,32),(0x14cdd867b50bf027f0a,13,37),(0x3b125610a777a9162de,13,47),(0x6ef70a1175b6f55cc6c,14,37),(0x34ab8e4a20a94483d63,14,45),(0x22866e25c51a284caa6,16,37),(0xa658c2842b259d274,16,38),(0x4f65508fe20cf4d34,16,47),(0x3688b6ea98449bc15ce,18,45),(0x87c556d393e2221a58,20,35),(0x1744b5abdeadd31348,20,38),(0x3d39087e2d10ddb3c32,20,45),(0x263fa078e3db81b76,23,38),(0xa6859b14b14100b300,24,32),(0x5bbb8326b39981514c0,24,35),(0x12b324fd269f5fe4a90,24,37),(0x23db5b14083d81d0cc,24,44),(0x390460635dbdd490f60,24,47),(0x14f2fcd93f66ad4db8,27,38),(0x3719525df25c090ff84,29,45),(0x359cc02cc05357135e,31,38),(0x3af02af995e892afad,31,45),(0x1b2f1927d94c4257a6,31,46),(0x14593499af7d701b186c,36,37),(0x1793150478da86126ea,36,38),(0x3a85591cf4e14504f0,36,43),(0x404c603483a10a,3,41),(0x1282629bff57d1e4,11,44),(0x8d6fe271d45d1a09e,14,47),(0x3b3ad526644c394,16,43),(0x2fd7dd1325eea30,18,44),(0x71ec065cf3d352fc,24,30),(0x28a190b6c4307a2,27,37),(0x2090f140797cf5d853,36,45)]
def sqs : List (SquareTerm 13) := [(0x167569e176405bee,![19,20,2,-64,-7,-34,19,-36,5,-31,20,63,-14]),(0x6d2b0e0fc9a9888f1e,![3,-3,-8,2,6,2,3,-8,6,1,-3,-1,-3]),(0x1948915587da9e99e,![8,1,-16,0,15,-8,8,-6,4,5,1,-16,-8]),(0x7f834270e32d56a1dc,![5,5,-2,-6,-3,-5,5,-2,-5,1,5,8,-1]),(0x3e9a1ea8a5c4790e,![27,-24,15,-24,-10,-8,27,40,-58,45,-24,-44,64]),(0x288671a047b616f634,![2,1,-4,3,1,0,2,0,-2,4,1,-3,-1]),(0x7befd7a0e9b0482a,![35,10,-73,42,22,6,35,-8,-25,64,10,-52,-23]),(0x1199cb5d6f494f2914,![5,12,-7,-10,3,-13,5,-10,4,-5,12,12,-16]),(0xa8cc371c73253fa,![4,4,2,-10,-13,3,4,-34,7,-9,4,64,-7]),(0x252fc9c22e7f0e2142,![3,-3,-5,2,4,1,3,-4,2,1,-3,-1,0]),(0xab5a183ca0272c2afa,![8,-1,-10,2,6,-3,8,-7,0,4,-1,-1,-3]),(0x241ff5e991a42f7c,![2,-3,17,-64,23,-39,2,-21,35,-40,-3,5,-8]),(0x7b5337e6e722c282,![17,-19,24,-45,-4,-18,17,-31,2,-20,-19,64,21]),(0x4ede94351b25546262,![0,3,-5,2,3,-1,0,-7,7,-3,3,3,-8]),(0x9f518567b6b8f3c8,![10,-12,30,-64,-2,-26,10,14,-15,-11,-12,-2,35]),(0x1ee7a2949ee7a22aba,![4,-3,-1,-4,3,-3,4,-8,4,-4,-3,7,1]),(0x47d5d1d1d2a39880,![32,-25,-8,-33,26,-25,32,-64,30,-32,-25,56,4]),(0x15abcc766976cf10,![208,-193,-153,-30,102,36,208,25,-170,246,-193,-243,256]),(0x17654e9a4d8290b2,![157,6,-238,41,47,28,157,-256,40,50,6,237,-84]),(0x1e8b9b3341ef925a,![1,13,47,-59,-15,-46,1,-10,-3,-42,13,64,4]),(0xc4627204e18369a2,![54,-16,-3,-64,7,-42,54,-30,-39,15,-16,55,45])]
def scale : ℕ := 1
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t11 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N11

namespace W22Vega13.C12.N29
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t29
local instance : NeZero t29.length := ⟨by decide +kernel⟩
def p : Fin 20 → CachedRows.Data := ![⟨2,0x13cd9dcd,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12e02012802]⟩,⟨2,0x13bb3f9,0x1101000210001,[.raw 2 0x177fdfd 8 0x130020127020604]⟩,⟨160,0x1c4a4b4,0x1000410131200,[.raw 9 0xf57abd5eaf57abd5eaf57ae564f27 10 0x12602012c6e02320006,.raw 8 0x3bdbdb9f773bdb3bdb3b3ba9a9 30 0x3902d102b0b2603f42406a003050b052514230c20141d020e0e0d0a030e,.raw 8 0x808080bce48080808080808080 8 0x3c24023c09640804]⟩,⟨38,0x12b7711,0x1001010300120,[.raw 7 0x3e8509f427d09f4284fb242 25 0x22d020d2c19251a2101b01d01a61901b010320606be032d11,.raw 6 0xfc713f13f1d71c4f3f1 25 0x112d02192e012b01f024018c230a203a1c0a0d320664030a13]⟩,⟨38,0xd104c7,0x151401310021,[.raw 6 0x2e49452cb92b92e2eb92 27 0x12c05253c231a1d0c0d0a0b0a06050f0d2d01271824020c24030a,.raw 4 0xd33d3d3d33dd3 38 0x562b512a0fe92701c824219a2306c320191e07841c06c319191506c31206dc1003c219052d02,.raw 5 0x108409c8421084210 8 0xc091a08040c2402,.diag 36]⟩,⟨160,0xcc2222,0x1761015430211,[.raw 8 0x4182780faa4178aaaaaadc7341 45 0x530012b0f280525011d091b1718081605140712300e140902191930642d012c01267d2501fa245f200a1e0511,.raw 8 0x727272a4a472a4a4a4a4724072 26 0xf2c2129122605f8251a211a1a01960f01960d0f111928012604,.raw 3 0x1d8e3b6d89 23 0x5a30022a642714232120101e2419101614120313012002,.diag 50,.diag 100,.diag 90]⟩,⟨38,0x84167,0x110101311201,[.raw 3 0x64b2cb25b2 29 0x4a2c5a2b3e2a6b2603a92501a02103c21f03c21603c21101c813022d02,.raw 6 0x313cfc4fc4fc4f3f1c4f 25 0x192e012b01f024018c230a203a1c0a0d320664030a13112d02]⟩,⟨42,0x2b80fca,0x1000510141320,[.raw 2 0x15557ff 29 0x152c32252a1e01d21d01d2192a142a1201d2102a0d06c8033715012502,.raw 7 0x3b8b15dc57715dc58b95dc5 30 0x52d021a2c422b662a0187260dbd2503902102ca1f02ca1602ca1101c813,.raw 6 0x11c71bd347146f14fe6f 33 0x3902d152b1526192505ee24089a03190d012c462302201e1d020e0e0d0a03050f,.raw 6 0x20820b3e820820820820 8 0xc24020c091e0804]⟩,⟨112,0x2389c07,0x6115041030211,[.raw 6 0x1a9a644c99af5a9a699a 49 0x2f2b088b2a1c90280a912601fda925779224018c1f15821d1582180cac1408d61203d6112c880e04d81b062f0924232306,.raw 8 0x9b42425ecc9b4e9bbeb2b2424e 41 0x1e2f282502cf231020491d100e370d3c0c5003051302ac2d0c2b2f2606eb2517ea24058a187817320f,.diag 23,.diag 105,.diag 35]⟩,⟨180,0x5e39f90,0x1650410131120,[.raw 8 0x35c1c1bc5d35c630cb3030e4cb 41 0xf2f018c2d052501f02428231e0c14060298030211012c0f255a230220361d020e140d0a063c030213,.raw 3 0x1d8e3b6d89 22 0x6929662610af2501d42101d41a1e181e0d1e0f012002,.raw 8 0x749279a1fb7492748d74747992 20 0x2d2401180514062d24091d091b0818041409120c,.diag 30,.diag 5]⟩,⟨38500,0x4b92d9e,0x8760100541302,[.raw 9 0x148a4521f076a43e1b4f8543e29148 59 0x4a0dd2e07c7fa2b04809b2a02abf62125e9dc1f0284ee1c07e81b0284ee1a1fa018028cd61725f1c41625f1c41213c41001fa1b282e3223100d06,.raw 17 0x100497cbebfdde0ef2f36f8024c0265f3d6ff773e39c190e0be7958b 56 0x1913005fd2f05c62d05aa2c05c7260eb02402c62001f81101fcac031202c52d1bb32b1a982a23c6281df12550180bfa161afa0e64090513,.raw 17 0x102d5816ac0b57171a7a1d816ac0b5605ab938f7e95bf4adfa56fd2b 38 0x5d5250291b8240452842d03a42b0682263ed9250188dc2320e81d1bac0d6db00901a4880312,.raw 17 0x10000800040002000100008000400032cc9000079de4000200010000 45 0x18c4030204a7fa303daa2d168a2a02ba293daa2804a7fa277ad42401f5a82301dce42001c4a01955cfb0052d17,.diag 210,.raw 16 0x3834ce98c7cc3834c7ccc7ccc7cc38343834c7ccc7ccc7cc3834 17 0x18fcc3002018fcc2f0dcc0b029f980606,.diag 36760]⟩,⟨1260,0x223a198,0x7160100541302,[.raw 7 0x408102040d1020408102040 29 0x8b22b04b42a322503f42128801f141c2bf4162bf412640c4113280702,.raw 12 0x78b67d7e5a0156f78b94d67d7e57e59a794dc77 44 0x1b43001b42f01b42d092c122604f62436200e122b092a0ca72809260ac62501b4165a1507840e03c20a0513,.raw 11 0x47583756ec1b0db6b06e0df9f566f060db0d 44 0x12c01b425028e24122040120a0be62d402b0cc0277f2601e12508862303dc1d401c741808c20d25a2040a17,.raw 11 0x2f25e54397950ea1d43bef2f25e543a872f2 34 0x28e30049c030401962d362a06290196280ac62702ac2404d823049c2003e0190513,.diag 40,.diag 900]⟩,⟨2,0x8b5204,0x1301001210001,[.raw 3 0x49248b4924 6 0x20602022202,.raw 2 0x1f7f5fd 8 0x13002012f020604]⟩,⟨58,0x75c3e54,0x6101501413021,[.raw 4 0x91797f1f17ff1 26 0x32c282414231c1d1419061214100a0d01a0030513042d032704,.diag 8,.raw 6 0xa2be2b6d8ad8adb6d8a 27 0x182300f2d0a28052514240a23081e021701e60605131627080a04,.raw 5 0x10841188421084210 8 0x809320804082402,.diag 50]⟩,⟨1034,0xa8acca,0x7610510403112,[.raw 10 0x200802001d38c8020080200a1a0080200 35 0x1fd23001c12b0d2a1fd22807842309ec1f02e81b0cd4160e880e1913038c2401860304,.diag 262,.raw 10 0xc1304c1cff3f3073fcff3fcfcc13073f 38 0x2933002932f1bf72e209d2d0b2a019a2908cc244986230c84200c841004a60a191702bf2802,.raw 10 0x20080200e320080200802008020080200 11 0x38c2404fe0804038c0902,.raw 11 0x4c6e88cea6333a67531a634c6674ce99d4c6 14 0x1c62f0201c63004fe0b038c0606,.diag 638]⟩,⟨6880,0x27e06b9,0x650104131200,[.raw 14 0x191f7eaeb95861632f8cbed6f647d91f8cbf5a98cbe185 55 0xbf53001ed2f08b32d2b2608b32510e6240c02b12c4e2a36832803d92620e8251dce2413821f018e1b05f615018e1415ce0e53fe0a0519,.raw 14 0x2cd86979f4091c96dac6e96da47e2cd85b69f40c6ea472 42 0x4f13008b32807b2200604b02f08fe2d152b09bf2511f2240e1d0e1b03bc182c1701fa140ae00d3c0718,.diag 430,.diag 2580,.raw 14 0x2779cd9d8879de5887621e7799de6779621d887621e779 14 0xef92f021af0300bf72f35e00606]⟩,⟨3086,0x4adef9b,0x7601501413021,[.raw 12 0x9b55456419b54b1bab47dc7344b641babbab44b 46 0x7d307e2c3692240eb0230ea21d03b81901ca1201be1006b40d09e20c5fbc030517642f05b52d7e270390230a1e0a,.diag 1386,.raw 12 0x69e69ee5e69e8f48f469e8f47988f48f48f4798 41 0x21ef3016c02d0d862804c9251a8c2410fa230aea1e01ea1701fa1220c0060515052b02ab270aea0a06,.raw 12 0x90467a90420affe90467a90467a90490490467a 23 0x1821d01821b01821801821203e6090a0dfa2401821404,.raw 13 0xf9cdd54191f390648324191f38f9c83241920c8f9c 13 0x6430020ba3300c872f188e0606,.diag 1300]⟩,⟨2,0x38be21,0x1401001311002,[.raw 3 0x4924924526 9 0x20302012b012a1905,.raw 2 0x177fdfd 8 0x130020127020604,.raw 3 0x4d248a4924 8 0x206020130012f04]⟩,⟨48160,0x3d1b68b,0x160105431200,[.raw 17 0xf3115138bcc465bb6b8477988d0ec5e622f3117988ebcc65bb72ddb 44 0x50d03050d02f02ad2675ca240810902c05b02a0393902819ef260499c02501daae2401a1a01501a1a00e0511,.raw 17 0x1774d7afbc60967906dd5bccbdb756d765b3c835148b756ebd6301b9 48 0x2297303ae5283ae52533de20081ed02f3ef22d01932b07d4257d9e24621d621b18a41802b4170dd6144ba00d03a40718,.raw 17 0xf3b284c443139e7650c4e68c24c50b5fa52e7c862734611a3092e7c 61 0x2e33024fa2f3ae52d060783ce3001c0bf2b1e9e2a01f4c8290a95e12835d5f6273a809c2401a5ac8823138dd02007c4921c10dfa4152292c612019119,.diag 3010,.diag 18060]⟩,⟨3650,0xe9676d,0x160105431200,[.raw 12 0xb1d659659b1d659497cdfb1dcdf659f87145cdf 40 0x6c32f01e12d112c0601b9301a2b2f2a039a2840260997255a2001aa1560125a0e06b40c02f20618,.raw 13 0x17477e13f0ae8e59aba3aab955d5853a1b15f533585 49 0xa9428452606eb2514a824068220020b148f30148f2f289e2d672b1a2918e72509e22401fa1d03f4170886141e9e0d0617,.raw 13 0xcbd5624d0d97b4ec9a1d4f32accbd9a1cd0e686cbd 46 0x10ff3003f92f06d22302070bc3280ec9270fe42402c02304ce2006881e04ce1904ce1503941407a20c0ece060417,.diag 600,.diag 1475]⟩]
def pts : List (ProductTerm t29.length) := [(0xe96f844,3,6),(0x72f7d37,3,23),(0xdb298f2,3,37),(0x51211e6,3,38),(0x1666a15e,3,40),(0x43c88af,3,43),(0x1414f772,3,45),(0xe4596e8,6,13),(0x62bfa24,6,23),(0x1e9f4fb,6,29),(0x273865f,6,43),(0x4c55f718,6,47),(0x19029964,6,48),(0x2de0c039,7,12),(0x35b9025,10,38),(0x385f8fa6,10,45),(0x6d3e7306,10,47),(0x2601e49c,12,23),(0x726338c2,12,35),(0x3f0c934f,12,37),(0x653195a6,12,40),(0x5b71d3b,12,43),(0xf996ca3c,12,45),(0x11d78c2,13,32),(0x146f3c1b,13,37),(0x63759e3,13,40),(0xcda09b,14,14),(0xe7ff8a,14,44),(0x22881cd4,16,37),(0x6d7e7d0,18,37),(0x2a11ee0,20,45),(0x81f787f,29,35),(0x257f007,29,36),(0x19d9962,32,45),(0xd614e6f,32,47),(0x18c04c0,35,38),(0x2874b38c,35,40),(0x6957a58,35,45),(0x1ea4d344,36,37),(0x3c8c339,36,38),(0x2e6abfb1,37,47),(0x1d3bacfc,37,48),(0x6097a,38,44),(0x1a3e2ef,38,47),(0x1d05518,44,47),(0x14465d40,6,9),(0x860d7d,6,38),(0x5c07b8,11,37),(0x813b4e9,12,36),(0x278846,12,38),(0x5ac4cb4,12,48),(0x3a6b9a,37,38),(0x3cc3253,37,46),(0x1ef0bd,38,39),(0x4850a,44,45)]
def sqs : List (SquareTerm 13) := [(0x1978b015,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0x7298f,![4,8,-64,27,-7,29,-28,29,26,53,30,-49,-19]),(0x224cc48,![1,0,-1,-2,-1,-1,1,-2,-1,2,4,4,-3]),(0x32474,![3,24,-64,7,27,-12,8,-30,31,39,-31,13,-23]),(19707,![47,-28,66,-129,-65,-4,-110,-154,44,-85,-39,256,-41]),(0x4643a,![2,23,11,4,-7,-64,34,12,-13,10,39,29,-20]),(6064,![79,254,19,-37,-256,-15,-98,72,5,77,-110,-59,47]),(0x2cd793,![7,-2,14,10,-16,-6,0,6,-6,-1,0,7,10]),(0x89e2f3,![3,-1,1,-6,5,-7,1,-12,-7,0,3,16,-2]),(0x2358281,![2,0,-2,2,1,0,3,-1,-2,4,-3,-1,2]),(0x17e1a1,![9,2,-10,9,5,-2,11,-4,-10,16,-10,-5,7]),(6426,![256,91,-153,-102,-136,-46,179,37,169,-125,21,30,-46]),(9258,![25,93,213,-95,-256,50,80,-172,-104,-9,30,179,-71]),(0x3791364,![4,-1,0,-2,-1,-2,-1,2,0,-2,1,1,1]),(0x945de8,![11,-1,-16,-1,9,-8,13,-15,10,-1,4,13,-12]),(97948,![20,-10,-2,-9,26,1,53,-5,-64,27,-26,-10,34])]
def scale : ℕ := 0x174877982b00491cbf7ac1d6182400
def width : ℕ := 168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t29 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N29

namespace W22Vega13.C12.N45
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t45
local instance : NeZero t45.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x62e3adf,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12e02012802]⟩,⟨2,0x125bdf0,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013102]⟩,⟨2,0x914769,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012e02]⟩,⟨38,0xc822fb,0x1001010300210,[.raw 7 0x3e8509f427d09f428591f42 29 0x22d024a2c5a2b3e2a6b2603a92501a02103c21f03c21603c21101c813,.raw 6 0xfc713f13f1d71c4f3f1 25 0x112d02192e012b01f024018c230a203a1c0a0d320664030a13]⟩,⟨303750,0xd2620b,0x9180107651432,[.raw 15 0x140e281dafc8a074000d7e5afca000140ed7e5afcb5f9140e 34 0x2bf92f2bf92e21b32b0fe92a7b861f11ca1b019e9a1601c1ae121057f23057f22304,.raw 17 0x12b209597b5382565e646f6a77b538337412b2f6a77b53bda9c12b2 57 0x9a2c33107b59c2d2fbb290eeab8250eb2982302fbd81d02fbd814029ce21302fbd81205f7b010029ce20d03dace0c041903dace300e882304,.raw 19 0x2b03469d34d3a6ae49614f1469d34f2699a82e3c9a669d35fc482ca3860f7c 56 0x1e12f17a32607ff862430c21002c0a80c0a04fac92d04f62b10be2a7b862813a22608a7bd25258e23319c2001ccce1c3fae1b01f6b40e16,.raw 19 0x4c59d8aa3b9528e62cec551dd8a47154753476ec5234453a88a763fa6c7f4d 50 0x3ec982d632c04b2c02501f1f02001ccce120a01f68c3001f68c2f1ea72b16c02913ab2712e3262d801862b81401f9ce0d12,.raw 20 0x8dbba72446724468dbba72446724468dbbad7e408dbba7244672446724468dbba 41 0x3b7ba2f0203e3b32d08e52b08e52a08e52903b7ba28048fac240afea02357f22069bc1c06eef40c14,.diag 15750,.diag 28800,.diag 0x318f8]⟩,⟨33640,0x9f74dd,0x7161501430021,[.raw 15 0x44833f6eedf6241985fe28e92df6b48eb9e4d3c51f8a38eb9 60 0x1be3312584301d2c0192ff2501f3f42402de230183b21d17e8193ba01330d01025a00d01e1bc0c051915ff3010ff2f35e52d05e427469e236dec030c,.raw 16 0x7c437c437c437c437c437c437c437c43ffab7c437c438d418d41 13 0x572602572b01e4ea0421fe0106,.raw 15 0x40008001fcd14f756128000ec022804000800100020004000 55 0x64803111a48e2d0d802b04802a0edf8e2804802612fda62420ce9c2332802201aa801e01aa80121aae9c0b23192c92240a80227eb40a06,.raw 16 0x93086252832c5398d700942a6252930873509308942a832c6252 28 0xcd81d0cd81b05f2180d9212080183b4243a1d3a1b07a0180d92140a,.diag 1940,.diag 11750]⟩,⟨33050,0xe33201,0x170106541320,[.raw 14 0x62e18bb9d218bb9d2e74b9d218b862ee74b9d2e74862e 45 0x1818d3167a42d05952901cec82501cec82329a81d29a8141efe1329a81252d0101efe0d33d20c041933d23002,.raw 16 0x8fe658e658e68fe658e658e6905c8f708fe658e6da008da2c4a2 46 0x37802f028e267622063b2c37802b4a8d2a0bc32815ea260ebcc52504a1b21504a1b21104ce0e17860c1786061917,.raw 16 0xca79805f805fca794cbbcdd58bf94e91ca794cbb4cbb991995bd 66 0x2ef2c01ac2a58bd2801bda12501f4922402a4fc220199ea200db81d0cac1806dc1406dc12051703ae2f0ed32d09e22509e22401fa1d1019158c1805ee1731c80d12,.raw 16 0x80008000800080008000800084bcfc5e80008000800080008000 12 0x9bc220209bc0601f8de0504,.diag 1450,.diag 19830]⟩,⟨60,0x19721e0,0x5141001030211,[.raw 6 0x2082080c820d20820820 26 0x42a06260196253224051d191b051805140512640c0515142302,.raw 7 0x3d44c5172bc8a55ebd79122 34 0x1e311423210c2d0a0802f73003c22f4b2d212b4b2812260bdc2403f42303a4183213,.diag 45,.diag 33]⟩,⟨2,0x164fd15,0x1000110121100,[.raw 2 0x1fd775f 17 0x192d012b012632243203190b0131020a04]⟩,⟨277200,0x20174f0,0x7101601514032,[.raw 20 0x810d87d4b0810d87d4b0810d8810d87d4b0810d87d4b0810d8810d8810d8c4ba8 29 0x3c943102b426041cf02b0eb82a78a8240190b01f01a8b8160190b0120c,.raw 15 0x1a80351f9600d47e58fcb1f9600d401a8fcb1f963f2c01a8 40 0x2b5b03101b8d83002b5b02502b5b0233df01d3df0197be0147be01301b9d0103df00d147cd83002,.diag 78815,.raw 18 0x17a21444ff84836dbb9460ad1ed8948ff3524d517872eb47b6e120cd517 66 0xcf8eb3104e0812d40e42b5acc2a09def0285acc2636efb82438dbb0230eb6aa120a13119d30028acd2f04d5fc2d05ed2b04ffab2708cdfa2330d21d09abf80a0211,.raw 19 0x47d9f67603126d54aa96882e90d04cec063ecfb77298fb3f21a0a24dab3b01 33 0x47fa2468fe1d68dd1b50d5186ca4120a07f2ee2403a61d03c71b1bcf186ca4140a,.diag 0x25328]⟩]
def pts : List (ProductTerm t45.length) := [(0x13110c24,7,10),(0x4adafa3,9,35),(0x24a30446,10,35),(0xbe6245,10,38),(0x194ae778,10,47),(0x169d616,10,49),(0x1257bb49,11,37),(0xf22b6ce,12,23),(0x7286c44,12,31),(0x102904c9,12,37),(0xd3ae2e4,12,40),(0x9b4e3c,12,43),(0x55d52c16,12,45),(0x2e1e00b9,12,49),(0x486e2ba,13,37),(0x2d557ee,13,40),(0xbd188,16,43),(0x2772dba,18,37),(0x3186919,21,47),(0xad6409,22,45),(0x1424ccb,24,48),(0x142caa1,29,49),(0x548870f,32,47),(0x50f068,35,42),(0x476678,35,43),(0xffd361e,35,45),(0x252df0f,36,38),(0x101e81d7,36,40),(0x9207fb,36,42),(0x155dd68,36,49),(0x5473df,37,38),(0x69f850f,37,45),(0x37ac8de,37,46),(0xb5f1f0,38,45),(0x1a6ea6,38,46),(0x260298,38,48),(8228,41,43),(0x2fa3f2,42,49),(0x1ce0b7,43,48),(0x11796d6,44,46),(0x26c254,44,47),(0xb07e696,45,45),(0xf89c70e,45,48),(0x5b45fe1,46,48),(0x4afcb2,47,48),(0x4de278d,3,40),(0x26d9726,6,36),(0x24b9323,10,45),(0x442c0ff,11,48),(0x1c44f7,12,18),(0xd2aaa,12,38),(0x289a69,13,32),(0x261888,13,42),(0x19cec6,13,43),(0x4547ed7,16,37),(0x48a750c,16,40),(0x48dce81,18,35),(0x14937b,18,43),(0xeed156,20,35),(0xa54df2,20,45),(0x2477c80,28,35),(0x152dedd,29,35),(0x8f67d,32,36),(0xc93c1,32,41),(0x29cb413,32,46),(0x325aeff,32,49),(0x459430,35,38),(0xcc10a6,35,40),(0x18ce7c,37,41),(0x1c7be14,37,47),(0x31343,38,38),(0x30c6bc,40,41)]
def sqs : List (SquareTerm 13) := [(0x9cd1a9,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0xfb28ff,![1,4,-4,-3,1,1,0,-3,-1,4,-1,-1,-3]),(0x2503f,![5,16,-16,-11,4,5,1,-12,-6,14,-4,-4,-11]),(0x3b1902,![4,-6,-9,6,5,6,-2,11,0,4,-5,-16,6]),(92063,![43,25,10,-45,-21,-64,26,51,-45,10,12,-9,30]),(0xbd10c6,![1,-1,-2,-2,-1,3,-4,1,2,1,2,0,-1]),(18486,![67,38,-256,14,61,-43,187,-63,4,219,69,-3,-147]),(4421,![24,-15,149,-141,-112,-142,37,90,-178,50,256,213,-77]),(0x157fa0,![1,-5,0,-5,7,2,-5,8,-16,13,-5,-8,8])]
def scale : ℕ := 0xc52faacc932668e21e7a62840
def width : ℕ := 149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t45 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N45

namespace W22Vega13.C12.N46
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t46
local instance : NeZero t46.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,0x2cb91,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12e02012802]⟩,⟨146740,62535,0x7610510403112,[.raw 17 0x14f0f8c939ccb69e1f4f0f548ad0656b9137d13a4bc9b65ce65b7d13 62 0x15af3179a52e4a2c20d92b17ab2a0190fb2504ce2307d02001c7961f09bc1d2fcc1c01bed01617e60e031b099a2b018f290186e2226be81702cbfa12050b,.diag 27010,.raw 17 0x4b9925cc92e6751038d8d25ccea207fde7a881d440a1c5c97336d03 48 0x6a9fb2e04bee72d02bf2a22f2297cce240dbc9c237cce2201e5f62002dcf41005133bbf2d02dcf42835f42317e62008,.raw 16 0x431eb484a2a0a70ac1fe6cb8b484431e7906431e6cb8a2a0b484 33 0x4a2a02423e11d21c31b39a91839a9143295120c1afa2415c81d17e61b07941208,.diag 99670,.diag 0x1c0d4]⟩,⟨10,54009,0x1001010300120,[.raw 4 0x4cc4c4c4cc4ec 23 0x42d02052f05251e241423081d020d0a0c0a0628030513,.raw 5 0xf8c5f17c7318bdf1 38 0x12d02182b1d2a04f12709e22303c22202ca20281e01f01c02ca19281602a21201f01004d819]⟩,⟨22,0x2258f,0x1000410131200,[.raw 6 0x1d8e37637637638f3763 38 0x32d0208b33101932c01b02b2d2a01852602a22106f01f03ae1c03c21606f01103ae0e04d817,.raw 5 0x8c630846118123d8 35 0x1c82d0b2b0b2603902404a603190b062c0126192503902301a01d0a0e460d32033211,.raw 6 0x208209b0820820820820 8 0x624020609100804]⟩,⟨22,83872,0x5010410301120,[.raw 5 0x1b842108421084210 24 0x372f6e2d37256e246e23161e421d161901dc0314130b0c02,.raw 5 0x9ba6e94dff74a6f7 23 0x73102142d012c2d282824018223121d0a19018c0b0a11,.raw 6 0x1c91c93272472471c924 25 0x431020a2f0f2d052528240c1d041b02180417061202110515,.diag 11]⟩]
def pts : List (ProductTerm t46.length) := [(0x620bb,3,25),(9317,3,43),(0x23b28b,7,35),(0xafd13,7,37),(47264,11,37),(14009,11,44),(0xa5d70,12,31),(0x1ff8ec,12,37),(34470,12,38),(0x63f7e,12,40),(25179,12,43),(0x2e8f5a,12,45),(54076,13,37),(31357,13,45),(13010,13,48),(58284,14,46),(0xae9be,28,47),(42345,31,35),(72496,32,47),(31991,35,38),(0x19797d,36,37),(23154,36,38),(14981,37,38),(0x79936,37,45),(0xa1666,37,46),(0x765ce,37,47),(0x3d013,37,49),(828,38,44),(17848,38,45),(24400,38,46),(3704,38,48),(34780,38,49),(5922,43,48),(915,43,49),(58712,44,47),(0x3dd99,45,45),(0x5c917,45,48),(0x8cb2d,46,49),(82160,47,49),(0x788bc,48,49),(0x2643db,6,12),(0xdb3c7,2,35),(0xa86da,6,36),(39716,6,45),(0xf082f,7,48),(0x2e630f,7,49),(0x19116,11,32),(0xaf7c8,11,45),(0x708ca,11,49),(13011,13,14),(18025,13,32),(404,13,38),(6826,14,29),(0x67e42,14,35),(0x4a003,14,36),(0x45bed,14,47),(6271,14,49),(14787,16,32),(12232,16,40),(22054,18,18),(0x43574,18,35),(45764,18,36),(3664,21,47),(16195,23,48),(17544,25,45),(0x1d7e8,27,35),(34861,28,35),(17019,28,48),(0x1e711,30,35),(26841,31,49),(0x76918,35,37),(0x9d657,35,40),(45203,35,43),(0x14ef27,35,45),(0x10d4aa,36,45),(307,38,38),(0x29887,40,47),(2581,41,48),(210,42,44),(12325,44,46),(0x6e42a,45,46)]
def sqs : List (SquareTerm 13) := [(50539,![1,4,-4,-3,1,1,0,-3,-1,4,-1,-1,-3]),(342,![16,-25,-38,24,19,23,-6,44,0,17,-20,-64,22]),(2261,![11,6,2,-11,-5,-16,7,13,-11,2,3,-2,8]),(87,![19,-6,-24,0,-19,-3,-36,17,-10,47,64,5,-32]),(11,![39,-130,-66,-226,-147,251,-116,-106,256,-159,84,50,98])]
def scale : ℕ := 0x50371d290
def width : ℕ := 76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t46 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N46

namespace W22Vega13.C12.N41
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t41
local instance : NeZero t41.length := ⟨by decide +kernel⟩
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1918ae80,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12d02012f0224022306]⟩,⟨29000,0x3220a440,0x7610510403112,[.raw 14 0x22e6afd971f920336c5c7ebf68b9a2e68b9971f5c7ebf6 46 0x28853152f72b1f9c2a01d0f42302e3f21f03c7bc1601f61501dffe1211f81039e60e1c150ef62403d01b08ab1206,.diag 23665,.raw 15 0xd411a823507894623c1a83c4a39617a382ca235046a0f128 42 0x18d261bc52501c1c2234ff61012a20e0b820d378a03020f01c7e72e07ff2b06de2a21862305aa0e020b,.raw 12 0xafc386afcafcafcafc386afc386afcafcafc386 23 0x71a4240baa1d0baa1b0baa1808ac140baa120c02fe1402,.diag 25575,.diag 25985]⟩,⟨2,0x4fceab70,0x1101001010021,[.raw 2 0x177ddfd 8 0x130020b04012702]⟩,⟨3610,0x483d6d94,0x1000510141320,[.raw 5 0xec630e7608e23b18 40 0x1cb82e02e72c0eb52505ce1f16b81d16cc1905ce1605ce1221fc100b9c0d388c030a17021d020e04,.raw 13 0xf55868c345eab0137aac345eab013809f5be0270d1 44 0x5f2d2618043c8f2c41ce2b21a02a3cc8263bb02136f62002c8861f04ba1a02c8861602c8861136f60e01b917,.raw 12 0x1a0e34e34b3c5561a0e341aaefc0ec1a0ef2e34 53 0x5803103d12d012c032b04b525021901de1801ea171e1003ce0f02820e165f31029d2507b62326214c2004921d26104a0e01e40d12,.raw 13 0x100080040028e99a680040020010008004002001000 11 0x8f4240208f40913a60804]⟩,⟨36,0x2ebabf30,0x615041030211,[.raw 6 0x215d737184daf1c7544d 39 0x3a92e1f2c1a2a02c52803a92503c22302ac1c07de0e0196110a2d03263225642432220618050d,.raw 5 0x1ea2a9455294a2954 33 0x642e4b2d062c0e2b7d270a2664253222321e281d0a181e0f640d191b02120a0c04,.diag 20,.raw 7 0x437af70bd86f61bd7b0e1bd 8 0x32f020f2f122d04,.diag 26]⟩,⟨30,0x3de4be4c,0x5403102111000,[.raw 6 0xfb7e82083e0a082083e 32 0xf310f2d110c110b0855314b2f032b05251c1f041b02163c0e01a00a0a070a15,.raw 5 0x1f087e1f87e10ffe1 6 0xf2f020f2d02,.diag 17,.diag 17]⟩,⟨110,0x2e15c22c,0x6504103111002,[.raw 4 0x3333d3dddd333 21 0x82b032a1e1f0a1b281628120a100a0e0511053102,.raw 8 0xdd6f85850df37b7b0d0df3f385 26 0x3c31372f160c160b0801fa3102932d0b2b3727581001dc0e050d,.raw 7 0x9efdfbf713dc4f7ee244f7 6 0x372d02372f02,.diag 22,.diag 22]⟩]
def pts : List (ProductTerm t41.length) := [(0x7359d7b,7,42),(0x1d10cc21e,9,49),(0x292286db2,11,12),(0x28a3959a4,11,36),(0x43416f8cc,11,37),(0x47ef5f73,11,48),(0x1ab4754df,11,49),(0x3d3e81da,12,13),(0x110a72a6d,12,37),(0x223ecfe8,12,43),(0x37c2b0d1b,12,45),(0x30bd9a7c,13,37),(0x1711f7f,13,43),(0x1cd1ba16,13,47),(0x3f58f62a,14,24),(0x57af2bda,14,29),(0x2d02957,14,43),(0x32ab149a,14,48),(0x11b9052e,16,16),(0x5b9adc2,16,31),(0x10f52b29,16,37),(0x5422876,18,43),(0x3e9a0918,18,46),(0x88de8f0f,18,49),(0x4e33dfac,22,24),(0x5a08589a,23,34),(0x741ace70,24,35),(0x203c5b16,24,37),(0x9c9009fb,24,45),(0x1061ea0b2,24,49),(0x6ca98,27,49),(0xd23bac4,29,37),(0x25ff1d90,29,49),(0x918214,31,42),(0x136bc663c,36,37),(0x984383a,36,38),(0x228a1e53,37,48),(0x5447fb0,43,47),(0x28fb172,43,48),(0x100ddcd63,45,48),(0x491c7499,48,48),(0xcd5d9ac6,3,12),(0x51e97c87,11,11),(0xa1c3400a,3,16),(0x5440115a,3,18),(0x416e69aa,3,34),(0x39ec92f,3,38),(0x106804fc,3,42),(0x1458d3eb6,3,47),(0x1338aa64,7,18),(0x7b309ef,9,43),(0xa03377e6,10,24),(0x442755b2,11,14),(0x1d59f93a,11,29),(0x2d209f33,11,38),(0x1271d4fe,11,43),(0xaef5c04a,11,47),(0x1b535da4,13,14),(0xb4beee8,16,22),(0x376b4a2c,16,34),(0x64baf9,16,38),(0xcd644ef,16,47),(0xbabbe81e,18,34),(0x3245316a,18,47),(0x40b14e2,20,22),(0x17640cfa,20,34),(0x4371588,24,43),(0x45bca0c6,24,48),(0x1c5d09a,27,36),(0x2d279ee,29,29),(0x106616db,29,47),(0xcf8e0d62,34,36),(0x1a85b89c,36,47),(0x28bb7e8,38,48),(0x3ad0af5,42,45),(0x8d8d860,47,48),(0x689b1a70,47,49),(0xd59238,3,20),(0x33abf80,3,22),(0xc21636,3,28),(0x82cbaf2,3,32),(0xbab1c,3,49),(0xf0dc0be,7,12),(0xb7700a,7,14),(0x4f3e81,7,47),(0x55c50d2,9,18),(0x27d4790,9,36),(0x4f947fea,9,48),(0x771906,11,18),(0x4b274c,11,32),(0x23816,12,24),(0x229ffc,14,36),(40615,14,37),(0xbd8035,14,45),(0x4938ad,16,49),(0x3ed12a,20,49),(0x27bddb,23,47),(0x37001,24,38),(0x4b1806,24,46),(0x2422de,29,38),(0x119e2d,31,37),(32756,31,47),(0xc2e4f8,35,36),(0x7bbbae,36,45),(0x2c589db,37,47),(0x5b757,41,47),(0x144624d,43,45),(0x212c30,45,45),(0x24c02eb7,45,49),(0x182b08,47,47)]
def sqs : List (SquareTerm 13) := [(0x3d9084d8c,![0,0,1,0,-1,0,0,1,0,0,0,0,0]),(12200,![64,19,124,-256,-193,66,64,-59,204,-137,-141,84,-165]),(0x2fff030,![8,-10,-4,-1,6,-1,8,7,-11,10,-8,-16,7]),(0x3134180,![13,15,-11,-15,-12,1,13,-9,-8,16,3,-3,-6]),(0x15f2110,![7,-9,13,-10,-4,-11,7,5,16,2,-1,-10,-16]),(0x2b768e95,![0,0,0,0,0,0,0,0,0,0,0,1,0])]
def scale : ℕ := 1
def width : ℕ := 54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t41 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N41

namespace W22Vega13.C12.N42
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t42
local instance : NeZero t42.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x963709424,0x112101011001,[.raw 2 0x35ddd7d 6 0x12f02012d02]⟩,⟨2,0x1a5075fe0c,0x110110101120,[.raw 2 0x35d775f 8 0x127020b04013002]⟩,⟨2,0x1d9be58180,0x1101310002,[.raw 3 0x4924924d24 9 0x12b012a1905020302,.raw 2 0x3f5dd7f 31 0x12e02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨14,0x1c2d35ce0c,0x141301010021,[.raw 5 0x108461084210f4210 23 0x2d2d012c5a242823121d0219080d0a0b0a11010a0e0304,.raw 4 0xf111ff1f11ff1 8 0x72f02072d0e2404,.diag 13]⟩,⟨2,0xf84c6001a0,0x1101001010021,[.raw 2 0x177ddfd 8 0x130020b04012702]⟩,⟨4030,0x237cfd8ba4,0x7111651040321,[.raw 13 0x101a7cc3e61f3101a80d3e6213901a84e406beacf98 40 0x1a1d1a0e0422c42e02f92c13e72505f21f17c81d19cc1905f21605f21227b4100be40d3af4030a17,.raw 8 0xc13f3fc13fc13fc13f3fc1c13f 36 0x49832c4ce42b27db2a4e8d2632e42102fff41f0d9a1a02fff41602fff41101b913412d02,.raw 13 0x16fd46523296db4e1938232ae05806bc25e110908ca 46 0x1b2606a52517902301da1f341e09a01d05860d07d40702110d2b018f2619b225468f242dda2313a6182dc10c050f,.diag 1300,.raw 11 0x4008010006df258010020040080100200400 11 0x6a5091999080406a52402,.diag 135]⟩,⟨210,0x5604cb44a4,0x1001650141302,[.raw 6 0x14cb2523f321458f2cb2 32 0x192e342b1b2a642501fa243222781f281c0298160298121415061f030e0a0706,.raw 8 0xa1bfbf4738a1bf563838ddbfbf 36 0x2ac2f01962e0c2c0f2a0c2602f72502ac221e2001d2180a130f255a243c230620210e0a,.raw 9 0xa68040201008040201d2804020100 31 0x5a0c0201962e062c0f2b0926502501a0225a1e3a1d1a1a20181c0f5c0d0519,.diag 50,.raw 9 0xdc8c461b9ae7d461b8fa6e3ea3118 22 0x618061406120601d224151d151b091809140912020d]⟩,⟨2530,0x778ef309fc,0x1600510141320,[.raw 5 0xec630e7608e23b18 40 0x14802e01fb2c0a992503f61f0fd81d0fec1903f61603f61217ec1007ec0d279c030a17021d020e04,.raw 13 0xffb802c015ff70057fdc015ff7005802e775ff7005 36 0x52d022f9f2c2fc42b19cd2a31af2615a02101edd41f12ae1a01edd41601edd41101b913,.raw 12 0x362bbec72a2e664362c7236cd3a362362c7cc72 56 0x2bae2d01df2b01e92601fa2540882403c22303f40c07840b03f40756dc0305155f3001c32504ce234e20261f02de1d0210019c0d01b40a12,.raw 12 0x7b4872872ac0e8a7b48727b47b47b47b4872872 26 0x68c2426180407ca2401fd1d01fd1b01b11801fd1401fd12020d,.diag 180]⟩,⟨22,0x1b92e3ccc0,0x110140131120,[.raw 4 0xd33d33d3d33dd 10 0x5270a0b0c0106053002,.raw 5 0x1652acaf595652ad6 21 0x126192532220a200a1d020f280c050f0630140704,.diag 2]⟩,⟨2,0x71f180c8dc,0x2101111000,[.raw 2 0x3fdd57f 6 0x12e02013102]⟩,⟨2,0xb37c575804,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13102012e02]⟩,⟨565800,0x4a8936a640,0x1706150141302,[.raw 18 0x128c0acdc2b3704a3027d88ba562b3703cb6128c09f6227d88acdc2b370 41 0x38882b20ac2a0294266be8256be8247ab81f15c81c02adf01602adf01212019df01f15c80d6be80706,.raw 20 0x6dc5c9cdf49cdf4d3edf4e0b971b54c80945bd7c5691c41454a22549ec6cdd55c 74 0x594942d5584260b9b9425139dc32405bbd8220c98180188a8107df80c1035faa02e119fcf2d0188a82b02eefd2a09b0263a95a82504f5d82379f0201bc3d61c01fbf01b3c81be0e0a17,.raw 20 0x6637066370a6ad872fd55970ba6ad86637066370f059866370a6ad8a6ad866370 55 0x398e524039cc812041e89e72e1ff7f22d0393852c04b6c72b50ca882703eea9261ff7f22506b1ca2006b1ca1d0c83f60f32d3900d0a17,.diag 0x29b30,.raw 17 0x4660326c193637341b9a023306e6833651b9a0dcd0119808cc064d8 21 0x2d4e4310eaef42f0ecdb02d061ebc2f02d4e42e04,.diag 0x40768]⟩,⟨33948,0x75cbf32470,0x7601501413002,[.raw 17 0xfc5181d7c0ebdf8a303af81d7bf146075efc5181d7c0ebdf8a380ed 31 0x7af300258b42b2c9a2a07af2602f0ae220483da1f03ba841603ba8412190f,.diag 5602,.raw 16 0x90a994fbac6f45137049ac6f4513c25159dbac6fac6fb3cd4e17 59 0x6c81300ee1d32e4ea12b55b82a0bd82609f0ba2301eac4120188820e1911018aef270283265fd525039a94230193f01003a60f26a20d2b9a0b0511,.raw 16 0x734a734a92307c4ece5692307c4e7c4e67867c4e92309230734a 35 0x982313bcc2408a81d08a8180cae120a09822e52842404861d0cae1b0486180cae140c,.diag 13914,.diag 16906]⟩,⟨368150,0x3f1cf653c8,0x8710610504132,[.raw 16 0xf19ea3e236bea3e2f19e847aa3e2a3e2a3e2a3e236be36bef19e 44 0x229a2b12d42a4dde254dde2301ab821f1f8c1c01ab82167fae120fc60e124dde31019bbc241f8c172bd41208,.raw 20 0x7f9347f9347f93480a327f9347f93480a327f93480a327f9347f934d974a80a32 58 0x6e6100221daa13016bc962e16bc962d21daa12504bf9e1f0dbdda1e11fcf81d04bf9e1a04bf9e1904bf9e1604bf9e131ab0d21008febc0d0b1b,.diag 0x4847c,.raw 20 0x7eccc7e1787e7227ef60785527e7227e9b6848707ef603708e834de83a88cb95a 61 0x25f1832e22c72c339e2630c6ec230baa1e0f98e21003f5820d38d20b2188e80305131ca9300cf22e01e6952b01f4ca2a0384d62507b3a2230baa16050f,.raw 19 0x14c25333c26678758cbedee72984badd0734c2eb197d79d653094a33d999e1 41 0xa9db03153b32d15e1c62404c41d02a2180a53b32f0a9db02e2da82404c41b02a21804c41404c4120e,.diag 0x5369c,.diag 0x52b48]⟩,⟨2,0x192a0b9058,0x1110210000111,[.raw 2 0x15f7fd5 8 0x131022404012e02]⟩,⟨2,0x6ab14342c,0x1002010100110,[.raw 2 0x1ff77d7 6 0x12d02012f02]⟩,⟨2,0x2762e0690,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12d02012f0224022306]⟩,⟨36,0x18a4a3a350,0x615041030211,[.raw 6 0x215d737184daf1c7544d 39 0x3a92e1f2c1a2a02c52803a92503c22302ac1c07de0e0196110a2d03263225642432220618050d,.raw 5 0x1ea2a9455294a2954 33 0x642e4b2d062c0e2b7d270a2664253222321e281d0a181e0f640d191b02120a0c04,.diag 20,.raw 7 0x437af70bd86f61bd7b0e1bd 8 0x32f02032d1e0904,.diag 26]⟩]
def pts : List (ProductTerm t42.length) := [(0xd36811597fc,7,12),(0xf8117c8b548,10,11),(0x43d7ba69408,10,49),(0x3dccd8101fc,11,32),(0xf8d63006cc,11,35),(0x80a38b4cd92,11,36),(0xa65264b1cf3,11,37),(0x2c57058f36,11,43),(0x4eec3989ca,12,29),(0x805730902ba,12,37),(0x65dd0eb62a,12,43),(0xf37445549a9,12,45),(0x554dbaf0f2,13,14),(0x108f8568d51,13,37),(0x70aa8f2a7,13,42),(0x11d644b6cd,13,43),(0x5902b5b06b,14,49),(0x1aec476ff4,18,43),(0x875cf44bf4,18,46),(0x842b0fe6f,23,48),(0x3403dc6a590,24,35),(0x6ed0631539,24,48),(0x541042954,31,38),(0x45e75d4ef,31,42),(0x970c695c0a,32,49),(0xa6c10066932,35,36),(0x8fdc84558c,35,47),(0xd47da3c91e4,35,49),(0x1435bf9712,36,38),(0x2816dcb8a40,36,47),(0x7989a5daa,38,48),(0xe519cbd2f,41,48),(0x102dd7803d,43,46),(0x1341bb10210,45,45),(0x46f97efc765,46,46),(0x14a0515cc64,46,48),(0x8659b7f6d0,10,18),(0x9a85b1c1d0,12,24),(0x3a44c26a,14,29),(0x46189a1dcc,14,36),(0xac1fbb12,14,43),(0x7fb211c45c,29,35),(0x5fac377e11,37,45),(0x4ba113ae1,44,49),(0x1a45f5fad7a,47,48),(0x753594f16,3,45),(0x1e3eb7132e,7,14),(0x145bfd0ad8,7,36),(0x1fdcf5004,12,20),(0x8b82981d37,12,49),(0x93780bf8,13,18),(0x5f6c1daada,16,34),(0x3a27f9a,16,43),(0x1ffc6ea59d,18,37),(0x4de71a2e,24,46),(0x33f59d4764,28,36),(0x4ff6100,29,43),(0x3f172f5d09,36,49),(0x11e33fcb0,37,49),(0x14dfa955,42,48),(0x3b630606,45,46),(0xa38b4964fa,3,12),(0x176966136,3,38),(0x7c73afb,3,42),(0x30f966290,7,32),(0xfa7970354,9,12),(0x8fc0de11d3,9,48),(0x3011208aa0,10,36),(0x52d4ac18,11,34),(0x4a770efa,11,44),(0x9a399a1cfc,12,13),(0x3167dfc9ee,13,36),(0xd0b9e11ba,13,48),(0x107661e6a,14,14),(0xb5a4f8c34,14,31),(0x98ae27a,15,36),(0x14d2ba298e,16,16),(0x1186353828,16,37),(0x52050382,16,45),(0x211a962630,18,35),(0x226729692,18,45),(0x1433349d50,18,48),(0xfdbed4a,22,36),(0x9c66cd90d,24,37),(0x12e794d0a0,27,36),(0x87347ba4,29,32),(0x14989d9524,29,36),(0x4acc743d,29,37),(0x1223995fe,29,48),(0x4581eff9a,30,36),(0xe66abc2c4,31,36),(0x16e782140,32,36),(0x5e3af4e0,34,36),(0x49016b75c,36,37),(0x977c0ed,36,42),(0x3a72c9c62,36,43),(0xc5b067bbc,37,46),(0x61adf6b3,43,47),(0x8aedf640,44,45),(0x47e3e3d16,45,48),(0x236fd8b7f,48,48),(0xb7432cc68,48,49)]
def sqs : List (SquareTerm 13) := [(0x37093cef2,![12,1,-5,-10,-13,7,10,10,-7,16,-1,-11,-2]),(0x23016fee,![19,19,-29,22,-6,18,-47,-1,-11,-2,43,-6,20]),(0x29e754e,![31,238,-132,-185,-183,167,26,-251,155,-165,1,256,-247]),(0x2258a6c0,![3,-10,20,2,27,-41,-18,-9,-7,-26,13,64,19]),(0xb6b925f6a,![8,1,-15,-5,8,-2,10,-8,-15,16,-1,6,0]),(0x27f1226,![83,137,-67,256,-117,22,-59,19,8,-70,163,-2,19]),(0x25c27ac,![161,93,-98,-143,8,-166,131,-70,48,57,127,-48,18]),(0x20cc962368,![0,1,-1,0,2,0,-2,-1,0,-1,-1,-1,4]),(0xb0061f264,![1,-3,-3,-4,1,4,6,1,0,2,-8,-1,-5]),(0x2013fa194a,![1,-1,-3,4,-1,3,0,1,0,0,2,-1,-2]),(0x5c34650,![36,-62,-175,256,-45,159,22,67,6,11,126,-44,-113]),(0xe0c43a4da,![1,7,-4,-3,-3,-4,7,-10,3,-6,7,16,-12])]
def scale : ℕ := 1
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t42 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N42

namespace W22Vega13.C12.N47
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t47
local instance : NeZero t47.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x30a498,0x1101211000,[.raw 2 0x3f5dd7f 10 0x12e0201310223020c06]⟩,⟨14,0x61174,0x141301010021,[.raw 5 0x10844f984210f4210 23 0x2d2d012c2823121d0219080d0a0b0a0f0924010a0e0306,.raw 4 0xf11a6f1f11ff1 10 0x72f092404072d052404,.diag 13]⟩,⟨2,0x1ac924,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12d02012f0224022306]⟩,⟨42,0x181038,0x1000310121100,[.raw 6 0x10c30b92430430190eb0 33 0x3902d152b152605ee24089a03190b012c0525462302201e1d020e0e0d0a030511,.raw 7 0x3b8b163e37715dc58aeddc5 12 0x52d0c2404052f02091e0806]⟩,⟨400,0x35b600,0x7650410301120,[.raw 6 0x9c71b1827627b249db6 48 0x2ca2e642d492c0289257e1f04c81d05c0191a1664147e1206d81001840d148003141b05250a230120071d030d05060c,.raw 9 0x1af289475e5128ebfc3af289475faf 23 0x1af3002642e042a0129642501c8231e1d1e1902de0c10,.raw 10 0x1fe80e038377f7fa037f9fe7f9fe80e03 19 0xf2401180401b924141d141b1318141414120c,.diag 355,.diag 355,.diag 50]⟩,⟨42,0x1fa760,0x1111301020011,[.raw 6 0x64104aec10c3aeb0190 45 0x12c0525462302201e1d020e0e0d01d20c0a030513048d30048d2e02932d152b1526048d2503c224089a073211,.raw 4 0xd331fd3d33dd3 12 0x52f02091e0806052d0c2404]⟩,⟨2,0x117114,0x111031020011,[.raw 2 0x3579ff5 36 0x530052e05250a23031d011b010e050d0f111930192e192d012b012619253224640c3211,.diag 1]⟩,⟨1020,0xfe010,0x7601501413002,[.raw 11 0x3b08010020040080100200400801002007fc 35 0x500c020390320390300f2c028a2b7e2a19250b821f01a01c01a01909e2160b82121417,.diag 255,.raw 11 0x4338674c99a334a648d718b34a654ca99235 46 0x9fb2e332b332a09fb2409fb2301ff1201ff0e050f01ff3001ff2e01ff2d01ff2503fe2301cc10660d03fe0a0211,.raw 11 0x3cd79b331676ca998f35e6ace79b332663cd 15 0x331d331833120603fe24331b331406,.diag 510,.diag 590]⟩,⟨1050,0x21a548,0x1706150141302,[.raw 10 0x1c79625828334962585f1c78360d96258 36 0x3c2324b304b2e0f2b4b2503cc2403c223021f5a16028e12780e021702a7241d1f0f0d06,.raw 11 0x3677f142ef61af8f597db3ad65ad55a62cc5 51 0x1883306c2c522b05d52512ae24039a1d05bc1802841202a21130860c0a1502933202f22e4b2503b8233a2002a60e03ea06020f,.raw 12 0x8237dd7dd8237dd7dd8237ddc3d7dd7dd823823 48 0x23300201f8ea2e09fa2c0c992b3cda2126a42026a41d26a41a3cda1926a41816b61416b6110189e80f01a09e0d01cd1b,.diag 145,.raw 10 0xa228acdd7933b35334cd334cecdb36cd 25 0x3ef2f039a2e03ef2d08d60c08d60b020b04ab3201912e0205,.diag 830]⟩,⟨2,0xfd7d4,0x2101111000,[.raw 2 0x3fdd57f 10 0x12e020132020c020b06]⟩,⟨2,0x1fd564,0x1110210000111,[.raw 2 0x15f7fd5 8 0x131020c04012e02]⟩,⟨2,0x901fc,0x102101111000,[.raw 2 0x37dd57f 10 0x12e020b040132020c04]⟩]
def pts : List (ProductTerm t47.length) := [(0x14c9f2c,3,35),(0x7f74de,3,37),(0x183f90,3,43),(0xdda158,11,32),(0xb9cd3c,11,37),(0x8de127,12,16),(0x2635761,12,37),(0x38ef096,12,45),(0xe3e8a,13,14),(0x7043d3,13,37),(0x503fb8,13,50),(61047,14,38),(0x773682,18,35),(0x6336dd,18,37),(0x3fbd3,18,43),(0x19a1a82,24,35),(0x57b43f,24,37),(0x595b2f,35,49),(0x3a8039a,35,50),(0x1bc73c,36,38),(0x1d0b71,36,43),(0x10b904,36,44),(0xbda3cb,37,45),(0xe414e3,37,49),(0x6c0f46,3,32),(0x691fd8,9,36),(71548,10,18),(0x3ecaf1,11,48),(0xdbf9a2,12,13),(0x76bf49,12,18),(0xcc958,12,43),(0x205aca,13,35),(0x187c91,13,36),(0xab812,13,48),(0xa4193,18,48),(26319,29,44),(0x70cca,29,45),(0x19f96,31,43),(0xe24597,36,46),(0x42b84,43,50),(0x666a25,45,50),(0x131b086,7,12),(55322,10,13),(0x2808f,12,14),(0x24d35,12,22),(0x7941ba,12,23),(0xd44aef,12,31),(14863,12,44),(0x1662bab,12,49),(648,13,44),(0x2e0c2,14,24),(2120,14,29),(0x37a3cc,14,46),(89678,18,32),(0x6d65c,20,36),(0x56ff1,21,36),(0x80852a,22,36),(22137,25,50),(0x3e2305,28,36),(0x40d276,29,35),(19486,31,38),(0x2f28a1,36,45),(4905,38,45),(0x2d534,38,50),(63038,41,50),(84936,43,45),(39688,43,48),(0xa2242,0,12),(0x26525,1,12),(0x8742e,3,10),(0x1575bb,3,12),(0x56597,3,36),(0x306c1,4,36),(67720,8,37),(0xfa91c,10,11),(0x1b5c9a,10,36),(0x846b6,10,45),(0x4e87b,10,49),(0x19e7a,10,50),(0x705d7e,11,12),(50976,11,35),(56805,11,36),(0x19e47,12,19),(82467,12,20),(0x2f89dc,12,24),(0x4dcdcc,12,25),(0x493426,12,26),(0x1ca27,12,27),(0xe332d,12,34),(0x1a79b,12,41),(35550,12,42),(0x3c000,12,46),(0x6ff0e,12,48),(0x1070aa,12,50),(28366,13,16),(50124,13,22),(1628,13,31),(0xd1b96,14,36),(5475,14,37),(1288,14,43),(1841,14,47),(61948,15,36),(19326,15,50),(0x18faa,16,29),(0x70c49,16,37),(4487,16,50),(0x4165c,17,36),(25698,18,18),(0x2af24,18,36),(11106,18,46),(80096,19,36),(1807,20,45),(46459,23,36),(0x49cc6,24,36),(39755,24,48),(0x4050c,25,36),(0x66617,26,36),(1510,27,37),(680,29,31),(0x1ba27b,29,36),(0x291ab,29,37),(26141,31,37),(0x10643c,31,46),(0x6f00d,32,49),(74471,32,50),(0x16b45b,34,36),(0xe16657,35,36),(11375,35,47),(0x227167,36,37),(0x60ba6,36,40),(4419,36,42),(0x1ce11b,36,47),(0xb8738a,36,50),(1295,38,48),(1395,39,50),(0x1f01d,42,46),(3770,43,49),(628,44,45),(3302,44,50),(33395,45,46),(39910,45,47),(0x39ee28,46,50),(15360,47,48)]
def sqs : List (SquareTerm 13) := [(86565,![1,-2,11,12,-6,-9,-7,10,4,-16,16,10,-11]),(0x2801e,![1,2,-6,1,2,3,2,-5,-6,8,-3,-2,0]),(0x1a764c,![4,8,-1,-4,-4,-3,0,1,-5,1,4,2,0]),(340,![6,-146,-31,146,35,172,-177,241,-255,150,-35,-256,181]),(6690,![6,-10,-9,-32,17,14,7,31,-29,31,-47,-64,32]),(0x5a9bf,![6,4,-5,-4,0,0,0,1,-8,6,0,-2,5]),(565,![22,-118,-36,-209,114,-95,273,41,-1,219,-143,-247,-36]),(24765,![29,25,21,-21,-32,-12,-41,51,-21,-31,33,6,17]),(460,![169,-81,-249,-44,128,-54,148,-207,118,1,114,224,-113]),(285,![184,55,-9,-22,-58,-170,-19,84,-7,-145,254,167,-52]),(210,![98,184,51,-173,-96,-178,31,-8,26,26,133,-23,-256]),(265,![111,-267,-152,-1,141,22,15,-56,56,56,119,139,-183]),(0x6c21e,![-1,1,0,0,0,0,0,0,0,0,0,0,0]),(41655,![0,0,-1,0,0,1,0,0,0,0,0,0,0]),(0x115c6a,![0,-1,1,0,0,0,-1,0,0,0,0,0,0]),(0x965a5,![0,0,0,0,0,0,0,0,0,0,0,0,1])]
def scale : ℕ := 1
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t47 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N47

namespace W22Vega13.C12.N48
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t48
local instance : NeZero t48.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x40898ec,0x112101011001,[.raw 2 0x35ddd7d 6 0x12f02012d02]⟩,⟨2,0x97436d8,0x1101211000,[.raw 2 0x3f5dd7f 10 0x12e0201310223020c06]⟩,⟨2,0x32f4514,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12d02012f0224022306]⟩,⟨2,0x15609cc,0x1111031000211,[.raw 2 0x1579ff5 38 0x12c01210b200b1d0c1601130a1201112e0e370c73151930192e192d012b012619253224320f,.diag 1]⟩,⟨2,0x4d95340,0x1000430121100,[.raw 2 0x1fab75f 42 0x1930192e192d012b01261925640c320f2c2b032901261e2103c21e03b81d0a1c0a1b141a03cc0d11fc15,.diag 1,.raw 2 0x2afaaaa 8 0x124020109010804]⟩,⟨286,0xe825e8,0x114101311002,[.raw 9 0xdf64cddbec99bb7dbedf6fcde6fe7 19 0xb31161204582b212a03b81f03b8166e15190b,.raw 9 0x1906416b20c89c2cb20b2594e270c8 42 0x9fb3206c3300c8e2e01842b29a02441bc2306cc1f03dc1e02ce1d04e41c4be40a41170b316f2d161206,.raw 7 0x604083020c0830204183020 9 0x18f2f6f2d04202d02]⟩,⟨2,0x1f4ff60,0x111031020011,[.raw 2 0x3579ff5 36 0x530052e05250a23031d011b010e050d0f111930192e192d012b012619253224640c3211,.diag 1]⟩,⟨102,0x254c01c,0x4110310000112,[.raw 8 0x788080808080808080808080e6 30 0x80c023230322e322d242b102a322301be1f141d01aa1601aa120a0e1917,.raw 7 0x731a379f31bcf9f3e63468d 8 0x333102332e660c04,.diag 8]⟩,⟨30,0x5abb134,0x1100101321000,[.raw 6 0x1c72491c91c73a724924 38 0x4320206a02e019c2c02982b1d29189c2702952602a22109d81d0bfa1a02c00f0c980d068717,.raw 6 0x1556bad5ad5cd556baeb 32 0xb320203903001962e03902d112b022a192702de23321f01a01d6e1664153217]⟩,⟨580,0x62cfb40,0x8701601514032,[.raw 11 0x3f77ef02e00bf7816fddfbbf77ef02e05e45 39 0x532021204058a2f07e52b04992a642127921f321c02e81a3217279216238a12320f320d018219,.raw 4 0x8883d88888888 36 0xf2e0f2d1d2c0191253a1e02a21d029c19061634143a1302a210400d0baa03061b052402,.diag 10,.raw 10 0x219866a56498da9506d1592ceea5a94fc 39 0x18c3202932e112b142a018c231a0e020d46304b2e462d462501962339101c0d018c0a018c0312,.raw 10 0x1e178672543999c9e17995579a729c9e1 22 0x1d1d1d181d12010e080531052e04c424381b3a14020b,.diag 305,.diag 305]⟩,⟨8,0x5580240,0x141301010021,[.raw 4 0x7793d9797f997 23 0x5320f2d05250a23061d020e020d050f01270424060306,.raw 4 0xd5597b5b55bb5 16 0x131032f012e042408032d0224020c06,.diag 6]⟩,⟨4,0x9831990,0x1000410131200,[.raw 4 0x7888888888c88 29 0x10c024b30032c032b0326462502211e1b021a1e151e11019602019617,.raw 3 0x3dab5964b6 39 0x1930192e01af2d072b0726192501fa24320702ac036413053205250a23061d020e020d0a0a0a0f,.raw 3 0x492f924924 8 0x124020109030804]⟩,⟨2,0x21c3694,0x1110210000111,[.raw 2 0x15f7fd5 8 0x131020c04012e02]⟩,⟨2,0x4e0dc60,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310223020c06012e02]⟩,⟨16,0x5b9b400,0x110110301200,[.raw 5 0x117be2f7c5f17fe31 32 0x130021d2c212b092a17260a2101821f0a175a163215321401be113c0e019619,.raw 5 0x174a6e94df374a6f7 23 0x73002642e042a0129642501c8231e1d1e1902de0c1911]⟩,⟨8840,0x4a86840,0x1007650111432,[.raw 11 0x398b41680c85a0b41680c8398730e62d05a0 37 0xa94300a942e04bc2b02b82a0a942510a01f18b01618b01204880e0513048824681f680d06,.raw 7 0x40810027c81020408102040 43 0x21902e01962d03b72c11932506b21f3c1e1bf41d1bb81906ee1606ee1228d8100ddc0d49a403051b3c2402,.raw 14 0x29d1b056c157abc98da746c1552bcbd12f4752fcbaec15 49 0x69d5302cab2f69d52e04972c03e32b3a2a0baa2504c41d1ae61801d3aa0c0515232c02a22516a22416a22374200de80e0c,.diag 2390,.raw 15 0x28be80490091ff462707fd10091ff43fe87fd0ffa20124024 32 0xc182eaa0c042eaa312eaa2e16de2402a31d02a31b028b1802a31402a3120211,.raw 14 0x1c958dae36bd56636b725636b725636b8dadc95725636b 14 0x9e22f10cd2d0418e22f11f72d04]⟩,⟨2,0x2f41b70,0x1111301020011,[.raw 2 0x15adff5 36 0x53205250a240a23061d020e020d1e0c0a0a14131930192e192d012b012619253207320f,.raw 2 0x2a7aaaa 8 0x109010804012402]⟩,⟨22,0x1136930,0x1000310101120,[.raw 5 0x8c630846118123d8 27 0x82d1024160306062c0126192503902301a01d0a0e460d32033211,.raw 6 0x1d8e38f37637638dd763 10 0x32d062404032f100804]⟩]
def pts : List (ProductTerm t48.length) := [(0x2530eac,3,38),(0x78bf818,3,43),(0x356f0038,10,49),(0x116604c7d,11,12),(0x3a7d7f8e,11,37),(0x9209964b,12,37),(0x54a6c148,12,45),(0x1cfce29a,13,37),(0x8ce96e,13,42),(0x1a832d2e,14,36),(0x16913fd,14,48),(0x913e2a6,16,37),(0x411b538,18,32),(0xc024836,18,37),(0x952572,18,38),(0x1a0ec30,18,43),(0x47725e9c,24,35),(0x14f7a74c,24,37),(0xc755b1e,24,48),(0x1d4d301a,29,36),(0xb04207d8,35,49),(0xbe3199,36,38),(0x1a781733,36,49),(0xd688bd6,37,45),(0x3fbf9b14,37,49),(0x1df7bb7,43,45),(0xf6976de,48,49),(0x3e8961f4,3,10),(0xd1c400,3,14),(0x1125943a,3,37),(0xee9170,10,18),(0x143eca56,10,45),(0x222c4d22,12,13),(0x33b9c67,12,16),(0x6aad7752,12,48),(0x1f1a3,12,49),(0x23d3b206,12,50),(79084,13,22),(0xa02608,14,23),(0x3f0a5c0,14,50),(0x7e890e,18,44),(0x253344,23,43),(0x1f46bb2,36,36),(0x1012dcd,36,43),(0x4c2ff2,36,47),(0x2108d08,44,45),(0x88fde16,10,36),(0x1cd630a,11,50),(0x125876,12,31),(0x2364cb2,13,36),(0x289c6f8,13,48),(0xae187c,14,18),(0x1a36776,14,45),(0x375f5e6,29,37),(0x1969be,29,48),(0x659da7a,29,50),(0x7c43c,31,43),(0x76e73f5,31,48),(0xb674ca,32,45),(0x10831174,36,48),(0x3eb1f,42,45),(0x122261e7,3,12),(0x9175a8,3,32),(0x1ff54,3,35),(0xac3e4,3,44),(0x6b72ae5,3,48),(0x3937620,10,23),(0x1a67254,12,14),(0x97820f,12,18),(0x64368b7,12,35),(0xd7104,12,43),(0x1d2a08,14,16),(0xf0044,14,24),(0x39490,14,46),(0x1c6f6,14,49),(0x35a4e68,18,35),(0x38662,18,50),(35590,20,37),(33840,20,43),(0x46fe42,20,48),(0x1762078,27,36),(0x1337894,29,35),(0x2d205c2,31,36),(0x8b3ee,34,45),(0x198923,36,37),(0x273607,36,39),(0xe63a2,36,44),(0xf091ae,37,50),(0x42a9d5,38,45),(0x1035d8,38,50),(0x1a2115,43,46),(0x36229d,44,49),(0x2772ed,45,45),(0x113fde8,45,48),(0xb576b,46,46),(0xc27491,47,50),(0x9800ce2,50,50)]
def sqs : List (SquareTerm 13) := [(0x90ff88,![0,4,1,-5,-1,-5,5,-8,8,-5,1,8,-6]),(0x1549aec,![4,2,-1,2,-3,0,-4,1,-2,-2,6,5,1]),(0x5d9a80,![7,7,5,-5,-8,-3,-10,13,-5,-8,8,2,4]),(32100,![12,-56,-33,-256,120,-82,221,22,-48,224,-187,-214,-4]),(13400,![22,-118,-36,-209,114,-95,273,41,-1,219,-143,-247,-36]),(60100,![40,1,-99,-22,24,-67,143,-170,78,37,100,191,-256]),(0x1a9190,![46,32,-37,-36,-2,-2,1,7,-64,45,3,-13,41]),(0x93b48,![47,13,-2,-6,-15,-42,-5,21,-2,-36,63,42,-13]),(34000,![164,122,-151,-90,6,-111,113,-164,-21,41,113,177,-62]),(29400,![169,-81,-249,-44,128,-54,148,-207,118,1,114,224,-113]),(0x1117384,![1,-7,1,-2,-1,2,-1,8,1,0,3,0,0]),(58800,![130,93,-6,51,-57,-105,-88,6,-2,-95,201,84,-75]),(0x13549fd,![0,0,0,0,0,0,0,0,0,0,0,0,1])]
def scale : ℕ := 1
def width : ℕ := 51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t48 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N48

namespace W22Vega13.C12.N44
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t44
local instance : NeZero t44.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa5b85c310,0x112101011001,[.raw 2 0x35ddd7d 6 0x12f02012d02]⟩,⟨33060,0xaf143f1b0,0x6510410301120,[.raw 16 0x79c886897c9379c879c87c93868979c88689353a7c93fdb78689 55 0x58d14018f1201898e0306029ef5317dd12c50fe2903fe942572e21f59a61e04b1a01d04b1a0192cce1304b1a01059a60d04bdea0b2819,.raw 16 0x424855d04248a5eea5ee4248b976b782cb0a7aec42484248b976 62 0x7fde2d602c019a2b03ae8a230c842001bfe61007c00f36d80e13c40d01c3a80a051504f13103edae2e13f72b0ca82a01b9c62327881f01fa1b2788120511,.raw 15 0x4f488127024f06e60dc8127024e7a42eff9e91024e049c093 24 0x18192240cf51d05f11b0cf5180807841b0cf5140cf51206,.diag 25510,.diag 30010]⟩,⟨104780,0x14731f7480,0x6101501413002,[.raw 18 0x1c108704225e7470421c108979d1c10870421c108704225e74979d35a54 27 0x3efc120238d62b19982a019db62701fbf01f01fbf0163efc0e050d,.diag 23535,.raw 18 0x2171e6a01a3d9379f91e7e485c79a806c05d1ce7ba9616171e8f64da806 96 0xb90833102e4eb300ab18d2e0798c12d01c7932b01bb9d2a06872910bf260681922402aab82003aaf01e01edf2192ede840b141b02f8823102e92b552903e6912732852503cdaa2342c8224af41c0db01958f01629c21302c4120196bc10041b,.raw 18 0x20a2a72932309f629bb23ba95c51ca4c828a9a3d7828aa57148c27dca4c 27 0x28f71d0a951b19c61828f712080399a6241ee21b0fb11828f71408,.diag 59990]⟩,⟨4560,0x1288679400,0x1807650141302,[.raw 10 0x330cc3308754bcc3300e0380e330cc330 32 0x7b62e02b02b722a048d240eec220bf01f0bf0160bf012051102932401980e04,.raw 13 0x123da68d345520a9091ed68d6a6a81540e0deb475a3 80 0x28a823102c9f13003b8852f31c32c0fe02b0cf82a06952634de2201a1dc1c03c3961819c61619c6116e1924f53101bd2c02912b2a2a30862502defd2401c2c42319e4200ee21f06c8100185ea0e1917,.raw 14 0x161e80020008002000800200080031d080020008002000 39 0x13e20c0201ecf530038bc12e0fe92c16942b06ab263fae1e3fae1d3fae1a3fb80f019e9a0d2815,.diag 1530,.raw 13 0xdf68d649f99a9ea47f546b1becdf66fb3faa4fd1ac 28 0x3a1d01be183a1464120811e82401aa1d01e41b261801aa140180120c,.raw 14 0x1f9781a6069c59e0697e5e0697e5e06981a5f977e5e069 10 0x692d0211e82f10ff2d04,.diag 210]⟩,⟨798,0x19fa2a1714,0x1000410131200,[.raw 11 0x3ac8a9151d6454759151d64548a9b29d6454 34 0x542d0205ca2c0aea2b0e8e2a13c32601d9b12534c02136921f36921636921101c813,.raw 10 0xd0cc330c28f63433034330048d0fbb30 65 0x67f431309f2d01852c04942b4a9c2429c81f29c8180ab21733fa0f4b1303db3101be3001ab2c0ab22557ca2301e420721e27981d01e41c721003a20e13a60d2d19,.raw 11 0x3f581702e6ce457eb02dfac0b816fd5fac0b 15 0xb2d01e424040b2f01ce0904ba0806]⟩,⟨16,0x66b941d00,0x110110301200,[.raw 5 0x117be2f7c5f17fe31 32 0x130021d2c212b092a17260a2101821f0a175a163215321401be113c0e019619,.raw 5 0x174a6e94df374a6f7 31 0x73002109b31332c402b182a332901be1f01821e02c016501503901302c515]⟩,⟨54520,0x2c4aec100,0x7610510401132,[.raw 14 0x2000800200037832208002000800200080020008002000 42 0x16d43116d4305ad02d1d802b0af02a0191801f09881d1b981c019180160191801224a00e051724a02402,.raw 17 0x1000080004000200010000800040002000100006897c0003a9f10000 16 0x5dd1030212dd2c12dd2919fb86010a07,.raw 16 0x269726972697e848b1342697e848ccbee848269726972697e848 69 0x6e8893106e889302186260da29f253febe12301a59e1e01a59e1601a59e121eefa7100482880e05a7a60d3317039d8b310bf3ea2e4dbd2b3cfa2a0293b22301a59e1b0a0d,.raw 15 0x5dbe8468bbb6a2a67285ddb08d2edf4234bb7cbbb5776c234 30 0x1c2922415a61d15a61b15a6180aa41402c9120c12ea240b821412dd1206,.diag 49585,.diag 42535]⟩,⟨2,0xac3d28b14,0x1111031000211,[.raw 2 0x1579ff5 47 0x3231082c032b012a0a215020501d461614145a12141002e80e02ac0c06d21b1930192e192d012b012619253224320f,.diag 1]⟩,⟨2,0x3f79ef0f8,0x1111041030211,[.raw 2 0x15a9ff5 32 0x12a052506210220021f021d0a0e3c0c32111930192e192d012b01261925320d,.raw 2 0x2a7aaaa 23 0x192e022c012b0326192532220a1c0a1a1e0d6413012402,.diag 1]⟩,⟨130,0xbbbabaf60,0x6101501410032,[.raw 8 0x7a7a897a7a897a7a7a7a8989fc 31 0x3120204c92b02ab2a0d290d2601822117ae1f01821a17ae160fb21202d413,.raw 8 0x808080808080808080c1808080 12 0xd2c0d29058a010a07410302,.raw 7 0x3145f18bbbc8b9229f7af22 36 0x7d31642e01962d0e2b092a01c82401c823321e5a1203c20b0a150f2d2d2728235a0a0209,.raw 8 0x95637c54cc9a639563779a9a63 26 0xf2f0524041d041b041805120c0f2d4b24011d011b011805140c,.diag 65]⟩]
def pts : List (ProductTerm t44.length) := [(0x12230e78bc,3,43),(0x17b8791e25f,3,48),(0x30b02cd2926,3,49),(0x49e83e73a44,11,36),(0x1709081ab1c,11,37),(0x9d150174a,11,42),(0x129d282fd55,11,48),(0x83af94de4,12,13),(0x767eba2e54,12,31),(0xcc2acfd04,12,43),(0xc8179f6cf,13,37),(0x2183941f98,14,18),(0x5a353fcc,14,23),(0xae410df58,14,31),(0x12dfe3c17c,14,46),(0x16e48c90aa,16,37),(0x17e16e12ab,16,48),(0x23fd68f1fc,18,29),(0x15b097179e,18,37),(0x23b834c86,18,43),(0x19071380,18,44),(0x14a791581b,18,48),(0x749a101395,18,49),(0xf5002eb30,20,45),(0x2376c4d08,22,24),(0x1264f1402,23,43),(0x5c24b38e6,23,49),(0x5d90c2e28,24,31),(0x53c03e2308,24,36),(0x37e68f7ade,24,37),(0x2331442e9,24,43),(0x37fd6bc37d,24,45),(0x615258bfc0,24,48),(0x8f7b271df0,24,49),(0x1444ab5bf0,27,46),(0x2946215e75,29,37),(0x5b6f879428,29,46),(0x112037008d,29,48),(0x3578c262d1,29,49),(0xaf83d3a1d,31,37),(0x143ae734bc,31,49),(0x25bbbfd818a,36,36),(0x959043fe6,36,44),(0xe385ac632c,36,45),(0x129f56d2836,36,46),(0x1e0fd1ca09a,36,48),(0x1b43f36672c,36,49),(0x3516e6b612,37,47),(0xbcade34d,42,45),(0x9b3107ce3,43,45),(0x1b2124748,44,45),(0x539d1948bc,45,45),(0x1a5b3bc890,45,46),(0x17b793bd459,45,49),(0x78504eb824,46,48),(0x5f21856a35,47,48),(0x494805e13e,48,49),(0x1493f2333c,3,12),(0x1495d83a930,7,12),(0x18bd3a66ac,10,18),(0x5c7a6a04,13,48),(0xa230e5170,14,37),(0x13c49f0126,14,45),(0x2cf98,18,42),(0x1af9c4e9f,20,49),(0x20acbfb22,24,35),(0x78fa4c1a,24,42),(0x1d402c1ab,27,37),(0x28d4ed9cf0,29,36),(0x583f66b2,29,42),(0xdaffaa01b,31,48),(0xc37fd2613d,36,37),(0x3786f512d,3,37),(0x1caaa858b,7,37),(0x2bfd4dc,7,43),(0x2a2607dad2,8,37),(0x60657f51e,8,48),(0x1083493ffc,8,49),(0x1fb4ff3ec,11,22),(0x65669745b1,12,37),(0x640fd11a,12,41),(0x18c965b4a0,12,48),(0x501787a,15,48),(0x10b1c4998,16,16),(0xce5528f4,16,36),(0x15baadac0,17,48),(0x7211b490,20,37),(0xee392768,23,37),(0x101a8cab2,24,39),(0x883046d0a,27,45),(0x38540a2d,27,49),(0x1c55b250,29,44),(0x1110fec236,37,48),(0x109ccdbc,38,45),(0x2be2a3d0,38,48),(0xa187c49,44,48),(0x3650ee6f7,48,48)]
def sqs : List (SquareTerm 13) := [(0xff4555c770,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0x4d969ed750,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0x2fe9feb906,![0,0,0,1,0,0,0,0,-1,0,0,0,0]),(0x40bd3d0ae2,![0,0,0,1,0,0,0,0,0,-1,0,0,0]),(0x3c5bb561ec,![0,1,0,0,0,0,0,-1,0,0,-1,0,0]),(0xe6c22b53dc,![1,-1,0,0,0,0,1,0,0,0,-1,0,0]),(0xa4e64f9eea,![0,0,1,0,-1,0,0,1,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t44 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N44

namespace W22Vega13.C12.N27
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t27
local instance : NeZero t27.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨1140,0x115bbcd470543760,0x1000410131120,[.raw 4 0x7ccc77c2727cc 39 0x9832e712c04ce2501e21f07881d07921901e21601e2120ae01003c40d11d4030a17011d010e04,.raw 11 0x1edbfb7f69fb0a3db7f4f96613e47b6fedfd 79 0x7d3004c5d22f18812c222b17b02604c3d825641f019ec21803d6bc17321103d6ee0f01be0e02a20d04921b03db30132c132612c725258e2302fc2001be1e17cc1d04ba1c01aa0e0dae0d07b60b1419,.raw 11 0x3da8730e67bf317b50e5ed3da7b4f6a1cc39 20 0x29d24131804029d24391d391b2618391439120c]⟩,⟨2,0xe4e2fdede3e2508,0x101101211001,[.raw 2 0x375dd7d 10 0x128020b04012f020a04]⟩,⟨2,0x8184a47b0a17810,0x1110010201110,[.raw 2 0x15f7f57 17 0x12f020b020a020308192e012b012a1907]⟩,⟨18,0x48515f44a412b10,0x6514031000211,[.raw 5 0x1149d7979f39ce4e7 43 0x1e1302b2c112b01fa235a1f501e03ae1c321b281507de0e02c515052f0a2514240a2206200c180212050f,.diag 10,.diag 14,.diag 16,.diag 8]⟩]
def pts : List (ProductTerm t27.length) := [(0xc357b8747ecce180,3,12),(0x378e059a91bb59a8,3,14),(0x2d01a00fad0a30d0,3,15),(0x1bbf05f154188410,3,24),(0x24df5592b762720,3,43),(0x264232c05334414,7,43),(0x335be8204d99e62c,8,47),(0x3d27b13c61525978,11,16),(0xb0251b82af0d0ae8,11,18),(0x1bb511712e54a8b8,11,29),(0x53c4ff9666e40330,11,31),(0x3c4a9e14c0f4020,11,43),(0x95b8b8f31d994f7c,11,48),(0x65189516ce3a320,12,31),(0x82288e3d7b1538ac,12,47),(0x2b5cf64e89c8450,13,18),(0x3d60459d701978,14,23),(0x1a3c8ec493fe7f8,14,43),(0x263f9f7c0d041df0,14,46),(0x1731a896a3bce154,14,47),(0x31b5e96c2b50fb0,15,16),(0x18ae492446562244,16,37),(0xeb54688479e114,16,38),(0x41e8b365446118,16,43),(0x29a657fb5147a94,18,43),(0x3dbfe2bb2d02b728,18,46),(0x149c1a74e5a55288,18,48),(0xf960950e3b5760,20,38),(0x1bcefb57a2f7f7f8,20,47),(0xa62b4e0bc71c5d2,24,28),(0x1e1b202e2cfab8f,24,38),(0x24df93e233f373c,24,43),(0x4c75b3433c909f1c,24,47),(0x13e299586865a3b5,24,48),(0xbf5fa6f1bd1a19c,27,48),(0x18f737bada84904,29,37),(0x49302040367f0c,29,46),(0x1e5194d91842694,29,47),(0x2015f1aaa3e2a9e4,29,48),(0xbfb275fbcecbdb0,36,37),(0x578b67ca53ecd9bc,36,46),(0x849a29ba5250d1ce,11,11),(0x5fb27b41d970780,3,13),(0x3b1e6e94276cfa10,3,16),(0x1b1e13d90893a3e0,3,29),(0x58ba9f76eb34a20,7,18),(0x7a034124664238,7,34),(0x5c337a2e7191560,11,34),(0x8bb04131006c92e8,11,36),(0x3583cd173679d0,11,42),(0x5e2c0a7164f60a8,13,34),(0x98e8a1a9e02d980,14,14),(0x42fdd549142fbc0,14,18),(0x1bdf886aa84d0a8,14,22),(0x14afb986ce04880,14,45),(0x6cd1d77b9fd008,15,31),(0x611618990557fe8,16,47),(0x2566609f188c35e,18,24),(0xd071df3228cf6a8,18,27),(0x3748cc93f2c6f98,18,37),(0x111bf69b4ee9f90,22,24),(0x136eca0020cdf02,23,24),(0x264232c05334414,23,48),(0xa3a1d788c36fb58,24,31),(0x9946413508274d0,24,46),(0x14a40e0e4b0f5f8,27,28),(0x2a2e2b06ebec98,27,37),(0xbbd6d0a5152d78,29,31),(0x174d47c3033493c0,29,34),(0x126c4d443baeec00,31,36),(0xad24c027fba0f4,31,38),(0x3726e185b0cc54,31,43),(0x188aa58ed0ced158,36,47),(0x45ad452aedda384c,36,48)]
def sqs : List (SquareTerm 13) := [(0x5356e80ceebfcd30,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0xb0d148adb857d7a4,![0,0,0,0,0,0,0,0,1,0,0,0,-1]),(0x79b564430f19f7cc,![0,0,1,0,-1,0,0,1,0,0,0,0,0]),(0x17e95fb83400a8c8,![0,1,-1,0,0,0,0,0,0,-1,1,0,0]),(0x643bd8f1bb78958a,![1,-1,0,0,0,0,1,0,0,0,-1,0,0])]
def scale : ℕ := 5
def width : ℕ := 86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t27 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N27

namespace W22Vega13.C12.N28
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t28
local instance : NeZero t28.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e825ea88bfeaf0,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117012e02]⟩,⟨2,0x85042e47d9d6320,0x1101310002,[.raw 3 0x4924924d24 9 0x12b012a1905020302,.raw 2 0x3f5dd7f 31 0x12e02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x221de075452e6a0,0x1101211000,[.raw 2 0x3f5dd7f 31 0x12e02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨1140,0x1a2fcf2c48951cc0,0x1000410131120,[.raw 4 0x7ccc77c2727cc 39 0x9832e712c04ce2501e21f07881d07921901e21601e2120ae01003c40d11d4030a17011d010e04,.raw 11 0x1edbfb7f69fb0a3db7f4f96613e47b6fedfd 57 0x29dad2f0be72c122b0bc226029cb025321f4dca1801e6e41701e6e40f500e01820d01fa0c0284195f25029d23262001aa1d120e4c0d5f030e,.raw 11 0x3da8730e67bf317b50e5ed3da7b4f6a1cc39 20 0x29d24131804029d24391d391b2618391439120c]⟩,⟨2,0x36572bea8cde528,0x111101010021,[.raw 2 0x355ddfd 25 0x1290a21201d051c051b051a05140511050d6913012f020304]⟩,⟨46,0x906bbb9f436fd34,0x1040310101120,[.raw 6 0xdc5bc5737137b34dc71 53 0x3952f03952e642501dc240221781f261d7a162c1401a2102a0d04d80c320a281b192f372e012b1e250a23181d0c0e0c0d6e0b0513,.raw 7 0x3c8d1a3607919e3c78f2346 20 0xa24021804018224171d171b0318171417120a0d,.diag 22]⟩,⟨2,0x670dcb8318ba6f4,0x1010010201110,[.raw 2 0x1df7f57 17 0x12f020a020306192e012b012a320b1909]⟩,⟨450,0xc7351a07e042a00,0x7610510403112,[.raw 6 0x20820820e60820820820 23 0xb2b062a19253224321f0a1c3c163c120a0e0213190702,.diag 395,.raw 9 0x18188c7abd50c757abd5250c463d5 36 0x1aa2f37231010050f050e050d02bb0b02bb0a02d4031210b42e4f2b542a7d25321c0a0b,.raw 6 0x2cb0eb2c3acb2cb0e3ac 18 0x3c2242d1d2d1b2d182d142112020d061202,.diag 420,.diag 445]⟩,⟨120,0x81fc60f3c03e880,0x6511041000312,[.raw 8 0x7a7a7a7a897a7a8989897a7af2 32 0x30e0201c92b512a02f72801e12705ee2405ee2207c01f07c016089a12018213,.raw 8 0x95634a4ab37c4ab3b3b3c24a4a 41 0x192f192e012c1925141c0a1b2a0e320a02117d2f032a112602c52503f42401fa220a203c1832120a13,.diag 70,.diag 95,.diag 45]⟩,⟨20,0xcac95b17d533b80,0x111401310021,[.raw 5 0x1a318c6d1b46d6b46 25 0x2291421401d0a1c0a1b0a1a0a140a110a0d15130a2f140304,.raw 3 0x6276c76d89 29 0x1962f012b01290196230a210a1f0a1e501c1415141314101e17011802,.raw 6 0x1e8e37b27a379e79e8e3 14 0x118020a24011d011b011401120a]⟩,⟨4200,0x10d75d8e380c7e00,0x6001540111302,[.raw 12 0x5d0b48b485d088cb48b4831431488cb48b48b48 27 0x1af2e382b152a02de2402de220298160298120e02981f018c0e04,.raw 12 0x925a2eaa63d0114a1aa2e68c614114ec0aa6a2e 62 0x2fa2a05a02601b79a2502de2414e42003c71d27d31b1cdb182bc7142fa712141515ff2f672b03862407b62308862001c41f701d0d8a0e4e0d03e00a0415,.diag 1190,.raw 13 0xe2c95f4919c59e947164af9c58ea471638b248d2be 22 0x1d21818140410b42401d21d01d21b01ba1401d2120a,.diag 2835]⟩,⟨6300,0xc85c63c320861c0,0x8716514000312,[.raw 13 0x10598f741660b360882cc7ba8e6a1ea39c1660b3d0b 32 0x3d2b511601d20e06048d2e2e2b3f2a089a24089a2206c81f05a61606c8120211,.raw 14 0x15e17a8544c51325a45131ea19ce718e9ce6ce85131ea1 49 0x511b04911406f80e063bc92f41d02e05812b04832a03cd26018aa4252be0242b902008e01f13a6180f8a120183a00b0a19,.diag 2845,.raw 9 0x1a2d103745a206e8b45a2d10341ba2 22 0x18ce2402bb1d02bb1b02bb1802bb1401ea120c511202,.diag 5895,.diag 2845,.diag 5490]⟩,⟨160,0xff1747088d68800,0x101401311002,[.raw 9 0xf18040201008040201008040201a0 27 0xf0c021930192f192e152b0b2a19256e1f141c64165a120a0e0a17,.raw 8 0xe724c43838d824d83838d8c424 52 0x687300def2f12952e1f2b0b2a06872503fe1f01c81d07fc1c059e1203fe0e189c0b321903902f022b022614144b0c05bc0a050d,.raw 9 0xf886431f1987c431f0f87c3e2190c 16 0x418025024081d081b0418081408120c]⟩,⟨10,0x103103acb113cc0,0x1013010200110,[.raw 4 0x3d37d3dddd33d 27 0x22f032d0a0a06142f192e012b0a240a230a1f081c0a12320b0a13,.diag 6]⟩]
def pts : List (ProductTerm t28.length) := [(0x7c177591666cdf8,3,20),(0x12209248f4050bc0,3,38),(0x1ad7aed243ce5520,3,47),(0x19b268c51bd0b1130,9,47),(0x9e08112ab11b2928,10,11),(0x410c201a6b07b730,10,48),(0x1244ecfd9f845df10,11,12),(0x1d783d8ff9904078,11,32),(0x82d16a04c1dec798,11,37),(0x3f89150ad3dec95,11,43),(0x5e6bbe2f6e67c16,12,14),(0x26b0172153d3f18c,12,31),(0x59ee885972d839c4,12,35),(0x1a49cb0de08903885,12,37),(0x1e5dc2bbcb8e8ba0c,12,47),(0x980a55a8bc3e24ae,12,48),(0x134484c373b30110,13,18),(0x6911a7f607a5058,14,18),(0x11d97be90e5001a0,14,46),(0x13110052652d012e,14,47),(0x483fbbf67b7124,16,38),(0x2abbac7743e4627,16,43),(0xb279b007cdb7330,16,47),(0xc31a5bf6f49164,18,43),(0x2c7b2ce060ebabd0,18,46),(0x31920326f3e0c78,20,38),(0x543ea3f905b8c08a,20,47),(0x38790885be852e8,24,32),(0x103d6ba785badd4,24,38),(0x22aaea84c771c48,24,43),(0x30ec4830ee43d648,24,46),(0x328c74f51eca5762,24,47),(0x309a63564764480,29,32),(0xa4b6f0ebbd2b48,29,37),(0xbf655f2d687fc8c,29,46),(0xedad5e6c767ce4,31,38),(0x55b41079469122f4,32,36),(0xa79e059f7c2e394,32,48),(0x4917a6ad5f6fcba,36,38),(0x37f9bab5841df4f4,37,48),(0xaf8fed633c8a12,43,48),(0x19224fb0e43b2822,3,12),(0x16dae555ad5e136b8,7,12),(0x15fe6a0b11d668d0,3,22),(0x507af83e48d4e3c,3,42),(0x1dc3b58ed32e0c90,10,16),(0x83ed4a4636fd484,11,14),(0x18275c7315430818,11,36),(0x1d1000e837fe14,13,43),(0x4d3b1091b8cd6a8,14,36),(0x852ba0876477c8,18,38),(0x2c4058556b38ee6,29,47),(0xbaf6d522601ec,31,47),(0x1720fd0f41a54d14,36,46),(0x2bd06389ccd1f96,47,48),(0xcdfce8b0a84b1b,9,43),(0x1b6a9b1baf442f,12,38),(0xb0160bbec6b354,12,43),(0x40daa2ae1ffeea8,12,46),(0x762154713b8dc0,13,14),(0xba6765f3340,14,14),(0x96ceba5b6070af4,28,36),(0x1b802b998581c,29,43),(0x1a3de8de48525398,35,36),(0xb056f6263ec96,8,47),(0x68c36bae5aace4,9,36),(0x4cc0a3016d79cf9c,11,47),(0xe011741dfbd1e,12,13),(0xe2be55756e28,14,38),(0x13c396f43c5750,16,32),(0x47687a69bcb644,18,37),(0x5d9929fabf94a2,18,47),(0x10dd4e57839419,20,43),(0x19be0bdf41609a,36,44),(0x265e13e940610,43,46)]
def sqs : List (SquareTerm 13) := [(0x21608d642c345cc,![1,-1,-1,-4,3,-5,7,-3,0,8,-1,-5,-1]),(0x244bbfff73b3e50,![2,-7,1,5,-1,5,2,1,-6,7,-7,5,8]),(0xb9f8af3399e4,![130,-67,24,85,-160,184,-92,256,-224,201,-67,-161,-10]),(0x3c177d2cc4ebc50,![3,-8,-2,-7,4,2,5,-3,2,5,-8,-2,-1]),(0x8871633a92a8,![82,-256,-87,-239,143,76,166,-89,77,168,-256,-50,-26]),(0x170a7f091368d64,![3,8,-7,-4,0,-3,1,-4,-1,8,8,-8,-3]),(0x2c06d8bd1987c58,![1,2,0,-8,-3,1,-1,2,-2,-1,2,4,1]),(0x91794bc065e12cc,![2,0,0,-1,1,-2,0,2,-3,4,0,-4,1]),(0x112895287c1a25c,![7,-1,-1,-2,4,-6,1,8,-14,16,-1,-15,3]),(0x5e710f03a8ab308,![2,0,-5,-1,4,-3,6,-8,1,5,0,4,1])]
def scale : ℕ := 1
def width : ℕ := 85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t28 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N28

namespace W22Vega13.C12
open FlatCases
theorem solve15 : AffineWireTree.Solves t15 goal := N15.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := N16.conclusion
theorem solve7 : AffineWireTree.Solves t7 goal := AffineWireTree.combine t7 l7 goal solve15 solve16
theorem solve31 : AffineWireTree.Solves t31 goal := N31.conclusion
theorem solve32 : AffineWireTree.Solves t32 goal := N32.conclusion
theorem solve17 : AffineWireTree.Solves t17 goal := AffineWireTree.combine t17 l17 goal solve31 solve32
theorem solve33 : AffineWireTree.Solves t33 goal := N33.conclusion
theorem solve34 : AffineWireTree.Solves t34 goal := N34.conclusion
theorem solve18 : AffineWireTree.Solves t18 goal := AffineWireTree.combine t18 l18 goal solve33 solve34
theorem solve8 : AffineWireTree.Solves t8 goal := AffineWireTree.combine t8 l8 goal solve17 solve18
theorem solve3 : AffineWireTree.Solves t3 goal := AffineWireTree.combine t3 l3 goal solve7 solve8
theorem solve35 : AffineWireTree.Solves t35 goal := N35.conclusion
theorem solve36 : AffineWireTree.Solves t36 goal := N36.conclusion
theorem solve19 : AffineWireTree.Solves t19 goal := AffineWireTree.combine t19 l19 goal solve35 solve36
theorem solve37 : AffineWireTree.Solves t37 goal := N37.conclusion
theorem solve38 : AffineWireTree.Solves t38 goal := N38.conclusion
theorem solve20 : AffineWireTree.Solves t20 goal := AffineWireTree.combine t20 l20 goal solve37 solve38
theorem solve9 : AffineWireTree.Solves t9 goal := AffineWireTree.combine t9 l9 goal solve19 solve20
theorem solve21 : AffineWireTree.Solves t21 goal := N21.conclusion
theorem solve39 : AffineWireTree.Solves t39 goal := N39.conclusion
theorem solve40 : AffineWireTree.Solves t40 goal := N40.conclusion
theorem solve22 : AffineWireTree.Solves t22 goal := AffineWireTree.combine t22 l22 goal solve39 solve40
theorem solve10 : AffineWireTree.Solves t10 goal := AffineWireTree.combine t10 l10 goal solve21 solve22
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve9 solve10
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve11 : AffineWireTree.Solves t11 goal := N11.conclusion
theorem solve29 : AffineWireTree.Solves t29 goal := N29.conclusion
theorem solve45 : AffineWireTree.Solves t45 goal := N45.conclusion
theorem solve46 : AffineWireTree.Solves t46 goal := N46.conclusion
theorem solve30 : AffineWireTree.Solves t30 goal := AffineWireTree.combine t30 l30 goal solve45 solve46
theorem solve12 : AffineWireTree.Solves t12 goal := AffineWireTree.combine t12 l12 goal solve29 solve30
theorem solve5 : AffineWireTree.Solves t5 goal := AffineWireTree.combine t5 l5 goal solve11 solve12
theorem solve41 : AffineWireTree.Solves t41 goal := N41.conclusion
theorem solve42 : AffineWireTree.Solves t42 goal := N42.conclusion
theorem solve25 : AffineWireTree.Solves t25 goal := AffineWireTree.combine t25 l25 goal solve41 solve42
theorem solve47 : AffineWireTree.Solves t47 goal := N47.conclusion
theorem solve48 : AffineWireTree.Solves t48 goal := N48.conclusion
theorem solve43 : AffineWireTree.Solves t43 goal := AffineWireTree.combine t43 l43 goal solve47 solve48
theorem solve44 : AffineWireTree.Solves t44 goal := N44.conclusion
theorem solve26 : AffineWireTree.Solves t26 goal := AffineWireTree.combine t26 l26 goal solve43 solve44
theorem solve13 : AffineWireTree.Solves t13 goal := AffineWireTree.combine t13 l13 goal solve25 solve26
theorem solve27 : AffineWireTree.Solves t27 goal := N27.conclusion
theorem solve28 : AffineWireTree.Solves t28 goal := N28.conclusion
theorem solve14 : AffineWireTree.Solves t14 goal := AffineWireTree.combine t14 l14 goal solve27 solve28
theorem solve6 : AffineWireTree.Solves t6 goal := AffineWireTree.combine t6 l6 goal solve13 solve14
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C12

namespace W22Vega13.C13
open QuadraticCertificate FlatCases
def t0 := roots 13 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,1,-1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l2 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
end W22Vega13.C13

namespace W22Vega13.C13.N3
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t3
local instance : NeZero t3.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x13197aa,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020c04012f02]⟩,⟨400,0xdf357b,0x4111001030211,[.raw 7 0x356ad5ab56ad5ae7ced5ab5 32 0x642e0c2c052b0196240196227820281f7818281550120a1001960e0319012d02,.raw 9 0x1832190c87d3e990fa7a1d0f4c8643 49 0x172d022c078423142002fc1d1416141201b40e280d02ac0c0515032d082601c8250cc02406a02302c018500e0390070511,.diag 80]⟩,⟨2,0x1294b26,0x1100101111200,[.raw 2 0x17dd57f 34 0xd2d022c09e22404d82314200a190a17141201fa110a100a0f018c0e05a319012e02]⟩,⟨2,0x6eef08,0x1100101111002,[.raw 2 0x17dd57f 32 0x172d022b119824089a2314200a1f14190a1503e0121e1001e60e099717012e02]⟩,⟨176600,0x29ed61,0x7610510401320,[.raw 18 0x1d96076581a922b2a59a9226a48aca966a48aca96062f8fe3cec052fad4 42 0x1f72d06eb2c13a61e13a61460be1005c0a6030c07a02c06af29309f2560be1d60be1913a61313a60e0e,.raw 19 0x40bbb8177702eee05ddc0bbb8177702eee05ddbd6697acd3af64e05ddc0bbb 51 0x2912d0202d8f62e29b22c15992b02bff62402bff622039df4200189fc1f039df4180189fc150293f81249fe1003ddf20e0319,.raw 18 0x1c9cd69e7d3945790ae33774e516bf4fcfa9e528594a15e42b790ae8f11 52 0x6ead2e06eb2906eb260297d823029df8220dd61e36d8100e06eb2c01c5a22802d5e6240393f4230dd61539e8120ac60e60be0610,.raw 18 0x2656870d31b8f2a79c370986e3c9c34c995a26568995a1b8f26e3c9c34c 34 0x3dfd82404921d44fe1b0492180492140a01d2942440ec1d40ec1840ec1444fe120a,.diag 0x208e6,.diag 83100]⟩,⟨29000,0x5778ae,0x6501401310021,[.raw 15 0x31c47789171180b3bc48b88c059de22a62feb195a32b43016 44 0x1922d06aa2c04d42950801d50801914801338d21064800c05110a802e162d01a22c04801e04d6107ec8030c,.raw 15 0x562fb64b658de60c0bdb2c6d9b7fdabc217842e6fdcdf9a1b 48 0x5f2f1d882e01a22c1f822846e42450802302a4150cf4121002b12f01a22901a22636882311e82201a41e20140b901010,.raw 15 0x3d2b41b365f4d42fc23b2fa8365e95a0d97a5765f6cbebd2b 29 0x1ca92f2bfe240baa1d0baa180baa120baa0e0c1ca92e7df8240baa1406,.diag 16610,.diag 13190]⟩,⟨396200,0x8058bc,0x7610510401320,[.raw 20 0x7667a7667a6cbfc9869e7667a6cbfca211c7667a943d2689306cbfccd7a49869e 53 0x19abf2e08ed2d0297ba10061efa2c08f41f46da1e02b5c41d02b5c41908f41608f4144fce121e8a1008f40e02b4fe0c08a4c60318,.raw 20 0x8854a8854a8854a8854a8854a8854a8854a8854a6276e6276ee90f28854a8854a 49 0x189e2d025afbae2e2ddb2c2ddb2b01a48996244eefda2303c98e1f04eb881527faba1103c98e0f0fe3920e06a9e20b0917,.raw 19 0x3daad99c12e7f8e6704a227173fc6d425f059cd08d36756ee7f8dcff1d6dff 54 0x3e2cf2f0babfa2406fbb42317c21e0198ca1501a1aa140c03e6dc2f22cf2b02ad2609d6d6230bf5e42217c21317c21202ab920e0211,.raw 20 0x78bed90ed76090382be3cf79f6090390ed790ed7a91c190ed7609036090378bed 38 0x382f52e08c5e024019ae214019ae20e080382f52f09cbde24019ae21d019ae218019ae2120a,.diag 81200,.diag 0x3b376]⟩,⟨2,0x7178f6,0x102101111000,[.raw 2 0x37dd57f 8 0x12f02012e020c04]⟩,⟨1320,0x959f52,0x1706540111302,[.raw 11 0x4d89b13626c1e0a0b360f03706e13626c4d8 44 0x181a62e712d1b2b09c92805a32502a0a4240181a623139222028e1c028e1635ea121e17082d01980e2d0706,.raw 11 0x4d8a514a0284d89b17c2082805015e294528 31 0x4c42e0c2d01c822101801e8110a282509882403e023102001980e01c8060c,.diag 115,.raw 12 0x7e08308308a8c407e08307e07e07e07e0830830 20 0x1c82410180403cc24421d421b3218421442120c,.raw 12 0x3dc79c864cc479c86479c79c79c79c864864864 16 0x642f09880c0403e02f04c42e01a00906,.diag 200]⟩,⟨276850,0x7dd592,0x9870610501432,[.raw 16 0x5fc65fc65fc65fc65fc65fc65fc65fc6f242f2425fc65fc65fc6 36 0x1eab02e03f2862401eab0231da62205ee1b05ee1563ce1234de0e0d80ec001205ee2d02,.raw 19 0x341c8911790aa6245a3459aa683913a5a9895b4e96a33190b86c319294e96a 46 0xd942c5e92235d901925d4140183e6100aa3d0030c0d942c07be2901bca42401a9ba1d4caa1912ea0d01bca40b0e,.raw 20 0x7f9d07f9d07f9d07f9d07f9d07f9d07f9d07f9d07f9d07f9d0c3342815f0815f0 49 0x1902602089da92e01b2d42c2a912b09effe2003a5aa1f09effe1803a5aa1506cad41103a5aa0f09effe0e35aa96000917,.raw 19 0x3374766e8ecdd1f00f698e4766e8f3811f74afc58ed72ebee5d7e2c76d7a93 52 0x3ec290bcb2606d28024028eda2273ee100a028eda2f04c3a62e0fb72c0381df2813a7be234db61d4db6196ca41501e7dc120213,.raw 20 0x8470e8797279bc47b5f0c5b32790a2879728470e86e508470e790a279bc47c306 43 0x1b6b62e4ace2404ba180fda140801b6b62f03bfa2240fda1d0ba0180fda120fda0e029eaa0c0c9ac00810,.diag 0x34580,.diag 0x209ae,.diag 0x38306]⟩,⟨43400,0x4951c8,0x7601501410321,[.raw 15 0x53de774d4f7933853dea7bc38e29ef328cf0654f7a9ef0e38 38 0x3b22c189c2309d81f21f41d21f41909d8120fde1004ec0e48d4031201ba2d09d81412961006,.raw 15 0x36556caad955b2ab6556caad955b2ae247c48ed955b2ab655 55 0x7f5ef2e4acc2c0e992b128694240592fe2307e0982205e9f820018dfa1f38be1b05e9f81801c6b81504dbfe1208b4960e161b01e12d02,.raw 16 0x79155e8fab294fb78441ab2971a9cf4b45857f05ab29ab2971a9 49 0x184cf2f4a9c2e05812b06bf2902f8fa2301bf822240f61240f611051119852e0184e8247aac230a821e07d2150cfe140c,.raw 16 0x750675069f687ec0c6509f6875067b4650e47b469f689f687506 32 0x689c2410fa1d10fa1810fa1202c00e0a06a02f06a02e4de8240eba1b10fa140a,.diag 36660,.diag 23670]⟩,⟨21800,0x63a6b3,0x7610510401320,[.raw 16 0x7c65784b711192db76bb71118ec1820f8ec14ee37111c6398ec1 43 0x572d04c41f02f21408fe1002a20e2dda030c01cb2c0baa230fee1d0fee1901d21402ac1302981206f01010,.raw 16 0x827e827e827e827e827e827e827e827e772a772ad7a6827e827e 48 0x3a2d0203cdaa2e08be2c08be2b05bf902402dfc82328f82040b01f28f81814bc162bf41501f8f4112bf40f6fa00e0b1b,.raw 15 0x32e551decb96048d2ed65cb544f0e2cb1d963acb95972d513 42 0x6eb2f01af2c01af2901af2663ce235284220dd61008b80e1a960b021322972829822419b22303fe1508,.raw 14 0x24429108ef8d2abe6e3be2442910b98c9108ef83be2442 23 0x4bb22408c21b08c2140609e22408c21d08c21808c21208,.diag 17050,.diag 13450]⟩,⟨136400,0x67be9e,0x1807650141302,[.raw 14 0x27909e427909cb27f49e427909e4279014c05309e42790 41 0x483d02e09d02d01b02622b0250886bc240483d02306f01f06f01601d5901267900e1401b029642404,.raw 18 0x1fe07996f6881d7f81d3c158819f0bf34f1e5819d68ff6efd3a2076881d 56 0x1a6cd2e01b02c01b02b02e5263ed92502cd9a2402ccb6220af82034b61850b2111467db25322329be200de01f0de01576fe0e0287d6060e,.raw 18 0x20f3683cda0f3683cda0f3683cda0f3683cdbdee27284a0f3683cda0f36 36 0x2e22d0202ae2d2ad02c0ad42b069f9c280ad4266ac81d6ac81903aaa00f02bfd80d0313,.diag 44300,.raw 18 0x1e4448a66a299a79113f91479112299a79111e44479111e4448a66a299a 24 0x1bde18020494e82435a41d35a41b19c61835a41435a4120c,.raw 18 0xfc876f85641ebc46edbe15907adbe156f855be156f85641eb907ae41eb 25 0x2c5802f01c1952e088d8e0c0601cfe82f02d3d32e1cc20c06,.diag 42550]⟩,⟨90800,0x446193,0x7610510401320,[.raw 18 0x1d1a474691a54e9a409d1a46953a955874692690269539a54ec1ffa6902 36 0x2cab2e01e32d4ea41006078c2c0ab21e46f81d46f81911de1233fa0c24dc06028a820310,.raw 18 0x21c0f8703e1c0f8703e1c0f8703e1c0f8703d9c85672177ebf8703e1c0f 36 0x58d2d0201cc882e03b1d12401cc882319c122058d1b058d1556dd112df50e0293df0212,.raw 17 0xb140bb102c50162815d2058a032903cd41762097e82c5016280f790 36 0x5ad02332d0151c90145ad006087ec82f02e82b01fd902401a2c02301cb9022018cd00b0c,.raw 16 0x9739b5b15c0bfb07e6855c0bb5b15d05b5b15d055c0b5c0bb4b7 35 0x3a9a2f3b972e03b2b02423bc14087d2f26d62423bc1d0be61b23bc1823bc1217d60e0e,.diag 6100,.diag 64300]⟩,⟨570400,0x526653,0x1117061540312,[.raw 21 0xfe0607f0303f8181fc0c0fe0607f0303f8181fc0c0fe0608381041c081fc0c189480 41 0x5e0290210eca02e28a02d05e026018fe02521d8c02410eca0231ce01f1ce01606fba01203afa00e14,.raw 20 0xa56655c7035c7035bdd5eeef5a56655c703a5665a5665a5665a56653718d3718d 44 0x3d8bb2e2f882c04cca4250998c82301b9a8200299d21c01bcfe1205bea20e1017f32612b1902403d2fa1806,.raw 19 0x33e153fd1a7fa359f0a858df67c2a7fa3711a5e234bb271764e2e2a01c5403 64 0x1d2cc2d01d2cc2c01d2cc2b09e6f8290897852601a288f62461a7f82120b4fe1d5ee3be185188fa0d231505e02d05e02c05e02b03c5db250bcab6237fe8180c,.raw 18 0x200008000200003389331dc800020000800020000800020000800020000 40 0x9c7b8230a9ec62245f12001c09d1e7aac1c45f1197aac1801c09d157aac1345f1121404e3dc2402,.diag 0x2e536,.raw 21 0xa31168000040000315f4500000800004000020000100000800004000020000100000 24 0x4bf2f04bf2e17a6e80c0611afd12f11afd12e0bc1b80c06]⟩,⟨1530,0x24cd09,0x1400110131200,[.raw 12 0x8c68c68c68c68c68c68c68c6542542ec08c68c6 25 0x122d0205d02e0bfa2405d0235a22121b121502b21101a20e10,.raw 12 0x43d98da37a3743d43da3743ddbb7c143da37a37 46 0x2d2f032631d824198a2301f0223c1b09c8181e131e121e1005c40e02a20b0419232d05a82302b21d221501880e0a,.diag 170]⟩]
def pts : List (ProductTerm t3.length) := [(0xdeb4ac5,6,11),(0x4860f1,6,41),(0x3269d1,7,32),(0xf4b9ba6,11,36),(0x9c9a6a,11,45),(0x322f026,12,25),(0x9448a3,12,31),(0x3778f367,12,35),(0x11a424d,12,37),(0xddba97,12,44),(0x7b27cd,12,45),(0x1872dac8,12,46),(0x28f6f,14,44),(0x48bd1c4,16,36),(0x1a10ce,16,45),(0x49853,17,45),(0x8ddc3c1,18,36),(0x5351a8,18,45),(0xf717ba,20,34),(0x746620,20,35),(0xe1b38,20,43),(0x13d6223,23,34),(0x3c06801,24,35),(0x62e37,24,45),(0x73942,25,38),(0xa03a03,29,35),(0x1554622,31,36),(0xc1ef3,31,38),(0x86540fb,32,36),(0x77f8b,32,41),(0x1e046d2,35,36),(0x666f90,35,45),(0xf66d635,35,46),(0x472eb6,36,38),(0x124697,37,41),(55618,38,44),(0x37cda,38,45),(0xd1dfd,40,41),(0x3142b,44,46),(34754,45,45),(0x12c8786,47,47),(0x24eb195,3,11),(0xfc3d88,7,12),(0x822fc64,5,36),(0x7bbf4,7,45),(0x825087,11,18),(0x15275d2,12,36),(0x34e84,15,45),(0x226da8,17,36),(0x48911,18,41),(0x1aa1c38,22,36),(27936,25,45),(1486,29,44),(0x23fc829,30,36),(0x4f98cf,32,46),(0x28085,35,41),(0x4353c4,36,45),(0x41b99,38,46),(18155,41,44)]
def sqs : List (SquareTerm 13) := [(1083,![79,-198,-166,-64,74,90,256,-38,116,116,-114,130,-234]),(6791,![77,140,-181,-150,99,-81,118,-111,-5,-5,59,65,-256]),(24701,![56,11,-46,-12,19,-4,-8,5,-23,-23,4,-12,64]),(0x1f7d25,![1,0,0,2,-2,2,-4,1,-1,-1,3,1,0]),(0x1dfb4,![16,-1,-4,5,-4,0,-9,7,-4,-4,6,-4,2]),(3784,![101,-185,-107,3,29,246,33,-35,119,119,-256,-105,183]),(15621,![28,27,-8,21,-11,-1,-1,-48,-10,-10,-23,64,18]),(0x3848c5,![2,0,-2,4,-2,2,-3,2,-1,-1,4,0,-2]),(79191,![25,11,4,7,1,-62,32,-17,-19,-19,27,64,-25]),(40793,![3,9,-1,-62,45,-64,45,18,-19,-19,-14,-22,40]),(6323,![45,3,18,45,-8,-6,-36,5,-25,-24,-48,2,64]),(0x114bb6,![7,10,3,0,-4,-10,-12,6,-7,-7,16,-7,-8]),(11564,![54,14,-41,4,2,-22,23,-35,-2,-6,13,64,-13]),(19840,![28,-24,1,13,3,-11,-8,57,-31,-32,16,-45,64]),(7524,![43,-6,-51,3,10,-7,33,-12,-11,-31,24,64,10]),(3296,![33,209,73,-256,-147,-160,17,100,-35,-34,256,-21,-108])]
def scale : ℕ := 0xacf3902be72dee7bd2216f554be7466aebdebc00
def width : ℕ := 208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t3 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C13.N3

namespace W22Vega13.C13.N4
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t4
local instance : NeZero t4.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨16,0x4333c6c,0x5114031020011,[.raw 5 0x13421389a318c6108 39 0x126372501b4230820041e4c1d041c04160411120e4a0d46032819012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨2,0x604211a,0x1000110121100,[.raw 2 0x1fd775f 48 0x1e12f092d042607842403c223321f321901e61832110a0f01c80b05bc17042d012c01c823501d0a1c280e0a0d01e10f]⟩,⟨81900,0xe2b365a,0x8710610501432,[.raw 14 0x269058a162835b7fb39a416289a426909a4269058a1628 51 0x285b92f02a8af2e13d82b01c6fe2302c6822201c4ba1f1aa01c1ad616419a151aa01302a0e0121ad60e041932a32406c81804,.raw 18 0x1f8bd72c25cb099c769ce5672c2644267f02a309962721cb09c2bd64426 42 0x2df2d12a41f30b91001a90e0806b32c2dda233ffe1d3ffe1912a41412a4120fc51007e90e01898e0312,.raw 18 0x211e08478211e08478211e08478211e084781c0a07028351cc8478211e0 44 0x3a02d026b842f06b32c01b92b33c82348a2223ffe2006dc1f07de1e2ae81b3ffe180eba1539a21235d60e1a,.raw 17 0x101118867b0c75aacb46a3618ece7c7041b4ec382d1b0c75863b39f1 52 0x752c752975260287862352a22207a81e11bc1b1f8a141007a82b07a82901cdd52807edbc2406eec2231fbe1b52a2124990110511,.raw 16 0x896f99d749dcd96ad96a397499d7896fd96a896f397449dc99d7 24 0x2bff6241fff1b06c8181fff14081fff1d19b7181fff1206,.diag 41535,.diag 33865]⟩,⟨385200,0x398405a,0x7610510401320,[.raw 20 0x79e5679e566d8ae9359073b826d8ae935908012a93590471726d8aecb95e93590 46 0xbee2d4f881f4f881401a2f21027c40e06c394030c1bd62c01c5d4230294dc1d0294dc1930b8131ed01271ea100e,.raw 20 0x823f7823f7823f7823f7823f7823f7823f7823f77807d7807de04a7823f7823f7 58 0x6c52d0231c7f92f07ff982c03baab2b638ff2224ff7f02019c6f81f178cd21b4ff7f01805ddae16178cd21530d3ca1203a388104ff7f00e221b,.raw 19 0x358d550846c6d3ec145bd50d6369f60a2f2dabcadd995bb2c6d3d8da7d828b 50 0xca72c0ca7290ca72604e79e24069cf02305e2a42218ce1e62b81025fc0e02aeac0b1404a9db2803b1cc23558a1518ce1208,.raw 19 0x46fe08288cbded20a237bbd25ef690511a37f058c728dfc0bded17bda41446 32 0x4b992240196bc1b71ea140607a7c6240196bc1d0196bc1824d2140196bc120a,.diag 0x495a2,.diag 0x36556]⟩,⟨2,0x2cae1da,0x1100101111200,[.raw 2 0x17dd57f 33 0x192f092d012c06d2240390230a200a1e0a19141201b4110a0f5a0e03db19012e02]⟩,⟨144500,0x6eb46c4,0x7601501410321,[.raw 18 0x204cf8133e3d416f6163d418f505bd858f505bd85c1ff63d418f5058513 42 0x9842c38b92570f21d70f21916ca1254b01016ca0e2e8c031002a12d16ca1e16ca141cc21002a4ca030a,.raw 14 0x1a496925a496925a496925a496927443d10da496925a49 57 0x5ec862f01bff52c67bc2b0bd88c220eff922004c99e1f03ced41b0eff9218029e821603ced4150897f21201a3b8100eff920e111b01852d02,.raw 17 0x89dd44eeea8f8bc6d418ed51f20a8f547c68a962c46a8fb547cbb15 61 0x14f32e07b72942b42806e3ca2367f42201a4e2124aa611020f02b7912e05ed2c05ed2901c79c2705ed26069cf02404d1ae231cf4221ac81e1ac8140215,.raw 17 0x1387255aace1c99f85a1229c392ad5670e4ab559c394e1ca70e4ab55 25 0x2e38a2438b91d38b91b38b91838b9120a01d1b02438b91404,.diag 0x1e5f0,.diag 88275]⟩,⟨3680,0xf2ef44,0x6115041030211,[.raw 13 0x13e1653b29d823bb19f0b29e7c33e19f0cf85052829 33 0x39f2e282c03f42507e82301882001ea1c01a61204ba0e1017260fd02402f21806,.raw 12 0x6d14294295a537f6d1429b4fb4fb4fb4f8a78a7 54 0x68f12f0b872d06ee2c06ee2b25b4291bc32601ddc82129fa1f5fee1d01c39e1829fa1101a4d80d731904bf2502ac2408fe2301881808,.diag 1150,.diag 3450,.diag 1150]⟩,⟨2,0x6c74790,0x1100101111002,[.raw 2 0x17dd57f 31 0x192f092d012b06d2240390230a200a1e0a1901c8120a105a0e03db17012e02]⟩,⟨3160,0x30e3f9d,0x1601504131002,[.raw 12 0x373698cb54137ddcb5878373472503cb5cb5cb5 49 0x1fb92f19992e512d1d2b19b22325c0222f8e120a0f21fe2f08b32e332d01ae2b12e02a19b22402a21f0dcc1e0aa81b0a13,.raw 13 0x105882c41620b105882c41620b1b2076441620b1058 30 0x82d02082c082b682101b82001b81d681a01b81901b81801b80f01b80d14,.diag 1085,.raw 12 0x60991f91f569df791f91f60969a60991f91f91f 27 0x3e52401811d018118019e14019e120a08c7241d1d019e1b1d1808,.diag 1565]⟩,⟨2,0x9717023,0x1010010000112,[.raw 2 0x1df7fd7 8 0x12f020128020b04]⟩,⟨2,0x5c3248,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04012f02]⟩,⟨109050,0x5b8ea4b,0x1807160541302,[.raw 17 0x116df8b6fcd0ae6856c121cc47c5b7d8242c121593dc96166857342b 50 0x1eafb2f02fe842e192b01c8e42505f2a624039baa230bdc200dd61f44cc1c028e9e1202151da62e4b2922a60e01c8e40708,.raw 17 0x30e55ce7e81e62f1eb295a8fae48150d467f695ce7f30e6fb6b51f5 57 0x2e8ad2f03bb2d02e42c04d62b01c9fa2402f9de223ee818108c1201d7941103e78e0b02150eba2e01e02c01d89b2a0eba231fb42017ae1f0c,.raw 18 0x1f6897da25f689938edca977da2622497da27a7bd7480df6897da262249 44 0x1bb2d57f22411c0100603aa2d06c52c06c52b06fe292be0280abf2615fa2111ca2011ca1d398e1a238a0d16,.raw 18 0x1ecb68274209d07b2d9ecb67b2da09d0e5ac1ecb67b2d9ecb68b2522c94 59 0x1b2260bd2180436cd290d9f8f2808ea8a271abe9e245bfada234aa6c62204a2822009c8881e398e1809c8881508ea8a1304a2821211d494002a1b,.diag 1850,.diag 20050,.diag 66550]⟩]
def pts : List (ProductTerm t4.length) := [(0x14c72e3af,6,11),(0x12051fdd,6,24),(0xce65fd51,7,47),(0x9677ff2d,11,12),(0x9f653f3,11,36),(0x4fb4cfa,11,45),(0x197fd4b2,11,47),(0x14f3cd5f8,12,35),(0x2548f2b,12,44),(0xe4485817,12,46),(0x56c14bc,14,34),(0x195fcf,14,35),(0x781355,14,44),(0x40d3ba5,14,47),(0x416a7ed,16,36),(0xdc328b,16,38),(0x815a10,16,44),(0x15725fe,16,45),(0x2e52eb7,17,36),(0xedc78,17,45),(0x2913579,18,18),(0x483ca97a,18,36),(0x619447,18,38),(0x2d96f26,18,45),(0x12d3b02d,20,35),(0x4ccc57,20,43),(0x1103237,23,38),(0x35eda155,24,35),(0x206ccd13,24,36),(0xa7bf3,24,44),(0xb73632,24,45),(0xcca060,29,29),(0xc25e352,29,35),(0x18ff0166,30,36),(0x2cee9c,31,38),(0x7a6d8f,31,45),(0x6aeb77,32,41),(0x78071f86,35,36),(0x123b826,35,45),(0x4788c5,36,45),(0x12347f,38,44),(0x1154d7,38,45),(0x211b702,38,46),(0xc7bd6,40,41),(0x1b5857,41,42),(0x173332,41,44),(0x3c51fe7,44,47),(0x37fcbb9,45,47),(0x192c475e,7,12),(0x1fca940,3,38),(0x72d8b95,7,32),(0x4ff780c,11,20),(0x636da67,11,29),(0x3e10155,11,40),(0x4c6de9,15,45),(0x7a2e79,16,29),(0x19d3726,16,46),(0x62daa0,18,23),(0x70ad12,23,35),(0xbc7957,24,47),(0x2107c0,29,41),(0x4e3127,32,45),(0x66a2e3,36,38),(0x66e2a3,37,38),(0xd07e5,37,45),(0x53180,38,47),(0x9484d6,41,46)]
def sqs : List (SquareTerm 13) := [(11098,![252,-180,-24,256,-177,90,-98,33,-9,-42,95,139,22]),(0x10bc28,![7,-12,-14,0,3,45,-22,21,-6,22,-39,-53,64]),(0xe4d599,![13,5,-9,-5,4,-7,3,-3,-16,4,1,3,4]),(5761,![43,198,176,20,-97,-163,-256,126,-114,-207,113,-208,19]),(0x22ab19,![3,-2,-15,3,-1,0,12,14,-4,-3,16,-1,-11]),(0x41793,![1,32,-22,-64,41,-24,11,-38,1,15,1,-24,-36]),(0x4994b,![18,-28,-15,-21,24,1,38,34,-47,27,-38,-45,64]),(0x214aa2,![6,-2,-4,-2,3,-2,8,-2,11,-16,-5,5,6]),(0x234cd8,![6,-8,14,13,-9,5,-11,-7,4,2,-14,7,16]),(0x1cbb1e,![13,-6,-11,5,-2,0,2,-10,16,-9,10,13,-9]),(0x480bd,![25,31,-64,14,-10,25,-16,0,-9,14,43,36,-55]),(0x1143150,![4,-1,-2,2,-1,4,-2,0,1,-3,-4,1,4])]
def scale : ℕ := 0x380e95638e94bb31123f915d700
def width : ℕ := 157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t4 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C13.N4

namespace W22Vega13.C13.N5
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t5
local instance : NeZero t5.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3b0d637,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨400,0xc5cccc,0x4111001030211,[.raw 7 0x356ad5ab56ad5ae7ced5ab5 23 0x192f042c28200a1b28180a150a121e0e01960012012d02,.raw 9 0x1832190c87d3e990fa7a1d0f4c8643 53 0x322e172d012c012b0784230a2003861d1e160a1101be0e1e0d01fa0c0519032d082601c8250cc02406a02302c018500e0390070511,.diag 80]⟩,⟨2,0x2669889,0x1100102111000,[.raw 2 0x17df57f 6 0x12e02012a02]⟩,⟨2,0xdd1124,0x1100101211000,[.raw 2 0x17ddd7f 8 0x12e02012a022204]⟩,⟨10,0xe95f5d,0x1100103111200,[.raw 3 0x13f9fc93ff 19 0xa2f05250a240a22022002180611050f032a02,.raw 3 0x25b2d925b6 8 0x22e060604022a02]⟩,⟨36000,0xa4c4e4,0x6151401030021,[.raw 15 0x5ca94422f5a5b17b62fbbaa700f287a725f25b7757f209c03 55 0x8b32f0bdc2e01b12c03a92505e41f1c901d0f941901c81204d81017b80b14392d01a62c0196270eba230cfc190abc140fb21061a20310,.raw 16 0x8f99721b7f637829782996d378298f99f0ab7b7b96d37f637829 58 0x672d09b01d02f2120c8e0b080e892d41992c13a22b0189a72a0bc62907f2f82813a2262e822101b290192e82182e821504fdb60f0394b00d131b,.raw 16 0x91a8658488ac4b58d7f891a8658491a86e8091a891a888ac6584 24 0xe881d0e881b0abc180e881208018cd02403cc180e881406,.diag 16600,.diag 2150]⟩,⟨4471600,0x1a182fd,0x7610510401320,[.raw 23 0x322b2877d4f0c8aca29854b322b28645651732799915944e2aee471860c8aca3b332c5cc9e6 49 0x195dc2d07e690141aa696100602ddac2c13bfa82307e6901f1ba5b81d1ba5b81907e690127fa21003f3880e3abdf80312,.raw 24 0x81e05981e05981e05981e05981e05981e05981e05981e0597958f37958f3c61b8981e05981e059 37 0x57ab2d02449dcc2f02ddac2c3396992a1ba5b82006e9ae1b1ba5b81806e9ae151ba5b81210,.raw 23 0x463805ac7292c07a65a09f0d4f34f603d32e2b0ffa2ce4d289bb8e89eec07a6580f4cb8ac3f 66 0x9f82d1eed832a05b78f280dacb32732ebe8230990ae1503d6c6140e4c9ad82e26c82c4cea2b26c82909d1812826c82603b7ba241be5b6230189bc8c220ce6f41b14,.raw 22 0x19b84eab1c699b84ee47b2391ec866e13aac71a66e13a80ffc66e1399b84e66e13aac71a 35 0x188bb98240296861d029686180dd2dc14080bbcd61d0dd2dc1b0bbcd6180dd2dc1208,.diag 0x35264,.diag 0x2e21c4]⟩,⟨30800,0x175e9ae,0xba01908765432,[.raw 16 0x797a797a797a86868686797a8686868686868686797a797af1ca 11 0xd862f026ba22f78a82804,.raw 15 0x52de835d4b7935ad2dea5bc561696f2f4dd94d4b7a96f1585 38 0x2b42c11982306f01f18881d18881906f01206b31003b80e33c8031201842d06f01411d51006,.raw 13 0xcb1658b2c5962cb1658b2c5963bbbdddb2c5962cb1 31 0x3c942f02b42c2d8f2818882006821b18881806821506821212860e124d2d02,.diag 395,.raw 16 0x7f627f6280ed7f627f6280ed7f627f62f7b27f6280ed80ed7f62 51 0x4f120205c72d05c72c018aef2a12c4a72503c9e6210afedc200bb6a21d03c9e61a0bb6a2190afedc180bede80f0afedc0d5a19,.raw 15 0x2a2054415780f983673abc0ea237eaaa208af15782af03a88 38 0x5bc28018c2623cb2336d82202981b0298150af81308e0121010b42a1bac2736d82454dd2308,.raw 16 0x797a797a86868686797a8686f1ca797a797a797a868686868686 12 0xd862e020d862a01d6c40604,.raw 15 0x3d626f715731a6a76c4ab98dee1eb11f4e7ac55732ae637b8 26 0x36b0240c841d02a21b0c84180c84120a41f82409e21b0c841406,.diag 27035,.diag 21185]⟩,⟨1750,0xafda4e,0x111401030211,[.raw 11 0x6ae604c09d153cd5c1e22b4568adab9812d0 36 0x5f2f212c05e928732501e62302c420341c03ba0e021102ac2f01b4240a1d01c6180a100a,.raw 11 0x4bd32664e5ea6597b0778af15e2b2f4c99c5 59 0x19b22f058c2c068f2b0198de2410dc2162901d10dc1b06be1a03a81810dc1410dc134a920f43d40d531b0b2d0c2c0d26192504d82320180182170e,.raw 11 0x4008010001b7ca8010020040080100200400 11 0x7ca09068c080407ca2402]⟩,⟨400,0x12c2d1e,0x1000110131200,[.raw 10 0x20b82e0b82e0b82e0b82dd97679b82e0b 20 0x12d02642f042c4b2a28200a1b28180a15281210,.raw 9 0x2ddeef77a2d16ef45bef2f8b77bbd 44 0x6a02f132d282c20261980240cc023058018039017500f0d13292d082c0cc02305801d501c02c00e500d090f]⟩,⟨3500,0x1c41af8,0x1908760151432,[.raw 10 0x32ccb32c350d4cb0d4350d43532ccb32c 11 0x2ac2816d4000402ac2f02,.raw 8 0x8080801ce48080808080808080 28 0x12d092c32235a1d5a19141446100a0e640b03c20314a80116642402,.raw 12 0x1d758dc638ad58da0bc6342f42f58debbc63a0b 36 0x5bc2f102c072b02de2201a02002981801d212018c1102de0c120c2c06eb2a7820461f08,.raw 13 0x100785b42da00f007803c2da00fc55754c01e16d0b6 39 0x72d2318045b2d03ea2c01d22b01d22926a42015f01d15f01a0be11815f01715f00f26a40d1117,.diag 1200,.raw 13 0xe20974c2458bda0a7744ba5c40f7e7103ba21232e9 25 0x5a1d01af1801a0142812080dd624551d01af1b0f140187120a,.diag 2900,.diag 1150]⟩]
def pts : List (ProductTerm t5.length) := [(0xd0e8f18,7,10),(0x1af5722,7,32),(0x14ea6f,7,38),(0x3d4419c,9,36),(0x3b793f0,10,11),(0x1317c5ec,11,32),(0x520334d,11,37),(0x5e42247,11,40),(0xd93098b,12,25),(0x3a2cd638,12,34),(0x1962001e,12,35),(0xc972c7,12,44),(0x18ad81a,16,37),(0x2024461,16,40),(0x155a9f,16,45),(0xa9e317,18,45),(0xb0cde3,18,46),(0x12c1041,20,34),(0x7a20fb9,20,35),(0x13caf3,20,45),(0x106f61f,20,46),(0x4bdf31,22,45),(46700,23,45),(0x4156b84,24,35),(0x2729bbc,24,37),(0xb9bb4,24,40),(0xaef56,24,44),(0xa7c89,25,38),(0x105dfe,28,45),(0x3b36b9,29,31),(0x4773f37,29,35),(0x1830691,29,37),(0x28fce9,29,44),(0x8807d5e,30,36),(0x22876,32,45),(0x26aa7c65,35,36),(0x72b16c,35,45),(0x1706bdd,36,38),(0x19d3531,36,42),(0xc3de83,36,45),(0x730de8,37,41),(0x6b8f48f,37,46),(0x98d2371,37,47),(99267,38,44),(96117,38,45),(0xf1b9c5,40,41),(0x151dc50,40,46),(0xe1942,41,42),(0x145d96,42,47),(0x65e232,44,47),(0x5fdf47,45,46),(0x102e56e,3,46),(0x4bdfc2,12,45),(0x80f2ac,14,34),(0x107b40,14,36),(0x1cac3,16,44),(0x4d027e,20,36),(22832,32,41),(0x2d6d6,34,45),(9651,41,44),(43484,44,46)]
def sqs : List (SquareTerm 13) := [(1783,![64,16,-30,-40,32,-45,20,-27,-60,28,-11,26,-10]),(802,![23,14,-22,41,-26,29,2,-64,20,4,-11,58,2]),(2215,![4,-67,-212,-74,71,168,40,-20,256,193,36,-173,-235]),(0x1a35d8,![2,1,-4,-1,1,0,1,0,-4,1,2,0,1]),(0x5ace2,![11,23,-15,-5,2,-27,6,-22,11,3,38,27,-64]),(4022,![75,61,-99,-186,130,-128,-31,172,-256,132,108,-230,-2]),(7466,![8,-7,-45,25,-14,64,-13,-7,6,-3,14,4,19]),(5694,![103,51,48,-32,14,-256,58,-60,6,-220,119,250,-163]),(0x1beae4,![7,2,-16,-6,7,0,13,-13,-10,12,-3,7,3]),(0x1fdb9,![5,-2,2,5,-3,1,-6,4,-15,-5,0,8,16]),(1872,![147,160,-167,-256,89,-255,176,-14,-41,-104,187,-4,-149]),(0x1b9d3,![30,-21,-64,6,1,49,23,-19,38,-10,-2,14,9]),(497,![256,-115,-69,47,91,-27,-186,63,-246,-2,34,12,113]),(5006,![16,-4,24,-17,-32,-78,17,44,146,-44,134,18,-256]),(6684,![5,5,-3,-25,-1,-9,-23,59,-64,-13,51,-29,4]),(0x43cfb,![12,-9,-11,9,-1,16,-14,2,5,7,4,-3,-3]),(2356,![161,-117,-98,174,-41,256,-114,-177,242,-39,-185,137,114]),(73879,![31,18,-36,-31,0,-21,42,-38,43,7,25,31,-64]),(3427,![50,-7,-31,-193,-127,157,25,71,30,256,3,-90,65])]
def scale : ℕ := 0x78dfd2cbe5f4100
def width : ℕ := 108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t5 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C13.N5

namespace W22Vega13.C13.N6
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t6
local instance : NeZero t6.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb24ded904,0x1000110121100,[.raw 2 0x1fd775f 51 0x322e112d012c022b0cf22406a023141f0a1902f21814150a10140f01a00e07b61b042d012c01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x9a39f6c74,0x1100102111000,[.raw 2 0x17df57f 6 0x12e02012a02]⟩,⟨26,0x648319310,0x111301020011,[.raw 5 0x1d18cbbe8fbdef463 55 0x12d3c230221181d0a0e020d050d058a2e01dd2d0d2c1a2b0198de2451a02302841f01821925ca1802841501821002840f10a00e07b61b,.raw 3 0x4916924924 17 0x6e240d1d0d1b0d180d140d120a0d022402]⟩,⟨2,0xb649802b4,0x1110012000111,[.raw 2 0x15f7fd5 27 0x192e082d022b05ee2402de230a1e0a150a1001fa0e03a913012f02]⟩,⟨18,0xafc4569a4,0x3001102111000,[.raw 5 0x17ce4e7ce4e73e739 22 0x92f020c04042d012b03902401c8230a1e01820e190d,.diag 2]⟩,⟨200,0x4dcbc580,0x7650410301120,[.raw 8 0x549f6d9f863bb854d13b3bd19f 29 0x12c051f0a19051605140f1032030e192e012d022c281d1419320b020d,.raw 9 0xeb75bae08eb75c77350475bae3b36 39 0x1261922051006322f0b2c0b2905d5284b270cc02419e42301fa2201a01b7816281501be131e19,.raw 8 0x768f76c1f3768f768f7676768f 19 0x4b240514040f1d0f1b0f1805140f126408020d,.diag 150,.diag 75,.diag 175]⟩,⟨1800,0x20e3fd940,0x1650410131120,[.raw 11 0x1f277cc3ed93be2ff6c8f976a3e45ff7bdb2 37 0x6e2f1e2e082c2c1f50193816091201e0102c0e01b403140a2d0a2c01b41d0c1b641923120c,.raw 8 0xecccccccc81cc0e590e81cccc 43 0x2c8b2d1fc12c1fc12b34b82938c52601faa82101faa81a2982193ef2153ef21367f40f02de170f1d171b04,.raw 11 0x2fcb0d106c377a5f96197e4415f8bf220d86 18 0x58a244118411406411d411b411203f40808,.diag 1000,.diag 500]⟩,⟨400,0x18e969300,0x6510410301120,[.raw 10 0x19e6799eb299e67aca67a664e99ecbaca 24 0x22d3c1004322f032c19250a1f281d28190a160a12140e12,.raw 10 0x1e8a35e3702b078de3c3e0678de378de3 46 0x232f042d052a018c230e163415020d03f42f0da42e072c072b072907260da42409e22322b02205941b01960e1417,.raw 8 0x9b9b37befa379b9bdc9b37379b 21 0x1aa24071d141b071814140a1e240d1d0d18141208,.diag 130,.diag 295]⟩,⟨600,0x2d3da6580,0x7610510403120,[.raw 11 0x40a81502a2fc0a81517e0539768502b3145f 24 0x42d111004322f062c141f3c1d3c19141614123f10140e12,.diag 460,.raw 10 0x11e4791ea56ea47a95bab5d7991e47a95 30 0x142f282402ac2328224b10300e0c04fb2f0f2b04882404882201ae0e020b,.raw 8 0xb8b82cb8b82cb8b8b8b82c2cb8 17 0x2ac241e1d1e1b1e181e1402120c1c1202,.diag 460,.diag 460]⟩,⟨26400,0x507cdbc00,0x8701605413021,[.raw 15 0x47f78fef1fdd221c7f78fee910e3fbc0f9c95b1fde3fba443 39 0x1cdb2f03b92c0bbe1f22ba1d22ba190bbe160bbe1211b0100bbe0e43fc01021501932d0ea41004,.diag 1760,.raw 15 0x235946b34b65cf1b623a5b2c0579c0ad279fd74b6696cb015 39 0x34e32f2fc02e01b22b37d0240488230183822226f80e0e09e72f0cde2a22e22733c82313ce220a,.raw 16 0x7d407d4084207d407d408420e4607d407d407d40842084207d40 41 0x2e0120203e1a02f0aa82d582c11982a582607e4f02403e1a02306f01e06f01502a0e00e06f00d0517,.raw 15 0x3ad875b152818857836a940eb61d6c211075b15282a503ad8 23 0x1ffa240aa81d0aa8180aa812084796240aa81b0aa81406,.diag 20520,.diag 20520]⟩,⟨50,0x228b75c80,0x4111001030211,[.raw 6 0x2c38eb2cb0eb2cb2c38e 21 0x12c052514240a230820041c0e0e1e000211061802,.raw 7 0x4372e4dcd9ae66cd9b35cb9 50 0x212d212c212b06292b2606d22303b81d64166413028e0d04d80c15f0096e19012d0126192501c82464230a180a0e32070511,.diag 10]⟩]
def pts : List (ProductTerm t6.length) := [(0x5133ccd970,7,10),(0x2bd0ea82,7,43),(0x6152abec04,11,12),(0x25a6273898,11,22),(0x32c58ed6fc,11,32),(0x1e6d2267ea,11,37),(0x26251c1d80,12,25),(0xa842ed9c3,12,37),(0x407c87a43,12,44),(0x4cca14d644,14,34),(0x1f34aa30c,14,45),(0x38fe1a98c,16,32),(0x19caa5fdd2,16,37),(0x2212543d,16,43),(0xce58609ce,18,34),(0x4f703588,18,44),(0x35cd7f9b,18,45),(0x4535dbfc2,18,46),(0x1b5c75fff4,20,35),(0x10b8d4234,22,41),(0x63a9c106,22,45),(0x29ca45530,23,34),(0x93c5eb38,23,43),(0x4f704d7dfc,24,35),(0x16ae5fc340,24,37),(0xce9cc4e,24,44),(0x2e099dd467,27,36),(0x7ff92a18,27,38),(0xfa7ea7e4,28,45),(0x35c86d62c8,29,35),(0x7e3fdd8c0,29,37),(0xf7b1cda4,29,44),(0x3b7396565,29,47),(0xc411ac3ac,30,36),(0x10f0a3dbc0,31,34),(0x10446ff9330,34,36),(0x2645fbd4,34,38),(0x1327512a22,34,47),(0x44e558b77,36,38),(0x517e753cd,36,45),(0x53b462cc,37,38),(0x70c61f68,37,41),(0xabd526,41,43),(0x1c2a65a,43,45),(0x3a146e5c,10,11),(0xd72bb9ca,0,45),(0x3a6f3e6c6,3,36),(0x85ed177168,11,36),(0x57abe8,11,44),(0x453128d9,11,47),(0x291ea0f18,16,35),(0x29baf008,16,47),(0x92d1a4a11,18,36),(0x1108b9839,20,46),(0xba8a0184,22,36),(0xd286b6b9,23,36),(0x98d26,23,38),(0xebe03e,23,45),(0x14000ea729,24,36),(0x1e46897d12,31,36),(0x148a9288,34,45),(0x1f5fd25b03,36,47),(0x1f0b8d1ec,7,12),(0x7d21d20c0,7,36),(0x14cba548,7,38),(0x306ec767a,9,36),(0x2e201f65,9,46),(0x135e0a98,11,14),(0xc5b89a0,11,18),(0x1d931beb2,12,34),(0x16ed03c,13,43),(0x539886e0,14,36),(0x1d03e38,14,41),(0xdbaace,14,43),(0x5905acc0,16,36),(0x57ee0f26,17,36),(0x63be525,20,36),(0x14e4b3,20,43),(0x67d9aa,20,44),(0xd5736ba,24,46),(0x115194cbb,24,47),(0x9fb4cc7,25,36),(0x4f54ac5,27,46),(0x156e0f58f1,28,36),(0x7072d38,31,38),(0x200fb7c,31,45),(0xe9f471d2,34,46),(0x1161adffd5,35,36),(0x10b3e7577,36,39),(0x221988366,36,40),(0x59de33,36,41),(0x3f0b43,36,43),(71071,41,45)]
def sqs : List (SquareTerm 13) := [(0x270e0c,![195,204,-112,-268,-55,-206,173,-103,-1,26,205,181,-197]),(0x4a18c,![141,52,48,-113,43,-228,66,53,-141,-99,-45,47,256]),(0xb3fbca58,![1,3,17,-6,-6,-12,-3,16,-7,-7,0,0,11]),(0xeb671f6,![4,6,14,-15,-9,-12,1,16,-2,-2,3,-8,4]),(0x15e1806,![19,39,14,-70,-20,-46,15,43,-2,-2,49,-38,-44]),(0x6fbb2a28,![12,5,-15,-2,9,-13,13,-15,-2,-2,4,11,-7]),(0x2641f2,![62,-162,54,-48,67,12,32,65,-2,-2,-212,23,256]),(0x41be91,![47,143,201,-240,-160,-254,71,205,-50,-50,117,11,78]),(0x2c81bce,![10,4,-9,-7,2,2,1,7,-16,-4,2,-12,14]),(0x45223e,![98,163,24,-178,-35,-272,112,4,-42,-1,175,51,-221]),(0xd2f000,![103,4,-8,-3,30,-25,-15,58,-132,-132,-52,-10,256]),(0x3205aa,![166,-90,-235,-1,196,-38,163,-256,28,28,-109,182,-17]),(0x13ce8e8,![144,150,40,-274,-114,-222,152,55,-1,-1,131,85,-45]),(0x159370,![139,53,-249,26,94,84,11,-133,-192,20,27,-1,112]),(0xb136748,![33,36,11,-70,-28,-58,41,9,-36,46,34,29,-22]),(0x11b2078,![14,16,30,2,-8,-8,-36,52,-48,-47,-1,-40,64]),(0x59542a,![105,115,-193,30,60,-81,86,-256,-27,-69,109,253,-98]),(0xcad451,![42,-28,-268,1,145,105,58,-218,87,87,26,-30,-205])]
def scale : ℕ := 1
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t6 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C13.N6

namespace W22Vega13.C13
open FlatCases
theorem solve3 : AffineWireTree.Solves t3 goal := N3.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := N4.conclusion
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve5 : AffineWireTree.Solves t5 goal := N5.conclusion
theorem solve6 : AffineWireTree.Solves t6 goal := N6.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C13

namespace W22Vega13.C14
open QuadraticCertificate FlatCases
def t0 := roots 14 true
end W22Vega13.C14

namespace W22Vega13.C14.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨2,0x2a4e01cf15844,0x1101001010021,[.raw 2 0x177ddfd 10 0x129020c020b06012702]⟩,⟨27300,0x1e1959cfc7c80,0x1111511400312,[.raw 16 0x7a167ae888df7a167a16880d7a167a167a167a1688df88dfe4ba 32 0x2a1705cb120402e52b01bd2a54210e8e1f2a1c541a0e8e1608c3122a0f2a0d14,.raw 15 0x10981f8c3f18ea56e8a21304263d9e7b3cc3b184187e31098 52 0x14a82114a81f0f9e1a048c170a94150a9414058a120f9e110f9e0f7ffc0e031503a02d6ad22904a22601bbf22401d5a4222a170c,.raw 14 0x1d7675d95d875d9d765761d7675d9d76db6af3c5761d76 38 0x1a92a0ddb271bb62335ea220ae2200a941c14f61902b81307dc1002b80f1401822d03861204,.raw 13 0x128a94530c4bb1f3c618ca2a51528a94530c586328a 24 0x2c51d02c51b02c51802c51401a2c0080a19b22402c51204]⟩,⟨2,0x1b3ca4a94cd9c,0x1100110121100,[.raw 2 0x17d775f 25 0x12d3724011a0a190a1801110b0f690b050737130129020a04]⟩,⟨2,0x3dab0000abc50,0x1110110101120,[.raw 2 0x15d775f 29 0x121021e021c031a011501111010010f010e020d050c0f082819012902]⟩]
def pts : List (ProductTerm t0.length) := [(0x4be22cea966b4,7,21),(0x16ecd08d3b978,7,22),(0x3c61cadfe66228,7,35),(0xa09f192ce79c0,10,16),(0xef0bcd814f64c,11,32),(0x3a95137c6243f0,11,41),(0x999982891fdf8,12,23),(0x30dd826ec4f50,12,25),(0xb42d58623d4e78,12,34),(0x702667a7f14f50,12,41),(0x9edfbcc93b88,12,43),(0x6ae5beb5d7c34,13,13),(0xa0c159330886,13,45),(0xa45dd06d5114,14,45),(0xcee17b079a00,15,23),(0x8f5caf5dd5c2,15,45),(0x4e28d5642b934,16,16),(0x20f7bb482d408,16,23),(0x2f450c3196ad0,16,28),(0x2ba91d3ee0f0,16,42),(0xb9085721fe08,16,45),(0x7760d963425f8,18,36),(0x3484b51ea28a,18,38),(0x485d68aae52a,18,45),(0x4cbfe41059c8,19,45),(0x4807bec020a20,22,23),(0x36e554151e20,23,23),(0x46ea7e944440,23,25),(0x7f0e6f9c18c10,23,35),(0x430fcd8b4186,23,38),(0x2c7f82bab598,23,45),(0x2902336284a24,24,34),(0x5bbaf954aa0,24,38),(0x1d46e1d60a44,26,42),(0x1d5cda629388,26,45),(0x659230e6fc94,28,28),(0x2312d22b3f650,28,29),(0x251062a190888,28,31),(0xa971232e4328,28,36),(0x1be01d50d5e4,30,42),(0x19e1d1f33b234,34,36),(0x10e0d484304c2,36,43),(0x13e9047169c2c,12,12),(0x3fb6749e1f3c,7,18),(0x84a0c1ab3aeac,7,20),(0x14cce73518b34,7,26),(0x649e55defd70,7,43),(0x6126ce2d46838,11,29),(0x53356687f23c,11,30),(0x369f41e93487c0,11,34),(0x4812601d19e948,11,36),(0x1590e411ea326,11,43),(0x91cb97d100020,12,24),(0xe5536f53a900,13,20),(0xd102bca85058,13,23),(0xc10a2dbc6033c,13,36),(0x5f36843ee8d8,13,42),(0x412514ac0c18,14,16),(0xc76947c87b804,16,36),(0xb362429a300,16,43),(0x2e4f6bb88a54,19,42),(0x3e55a7cc4d3c,20,42),(0x259c763e593a,20,45),(0xf903dcbc6ac,21,42),(0x8a65a22adfec8,23,36),(0x12ab4bd135c,23,42),(0x28556d6b126,24,45),(0x2c949e02015c,25,34),(0xd299d1a660c,25,42),(0x5bbaf954aa0,25,43),(0x187b2c7939f10,27,28),(0x303e7e1be104,31,42),(0x40e63ec1b3c0,31,45),(0x5f9b0494d5b4,34,35),(0x800a96ebdeaa,34,38),(0x310cde362920,34,43),(0x179b56ee32f6c,36,38),(0xe8d8f214f730,36,42),(0x1946f36d58d,38,38),(0x45047de638ce,38,41),(0x3acdbf0c4e1,38,45),(0x257c38311e5e,41,43),(0x119092d3dab,42,42),(0x2b82a32eecb,42,45)]
def sqs : List (SquareTerm 13) := [(0x19cec53e21110,![0,0,0,0,0,0,0,0,0,0,1,0,-1])]
def scale : ℕ := 1
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C14.N0

namespace W22Vega13.C14
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C14

namespace W22Vega13.C15
open QuadraticCertificate FlatCases
def t0 := roots 15 true
end W22Vega13.C15

namespace W22Vega13.C15.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,24868,0x1101001010021,[.raw 2 0x177ddfd 10 0x129020c020b06012702]⟩,⟨100,40000,0x1100310121100,[.raw 7 0x1021bfa1017d0874202f7f4 29 0x92d012c03c2240a1f641964186e0f07b60b0a113229011c050c5f0a08,.raw 8 0x7e7e837ee2837e7e7e7e83837e 16 0x112023224051d051b0518051404120c]⟩,⟨2,0x194d4,0x1110110101120,[.raw 2 0x15d775f 31 0x321011e021c021b031a021702150114011302111a10020f030d3c1b012902]⟩,⟨60,75600,0x8701601543021,[.raw 4 0xccc2cc2c2ccc2 20 0x14290221021e021a021402130610020d10021002,.diag 20,.raw 7 0x3c7919e3c8cf1e78791a33c 34 0x21202092c092b01e12701f525162101d220781d161a781901d218780f02ac0d2d19,.raw 6 0x177305d7c17e8d9b0c17 29 0x1929012632241423322202150a12040e02110a271423011b0110010e0a,.raw 7 0x446b11ae788d623f8912235 20 0x524011d031b011803120a1924021d0218031408,.diag 45,.diag 35]⟩,⟨2,51360,0x111011000211,[.raw 2 0x3575ff5 19 0x12a020b04012d1929012632243222320c190d]⟩]
def pts : List (ProductTerm t0.length) := [(0x175f5c,7,10),(0x26c30c,7,12),(0x1e839,7,22),(52315,7,34),(79870,10,16),(25086,10,46),(27271,11,29),(32994,11,43),(1998,13,43),(68905,14,22),(29889,14,23),(15183,14,31),(0x5b20c,14,41),(2904,14,45),(7757,15,45),(18949,16,34),(0x5b6f4,16,36),(18132,16,45),(0x2e19c,17,36),(4261,18,35),(20146,18,36),(912,18,38),(3006,18,43),(7328,18,45),(366,19,45),(0x5a37c,20,34),(5723,20,38),(3949,22,23),(0x4f8f9,23,34),(3309,23,38),(24542,24,25),(0x7669c,24,35),(81560,24,41),(9255,24,45),(0x370c3,27,36),(4808,27,38),(7346,27,45),(63413,28,31),(111,28,38),(32931,29,29),(21179,29,36),(67747,30,36),(12,31,38),(0x1ee709,34,36),(4204,34,38),(8,34,45),(17005,36,38),(268,38,45),(116,43,43),(52905,10,11),(11275,12,12),(9535,7,14),(2295,7,28),(37555,7,35),(6819,7,45),(56315,11,28),(26710,11,35),(0x4ed9f,11,36),(26485,11,41),(0x608e2,11,42),(5713,11,45),(2760,12,20),(5393,13,45),(74,13,46),(8612,14,28),(96895,14,35),(1550,14,43),(88,14,46),(7400,16,22),(37597,16,35),(964,21,24),(12620,24,34),(35557,27,27),(87348,27,34),(44680,27,35),(3610,29,38),(78,29,43),(22651,30,34),(11612,32,36),(35230,35,36),(7501,36,45),(2959,38,41),(4332,41,43),(2335,0,14),(105,0,45),(15,1,45),(76,2,45),(40,4,45),(13620,5,36),(620,7,21),(3165,7,23),(17300,7,36),(118,7,38),(375,7,43),(3970,8,34),(2635,8,35),(24467,8,36),(8587,8,38),(1771,8,45),(8063,9,36),(1519,9,38),(443,10,18),(29427,10,23),(845,10,31),(825,11,14),(36054,11,27),(0x2d163,11,32),(350,12,16),(3655,12,22),(81255,12,23),(0x25c56,12,25),(10,12,34),(2050,12,41),(1379,12,45),(1238,12,46),(91,13,13),(60,13,14),(3921,14,14),(194,14,18),(166,14,25),(1498,14,27),(4713,14,34),(15,14,40),(3860,14,42),(17682,15,36),(8975,16,16),(3606,16,20),(96,16,21),(38,16,38),(58,17,45),(1915,18,41),(32735,18,42),(14388,19,36),(20923,20,35),(224,20,36),(62,20,45),(905,21,34),(9,23,23),(64549,23,35),(291,23,43),(1443,23,45),(4851,24,24),(89405,24,36),(323,24,38),(5536,25,34),(51,25,45),(44,26,45),(50,27,28),(10414,27,32),(6575,28,28),(91714,28,36),(16,28,45),(10465,29,41),(635,29,45),(69,30,38),(28,30,45),(802,31,34),(182,31,36),(132,31,45),(9,33,45),(495,34,39),(3790,34,41),(1175,34,42),(130,34,44),(2988,36,36),(33020,36,39),(3675,36,40),(56,36,43),(6327,36,44),(5708,36,46),(182,38,39),(3727,38,40),(89,43,45),(55,43,46),(2,44,45),(1,45,46),(11,46,46)]
def sqs : List (SquareTerm 13) := [(6625,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0x1d9cdc,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(125,![4,18,-6,30,-64,39,15,19,39,39,13,-24,-12]),(1025,![-1,0,0,1,0,0,0,0,0,0,0,0,0]),(55,![1,-1,0,0,0,1,0,0,0,0,0,0,0]),(93970,![1,-1,0,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C15.N0

namespace W22Vega13.C15
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C15

namespace W22Vega13.C20
open QuadraticCertificate FlatCases
def t0 := roots 20 true
def l0 : Linear 13 := ![-3,-3,-3,-2,-3,3,3,3,3,3,3,3,3]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l2 : Linear 13 := ![-11,-11,18,18,18,18,-11,-46,18,-46,-11,-11,-46]
def t3 := AffineClosure.positive t2 l2
def t4 := AffineClosure.negative t2 l2
end W22Vega13.C20

namespace W22Vega13.C20.N1
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t1
local instance : NeZero t1.length := ⟨by decide +kernel⟩
def p : Fin 1 → CachedRows.Data := ![⟨2,2048,0x100121100,[.raw 2 0x3fdf75f 25 0x12602642d022a01290182210a2001821a0a1803b40d08a911]⟩]
def pts : List (ProductTerm t1.length) := [(21756,2,3),(4774,3,26),(4774,3,33),(435,3,41),(92,13,45),(126,19,45),(46,23,45),(641,26,45),(430,27,45),(46,30,45),(29,33,43),(641,33,45),(51200,2,38),(963,2,43),(512,4,43),(3214,4,45),(476,15,45),(350,17,45),(46,20,45),(430,21,45),(29,26,43),(46,28,45),(9,41,43)]
def sqs : List (SquareTerm 13) := [(25600,![0,0,1,0,-1,0,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t1 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C20.N1

namespace W22Vega13.C20.N3
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t3
local instance : NeZero t3.length := ⟨by decide +kernel⟩
def p : Fin 7 → CachedRows.Data := ![⟨4094,0xe7960f9f4,0x4000130121100,[.raw 12 0x384fffffffff001384fff001fff001001ffffff 43 0xfff2e6ff918069ee00c069ee00720097d2e05d52d57271ca9230baa1d06e61c05d50e1aa90d2297090513,.diag 3195,.diag 3195]⟩,⟨2,0xa30c2c3a6c,0x1111011000211,[.raw 2 0x1575ff5 30 0x22a022719210a1c051b191a0a17051505110f0f760e140d02c019012602]⟩,⟨122,0x3d9857df38,0x4003100111200,[.raw 7 0x3dfbf5003fbf418307f7efd 32 0x3d2e03ab1810800c17a0092009052e0191240191231d1f7a0e1d0d01af07050f,.diag 93,.diag 64]⟩,⟨4094,0xeb7b162ed8,0x3000100111200,[.raw 12 0x384fffffffff001ffffff001001001fffffffff 42 0xfff2e6ff918069ee00c20077d2e05d52d57271ca92306e61c0baa1b1aa90e05d50d2297094495070515,.diag 3195]⟩,⟨4094,0x9220710914,0x1111031020011,[.raw 12 0x1001001001fffc7c001ffffffffffff001001 45 0x7d2e05d52d57271ca9230baa1d06e61205d50e1aa90d5ae90c21fe0a22970905170fff2e6ff918069ee0072007,.diag 899]⟩,⟨7548,0x272bd6ac90,0x8171061540321,[.raw 14 0x20006de20008002000800200080020008002000f5f2000 62 0x9880b020186d5c02e24e9b0c02d4e8de02b04cf92aa2905fbc2aa270bbed68c2109ae86e41a0290cfa81907aed6c01709bfa5e8140dbbe0800d059ec117,.raw 12 0xc14c14c141e2c14c141e2c14c14c14c141e21e2 60 0xcafbd2e0198f7802d02dae02703bfc0200be6801c019cb6c01b56ccab180fa5c01703bfc0160198f78015019cb6c01101add2800e29a019048a0f02,.raw 13 0x89f17a8bd513fbe9d46a27f7d3be9df4efa45ea2f5 52 0x1c82e0baa2d1d2738d22316d41d02a21224a80d01a7fc0c38d20b43fc0a36d809051713a52e01cfc31808fbc00702eac0062009,.raw 12 0x6c16c16c16c16c16c16c16c16c16c16c1c6bc6b 55 0x17a1c52e1b92982a05a290291b92982707cbaba02301f58ba01c0181e8f01a01dae0d0192181f3181aaad01701f58ba00f3ec0171d2b02,.diag 348,.diag 6388,.diag 4938]⟩,⟨1057450,0x10459f198e4,0x8710610543120,[.raw 22 0x1f23c47c8f11f23c4852969f23c47c8f1214a5a7c8f12065a47c8f11f23c4c0ac9214a5a 50 0x180e0105bbe0f0464d12b03addb290684cd2701dbba852523a4aa1e12f6ca1d12f6ca1923a4aa1423a4aa1323a4aa0d0b15,.diag 0x283c0,.raw 18 0x2ab31aacc4e2bfaacc6ab3138afeab31aacc6ab31aacc4e2bf45a06def3 56 0x88c2c17aef82601fe8d2502e2a02165d21e65d21b03c7f21965d21814da1103c7f20f0a92820d07f8b40a0deba0091a02892b01b6ca1204,.raw 20 0x3f808174481744851080fce803f808da7eafce80e8ca0d4ac03f80805bd0af068 60 0x2bc9b2e01b3c02c05afa02750bc802302e3b2d0220199bd180781c00f2dd2c00e2dd2c00d081355f82e0cf02a0cf02970981c07cba0170aef82060c,.raw 21 0xdf020839f041cf8321695073e06f81041cf820e7c1073e0839f037c0820e7c12f7a0 32 0x19e02736bdea240281c01d048380180281c00e0a19e02b0281c01c22aeea0906,.diag 0xe5a38,.diag 0xe5a38]⟩]
def pts : List (ProductTerm t3.length) := [(0x8b143e3ca9,3,7),(0x15f64179296,3,11),(0x43bf5d7e64,3,15),(0x1fd3f90bfe1d,7,10),(0x2497618a8596,7,12),(0x33883936c0,9,14),(0x2526c664561,9,35),(0x99680cb9b05,10,11),(0x5f6b43b8e18,10,13),(0x928a1707fe,10,14),(0xba3940312e,10,31),(0x103f97045e2,10,35),(0x5e581c6923,10,39),(0x1b24f52140,10,45),(0x98e5f76e43,10,46),(0x14fb015be5d,11,14),(0xf824abbfbd,11,46),(0x18e49e5977a,12,24),(0x14aa1306be14,12,35),(0x46904a9b9a3,12,45),(0x5cc68d9123,13,14),(0x1174c4b7f1,13,22),(0x1d8745e089,13,28),(0x26f6441672,13,39),(0x264da7abef,13,43),(0x9ea6d06ffa,14,14),(0x10e44f6af2,14,22),(0xd6c3dbee4f,14,28),(0x34903234c2,14,39),(0x2f64436197,14,43),(0x14ca694bac,15,37),(0x80071cee9,15,39),(0x9d2850ea2,15,43),(0x28efdc540d,18,35),(0xb06f249e5,22,43),(0x33fe54f415,23,24),(0x342bb35858,24,34),(0x391415cd3,24,41),(0xee5c4d371,27,39),(0x7119d1068,32,43),(0x277d6552ef,34,39),(0x12e8a40e7,39,39),(0x5702b9190,39,45),(0x2f43471f4,39,46),(0x300e2777d93,9,12),(0x30636169c27,11,12),(0x3b9ec98e96,6,28),(0x151def28b,7,15),(0x1a1e1ca29,7,20),(0x33853fac,12,14),(0x108d2437d,12,25),(0x8b95d8d4,12,46),(0x586461ae,13,15),(0x36e12814,13,20),(0x1c852e1f2f,13,34),(0x1f5778a02a,14,34),(0x14580a427,18,43),(0x28611bda,18,46),(0x75b53e6e,19,43),(0x5812814e89,20,35),(0x1bdc01743,20,43),(0x89492f8cd,22,39),(0x1afe88fd,23,23),(0x48528cb40,28,43),(0x384659867,29,39),(0x16259f7ed,31,39),(0x968263d84,33,43),(0x19a3d239,39,43),(0x284793ea,43,43),(0x1da395f8,43,44),(0x7d073fad,0,43),(0x51e00490,1,43),(0x16b19dc0c,2,43),(0x2d24a80fb,3,14),(0x38867a752b,3,16),(0xa7419ce9e,3,28),(0x6d5598c7,3,43),(0x26bf69fc9,4,43),(0x142aa795d,5,43),(0xd4b04116,6,10),(0x276c7ce0,7,16),(0xeac074d,7,23),(0xb454dfda,7,31),(0xab1a7610e,7,36),(0x7334005e,7,39),(0x4a15b938,9,42),(0xb9d80095,9,43),(0x3d23fbb7,10,25),(0xc1a1ef6a3,10,27),(0x116c9edc,10,28),(0x221ecdc,10,29),(0x294d18f35,10,37),(0x52c4b051,10,40),(0x12a3e10e2b,10,43),(0x69c06be7,11,35),(0x68eca5683,11,39),(0x503b50b65,11,43),(0x15d9df66,12,13),(0x28fd0fc5b9,12,27),(0x7751f9c4,12,29),(0x28efa507e,12,34),(0x5dc7f7310,12,38),(0x4c1f37f47,12,43),(0x2f536d933,12,44),(0x2704cf9e5,13,16),(0x1d7fa80,13,18),(0x39495e2f,14,16),(0x2f704e70,14,18),(0x108b1d18,15,31),(0x14354cc1,15,35),(0x49aca364e,15,45),(0x7216860,15,46),(0xc51ceee57,16,37),(0xa7f0872a5,16,39),(0xff29a907f,16,43),(0xf642ccecf,16,45),(0x760c9ec,16,46),(0x287e7bb5b,17,43),(0x841e237d,20,39),(0xca35e67c,21,43),(0x1b9d1382a,24,35),(0x8c623d85,24,42),(0x1bc62055,24,43),(0x6acbad98,26,43),(0x5a3c880,27,43),(0x792179242,28,31),(0x23e3e1750a,28,35),(0x79d76ef,28,39),(0xdfc48097,28,46),(0x5348a052b,29,43),(0x85253755,30,39),(0x17941c7c,30,43),(0x26429be68,34,43),(0x548c2a33f,35,39),(0x12820166f,35,43),(0x67177abe,37,39),(0x7d903e55,37,43),(0x2b9039b1,39,44),(0x7a4f2176,41,43),(0x7b2290ed,42,43),(0x23a2da5e,43,45),(0x254443e1,43,46)]
def sqs : List (SquareTerm 13) := [(0x40926a7214,![2,0,-2,-1,1,-1,2,-3,-1,2,4,4,-2]),(0x3cfd47726c4,![1,0,0,0,-1,0,1,0,0,0,1,1,-2]),(0x93a5e62d3,![4,-4,-10,4,-3,4,14,-8,4,16,-9,-6,1]),(0x460b14b3a,![12,-8,10,3,-8,3,2,16,3,-4,8,-15,-15]),(0x1cddc7f6a1,![1,-2,1,1,-1,1,1,2,1,3,-8,-5,5]),(0x6e62ddd17,![2,-2,1,2,-3,2,2,4,2,6,-16,-9,9]),(0x54da35b18,![1,-1,10,-1,0,-1,-9,12,-1,-4,-3,-16,6]),(0x11316d8796,![4,-3,0,2,-3,2,4,1,2,4,-3,-3,-2])]
def scale : ℕ := 1
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t3 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C20.N3

namespace W22Vega13.C20.N4
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t4
local instance : NeZero t4.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3ee642,0x1111011020011,[.raw 2 0x1575ff5 31 0x12a0129022719210a1c051b191a0a17051505110f0f018a0d02c019012602]⟩,⟨2,0xc9288b,0x1111011000211,[.raw 2 0x1575ff5 29 0xa2e6321231e231c1d1b401a401523131d11400f03d20e0a9e17012602]⟩,⟨68,0x64d732,0x4300100121100,[.raw 7 0x3aa78b11ec588f623c7b162 35 0x2226280c0f0b06322d1928012701fa23641d01ac0d02ac0a01fa0906a00701fa061415,.diag 15,.diag 40]⟩,⟨3063900,0x2a0879,0x1610510403120,[.raw 23 0x55556bb09b26f8896eaaab5b682f3aaaad761364db4179b6b01138af767d3f8f6715bd58289 65 0x1d0fb273dd2bc262eb3882502b088145ce6900a0bf0a8030c0193fc2e05d82c01cd8a2b01e9d72734ab9c240abbec1d14f7d81901f7980e07f7800d68d6b80b14,.diag 0x261efc,.raw 22 0x18f92334c9f58f923924aae4ece763e48ed8e47c219be4bfc9924aae492ab63e48e4bfc9 50 0x76e4290db32704c3d82434ab9c2328baf42208aff0102f8da60b0e01e72917c6d32817c6d3265a9e2409b5ee15239cfe060c,.raw 23 0x1a51446308a8c61151ebc0c5bf05434a288c6115282b665bf054a0ad9912f5118c22a3d1ddc 37 0x2d3b02e76e427018ccdd42409a3e80e0876e42b54ec802609a3e81d09a3e81c2fe7c4090a,.diag 0x205bca]⟩,⟨1360,0x6143d8,0x5400100111320,[.raw 7 0x4b972e5cb972e599972e599 25 0x188297d272ac02506b01e06b01406b01306b00d0b0f012702,.raw 11 0x4778efa774e94dd3ba74a697f29ba774eecf 36 0x12705a82604a60c04a60b08322d1928321b321501ac0e02ac0a01fa0902ac0701fa0612,.diag 550,.diag 550]⟩,⟨9030,0x7cdb1,0x1870610543120,[.raw 15 0x3fa47fd4ffaa2023bc47f48ffaa012402440bd00931983fea 38 0x22e08e0243fc603064b2e3fc62c07802b36e62907802703b5c02357c01d4df71846800d3213,.diag 8134,.raw 12 0xd40020020d40d40d40d40d40d40d40020020d40 32 0x14972c0399ab2602a62166861c02a61902a61866860f0289e40d131105a01702,.raw 13 0xa5e52f297b2454c252f74f29854c2a6129794bd922 39 0x1bd2c4d2a01bd2901852733fa24019bee235cfc2204b0100ee20f05130ee22801e00e089a0606,.raw 14 0xf1b7cf5f3d7cf6bdd3c6df3d9df677d9df5bbb6fd6357 40 0x3f92e01a82b02fa2703d6a8241dc41d42b9182f840e0a0f01d92b70273f902608e01d17c21c050b,.diag 8190,.diag 8190]⟩]
def pts : List (ProductTerm t4.length) := [(0x2f1ab56,3,10),(13013,3,16),(0x2c24d9a,3,34),(0x77019f,3,35),(0x7f39057,3,38),(0x657ab,3,44),(0x4868246,6,28),(0x1ece2b,6,46),(0x2939742d,7,10),(0x97a7bbb,7,12),(0x25afc73,9,23),(0x528059a,9,36),(0x4ffccc8,10,11),(0x1763748,10,31),(0x6fe05a7,10,35),(0x455b48b,12,35),(0x30de71,12,45),(0x222dea,13,28),(0x100a76,13,29),(0x1ba610,13,43),(0x284092,14,18),(0x15b95b,14,23),(0x123f78,14,39),(0x5f4a3,15,43),(0x541238,18,45),(0xf8018,21,43),(0xad6bc,22,23),(0x61524b,23,34),(0x53069,23,39),(0x630b3,23,43),(0x1cba14,23,46),(0x3f9d1,25,39),(0x3597f,26,43),(0xcda1a,27,39),(0x1e521d,28,31),(0xbffe6,28,43),(0x76d7fb,29,35),(0x106220,31,43),(0x2b5f301,34,36),(0x1e9d6f6,35,38),(0x463a6ce,36,38),(0x84c1c2,36,45),(0x9bef8,39,45),(0x296d4,43,46),(0x6c4ab,45,46),(0xaa1625,6,10),(0x733490,11,12),(0x5a735e,2,43),(0x1c1dd6,3,39),(0x2aea52,3,45),(4480,6,39),(0x159947,6,43),(0x512cd,10,13),(0x7d0a09,10,23),(0x6a322c,11,36),(0x12c6bc,11,43),(0x114caf,12,25),(0x2037ddb,12,38),(0x1faef,13,39),(0x4ddf0,13,46),(0xd5efa,14,28),(0x2f9709,15,38),(0x509fa,17,39),(63564,18,43),(20324,19,43),(0x975ba,21,39),(0x1abf40,28,35),(39295,28,39),(34782,29,31),(0x8afd09,38,38),(80865,39,46)]
def sqs : List (SquareTerm 13) := [(21766,![-38,-38,-8,51,47,46,-44,-14,41,-19,-44,-44,-14]),(6092,![18,-13,-27,-19,-13,24,64,-62,17,41,27,4,-38]),(0x15c3e0,![1,-2,2,0,1,2,-2,0,-1,0,-2,-4,2]),(7294,![21,-20,47,-15,-20,-13,-43,64,32,-19,-35,-29,33]),(424,![146,-98,86,68,-98,0,224,-256,-109,60,83,173,-64]),(0x35792,![3,-5,14,-3,-5,-1,0,0,-5,10,-16,-9,8]),(0x294de8,![2,-1,-1,-1,-1,0,2,-1,1,0,4,4,-3]),(3785,![37,-23,-10,-17,-23,-6,39,-21,18,-4,64,58,-50]),(0x343c6,![7,-3,3,-5,-3,-7,0,16,-6,10,6,-5,2]),(0x25044,![0,2,-16,-3,2,-2,8,-3,14,1,9,13,-16]),(679,![17,0,-38,-29,0,-108,256,-168,18,86,-13,137,-79]),(17820,![23,-3,-3,-33,-3,-40,22,64,-51,58,27,-9,39]),(866,![90,-29,51,148,-29,-138,133,-107,43,-117,203,256,-225]),(63,![8,-34,183,225,-34,-9,-234,169,95,-256,-88,-96,-49])]
def scale : ℕ := 0x8b3afd7c843ddd20
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t4 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C20.N4

namespace W22Vega13.C20
open FlatCases
theorem solve1 : AffineWireTree.Solves t1 goal := N1.conclusion
theorem solve3 : AffineWireTree.Solves t3 goal := N3.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := N4.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve3 solve4
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C20

namespace W22Vega13.C21
open QuadraticCertificate FlatCases
def t0 := roots 21 true
end W22Vega13.C21

namespace W22Vega13.C21.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨2,0x25154d3e82350,0x1100100111200,[.raw 2 0x17df57f 10 0x126020c020b06012a02]⟩,⟨330,0xe363b43c04b4,0x1111011004321,[.raw 10 0x21685a1685a1685a16859b26ca16d8216 20 0x22d02022c022b0321171e031a17141713170d10,.raw 9 0x5b2d96cb7a52d96f4ba5d2e94b65b 32 0x212702ca2102ca1b02ca1a02ca1502ca1202ca0f0db40e02ca0d1f1301a52602,.raw 8 0x6a6a6a6a6a6a6a6acece6a6a6a 35 0x2ad2d02a92701842116961f421c01841a4217169616169612420f420d018217022d02]⟩,⟨2,0xcb2d7cbb8064,0x1111001020011,[.raw 2 0x157dff5 21 0x12d2823101d02130a0e500c0a0a2d0f0126020704]⟩,⟨11475000,0x77c21eda8c40,0x7101601543021,[.raw 24 0x955181955181955181955181955181955181955181955181346aab955181955181955181346aab 49 0x33ee8a2d33ee8a2c33ee8a2b55a3812903a2f1932154dfed1e03a2f1931a54dfed1454dfed1354dfed0d0b1507e0a32702,.raw 24 0x6b359464bbc49b842e6b35945dbacc8d823e64bbc472368c7f85c6ca98ea8d823e9b842e9b842e 54 0x4d1d62d0585bc2716feb61f0b9ab01806ccf61632b6d81205cd980e0e04f1c62d018fb82b1c81f8231bb8a21f20cfb2163883f00a0c,.raw 25 0xd917106c8b884e975a1b22e20d917109d2eb43645c41b22e21882f486c8b884e975a274bad0d91710 30 0x4de8f8120207e48c2c02de989c26018c89d80d03858cd80a03858cd8070a,.raw 24 0x3700ed82363f9288913700edcdf2b93700ed82363febb353c853139350f53700ed611f59ac54ab 73 0x296d22b068291272cb39a2601eac3c42317c1e22211e1a41937bbb01849ece80e41a4d20b1201af932d03afa62b049ee7296a828f2602acead22401d1f5f6233c95aa1c41a4d20a10,.raw 24 0xbca2e453195059d07497d4d2bd7606c35a085319508b39ac5319508b39acc35a088b39ac531950 48 0x292f782242cf3ac1d27c3d81c05afd4120803f9fc2b03f9fc2701ae8ab62405afd41b54b7841805afd41427c3d80e0e,.diag 0x8a4a26]⟩]
def pts : List (ProductTerm t0.length) := [(0x12cd87c93bfa2,6,28),(0x6101af163a5f2,6,34),(0x15ca8013877706,10,35),(0xa05abd9bb7e8,10,41),(0x242643fd31f2,10,43),(0x571b7d60dbba,11,29),(0x153bed094e30da,11,36),(0x24d1cc78bdf8e,12,24),(0x2710529625d062,12,35),(0x24da32cdab65,13,43),(0x17993b14364,14,23),(0xe66c5df4dc7a,14,27),(0x15a335b57ef9b,14,28),(0xe1b183e1da0,14,31),(0x9e12771db41,15,45),(0x11fc60444867a,18,25),(0x52c53f53031a,18,27),(0x10a8281a33bde,18,29),(0x22b844c779ec3,18,38),(0x31d1d7bd5b007,18,42),(0x165696e991a2,18,45),(0x1c26253d2891,20,43),(0x193a1765adc4,21,43),(0xe84a5f45e406,23,24),(0x15d8f12dbbec,24,41),(0x402d09d220662,27,36),(0x994755762d2d,28,29),(0x7847c11b31a,28,31),(0x4ded9882dc108,29,35),(0x6acdf07d3b7e2,29,36),(0x71dff1690a8,29,41),(0x85ca624cbbd,29,43),(0xbedcaf5e68b,29,45),(0x3745cd68ee7,32,39),(0x897391fa58,32,45),(0x14b6edd2236a73,34,38),(0x835bf44f9ee5,34,45),(0x37806fa533159,36,38),(0x121270fbafd3,38,41),(0x39ccb824535b,39,40),(0x769e1688bfcb,39,42),(0x1f1df102bb4,45,45),(0x410002be26b2,10,10),(0x369eb189d3a33,12,12),(0x29afece0cb42,10,13),(0x1d2e577466451,10,36),(0x2deec422e1624,11,27),(0x3473455405c8,11,38),(0x14f313f0dc814,11,45),(0x35588a0260a8,12,20),(0x44cd16fb6ae18,12,21),(0x58cd6aec5488,12,25),(0x57d7d292d455,12,38),(0x2733cda616ef,12,43),(0x15e64b298fdd0,12,45),(0x483ca99fa969,13,28),(0x3d238880170,14,22),(0x712ae0d45bc4,14,24),(0x2d3d9a68f6cf,14,43),(0x7efd7fc01c2,18,24),(0x7bd162d50f8,18,39),(0xcf8f4d3f6ae,18,43),(0x6547e5e7308,20,41),(0x102c5a3b3ac3,21,39),(0x1011ff13f972,23,23),(0x2421123bad3d0,23,34),(0x5b81405907ca,27,31),(0xbc79ee12e6d1,28,36),(0xf4866a8e27d,28,39),(0x183ac4eeedd1,28,45),(0x52a251f1fd6,29,34),(0xe13b8c9bb12,29,39),(0x3055459c31dd4,32,36),(0xc713d8f254,32,43),(0x681a8787c6,33,39),(0x373370e0657,33,43),(0x1f1e26fb2ac759,34,36),(0xcb6c3e33ce84,36,45),(0xc73b51cec25,38,39),(0x3fef9e60efa4,38,45),(0x111adca1c67,39,39),(0x1064c11f7ab,39,43),(0x74d40ea819,39,45),(0x1b08fa1e1c,43,43),(0x925e098fe6,43,45),(0x35805a7c8e3,0,43),(0x1878a053e40,1,43),(0x414180b100a,3,43),(0x1f072184140,6,39),(0x26b919d662f,6,43),(0x119248ef13ed,7,28),(0x477272a241e,8,43),(0x47ed36a9acde,9,23),(0x1f7a9b55fcb,9,41),(0x30735682140,9,43),(0x202c9b8731a,10,25),(0x58de1306cee,10,39),(0x3eb38f073645,10,45),(0xd9ea3a59264,11,28),(0xbb9f83d9a484,12,22),(0x1a62d599abff4,12,34),(0x139b45d167d,12,39),(0x113fc157a55,12,44),(0x4973af0f38f,14,14),(0x1b9f0db52d2a,14,20),(0x8e322c447e37,14,36),(0x33ec24dd6ad,14,39),(0x67c1550a9b06,15,36),(0x10c0a9c2945,15,43),(0x7ffb712d5b43,16,36),(0x6bdd17a336,16,43),(0x518a7155b7f,16,45),(0x1e841740909,17,39),(0x50a46fd7f6,17,43),(0x51fd9d112a,18,23),(0x33371d48652,18,40),(0xecf9a045b,18,44),(0x9f59cf7b62,19,43),(0x451006746d40,20,35),(0x3fb6980675,20,39),(0xe81a525bbeea,21,34),(0x1dd24c2a083,22,36),(0x4d30c5458e,22,39),(0x4da9e1910c6,22,43),(0x62736cd911,23,39),(0x328b021108f,23,41),(0x72ee3bb8e7d,23,43),(0x247974eeff4,24,35),(0x13ee05c152a,25,28),(0xc2bf616a9044,25,34),(0x7770e2feeb,25,39),(0x2eae42deaa,25,43),(0x5779a12563,26,43),(0x4f51a70cae,27,27),(0x7ede2dd911fd,27,28),(0x646f6882c9,27,39),(0x19e9f6091f0,27,43),(0x1535f11a5a7,28,41),(0x20744ab201e,28,42),(0x955ca36d0f9,28,43),(0x101ebbbaa7a,29,32),(0x188aac3a9aaa,31,36),(0xe6e42d4491,31,43),(0x1c2997d8fa1ad,34,42),(0x6fe8406167b7,35,36),(0xb692f30a79,35,39),(0xc32bc3bf7621,36,37),(0x1aee4d590e8,36,43),(0x633bc27c63,37,39),(0x5173e3777f,39,44),(0x4aabaa3ea3f,40,41),(0x334e9fe4d42,40,43),(0x17fc65099cb,41,43),(0x40ec771f0c1,42,43),(0x9c6b97c42,43,44)]
def sqs : List (SquareTerm 13) := [(0x12054954c8a190,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0x99ed8e44c9a9,![4,-2,0,1,-3,3,2,2,-1,0,3,-2,-1]),(0x2d57d3b2763,![0,0,0,0,0,0,0,0,0,0,1,0,0]),(0x41ddeccbcca94,![0,0,0,0,0,0,0,0,0,0,0,0,1])]
def scale : ℕ := 1
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C21.N0

namespace W22Vega13.C21
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C21

namespace W22Vega13.C22
open QuadraticCertificate FlatCases
def t0 := roots 22 true
end W22Vega13.C22

namespace W22Vega13.C22.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 2 → CachedRows.Data := ![⟨2,0x4c76f9688,0x1110110101120,[.raw 2 0x15d775f 32 0x12a0a210a1f141e0a1c141a14140a135c10140f0a0d640c320b02b11b012902]⟩,⟨2,0x4b8fbc6f8,0x1111011000211,[.raw 2 0x1575ff5 24 0x1270a210a1b0a1a0a150a120a0f340e0a0d019b13012602]⟩]
def pts : List (ProductTerm t0.length) := [(0x6045c468,10,11),(0x5b3bcac38,11,29),(0x4daf382c8,11,32),(0x2a4b17348,12,45),(0x8632524,13,13),(0x3c813e7c,13,23),(0x4c589ac,13,28),(0x2ec2bac2,14,39),(0x65f8cf4a,14,43),(0x6c48fa0,15,43),(0xabc5ada4,15,45),(0x35257e978,20,34),(0x3c0f4b00,23,42),(0xda7704680,27,36),(0xbc0b9c,27,43),(0x5b8a72ac,27,45),(0xe717a90c0,7,12),(0x15e9fa5ec,2,39),(0x2f8218d380,7,22),(0xd9cbbacc0,7,28),(0x3cc03be0,9,43),(0x2d03dc278,10,18),(0x450d87440,10,23),(0xd8c92970,10,27),(0x2bb28f9908,10,31),(0x1210c374,10,42),(0x2d33747b0,11,15),(0x17f8137300,11,28),(0x73580cd4f8,11,36),(0x46e57f18,11,39),(0x200129b500,12,23),(0x547581780,12,24),(0x547581780,12,25),(0xa960bcd0e0,12,34),(0x4280e3e00,13,18),(0xf5cf54e0,13,21),(0xb2166a18,13,32),(0xa1827faca,13,41),(0x1938464a,13,42),(0x3d9760b6,13,45),(0x583676280,14,14),(0x17e52df0a8,14,41),(0x13317168,14,45),(0x748ef188,15,24),(0xf9878f30,15,29),(0x2568130a,15,44),(0xb7e786660,16,36),(0x2e47a378,16,43),(0x3f94a1e4,18,39),(0x5e2b2920,18,42),(0xa081d09e,18,43),(0xf887df2c,18,45),(0x2ee338380,19,36),(0x1e96873c,19,39),(0x1053e35e,19,43),(0x985747eb0,21,34),(0x171fb28,21,39),(0x14aed06c,22,39),(0x11084de40,23,23),(0x242186e8,23,35),(0xf3b61f18,24,36),(0x1668aba8,24,43),(0x183da0a00,25,34),(0x1f17f6000,28,28),(0xbcd831c,28,39),(0x3fe9e8c0,28,42),(0x32715ac,28,43),(0x2aedf33f0,29,36),(0x1582c638,29,43),(0x9d2a1c8,30,45),(0x25ea1ca60,31,34),(0x12c01b08,32,43),(0x76a9b98,32,45),(0xc86e53c,33,45),(0xd29beb96,34,44),(0x3e82768de0,35,36),(0x39cf3e4,35,42),(0x1201d8118,35,45),(0x68cf8ace,36,44),(0x3f17df2,39,39),(0x66a0ffb2,39,40),(0x6396bfb,39,42),(0x1045b2cb,39,45),(0x36c0f7b,42,43),(0x120f8f78,43,45),(0x10d750b,44,45)]
def sqs : List (SquareTerm 13) := [(0xe717a90c0,![0,0,0,0,0,0,0,1,0,0,0,-1,0])]
def scale : ℕ := 1
def width : ℕ := 58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C22.N0

namespace W22Vega13.C22
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C22

namespace W22Vega13.C23
open QuadraticCertificate FlatCases
def t0 := roots 23 true
end W22Vega13.C23

namespace W22Vega13.C23.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,0x38c2f500,0x111011030211,[.raw 2 0x1575ff5 28 0x1270a21051c051b0a1a0517051505130a0f3e0e050d019b17012602,.raw 3 0x6924924924 14 0x1290126020b020a02070a020c02]⟩,⟨2,0x6c5ceb00,0x1100100111200,[.raw 2 0x17df57f 10 0x126020c020b06012a02]⟩,⟨6,0x220e9300,0x1110110431120,[.raw 4 0x8888883d88888 32 0x1c3290c277d2501fa240c2114201c1f14180c170c0e460d018c0c5a19052202,.raw 3 0x12793cf27f 27 0x3271e210f1c0f1b1e1a0f170f150f1301d80f0f0d019b15032902,.raw 4 0x888888d988888 30 0x52202052901270a240a231220081f1019021708150812020e02b6065a19]⟩,⟨16,0x73965000,0x1310110121100,[.raw 5 0x8ba3084611842318 35 0x192a012702f726192532240a190a180a172a0f05ee0c06d20a05bc073c1908290f0b04,.diag 1]⟩,⟨2,0x7a8da840,0x1111011020011,[.raw 2 0x1575ff5 26 0x1270a21051c051b0a1a0517051505130a0f430d019b15012602]⟩]
def pts : List (ProductTerm t0.length) := [(0x1c25d9e040,7,10),(0x245677a40,7,16),(0x7b7af640,7,23),(0xeeff34640,10,11),(0x568577ac0,10,14),(0x7a1bf2e0,10,15),(0x10201ce000,12,35),(0x13411230,13,46),(0x46e70fe0,14,14),(0x60ee4520,14,16),(0xbe2fabc0,14,23),(0x114f88da,14,45),(0x8b9f5c0,15,23),(0x4e3e5f0,15,28),(0x2bc0deda0,15,34),(0x7fbae210,15,36),(0x183cb83e,15,45),(0x1e249230,16,28),(0xe71d550,18,18),(0xfe90d6a8,18,38),(0x4526be198,18,41),(0x2864280,18,46),(0xf26598,20,45),(0x29392e6,21,45),(0xcbd35880,22,23),(0x5be3ed0,22,36),(0x48d49f70,23,34),(0x63412e0,25,39),(0x890ed10,27,43),(0x4ba142d0,28,31),(0x33a6a9f40,28,36),(0x72ace00,29,39),(0x129ec548,29,43),(0x6a7a7410,30,34),(0x122b67c40,33,36),(0x1f6e090,33,39),(0x43f73ddc,35,43),(0x1babc3c0,36,46),(0x1df288d0,39,42),(0x1d7b658,39,46),(0x9e3d63,45,45),(0x651618,46,46),(0x10a4fa8c0,7,14),(0xc949b960,10,13),(0x69a62480,10,23),(0x18b59a010,10,28),(0x37d5697a,10,45),(0x500cddd40,11,18),(0x6b38bd710,12,36),(0xc8391c0,14,39),(0x22a9f2b4,14,43),(0xabd5588,15,43),(0x4677060,18,39),(0x8ba5998,18,45),(0x76072620,19,36),(0x32168a0,19,45),(0x3b577480,20,23),(0x3fd25160,20,36),(0xf5bbb70,21,34),(0x3fd25160,21,36),(0xf6bb20,21,39),(0x2f2d7d80,23,23),(0x79d62f80,24,34),(0x3b577480,28,32),(0x2e6c2f90,28,38),(0xfab36a0,28,39),(0x11acdb48,28,42),(0x1a12d4e,29,45),(0x2f2a7108,34,43),(0x5b46298,36,44),(0xa681a28,36,45),(0x1bdae9c5,38,45),(0x918660,39,39),(0x1e424c2,39,43),(0x1b7aad8,39,44),(0x88245c,39,45),(0x14942d84,42,43),(0x110bcf2,43,43),(0x555c0e,43,44),(0x16ebaa,43,45),(0x2f060ec,43,46)]
def sqs : List (SquareTerm 13) := [(0x9acf60530,![0,0,0,0,0,0,0,0,0,0,1,0,-1])]
def scale : ℕ := 1
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C23.N0

namespace W22Vega13.C23
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C23

namespace W22Vega13.C24
open QuadraticCertificate FlatCases
def t0 := roots 24 true
def l0 : Linear 13 := ![38,-7,-7,-57,-12,-7,38,-7,-7,-7,-7,38,-7]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
end W22Vega13.C24

namespace W22Vega13.C24.N1
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t1
local instance : NeZero t1.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x93395614bc,0x1111011020011,[.raw 2 0x1575ff5 31 0x12a0129022819210a1e051b191a05150a140f11050f018a0d02c019012602]⟩,⟨82,0x14ad1aaae4,0x3000100111200,[.raw 7 0x2dd3a7497d3a4b972fa74e9 27 0x29263c0c040128322564230a200a1e281b340e0a0d640932070515,.diag 60]⟩,⟨18,0x252ee0cc44,0x400100131200,[.raw 6 0x205a0820820820832820 15 0xa0b02012c2d260a14120e3206050b,.raw 5 0x19ce727ce4f939f39 34 0x92602092a0929122801e1215a1e2d1b01e11a2d155a140187112d0f09da0d02c019,.diag 10]⟩,⟨330,0x17a6501870,0x1005410131102,[.raw 7 0x356ad5ab56ad5ab56ad73e7 33 0x6982c03ad2a01da2802ca211ef81f02ca1a1ef81610be120eba1101b913012b02,.raw 9 0x6ed269294d237690ddb8371bae572 30 0x552619253223121801dc0c01dc070c14253c2312202c1d040e1a0d14030e,.raw 9 0xf886432b9de7c431f0f87c3e2190c 20 0x6424041804018224211d211b191821142112020d,.diag 10]⟩,⟨82,0xb0f83147e4,0x3000100121100,[.raw 7 0x2dd3a7497d3a4be92e5f4e9 28 0x29263c0c040128322564230a200a1e1e1d0a1b3e0d640901c8070515,.diag 60]⟩,⟨82,0x65552ea7ec,0x1113011000211,[.raw 7 0x172e5e9e92e5f4e9d3a4b97 26 0x128322501c82464230a100a0f5c0e0a0d6406051329263c0904,.diag 22]⟩,⟨110200,0xac7a500740,0x6101501413002,[.raw 18 0x1ea477a91e17ab7a91dea4785eadea477a91dea477a91e27e189f8798bf 42 0x532812941204039da02c06e32b01dfec2a01ac98211092a01f01ac981a1092a0160aaede1243de112513,.diag 19920,.raw 17 0x91e34126e5f0d23c72987c3c6a09378a4e824dbbabddd5f0f1a824d 56 0x5c02d5c2822972602a5cc2344ae2222ec1d0dd6191bd4182fe8120dd61101b7f40c09d8091801f5d527019bd023069e1406be0d20b60a0a,.raw 17 0x127ce5e1849f395935c36e9c022f0c24f9cbc3093e74e0124f9cbc30 31 0x197d2242b861d24c81b24c8182b86120a0296ea2406be1b06be182b861408,.diag 78660]⟩,⟨2,0x256c159450,0x1111011000211,[.raw 2 0x1575ff5 30 0x22a022819210a1e051b191a05150a140f11050f760e140d02c019012602]⟩,⟨82,0x6a7afc7f8,0x3111011000211,[.raw 7 0x532e5cbe92e5f4e9d3a4b97 27 0x128322564230a200a1e281b340e0a0d64093207051529263c0c04,.diag 22]⟩,⟨8,0x8e410d600,0x1110410300112,[.raw 4 0x4444c49ccc44c 26 0x128192532220a1d0a180a102a0e140f042b042864267d061909,.raw 3 0x49249e4924 24 0x32a37266e2301f62208201e1c081a1e191e105213030602,.raw 5 0x10843108421084210 6 0x82402080902]⟩,⟨510,0x26f14bf7a4,0x7116051040312,[.raw 10 0x20b82e0b82e0b82e0b82e0b82e0b767d7 33 0x12b0209c82c05972a01ec2803fe212fe81f03fe1a2fe81621ae120eba1101b913,.raw 8 0x8080801ce48080808080808080 31 0x12a06f026192501be203c1d3c1b01b41a46183c163c11049e0e0617642402,.raw 10 0x1643d8f659290ae0f6bd2f4bd2f44a128 31 0x1e2578231620441d0c0e2e0d02d40c3c031001af2619253223161802d4070a,.diag 60,.diag 500,.diag 400]⟩,⟨10,0x84ca635480,0x4300100111200,[.raw 4 0x99dd3dd333ddd 25 0x526040c040b060525021b0215060e0a0a0a090a070a060511,.diag 4,.diag 4]⟩,⟨9750,0x27931b1470,0x7610510403112,[.raw 12 0xaa1aa1574aa1aa1574aa1aa1aa1aa12ea2eaaa1 37 0x24c82c029e2b13e72a0f9e2101b6e81f0f9e1a01b6e81653ef1216ac1125130d2802891204,.diag 7125,.raw 14 0x1a6298689967b1e1b54982a7fcd273495dd14ea3c3ad6d 56 0x112b01e12714c12302c01e07981401e11001820e01820d11ca0a124b2d2f2814c12602f72508e52301961d04d819039a120ed30b02f70914,.raw 14 0x1d2197ae5ebc68eeb574865eb7485d217485d218bf62fd 30 0xf2b29822403c218060f2803c21d03c21b03c21402ac1201961105ee090e,.diag 1125,.diag 6375]⟩,⟨13430,0xd4fef89d4,0x1101601514302,[.raw 15 0x3c9879311471e4c3c988a38f261e4c3c987931147228e710e 36 0x3b4120201fbe82c0188b32a0abf2868f62109eb881f68f61a09eb881604f4f41201b911,.raw 12 0x2e4b68b682e4b68b68b68b682e4b68b68b682e4 40 0x14b82c1aaf2a04ebd3250fe8210287d6200fe81a0287d61866981466981102edee0e1e1503b41e02,.diag 1090,.raw 14 0xbbb2eeeae72eeef29ab9cbbbdeb5881cdaeae7ab9d43f 60 0x3a42d032901ca2801c9c82324aa2207a21d07a21908c21318a61101820d0193d40c6faa09051901da2b01da28019bee273fef262aca2308c20d050d,.raw 13 0x128e5055b4251db12b68282a51c5c89475b42da0a0a 29 0x57f2240abf1d078b1b0abf1823140abf12020d08c22401da1b058e1406]⟩,⟨1950,0x31917e48d0,0x7610510403112,[.raw 11 0x50fa1f01a87d0f80d43e87d0fa1e0508c613 42 0x6c2c01bd2a14992502bc21019620049c1f02bc1a019618049c16741101960e08171a2b65280289120507,.diag 1425,.raw 12 0x6798d131d75a7f04df9b2b74b745e38d160b8ae 52 0x3a2b582801e12714c12302c01e07981401e11001820e01820d11ca0a05150f2d048d264b2501e1231e1d7819521102f70b4b0912,.raw 11 0x34ca1d43bb36d0699439a634c698d328750e 18 0x89a245a18045a1d5a1b5a145a120196090a,.diag 225,.diag 1275]⟩,⟨9718,0x11594edc34,0x7110610504312,[.raw 14 0x171d4b1c971a136f673e252c7d5ff241c1fcf8925c7241 63 0x72b7928109b2734de2501abf02437bc2308d61e4bb00e0bd20d3cf80a051501fa2d1fbd2b1fbd280692f5260198ac233cf8184be41229b40e06dbb0091913,.raw 15 0x43e47ad0f5a21f23d687ad0f5a1eb443e47ad18d79eb443e4 43 0x2cc1e024de82c5eb72a11c9fb252ca82107b0a6202ca81a07b0a61803858814038588110ab5ae0e019615,.diag 1280,.raw 15 0x4000800100020004000800197da0004000800100020004000 8 0x4bf622024bf60602,.raw 12 0x8144d6e2cecae2c8144d68144d6814814e2c4d6 26 0x26ca2401a61d03de1b03de1803de120a02b81d03de14019e0906,.diag 6118]⟩]
def pts : List (ProductTerm t1.length) := [(0x91467d021de,3,10),(0x92f58fa3ce,3,29),(0xb3367ec036,3,36),(0x2372658354,3,37),(0x2726a63f7a,3,45),(0x33bf22177540,6,9),(0x6049ad5eb44,6,11),(0x4cca9f1ed3c,6,35),(0x17d89e79a5c,7,10),(0x1a1c4811cc30,7,12),(0x281736d06e0,7,20),(0x4647ffd971,7,40),(0x6953085c534,10,11),(0x37503948704,10,30),(0x8d22c5a7ffb,11,38),(0x1a9699eb3c,11,40),(0xd8065761bf8,12,35),(0x329577593b9,12,37),(0x226ffc6917,13,40),(0x3e074adbe3,13,43),(0x1d72b119d4,14,43),(0x17f52ae1977,16,37),(0x9b2ce8d71,17,43),(0xb45c9dfaf1,18,37),(0x5f808996ed,24,38),(0x4216a0509,27,43),(0xa00dbf59f,28,43),(0x1daf9ff110,29,30),(0x13e752611c,29,40),(0xaea22a41f,30,40),(0x105a3a23c4,30,43),(0x54c3bf7b408,35,36),(0x2a9499528e,35,40),(0x29013310ea,37,40),(0x12e245593,40,40),(0x8e6b4f14,40,45),(0x1077a156170,9,12),(0x9146851fb,3,38),(0x28b476b628,6,29),(0x3b3bdf1f8,6,45),(0x3ef1d09d57,7,38),(0x3817e894,10,43),(0x5a24206114,11,32),(0x31a699e0f8,12,30),(0x30853b9722,12,38),(0xa36e188,12,45),(0x1d84aed0,13,30),(0x411bfafff,18,38),(0x116004e32,20,43),(0x282200ff9,22,43),(0x944b40cf,23,43),(0x771fd9d7,30,37),(0x3d47c1a3d,33,43),(0x3ad3776cd,38,40),(0xe55879d,39,40),(0x1e01137e,40,43),(0x1be49bec,42,43),(0x5b529d2c5,1,43),(0xa0577148,2,43),(0x883e59e9c8,3,12),(0x40112485c,3,13),(0x31795844e,3,14),(0x13de8d272,3,15),(0x9f9f7f8e,3,16),(0x406dd01b58,3,32),(0x20271ac,3,33),(0x3afe35cd1,3,43),(0x79af7b583,3,44),(0x1fd7ca46f,4,43),(0x5b291738,5,43),(0x426004ae5,6,37),(0x1bbaf74b,6,38),(0x9a4bee0d8,6,43),(0x3de2bed0,7,32),(0x1f23b058,7,35),(0x234ee478e,7,43),(0x335b0ad0,9,29),(0x14e504ce5,9,40),(0x6b7e44b6b,9,43),(0x25fd0225f,11,43),(0x239fc50,13,20),(0x19f7918,13,35),(0xb9fad70,14,35),(0x25a833b7,15,43),(0xeaeebde,16,38),(0x5672d53f,16,43),(0x66df26d33d,17,37),(0x2c9b4bfea,17,38),(0x1cc9f3ac,18,40),(0xe6c779fa,18,43),(0xea18ab84,19,43),(0x6eccafc,20,24),(0x1a6786ff9,21,43),(0x4af30de5e,23,38),(0x654edc6a,24,43),(0x4e1d51c0,25,29),(0x18bb9b683,25,40),(0x12b829c77,25,43),(0x3b141b6ea,26,43),(0x11cfab46,27,40),(0x6ccdcb41,28,40),(0xafc5074,29,29),(0x17b2e3b37,29,43),(0x2503f202e,31,43),(0x21e81a4b,32,40),(0xd355d8bf,32,43),(0x2896a11f,34,40),(0x15e5a37b4,35,43),(0xe8e77960,36,38),(0x97506d9e,37,43),(0x36e4a47b,39,43),(0x3342dc8,40,41),(0x452347ec,40,44),(0x18284b64,41,43),(0x2dfe2e2,43,43),(0x89d4b8,43,44),(0x457dd9c,43,45)]
def sqs : List (SquareTerm 13) := [(0x4ca534714,![1,0,0,0,-11,1,-5,16,-3,12,10,-12,8]),(0x6b7e2f78,![13,-20,14,2,-2,-5,-2,-6,0,-16,-20,6,6]),(0xffd91e8,![34,20,35,-26,-101,-114,256,31,-33,-83,160,194,-135]),(0xaaa46960,![8,-30,7,-3,18,6,17,-64,44,-46,-40,26,-42]),(0x1e4fb78,![148,-200,148,-66,-205,154,-81,-20,13,196,-250,-256,171]),(0x719fde88,![8,-10,8,5,2,-8,5,-14,-9,-3,-10,16,6]),(0x51458ac,![9,-50,9,132,76,100,-164,61,-66,5,-210,-256,163]),(0x1cf443d1c,![8,-10,9,-5,-15,-1,5,-1,-3,-7,0,16,1]),(0x82090574,![0,0,1,6,-8,-2,-16,12,4,-4,10,-2,1]),(0x3d8faa38,![35,-40,37,24,-15,1,-14,-2,-38,59,-60,-57,64]),(0x1c24e84834,![1,0,1,-3,-2,0,4,-2,-2,3,0,2,0]),(0x1726bbc,![72,-140,73,12,144,-86,88,-147,-61,-256,-210,157,41]),(0x100e410,![23,-10,23,-12,-243,18,90,85,168,-256,200,198,-236]),(0x39927fc6e8,![1,0,1,-2,-2,0,4,-2,1,1,0,1,-2]),(0x181b58d8,![22,-40,23,32,46,-6,-7,-64,-8,4,-90,-20,29]),(0xf34e96d1dc,![0,0,0,1,-1,1,-2,1,1,0,0,-2,0]),(0xfe84978,![36,-70,47,16,-16,30,-39,-39,30,-64,-100,-14,27]),(0xad05c0,![90,-40,112,39,-276,-12,117,59,46,-22,100,75,-63])]
def scale : ℕ := 1
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t1 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C24.N1

namespace W22Vega13.C24.N2
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2
local instance : NeZero t2.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9396246,0x1111011020011,[.raw 2 0x1575ff5 31 0x12a0129022819210a1e051b191a05150a140f11050f018a0d02c019012602]⟩,⟨510,0x48dc46,0x7116051040312,[.raw 10 0x20b82e0b82e0b82e0b82e0b82e0b767d7 33 0x12b0209c82c05972a01ec2803fe212fe81f03fe1a2fe81621ae120eba1101b913,.raw 8 0x8080801ce48080808080808080 25 0x18726232514200e1b141a0e150e110e0f4a0e640914642402,.raw 10 0x1643d8f659290ae0f6bd2f4bd2f44a128 31 0x1e2578231620441d0c0e2e0d02d40c3c031001af2619253223161802d4070a,.diag 60,.diag 500,.diag 400]⟩,⟨342,0xb05f6bf,0x4300100121100,[.raw 9 0x14776eaf5655d5eacabab2a95757ab 28 0x1ab26640c01be0b060a2d092c641d641501f20d03f40703c206050f,.diag 190,.diag 100]⟩,⟨558,0x6a1d55d,0x4300100111200,[.raw 10 0x19baf717c5ce9c5f173a4e93a717c5f17 35 0x2972602fc0c5a0b060a2d092801e12601e12507b62302fc1b02f00e5a0d03c2060513,.diag 90,.diag 380]⟩,⟨558,0x3eee0ac,0x5400100131200,[.raw 11 0x28474d00200400801002004008018ba00400 32 0x2fc0c5a0b040a2d09280cd42601e12507b62302fc1b02f00e5a0d03c2060513,.raw 10 0x317c5f17c5ce9c5f173a7173a4e9c5f17 44 0x297260202972920d9210af31e15e61c15e61a15e6180af3170af3150af31115e61015e60e01bdd10d01cd19,.diag 90,.diag 380]⟩,⟨82,0xe4f9d98,0x1113011000211,[.raw 7 0x172e5e9e92e5f4e9d3a4b97 28 0x128322501c82464230a1e0a0f5c0e0a0d320c3206051529263c0904,.diag 22]⟩,⟨5850,0x350227b,0x60540131102,[.raw 13 0xe7473a39d1ce8e7473a39d1ce8e7473a232aaf9b26 34 0x362c142a02a220028e1f461b02a218028e16461502d412460f02a20e16412b1d2804,.raw 13 0x1e38f1c461bc7075e8c378e0ebde383af1d7a30d186 16 0x412c0cd9270a942606058a1109920d04,.diag 3250,.raw 14 0x1ec17b05ec17b0759b7b05ec17b05ec17b0646b91adec1 27 0x1d28023a2b2dda2404c91d04c91b04c91804c914051204c4110211,.diag 3250]⟩,⟨4860,0x41c4c97,0x1101501410302,[.raw 14 0x1ec07b021e07b01ec08781ec07b01ec07b021e087831bc 34 0x1a012025b902c31ae2a03e62825fc2103c7d01f25fc1a03c7d01601e0b01201b911,.raw 12 0x67b75299b67b99b99b75299b6bcc2599b99b432 36 0x602c272a19ee260aee2504ac1b04ac15018114088c1104ac0f0e8c0e03150d2d01a01e04,.raw 13 0xae25714ed95c52ee9db2b8b57ca1a9774eda76ce02 36 0x492c352a5a2937ee2305da120bfa1104f60d050f102b142a102808ea2703902607e8230c,.raw 12 0x66558ea4d665e35a4d58e6656ecbaba4da4d58e 26 0x1b2a0b962401f31d2b1b01f31801f3120c1b2d07e82401c81b06]⟩,⟨233730000,0x31a8a9a,0x1001650411302,[.raw 28 0x504430daaeccf1aaeccf1504430d3d96643d215d55aaeccf13d9664356b164b7dda6afb796fbfb39ebfbf15c1eb 83 0x1c394a32b3999a52a01cea4f0282ef587bb2609e590b22303f5a0941d05eff09e0e40f4b4c80c2daa93e4091241f5c02c0d8df8287f83e22604ddfbbd2516d589f2230988b7941f06e68f800e13caa0e40710,.raw 25 0x4caebabbc5c25de2e10995d75778b84bbc5c25de2e12ef17084caebabbc5c25de2e12ef17084caeba 51 0x2fe8da2c15fffab1260ec3cca92505e7ebaa1b05e7ebaa1501ef8bc21407d6f6ec1105e7ebaa0f0ad5bcbc0e1201ef8bc21e02,.raw 29 0x100bd1bd816d17bc0b68bde017a37b00bd1bd816d17bc0b68bdfbf4831b0080fd37f31f4ccb7a7075f4507dacf18ac7 73 0x380e22d429fd82b378f8b281b86f212083ff3f52a06a5aae823288ae7ae2208d2d8fa200490bb9a1e1ee1de1c08a0f6b41950c4a41803bff6f61635bdb21403f5b4a8111ee1de0f18,.diag 0x1090b90,.raw 29 0xcac04949d19e3e4e8cf1f19580929a9a7464813d0444e8cf1f19580928c48f340466aba6409e822274678f93a33c7c 35 0x4fa0c42d05c9a4e41805c9a4e412064fa0c42a37dcefe82405c9a4e41d05c9a4e41b08]⟩,⟨138600,0x8107d69,0x1101601514302,[.raw 18 0xb60b712fe4c19712fdc4bf93065c4bf712fdc4bf712fe635798d5fe227 42 0x7728369212049db40c0605b52c0aea2b0fa8280187ad27028eda260187ad25028eda236ca41b6ca40e12,.raw 11 0x44650911a2344688ca1223478c7511a23284 33 0x122c0a2a01b5e12601b2f9255a1e47ca1b47ca1548a41147ca0f49b40e140a2d02,.diag 46550,.raw 18 0x1f2857b5c6fa637b5c5f7999e77ded71c04e4d4956cc2e62a1b8c95ed71 63 0x2e72c04b52801d2df260193a22302841d35b8191a8c121c861105bc0d028b980b14049b2b07832a77291e8a270a9424028eda232a8e1e2c92140281840a12,.raw 18 0x2487650261c7f24fb5b5216921d94098921da5780b7b6a487671fc94098 30 0x6822a0a942436921d36921b02de183692120c06822d0493a02433b41806]⟩]
def pts : List (ProductTerm t2.length) := [(0xf2c32d60,6,11),(0x3796c5a2,6,29),(0xf200a8b1,6,35),(0xf901f2,6,40),(0x3d7bd22,6,43),(0x1b6954d8a,7,12),(0x35ed65e,7,29),(0xd49fefc,7,35),(0x4b659efb,9,12),(0xa9b963f3,9,36),(0xda1c8eb2,10,11),(0x1d101d0c,10,30),(0x3775e8d,11,29),(0x1b496232,11,32),(0x2738776f,11,38),(0xe5a3954,12,25),(0x238d0da3,12,35),(0x4d29d665,12,38),(0x2da4434,12,45),(0x2f2789c,13,40),(0x3311fd0,13,43),(0x134535c,14,30),(0x2e4eb9a,14,43),(0xffee9,14,45),(0xd67e4c,15,43),(0x15df1a46,16,37),(0x17155bab,16,38),(0x34ad09,16,43),(0xa93827,16,45),(0x58ee7bb,17,35),(0x2bf23b,17,43),(0xda377c,18,43),(0x62a180,19,43),(0x76ca084,20,25),(0x72a2c8,21,40),(0x5d07c,21,43),(0x321f94,21,45),(0x6bbbff4,23,35),(0x55daf6,24,45),(0x83f5fc0,25,29),(0x5734add,25,35),(0xb30bfd,25,40),(0xd758f6,25,43),(0x11b1915,25,45),(0xc2fe44a,29,30),(0x795d30,33,40),(0x66e93d16,35,36),(0xb9c7482,36,38),(0x1b0cef2,36,40),(0x13a198d,37,40),(0x2c6fc8,39,40),(0xe0ca4,40,44),(0xadc7b,40,45),(0xed3e0,42,45),(0xa148365,6,9),(0xe5e9eb5,6,14),(0x9c9476,6,42),(0x59d3a,7,45),(0x368da36,12,43),(0x28281e,13,42),(0xa60402f,17,38),(0x13ca387,20,36),(0x18a70c,20,45),(0x190f72,26,43),(0x111cee,27,40),(0x52c6eab,29,36),(0x3724b2,29,40),(0x920191,33,43)]
def sqs : List (SquareTerm 13) := [(11057,![69,42,69,130,-256,29,200,171,-194,61,85,-75,172]),(5849,![15,-67,15,-118,11,101,-256,65,-63,112,-116,-133,196]),(0x31301,![11,-27,11,29,7,27,13,-64,29,-51,-43,22,-35]),(0x1af503,![0,1,1,3,0,-1,4,-3,-2,1,0,1,-1]),(51925,![41,-114,89,-5,71,57,-32,-170,34,12,-256,-82,25]),(0x7f85b,![3,-5,3,10,13,-8,4,-16,-12,-9,-10,13,7]),(0x15c3db,![1,-2,1,8,-7,-4,-10,0,12,-16,10,12,-9]),(28532,![31,-41,31,-207,-217,235,-162,256,-1,7,-34,-156,211]),(0x27d68,![17,-13,17,24,-64,5,-2,11,34,-53,30,43,-33]),(18732,![119,-98,119,-152,-91,-22,256,-71,-157,21,-90,153,108]),(0xa113e1,![2,1,2,0,-16,0,7,11,6,-2,11,1,-6]),(0xe8a2e,![4,10,4,-23,-18,2,5,25,-43,64,5,-23,49]),(0x47e15,![7,-4,7,-30,6,-11,64,-45,6,41,-12,19,-35])]
def scale : ℕ := 0xd3791d56ff5443475c4da08ebec80
def width : ℕ := 168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t2 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C24.N2

namespace W22Vega13.C24
open FlatCases
theorem solve1 : AffineWireTree.Solves t1 goal := N1.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := N2.conclusion
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C24

namespace W22Vega13.C25
open QuadraticCertificate FlatCases
def t0 := roots 25 true
end W22Vega13.C25

namespace W22Vega13.C25.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨2,0xee4b6,0x1100100111200,[.raw 2 0x17df57f 10 0x126020c020b06012a02]⟩,⟨2,0x7bc90,0x1111011020011,[.raw 2 0x1575ff5 31 0x229022819210a1e051b191a05150a140f11050f0a0e01800d02c019012602]⟩,⟨1780650,0x51ecd,0x1710610504312,[.raw 20 0x8edca8edca8edca8edca8edca8edca8edca8edca8edca8edca1e2784b4eebc040 47 0x19ac92c2b9e2b0e8ba92604839e1f04839e1b04839e1604839e150886bc1204839e1005d1aa0e141cf32b48912804,.raw 22 0x1c8f8c723e31c8f8cb05ee1c8f8c723e32c17b8723e31f7c603fd0d37bb36723e32c17b8 45 0x1818c2d0cb6bc100405ecea2a4fc32855b3eb26069b9e1d03efda1b069b9e1903efda15069b9e122294de0e12,.diag 0x16643a,.raw 22 0x17395965b66d3ae5153aae6dfc7f5ce565f51cfc9940eb0faba27085e44ab5f9cb5c7f59 73 0x1cf3292b9e282efbdc230ba4f62202eae81d04ccc21402baa6100bd3aa0e07aad6091236802b2fd6292f862827d6a926099da02406ac8e2304ccc21e02eae81904ccc21209b2ac0614,.raw 21 0xdb37c89f4244fa1374b3521c006d9be44fa11b66f921c006d9be36cdf227d0913e84 33 0x49b5a22403c3b41b02eae81803c3b41403c3b4120a03c3b41d58cc1826939a0906,.diag 0x156c60]⟩,⟨2,0x43fed,0x1110011000211,[.raw 2 0x15f5ff5 25 0x42d012c03902401c8230a1e01820e320c01e10f0126020904]⟩]
def pts : List (ProductTerm t0.length) := [(0x316e16,7,12),(0xa2e63,7,16),(0x20cb1e,7,20),(0x1995c3,10,30),(0x4a7e2c,11,29),(0x4c9064,11,36),(0x1f6c7d,11,38),(0x91c37,11,45),(0x46bde1,12,25),(0x6fd6c2,12,35),(0x79814,12,45),(37599,13,40),(0x1c6e7,13,43),(0xab848,14,14),(0x9410e,14,16),(0xa86d8,14,20),(0x438ab,14,29),(0xaad35,14,30),(0x254f4,14,32),(0xf865e,14,35),(16291,14,43),(39780,15,40),(18033,15,43),(30245,15,45),(0x134613,16,38),(0xcae3b,16,42),(24204,16,45),(0x1b89dc,17,38),(0x9d483,18,42),(0x618c4,20,25),(5881,21,40),(76113,21,43),(27225,24,43),(0x4ff22,25,35),(0xbd67f,25,38),(9624,27,29),(8018,27,43),(0x7b05d,29,30),(0x41bb3,30,32),(37339,30,43),(5903,32,43),(10722,33,40),(0x427e95,35,36),(26701,36,40),(0x20369,36,43),(27596,36,45),(77779,39,40),(0x2a323,40,42),(756,40,44),(4052,41,45),(43900,8,45),(0x639bb,9,36),(0x2a424,10,18),(28882,10,40),(0x166a2a,12,24),(0x258408,12,42),(91288,12,44),(0x26926,16,24),(0x7d952,16,39),(18133,17,43),(78857,18,29),(0x6c1dd,18,36),(1882,18,45),(40833,20,20),(25452,20,30),(0x5d40a,20,36),(4890,24,45),(27483,25,40),(1626,25,43),(13327,29,29),(14113,29,45),(29981,30,40),(0x65b30,30,42),(40404,31,43),(779,32,40),(0x48d8e9,34,36),(35990,34,45),(163,40,41)]
def sqs : List (SquareTerm 13) := [(0x4818b8,![0,0,0,0,0,0,0,0,0,1,0,0,-1]),(0x30d4b9,![0,0,0,0,0,0,1,0,-1,0,0,0,0]),(0x2487fd,![0,0,0,1,0,0,0,-1,0,0,0,0,0]),(0x315abc,![0,0,0,1,0,0,0,0,-1,0,0,0,0]),(43,![21,39,21,35,-182,172,256,-25,59,104,-28,-108,-91]),(7088,![13,-16,13,16,-4,-7,-1,-7,4,-7,-16,4,-5]),(22,![15,-39,15,-1,139,54,-32,-93,-189,240,-237,-236,256]),(30,![45,-20,45,-206,119,-177,256,-147,-69,118,-31,223,-44]),(46,![10,-15,10,-110,57,-120,103,-16,-69,-129,50,256,-50])]
def scale : ℕ := 0x1067c32af4
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C25.N0

namespace W22Vega13.C25
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C25

namespace W22Vega13.C27
open QuadraticCertificate FlatCases
def t0 := roots 27 true
end W22Vega13.C27

namespace W22Vega13.C27.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 2 → CachedRows.Data := ![⟨227700,5151,0x1110110654302,[.raw 17 0x1143d8a1ec50f6287b143d8a1ec50f6287b143dba75ae0fcaf23143d 36 0x3d72d0e822c12aa2b20ac1f6be81b20ac166be815018c94126be80f1203ef2d07c62804,.raw 19 0x3e55c7cab8ff845f2ae40f417fc22f957207a0c0f4181e83d7b41ff08bfe11 31 0x9f11110e10e0402a8be2602a8be2576cc1b76cc156cdb1176cc0f65eb0e0e,.raw 19 0x40861810c3021860430c289b810c302186144dbde7ce82c2fc74a0430c0861 38 0x5f72e01e72d19e40e020701e72b01e72807de1f19e41e07de1619e41421c21218bcb6030211,.raw 18 0x6ace1ab385219f910820af14867e442082bfe442082bc20aff2e37cb8d 44 0x31b52113e21f1dd31e13e21a1dd31713e2161dd31527c413039f8a0f02a8be091406f9ba2909f1111dd30d06,.raw 19 0x3d67e7acfcf59f9eb3f3d67e7acfcf59fba7f93d67e7acfd24caa49953d67e 49 0x7c6280214be280f8793271ad1c9265aaaf22301b1f21c0682ee1b01b1f2170682ee150c85dc130682ee1001b1f20f0d17]⟩,⟨1650,3041,0x1100100114302,[.raw 10 0x1b36cdb36cdb36cdb36cdb3c47116cdb3 23 0xd2c112b07281e1f641b1e166415018212640f12072d02,.raw 11 0xc718fce79c8c7e73ce4638c718fce79cf39 14 0x6b9260cf20c0cf20b0606b92a02,.raw 12 0x84d84d84d84d84d84d84d84d84dd616ef84d84d 23 0x72d02172e072b07281e1f641e1e166414018212640e12]⟩]
def pts : List (ProductTerm t0.length) := [(4122,10,24),(729,10,40),(11492,11,29),(22397,11,32),(37433,12,24),(6798,12,25),(1270,12,43),(377,13,45),(13218,14,14),(20342,14,16),(1866,14,27),(3924,14,29),(277,14,32),(94871,14,38),(1049,14,40),(9287,15,16),(937,15,40),(192,15,45),(2443,16,21),(474,16,24),(48910,16,38),(24536,17,41),(62,17,43),(46,17,45),(121,19,45),(241,20,20),(1002,20,27),(916,24,32),(4695,24,34),(19935,24,35),(10060,24,38),(1268,27,27),(383,27,40),(13550,29,36),(15104,29,38),(41,29,40),(173,32,40),(43522,34,36),(1268,34,40),(0x20597,34,41),(68212,35,36),(1159,35,43),(99182,36,41),(702,36,46),(0x233eb,38,38),(3440,38,40),(1408,2,40),(8218,8,34),(32352,11,38),(3142,12,16),(33015,12,41),(1517,16,17),(396,16,18),(837,16,25),(501,16,44),(164,16,45),(64,17,20),(222,17,30),(2859,17,39),(20,17,40),(124,18,35),(6259,20,30),(15520,20,34),(8222,20,36),(164,20,40),(81,21,40),(106,21,45),(2451,23,34),(7,24,40),(2213,24,41),(34,24,43),(7269,25,35),(129,26,45),(911,27,29),(12862,27,34),(215,27,45),(7414,28,36),(98,28,45),(2924,30,34),(23745,30,36),(15,30,45),(1717,34,38),(12722,34,39),(418,35,45),(42228,36,38),(831,36,43)]
def sqs : List (SquareTerm 13) := [(20588,![0,0,0,0,0,0,1,0,-1,0,0,0,0]),(17,![5,7,0,7,-16,13,14,-16,10,10,-14,5,6]),(11,![18,-30,38,-30,-18,38,34,47,-20,-20,-16,-64,58])]
def scale : ℕ := 0x4061cf430
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C27.N0

namespace W22Vega13.C27
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C27

namespace W22Vega13.C28
open QuadraticCertificate FlatCases
def t0 := roots 28 true
def l0 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l3 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t7 := AffineClosure.positive t3 l3
def t8 := AffineClosure.negative t3 l3
def l8 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1,-1]
def t15 := AffineClosure.positive t8 l8
def t16 := AffineClosure.negative t8 l8
def l16 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,-1,1]
def t19 := AffineClosure.positive t16 l16
def t20 := AffineClosure.negative t16 l16
def l4 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t9 := AffineClosure.positive t4 l4
def t10 := AffineClosure.negative t4 l4
def l9 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,-1,-1,-1,-1]
def t17 := AffineClosure.positive t9 l9
def t18 := AffineClosure.negative t9 l9
def l18 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t21 := AffineClosure.positive t18 l18
def t22 := AffineClosure.negative t18 l18
def l22 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t23 := AffineClosure.positive t22 l22
def t24 := AffineClosure.negative t22 l22
def l23 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t25 := AffineClosure.positive t23 l23
def t26 := AffineClosure.negative t23 l23
def l2 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
def l5 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,1,1]
def t11 := AffineClosure.positive t5 l5
def t12 := AffineClosure.negative t5 l5
def l6 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t13 := AffineClosure.positive t6 l6
def t14 := AffineClosure.negative t6 l6
end W22Vega13.C28

namespace W22Vega13.C28.N7
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t7
local instance : NeZero t7.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1e214c,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨14,0x1a6194,0x3000100111200,[.raw 4 0x5fff1ff111fff 31 0x7260a0c04052f142528230420041e041c101b1c0e040d320928070a060f19,.diag 10]⟩,⟨770,0x243010,0x1111041030021,[.raw 11 0x3e47c8f91f242a7c8f921542a854f93733e4 37 0xe0e0211e3300e2b12a92505a01e0eb81d07aa1905a014028a1203961107aa1003960d1317,.raw 10 0x9b26c9b26f57b049bd5f57d5f9d26c9b 30 0x372501dc23581d1611080e580d03b80c6e0a6e03120381260e0e04a60706,.diag 220]⟩,⟨14,0x3ad18c,0x4000130121100,[.raw 4 0x5fff15f1f11ff 45 0x6b930082d202c0cf22402c020058a185a175a0f0a0e0a0d02f715052514230220081d020e080d0a090a030511,.diag 10,.diag 10]⟩,⟨2,0x113738,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨4,0xc96f0,0x4300100111200,[.raw 3 0x59b2d925b6 25 0x226010c020b06052e0525021b0214060e0a0a0a070a060a11,.diag 2,.diag 1]⟩,⟨2,0x5be7d8,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨4,0x217480,0x4001100131200,[.raw 3 0x6d92d925b6 25 0x2260409040a300a2f0a2e14240420041f080e040d140c0f13,.raw 4 0x58888888c8888 21 0x30c020f2605250a230220041d040d0a091e070a11,.diag 3]⟩,⟨200,0x284880,0x1101601514032,[.raw 9 0x9075485d4ea90ba9d4ea7548643b2 42 0xb125a0c0413dd2f04a62e372c0b2b0b2a0da42802932702932602ca1f01dc1b6e1702ca1604a60a321b,.raw 3 0x63b6c71db1 20 0x5300525021e021d0213020d02f201020f011402,.diag 10,.raw 8 0x7f5cb65c5c895ced5ce389b65c 33 0x3c22e0b2a092903c226461b07840b03c2070a0f553005270a23091d121c500a0c,.raw 9 0x10b6cc2da99c9c36616d985ce216d9 18 0xa1d011b01180a12086424091b09180a1408]⟩,⟨60,0x1bd9b0,0x1010510403120,[.raw 7 0x3088c1abf6125fd37ed7649 40 0x4140110020e010d0802cf300129502601be253c240c20401e01a81d2e1914132c122a0d780b161b,.diag 45,.raw 6 0x11d16bf95affaa4515af 33 0x1e30052e052614233c0a020b192e062a092901e12801af2664231e1b04d80b1411,.raw 6 0x2199cea672686185c726 18 0x2824021d011b021802140a011b0212140906]⟩,⟨20,0x23a1e0,0x1001301210001,[.raw 5 0x4ef498c2704c63a9 23 0xa2e0118040530052f0a27021e021d021c0210140b0211,.raw 3 0x6276c76d89 14 0xa24011d011b011401120a011802]⟩,⟨1210,0x165724,0x6050410301120,[.raw 11 0x2f5a734e7a0a874ab76543e7950e6d6e7dd9 46 0x3f930012b372603d624361d361b16140c120a112010144b30502e502501d223202001921d600d04880901d20312,.raw 12 0x7c08608607c07c07c07c0c7a7c07c08608607c0 43 0x20170244e03025c02f60d72e702d502a0290293b97270fd0260f802015a01c08e01401a28e0b1fa009231b,.raw 12 0x75c8c482e75cc1678e8c475c82475c78e82e8c4 22 0x201828140a120609ba24791d791b391829146512020d,.diag 150,.diag 1100]⟩]
def pts : List (ProductTerm t7.length) := [(0xad69d4,3,13),(0xb72fd2,3,15),(0x852bae,3,23),(0x5c9ab21,7,10),(0xaffc21,10,13),(0x5aaa89,10,14),(0xdfd40f,11,32),(0xeaf4d4,11,36),(0x216eba6,11,38),(0x17999f,11,43),(0x35b264e,12,37),(0x22bf40,12,43),(0x4904a3a,12,47),(0x615058a,12,48),(0x376112,13,20),(0x816cc,13,43),(0x83ea67,13,46),(0x1e0e97,13,48),(0x10689e,14,14),(0x1ced0,14,42),(0xa4578b,14,48),(0x1ecd87,16,32),(0xe28169,16,38),(0x248dc,16,45),(0x4aa43,16,46),(0x57f6a7,16,47),(0x9397b,16,48),(0x34a201,17,29),(0x2be78,18,43),(0x77cd9d,18,46),(0x21fbe1,18,48),(99216,20,41),(0x913599,20,48),(0xb2b79,23,23),(0x15605a,23,46),(0x32d62,23,48),(0x1b19ea,24,24),(0x57c6a,24,32),(0x509100,24,38),(0xa08302,24,46),(0x939bbc,24,48),(0x4df93,29,32),(0x3ea256,6,9),(0xaa5550,6,11),(0x1eb3dd,10,11),(0x626920,7,12),(0x4f94f,3,18),(0x28a373,3,28),(0x1b5db4,6,18),(0x231fea,6,24),(0x6f2b1,7,20),(0x573e2e,9,36),(0x1b062,11,45),(0x23c380,12,23),(0x108c339,12,24),(0xca335,12,27),(0x63fab,12,38),(0x74f4aa,12,40),(0x1033df5,12,46),(50322,14,29),(33250,14,47),(0x193fe6,18,36),(85055,20,24),(85530,20,35),(0x1b07d,20,46),(0x2f6b38,3,24),(1218,6,16),(91892,6,20),(0x37e6a,7,48),(0x1f5d6,9,10),(0x6275f,9,12),(43760,9,20),(0xaafaf,9,29),(43495,9,32),(0x129292,9,48),(20615,10,16),(4400,10,20),(0xa06aa,10,27),(0x6eacf,10,31),(3920,11,29),(19310,11,31),(0x19c08,11,46),(0xcb47b,11,48),(13006,12,14),(8198,12,22),(0xc5514,12,25),(0x1a22f,12,35),(15400,12,44),(32927,12,45),(3168,13,22),(0x2f0c4,14,16),(12234,14,20),(2094,14,30),(1924,14,31),(44730,14,36),(36726,14,43),(5623,14,46),(0x22c86,17,36),(0x3aa0c,18,37),(0x13e098,18,38),(4469,20,20),(52909,20,30),(928,20,42),(30782,27,32),(1184,28,29),(76412,28,31),(86822,28,36)]
def sqs : List (SquareTerm 13) := [(0x241b473,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(0x33c4d5,![1,0,-1,-1,1,-1,1,-3,-1,-1,0,4,0]),(0x3a35a9,![0,3,-4,1,0,1,0,-1,1,3,3,-1,-1]),(0xc93ba8,![0,0,-1,0,1,0,0,0,0,0,0,0,0]),(0x86571d,![1,0,-1,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t7 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N7

namespace W22Vega13.C28.N15
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t15
local instance : NeZero t15.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a9238,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x625b8,0x1011110121100,[.raw 2 0x1d5775f 27 0x530012c0c20021c0c18041702161214040f060e080d3217013102]⟩,⟨2,0x1d3504,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x352dcc,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x2735e0,0x1001100111200,[.raw 2 0x1f5f57f 12 0x126020c020906012f020604]⟩,⟨14,0x1ce578,0x400100131200,[.raw 5 0x10442108421087a10 25 0x80b02053019260a250a240418041502140a0e0a0a14060515,.raw 4 0xffff1ff1f11ff 27 0x7260207294621231e231b231a231746164611230f03d50d019b15,.diag 8]⟩,⟨770,0x1b240c,0x5111041030021,[.raw 11 0x3e47c8f91f242a7c8f921542a854f93733e4 37 0xe0e0211e3310e2d12a92505a01e07aa1d07aa190cae14039612028a1107aa1003960d1317,.raw 10 0x2c126c9b26f57b049bd5f57d5f9d26c9b 34 0x372501dc231620581d080e580d6e096e0310232f02de260e1804a60c03e00746060c,.diag 220,.diag 220]⟩,⟨360,0x15c0c0,0x6110510403120,[.raw 10 0x1f87e1f8831f87e20c7e20c7e1f8d820c 34 0x4100205d031242d07842502e81e02e81d02e81905881402e812029c1002e80d1315,.diag 225,.raw 9 0x10a379bf54e22170efbc34e108dfc3 46 0x2d2f73231422161e091d12182e101909100f31193001e62e55280f270f260525021f101d041b021906170a06021b,.raw 9 0x13f72b95fdda893967ee59fc49cae5 20 0x4624121d091b0918086e24091b0918121412120a,.diag 115]⟩,⟨2,0x88e10,0x1000110131120,[.raw 2 0x1d5775f 31 0x321021e011c021b031a011702151a14011302120111030f030d3c1b013102,.raw 3 0x49b4924924 14 0x1310126020c020708020a020904]⟩,⟨40,0x2cec00,0x6501401312001,[.diag 10,.raw 6 0x198f7659b59b4f8edb59 47 0x1af3101962f04bf2e072a0d29058a2601c822641e018219461802ca123c1002ac09641b052f0a23021e02140a0a0a,.raw 6 0x274dd4fb9d39dd9e79d3 16 0x530021b021206053114240218041408,.diag 30,.diag 20]⟩]
def pts : List (ProductTerm t15.length) := [(0x94b375,3,13),(0xa7132c,3,15),(0x81156c,3,18),(0x2348ee,3,20),(0x651ba3,3,23),(0x7364d1,3,24),(0x38683c,3,46),(0x4e7dc,7,10),(0x22342c5,9,46),(0xa4d91e4,10,11),(0x29ee4e3,11,38),(0x5410398,11,49),(0x1bae62c,12,24),(0x2510d6d,12,35),(0x3585da1,12,47),(0x3228f91,12,49),(0x1bc618,13,14),(0x21f5e2,13,20),(0x67938,13,43),(0x50238b,13,46),(0x2edc98,17,20),(0x558ca,17,29),(0x734f33,17,49),(70469,18,43),(0x2c7fc4,18,46),(0x2f66c8,18,48),(0x48d66,20,24),(0x5b12b8,20,35),(0x465cff,23,46),(0x161aaf,24,24),(0x7fcd4d,24,46),(0x4d6b4d,30,48),(0x3fa3e0,35,48),(0x19bd51a,3,12),(0xb340b1,9,12),(0x1b5f1b,3,14),(0x50b6c5,3,16),(0x1041d6,3,48),(6510,6,29),(0xb8740,6,48),(0xa4ef9d,6,49),(0x8090f8,9,13),(0x261da,10,14),(0x413194,10,16),(0xa06b3,11,20),(0x5a1df1,11,37),(0x117cfa,12,14),(0x153189,12,22),(0xea40a,12,31),(0x642224,12,40),(0x26550,12,43),(9865,13,13),(52744,13,22),(0x3928c,13,23),(11492,13,24),(0x455c4,13,48),(0x24799e,14,34),(0x91401,14,47),(43920,16,31),(11180,16,36),(0x34ad5f,16,38),(0x226ec4,18,49),(0x285a0,20,30),(0x8f464,20,32),(39170,23,34),(0x77ad3,23,47),(0x19b856,23,48),(0xf1310,32,48),(0x389aa5,46,48),(0x61a21,3,9),(0x262c8,3,41),(98950,3,42),(14850,6,11),(0x2be3a,6,24),(0x320be0,7,12),(35995,7,46),(0x7a1c0,9,10),(0x4608e3,9,20),(65350,9,32),(0x4b4ab,9,48),(0x483933,11,12),(0x18e9b4,11,29),(66722,11,32),(0xb7323e,11,36),(49205,11,45),(18010,11,46),(18577,12,17),(0xc9155,12,18),(0x3dd2d6,12,23),(23125,12,25),(0x4f31a,12,26),(0x85cba,12,27),(12517,12,28),(76638,12,30),(0x5ee219,12,37),(0x51db5,12,46),(0x1ed3c,13,18),(324,13,28),(2168,13,29),(4646,13,42),(1908,14,15),(10174,14,24),(65358,14,35),(19653,14,43),(43863,14,44),(0x25b70,14,46),(0xffe1a,14,49),(20113,16,20),(0x594f8,16,32),(0x3983c,16,37),(97070,16,45),(42405,16,47),(31334,16,49),(74346,17,24),(2404,18,24),(0xce9c8,18,37),(10411,18,44),(0x1cf7f,20,20),(17260,23,24),(10476,24,32),(54116,24,48),(0xb72fb,28,48),(0x193e8,29,30),(3782,29,32),(0x2a3f6,30,49),(955,32,49),(91762,41,48),(0x9bd43,46,49),(0x2bd09,48,49)]
def sqs : List (SquareTerm 13) := [(0xb0c714,![1,0,-2,0,1,0,1,0,0,0,0,0,0]),(0x183f08,![1,3,-2,0,-2,2,1,0,-2,2,-1,-2,1]),(0x108505b,![1,-2,0,0,1,0,1,-2,0,0,-2,1,0]),(7525,![35,20,25,0,-48,-32,35,-3,-32,-48,20,58,-9]),(0x174265,![2,1,-6,0,4,-2,2,0,0,1,3,1,-4]),(0x25f53,![0,1,-1,0,0,0,0,0,0,0,1,0,0])]
def scale : ℕ := 1
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t15 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N15

namespace W22Vega13.C28.N19
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t19
local instance : NeZero t19.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1cc58,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨14,45864,0x4000130121100,[.raw 4 0x5fff15f1f11ff 36 0x7260a0c0a07063232012d642502ac231420141e781d0a1c140e018a0d640b01c8095519,.diag 10,.diag 10]⟩,⟨2,5964,0x1110410000312,[.raw 2 0x3577fd7 12 0x12f020904012e0224020306,.raw 3 0x29249249a4 12 0x20c02012f01260209020608,.raw 3 0x4934924924 6 0x22402020902]⟩,⟨2,65980,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨4,20080,0x3000100121100,[.raw 3 0x3db2d964b6 23 0x226030c04053005250a23021e021d060d0a0914070a11,.diag 3]⟩,⟨2,30120,0x1001100111200,[.raw 2 0x1f5f57f 12 0x126020c020906012f020604]⟩,⟨2,67476,0x1000100111200,[.raw 2 0x1fdf57f 12 0x126020c04012f0209020606]⟩,⟨6,76824,0x110110301120,[.raw 4 0x88888888868e8 25 0x20302032d0f25061e1e1d1e19061406121e10060d0a033715,.raw 3 0x72793ff64f 19 0x52f0a22041e021d02180210050d032e020304]⟩,⟨20,0x1a130,0x1501401310021,[.raw 3 0x6d8ec71db1 20 0x102d0b291928281d28190a0d05ee03320f011002,.raw 5 0x2b6cf6b32c7b5b6c 23 0xa2e01180110050b08052f05270a22041e021d0a03020d,.raw 3 0x6276c76d89 14 0xa24011d011b011401120a011802,.diag 5]⟩]
def pts : List (ProductTerm t19.length) := [(0x7ebd0,3,16),(0x135583,3,46),(0xc1417,3,49),(0xabeb4,7,20),(0x13ed2c,7,50),(0x52f0d,9,30),(0x2f7b0,11,29),(0x6e613,11,30),(0x107c1e,11,36),(0xaf019,11,38),(6715,11,45),(0x125782,11,50),(0xb9e9c,12,24),(0x11696c,12,35),(55445,12,43),(0x23be0,12,47),(0x20330,13,20),(14582,13,43),(26430,13,46),(80845,13,50),(0x2cf88,14,35),(11772,14,43),(32990,16,38),(7759,16,45),(0x515db,16,47),(3372,18,18),(53618,18,29),(0x55c62,18,38),(10369,18,43),(99746,23,46),(62950,23,50),(26859,24,24),(6641,24,43),(2283,24,45),(0x2ee9b,24,46),(36530,24,50),(86388,29,30),(91425,29,48),(5585,29,50),(0x3121d,31,50),(0xcb27d,36,47),(0x68669,36,50),(0x1db7d,3,50),(15550,7,35),(0x28857,7,47),(17063,9,43),(0x41c1c,11,16),(60430,11,17),(15900,12,34),(0x7a8be,12,38),(0x58b0b,12,46),(33144,13,13),(0x2344c,13,35),(0x24e1e,13,47),(37492,14,25),(2200,14,41),(709,14,42),(5225,14,47),(34608,16,29),(11177,16,30),(2770,16,32),(820,16,35),(22929,18,46),(25215,20,20),(31015,20,47),(1617,23,43),(3974,29,29),(0x7943c,34,36),(0x8fe58,35,36),(2160,3,20),(2315,3,41),(145,7,46),(340,9,16),(6350,9,36),(3,9,41),(3420,11,32),(2605,11,46),(204,13,41),(2635,14,46),(1824,16,16),(1030,16,50),(50,17,18),(6,18,45),(50280,18,50),(12179,20,30),(4,20,41),(22,20,43),(8990,24,38),(50,29,32),(6,31,42),(320,31,46),(215,31,49)]
def sqs : List (SquareTerm 13) := [(0x3feda,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0xb65c6,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0x1d7d1f,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(0x7c5bf,![0,1,-1,0,0,0,0,0,0,0,1,0,0]),(58750,![1,0,-3,0,-1,3,1,4,0,0,0,-1,-1]),(20050,![1,4,-1,-4,-3,-1,1,-2,0,2,4,1,-4]),(0x1c64c,![2,0,-2,0,1,-1,2,-1,-2,2,0,2,2])]
def scale : ℕ := 1
def width : ℕ := 41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t19 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N19

namespace W22Vega13.C28.N20
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t20
local instance : NeZero t20.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x181cf05c,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨14,0x74594d0,0x4000130121100,[.raw 4 0x5fff15f1f11ff 25 0x7260a0c0a0706052514230220081d020e080d0a090a030511,.diag 10,.diag 10]⟩,⟨2,0x25975bcc,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x667d154,0x110310000112,[.raw 2 0x3577fd7 12 0x12f020904012e0224020306,.raw 3 0x4934924924 6 0x22402020902]⟩,⟨2,0x5f7d1fb4,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨4,0x4267c0b0,0x3000100121100,[.raw 3 0x3db2d964b6 23 0x226030c04053005250a23021e021d060d0a0914070a11,.diag 3]⟩,⟨2,0xa0f9a28,0x1001100111200,[.raw 2 0x1f5f57f 12 0x126020c020906012f020604]⟩,⟨2,0x10c4b080,0x1000100111200,[.raw 2 0x1fdf57f 12 0x126020c04012f0209020606]⟩,⟨14,0x8c2649c,0x111041030211,[.raw 5 0x1e842108421084210 12 0x72f07260e090e06080e0c02,.raw 4 0x1111fb1ffff11 25 0x5251423081d0211020e080d280c0a0a0a03051307260a0704,.diag 4]⟩,⟨6,0x1c7b5594,0x1001001310021,[.raw 3 0x4924924d24 25 0x32d0f25061e1e1d1e19061406121e10060d0a033715020302,.raw 3 0x1fcfe79bf9 19 0x32e020304052f0a22041e021d02180210050d]⟩,⟨140,0x218a5d60,0x1511041030021,[.raw 8 0x7272727295727295729595fe72 30 0x70d021c2d072b01af26461e01d21d01d2194614461201d210089a031415,.raw 8 0x487a4848b1ac48b1d4b1b14848 24 0x192e012d0a1d0b0d320c320a32030e4626070d320b640708,.diag 40,.diag 90]⟩,⟨20040,0x17eff440,0x7101601514032,[.raw 16 0x785878588b7c785878588b7c78587858785878588b7c8b7cc6a0 43 0x7d4120201858a2c46ba2a1fa82105a19c1f0fd41c1fa81a0fd41705a19c1601afc8120fd40f0fd40d4117,.raw 14 0x26a673766a69a99fd09a99cdd7f41cddf4adfd09a99cdd 39 0xfd42d03f52b61ed2627921e75b61d75b61927921275b61032f80d0a1303f51402de0d3adb0306,.diag 885,.raw 15 0x4b4a55bd49ea5a52ad49748ab7b63a2ade974949ea93d2ade 56 0x2bfab3201ecaa2f02bec72e09ed2c04822b5a2a0ce32901a7f2201a961f41a81e5eec1701bd92121419232d2d2741d0230cfc140dd60a0a,.raw 16 0x828878c982884e94c428895e78c9828878c98288895e828878c9 29 0x3f31d01951b01951803f3124ecc090a75ca2402de1b02de1803f31408,.diag 6740]⟩,⟨1120,0x3b376000,0x7650410301120,[.raw 10 0x12396659d4dcd25f5325f5325c97f0753 35 0x1f2d0e2b018c1e02b619018c1804b0100c8e03050f462e052d701d16191c0d01fa030c,.raw 11 0x3398dece5d3b39673377cccdd672ce637cdd 48 0x19b3116100401b9c6320cad2b04b12a07b6291f872605a7d82301b3ec202bea1c1fb41a76861918f6164a9c1201ff19,.raw 11 0x4008010029b72a8010020040080100200400 18 0x2b6240201fa24381d381b3818381438120c,.diag 670,.diag 360,.diag 980]⟩,⟨118,0x2176f2c8,0x300100111200,[.raw 7 0x7b6befd85f7ec2850befdfb 33 0x3b26460b040196311930322e032d032b32253224580e1e0d320a640701fa060519,.diag 70]⟩,⟨20,0x4fce2d0,0x110310201110,[.raw 5 0x1c18f8845f9c42077 21 0xa2f1422081e041d011804101403030f0a2e011804,.raw 6 0x1e8e37b27a379e79e8e3 14 0x118020a24011d011b011401120a]⟩,⟨2,0x70e3518,0x111011000211,[.raw 2 0x3575ff5 12 0x12f02090206060126020c04]⟩,⟨2,0x1036e1c,0x1001001310021,[.raw 3 0x4924924d24 9 0x12d01291905020302,.raw 2 0x1f7dd7d 10 0x12e0203040132020a04]⟩]
def pts : List (ProductTerm t20.length) := [(0x14623606,3,13),(0xa62fe11f,3,15),(0x2777ae7f,3,18),(0x177622f36,3,23),(0x1595d03b,3,28),(0x9f4f555d,3,46),(0x185985fcc,3,49),(0x5b8a6640,6,9),(0x2498f1bb4,6,11),(0x6be22974,6,29),(0x1673954c8,7,10),(0xb43e0c88,7,20),(0x2772d225,7,46),(0x711455d4,9,36),(0x16e2d1c06,10,50),(0xf0421c24,11,32),(0x41fa49548,11,38),(0x18f12b02,11,43),(0x1d1aaff64,12,24),(0x6ab36127e,12,35),(0x2987b58dc,12,37),(0x128ef83e,12,43),(0x37c80870a,12,47),(0x892e1c22,12,50),(0x16946e0,13,20),(0x7cd4f68,13,29),(0x769682a,13,43),(0x2db2b326,13,46),(0x32ca768,14,43),(0x42b75254,16,37),(0x7498212,16,45),(0x2609dc2,18,43),(0x2de7534,20,24),(0x66764083,23,46),(0x2fac2c2,24,43),(0x4f650ca8,24,46),(0x10b9cf64,29,30),(0x1b06758a,31,35),(0xdc4b19be,35,36),(0x957a0fe,45,49),(0xe1439bd0,46,50),(0x4c9960,49,50),(0x78aa300,3,3),(0x1b9a90a0,7,12),(0x571e708,3,14),(0xc970842,3,16),(0xe80d0a1c,3,35),(0x116ed0,9,29),(0xad1225d4,11,36),(0x3e7192e,13,49),(0x15997b30,16,38),(0xcbfcde8,18,37),(0xf658ec,18,38),(0x5bfb53,18,46),(90932,20,45),(0x82a6c2,23,43),(0x5c4f7c,24,36),(0xbfe2fa8,24,38),(0xb454644,3,5),(0x2ade527,3,6),(0x12e393ee,3,7),(0xb6410a8,3,9),(0x38a0609,3,10),(0x2a4f8e3,3,11),(0x46b7384,3,12),(0x19f94f02,3,17),(0x4fe6589,3,20),(0x532930c,3,21),(0x16bb83ae,3,22),(0xc436ce2,3,24),(0x200613f8,3,25),(0x15fc8b0,3,26),(0x7adc05,3,30),(0xc7f379,3,32),(0x44179,3,33),(0x39397c5,3,34),(0x110b405,3,40),(0xfede5ed,3,41),(0x402f33,3,42),(0x4c62ce,3,44),(0x1bf6cc0,3,48),(0x1b1d4,6,18),(0x13dfb2,6,48),(0x3a4c920,7,43),(0x56153e6,7,49),(0x8404180,9,32),(0x27a720c,10,13),(0x1a0c6d8,10,14),(0xc165c4,10,24),(0x3e89ed4,11,29),(0x1a6913f,11,46),(0x2c4d7fc,12,25),(0x4ccd662,13,48),(0x1f2ee7c,14,32),(0x4356b9e,14,35),(0x721e8,16,24),(0x82826c,17,29),(0x41b888,20,50),(0x34a2e34,30,48),(0x84e9c67,37,49),(0xce6d5,38,49),(19000,38,50),(29420,43,50)]
def sqs : List (SquareTerm 13) := [(0x66542674,![1,0,1,0,-1,-1,1,-2,0,0,0,2,-1]),(0x28550,![256,24,-278,0,83,-115,256,28,-131,91,84,2,24]),(0x7e3e462,![2,-2,5,0,1,-4,2,-6,-1,-8,-6,7,-2]),(0x1d682,![244,151,-338,0,-30,-46,244,-186,41,145,189,256,-243]),(0x1a08bcda,![1,2,3,0,-4,-2,1,1,-3,1,2,1,1]),(0x29ac174,![3,10,15,0,-16,-10,3,4,-13,4,6,5,5]),(0x321c2,![121,23,-115,0,102,-27,121,-52,-173,131,-185,-68,256]),(0x18df1250,![1,-4,0,0,0,1,1,2,0,-2,0,0,0]),(0x2b029786,![1,-1,-1,0,2,-2,1,-2,0,-2,1,4,-2]),(0x1cf800e,![6,-3,-9,1,10,-7,6,-8,1,-7,3,16,-6]),(0x21d647c,![0,6,-5,2,-6,-3,0,16,-2,-2,22,0,-9]),(40350,![256,74,-191,-193,-52,-58,256,7,-243,254,16,-61,220]),(0x74cb072,![0,0,0,1,0,0,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t20 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N20

namespace W22Vega13.C28.N17
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t17
local instance : NeZero t17.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0x94c9390,0x1111011000211,[.raw 2 0x1575ff5 28 0x1290a21051e051b051a05170a160a11050f3e0e050d019b17012602]⟩,⟨18,0x15d66c80,0x4003100111200,[.raw 5 0xfce5e7ce4e73e739 15 0x9260a0c0a0906012c0a1e120e0507,.diag 10,.diag 10]⟩,⟨90,0x5a9e82c,0x1050410131120,[.raw 7 0x3b9f16293773ddd976ee7cf 53 0x2c531048d30089a2f242d4c2b022901961f018c1d028e1b029818018c1405f81002d40d461b05300a2514230220020e060d0a0b0e,.raw 7 0x1cb162c583960e583872c58 29 0x1e31142f46254623081e081914180817240f160e0c0d1e0303190c1d02,.raw 8 0x7c868690c27c867c7c7c7c8686 19 0x14240218043224091d091b051809140912020d,.diag 10]⟩,⟨780,0x7e7caa0,0x7106501413002,[.raw 11 0x3887112d1c4388968e21c43887112d25a694 20 0x3c1202362c182a01962701f01f01f0163c0e050d,.diag 495,.raw 11 0x5666811762eb408bad03263408bb1762eb40 53 0x56dc31742d07cb2c032b3a9a2339842234e81e12ae1c2be01b09881909a61822ba1201a1dc0b01961b692e029d2339142a10370c0a,.raw 11 0x3b27651d5d96be8eaec9d93b27651d63abb2 15 0x271202038624271d271b271827140a,.diag 495,.diag 230]⟩,⟨6960,0x8a97b00,0x1610510403112,[.raw 11 0x4008010017bd09c890020040080100200400 38 0x3962c3a2b01ae2a0baa260ca7240dcc1f04c41c12901612901209880e051502892404c40704,.diag 3975,.raw 13 0x2112209157051963108e9b3a83d416dd11548aba6c 61 0xb2d17a923741807fd106e0f02f30e01e20d140b1020e83163e73017b82e03ff2c01a42b039a2a41d02816d42625f2230ce81c09b01b03e01828160a1b,.raw 12 0x857b2c613e79b2c613b2c857857857613613b2c 30 0x79fa2409c71d05831b09c71809c71401b312040d01911b02851206cd0906,.diag 5675]⟩,⟨80,0xaec9500,0x5141301010021,[.raw 7 0x50517ca3ca0a3228c943228 42 0x1af316430042d0b2b501d6e186e0e280d04a60b02de030a151e310a2508160c10040e040d0f0a280310,.raw 7 0x44611226cb0c22308962230 16 0x1424041d0412061424041b0418041408,.diag 5,.diag 20]⟩]
def pts : List (ProductTerm t17.length) := [(0x28f690aa,3,15),(0x30734dc8,3,27),(0x2fea4e5a,3,29),(0x13fc4d421,7,10),(0x19cef31,7,14),(0x195191fa,9,20),(0x154d403,9,43),(0x11513a3d3,10,11),(0xd9d650c7,11,12),(0x1f4f67b5,11,14),(0xcfb97f0,11,20),(0x1d1092c2,11,29),(0x1cbce0758,11,36),(0x464302c4,11,38),(0x4b96bea,12,37),(0x4c7f5d4,12,43),(0x97c4a36e,12,48),(0x46a86c0,13,18),(0x42bf22c,13,22),(0x11c2c1a4,13,24),(0x16ac447,13,43),(0x60387ee,14,14),(0x1575633,14,43),(0x1d924d08,16,37),(0x372c02b8,18,35),(0x1759ff8a,18,37),(0x5f397d3,18,49),(0xf19767f,20,49),(0xcf562e5,24,24),(0xbab6c87,24,37),(0xc5d6b1,24,43),(0x248ce0f,24,46),(0x12cc8d6,24,47),(0x2870a773,24,49),(0x22265f9f,27,49),(0x2c1a26,28,31),(0x6bc3760,29,38),(0x21f6b71a,29,49),(0xd56461a,36,37),(0x431910d9,7,12),(0x3ddca8e2,9,12),(0x3ddc2c,3,13),(0x2781afc,3,14),(0x234c69a,3,16),(0x172da2be,3,24),(0x5651851e,3,36),(0x74ec328,7,20),(0x211b848,7,22),(0x6e62b71,7,28),(0x1a6e6dbb,9,49),(0xdf06bf0,10,31),(0x2e2f8870,11,16),(0x4cda29,11,18),(0x28699cec,11,31),(0x1dc30864,12,24),(0x18c5624,13,14),(0x314df72,13,38),(0x349791,13,48),(0x74ba09,14,18),(0x176ac48,14,49),(0x6afdc90,16,38),(0x14ca8e9e,16,49),(14382,18,43),(0x2a0791,18,44),(0x9399c80,20,34),(0x36e811e,22,24),(0x12cac2,23,49),(0x158b40a6,24,35),(0x192b7d6,28,29),(0x148487e4,31,36),(0x28b67b,36,44),(0xaee264,3,7),(0x9e4666,3,8),(0x63e3090,3,11),(0x2fa99f3,7,18),(0x97ea300,8,49),(0x5b0a3a,9,13),(0x414830,9,16),(0x33ec3,11,28),(0x3b70756,11,32),(0x11e081,11,42),(0x127b842,11,47),(0x1c55474c,11,49),(0x1738fb5,12,49),(0x1da05e,13,49),(0x45fc51,14,23),(0x11938cb,16,48),(3916,20,24),(0xaf18c,20,43),(0x5914f8,20,48),(0x2526dc,24,34),(0x1c6aac,24,48),(0x214832,27,31),(0x11a612,29,31),(0x17013a0,36,49)]
def sqs : List (SquareTerm 13) := [(0x3da5acfc,![1,0,-1,0,0,0,1,0,0,0,0,-1,0]),(0x20c69781,![1,-1,0,0,0,0,1,0,0,0,-1,0,0]),(0x47d4f89,![3,-1,1,0,-3,0,3,1,2,-2,-1,2,-4]),(0x870ee89,![1,-1,1,0,-1,0,1,1,-1,4,-1,-1,2]),(0x23b95,![6,-147,-116,1,256,1,6,-140,75,54,-147,-25,-74]),(0x8270765,![4,1,-2,-3,0,-3,4,-2,-2,4,1,3,-2]),(0x33e7418,![0,0,-1,1,0,1,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t17 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N17

namespace W22Vega13.C28.N21
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t21
local instance : NeZero t21.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc606a51cc88,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x21e731a457d8,0x1111011000211,[.raw 2 0x1575ff5 28 0x12a05210a1f051b051a0a1605150f11050f2a0e140d019b17012602]⟩,⟨2,0x4006110cab0,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨18,0x118221328aac,0x4300100111200,[.raw 5 0xf7e727ce4e73e739 17 0x9260a0c0a0b061930012c19271c0e0509,.diag 10,.diag 10]⟩,⟨50,0xba20df7a160,0x7060510431120,[.raw 7 0x3b952a531772914f44ef1ca 32 0x53214300a2f0a2e012b1423061f06180e10020e0215012d0526061d0c0d0209,.raw 5 0x18c131826318c1098 21 0x12d012c1e271e260a200a18020e200d0311041202,.raw 7 0x3c82f1e4179079c682f1e41 44 0x114010e04292b6f2a14da2629b42310822203cc20039a1e08d61c321a0bf019039a1205bc10039a0f039a1b,.raw 6 0x1c9a6aff72671c71c9a6 19 0xf240218041424051d051b011805140512020d,.diag 25,.diag 30]⟩,⟨90,0x118c52c1b868,0x1650410131120,[.raw 7 0x3b8b16293773ddd976ee7cf 42 0x2f73002ac2f0d2d1b2b01c824281d781b5a1802c010140e01820d191705300a2514230220020e060d0c,.raw 7 0x1cb162c583960e583872c58 22 0xf260f251e230618060f060d1e0c1e071e06120c1d02,.raw 8 0x7c868690c27c867c7c7c7c8686 19 0x14240218043224091d091b051809140912020d,.diag 10,.diag 10]⟩,⟨4,0x4a8a387a2d0,0x4000130121100,[.raw 3 0x3db27964b6 25 0x226030c030706053005250a23041d020e040d0a0b0a0a0a11,.diag 3,.diag 3]⟩,⟨2,0x56b7a31d9a0,0x1110510403112,[.raw 3 0x4916924924 10 0x132012e020906022402,.raw 3 0x2924924d24 8 0x20c020132013004,.raw 2 0x35d7f57 8 0x127020b04012e02,.raw 3 0x4934924924 6 0x22402020902]⟩,⟨4,0x19f6f1fbe800,0x4003100111200,[.raw 3 0x5d9ad925b6 27 0x226010c03090605320525282414230220100e020d0a070a061413,.diag 3,.diag 1]⟩,⟨24,0xc3ba6264240,0x1001401312001,[.raw 4 0x4cc44c444cccc 8 0x8320c2f04043202,.raw 6 0x18a2866fa18c18a28a10 31 0x4320c2e0124062d30012d50220e1e061d081b1810060f140b140a32070a17,.raw 2 0x2a7aaaa 17 0x3724061d061b061806140612050d012402]⟩,⟨2,0x14308fff660c,0x1000100111200,[.raw 2 0x1fdf57f 21 0x126020c040532053005260a23041b040e020d0f0f]⟩,⟨250,0xf0504abdc28,0x7651401310021,[.raw 8 0x2f61a72593d939d939d9d9d939 50 0x2932f092d0b2b461d1418140e5a0d02ac0c02de0b051364326430042d012b01af271926322401c8230a1e281001fa070517,.raw 7 0x641593264c82b20ac99320a 32 0x7cf2e2b2c182a2c2908cc261ac82304f61e01f0120f9e0b07e8002315121402,.raw 8 0x8080803ac68080808080808080 16 0x71d071b0718071407126e080c462402,.diag 50,.diag 210,.diag 170]⟩,⟨45880,0x410fa516300,0x6110510403120,[.raw 17 0xde18800040001349100008000400020001000080004000366710000 37 0x43e80c01cbb8090448d43002f42d02f42b21f4250187d02443e8230dc81e1d88102ad00d12,.raw 17 0x104977db4beda6092f04977db4c125e092f0497d750beda5f6d2fb69 12 0x997320209972f02d48a0304,.raw 16 0x6159280b280bcab3a1ff29e1d215d3ebdd1929e129e1280bdb43 60 0x37bc3240d330018e2d0181a62302fa1439d2100aae0f0ee20e0b8c0d12b80b03d60a1604b3d630029ec32e18b12c16c62a09972649ea2412ae07050f,.raw 16 0x811a82f082f0f00ab306811a82f0811a77ec811a811a82f082f0 30 0x1f09e2403d61d04b4180608931d0be91b07b5180be9140be9127a84090c,.diag 38010]⟩,⟨19150,0x30c120442c0,0x6101501413002,[.raw 16 0x676276e08db076e076e08db076e076e076e076e08db08db0c1ae 40 0x990121efe0c040383a73202caa33036a32c1fbb2a39842701b6c01f16e81b01b6c01616e8151913,.raw 15 0x79768af115e1d443a888af0ea21d443a88a2b115e22bc4578 17 0x33ff323ef7300416e8320bf02f7dee0c06,.raw 15 0x3d0b4e573f0682bb3298acec86f8c0b21bb563159e7e0a72b 55 0x1dd32e702c6d2a0aad2626cc24028e2304b01e51960b14da071229e6327fac306b2d019e2b02b7dc233cbc140cac1008ae0d67c20a0513,.raw 16 0x827e7716827e58dac0d68cd87716827e7716827e8cd8827e7716 27 0x4c81d361b361804c8123aae090a67fe2404921b04921804c81408,.diag 1286]⟩,⟨2160,0x5bf372eb700,0x1110610504132,[.raw 7 0x64c99320ac990564142b264 39 0x46962c25ea2a0ca72864992604f62102f5ae1f04f61a02f5ae1602f5ae1204f60f02c015120d02,.raw 13 0xa068004002001000800400200100080040030e1000 37 0xbfa0c020dbd3219e43001842d3f2b5a290ca727048d2501d21e04f60d18ce0b089a090517,.raw 12 0x8e171f71f8e18e171f8e18e18e1f8f71f71f71f 11 0x1e1320201e12f0dae0304,.raw 12 0x7854a14a1ab480c4a1b4fa55c173a74fb4a1d11 54 0x39f3207fc300d2d0b8c2302b62205de10018e0e240d058a0b058a0a058a0702170ca730158c2e6c2c3f2a01e12606872402d41b050f,.raw 11 0x5387c8f923ff817c8f929c31ca70f91f23e4 20 0x5b7246c1d441b6c1808038124281b6c146c1208]⟩,⟨7310,0x24cc10ed9724,0x6101501413002,[.raw 14 0x1d98766239c7661d988e71d987661d98766239c8e73a26 32 0x2b4120277f72c3ee92a04f49a1f398e1a04bb8c1601f39a12029dc60a01a00f,.raw 11 0x149d6fadca4949d6e524a4949d6fadf5beb7 11 0x1790321cc72f0405b73202,.raw 14 0x1b46537a65e9659d3090e1a4cc741a4cb18a43899794de 58 0x1fa303ab32e0f2d01a42c01cc2a07e8266b842422e22301962001af800b1bac07051704f1320aa8300b2d04882714d02304c2146e0d04a60a10,.raw 14 0x21967232196450b6368ef1c8c8659c8c865a3bc8659c8c 27 0x2821d01941b01941802821210e6090a24fa246e1b6e1802821408,.diag 5770]⟩,⟨4620,0x874c6a5d190,0x1110610504132,[.raw 6 0x2cb2cb0eb2c3ac38eb2c 48 0x55c63167842c34962a43fc2855c6240a8a2103eec41f118e1e0a8a1a03eec416118e1503ffd2120a8a0f01d71b060d02,.raw 14 0xf3e80020008002000800200080020008002000c832000 37 0x21c20c0202c08f3202cd81300da92d422b0db4290f852506821e05941005940d1e8a091415,.raw 14 0x20877de5f79821e0877de6087821e087c615f797de5f79 11 0x187320210ff3212862f04,.raw 13 0x1591415a0af00ea79406e4a6df38072fda0ad057a37 49 0x4bf3206d730172d0b8c2201e21e03d41008fe0b08fe0a099c071206b9304ec22e3c2c032b212a0a94241e2004b01b0511,.raw 13 0x11987a53d2a0d9e187b43d2a33106c8cc3da1e94f4a 25 0x4b0243c1d701b36180804b024341d3a187014701212cc080c]⟩,⟨4,0x29325951130,0x1111031020011,[.raw 3 0x2496ab6d92 25 0x52f05250a23041d020e040d140c0a0b0a0a0a130226030704,.diag 1]⟩]
def pts : List (ProductTerm t21.length) := [(0x2d51275835450,7,10),(0x15d35d99411ba,7,12),(0x18dce5ed5b590,10,11),(0x78cf2bb43868,10,13),(0x2785b52c8b68,10,36),(0x341f4c60d1600,11,36),(0xc4b39eb40138,11,37),(0x18eb161095fa4,11,38),(0x386f4896d2b0,12,13),(0x16253106b9038,12,35),(0x16fb2e5ec0dc,12,43),(0x1310ac054e3c,12,44),(0x11d82769bbf74,12,50),(0x25aa05a02790,13,34),(0x14c1a61d928,13,42),(0x551046a879c,13,43),(0xf3ed156010c,13,46),(0x50079f9d272d,13,50),(0xd5e881cf9c8,14,18),(0x2d8ee3f2478,14,43),(0x7438d015af18,15,36),(0x899dd3dda78e,15,48),(0x93c5112e23df,15,50),(0x3a9d2f999510,16,38),(0x14423f0dc8a8,18,35),(0x3d4ad6367398,18,37),(0x634adc6870ec,18,46),(0x352d7394f8fc,18,48),(0x3e9676ebed4d,18,50),(0x26bb1d109f0,20,43),(0x1ed53436030f,20,48),(0xeafc0ebe488,23,46),(0x32c72cea238,24,43),(0xad5af06b120c,24,46),(0x327f11698b45,24,47),(0x19a0a2980d30,28,36),(0x189959524080,29,35),(0xabd9a8a15d5b,29,48),(0x3cf2c1ccaac9,36,50),(0x705007ba33c,12,24),(0x170fd22e15848,12,34),(0x192c71eb0bc,12,45),(0x183a71beab7c0,12,48),(0x3d414e794,16,43),(0x280708fa0,18,45),(0xb0bc6bb524,29,50),(0x8490efbe118,34,36),(0x24b7d3f3c6cc,3,11),(0xc68fbabf44d,8,48),(0x547f1ce7d884,11,47),(0x14aa93c1501b,14,48),(0x922454c9f08,24,35),(0x9c829d4f51d,24,50),(0xc0eaed461fb,28,48),(0x2c38c476757a,3,24),(0x6f825320b8,7,20),(0x5151388f5b8,7,34),(0x21d52ad48c,7,42),(0x1d5268568bf,7,50),(0x1f002fa84f5,8,50),(0x265d03b56398,9,48),(0x2604f8ad1e1b,10,48),(0xbcc627fa5,10,50),(0x27ac0f6fd374,11,12),(0x3dc02ce90c0,11,48),(0x8a05d13eec5,11,50),(0x1b5824c79eb,14,50),(0xae199d3c,16,45),(0x5f9d1af9660,16,48),(0x1bca1ad144e,16,50),(0x5ee9c2438,20,45),(0xe87fdddb,20,50),(0x1f7f9e5cb0c,23,50),(0x41df07bf8ab,24,48),(0x7989f286cd0,27,48),(0x807e0783e,27,50),(0x2bbd7e802c,29,46),(0x6d398f6a740,36,48)]
def sqs : List (SquareTerm 13) := [(0x19ff961018,![64,-21,-38,-35,30,-35,64,-20,-37,48,-21,12,54]),(0x3621d8961a74,![2,1,-2,-1,0,-1,2,-3,1,-3,1,4,-3]),(0x19b2e2d30,![31,11,-23,-21,2,-21,31,-48,10,-40,11,64,-44]),(0x25345d3c6c,![64,21,-13,-20,-52,-20,64,-14,-15,22,21,25,-51]),(0x8a6724c2450,![8,0,-2,-4,-2,-4,8,-2,-2,1,0,5,-3]),(0x8bd64c1514,![3,-6,-15,2,16,2,3,-7,10,-9,-6,-4,-7]),(0x3495690ca5c,![2,2,0,3,-7,3,2,8,-8,16,2,-13,3]),(0x90628decd8,![16,-13,-14,-3,14,-3,16,-2,-4,4,-13,-4,-2]),(0x16b26986aec,![11,5,3,-3,-16,-3,11,-1,-2,-1,5,10,-14]),(0x33d844c7a2a4,![0,1,1,-1,-1,-1,0,-1,0,-1,1,2,0]),(0xff7836c5e0,![9,0,5,-6,-8,-6,9,2,-14,16,0,2,10])]
def scale : ℕ := 1
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t21 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N21

namespace W22Vega13.C28.N25
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t25
local instance : NeZero t25.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1e81a054,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x294cf77c,0x1111011000211,[.raw 2 0x1575ff5 28 0x12905210a1f051c0a1a051505140a11050f3e0e050d019b17012602]⟩,⟨2,0x18404ff0,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xce23348,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x12e02053405260a22041e021d04100a07140f]⟩,⟨330,0x1b5a5418,0x7651401030021,[.raw 9 0xfa5fd650f59c0a1f024bc0e07a287 47 0x187324b30032b018725101d1e0e360d02b40b02113233642f042d082b01eb2764233c1e3c144c105f0c01c8070517,.raw 10 0x20c7e1f87e1f8831f8833428320c7e1f8 39 0x41d0241e93002d12d02d12c01952911a22111a22011a21a05d01911a2181ffa0f2bcc0d01b417,.raw 8 0x985c5c5cd4985c989898985c5c 20 0x1d224211d211b091821142112020d3c240c1804,.diag 120,.diag 274,.diag 135]⟩,⟨80,0x18381900,0x5004110131200,[.raw 8 0x4b8c8c826e788c787878c88c8c 43 0xa2404182d0c060fb73407b63008812e4f2d512c19b2260eec2306962003ae1e06aa1b46180cfc0e01b419,.raw 7 0x61b9730aa41710704082e5c 37 0x372605250a230220018207020b193205310a2f1e2514230c1d040e0c0d3c0c3c0b3c0a0217,.diag 5,.diag 60]⟩,⟨2,0x128f7e00,0x4110110301120,[.raw 2 0x15f7f5d 11 0x133021930012d01291907,.raw 2 0x35d7f57 19 0x53405260a22041e021d04100a07140f012e02,.raw 2 0x3f5d5ff 6 0x13202013302]⟩,⟨170,0x1df49ff8,0x8760510431120,[.raw 8 0x6d9595953b6d9513bd3b6defbd 45 0x8b33004bf2f4b2e0e2d342b152a642303c21e018c1902841801be1601be1206be10321b012d1425081d120d08,.raw 6 0x34d02d340b4d34d020b4 33 0x5bc30442d572c048d2703902001be1e03901801be1402980f08b80d28150a1202,.raw 9 0xf08c461e0f07846334f0783c23118 33 0x8180201a42b01ef2a0adf2655c6230eb02012d61c01c81a12d61912d61001cd13,.raw 9 0x100804025182804020100804020100 17 0x2824025a24111d111b111811141112020d,.diag 90,.diag 40,.raw 8 0xe46c6c94946c9494946c6c6c6c 10 0x1433320c041432500c04]⟩,⟨8710,0x1fa728fc,0x6101501413002,[.raw 14 0x1ba86ea26846ea1ba89a11ba86ea1ba86ea26849a13dae 43 0x4ac12022cbf2c17842a43290abc2101e18a1f059e1c0abc1a059e1701e18a1607f212059e0f059e0e3219,.raw 13 0x7863c31e1b0f587a3c361eb0f587ac3d1e18f0c786 11 0x10fa332292030410fa3002,.raw 14 0x28135c568d1917580f91c5701d29d80f8f1e471a345715 61 0x37a33021e52e02992c028a2a15f02649b8243c94230c841f01b1ac0b2be0070515129532112d442b05a325018efc231adc1407b61003b80d2be00a0513,.raw 14 0x20aa712a1b83bbbd429861c4a82a9b3c82aa61886e1c4a 25 0x2961d361802961218ce09082eaa2402961b01e01802961408,.raw 14 0x3518a1c28705e41790a1c17905e41790a1c2870a1c2870 14 0x10f03208fe0c0410f03319a80c04]⟩,⟨80,0x1acca500,0x6541301010021,[.raw 7 0x458b749bbe24e793e3c78b5 42 0x6e324b30022d032b1925141d0a0e1e0d780b05135533012d012b3c2732230a1e0a181010320732030515,.raw 6 0x2852853ca14a14a28a14 16 0x1424041d041b041804120a1424041404,.diag 20,.diag 64,.raw 6 0x3b3cfc713f1c713cf3cf 10 0x1133240c0411320a0c04]⟩,⟨2,0x2ff109c,0x1110510403112,[.raw 3 0x4916924924 8 0x134012e04022402,.raw 2 0x15f7fd5 6 0x13302013002,.raw 2 0x35d7f57 8 0x127020b04012e02,.raw 2 0x1fdd5ff 8 0x132022404013402]⟩,⟨16,0x277e6f00,0x4003100111200,[.raw 5 0x15bdda9be5293def7 27 0x434053202310826080525282414230220100e020d0a070a060511,.raw 4 0x2eee2e222eeee 8 0x632040904063402,.raw 5 0x195aeb55d6b55ad6b 10 0x533020c040532040c04]⟩,⟨2,0x1d8dc588,0x1110010403112,[.raw 2 0x1f7d5ff 8 0x12e020134022404,.raw 2 0x15f7fd5 6 0x13302013002,.raw 2 0x35d7f57 19 0x53405260a22041e021d04100a07140f012e02]⟩,⟨1260,0xd57b450,0x1760510141320,[.raw 11 0x389943285fb9db71343dddd5f712e266ecdd 41 0x5f3202b130192f062d122b301f301d681801c010480e3c0d163730032b5f2501f0233820160e5e0d0e,.raw 12 0x7e08308307e07e07e08307e07e07e0ccc830830 25 0x101802582b082a03902301a02106f02007c00e04d79c02410f,.raw 11 0x221ad35a69bd374434dcf7d37442886b4d69 31 0x1823202bb2503a42354187e0f2a0d01a00c03a40703a40612193301a81d04,.raw 11 0x400801002b47848010020040080100200400 18 0x2e82402241d241b241824142412049c080c,.diag 60,.diag 60]⟩,⟨8710,0x242cc120,0x6101501413002,[.raw 14 0x1ba86ea26846ea1ba89a11ba86ea1ba86ea26849a13dae 35 0x4ac1202018ef32c4aed2a05ecc21f35c21c44861a05a8bc16028bca0c48d40a01a011,.raw 13 0x7863c31e1b0f587a3c361eb0f587ac3d1e18f0c786 11 0x2283331189300410fa3002,.raw 14 0x28135c568d1917580f91c5701d29d80f8f1e471a345715 61 0x37a33021e52e02992c028a2a15f02649b8243c94230c841f01b1ac0b2be0070515129532112d442b05a325018efc231adc1407b61003b80d2be00a0513,.raw 15 0x46d16c46ee45a8ae3697fe309c6368c1637506ffc5dc8b623 28 0xca73402961d3618029612080ca7322eaa2402961b01e0180296140a,.raw 13 0x1ef1f4bfa5c2d2169f4b85a42d2169f4bfa5fd2fe97 13 0x1d973208fe0c041d97335a0c04]⟩,⟨26,0x5ef89080,0x3000100111200,[.raw 5 0x9ef7a3ef4631f7bd 36 0xd26140c0401e134019630022d082c02ac2332203c1e01961b1e19141802980e280d4b19,.diag 20]⟩]
def pts : List (ProductTerm t25.length) := [(0x41a591e6,6,18),(0x63242a4e0,7,10),(0x68840a112,10,11),(0x31bc5274,10,13),(0x44f8ffa68,10,36),(0xe775d76f6,11,36),(0x124369424,11,37),(0x1c5595012,11,38),(0x2257611e1,11,48),(0x17de9632,13,34),(0x4e9b4d2,13,42),(0x75f75c7,13,43),(0x117f81d,13,44),(0x71c2ffa,14,43),(0x13e827d01,15,48),(0x3f1545c,16,43),(0x6bf5f162,16,48),(0x12c2e847a,18,35),(0x9f66f013,18,37),(0x165b12f9,18,46),(0x1f50994,20,43),(0x8abdfc1a,24,35),(0x5fcf66f,24,43),(0xd63e09aa,24,46),(0x26db92cc,24,48),(0x42da4699,27,48),(0x1d2a306,28,31),(0x5759e3d4,28,36),(0xd530ef6c,29,48),(0x17116860a,34,51),(0x10246b55e,35,50),(0x14dd76a27,37,50),(0x91b3b04,43,50),(0x49e83b9,45,51),(0x193485f2a,48,50),(0x16d401577,51,52),(0x32dfdacc,7,20),(0xaf954c,7,50),(0x163bda1,11,43),(0x2ba1e9de,14,48),(0x2e42eb0,16,37),(0x12b7d704,18,48),(0xb5558c0,44,51),(0x381b7aa2,3,24),(0x58ab06,6,52),(0xc07220,10,23),(0x1cbafff6,10,31),(0x64ff0536,11,51),(0xd5920,14,16),(0x24e4d28,16,31),(0x47660,18,32),(0x285dfa4,27,51),(0x3620040,29,36),(0x6f8f2dc,29,51),(0x1aa54ef1,31,50),(0xa7ffe0e,35,49),(0x39c2169f,36,48),(0x4f501a,36,52),(0x1a866cb,41,51),(0x3ca8a37,43,51),(0x8b3cb55,46,52),(0x1012f5486,3,11),(0xd205ae,3,14),(0x868674,3,15),(0x163388,3,16),(0xa0f73fc,3,27),(0x3afd480e,3,29),(0x9e4d01,3,50),(0x17484fd4,3,52),(0x26aad4a,7,12),(0x2ed01edd,7,51),(0x55c5c60d,8,48),(0x39c2ebe,9,35),(0x192245f,9,37),(0x154a1d9,9,43),(20650,9,46),(0x16e18b9,9,48),(0xa7c7af8,9,51),(0x4dee66,10,18),(0x37cd28,10,29),(0x57e28e,11,31),(0x144e70,11,47),(0x23fe0528,12,35),(0x2c9cdc4,12,37),(0x9c9122,12,38),(0xedb3d94,12,43),(0x2c5031,12,44),(0x3451a440,12,48),(0x2c64da,12,52),(0xb56c78,13,20),(0x37f17e,13,22),(0x2e5762,13,28),(0x4de8006,13,51),(0x28b84c,14,34),(0x1435d4,14,36),(0x537618,14,38),(0x74f5e,20,35),(0x114930,20,37),(0x5415beb,20,48),(0x266119,20,51),(20515,23,44),(0x1a4df2,23,46),(0x15b549,24,37),(0x5784a91,24,51),(0x21f79c,25,51),(0x545d57,28,48),(0x49dac,29,31),(0x665b8,29,32),(0x67ac6,30,51),(0xcc07a89,35,51),(0x6424f9,35,52),(0x4b4c05,37,49),(0x7856dd,37,51),(0x1001b7,37,52),(0x391250,38,50),(0x194c5315,38,51),(0x832944,39,51),(0x5f209,42,51),(0x2bd1f7f,43,49),(0x25f8b1,43,52),(0x1e7a47,44,50),(0x541145,47,52),(0x914455,48,49),(0x4737aad,48,51),(0x1b2ee7,50,52)]
def sqs : List (SquareTerm 13) := [(0x1566ad9a,![6,-2,-4,0,3,-2,4,-1,-7,8,-2,-1,6]),(0x5337f098,![2,0,0,-2,-3,0,4,-2,1,0,0,4,-3]),(0x2e6ef716,![2,-1,0,0,-1,0,2,2,-1,2,-1,-2,1]),(0x1ca98,![197,-195,-160,20,300,-88,89,-115,8,-129,-195,81,47]),(0x4906272,![8,2,2,-6,-12,-2,12,4,-11,16,2,-2,1]),(0x525d186,![13,5,-11,-2,4,-8,7,-8,1,-6,5,10,-16]),(0x30b5ef2,![2,-16,-9,-8,13,4,14,-11,5,5,-16,-2,8]),(0x41ae42,![12,2,-15,34,-9,18,-4,36,-21,41,2,-64,9]),(0x3ac0d2,![62,-4,-34,-24,-6,-20,66,-20,-20,32,-4,11,-18]),(0x38b9ae,![8,43,24,6,-60,-8,-6,17,-12,-1,43,17,-34])]
def scale : ℕ := 1
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t25 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N25

namespace W22Vega13.C28.N26
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t26
local instance : NeZero t26.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨14,0xfc6c48,0x3000100111200,[.raw 4 0x5fff1ff111fff 25 0x7260a0c0405310530052514230220081b080e020d0a070513,.diag 10]⟩,⟨2,0x591550,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨130,0x40b9ec,0x7601501413002,[.raw 8 0x6c6c9e6c6c9e6c6c6c6c9e9eee 17 0xa1202092c042a1927281f28160a0e050d,.raw 8 0x999999676799676767e9999999 8 0x1930021933500304,.raw 7 0x4b83bd199a267e99a3477bd 62 0x10ff340191f33006ad2c07c82a339623129a2010aa1e129a191cb81811a2120a9e11019efe0b33960706b91b0f33032b0f2701fa230a14221001960a050f,.raw 8 0x8668865eeaa468866886a48668 16 0x61d06120a09064624061b0618061408,.diag 126,.raw 7 0x6b2a575eb2baf5eb2a54a95 8 0x2b332c0c042b3202]⟩,⟨8,0x9eb980,0x4111031020011,[.raw 4 0x77719d199ff77 27 0xf32053005250a23041d020e040d0a0b0a0a051303330426060706,.diag 2,.raw 4 0xd55bb5bbb5555 8 0x333020332020c04]⟩,⟨2,0x918f60,0x1110012000111,[.raw 2 0x15f7fd5 21 0x19341e33012c0a2402200a1e0219180e3c11013002]⟩,⟨3100,0x92a310,0x5040310101120,[.raw 12 0x487e878abb0d329487b0d10dd29487487e87e87 59 0x198034099730362d6a2b05e41e048818049c1607c01406dc1002c00e158c070f9e03051902b130072b04bf2502842301d41d7a0e01e60d0bdc0b10,.raw 13 0xf288a245122899287944511e50f287943ca2289144 21 0x49c246c1804049c246c1d6c1b6c146c1207ac080c,.diag 1500,.raw 13 0x1a5f721b90e37b1bd721c6f637b1bd721b90dc86e43 11 0x3bd330203bd3211a20c04]⟩]
def pts : List (ProductTerm t26.length) := [(0xad87e,7,42),(0x3b4e73,9,43),(0x2b678e4,11,32),(0x214e7fc,11,37),(0x5b42fdf,11,52),(0x3a9bd,13,43),(5607,13,44),(0xb16ab5,14,14),(0x721822,14,16),(0x51e1f4,14,24),(0x6b9ee,14,43),(0x317abe,14,51),(0x263f357,18,35),(0x48917,18,48),(0x1dd5738,20,35),(0x12faec3,20,48),(0x4d9fd7,22,24),(0x777ba1,24,24),(0x18979f,24,51),(0x30f7af9,24,52),(0xe6c870,25,51),(0x40e4de,28,31),(0x34a1b8,28,48),(0x4dc39a,29,35),(0x113eab8,29,48),(0x5076af1,35,52),(0x1b07b00,37,52),(0x4ab11,43,52),(0x1569b44,7,10),(0x3b194f0,7,12),(0x9f17c,3,18),(0xa137ba,3,52),(0x45ebbb,7,22),(0x722ea,7,24),(0x69fe3f,7,28),(0x5730f5,7,34),(0x8c34b7,7,46),(0x27a487e,7,51),(0x8c67e1,7,52),(72882,10,16),(0x898c9e,10,29),(0x7a5bb3,11,14),(0x11bf8a4,11,38),(0x149bf1,11,43),(0x1b2bfb,11,45),(0x2c0fb00,11,51),(0x26f9f,13,35),(0x4527b,13,37),(0x41e4b,13,38),(0x163792a,13,52),(0x1b50cf,14,48),(0x69400,16,22),(60435,16,28),(0x2161b,16,32),(0x1b7a5c1,16,38),(57545,16,42),(17643,16,43),(0xab2ec2,16,51),(0x4ce464,18,31),(0xc15ee0,18,38),(19353,20,30),(30651,20,31),(0x1e40c,20,39),(0x1158d6c,23,34),(0x792567,24,35),(21531,24,43),(0x4e3d26,24,48),(0x805e0,34,51),(0x150838f,35,50),(0x1659f2,35,51),(0x230280,43,49),(84301,45,51),(0x28da17,48,49),(0x10065e1,51,51),(0x6e6cbb,51,52),(0x3c2df,52,52),(60599,3,9),(96264,3,12),(0x162f6b,3,14),(0x981847,3,24),(0x9e8e7,3,49),(0x28be2a,3,50),(0x3b48f,3,51),(0x4c4d0,6,24),(71432,6,51),(0x4938f9,7,9),(0xb661b,7,15),(0x54794c,7,18),(0x1b1bec,7,20),(0x10e000,7,38),(0x99c8a,7,44),(0x30b5c49,7,49),(0x9cf386,7,50),(39388,9,14),(0x1a0bf,9,20),(18099,9,21),(0x19fae,9,22),(0x9295b,9,30),(0x1b72c,9,31),(0xfc909,9,39),(0x32eea,9,45),(0x35a3c28,9,48),(0x95c5a,9,52),(0x431af,10,13),(30121,10,23),(0x2bb8021,10,48),(0x1e1cb,11,21),(65263,11,22),(0x3eac9,11,27),(0x42722a,11,31),(12793,11,33),(0x22f925,11,36),(0x1a21d7,11,42),(0x14826c,11,44),(0x84701,11,46),(96245,12,13),(68118,12,14),(63791,12,25),(0x62004f,12,35),(0x7568d,12,37),(0x8e1de,12,43),(31266,12,45),(0x28ef9,12,48),(0x78cae,12,51),(88233,13,14),(0x45cda4,13,22),(0x12eefa,13,34),(0xa73bad,13,46),(0x3cedf,13,50),(0x90143,13,51),(0x26426,14,20),(1222,14,31),(16755,14,47),(0x2c4933,14,49),(81598,14,50),(50575,14,52),(34291,15,16),(0x2f3eb,15,36),(0x122bfe,15,51),(0x300c7,15,52),(96239,16,16),(0x20ebe4,16,34),(0xa8772,16,35),(61261,16,37),(0x24df5,16,44),(6884,16,45),(22341,16,46),(52612,16,49),(33196,16,52),(0x3a67d3,17,51),(79925,17,52),(0x5be03,18,37),(2352,18,43),(62671,18,44),(0x1f629d,18,51),(7670,18,52),(0x87622,19,51),(0x2408ad,20,20),(0x15d392,20,22),(4143,20,24),(9611,20,43),(3206,20,45),(39175,21,24),(71442,22,52),(0x4e41e,23,24),(16114,23,28),(0xf0077,23,38),(27054,23,44),(0xd64c5,23,51),(0xff009,24,25),(41371,24,30),(287,24,31),(0x6ef82,24,37),(33030,24,45),(0x5d408,24,46),(0x1863f7,24,47),(0xa478a,25,49),(63683,25,52),(0x38434,26,51),(0x5e8f5,26,52),(0x1f617,27,27),(3335,27,28),(9329,27,29),(47648,27,31),(926,27,42),(40527,27,48),(0x44ed4,28,29),(0x523f6e,28,36),(2569,29,29),(0x24c92,29,30),(75046,29,31),(0x745e0,29,32),(58279,29,38),(0x6b4a8,29,39),(25482,29,43),(1435,29,44),(0x62974,30,49),(0xa6fad,30,51),(0xcd70d,31,49),(0x97d27,31,51),(0x18ed7c,34,36),(0x5f4c7c,34,52),(0x252a9b,35,49),(4675,36,38),(4763,36,42),(17648,36,44),(0x73e81,36,51),(0xe446c8,37,50),(0x7f178,37,51),(2342,41,51),(48393,42,51),(0x7ca792,43,50),(42198,43,51),(12090,44,51),(0x28af9,44,52),(0x6d7e6,45,49),(17502,45,50),(9179,45,52),(0x3199ce9,48,50),(0x8c2a4,48,52),(0x6fdfd5,49,52),(0xaf1a6,50,51)]
def sqs : List (SquareTerm 13) := [(0x1fe73,![1,1,-1,2,0,0,-1,0,0,0,1,0,0]),(0x23e1aaa,![0,1,-1,0,0,0,0,0,0,0,1,0,-1]),(16485,![52,-5,-36,12,-14,6,46,-12,1,-40,-5,43,-64]),(14750,![13,-19,27,8,-68,34,39,33,-26,64,-19,-14,7]),(0x1b08b9,![5,-6,-2,6,9,-2,-3,-2,-4,3,-6,3,5]),(50470,![0,0,-1,0,1,0,0,0,0,0,0,0,0]),(0x225457,![0,1,-1,0,0,0,0,0,0,0,1,0,0]),(0x44c4b,![1,0,0,2,0,0,-1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t26 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N26

namespace W22Vega13.C28.N24
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t24
local instance : NeZero t24.length := ⟨by decide +kernel⟩
def p : Fin 21 → CachedRows.Data := ![⟨2,0xe506df4ad840a1c,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x20712f34e1c0403c,0x1111011000211,[.raw 2 0x1575ff5 28 0x12a05210a1f051c0a1a051505140a11050f340e0f0d019b17012602]⟩,⟨1550,0x14ec7691f9361480,0x8761501410032,[.raw 12 0x7ae7ae87b7ae7ae87b7ae7ae7ae7ae87b87bdbc 32 0x291202048f2c02972a7c2114ea1f3e1c7c1a3e1714ea160cc0123e0f3e0d1a17,.raw 11 0x3cc798f31d49d39f0ea6e2ba9b8b3e27c3a9 43 0x2d3302b63202d92f162d1c2b018e1f02861d018e18028a1001dc0d0215062d03f923071002ac0703f9030a,.raw 10 0x32811328ca328ca044ca044ca328ca044 37 0xac6330fe92e01942c292b362a058a242fa2230ac61e049c12039a0f24dc0b0a1701941402,.raw 12 0x86c75e86c47ac5e86c75e86c75e86c86c86c75e 21 0x1eb3301eb31361d361b361836120c07f224361404,.diag 300,.diag 1515,.diag 505]⟩,⟨4,0xde2b08292cc0b50,0x4300100111200,[.raw 3 0x3bb2d925b6 23 0x226030c010b06053005250a23041b060e0a0a0a070a0f,.diag 1,.diag 3]⟩,⟨90,0x8b1bc708bca46f4,0x1650410131120,[.raw 7 0x3b8b16293773ddd976ee7cf 46 0x19633029330048d2f122d262b0129461f461d018c1b018c1803c21001aa0d231905300a2514230220020e060d0c,.raw 7 0x1cb162c583960e583872c58 23 0xf322d253c230c18120f060d1e0c3c073c0602130c1d02,.raw 8 0x7c868690c27c867c7c7c7c8686 19 0x14240218043224091d091b051809140912020d,.diag 10,.diag 10]⟩,⟨4,0x2da51f60eb7fe70,0x4000130121100,[.raw 3 0x3db27964b6 25 0x226030c030706053005250a23041d020e040d0a0b0a0a0a11,.diag 3,.diag 3]⟩,⟨80,0xf1ff65d59c0900,0x5004110131200,[.raw 8 0x4b8c8c826e788c787878c88c8c 27 0xa2404182d0c060f330f312326192532230a20101b100e0a070213,.raw 7 0x61b9730aa41710704082e5c 37 0x372605250a230220018207020b193205310a2f1e2514230c1d040e0c0d3c0c3c0b3c0a0217,.diag 5,.diag 60]⟩,⟨4620,0x71ef3389b0fa9f0,0x6101501413002,[.raw 14 0x1ec27b0a3ea7479d1e8fa9d1e7479d1e7b0a3ea8fab0ce 31 0x1d2330288120402a62c2a2b7e2a0d901f0d901602e81203a40f03a40e0511,.diag 1045,.raw 13 0x13ff57cd52656aaf99ffa6bf4e2af9bd34ffea92af9 52 0xda93308cc2e372c2c2a02ca2615be240ece2302f61f421226d60b059407021701a5250fbc2303ce144210420d02ca0a07a7030e,.raw 14 0x1e8974fdfd35c9f0ef847602d85ddee37a2611d7f4dd3f 30 0x4e73307de3101841d42180184120a02f73319e42401841b42180184140a,.diag 1980]⟩,⟨110,0x6d65dba43dfe78c,0x1650410301120,[.raw 7 0x1196975a523ac8ff22475eb 38 0x322f022d022b2d27141548105a0c6407640305132d331930012b2d25081d0a0e120d4c0b0211,.raw 8 0x788c8c7878788ce67878788c8c 44 0x41802582c762b019e2a019e2926d62601bcd6230386200d861e139c1c0696170d86150d8613139c1004831b,.raw 8 0x80808094da8080808080808080 10 0x1424020a330a315a0806,.diag 70,.diag 32]⟩,⟨6,0x542f4fd4c7525c0,0x4300100111200,[.raw 3 0x37f9fc93ff 23 0x326040c040b060a330525021f0216060e0a0a0a07050f,.diag 4,.diag 4]⟩,⟨16,0x1329c3283ca16d00,0x4003100111200,[.raw 5 0x15bdda9be5293def7 27 0x433013206310826080525282414230220100e020d0a070a060511,.raw 5 0x118c76f8bdef8c631 10 0x3330231040533063104,.diag 2]⟩,⟨20020,0x7a6edece1381750,0x6101501413002,[.raw 16 0x7a9e7a9e90f67382738290f67382738273827a9e90f690f6c8d2 33 0x78e3308f8120409fa2c01b62b04a22a38f01f38f0160c98120e9c0f0e9c0e0511,.diag 8580,.raw 15 0x589f546f5b9e5ddaa37a2a2928769faa37a2a34546b73aa37 61 0x196b233209d2e04f32c02e02a1bf72601abf02401db92232bea1f1bc01202b5b00b37ee07051705cb254384230fd214029e10029e0d0ece0c0b960a0e,.raw 16 0x79a774117f3d59a9c96184d380c386597b2d79a784d37f3d7411 32 0x14e93321c23104bc1d029e1804bc120a0cd9336fdc2404bc1b029e1804bc140a,.diag 6710]⟩,⟨3340,0x8a8bfab09646c50,0x1110610504132,[.raw 8 0xacac3eacac3eacacacac3e3eac 29 0x1bb32c0ead2a018fc21f0d861a0182bc160181e212419e0a500f161202,.raw 13 0xe11800400200100080040020010008004003a19000 39 0x3ef0c0219cb3164fd3004852d03822b4490272ac52511821e1ba0131e941039b40d21f4091617,.diag 1980,.raw 12 0x1351f8266a90a90135f04c52f95496135266f04 60 0x553155300a2d16ca237a1802ac1406fc10640f02980e640d0db80b021746da3330ea2e01df2c752b0af8260da42313c41f09921c04b01701dc160a15,.raw 11 0x6086acd5be57ca90ed5b042c5c1121dab356 22 0xd862401a71d4d1b6a18085a1b3d1801a71401a71208]⟩,⟨160,0x92e247a7a0ce400,0x1004110131200,[.raw 9 0xf08c46208dc78461e0f0786423118 26 0x1424081804022a0a266425282014152c0e640b640902fc020513,.raw 8 0x59d1d1a93b599f27c75959d1d1 35 0x1932372605250a230220500c0182070e05310a301e2514230c1d040e0c0d3c0b3c0a12,.raw 7 0x274e9f1d94f66cd94e9d3a7 10 0x32334b31041e33053104]⟩,⟨150480,0xeec226d18b11500,0x6110510403112,[.raw 14 0x1a8d0bac2ebe16f85b6a3785be16f85b6a342eb0bada8d 43 0x50e32c04dd2b20882a76952602fc9e1f2fa21c02fc9e1602fc9e126af010019a920e05151de73309ba1704,.diag 87120,.raw 18 0xbbf74e095382595c1657052efdf4e85a539727d95798cd3994e0976c53 72 0xeab330fbc3001b02d048df82331d61831aa1401a2cc100de00f2ffa0e179a0d01f6d20b160af5ed3309d5c02e23ca2c1aa62b019ad82602b5b02303ef801f0286fc1c0ece170513,.raw 17 0x178a85f842fc236d11b68891ca2fc22f150e5b4bc5448e517e10bf08 27 0x4cbe8243ae41d22841b12c8180818e01b289c183ae4143ae41208,.diag 0x1f6bc]⟩,⟨4,0x15ae7929f48a77b0,0x5403100111200,[.raw 3 0x4de9f497ff 27 0x1320226010c010b08053105250a23021f021b060e0a0a0a070a11,.raw 2 0x15f7f55 8 0x133023104013302,.diag 1,.diag 3]⟩,⟨54720,0x3291d3f524a8000,0x1110510403120,[.raw 17 0xf57b6ba4b1f1d8f8f07417abdc5b0e69eb16c37abdbd5ef3b0ed749 52 0x3fbd3112a41d069a140601e4a93301ffbc32018bba2f05ca2d0c9e2b038af625019dfc1e5bb41901b6de107aac0d019b8a0b0517,.diag 43020,.raw 17 0x9fa55eebb3566420b0ff34fd2d50766bd7541d66aca7e959ab39397 62 0x15a5332a98306c2d01afe42312a41802941444da1008b80f1adc0e08b80d29e60b1653d63355f82e02d52c01ea2b03902326d62222b01f12a41c069a1612,.raw 17 0x10000800040003042953ac8000400020001000080004000200010000 14 0x2849424020284940901a7ac0804]⟩,⟨5850,0x68e011095c910cc,0x6001501413002,[.raw 14 0x1c7c71f254671f1c7c9519c7c71f1c7c71f2546951b356 20 0x3c21202512c242a01e12702e81f02e8165a0e0c,.diag 2340,.raw 13 0x156fec7d1ad99ac4bab79ad7d26c4bab7d5be8d66b5 48 0x428233309f2e682c1a2b2dda24058a2313a61f10a0160a940a051304c92612a423341805be1001ea0d12a40b0a94090e,.raw 14 0x205e858a1bc6d2b2a682e21628179bcc817a0b886f2162 27 0x1ea1d029e1812120182090817ae24341d029e1b029e14028c120a,.diag 2340]⟩,⟨4,0xb233c337f84d10,0x1111031020011,[.raw 3 0x2496ab6d92 25 0x52f05250a23041d020e040d140c0a0b0a0a0a130226030704,.diag 1]⟩,⟨2,0x653846f21cba098,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xe2385ccebaa255c,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩]
def pts : List (ProductTerm t24.length) := [(0x26356df1758c33e0c,3,11),(0x47a70d2ad277aafe,3,14),(0xd726187b1baf10a4,3,15),(0xca6cc351df2e09a6,3,29),(0x542ea5c4a6f2cfd10,7,10),(0x16e34ed105e2e34b6,7,12),(0xcdedc7573601d4,7,42),(0x2bbfbbdc1153d17a8,10,11),(0x2c386c1672d198c8,10,13),(0x48354cbf095b1ad3e,11,12),(0x554f6e9851a887a0,11,36),(0xa408381eb89df24,11,37),(0xf78ebbfd508af5bc,11,38),(0xe05f5f2b5e635c94,12,37),(0x1272766352464902,12,43),(0xf7942c76c48af2e8,12,51),(0x303de2b220608740,13,34),(0x10341333a0a3cac,13,42),(0x64865a30d8df93c,13,43),(0x504bd4306a85df8,14,18),(0x4d715b607d24ed0,14,43),(0x37b73b43446e2bd,14,49),(0x544a5f615676218,15,36),(0x43f170f92822d5b8,16,37),(0x813d1bf173373928,18,35),(0x6936ee9c7a1cd144,18,37),(0x26bc30e624e99dbc,18,51),(0x400275da9367540,20,35),(0x1597deec857a474,20,43),(0x4bd901015c9d2a0,24,43),(0x38fe699f126c5e4c,24,46),(0x67fae3c49efa5718,28,36),(0x1e0a3b27b7397500,29,35),(0x49c46e46edc6e831,29,48),(0x18a2b7b89d018628,35,36),(0x3668773b5b65449,44,50),(0x13a1188a26a7c10,16,38),(0xc7e072f9e204bd,49,50),(0xf73411f2ad39f52,49,51),(0x602e9dd567aa4c,3,24),(0x4019bab93398dbdb,11,47),(0xcd090c795eb58,12,24),(0x180c63df0e070548,13,51),(0x3d8c5083ec95026,14,51),(0x2811074641fd69f,44,51),(0x21ed8d7047f1befd,47,51),(0x5ee120a85f9ef9b5,50,51),(0xcf8dc1458027a8,3,16),(0x20f7ddb859d3ce0,3,36),(0x6c7c1304d81c402,3,51),(0x1edce4a200b61ac,7,50),(0x19facb86b47608,9,12),(0x1f7c656cab0014e,9,14),(0x10789c5a0e56c2,9,50),(0x10f72bd07be501e8,9,51),(0x143207df45661e4,10,51),(0x16abb2c3a9344cb,11,48),(0x35790be68c0d106,11,50),(0x56bce93a13c8fd8,12,34),(0x918ca9386fb49a,12,44),(0x1c8bcbec7a42da,12,48),(0x1b78a8fb7ebca0,13,28),(0x1f9d75abe33b4cf9,14,48),(0x4c4509c4e9430e,15,48),(0xc98952bd3f8,16,43),(0x1b49bb56980780,20,51),(0x2383a537a3d8a4,22,51),(0x8d774038017076c,23,51),(0x985f63950d680a,24,48),(0xa225e00308d646,24,51),(0x2a6d9af487c75d7,29,51),(0xe16e9e560bbdd,43,50),(0x17db6f9fdd292fe,46,51),(0xf51f0a18b5355,48,50),(0x200a4816820e1b6,48,51),(0xe58330abf14611b,51,51)]
def sqs : List (SquareTerm 13) := [(0xbbcdde9dac3e3c,![7,2,-5,-4,3,-6,5,-5,1,-8,2,8,-4]),(0x85c52680b916c,![8,16,-14,-20,-2,-12,16,-13,-14,14,16,15,1]),(0x4d05aff0ea7b38,![1,-6,-6,14,15,2,-11,5,-3,0,-6,-13,14]),(0x265773b6fb229b8,![10,-3,-4,0,3,-4,6,-4,1,-6,-3,7,-7]),(0x1a82d9ec266564c,![16,4,-3,-6,-11,-6,16,1,-7,8,4,1,-5]),(0x42ae61e4c928f4,![0,0,2,-4,-1,-2,2,-4,5,-8,0,8,-7]),(0x3111d683e26cf0,![64,-11,-13,-36,-4,-36,64,-33,-15,9,-11,54,-25]),(0x35d1f0c61b9f4,![56,6,6,24,-116,40,72,113,-134,256,6,-152,101]),(0xa17bded44196c,![10,51,-6,-46,-57,-14,42,-24,-8,14,51,43,-45]),(0x2544a694c19b93ec,![0,1,-1,0,0,0,0,-1,1,-2,1,1,-2]),(0x6444c1e62e34a88,![3,-3,0,2,1,0,1,4,-5,8,-3,-6,8]),(0x4b92a04806a77c,![20,5,-18,0,5,-8,12,-5,-7,2,5,2,-6]),(0x11aa4907a72e14,![10,-3,9,4,-17,2,8,5,1,-1,-3,4,-5]),(0x36d8c2a77add984,![1,0,-2,-2,3,-2,1,-2,0,-1,0,2,-1]),(0x438d8a0ce69ddc,![42,34,13,-6,-50,-28,20,9,-34,7,34,36,5]),(0xc8cabee117c6c,![90,-19,-55,2,63,-52,36,2,-64,50,-19,-21,53]),(0x109caae1b64444,![18,-24,4,42,-1,16,-8,42,-19,38,-24,-64,32]),(0xc313386409d44,![74,-3,-30,2,-13,-18,54,-2,-15,9,-3,7,-28])]
def scale : ℕ := 1
def width : ℕ := 85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t24 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N24

namespace W22Vega13.C28.N10
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t10
local instance : NeZero t10.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨14,0x1ba570,0x3000100111200,[.raw 4 0x5fff1ff111fff 27 0x530052f072606052514230220021f061b080e020d14090a070513,.diag 10]⟩,⟨14,0x81c60,0x4000130121100,[.raw 4 0x5fff15f1f11ff 27 0x530052f07260a0708052514230220081d020e080d0a090a030511,.diag 10,.diag 10]⟩,⟨14,0x2f8be8,0x3000100121100,[.raw 4 0x5fff1ff1f11ff 25 0x530052f072606052514230220021f061d0a0d140928070511,.diag 10]⟩,⟨2,0x24ce4c,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨4,0x242a80,0x1111031020011,[.raw 3 0x2496ab6d92 25 0xa300f2f05250a23041d020e040d0a0b0a0a0a130226030704,.diag 1]⟩,⟨170,0x128568,0x7601501413002,[.raw 9 0xe874491d0e8923a1d0e8744924992 32 0xc1202072d02fd2c01b32a092914210f9e1f5a1b141a0f9e165a155a0f01aa17,.diag 85,.raw 8 0x9664aa9b559655eb559696aa55 36 0x3a92e012c042b01c82603c224321e281c281b05bc0b0390070a155523041d0e14031008,.raw 9 0x1027741d51988dbba04ee8146e0eee 18 0x41d05124609067824011d051b051805140a,.diag 155,.diag 85]⟩,⟨2,0x423190,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨640,0x12c000,0x7650410301120,[.raw 10 0x1b39c62ba1527566852bedf2bd59dff2f 52 0x3db2f062d182b02ac2301dc1e019618461401d210140e02ac0702ac03051701e12e112d082b01e12501d21d02840d02de0b050f,.raw 11 0x3bc869059f73bc77919b1e40c778ef20b466 42 0x121806140a10062a982e182c242b192a142923ad2713c42301c82003b81e01fa1c28165a134ace0b191b,.raw 11 0x4008010023c6088010020040080100200400 9 0x782402780904880804,.diag 340,.diag 240,.raw 10 0x3d16adab956556ae5595655955ab6adab 13 0x182302d2f0401be3002932f04]⟩]
def pts : List (ProductTerm t10.length) := [(0x9bd7b9,3,12),(0x18ccca,3,13),(0x5d8816,3,15),(0x24a4ec,3,16),(0x38cc6a,3,29),(0xd749c,3,36),(0x91d9da,3,48),(0x33d8440,7,10),(0x779aa2,7,20),(0x32bab8,7,34),(0x14370be,7,47),(0xf0a732,9,16),(0x158b41,9,43),(0x174cd76,9,47),(0x3143aea,10,11),(0x1db92e0,11,38),(0xd1779,11,43),(0x5eee60,12,37),(0x1a93ae,12,43),(75342,13,28),(0x36edb,13,43),(0x187c0,14,24),(0x1e712,14,43),(0x278cdd,14,47),(0xf8d56,16,24),(0x1d7fe5,16,37),(0xafcae4,16,38),(0x43ee50,18,35),(92250,18,43),(0x1ac3a4,20,35),(0x1e1ae,24,43),(0x1d9ce6,24,46),(0x986ea8,24,47),(0x2a8f28,25,47),(0xbb43a,28,29),(0x326978,29,35),(0xc5416c,35,47),(0xadb92a,35,48),(0xde4316,37,47),(0x64b14,43,47),(0x101d94,45,48),(0x156968,3,11),(0x43c7c1,3,18),(0x21a6d,3,28),(0x3bb28,7,16),(0x9022cf,7,48),(0x108536,9,30),(0xad5c64,9,36),(0x72736,11,16),(29030,11,29),(0x84a9b8,11,36),(0x38cac0,12,24),(22610,13,16),(97806,13,20),(0x8d608,13,34),(0xb7b76,14,20),(150,14,45),(0x2daba4,16,35),(14155,16,45),(59740,18,38),(17814,20,25),(0x9a84a,20,30),(1184,20,43),(0x68d26,28,36),(0x1a488,29,32),(0xb1886,38,48),(0x2d90a,45,47),(0x174a85,46,47),(63620,3,8),(0x66f03,3,10),(0x13d7ec,3,14),(22426,3,27),(0x4a2fe,3,47),(0xfbd24,6,9),(0xbb0bd4,7,12),(82500,7,46),(0x1271e0,9,12),(38086,9,14),(18904,9,31),(5055,9,48),(0x4f5ba,10,29),(0x1d43e,10,31),(0x2d8e44,11,32),(0x56c93,11,37),(0xbe663,11,39),(13,11,44),(0x378f7,11,47),(0x1f4af8c,12,35),(93427,12,38),(0x99a57,12,45),(536,13,22),(33580,13,35),(2865,13,47),(54145,14,37),(760,16,34),(415,16,43),(17981,17,47),(0xbea14,18,37),(43195,18,47),(1460,20,20),(28616,20,45),(74241,22,47),(40810,23,35),(0x216f6,23,46),(0x4891c,23,47),(8,24,25),(0xc779a,24,35),(172,24,45),(0x58d09,24,48),(28742,26,47),(0x61d77,27,47),(11256,28,31),(4750,30,48),(0x3011dc,35,36),(0xa331e,37,48),(97409,38,47),(0x37a5f,40,47),(0x47c21,43,48),(3778,44,47)]
def sqs : List (SquareTerm 13) := [(0xc51ee4,![0,1,-1,0,0,0,0,0,0,1,1,0,0]),(0xd541c,![0,1,-2,0,1,0,0,0,0,0,1,0,0]),(0x1426197,![1,0,-2,0,1,0,1,0,0,0,0,0,0]),(42250,![12,-8,5,-2,-2,-2,2,16,-10,5,-8,-16,9]),(87875,![2,-1,-1,-1,1,-1,2,-1,0,-1,-1,2,-2]),(650,![6,-101,183,2,33,2,-240,169,-144,-2,-101,-187,256]),(0x4783d,![1,4,1,-1,-7,-1,5,3,-6,8,4,1,4]),(24325,![17,-8,-22,0,16,0,11,-1,-3,16,-8,-14,7]),(2650,![31,-39,18,-3,14,-3,-11,25,-36,1,-39,-19,64]),(250,![193,88,-216,48,-2,48,-29,157,-82,76,88,-256,-113]),(200,![72,-256,-64,32,159,32,186,-196,193,24,-256,-115,-187]),(0x4c82d1,![0,0,-1,1,0,1,0,0,0,0,0,0,0]),(0x3b92c8,![0,1,-1,0,0,0,0,0,0,0,1,0,0])]
def scale : ℕ := 1
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t10 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N10

namespace W22Vega13.C28.N11
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t11
local instance : NeZero t11.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x14fc21132e58,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x12fbaae2bab0,0x110110101120,[.raw 2 0x35d775f 28 0x1962e012d012901fa22461e141c0a1b141a14100a0f02de15012f02]⟩,⟨2,0x88ac7c7bc04,0x1111011000211,[.raw 2 0x1575ff5 28 0x1290a21051e051b051a05170a160a11050f3e0e050d019b17012602]⟩,⟨22,0x7bfc7e6151c,0x3111011000211,[.raw 5 0x15294bb2977bdeca5 29 0x52e0a251e230220021c0a1b0e0e020d140914070a0605170b26100c04,.diag 6]⟩,⟨22,0x17e8b5cc80ec,0x3000100111200,[.raw 5 0xbdef65deca52ef7b 29 0xb26100c04052e0a251e230220021c0a1b0e0e020d140914070a060517,.diag 16]⟩,⟨2,0x22d72a015770,0x1101001010021,[.raw 2 0x177ddfd 10 0x130012f012e06012702]⟩,⟨2,0xae48885312c,0x1401301210001,[.raw 3 0x4932934924 8 0x224020223020904,.raw 3 0x4916924924 6 0x20902022402,.raw 2 0x1f7d5fd 6 0x13002012e02]⟩,⟨6270,0x11b87ca661fc,0x7610510403112,[.raw 11 0x65483420b2a6545799532a654ca820841654 37 0x38f2c392b01ab2a0b91260dae1f04ba1c0dae1606961204ba1008f40e0515721701b81204,.diag 2760,.raw 12 0x1b1053053bcff671b1bcff67f67f673eb053bcf 36 0x652d01c12a672973d0230dd62202de200f8a1005940f07840d05130a8f2803cc26461706,.raw 12 0x5208b8c508b8fe88b88b85205205208b8c508b8 33 0x22ce2402831d02831b04f31802831404f312020d07982401b81d01b81b01b81408,.raw 14 0x2564cc69a9c9591a9c6a7256495925646a71a9c6a72564 11 0xae42e020ae4301bb60b04,.diag 3510]⟩,⟨6,0x103311d7d150,0x400100131200,[.raw 4 0x9379779997d79 19 0x230032e04052f142602170215060e0a0a050d,.raw 3 0x7ff9fcf27f 33 0x3260203294b210f1e2d1c2d1b4b1a2d172d150f143c113c101e0f04de0d03c71b,.raw 4 0x7d97997779997 8 0x130020230032e04]⟩,⟨28,0x80495efef80,0x6504100131200,[.raw 6 0x33a697cda735d7369a73 21 0x52e0e26140906012c322432231c0e320c3206050d,.raw 6 0xb82082082083c820820 22 0x150c026926232546230e201c1d1c0d460901d2070a11,.diag 20,.raw 4 0x3dd3dd333ddd3 8 0x530120b04052e02,.diag 21]⟩,⟨6,0x1d9bde128dec,0x300100111200,[.raw 4 0xc6ac4ac664aac 21 0x12e0326040b06052f052602170215060e0a0a050d,.raw 4 0x7d97997779997 8 0x130020230032e04]⟩,⟨60,0xf670530edc0,0x7601501413002,[.raw 7 0x3f790de3c8cf1e3c791a378 38 0x31c0712050507843005d92c242b02f72a208e1f01d21a02e8181bd4160eba1216a20c07b615,.diag 15,.raw 6 0x1653a59ec8ce4ccb2dcc 39 0x1be30012b022a01290f284b2632240a1e041c0a1732070a17052f0d2e142728230414100a020d,.raw 7 0x456d1566894da2b68b2a2b6 18 0x31d021b02180312081e24011b0118031408,.raw 7 0x44f0f223c791224478f1e44 8 0x42e020430340b04,.diag 32]⟩,⟨39330,0x93e35ebdfa8,0x8710610504132,[.raw 15 0x5008a010851aeb25d64428d7592eb25d64bac84fa89f55d64 43 0x42e62e12da2c02d62b08822a42e6260185cc2442e62342e61f5dc21642e60e051505ac1c05ac1712da1206,.raw 17 0xfb707db83edc1f6e106d87db83edc20db106d8836c3edc32a24fb70 44 0x4c80e0201e9bd2f01cda82e06ec2d229c261c95250ba21e0ba21d52901c5db2190ba2145db21038aa0b0319,.diag 10710,.raw 15 0x184815d82bb2ca95d083091654bed87054c5f09690c245952 47 0x4ff2d13c52a04ae2908b49623028b982235b82001d29e1031f60f719a0d0a13132a4185281adc2613a62305ac190a,.raw 14 0x356cc7331ccc7331c970331c0d590b20d5a5c0cc7331c 28 0x2b3a22414851d03991b1edd181edd141edd12020d05ac1d0de21b04,.raw 16 0x878fe3517871878f78717871878f878f878f787178717871878f 15 0xf8f2e5dc20b040f8f3001b7c20b04,.diag 32300]⟩,⟨4160,0x208ba2d4000,0x1870610543120,[.raw 13 0x17fd40b9ecd0e27b33d9e186ffb8613d99ecefe7861 35 0x10a52e14141f8c090601fa304fbf2f012c092b019bbc24019bbc235a205a1932060513,.diag 2600,.raw 12 0x1a1d27d277b9d2770f7b97b97b9d2770f70f7b9 52 0x5c4cc2f1ff72d1cac2c17ae2101fbb42002b2e61902a9841809e21509e21102c9880f02a9840d6faa0601871905b72e02b81c04,.raw 12 0x1a86085b8b1cfe05b8b6cbd0b6c5b85b85b8b6c 36 0x14a823101402941008900c0801c830082c122a01822919b22819b22608e01b0390060511,.raw 14 0x20008002000c1020008002000800200080020008002000 8 0x20c0240220c00902,.diag 2600,.raw 13 0xc9ae6d4d999353669b33269934c9a9b34d9a6ccc9a 11 0x6e6300206e62e12f40b04]⟩,⟨7150,0x193c381cbe60,0x7610510403112,[.raw 12 0xa4ea4e346cd8cd8346cd8cd8cd8cd80bc0bccd8 34 0x5b2c0d2b272a02c52603861f0386161e1201821002840e1201821c01821702e81206,.diag 2560,.raw 13 0x94935f9afde3791b5dfc6972376a5c8db9252931a5 55 0x18ce3001932d03972a01b42901e5a62332e4220a94201fe61001d20f11de0d319c0a32e4090a190d2b05e92807c5267e1e02801714060c,.raw 12 0x304a7ad04d04d04804a7a30457a304804d04a7a 30 0x37ee2401cb1d01cb1b05cb1803c71405cb12020d02801d02801b01821406,.raw 14 0x2500c9c1b009401b006c0250094025006c01b006c02500 14 0xa802e08fe0b040a80301af00b04,.diag 4700]⟩,⟨14,0x63118b9fab0,0x4113011000211,[.raw 4 0x611bf11ffff11 21 0x192e012c322432231c0e32060a0d0726050c0a0906,.diag 4,.diag 9]⟩,⟨14,0xd25c466ff80,0x4111013000211,[.raw 4 0x6111f1bffff11 19 0x192e012c32221c0e32090a0b0726050c0a0606,.diag 4,.diag 9]⟩]
def pts : List (ProductTerm t11.length) := [(0x3811eb1270458,3,7),(0x3705a769ab48,3,13),(0x359ea5917c50,3,14),(0x5b1079bb3c00,3,15),(0x678161f71c88,3,24),(0x9390ba226f62,3,46),(0x12346f622090,6,9),(0x2070436e1c88,6,28),(0x1458b2a9db560,6,34),(0x5f997caea90,6,42),(0x64e318090c06c,7,10),(0xb5743c8a9b0,7,43),(0x315b0d5d42982,10,11),(0x107753e306068,10,35),(0x1e6de9235a325,10,46),(0x51179d91f9280,12,35),(0x4b3b498c148,12,43),(0xa6560133ed4,12,44),(0x16fbd9398c17a,12,46),(0x159bea1a11c,13,43),(0x9ee899ea7e0,14,28),(0x5cd7f8acae8,14,43),(0x2d63371569c,15,43),(0x2dc59e39918,16,43),(0x1187fac03f8,16,44),(0x11babe297914,18,37),(0x299b462657c,18,44),(0x380d56c9b5a8,20,35),(0x2420e958b14,28,47),(0x2c6f67b603c,32,42),(0x486ca04ce460,32,46),(0x25f248ac983f2,36,46),(0x7ca10ebcabfc,37,46),(0xc0b75a8ce3c6,38,48),(0x9c08cc2e7ee,43,48),(0x31a2eed6fa9,44,46),(0xe30c1e29b87c,47,48),(0x200f970f048,7,22),(0x8dad24af5e4,10,23),(0x1af4f5872f8,10,43),(0xa320eecb300,18,35),(0xe84c12ebc78,18,38),(0x4dfd8a12d0,20,23),(0x1983a647db0,22,23),(0x748b7337fd4,23,38),(0x1eb659ccc274,35,48),(0x218f29e522a0,3,12),(0x55428fff46d8,6,46),(0xa5d9cce578,12,34),(0xdd7894a920,13,35),(0xf34925ebf8,14,18),(0x9e8f3df21dc,16,38),(0x48c6987186,23,47),(0x2d6864c798,24,35),(0x77287c8dc68,28,36),(0x505c4a33054c,46,47),(0x5c03d746a28,7,38),(0x22311e3c912,7,47),(0x2ab05771430,9,35),(0x1066a8c192c,10,18),(0x11b3b43a645ad,10,48),(0x499eafdd74c,11,38),(0x1c04d7a0e,11,44),(0xd6df561c15a2,11,47),(0x116bdf5418,14,34),(0x2447a6cd818,14,35),(0x9d6547fc92,14,46),(0x1cf3782750,14,48),(0x2fa1d08d202,18,47),(0x2b1bdba7608,23,35),(0xb3c0fbcec,23,37),(0x6ecc2b72758,28,35),(0xd822c9a0,30,42),(0x499944948da,31,46),(0x28a09455,44,48)]
def sqs : List (SquareTerm 13) := [(0x12c29916670,![6,2,-1,0,-9,4,-8,16,0,9,2,-16,12]),(0x1e2dd2a7c88,![6,-4,-1,2,-4,4,12,-2,2,-4,8,6,-16]),(0xe417e1e64,![17,41,0,-6,-64,18,9,24,-6,60,19,-41,1]),(0x3fab739390,![17,8,-16,-10,10,-28,10,-4,-10,14,12,16,8]),(0x2165eaee4,![41,-74,-9,58,50,-74,93,-143,58,-75,39,256,-128]),(0x89544d8fe0,![5,6,-8,-8,2,-2,3,-2,-8,5,5,2,1]),(0x2219c2b38,![69,-7,-123,24,69,-40,88,-118,24,-180,159,256,-184]),(0x1f28753ba8,![32,64,-9,-26,-42,-64,27,6,-26,7,44,57,-9]),(0x16c83b58ec,![43,25,-20,-8,-41,-6,7,64,-8,34,9,-35,21]),(0x31d1ff890,![36,34,-22,-32,17,-98,51,-47,-32,40,6,64,11]),(0x8d9937a3404,![2,0,1,0,-3,0,4,-2,0,1,1,1,-4]),(0xe825ebbdc,![22,9,18,-2,-44,-8,-3,64,-2,44,12,-58,21]),(0x23479c8a3c,![23,29,34,-22,-64,-22,4,21,-22,34,24,3,29]),(0x60ed7692a8,![1,10,4,-2,-16,4,-4,9,-2,12,-7,-15,14]),(0x1911208580,![62,35,-44,-24,-24,-34,64,4,-24,51,40,5,-45]),(0x1debaf650,![42,-48,-216,-58,256,-10,-55,47,-58,77,-25,-101,140])]
def scale : ℕ := 1
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t11 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N11

namespace W22Vega13.C28.N12
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t12
local instance : NeZero t12.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2b749fd14c,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x12d08e3f3c,0x110110101120,[.raw 2 0x35d775f 28 0x1962e012d012901fa22461e141c0a1b141a14100a0f02de15012f02]⟩,⟨14,0x14139fcd10,0x4003100111200,[.raw 4 0xaff51ff111fff 21 0x726050c0a0906192e012c322432231c0e32060a0d,.diag 10,.diag 5]⟩,⟨2,0xa6e520d48,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020b04012702]⟩,⟨32580,0x1501c1d750,0x7601501413002,[.raw 16 0x7a787a78884c7a787a78884c7a787a787a787a78884c884cf9bc 50 0x5c4120208b9e12c04affc2a0cdd2901fec4212ae0b61f7fa21c01fec41a7fa2172ae0b6161cdae2127fa20f7fa20e02c519,.diag 11540,.raw 16 0x686c8577a4586b326b329d0052b9c582660f986e9d00a45852b9 74 0x1d8ff2f08d72c16922a02e529018f952637bc24038da22356e6207496177bc2120a1514a83001e6ee2e752d04a3290bdc2749ea2605cf922314a8220488200ad01d30f914058a0f0519,.raw 16 0x7fa8732d92fe5ab4d9f89a56732d7fa85fd77fa89a5692fe732d 52 0xcdd1d02871b09e5180cdd12080995f43040842a18f69e2401aae02101cae21d02c39a1801aae017549f1420821201aae0102915,.diag 19590,.diag 23830]⟩,⟨66550,0x527ea71f4,0x1101401312001,[.diag 11000,.raw 17 0x830b4185cf325355a9aad9e64a0c2f0e02f54dac10cf3267992e193 58 0xb2c04d42a02f62909ba2009ba1923d0121d9c112fa20c2fa20b1201b9df3002d82c142b17b82602faf4232ef02209ba1c07f2190a1801be1714,.raw 17 0xfafa7d7d514c9c6b1e74ea2993ebe9f5f488b87f71514ca8a649c72 35 0x3e42c142a09ba1d09ba181dd8120a01d4d93004c92a03e4292fa22411ca1225e8110c]⟩,⟨101200,0x1c9d3fac00,0x1601501413002,[.raw 18 0x1ef987be62189c7be61ef9886271ef987be61ef987be62189c862737ae8 30 0x10b4120229c12c15df2a13e22101c5d41f01d9b6160197e61262ea07040f,.diag 29600,.raw 18 0x182bb7eb65fad96cfce5f6f7562d8ea5e808d86718e88681077eb65a809 58 0x21cc2f3d2c4ace230db8201cae1735d60d62b80c07b6061001b4d53052e82e0a882a01ee2901d9fc2604d48c2332e4220ef61d48a21217ea0914,.raw 17 0xc8055e0dec8cd2d9b76a1ebc0af06c6bdac44f9427cb0176466a2b7 49 0x1822c09d92a01abbe261dec1d0ef61862b81232e40c0e028fbe3001952962b82404e2180a941101be0e38fa0d32e40710,.diag 73500]⟩,⟨519600,0x3edc4f5900,0x7610510403112,[.raw 19 0x4f41a9e83484bfaf8e85f1d0425fd7c742f8e85f1d0be3a0455208aa45f1d0 44 0xbf2a23047852c0a932b1eb92a01fddb260bf2a22302ba881265be1003fbb60e1265be1c65be1702a6ec1206,.diag 39525,.raw 19 0x1c5d638bac7175a2ce65d4b45badb752d2ea5a5d4b4a749ef6c8d5d3bcb408 68 0xe862a0cd3290db1bd2305beac221980200dfe1d01ca9d1004af970c02eca10b02eca10a01b4bc0916079c2b07f3912808aacd267bc21b7bc21903f4e4070bebd006020f,.raw 18 0x118bd8c1523054eacf23054462f630548c15230548c15118bd8e5a75100 50 0xa9383301cef2a178c291fedac2407a22002a0d61d0487ce1802a7f81201dfd61101e6f80e02150bc62b6feb1c05f5e80906,.diag 0x50c94,.diag 0x6242b]⟩,⟨14,0x11a8552fb0,0x1411013000211,[.raw 4 0x1611f1bffff11 21 0x1930012c32221c0e320c32090a0d0726050b0a0606,.diag 4,.diag 9]⟩,⟨22,0xa13107744,0x4100100131200,[.raw 6 0x202a0820820820836820 20 0x160b023730372f01dc2616171615420e6e0a0f0f,.raw 5 0xbdef65decbb2977b 29 0xb26100c04052e0a251e230220081d021c021b100d14093c070a060517,.diag 16]⟩,⟨14,0x36c891bfa8,0x4300100111200,[.raw 4 0x5aff1ff111fff 23 0x7260a0c050b061930012c32230a1b120e320932060a0f,.diag 5,.diag 10]⟩,⟨22,0x5760da07c,0x3111011000211,[.raw 5 0x15294bb2977bdeca5 29 0x52e0a251e230220021c0a1b0e0e020d140914070a0605170b26100c04,.diag 6]⟩,⟨14,0x18404688f8,0x4113011000211,[.raw 4 0x311bf11ffff11 25 0x5251e241423021f020f0e0e020d0a0605110726020c0a0906,.diag 4,.diag 12]⟩,⟨2,0x3fee27008,0x1101011020011,[.raw 2 0x1775ff5 12 0x12f020b0207060126020a04]⟩,⟨2,0x18cb57a718,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012f020b04]⟩,⟨2,0x3149d3f7c,0x110100121100,[.raw 2 0x35df75f 12 0x126020b020a06012f020704]⟩,⟨2,0x22cfa770,0x100100111200,[.raw 2 0x37df57f 21 0x126020b040530052f052602170215060e0a0a0f0f]⟩,⟨2,0x81abfafd4,0x110110121100,[.raw 2 0x35d775f 36 0x4f12e122c082906d22301a020141e5a1c5a1b01b41801b40f0a0d02de0708b319012f02]⟩]
def pts : List (ProductTerm t12.length) := [(0x6a8faebd44,3,13),(0x137853dd89,6,42),(0x963a654d824,7,10),(0x453fbde0a0,7,35),(0x368c26d241d,7,48),(0x742fc3dff4,9,36),(0x645cba72d,9,42),(0x126e171f95c,11,32),(0x13805d336b2,11,48),(0x1eabf5237b6,12,35),(0x2130636f78,12,44),(0x3bccb7f6a12,12,46),(0x19613bedd,13,43),(0x4a1aa8d293,13,47),(0xb4186e6e0,13,48),(0x27f65cdfaa,14,14),(0xd11b972ffa,14,35),(0x8faa258fc,14,43),(0x72ffc20907,14,48),(0x7254869d6f,15,38),(0x29caf6df7,15,43),(0x44e995878,16,43),(0x311703530,16,44),(0x3c46cbb84,18,44),(0xa8e4a9ff31,20,35),(0x102eba67ff2,23,35),(0xaa36ed71cf,24,35),(0x1b371e9130,24,36),(0xad8db0b7,24,43),(0x9feaa3a926,28,48),(0x9724d8588a,30,48),(0x25e309a2519,11,12),(0x603e41bc90,7,28),(0x82444f85a,7,43),(0xcdfee86ea9,7,47),(0x697257fe9a,13,35),(0x96f035f4,15,18),(0x375ed563ad,15,48),(0x3b6b3c496,16,34),(0x45ccc44e,28,36),(0x24e9e95dcee,3,12),(0x989574bfe8,10,11),(0x2ae5df9c14,3,15),(0x81d1ebfc,11,38),(0x958ceba90,11,43),(0xb7a5f91eda,12,24),(0x76e367cd6,12,43),(0x647b9fc0e,14,18),(0xf8f1cee6,14,47),(0x39e18cb235,15,35),(0x160f45392,16,22),(0xaf8234749d,16,35),(0x5ef1cd5960,16,48),(0x24fa9835c,20,42),(0x1fb3c1c2,22,23),(0x2b475e28c0,23,34),(0x2dc5a2d84,24,48),(0xf2164eeb,28,42),(0x3f6cc93c6,32,36),(0x823a15aec,3,11),(0xa55d8bae4,3,14),(0x2e5b6ec6,3,18),(0x1a97ab25a,6,29),(0x7aa6f6bc3,7,12),(0x6f8849f0,7,38),(0xf5b7f69c,9,23),(0xdd6e27df7,9,48),(0xea1f2d6e,10,14),(0xdea0d7cdd,10,23),(0x6285f44bf,10,35),(0x13458af4c4e,10,46),(0x22d2bff4a1,10,48),(0xbd27c61bc,11,36),(0x622aaf46,11,37),(0x3cc244082,11,44),(0x421587965d,11,47),(0x5c81e2d4e,12,14),(0x26b486a3f,12,18),(0xc7dc7ad9e,12,22),(0x53da0870e,12,34),(0x2b82725292,12,37),(0x23f3a048,13,18),(0x8900898,14,16),(0x864c6b6,14,22),(0x472cf1c8,14,28),(0x26e8575f,14,42),(0x1921c89262,17,36),(0x1f4e2f,17,43),(0x805755,17,44),(0x8464592c,17,48),(0xcfafce5,18,23),(0x9c03a37c,18,35),(0x1b1ac62a,18,36),(0x337275f,18,42),(0x94881bc2b,18,48),(0x1caf6a28,20,23),(0x96d245d62,20,48),(0x67de17fa3,23,28),(0x2b612a,23,42),(0x11db59ad11,23,48),(0x187d3de1,24,38),(0x455debe,28,31),(0x797d7951,30,42),(0x60418b,30,43),(0xdb14419,32,42),(0x136100d,32,44),(0x2f003b4641,32,46)]
def sqs : List (SquareTerm 13) := [(0xee6f5fbed8,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(0x6522916059,![0,1,-1,0,0,0,0,0,0,0,0,0,0]),(0x4ebbedeeeb,![1,-1,0,0,0,0,1,0,0,0,0,0,0]),(0x2264f7a7c0,![1,0,1,0,-2,0,2,0,0,1,-1,-2,-1]),(0xd85b96760,![4,-2,-1,0,-1,0,2,2,0,1,4,-1,-2]),(0x1af5b5cb0fa,![0,0,0,0,0,0,1,-2,0,-1,1,2,-2]),(0x13e2127c2b,![2,0,0,0,-2,0,1,1,0,1,0,-1,-2]),(0xf2074813,![3,2,-1,0,-4,0,-2,5,0,1,-2,-3,8]),(0x4ae2884258,![4,1,-3,-2,0,-2,3,1,-2,0,3,4,-1])]
def scale : ℕ := 1
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t12 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N12

namespace W22Vega13.C28.N13
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t13
local instance : NeZero t13.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x19feb3,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x19984b,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013002]⟩,⟨18,0x4136d5,0x300100111200,[.raw 5 0x197e727ce4e73e739 15 0x9260a0b04012d0a17120e320a0509,.diag 10]⟩,⟨36,0x1fd521,0x1110010300112,[.raw 5 0x52977b2ef7bd94bb 21 0x2932f022d092c092b5a0e140d04a60c190f0b2802,.raw 4 0x111ff1ffff11f 33 0x5e2d01cf2a01cf290bc326018cd023049c20049c1a10961007ac0f08b313072802]⟩,⟨3360,0x260b33,0x110610504312,[.raw 12 0xabe389389abec94389abebf4d9db54389389d9d 49 0x35a92f12e02e01fc2c02912b1980231f960e0a0d552c3e2b202a35db2812ae2602c01d07ac1704ec1277f60c189c0a0a15,.raw 13 0x118673d39ea30cfb073d461a0a118673d6e69cf5186 46 0x3862e02b6230402c72d09b02c01d92a018c9e2608ae2119c62019c61f21f4182ad41519c614449a1162cc0e2319,.diag 630,.raw 11 0x40080100200400801b7e0040080100200400 36 0xca72a01e1cb2603c3962303d6ee2220e8207b861c20e81a7b86197b8610521305df0602,.raw 11 0x64c6dadb72664c6dadb72636dc98db5b6b6d 24 0xd902401a81d01a81b01a818151415120c01931401931204]⟩,⟨18,0xcc093,0x300100121100,[.raw 5 0x197e727ce4f939f39 15 0x9260a0b04012d0a17120d320a0509,.diag 10]⟩,⟨2,0x313612,0x1101001010021,[.raw 2 0x177ddfd 8 0x130020c04012702]⟩,⟨2,0x75b34,0x310100121100,[.raw 2 0x1ddf75f 12 0x126020c020a060130020704,.raw 3 0x6924924924 8 0x130012f04020c02]⟩]
def pts : List (ProductTerm t13.length) := [(0x461a74,3,7),(0x1097d9,3,20),(0x4c518,3,41),(0x185fb92,3,47),(0x2b61c90,6,47),(0xe2856a,6,48),(0x1eb7060,7,12),(0xa33ae9,10,14),(0x4f9a73,10,18),(0x81b199,10,23),(0x25f610a,10,46),(0x2cf54a2,10,47),(0x14a850,12,22),(0x9d86bc,12,23),(0x9f101d,12,39),(0x6e17b,13,43),(0x20a2fb,14,20),(0x323525,14,30),(0x1e0def,14,35),(0x4bfe8,14,43),(0x3f3e0e,14,46),(0xbb49fd,16,38),(0x405b1,16,43),(0x609614,18,36),(0x5591be,18,37),(0x319e17,18,38),(0x9e944,20,23),(0x24c62,20,43),(0x1af6d5,32,47),(0x54456d,32,48),(0x55eec,35,36),(0x1d17c1a,36,47),(0xe22a7f,36,48),(44480,37,41),(0x1669c8,38,38),(0x89637b,38,47),(0x38d97,43,46),(0x86e65,43,47),(0x2811f,44,48),(0x2d04578,10,11),(0x137359,3,13),(0x25a43b,3,14),(0x34accd,3,25),(0x696660,3,39),(0x8b5878,3,46),(0x4305e7,6,20),(0xc9e190,6,35),(0xa00c6,6,43),(0x4cbf02,6,46),(0x3c923d,9,36),(22777,10,43),(0x1d76ba,11,38),(0xc574dc,12,20),(0x5a4588,12,24),(0xd5d45,12,43),(0x365a8,12,44),(46904,14,16),(0x49cec,16,22),(0x2ba34,18,25),(0x1ac282,18,39),(6958,20,42),(0x2ad626,20,47),(0xe4007,23,35),(0x349314,28,36),(0x100daf,28,46),(0x1c0614,31,35),(0x2d4817,34,36),(0x4839b,35,44),(0x419ad1,36,37),(0x36a35,36,38),(0x40d3b,36,43),(0x20dfa8,39,47),(0x66e9a,40,46),(6573,42,43),(4363,43,43),(0x19a46,45,47),(0x84b6d,46,47)]
def sqs : List (SquareTerm 13) := [(0x315a4f8,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(885,![4,-47,93,-24,137,-154,-76,-162,-99,-103,-71,256,44]),(0xd8cf8,![1,-1,-3,0,1,-1,4,-1,1,0,4,3,-2]),(0x4b65d,![1,-1,-2,-4,2,2,0,-2,2,-2,-2,-1,-2]),(4805,![16,-2,29,22,-64,38,-22,64,-9,23,-1,-64,7]),(85567,![9,-10,-13,3,16,1,0,6,-7,6,-8,-8,1])]
def scale : ℕ := 0x1361400
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t13 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N13

namespace W22Vega13.C28.N14
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t14
local instance : NeZero t14.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨18,0x1b0b69,0x1311011000211,[.raw 5 0x789cf939f39ce4e7 31 0x2d30012d2d250a20121d0418181712150e14560e0e0d2806191909260a0b04,.diag 8]⟩,⟨18,0x1cdf23,0x300100111200,[.raw 5 0x197e727ce4e73e739 31 0x9260a0b042d30012d2d250a20121d0418181712150e14560e0e0d28061919,.diag 10]⟩,⟨4,0x37fdc3,0x4000100131200,[.raw 4 0x5888888888c88 21 0x30c020f2605250a230220041b040e0a090a070a11,.raw 3 0x6db2d964b6 27 0x2260202290a21141f0a1c141a0a150a1414110a0f01860d019b15,.diag 3]⟩,⟨36,0x361ccb,0x1110010300112,[.raw 5 0x52977b2ef7bd94bb 21 0x29330022d092c092b5a0e140d04a60b190f0b2802,.raw 4 0x111ff1ffff11f 33 0x5e2d01cf2a01cf290bc326018cd023049c20049c1a10961007ac0f08b313072802]⟩,⟨495500,0x128392,0x110140301120,[.raw 20 0xa8e9d6808768087ae8115bef96c6d7a268390b81a268344ae750379cb533a8f01 64 0x6869c2e0aa82d03c82b01c1c7264db61e1c901d3ff41006f4e203100cf52d0bf62b06869c2302e6fe1d03838e194db6144db6110dc2100c8cb80c0294c80314,.raw 19 0x5392936f666dece6fdaa79419bf6b6850f5e22da1437daa6cd3058949d38c5 71 0x2b3b62f05942b108d2a0282cc260abc9e23029ff22243ac2001ffee1d57981457981201dc8a101603c82c02fd872605e89223018ae01901b8ba176ed00e01b2f40c03838e0610,.diag 0x4213a]⟩,⟨136,0x1fa637,0x1010410301200,[.raw 9 0xf983be60ef97cc1df3077ce060f07 24 0x73002072d072c69264620461b461a4611700e10dc021913,.raw 8 0x54ac54ac5454acdcac5454acac 36 0x2c3002022d102b082a01fa280390260da423501e02841d02841950110e880b0390091919,.raw 8 0x6f916f91f76f916f916f6f9191 27 0x11300203a92e112d112a06d22402d41d01aa1801aa1701aa121911]⟩,⟨21000,0x120ec5,0x1101601510432,[.raw 16 0x689080008000800080008000800080008000800080008000d208 42 0x2ef00c025ae92f07c02c03d12b29822813f61f01961c13f61b01961a12e01613f61526d61210b40e0419,.raw 15 0x367472610591b3a30fcbd60d9d27882e4082c9059378c3ea8 44 0x642e7e2d089a2610b41d04d81903a41103a41041d00c319c031220842e542b20e82303a41e0bdc1903a4140c,.raw 10 0x3133b7133b713c4cedc4cedc4f133b4ed 34 0xb2d0b2c1a872618e2256e200ae21b6e1a09f4150ae21109f40f0ba40e1602933002,.raw 15 0x360940534d5598de3bd6c128b96c02bd75a6ab4d55d11ad0d 60 0xcf22f1f2b432a192802de2640ba23018c1d0ce8190594124cc80b20b606161df1300e2d342b02de281ac82609b02308b81d059e1410b40a06a00914,.raw 14 0x20dc7adb3383a03338cce1eb68370c5acce33388370c5a 31 0x5e2b5e2a2da8240fc61d6e1b0fc618089a120e12ae3012ae2e6e1424dc0608]⟩,⟨14130,0x15c258,0x6510410301120,[.raw 14 0x2c4471f16b4b111b645262c44873320c5261498f87a67c 55 0x59ba2e362d02a82b2ef0230bc81e049c190bc814158c0305114e2d05e42608c2230ac21d09d61902a81103ae1001860d23e40c1ebc0314,.raw 14 0x1e01ab6c88580767bb7806a27ec6eadb7805e01613630b 48 0x12bd30282b34982306c61d04a6140a9e0a01b4060e08d12f0f2b272a15be266c1b08cc1904a612340e2f980b148a0614,.raw 14 0x1eb294ba52ebce387a473a52e7ac9eb247391ce94bb212 33 0xcf22e21862407e01819e406080cf230422b422a0aa81d02c81805941207a2090e,.diag 3860,.diag 4770]⟩]
def pts : List (ProductTerm t14.length) := [(0x5b72c81,3,7),(0xdfa5f3,3,14),(0x30b2b9,3,24),(0x43e19c,3,47),(0x195e04e,6,35),(0x765a65,7,20),(0x2250349,7,48),(0x4860a1,9,30),(0x511e6,9,43),(0x11414dd,9,48),(0xaa878,11,43),(0x1022ff,12,35),(0x55cda6,12,37),(0x8a7d52,12,46),(0x345afa,13,35),(52477,13,43),(0xdf9a5,14,20),(0x3d95f,14,30),(0x3a08e,14,43),(0x7c0ada,16,37),(99637,17,43),(0xc5bbb,18,37),(32270,24,43),(0x6ee93,24,48),(0x3c1f4,25,43),(0xfb0c3,25,48),(0x39a11,29,32),(0x1c595f,29,47),(0xb524cd,32,46),(0x1a091f3,35,36),(0x166e070,35,48),(0x118e0dd,38,38),(0x55dd3,43,46),(0x7b049,45,47),(0x26917,45,48),(0x1970096,46,48),(0x156dd0e,3,11),(0x1067458,7,12),(0x5f1aeb,3,9),(0xa9d9cd,6,6),(0x116ba60,6,9),(0x591ae,3,27),(0xa3620,3,43),(0x1b569,3,44),(0x24420,6,20),(0xbc187,6,25),(0x2537b,6,43),(0x43c4a4,6,48),(88015,9,18),(0xa3afd9,9,36),(0x143ac89,11,35),(0x1db02,11,45),(0x545d92,12,24),(0x72208,13,38),(0x8c5ee,14,16),(0x13320a,14,25),(0x33d9e,14,45),(0x1f19a,16,35),(0x7c33a8,17,35),(67876,18,45),(0x19e4d,18,46),(19365,20,38),(0x98f52,24,35),(25258,25,25),(0x95c90,29,29),(90449,29,38),(0xb770f5,29,46),(0x266619,34,46),(0x85268,35,41),(96915,35,42),(0x166342b,35,46),(20671,37,41),(29459,37,43),(69415,38,46),(0x85911e,38,48)]
def sqs : List (SquareTerm 13) := [(0x263efbb,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(26714,![2,-5,6,7,11,-5,-4,-8,-7,-16,-10,10,7]),(0x16e530,![3,-2,-2,1,-1,-1,1,-1,1,-1,4,2,-2]),(257,![78,4,-168,104,155,26,-90,230,-256,-39,91,-216,101]),(0x1012f8,![0,0,0,4,-1,-2,0,1,1,3,0,1,2]),(8145,![24,-14,-4,-1,-29,0,7,46,0,15,37,-64,6]),(0xfc646,![2,-2,0,0,-2,0,4,-1,1,-2,3,3,-4]),(245,![30,-101,-199,100,161,18,256,6,-36,69,-87,-13,171])]
def scale : ℕ := 0x5e13d8354b7fc729c40
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t14 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N14

namespace W22Vega13.C28
open FlatCases
theorem solve7 : AffineWireTree.Solves t7 goal := N7.conclusion
theorem solve15 : AffineWireTree.Solves t15 goal := N15.conclusion
theorem solve19 : AffineWireTree.Solves t19 goal := N19.conclusion
theorem solve20 : AffineWireTree.Solves t20 goal := N20.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := AffineWireTree.combine t16 l16 goal solve19 solve20
theorem solve8 : AffineWireTree.Solves t8 goal := AffineWireTree.combine t8 l8 goal solve15 solve16
theorem solve3 : AffineWireTree.Solves t3 goal := AffineWireTree.combine t3 l3 goal solve7 solve8
theorem solve17 : AffineWireTree.Solves t17 goal := N17.conclusion
theorem solve21 : AffineWireTree.Solves t21 goal := N21.conclusion
theorem solve25 : AffineWireTree.Solves t25 goal := N25.conclusion
theorem solve26 : AffineWireTree.Solves t26 goal := N26.conclusion
theorem solve23 : AffineWireTree.Solves t23 goal := AffineWireTree.combine t23 l23 goal solve25 solve26
theorem solve24 : AffineWireTree.Solves t24 goal := N24.conclusion
theorem solve22 : AffineWireTree.Solves t22 goal := AffineWireTree.combine t22 l22 goal solve23 solve24
theorem solve18 : AffineWireTree.Solves t18 goal := AffineWireTree.combine t18 l18 goal solve21 solve22
theorem solve9 : AffineWireTree.Solves t9 goal := AffineWireTree.combine t9 l9 goal solve17 solve18
theorem solve10 : AffineWireTree.Solves t10 goal := N10.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve9 solve10
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve11 : AffineWireTree.Solves t11 goal := N11.conclusion
theorem solve12 : AffineWireTree.Solves t12 goal := N12.conclusion
theorem solve5 : AffineWireTree.Solves t5 goal := AffineWireTree.combine t5 l5 goal solve11 solve12
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve14 : AffineWireTree.Solves t14 goal := N14.conclusion
theorem solve6 : AffineWireTree.Solves t6 goal := AffineWireTree.combine t6 l6 goal solve13 solve14
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C28

namespace W22Vega13.C29
open QuadraticCertificate FlatCases
def t0 := roots 29 true
def l0 : Linear 13 := ![0,0,0,0,0,0,-1,0,0,0,0,0,6]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
end W22Vega13.C29

namespace W22Vega13.C29.N1
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t1
local instance : NeZero t1.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x117df2706a8,0x1111011020011,[.raw 2 0x1575ff5 28 0x1290a21051e051c0a1a051705140511050f0a0e3e0d019b17012602]⟩,⟨2,0x95f4bec0f0,0x1111001020011,[.raw 2 0x157dff5 29 0xf2f012e28230120011e121d0119011501120a0e05062d170126020704]⟩,⟨24960,0x16648758000,0x8701601543021,[.raw 13 0x1600b005800e01600b001c02c00700b005802c00700 46 0x13802e1dc02d10c02b01a5801e19801d41801c19801941801701a5801401a5801319800e01cd800d0f1906801002,.diag 9680,.raw 16 0x76c676c68dd776c676c68dd776c676c6d84676c68dd78dd776c6 46 0x99d120273a92e39ba2d1de32c48c6290192e62003abde1b0192e61803abde150196f81103abde0f0192e60d1e17,.raw 15 0x2a7a50bd4ca553d577aa652a9eb51d301a88d54ca6994b01a 50 0x68290ed8264ee0230e831202a01108900e049c0b0e0ba02a019729388c271dbf2616c024059e2332c62205ce1e07a6150213,.raw 14 0x29c045829c05c03c80a701160a701160a7029c0a701160 23 0x3c802409e01d09e01b09e01809e0120a25c02409e01404,.diag 23100,.raw 15 0x7fc0800100020004000800116820004000800100020004000 11 0xba02f0215a02f20c00604]⟩,⟨17000,0x1575ef691c0,0x7610510401320,[.raw 15 0x2b485690ad230343890569181a1c4853203c00ad236d86068 31 0x1882e15a01005a80e0601882d442b0da4280ad01d0ad0191ac8091ac8060e,.raw 16 0x8273827382738273827382738273827377517751c4db82738273 44 0x392e020efe2d0efe2c04c42b05e795264af61f01c3941b4af61601c39415028e8a1101c3940f02a9a20e1b17,.raw 14 0x1bb1711da2118d6e0d662ded1f8469c1856d98b68861f1 68 0xcdd290ce5f22301bed02234c01e04ce1c0189de1b04ce1907de18698016559e141e80120183f01105c2a009211b102b2b290af826319c2428d02301a01c0182176e1210,.raw 14 0x282071a16f0e0938245e19c68a082d02a0817865bc1c68 25 0x42b4241e1d06d21b0298140806b41d06d21804ba1406d21208,.diag 15050,.raw 15 0x6fa880010002000400080010c820004000800100020004000 12 0x6a02f022fd42f42b4060305]⟩,⟨18,0x563899959c,0x1411013000211,[.raw 5 0x789cf93c739ce4e7 15 0x12c0a14120e050709260a0b0a0606,.diag 8,.diag 8]⟩,⟨54,0x1546cd2d25c,0x1111013000211,[.raw 6 0x514517b168efbefb145 18 0x192f032e0196221e1b360e050b1b26230604,.diag 19]⟩,⟨8880,0xdf5d46d600,0x7101601543021,[.raw 13 0x13186f0cc6166931898c17f6630fc1e6e4c626305fd 47 0x1f62e09fe2d05ae2b35cc1e189c1d17901c189c1917901716a71435cc13189c0e34c00d0f19322e028b1403941006,.diag 780,.raw 15 0x3ec87d910751f643ec883a8fb21f6461787d9107520ea3ec8 40 0x19c120253822e1db62d16dc2c35cc2907a22102adbe1b07a21a02adbe1501eaba1102adbe0f3715,.raw 13 0xd30339e0d166f07dc1a2cdfa4067382860d3068e57 42 0x65290dbd2630862301ca1b07f21202c01113880b020f02a72a13dd270cc0240be6230cc02205b215020d,.raw 13 0x12585c650e12ebefba1c2e324b09ac92c50e2870b8c 25 0xd952403bc1d02dc1b03bc1803bc120a15c324601b03bc1406,.raw 13 0x1ff080040020010008004c820010008004002001000 11 0x6a02f0205a82f0bc80604]⟩,⟨570,0x5e384fd4978,0x1100100131200,[.raw 10 0xd836312c48d8c4b123610a42b12c4b12 25 0x502f01f0265a2428230a2212110a0e03e00b10012e029d2a04,.raw 11 0x40b81702e05c0b81702e05e137b302e05c0b 35 0x12e0204bc2e01be2d01be2c03b529029d2111891b029d1a11891511891111890f3715]⟩,⟨359100,0x186506c72d0,0x7610510403120,[.raw 20 0x6b52171d4f71d4facf996bbd96b521acf996bbd9876b345c3b71d4fc980bacf99 64 0x18a72e29d61703a4981002d80e0801c5fd2d01adee2b0380fb280891e6231285a61d02c9c41b0ee4ca1902c9c41502c9c41102cfbc0e3785a8093785a8060a19,.diag 0x56edc,.raw 19 0x3c9bc86050ca13d19b1e4723583c70c0a36b9c590cb78ff4966d59427c9694 59 0x68972609d6fe234d981e1cad1b28fc18249c1645a91476940e059ef8091228fc2b01b6dd291bc6af264fbfb2243380c2230399d81c089fb2120a0f,.raw 18 0x32a4d55cc4fd04ee98bba6272e795731ca936b5e0ca935cb9e3f4115731 30 0xafade2452d21d018ca31b2489140839d11d018ca318689a14018ca31208,.diag 0x418b6,.raw 19 0x71434800010000200004000080001199b20000400008000100002000040000 14 0x1ccec2f020286de2f03d3ca0604]⟩,⟨54,0xb7f52aa03c,0x3110011000211,[.raw 6 0xb145efb144efbefb145 26 0xc2e032c09b02404d8231e1e03860e1906190f012f1b26360906,.raw 7 0x70810204081060408102040 8 0x12f02082f090604]⟩,⟨9260,0xccead83580,0x7601501413021,[.raw 13 0x12c09604b00a012c09601402581180fa04b02580500 49 0x15a22d17ca2b48ac1f018ca81e02aec01d02aec01948ac16018ca8142cec1301a7e8113eac0e4dfc0d3719402e05c01004,.diag 200,.raw 14 0x18e1638684a6386147a1298e1c3756fc8e5684aa129ae9 44 0x181291591262996230ada1201d01106f80e020d04290cde2764260488240ea62305ad22211e681b01891512,.raw 13 0xe79700dc32013e0fb863805cf256e73cdc32e18e01 25 0x16932403cf1d181b03cf1803cf120a0e832403b71b03cf1406,.diag 6260,.raw 14 0x37fc800200080020008002208800200080020008002000 12 0x4882f0217fe2f2496060305]⟩]
def pts : List (ProductTerm t1.length) := [(0x69dc409ca,3,14),(0x4fd73c25212,6,34),(0x5a8627c4bf,6,43),(0x1aba701844f9,7,10),(0x28dd6e64857,10,23),(0x3b49cbb381c,10,30),(0xf51c2bf4,10,41),(0x24f26cf804fc,11,29),(0x712f72c54af0,11,36),(0x3c2217d984e,11,46),(0x2c3e60e5432,14,14),(0x19fa917001f,14,18),(0x1b83bb05172,14,28),(0x158f5563174,14,35),(0x7e68c1dcd9,14,43),(0x3e3d3739b54,15,36),(0x4ddb31cfb98,16,38),(0x59d60591296,16,42),(0x262fe16ac,16,44),(0x3f6acf584,16,46),(0x8af285682,17,46),(0x1724958a02c,18,24),(0x460e1a14834,18,38),(0x4579c4799ae,18,42),(0x3ceefe1f8e,18,44),(0x3db434a2c2,18,46),(0x20a7359bd3c,20,35),(0x6ec9ba826,22,41),(0x1b98f34fcc0,23,35),(0x1854312daa,23,41),(0x29e6464e664,24,35),(0x1d236baa284,24,38),(0x1962cd1060,24,43),(0x211c11b2cc0,24,47),(0x24104a1a2e2,25,47),(0x103cd9b0b28,28,30),(0xe937325944,28,36),(0xd3aa0f3a9,32,43),(0x2efb7421ac,32,46),(0x1acb0965c54,34,46),(0x19efbf39da,35,46),(0x1479b60c5f89,35,47),(0x1be1125cb16,36,46),(0xbadba07f1c,38,41),(0x2146312f22c,38,47),(0x7957ccbb6f,41,42),(0x7ebeddc29,41,43),(0x130ff08a9,41,44),(0x3b168a8bf2,43,47),(0x148f9688b,44,47),(0x795fc9ad3c,46,47),(0x293bacc1741,6,35),(0x26946286886,9,14),(0x8726e09c79,10,18),(0x1428e6a8dcc,11,27),(0xb83496f8b5a,11,42),(0x56c099d2b,14,23),(0x10aa31c357,14,46),(0x3006d44a7,15,43),(0x61537fc254,16,27),(0xcfb390977c,16,36),(0x3d1f7be470,18,29),(0x3e4bd37082,23,47),(0x447f9c055e,24,24),(0x298c27bba8,24,46),(0x7fc596,28,41),(0x56fda8f3,30,43),(0xdea19f6d,41,46),(0x7206c4eaf,7,14),(0x516cef84,7,28),(0x3287dd6fd,7,43),(0x3b966f8cd1b,10,11),(0x6be58e22d,11,14),(0x6ca2bec8,11,31),(0xa00e9d990,12,34),(0x343f48bd0a2,12,35),(0x707e8ea80c,12,43),(0x5e89f162,13,14),(0x3180abff4,15,46),(0x11f42c794,16,29),(0x115baadb,16,43),(0x4b5bc23c,18,36),(0x31612854,21,23),(0xd877fc8,23,24),(0x2666fe840,34,47),(0x201b43cc,36,41)]
def sqs : List (SquareTerm 13) := [(0x1ef036c4a,![-17,18,18,-2,-17,-2,-15,23,-2,-17,18,-7,-14]),(0x3a9c4231d8,![1,3,2,10,2,-10,0,0,-10,0,0,0,0]),(0x896ec53616,![2,3,-3,0,-2,0,2,4,0,6,3,-8,0]),(0xf097058e3e0,![0,0,0,0,0,0,1,-1,0,0,0,1,-2]),(0x7b06ca716,![3,5,3,0,-2,-10,3,-1,-10,2,1,3,3]),(0xb777ca650,![22,0,-3,20,-12,-10,-2,14,-10,-2,16,14,-9]),(0x136aa1ef0,![25,43,-48,-30,-8,-10,5,47,-10,43,34,-64,28]),(0x6ea75ea4,![13,3,-62,0,55,-10,23,-37,-10,-19,17,13,-19]),(0x1a4e63e8,![56,15,-246,-20,222,-50,92,-147,-50,-75,68,50,-77]),(0x2b0264a9e2,![2,-4,-1,0,3,0,-2,1,0,2,-4,0,4])]
def scale : ℕ := 1
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t1 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C29.N1

namespace W22Vega13.C29.N2
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2
local instance : NeZero t2.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x48c897571f0,0x1100100111200,[.raw 2 0x17df57f 10 0x126020c020b06012a02]⟩,⟨2,0x44a2019a5f0,0x111001020011,[.raw 2 0x357dff5 40 0x42e012d01c823501d0a1c280e0a0d01e10f012e0a265a2428230219121802170210020f0c0e3715]⟩,⟨2,0x3611c1934c8,0x1111011000211,[.raw 2 0x1575ff5 28 0x1290a21051e051b051a05170a160a11050f3e0e050d019b17012602]⟩,⟨2,0x549a6cbafac,0x100100111200,[.raw 2 0x37df57f 10 0x126020b04012a020c04]⟩,⟨11700,0xb6905ad60,0x1176501430021,[.raw 15 0x1aba87b90f712f3486e87b90d6a4372f0a90dd0f72c16435a 51 0x4882e04fd2d03fb2901821d01821909920d039baa0c02a6c409051129d22f04882b5bb4242dda2320a61e09ac102dda03050f,.raw 15 0x3e2c7b550af9f163e2c857cf8b1f166be07c590afa15f3e2c 49 0x1ea1201820b045a8b2e20cd2d18b02c39d82909922102842002c3fe1b0b961802cd901501f1dc1102c3fe0f02840d2d19,.raw 13 0x171c2ab6316e3971cb8e155ae38e39b8e5c71c72556 40 0x7842f26ef2438d2230aad225519551503c713049c125511551003c70e1603c71803c714158c0a06,.raw 13 0x192412536df249924c92092b248db7c926491b6e24a 20 0x2dda2404c91d04c91b04c9120804c91804c91404,.diag 8840,.diag 2500]⟩,⟨6,0x230c34ff858,0x1001100131200,[.raw 3 0x3fc9fc93ff 26 0x326040c060906322f042e012b03902401c8230a0f01820e4b0f,.raw 4 0x68888888e8888 35 0x20c02642f752e382d362c752908fe20141c04f61b04f61a049c18140f049c0d0ed319]⟩,⟨11520,0xd1f5830000,0x1610510403120,[.raw 15 0x1e9b7b98c65e816b197632f71898cbd0144a92c65ef4bdc62 56 0x3f2e04f1140c9e1025fc0c0804efea2f11882e10872d0ae12c2ecc2b3e8e240cb62003c5c21d03d1f81902a4fc1102b1b20e05cce6063c19,.diag 10620,.raw 15 0x4c579d9ae56dcadcecd72b6d8c732dc603925ae56dcadb631 37 0x1fd22f01902e512c2af215050951290cd42614b22306aa2206aa1201a21107cc1004f60b10,.raw 14 0x1e8e8fb5e8eb3e361c7a3a3ed7a3a0697a39e8e7a3a3ed 32 0x23ee2401b41d01b41802931408099224038c1d04c01b038c1802ad1404c0120c,.diag 1530]⟩,⟨2900,0x2846fa36d80,0x1710610543120,[.raw 13 0xec08004002001000800400200100080040036a9000 43 0x2c00c0201b42f04fe2e04fe2d04a72b572931c81e06e61c06e61b06e61a2b86142b861324102b860d1e1b,.diag 1360,.raw 10 0x2febf883bfafe20efebfafebf88320efe 41 0x28f52e13c62d0acf2c19e2292bfe200197be1b2bfe180197be153e98110197be0f2bfe0d5a177f1202,.raw 12 0x24e7125969ba9ba596b9ac62a82712596596b9a 51 0x1c2d262929b42303f4226420641802fc1406f01001b40f640e20e80c05170da42f222c36290ac62605bc2406b41509b012050f,.raw 11 0x44aa248f7796f247b44a2562a8948f51ed12 23 0xbaa24311d691b31180191140a601d281b601801911208,.diag 1160]⟩,⟨27580,0x1bb1d504860,0x6101501432001,[.diag 10320,.raw 16 0x730e730e936b730e730e936b730e730edeca730e936b936b730e 49 0xcf9120202e5c32e01cefa2d5ab92c01dffe2905de92200ab7b21b05de92180ab7b21501aaa8110ab7b20f05de920d5a17,.raw 16 0x8d0f5c9f8d0f778e778e8d0f5c9fc7f7772a9fa78d0f8d0f5c9f 60 0x19ad82f682c0fb1290380c92603f2862403d19e2372882201b9d0120284800e28d00b0a1507b82e0397294fbf2603ae8a2407fb922301c1e0140a0d,.raw 16 0x7ad97a7595645f86cb4295647a757ad95fea7ad9956495647a75 22 0xae31d141b0ae3180ae312086bde240acf1b0ae31406,.diag 15080]⟩,⟨20310,0x1273b7711c8,0x1710610543120,[.raw 15 0x2ddf5de4bbcaccaaef25de5665577959955de4bbcbf245995 60 0x11871002930c0448d42f01c9bd2e01b2ec2d0194cb2b05d4a61e0fdee21d0488da1c0fd6c8190490f417089a1505e2ea1405eb841109f3de0e01961b,.diag 12135,.raw 9 0x16eb716edd6e2ddbadd6eb716cb76e 46 0x8a5b52e02cad52d02bcbe2c05dae02903a281211d8cd31b03a2811a1d8cd3151bfeed111d8cd30f02ca15371202,.raw 15 0x271e957c9c7938f66cf4e3d2afbab0d9508bf49c7938f4abe 51 0x172e03a12d0587d42320ca186df6145cd40e20ca0d01a2f20a0a110bf02f632913ab2647a0242ca1230bf0220ea01201f40e10,.raw 15 0x42ea85d50bab345517c85d50baa175345885d50baa17542ea 23 0x64b22405ea1d05ea180605ea1b05ea1405ea122a8e0908,.diag 10915]⟩,⟨27580,0x146c1d14d50,0x6101501432001,[.diag 10320,.raw 16 0x730e730e936b730e730e936b730e730edeca730e936b936b730e 57 0xcf912020a9f9c2e0a9f9c2d02a0c52c01c7deff2a05aafc211bf0ae206be3941d05aafc1a6be394191bf0ae1801bbd5fa0f1bf0ae0d069619,.raw 16 0x8d0f5c9f8d0f5ea790758d0f5c9fc7f7772a9fa78d0f8d0f5c9f 56 0x19ad82f682c0fb1290380c92603d19e2372882201b9d0120284800e28d00b0a1307b82e0397294fbf2607a0902407fb922301c1e0140a0d,.raw 15 0x3ad974eb5591c36f25baac8e9d5d6c9fea75b35592ab23a75 25 0x31e7240ae31d141b0ae3180ae3120a39f7240acf1b0ae31406,.diag 15080]⟩,⟨202350,0x3f28997a228,0x7610510403120,[.raw 19 0x363696c6d2d8da68e4fb63696c6d34727db1b4cc231611f6d8da73cebd1c9f 54 0x3cf2e01b0be100430ba2e38d02d22f62b01f7ed2a049eca2802dd9c1e04b6a01d04b6a01963921301d9840e0dd28c0c0dd28c090519,.diag 0x2563e,.raw 18 0x12ecaa30092eca4bb2bb2264bb2a8c02ec89ae6706d9592eca4bb2a8c02 58 0x9812e01e72d0cacee231286180285aa1401b4bc0e12860d5a9e0a021174b42f0c952902b08d2605bab82402a3822374b422018bd81255bc0e10,.raw 18 0x275a878a59e296cff3a75a878a59e2969d6a1e2969d6a1e29678a59e296 25 0x7e0ca243aea1d3aea1b3aea18083aea143aea120394a60906,.diag 0x1b936,.diag 0x2835c]⟩]
def pts : List (ProductTerm t2.length) := [(0x1dbcf3fd701e,10,16),(0xbc9e950b98c,10,18),(0xa7e7fa64a16,10,23),(0x10ed422e8ac,10,41),(0x1ed0278d5502,10,47),(0x23b13a915a0,11,29),(0x15ff59c24a5ac,11,36),(0x3985b222896a,11,38),(0x4c1341f57b7,11,46),(0xdb918f08bb8,12,23),(0xca7a55b41f0,12,25),(0x394cac12f09,12,43),(0x2846d7aeadb,12,46),(0x396dd1cc01a0,12,47),(0x3f6f00b7267,14,14),(0xc6ff7b4b208,14,16),(0x82499a03aa9,14,18),(0x3295ce092ba,14,28),(0x84a8c35d30,14,43),(0x6a08f73deb8,15,36),(0x1f95b87dfb,15,43),(0x8ca0753a84,15,46),(0x28569d578c6,16,29),(0xd829e934350,16,36),(0x11be0bb0f452,16,38),(0x3ed4f2a782c,16,42),(0xb3e44d463,16,44),(0x7528ceb7e7,16,46),(0x140405794be,18,29),(0x96b422747df,18,38),(0x1b2f36d7345,18,42),(0x1da710ed0,18,44),(0x77382d033c,18,46),(0x14ff8a92d0,20,25),(0xf2a28fffe4a,20,35),(0x11b3a069994,20,47),(0x847b45669dc,23,34),(0x50062ecd364,24,35),(0xc31161707,24,43),(0x2aef142560,24,46),(0x1cc3bc7abe2,28,36),(0xe33819c2a6,29,30),(0x27b3b980cc,29,32),(0x45ed51ebc4,29,46),(0xb35acfda6e6,29,47),(0x3128e5882e0,32,36),(0x281aa40ed76,34,46),(0xe40745afbf,36,46),(0x560922a056,38,41),(0xcbcfd7acd,41,43),(0x24f1c891c,41,46),(0x2a8254ef1e,6,12),(0xb79693cbc,7,43),(0x3432d18362,10,36),(0x47b43335,10,43),(0x3b7285b3e0b,11,14),(0x3534138594,12,38),(0x32318f408a,14,20),(0x7715980424,18,24),(0x21ad34bc34,24,25),(0x1e457fbcbf,7,14),(0x37cd6f76bf,8,46),(0x98d2ba18da,9,14),(0x3f94997e,11,44),(0x9a2113f3b0,12,18),(0x19748e17e,12,24),(0x2b1e9bb2dc9,12,40),(0x2217387b3,12,41),(0x2558a78f6,12,44),(0x13a2b6ce4,12,45),(0x1775546a,13,20),(0x36105b8c7,14,23),(0x1088edeca,14,24),(0xd8d05970,14,27),(0x634afc9ba0,14,34),(0x6ff7dad74,14,46),(0x4698ff07e,15,47),(0x13c561baee,16,47),(0xaaf63680c,18,36),(0x2989f4152,20,23),(0xf359637c,22,41),(0x92ec0cda,24,47),(0xb070a558,27,46)]
def sqs : List (SquareTerm 13) := [(0x1cc81d67,![11,84,16,40,74,-210,11,-58,-210,-81,122,215,-256]),(0x56d4264,![255,-182,-163,-140,95,10,255,-131,10,246,-171,154,-59]),(0xcd60f8b,![186,-46,-56,-70,130,-230,186,-109,-230,189,-94,256,-170]),(0x621be5650a,![2,8,7,-10,-16,0,2,9,0,4,7,1,0]),(0x6877130d,![49,217,15,-60,-113,-180,49,-58,-180,-54,256,180,-135]),(0x6c039a90fb,![3,1,0,0,-4,0,3,3,0,0,3,-2,-3]),(0x11de5ccde,![44,25,2,50,-58,-20,44,40,-20,-4,49,-31,-46]),(0x4031401c,![181,115,-91,-180,-16,-190,181,-97,-190,151,120,180,256]),(0x369541e8,![145,-60,73,90,-113,-60,145,156,-60,-96,43,36,-256]),(0x3416a2635,![19,-71,-15,0,40,30,19,-25,30,7,-64,25,-25]),(0x28ec3f24,![159,39,-37,-130,14,-180,159,-84,-180,256,-5,175,61]),(0xfddd8d0,![258,-28,5,80,-225,-20,258,72,-20,-174,178,78,-112]),(0x7508041,![147,-166,-69,70,-99,200,147,10,200,172,-168,-161,256]),(0x101cc6f8,![55,-224,-119,80,244,40,55,-150,40,-161,-135,138,-107])]
def scale : ℕ := 1
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t2 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C29.N2

namespace W22Vega13.C29
open FlatCases
theorem solve1 : AffineWireTree.Solves t1 goal := N1.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := N2.conclusion
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C29

namespace W22Vega13.C30
open QuadraticCertificate FlatCases
def t0 := roots 30 true
end W22Vega13.C30

namespace W22Vega13.C30.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 3 → CachedRows.Data := ![⟨2,0x2212b91d40,0x1101001010021,[.raw 2 0x177ddfd 10 0x129020c020b06012702]⟩,⟨2,0x2fde7d0c40,0x1111011000211,[.raw 2 0x1575ff5 27 0x121041f031b011a0416031502130511030f120e060d3c17012602]⟩,⟨2,0x4014ef8fe0,0x1110110101120,[.raw 2 0x15d775f 27 0x321011e011a02170215031401130e10020f010d140b2817012902]⟩]
def pts : List (ProductTerm t0.length) := [(0x14a58c97f40,7,22),(0x115843d640,7,43),(0x1a8d40cd40,10,23),(0x74b5934d40,11,29),(0x136e1841700,11,32),(0x5f275d8b180,11,36),(0x1ba0375da00,11,41),(0x1c0a746640,11,43),(0x30c18cf40,11,44),(0x2019df46b40,12,24),(0x31e9d0913c0,12,35),(0x3f767c12c0,12,43),(0x53e6034a0,12,44),(0x47a6a88e80,13,14),(0x19c2e9ca60,13,41),(0x7d8463400,13,46),(0x1882263a00,14,18),(0x2fcc28e8c0,14,23),(0xf1c82a5c0,14,28),(0xfb22878ca0,14,41),(0x2e53607d00,16,16),(0x1a5beabf80,16,23),(0x2920b62580,16,28),(0x29284eec0,16,39),(0xebf53f35e,16,46),(0xdcf1d4c0,17,46),(0x22b087ac80,20,23),(0x6aff39c0,20,42),(0x1541bf9f40,23,23),(0x5e81ea9400,23,35),(0xaa1b3140,28,28),(0x25cd910800,28,31),(0x3d4293d80,30,42),(0x62041fc0,42,43),(0xa671a1cbc0,7,10),(0xf0354940,3,42),(0x467c703880,7,15),(0x204206b00,7,16),(0x191a8d6340,7,32),(0x12fa3d86ac0,7,35),(0x110dd212c0,9,42),(0x928f4a5ac0,10,27),(0x1313e3c1c00,10,31),(0x32882b2e00,11,28),(0x1e99fb0600,11,31),(0x230ba0fa36,11,46),(0x60f3f2400,12,22),(0x2777d527640,12,34),(0x22c40d480,14,42),(0xea7edd5e0,15,41),(0x60bd0bb80,16,42),(0x39c22d540,18,23),(0x16460bbb00,18,28),(0x2f9b9220,18,42),(0x31d095b80,20,28),(0x29c7e9e9e,21,46),(0x4eeb55840,23,28),(0x1623699e0,23,42),(0x42b20b6fe,23,46),(0x29c7e9e9e,29,46),(0x11861232b,37,46),(0x4e244540,42,42),(0xf97c8180,42,46),(0xae118fd,43,46),(0xe21070,45,46),(0xe7c87a40,46,46)]
def sqs : List (SquareTerm 13) := [(0x81f2a28b80,![0,1,0,0,-1,0,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C30.N0

namespace W22Vega13.C30
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C30

namespace W22Vega13.C31
open QuadraticCertificate FlatCases
def t0 := roots 31 true
end W22Vega13.C31

namespace W22Vega13.C31.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 7 → CachedRows.Data := ![⟨2,0xbd8e9f1a8b23,0x1100100111200,[.raw 2 0x17df57f 10 0x126020c020b06012a02]⟩,⟨2,0xa6c2e0a979b,0x1101001010021,[.raw 2 0x177ddfd 10 0x129020c020b06012702]⟩,⟨2,0x125d9785d7d7f,0x1110110101120,[.raw 2 0x15d775f 21 0x527021f0216021302110810020f020d1911012902]⟩,⟨2,0xf8ca26e70da8,0x1111011000211,[.raw 2 0x1575ff5 23 0x5280121011e011a01140113020f0c0e010d1913012602]⟩,⟨2,0x5322acdcd837,0x1111001020011,[.raw 2 0x157dff5 29 0x92e012d03c2230a2001be1d0a160a126e0d07b60c03f4130126020704]⟩,⟨40,0x10ffdfb7907c0,0x8701601514032,[.raw 7 0x38711dc3d8ee1ebd7b1e3e0 37 0x312010e04052e052c052b2d2a01dc2401dc22141c061b141706152e0e01960a019607121b,.raw 3 0x6d8ec71db1 30 0xd2f0d2d0d2b01a529242101a61e241a01a61401a61301a60d4215011002,.diag 20,.raw 5 0xb86aabac3e65d750 30 0xa240a23052201200119011802120e0a230522011e011d011b011501140e,.raw 6 0x265e14ba99799c9a6857 16 0x21d021b011802120814240118021406,.diag 35,.diag 25]⟩,⟨2,0x2c70f3435c84,0x1110110121100,[.raw 2 0x15d775f 31 0x321021e011c021b031a0117021502140113021201111b0f030d3c1b012902]⟩]
def pts : List (ProductTerm t0.length) := [(0x37a52e8bc6e94,3,14),(0x1fb6d35b6c8298,7,10),(0x8d5b593be8116,7,12),(0x50e756f71820,7,16),(0x117b201284a6c,7,23),(0x12c324e19f0e3a,7,34),(0x52cbec88e9eb,7,46),(0xdbbf9279cb0a,9,29),(0x1ddefb478377c,10,16),(0xe3c833fc7b48,10,18),(0x2770b957ec2fe,10,23),(0x12506c09e3bc0,11,28),(0x4be107117f5f4,11,29),(0x36547b003a6a0a,11,36),(0x8e455094dcce0,11,38),(0xdf3baaf5e9497,11,41),(0xc26d6d9c9201,11,46),(0x470ea21f8847,11,47),(0x4cf52e05a891a,12,23),(0x3a967a31ea57a,12,24),(0x3076f4977bb460,12,34),(0x19c8f5fd6a394a,12,41),(0x6f7a146ff29f,12,43),(0x7e19049e88d3,12,46),(0x516f1e55bdea,12,47),(0x145b37cc3c11,13,43),(0x10491b356396,13,46),(0x215dbaa3ffa,13,47),(0x18132efa315de,14,14),(0xa53fa9b26234,14,23),(0xf737c9df68a,14,28),(0x38bd770a32ec,14,30),(0x602bc986d986,14,41),(0xebbed549a68,14,43),(0x51bc332b2456,15,16),(0xa34cf496c3f2,15,36),(0x18bd6940f982,15,46),(0x13b38a026302,15,47),(0x13ed2e01687b,16,16),(0x910cdc9b48ce,16,28),(0x198bc9be2f5d0,16,34),(0x23ffd3d1453a8,16,35),(0x5e04478289608,16,36),(0x24efbfbc3440,16,46),(0x1c71ca08df358,18,35),(0xdd2abd3b209,18,46),(0x3e4a30594f6,18,47),(0x66584cb60746,20,30),(0x57bc08f9c66e,23,23),(0x1c501075329b4,23,34),(0x1146ed5e44810,23,35),(0x3587c65b6dd6,24,24),(0x61c711c1dede,24,25),(0x71038cfbe004,24,34),(0x2f60f0397ec66,24,35),(0x21a4f711e215c,24,36),(0x8bc28770d49e,27,28),(0xc2183e7096d,28,28),(0xe82b56a016de,28,31),(0x7c407f4a51be,29,32),(0x2e2b36ce98e0a,32,36),(0xd666f9e49184,7,18),(0x10d358833e4d,11,43),(0x31266c8850f2c,12,35),(0x7f04a91be4d7,13,13),(0x855ed8deabe,13,23),(0x38729de30718,13,34),(0x1c394ef1838c,14,35),(0x180291560864,15,18),(0x18cc35233f06,16,30)]
def sqs : List (SquareTerm 13) := [(0x26205e93f4690,![0,0,0,0,0,0,0,0,0,1,0,0,-1]),(0x20c6eaf85f0a3,![0,0,0,0,0,0,0,1,0,-1,0,0,0]),(0x2c71a7897e558,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0xd532d910e7cb,![1,-1,-2,-1,3,-1,1,-2,-1,-2,2,4,-3])]
def scale : ℕ := 20
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C31.N0

namespace W22Vega13.C31
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C31

namespace W22Vega13.DispatchAll
theorem solve (c : Fin 32) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits c.val) w) : SparseHalf w := by
  fin_cases c
  · exact CanonicalCaseTable.transfer 0 false C00.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 1 true C01.solve0 w hw hc
  · exact CrownDispatch.eight 0 w hw hc
  · exact CrownDispatch.eight 1 w hw hc
  · exact CanonicalCaseTable.transfer 4 true C04.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 5 true C05.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 6 true C06.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 7 true C07.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 8 true C08.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 9 true C09.solve0 w hw hc
  · exact CrownDispatch.eight 2 w hw hc
  · exact CanonicalCaseTable.transfer 11 true C11.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 12 true C12.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 13 true C13.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 14 true C14.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 15 true C15.solve0 w hw hc
  · exact CrownDispatch.eight 3 w hw hc
  · exact CrownDispatch.eight 4 w hw hc
  · exact CrownDispatch.eight 5 w hw hc
  · exact CrownDispatch.eight 6 w hw hc
  · exact CanonicalCaseTable.transfer 20 true C20.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 21 true C21.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 22 true C22.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 23 true C23.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 24 true C24.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 25 true C25.solve0 w hw hc
  · exact CrownDispatch.eight 7 w hw hc
  · exact CanonicalCaseTable.transfer 27 true C27.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 28 true C28.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 29 true C29.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 30 true C30.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 31 true C31.solve0 w hw hc
end W22Vega13.DispatchAll

namespace W22Vega13.FinalRouter
open scoped BigOperators
open CanonicalCaseTable FiveBitIndex

theorem main :
    OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1_H1_R1.H2 := by
  intro w hn hm hp h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  have hw : Admissible w := ⟨hn, hm, hp, h10, h30, h43, hP, hQ', hI⟩
  have hs : SparseHalf w := by
    apply chosen_case w hw
    intro hc
    apply DispatchAll.solve (code (chosen w)) w hw
    have he : OuterForms.bits (code (chosen w)).val = chosen w :=
      funext (reconstruct (chosen w))
    rw [he]
    exact hc
  obtain ⟨s, hs0, hsm, hcost⟩ := hs
  refine ⟨s, hs0, hsm, ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W22Vega13.FinalRouter

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1_H1_R1.H2 :=
  W22Vega13.FinalRouter.main

