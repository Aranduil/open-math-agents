import OMAStatements.S_mo_370769
import Mathlib

noncomputable section

namespace MixedCounter

open scoped ENNReal
open OMA.S_mo_370769

instance fourGe : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev X := SumSpace 2 4
abbrev H := lp (fun _ : ℕ => ℝ) 2
abbrev Signs (k : ℕ) := Fin k → Bool

def signed {E : Type} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (x : Fin k → E) (s : Signs k) : E :=
  ∑ i, (if s i then (1 : ℝ) else -1) • x i

def avg {k : ℕ} (g : Signs k → ℝ) : ℝ :=
  (∑ s, g s) / (Fintype.card (Signs k) : ℝ)

def energy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (x : Fin k → E) : ℝ := avg (fun s => ‖signed x s‖ ^ 2)

def test2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k (x : Fin k → E), (∑ i, ‖x i‖ ^ 2) ≤ C * energy x

def test3 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℕ, ∀ x : Fin (16 ^ h) → E,
    (∑ i, ‖x i‖ ^ 2) ≤ C * 3 ^ h * energy x

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def times (N : ℕ) := 2 ^ (N + 1)
def dim (N : ℕ) := times N * 2 ^ times N
abbrev Level (N : ℕ) := Option (Fin (N + 1))
abbrev Time (N : ℕ) := Fin (times N)
abbrev Coord (N : ℕ) := Fin (dim N)
def len {N : ℕ} : Level N → ℕ
  | none => 1
  | some l => 2 ^ l.val
def width {N : ℕ} (t : Time N) := 2 ^ t.val
abbrev Point (N : ℕ) := Coord N → ℝ
abbrev Grid (N : ℕ) := Level N → Time N → Point N
abbrev Signal (N : ℕ) := Time N → Point N
abbrev Atom (N : ℕ) (l : Level N) (t : Time N) :=
  Coord N → Bool × Fin (width t) × Fin (len l)
abbrev Row (N : ℕ) := Σ l : Level N, Σ t : Time N, Atom N l t
abbrev Block (N : ℕ) :=
  PiLp 2 (fun r : Row N => PiLp 4 (fun _ : Fin (len r.1) => ℝ))
abbrev Big := lp Block 2

def eu {N : ℕ} (x : Point N) : ℝ := ∑ j, x j ^ 2

def topRow {N : ℕ} (m : ℕ) (x : Point N) : ℝ :=
  sSup {a : ℝ | ∃ S : Finset (Coord N), S.card ≤ m ∧ a = ∑ j ∈ S, x j ^ 2}

def topSum {N : ℕ} (x : Grid N) : ℝ :=
  ∑ l, ∑ t, topRow (width t) (x l t)

def baseSum {N : ℕ} (x : Grid N) : ℝ :=
  ∑ l, ∑ t, eu (x l t) / Real.sqrt (len l : ℝ)

def nextVal {N : ℕ} (x : Signal N) (t : Time N) : Point N :=
  if h : t.val + 1 < times N then x ⟨t.val + 1, h⟩ else 0

def diffSum {N : ℕ} (x : Grid N) : ℝ :=
  ∑ l, ∑ t, eu (x l t - nextVal (x l) t)

def size {N : ℕ} (x : Grid N) := topSum x + baseSum x
def smooth {N : ℕ} (x : Grid N) := size x + diffSum x

def fourth {N : ℕ} (x : Grid N) : ℝ :=
  ∑ l, ∑ t, (Real.sqrt ((width t : ℝ) * ∑ j, x l t j ^ 4) +
    2 * (eu (x l t) / Real.sqrt (len l : ℝ)))

structure Rows (N : ℕ) where
  J : Grid N →ₗ[ℝ] Block N
  B : Block N →ₗ[ℝ] Grid N
  inverse : ∀ x, B (J x) = x
  lower : ∀ z, size (B z) ≤ 5 * ‖z‖ ^ 2
  upper : ∀ x, ‖J x‖ ^ 2 ≤ fourth x
  sparse : ∀ x, (∀ l t, ∃ i, ∀ j, j ≠ i → x l t j = 0) →
    ‖J x‖ ^ 2 = ∑ l, ∑ t, eu (x l t)
  regular : ∀ x, ‖J x‖ ^ 2 ≤ 1000 * smooth x

structure Filters (N : ℕ) where
  A : Signal N →ₗ[ℝ] Grid N
  R : Grid N →ₗ[ℝ] Signal N
  inverse : ∀ x, R (A x) = x
  estimate : ∀ x, smooth (A (R x)) ≤ 1000000000 * size x
  wave : Coord N → Signal N
  sparse : ∀ i l t j, j ≠ i → A (wave i) l t j = 0
  large : ∀ i, (times N : ℝ) ≤ 6 * ∑ l, ∑ t, eu (A (wave i) l t)
  small : ∀ s : Signs (dim N), fourth (A (signed wave s)) ≤
    50 * (dim N : ℝ) * Real.sqrt (times N : ℝ)

def project {N : ℕ} (r : Rows N) (f : Filters N) : Block N →ₗ[ℝ] Block N :=
  r.J.comp (f.A.comp (f.R.comp r.B))

def family (P : ∀ N, Block N →ₗ[ℝ] Block N) : Prop :=
  ∀ N, (∀ z, P N (P N z) = P N z) ∧
    (∀ z, ‖P N z‖ ^ 2 ≤ 5000000000000 * ‖z‖ ^ 2) ∧
    (∀ h : ℕ, ∀ x : Fin (16 ^ h) → Block N, (∀ i, P N (x i) = x i) →
      (∑ i, ‖x i‖ ^ 2) ≤ 10000000000000000000000000 * 3 ^ h * energy x) ∧
    ∃ x : Coord N → Block N, (∀ i, P N (x i) = x i) ∧
      ((dim N : ℝ) * times N ≤ 6 * ∑ i, ‖x i‖ ^ 2) ∧
      energy x ≤ 50 * (dim N : ℝ) * Real.sqrt (times N : ℝ)

variable {k : ℕ}

theorem avg_sum {ι : Type} (u : Finset ι) (g : ι → Signs k → ℝ) :
    avg (fun s => ∑ i ∈ u, g i s) = ∑ i ∈ u, avg (g i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

theorem avg_const (a : ℝ) : avg (fun _ : Signs k => a) = a := by
  have h : (Fintype.card (Signs k) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem avg_mono {g g' : Signs k → ℝ} (h : ∀ s, g s ≤ g' s) : avg g ≤ avg g' :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => h s) (by positivity)

theorem avg_add (g g' : Signs k → ℝ) :
    avg (fun s => g s + g' s) = avg g + avg g' := by
  unfold avg
  rw [Finset.sum_add_distrib]
  ring

theorem avg_scale (c : ℝ) (g : Signs k → ℝ) :
    avg (fun s => c * g s) = c * avg g := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

theorem avg_div (g : Signs k → ℝ) (c : ℝ) :
    avg (fun s => g s / c) = avg g / c := by
  unfold avg
  rw [← Finset.sum_div]
  ring

theorem sign_cross (i j : Fin k) (h : j ≠ i) (a b : ℝ) :
    avg (fun s : Signs k => ((if s i then (1 : ℝ) else -1) * a) *
      ((if s j then (1 : ℝ) else -1) * b)) = 0 := by
  let e : Signs k ≃ Signs k :=
    { toFun := fun s l => if l = i then !(s l) else s l
      invFun := fun s l => if l = i then !(s l) else s l
      left_inv := by intro s; funext l; by_cases hl : l = i <;> simp [hl]
      right_inv := by intro s; funext l; by_cases hl : l = i <;> simp [hl] }
  let g := fun s : Signs k => ((if s i then (1 : ℝ) else -1) * a) *
      ((if s j then (1 : ℝ) else -1) * b)
  have he : ∀ s, g (e s) = -g s := by
    intro s
    cases hi : s i <;> cases hj : s j <;> simp [g, e, h, hi, hj]
  have hs := Equiv.sum_comp e g
  simp only [he, Finset.sum_neg_distrib] at hs
  have hz : ∑ s, g s = 0 := by linarith
  change avg g = 0
  simp [avg, hz]

theorem signed_sq (x : Fin k → ℝ) :
    avg (fun s => (signed x s) ^ 2) = ∑ i, x i ^ 2 := by
  simp only [signed, smul_eq_mul, sq, Finset.sum_mul_sum]
  rw [avg_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [avg_sum, Finset.sum_eq_single i]
  · have hd : (fun s : Signs k => ((if s i then (1 : ℝ) else -1) * x i) *
        ((if s i then (1 : ℝ) else -1) * x i)) = fun _ => x i * x i := by
      funext s
      cases s i <;> simp
    rw [hd, avg_const]
  · exact fun j _ h => sign_cross i j h (x i) (x j)
  · simp

variable {N : ℕ}

theorem top_max (m : ℕ) (x : Point N) :
    ∃ S : Finset (Coord N), S.card ≤ m ∧
      ∀ U : Finset (Coord N), U.card ≤ m → (∑ j ∈ U, x j ^ 2) ≤ ∑ j ∈ S, x j ^ 2 := by
  let u := Finset.univ.filter (fun S : Finset (Coord N) => S.card ≤ m)
  have hu : u.Nonempty := ⟨∅, by simp [u]⟩
  obtain ⟨S, hS, h⟩ := Finset.exists_max_image u (fun S => ∑ j ∈ S, x j ^ 2) hu
  exact ⟨S, (Finset.mem_filter.mp hS).2, fun U hU =>
    h U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)⟩

theorem le_topRow {m : ℕ} (x : Point N) {S : Finset (Coord N)} (h : S.card ≤ m) :
    (∑ j ∈ S, x j ^ 2) ≤ topRow m x := by
  obtain ⟨U, _, hu⟩ := top_max m x
  apply le_csSup _ (show (∑ j ∈ S, x j ^ 2) ∈
    {a : ℝ | ∃ T : Finset (Coord N), T.card ≤ m ∧ a = ∑ j ∈ T, x j ^ 2} from ⟨S, h, rfl⟩)
  refine ⟨∑ j ∈ U, x j ^ 2, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact hu T hT

theorem top_chosen (m : ℕ) (x : Point N) :
    ∃ S : Finset (Coord N), S.card ≤ m ∧ topRow m x = ∑ j ∈ S, x j ^ 2 := by
  obtain ⟨S, hS, hs⟩ := top_max m x
  refine ⟨S, hS, le_antisymm ?_ (le_topRow x hS)⟩
  apply csSup_le
  · exact ⟨_, S, hS, rfl⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact hs T hT

theorem top_nn (m : ℕ) (x : Point N) : 0 ≤ topRow m x := by
  obtain ⟨S, _, hs⟩ := top_chosen m x
  rw [hs]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem top_zero (m : ℕ) : topRow m (0 : Point N) = 0 := by
  obtain ⟨S, _, hs⟩ := top_chosen m (0 : Point N)
  simp [hs]

theorem signed_restrict (x : Fin k → Point N) (U : Finset (Coord N)) :
    (∑ i, ∑ j ∈ U, x i j ^ 2) = avg (fun s => ∑ j ∈ U, signed x s j ^ 2) := by
  rw [Finset.sum_comm, avg_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [signed, Finset.sum_apply, Pi.smul_apply] using
    (signed_sq (fun i => x i j)).symm

theorem top_union (m : ℕ) (x : Fin k → Point N) :
    (∑ i, topRow m (x i)) ≤ avg (fun s => topRow (k * m) (signed x s)) := by
  choose S hS hs using fun i => top_chosen m (x i)
  let U := Finset.univ.biUnion S
  have hu : U.card ≤ k * m := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ S m (fun i _ => hS i)
  calc
    _ ≤ ∑ i, ∑ j ∈ U, x i j ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hs i]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun j hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
      · exact fun _ _ _ => sq_nonneg _
    _ = _ := signed_restrict x U
    _ ≤ _ := avg_mono fun s => le_topRow (signed x s) hu

theorem top_step (m : ℕ) (x y : Point N) :
    topRow m x ≤ 5 / 4 * topRow m y + 5 * eu (x - y) := by
  obtain ⟨S, hS, hs⟩ := top_chosen m x
  rw [hs]
  have he : (∑ j ∈ S, (x - y) j ^ 2) ≤ eu (x - y) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ∑ j ∈ S, (5 / 4 * y j ^ 2 + 5 * (x - y) j ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      change x j ^ 2 ≤ 5 / 4 * y j ^ 2 + 5 * (x j - y j) ^ 2
      nlinarith only [sq_nonneg (5 * y j - 4 * x j)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [he, le_topRow y hS]

theorem sum_shift {n : ℕ} (g : Fin n → ℝ) (hg : ∀ t, 0 ≤ g t) :
    (∑ t : Fin n, if h : t.val + 1 < n then g ⟨t.val + 1, h⟩ else 0) ≤ ∑ t, g t := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ g]
    simp only [Fin.val_last, Fin.val_castSucc]
    have hz : ¬ n + 1 < n + 1 := by omega
    rw [dif_neg hz, add_zero]
    refine le_trans ?_ (le_add_of_nonneg_left (hg 0))
    refine Finset.sum_le_sum fun t _ => ?_
    rw [dif_pos (show t.val + 1 < n + 1 by omega)]
    exact le_rfl

def widen (j : ℕ) (x : Grid N) : ℝ :=
  ∑ l, ∑ t, topRow (2 ^ j * width t) (x l t)

theorem width_shift (j : ℕ) (x : Signal N) :
    (∑ t, topRow (2 ^ (j + 1) * width t) (nextVal x t)) ≤
      ∑ t, topRow (2 ^ j * width t) (x t) := by
  refine le_trans ?_ (sum_shift (fun t => topRow (2 ^ j * width t) (x t))
    (fun t => top_nn _ _))
  refine Finset.sum_le_sum fun t _ => ?_
  unfold nextVal
  split
  · have hw : 2 ^ (j + 1) * width t = 2 ^ j * 2 ^ (t.val + 1) := by
      unfold width
      rw [pow_succ, pow_succ]
      ring
    rw [hw]
    exact le_rfl
  · rw [top_zero]

theorem widen_step (j : ℕ) (x : Grid N) :
    widen (j + 1) x ≤ 5 / 4 * widen j x + 5 * diffSum x := by
  unfold widen diffSum
  rw [Finset.mul_sum, Finset.mul_sum _ _ (5 : ℝ), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  calc
    _ ≤ ∑ t, (5 / 4 * topRow (2 ^ (j + 1) * width t) (nextVal (x l) t) +
        5 * eu (x l t - nextVal (x l) t)) :=
      Finset.sum_le_sum fun t _ => top_step _ _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [width_shift j (x l)]

theorem eu_nn (v : Point N) : 0 ≤ eu v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem widen_nn (j : ℕ) (x : Grid N) : 0 ≤ widen j x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => top_nn _ _

theorem base_nn (x : Grid N) : 0 ≤ baseSum x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (eu_nn _) (Real.sqrt_nonneg _)

theorem diff_nn (x : Grid N) : 0 ≤ diffSum x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => eu_nn _

theorem widen_bound (h : ℕ) (x : Grid N) :
    widen (4 * h) x + baseSum x + 20 * diffSum x ≤ 1000 * 3 ^ h * smooth x := by
  induction h with
  | zero =>
    have hw : widen 0 x = topSum x := by simp [widen, topSum]
    unfold smooth size
    norm_num
    linarith only [hw, widen_nn 0 x, base_nn x, diff_nn x]
  | succ h ih =>
    rw [show 4 * (h + 1) = 4 * h + 3 + 1 by omega, pow_succ]
    linarith only [ih, widen_nn (4 * h) x, base_nn x, diff_nn x,
      widen_step (4 * h) x, widen_step (4 * h + 1) x,
      widen_step (4 * h + 2) x, widen_step (4 * h + 3) x]

theorem signed_grid (x : Fin k → Grid N) (s : Signs k) (l : Level N) (t : Time N) :
    signed x s l t = signed (fun i => x i l t) s := by
  simp only [signed, Finset.sum_apply, Pi.smul_apply]

theorem family_top (x : Fin k → Grid N) (j : ℕ) (hk : k = 2 ^ j) :
    (∑ i, topSum (x i)) ≤ avg (fun s => widen j (signed x s)) := by
  unfold topSum widen
  rw [Finset.sum_comm, avg_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Finset.sum_comm, avg_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [signed_grid, ← hk]
  exact top_union (width t) (fun i => x i l t)

theorem family_base (x : Fin k → Grid N) :
    (∑ i, baseSum (x i)) = avg (fun s => baseSum (signed x s)) := by
  unfold baseSum
  rw [Finset.sum_comm, avg_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm, avg_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_div, avg_div]
  simp only [signed_grid]
  rw [show (∑ i, eu (x i l t)) = avg (fun s => eu (signed (fun i => x i l t) s))
    from signed_restrict (fun i => x i l t) Finset.univ]

theorem gridFamily {N h : ℕ} (x : Fin (16 ^ h) → Grid N) :
    (∑ i, size (x i)) ≤ 1000 * 3 ^ h * avg (fun s => smooth (signed x s)) := by
  have hk : (16 : ℕ) ^ h = 2 ^ (4 * h) := by rw [pow_mul]; rfl
  simp only [size, Finset.sum_add_distrib, family_base]
  refine le_trans (add_le_add (family_top x (4 * h) hk) le_rfl) ?_
  rw [← avg_add, ← avg_scale]
  refine avg_mono fun s => ?_
  linarith only [widen_bound h (signed x s), diff_nn (signed x s)]

theorem projectId (r : Rows N) (f : Filters N) (z : Block N) :
    project r f (project r f z) = project r f z := by
  change r.J (f.A (f.R (r.B (r.J (f.A (f.R (r.B z))))))) = _
  rw [r.inverse, f.inverse]
  rfl

theorem projectBound (r : Rows N) (f : Filters N) (z : Block N) :
    ‖project r f z‖ ^ 2 ≤ 5000000000000 * ‖z‖ ^ 2 := by
  change ‖r.J (f.A (f.R (r.B z)))‖ ^ 2 ≤ _
  linarith only [r.regular (f.A (f.R (r.B z))), f.estimate (r.B z), r.lower z]

theorem signed_map {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] (f : U →ₗ[ℝ] V) {k : ℕ} (x : Fin k → U) (s : Signs k) :
    signed (fun i => f (x i)) s = f (signed x s) := by
  simp only [signed, map_sum, map_smul]

theorem projectSmooth (r : Rows N) (f : Filters N) (x : Block N)
    (hx : project r f x = x) : smooth (r.B x) ≤ 5000000000 * ‖x‖ ^ 2 := by
  have h : r.B x = f.A (f.R (r.B x)) := by
    calc
      r.B x = r.B (project r f x) := by rw [hx]
      _ = _ := r.inverse _
  rw [h]
  linarith only [f.estimate (r.B x), r.lower x]

theorem projectSize (r : Rows N) (f : Filters N) (x : Block N)
    (hx : project r f x = x) : ‖x‖ ^ 2 ≤ 1000000000000 * size (r.B x) := by
  have h : ‖x‖ ^ 2 = ‖r.J (f.A (f.R (r.B x)))‖ ^ 2 := by
    change _ = ‖project r f x‖ ^ 2
    rw [hx]
  rw [h]
  linarith only [r.regular (f.A (f.R (r.B x))), f.estimate (r.B x)]

theorem blockThree (r : Rows N) (f : Filters N) {h : ℕ} (x : Fin (16 ^ h) → Block N)
    (hx : ∀ i, project r f (x i) = x i) :
    (∑ i, ‖x i‖ ^ 2) ≤ 10000000000000000000000000 * 3 ^ h * energy x := by
  have hf : ∀ s, project r f (signed x s) = signed x s := by
    intro s
    rw [← signed_map]
    simp only [hx]
  have hm : avg (fun s => smooth (signed (fun i => r.B (x i)) s)) ≤
      10000000000 * energy x := by
    unfold energy
    rw [← avg_scale]
    refine avg_mono fun s => ?_
    rw [signed_map]
    linarith only [projectSmooth r f _ (hf s), sq_nonneg ‖signed x s‖]
  calc
    _ ≤ ∑ i, 1000000000000 * size (r.B (x i)) :=
      Finset.sum_le_sum fun i _ => projectSize r f _ (hx i)
    _ = 1000000000000 * ∑ i, size (r.B (x i)) := by rw [Finset.mul_sum]
    _ ≤ 1000000000000 * (1000 * 3 ^ h * (10000000000 * energy x)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact le_trans (gridFamily (fun i => r.B (x i)))
        (mul_le_mul_of_nonneg_left hm (by positivity))
    _ = _ := by ring

theorem blockBad (r : Rows N) (f : Filters N) :
    ∃ x : Coord N → Block N, (∀ i, project r f (x i) = x i) ∧
      ((dim N : ℝ) * times N ≤ 6 * ∑ i, ‖x i‖ ^ 2) ∧
      energy x ≤ 50 * (dim N : ℝ) * Real.sqrt (times N : ℝ) := by
  refine ⟨fun i => r.J (f.A (f.wave i)), ?_, ?_, ?_⟩
  · intro i
    change r.J (f.A (f.R (r.B (r.J (f.A (f.wave i)))))) = _
    rw [r.inverse, f.inverse]
  · have h : ∀ i, (times N : ℝ) ≤ 6 * ‖r.J (f.A (f.wave i))‖ ^ 2 := by
      intro i
      rw [r.sparse _ (fun l t => ⟨i, f.sparse i l t⟩)]
      exact f.large i
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)
  · unfold energy
    refine le_trans ?_ (avg_const (k := dim N) _).le
    refine avg_mono fun s => ?_
    rw [signed_map, signed_map]
    exact (r.upper _).trans (f.small s)

theorem clm_sq (T : E →L[ℝ] F) (z : E) : ‖T z‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖z‖ ^ 2 := by
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (T.le_opNorm z)

theorem clm_energy (T : E →L[ℝ] F) {k : ℕ} (x : Fin k → E) :
    energy (fun i => T (x i)) ≤ ‖T‖ ^ 2 * energy x := by
  unfold energy
  rw [← avg_scale]
  refine avg_mono fun s => ?_
  simpa only [signed, map_sum, map_smul] using clm_sq T (signed x s)

def loss (u : E ≃L[ℝ] F) : ℝ :=
  ‖u.symm.toContinuousLinearMap‖ ^ 2 * ‖u.toContinuousLinearMap‖ ^ 2

theorem loss_nn (u : E ≃L[ℝ] F) : 0 ≤ loss u := by
  unfold loss
  positivity

theorem isoTest (u : E ≃L[ℝ] F) {k : ℕ} (x : Fin k → E) (C : ℝ) (hc : 0 ≤ C)
    (h : (∑ i, ‖u (x i)‖ ^ 2) ≤ C * energy (fun i => u (x i))) :
    (∑ i, ‖x i‖ ^ 2) ≤ loss u * C * energy x := by
  let a := u.symm.toContinuousLinearMap
  let b := u.toContinuousLinearMap
  calc
    _ ≤ ∑ i, ‖a‖ ^ 2 * ‖u (x i)‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : a (u (x i)) = x i := u.symm_apply_apply _
      simpa only [hi] using clm_sq a (u (x i))
    _ = ‖a‖ ^ 2 * ∑ i, ‖u (x i)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ‖a‖ ^ 2 * (C * (‖b‖ ^ 2 * energy x)) := by
      exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (clm_energy b x) hc))
        (sq_nonneg _)
    _ = _ := by unfold loss a b; ring

theorem iso2 (u : E ≃L[ℝ] F) (h : test2 F) : test2 E := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨loss u * C, mul_nonneg (loss_nn u) hC,
    fun k x => isoTest u x C hC (h k (fun i => u (x i)))⟩

theorem iso3 (u : E ≃L[ℝ] F) (h : test3 F) : test3 E := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨loss u * C, mul_nonneg (loss_nn u) hC, ?_⟩
  intro j x
  rw [mul_assoc (loss u) C]
  exact isoTest u x _ (by positivity) (h j (fun i => u (x i)))

open scoped InnerProductSpace

theorem innerEnergy {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {k : ℕ} (x : Fin k → U) : energy x = ∑ i, ‖x i‖ ^ 2 := by
  unfold energy
  simp only [← real_inner_self_eq_norm_sq, signed, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [avg_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [avg_sum, Finset.sum_eq_single i]
  · have hd : (fun s : Signs k => (if s i then (1 : ℝ) else -1) *
        ((if s i then (1 : ℝ) else -1) * ⟪x i, x i⟫_ℝ)) =
          fun _ => ⟪x i, x i⟫_ℝ := by
      funext s
      cases s i <;> simp
    rw [hd, avg_const]
  · intro j _ hij
    simpa only [mul_one] using sign_cross i j hij 1 ⟪x j, x i⟫_ℝ
  · simp

theorem innerTest (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] : test2 U := by
  refine ⟨1, by norm_num, ?_⟩
  intro k x
  rw [innerEnergy, one_mul]

theorem finite2 [FiniteDimensional ℝ E] : test2 E :=
  iso2 toEuclidean (innerTest _)

theorem hilbert2 : test2 H := innerTest H

abbrev Row4 (n : ℕ) := PiLp 4 (fun _ : Fin n => ℝ)

def unit4 {n : ℕ} (i : Fin n) : Row4 n := PiLp.single 4 i 1

def insert4 (n : ℕ) : Row4 n →ₗ[ℝ] X :=
  lp.lsingle (E := Row4) 2 n

theorem insert4_norm {n : ℕ} (v : Row4 n) : ‖insert4 n v‖ = ‖v‖ :=
  lp.norm_single (E := Row4) (p := 2) (by norm_num) n v

theorem unit4_signed {n : ℕ} (s : Signs n) (j : Fin n) :
    signed unit4 s j = if s j then (1 : ℝ) else -1 := by
  let T : Row4 n →ₗ[ℝ] ℝ := PiLp.projₗ 4 (fun _ : Fin n => ℝ) j
  change T (signed unit4 s) = _
  unfold signed
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_smul]
    change (if s j then (1 : ℝ) else -1) • unit4 j j = _
    simp [unit4]
  · intro i _ h
    rw [map_smul]
    change (if s i then (1 : ℝ) else -1) • unit4 i j = _
    simp [unit4, h]
  · simp

theorem row4_pow {n : ℕ} (v : Row4 n) :
    ‖v‖ ^ 4 = ∑ j, ‖v j‖ ^ 4 := by
  rw [PiLp.norm_eq_of_nat 4 (by norm_num) v, one_div]
  exact Real.rpow_inv_natCast_pow (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

theorem unit4_energy (h : ℕ) :
    energy (fun i => insert4 (16 ^ h) (unit4 i)) = 4 ^ h := by
  have hs : ∀ s : Signs (16 ^ h),
      ‖signed (fun i => insert4 (16 ^ h) (unit4 i)) s‖ ^ 2 = (4 : ℝ) ^ h := by
    intro s
    rw [signed_map, insert4_norm]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [← pow_mul, show 2 * 2 = (4 : ℕ) by norm_num, row4_pow]
    have he : ∀ j, ‖signed unit4 s j‖ ^ 4 = (1 : ℝ) := by
      intro j
      rw [unit4_signed]
      split <;> norm_num
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← pow_mul, show h * 2 = 2 * h by omega, pow_mul]
    norm_num
  unfold energy
  simp only [hs, avg_const]

theorem ambientNot3 : ¬ test3 X := by
  rintro ⟨C, _, hc⟩
  obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 4 / 3 by norm_num)
  rw [div_pow, lt_div_iff₀ (by positivity)] at hh
  have hm := mul_lt_mul_of_pos_right hh (show (0 : ℝ) < 4 ^ h by positivity)
  rw [← mul_pow, show (4 : ℝ) * 4 = 16 by norm_num] at hm
  have hu : ∀ i : Fin (16 ^ h), ‖insert4 (16 ^ h) (unit4 i)‖ ^ 2 = (1 : ℝ) := by
    intro i
    rw [insert4_norm]
    simp [unit4]
  have ha := hc h (fun i => insert4 (16 ^ h) (unit4 i))
  rw [unit4_energy] at ha
  apply (not_le_of_gt hm)
  simpa [hu] using ha

theorem rangeEnergy {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (p : Submodule ℝ U) {k : ℕ} (x : Fin k → p) :
    energy (fun i => (x i : U)) = energy x := by
  unfold energy
  have he : ∀ s, signed (fun i => (x i : U)) s = p.subtype (signed x s) :=
    fun s => signed_map p.subtype x s
  simp only [he]
  rfl

theorem rangeTwo {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (Q : U →L[ℝ] U) (ht : test2 (LinearMap.range Q.toLinearMap)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k (x : Fin k → U), (∀ i, Q (x i) = x i) →
      (∑ i, ‖x i‖ ^ 2) ≤ C * energy x := by
  obtain ⟨C, hc, h⟩ := ht
  refine ⟨C, hc, ?_⟩
  intro k x hx
  let y : Fin k → LinearMap.range Q.toLinearMap := fun i => ⟨x i, x i, hx i⟩
  have hy := h k y
  rw [← rangeEnergy] at hy
  exact hy

theorem rangeThree {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (Q : U →L[ℝ] U) (hq : Q.comp Q = Q)
    (C : ℝ) (hc : 0 ≤ C) (h : ∀ j : ℕ, ∀ x : Fin (16 ^ j) → U, (∀ i, Q (x i) = x i) →
      (∑ i, ‖x i‖ ^ 2) ≤ C * 3 ^ j * energy x) :
    test3 (LinearMap.range Q.toLinearMap) := by
  refine ⟨C, hc, ?_⟩
  intro j x
  rw [← rangeEnergy]
  refine h j (fun i => (x i : U)) ?_
  intro i
  obtain ⟨v, hv⟩ := (x i).property
  change Q v = (x i : U) at hv
  rw [← hv]
  exact congrArg (fun T : U →L[ℝ] U => T v) hq

theorem diagExists (P : ∀ N, Block N →ₗ[ℝ] Block N) (hp : family P) :
    ∃ Q : Big →L[ℝ] Big, ∀ x n, Q x n = P n (x n) := by
  have h : ∀ (x : Big) n, ‖P n (x n)‖ ≤ ‖((3000000 : ℝ) • x) n‖ := by
    intro x n
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [(hp n).2.1 (x n), sq_nonneg ‖x n‖]
  let T : Big →ₗ[ℝ] Big :=
    { toFun := fun x => ⟨fun n => P n (x n),
        (lp.memℓp ((3000000 : ℝ) • x)).mono' (h x)⟩
      map_add' := by
        intro x y
        exact lp.ext (funext fun n => map_add (P n) (x n) (y n))
      map_smul' := by
        intro c x
        exact lp.ext (funext fun n => map_smul (P n) c (x n)) }
  have ht : ∀ x, ‖T x‖ ≤ 3000000 * ‖x‖ := by
    intro x
    calc
      _ ≤ ‖(3000000 : ℝ) • x‖ := lp.norm_mono (by norm_num) (h x)
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact ⟨T.mkContinuous _ ht, fun _ _ => rfl⟩

theorem bigSq (x : Big) : HasSum (fun n => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (by norm_num) x

theorem bigEnergy {k : ℕ} (x : Fin k → Big) :
    HasSum (fun n => energy (fun i => x i n)) (energy x) := by
  have h : ∀ n s, signed (fun i => x i n) s = signed x s n :=
    fun n s => signed_map (lp.evalₗ Block 2 n) x s
  unfold energy avg
  simp only [h]
  apply HasSum.div_const
  exact hasSum_sum (fun s _ => bigSq (signed x s))

theorem diagThree (P : ∀ N, Block N →ₗ[ℝ] Block N) (hp : family P)
    (Q : Big →L[ℝ] Big) (he : ∀ x n, Q x n = P n (x n)) (hq : Q.comp Q = Q) :
    test3 (LinearMap.range Q.toLinearMap) := by
  refine rangeThree Q hq 10000000000000000000000000 (by norm_num) ?_
  intro j x hx
  have hl : HasSum (fun n => ∑ i, ‖x i n‖ ^ 2) (∑ i, ‖x i‖ ^ 2) :=
    hasSum_sum fun i _ => bigSq (x i)
  refine hasSum_le ?_ hl ((bigEnergy x).mul_left _)
  intro n
  refine (hp n).2.2.1 j (fun i => x i n) ?_
  intro i
  rw [← he, hx]

def putBlock (n : ℕ) : Block n →ₗ[ℝ] Big := lp.lsingle (E := Block) 2 n

theorem putNorm (n : ℕ) (v : Block n) : ‖putBlock n v‖ = ‖v‖ :=
  lp.norm_single (E := Block) (p := 2) (by norm_num) n v

theorem putFixed (P : ∀ N, Block N →ₗ[ℝ] Block N) (Q : Big →L[ℝ] Big)
    (he : ∀ x n, Q x n = P n (x n)) (n : ℕ) (v : Block n) (hv : P n v = v) :
    Q (putBlock n v) = putBlock n v := by
  apply lp.ext
  funext j
  rw [he]
  change P j (lp.single (E := Block) 2 n v j) = lp.single (E := Block) 2 n v j
  by_cases hj : j = n
  · subst j
    rw [lp.single_apply_self, hv]
  · rw [lp.single_apply_ne _ _ _ hj, map_zero]

theorem chooseLarge (C : ℝ) : ∃ n, 300 * C < Real.sqrt (times n : ℝ) := by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt ((300 * C) ^ 2) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨n, Real.lt_sqrt_of_sq_lt ?_⟩
  unfold times
  push_cast
  rw [pow_succ (2 : ℝ) n]
  linarith only [h, sq_nonneg (300 * C)]

theorem diagBad (P : ∀ N, Block N →ₗ[ℝ] Block N) (hp : family P)
    (Q : Big →L[ℝ] Big) (he : ∀ x n, Q x n = P n (x n)) :
    ¬ test2 (LinearMap.range Q.toLinearMap) := by
  intro ht
  obtain ⟨C, hc, h⟩ := rangeTwo Q ht
  obtain ⟨n, hn⟩ := chooseLarge C
  obtain ⟨x, hx, hlo, hhi⟩ := (hp n).2.2.2
  have hu := h (dim n) (fun i => putBlock n (x i))
    (fun i => putFixed P Q he n _ (hx i))
  have hz : energy (fun i => putBlock n (x i)) = energy x := by
    simp only [energy, signed_map, putNorm]
  simp only [putNorm, hz] at hu
  have hd : 0 < (dim n : ℝ) := by unfold dim times; positivity
  have hg : 0 < (times n : ℝ) := by unfold times; positivity
  have hf := mul_lt_mul_of_pos_right hn
    (show 0 < (dim n : ℝ) * Real.sqrt (times n : ℝ) by positivity)
  have hm := mul_le_mul_of_nonneg_left hhi hc
  have hs := Real.sq_sqrt hg.le
  have hr : Real.sqrt (times n : ℝ) * ((dim n : ℝ) * Real.sqrt (times n : ℝ)) =
      (dim n : ℝ) * times n := by
    calc
      _ = (dim n : ℝ) * Real.sqrt (times n : ℝ) ^ 2 := by ring
      _ = _ := by rw [hs]
  rw [hr] at hf
  linarith only [hf, hlo, hu, hm]

theorem assemble (P : ∀ N, Block N →ₗ[ℝ] Block N) (hp : family P) :
    ∃ Q : Big →L[ℝ] Big, Q.comp Q = Q ∧
      ¬ test2 (LinearMap.range Q.toLinearMap) ∧ test3 (LinearMap.range Q.toLinearMap) := by
  obtain ⟨Q, he⟩ := diagExists P hp
  have hq : Q.comp Q = Q := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext n
    change Q (Q x) n = Q x n
    rw [he, he, (hp n).1]
  exact ⟨Q, hq, diagBad P hp Q he, diagThree P hp Q he hq⟩

theorem liftAux {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : U →L[ℝ] U) (h : Q.comp Q = Q)
    (I : U →L[ℝ] V) (R : V →L[ℝ] U) (hi : ∀ x, R (I x) = x) :
    ∃ P : V →L[ℝ] V, P.comp P = P ∧
      Nonempty (LinearMap.range P.toLinearMap ≃L[ℝ] LinearMap.range Q.toLinearMap) := by
  let P := I.comp (Q.comp R)
  have hq : ∀ x, Q (Q x) = Q x := fun x =>
    congrArg (fun T : U →L[ℝ] U => T x) h
  have hp : ∀ x, P (P x) = P x := by
    intro x
    change I (Q (R (I (Q (R x))))) = I (Q (R x))
    rw [hi, hq]
  refine ⟨P, ContinuousLinearMap.ext hp, ?_⟩
  let a : LinearMap.range P.toLinearMap →L[ℝ] LinearMap.range Q.toLinearMap :=
    (Q.comp R).restrict (fun x _ => ⟨R x, rfl⟩)
  let b : LinearMap.range Q.toLinearMap →L[ℝ] LinearMap.range P.toLinearMap :=
    (P.comp I).restrict (fun y _ => ⟨I y, rfl⟩)
  refine ⟨ContinuousLinearEquiv.equivOfInverse a b ?_ ?_⟩
  · intro x
    apply Subtype.ext
    change P (P x.val) = x.val
    obtain ⟨v, hv⟩ := x.property
    change P v = x.val at hv
    rw [hp, ← hv, hp]
  · intro y
    apply Subtype.ext
    change Q (R (I (Q (R (I y.val))))) = y.val
    obtain ⟨u, hu⟩ := y.property
    change Q u = y.val at hu
    rw [hi, hi, hq, ← hu, hq]

theorem liftProjection (Q : Big →L[ℝ] Big) (h : Q.comp Q = Q)
    (I : Big →L[ℝ] X) (R : X →L[ℝ] Big) (hi : ∀ x, R (I x) = x) :
    ∃ P : X →L[ℝ] X, P.comp P = P ∧
      Nonempty (LinearMap.range P.toLinearMap ≃L[ℝ] LinearMap.range Q.toLinearMap) :=
  liftAux Q h I R hi

section

section Padding

variable {ι κ : Type} (e : ι ↪ κ) (Z : κ → Type) [∀ n, NormedAddCommGroup (Z n)]

def scatter (x : ∀ i, Z (e i)) (j : κ) : Z j := by
  classical
  exact if h : ∃ i, e i = j then h.choose_spec ▸ x h.choose else 0

theorem scatter_at (x : ∀ i, Z (e i)) (i : ι) : scatter e Z x (e i) = x i := by
  have h : ∃ i', e i' = e i := ⟨i, rfl⟩
  have ha : ∀ i' (he : e i' = e i), (he ▸ x i' : Z (e i)) = x i := by
    intro i' he
    obtain rfl := e.injective he
    rfl
  unfold scatter
  rw [dif_pos h]
  exact ha _ _

theorem scatter_off (x : ∀ i, Z (e i)) {j : κ} (hj : j ∉ Set.range e) :
    scatter e Z x j = 0 := by
  unfold scatter
  rw [dif_neg (show ¬ ∃ i, e i = j from hj)]

variable [∀ n, NormedSpace ℝ (Z n)] in
def scatterLinear : (∀ i, Z (e i)) →ₗ[ℝ] (∀ j, Z j) where
  toFun := scatter e Z
  map_add' := by
    intro x y
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [scatter_at]
    · simp [scatter_off e Z _ hj]
  map_smul' := by
    intro c x
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [scatter_at]
    · simp [scatter_off e Z _ hj]

theorem scatter_sum (x : ∀ i, Z (e i)) {p : ℕ} (hp : p ≠ 0) {a : ℝ}
    (h : HasSum (fun i => ‖x i‖ ^ p) a) :
    HasSum (fun j => ‖scatter e Z x j‖ ^ p) a := by
  apply (e.injective.hasSum_iff _).mp
  · simpa only [Function.comp_def, scatter_at] using h
  · intro j hj
    simp [scatter_off e Z x hj, hp]

end Padding

variable {m n : ℕ}

def extendFin (h : m ≤ n) : Fin m ↪ Fin n :=
  ⟨Fin.castLE h, Fin.castLE_injective h⟩

def pad4 (h : m ≤ n) : Row4 m →ₗ[ℝ] Row4 n where
  toFun x := WithLp.toLp 4 (scatterLinear (extendFin h) (fun _ => ℝ) (fun i => x i))
  map_add' := by
    intro x y
    exact PiLp.ext fun j => congrArg (fun f : Fin n → ℝ => f j)
      (map_add (scatterLinear (extendFin h) (fun _ => ℝ)) (fun i => x i) (fun i => y i))
  map_smul' := by
    intro c x
    exact PiLp.ext fun j => congrArg (fun f : Fin n → ℝ => f j)
      (map_smul (scatterLinear (extendFin h) (fun _ => ℝ)) c (fun i => x i))

def cut4 (h : m ≤ n) : Row4 n →ₗ[ℝ] Row4 m where
  toFun x := WithLp.toLp 4 (fun i => x (extendFin h i))
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

theorem cut_pad (h : m ≤ n) (v : Row4 m) : cut4 h (pad4 h v) = v :=
  PiLp.ext fun i => scatter_at (extendFin h) (fun _ => ℝ) (fun j => v j) i

theorem row4Sum (x : Row4 n) : HasSum (fun j => ‖x j‖ ^ 4) (‖x‖ ^ 4) := by
  rw [row4_pow]
  exact hasSum_fintype _

set_option maxHeartbeats 600000 in
theorem cut_bound (h : m ≤ n) (v : Row4 n) : ‖cut4 h v‖ ≤ ‖v‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (show (4 : ℕ) ≠ 0 by decide)).mp
  refine hasSum_le_inj (extendFin h) (extendFin h).injective ?_ ?_ (row4Sum (cut4 h v)) (row4Sum v)
  · intro j _
    positivity
  · intro i
    exact le_rfl

theorem pad_norm (h : m ≤ n) (v : Row4 m) : ‖pad4 h v‖ = ‖v‖ := by
  have he : ‖pad4 h v‖ ^ 4 = ‖v‖ ^ 4 := (row4Sum (pad4 h v)).unique
    (scatter_sum (extendFin h) (fun _ => ℝ) (fun j => v j) (by norm_num : (4 : ℕ) ≠ 0)
      (row4Sum v))
  exact le_antisymm
    ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).mp he.le)
    ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).mp he.ge)

abbrev Key := Σ n, Row n

def rowLen (k : Key) := len k.2.1

theorem pickCode : ∃ e : Key ↪ ℕ, ∀ k, rowLen k ≤ e k := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat Key
  exact ⟨⟨fun k => Nat.pair (rowLen k) (f k),
    fun _ _ he => hf (Nat.pair_eq_pair.mp he).2⟩, fun k => Nat.left_le_pair _ _⟩

theorem rawBigSum (x : ∀ n, Block n) :
    Summable (fun k : Key => ‖x k.1 k.2‖ ^ 2) ↔ Summable (fun n => ‖x n‖ ^ 2) := by
  rw [summable_sigma_of_nonneg (fun k => sq_nonneg _)]
  simp only [tsum_fintype, PiLp.norm_sq_eq_of_L2]
  exact ⟨fun h => h.2, fun h => ⟨fun n => (hasSum_fintype _).summable, h⟩⟩

theorem flatSq (x : Big) :
    HasSum (fun k : Key => ‖x k.1 k.2‖ ^ 2) (‖x‖ ^ 2) := by
  refine HasSum.sigma_of_hasSum (bigSq x) ?_ ((rawBigSum x).mpr (bigSq x).summable)
  intro n
  rw [PiLp.norm_sq_eq_of_L2]
  exact hasSum_fintype _

theorem ambientSq (x : X) : HasSum (fun n => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (by norm_num) x

variable (e : Key ↪ ℕ) (he : ∀ k, rowLen k ≤ e k)

def packRaw (x : Big) (k : Key) : Row4 (e k) := pad4 (he k) (x k.1 k.2)

theorem packSq (x : Big) :
    HasSum (fun n => ‖scatter e Row4 (packRaw e he x) n‖ ^ 2) (‖x‖ ^ 2) := by
  apply scatter_sum e Row4 _ (by norm_num)
  refine HasSum.congr_fun (flatSq x) ?_
  intro k
  exact congrArg (fun a : ℝ => a ^ 2) (pad_norm (he k) (x k.1 k.2))

def pack : Big →ₗ[ℝ] X where
  toFun x := ⟨scatter e Row4 (packRaw e he x), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (packSq e he x).summable⟩
  map_add' := by
    intro x y
    have h : packRaw e he (x + y) = packRaw e he x + packRaw e he y :=
      funext fun k => map_add (pad4 (he k)) (x k.1 k.2) (y k.1 k.2)
    exact lp.ext ((congrArg (scatter e Row4) h).trans
      (map_add (scatterLinear e Row4) (packRaw e he x) (packRaw e he y)))
  map_smul' := by
    intro c x
    have h : packRaw e he (c • x) = c • packRaw e he x :=
      funext fun k => map_smul (pad4 (he k)) c (x k.1 k.2)
    exact lp.ext ((congrArg (scatter e Row4) h).trans
      (map_smul (scatterLinear e Row4) c (packRaw e he x)))

def unpackRaw (y : X) (n : ℕ) : Block n :=
  WithLp.toLp 2 (fun r => cut4 (he ⟨n,r⟩) (y (e ⟨n,r⟩)))

theorem unpack_le (y : X) (k : Key) :
    ‖unpackRaw e he y k.1 k.2‖ ^ 2 ≤ ‖y (e k)‖ ^ 2 :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (cut_bound (he k) _)

theorem unpackSummable (y : X) :
    Summable (fun n => ‖unpackRaw e he y n‖ ^ 2) := by
  apply (rawBigSum _).mp
  exact Summable.of_nonneg_of_le (fun k => sq_nonneg _) (unpack_le e he y)
    ((ambientSq y).summable.comp_injective e.injective)

def unpack : X →ₗ[ℝ] Big where
  toFun y := ⟨unpackRaw e he y, by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using unpackSummable e he y⟩
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

theorem pack_bound (x : Big) : ‖pack e he x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact ((ambientSq (pack e he x)).unique (packSq e he x)).le

theorem unpack_bound (y : X) : ‖unpack e he y‖ ≤ 1 * ‖y‖ := by
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact hasSum_le_inj e e.injective (fun _ _ => sq_nonneg _) (unpack_le e he y)
    (flatSq (unpack e he y)) (ambientSq y)

theorem unpack_pack (x : Big) : unpack e he (pack e he x) = x := by
  apply lp.ext
  funext n
  apply PiLp.ext
  intro r
  change cut4 (he ⟨n, r⟩) (scatter e Row4 (packRaw e he x) (e ⟨n, r⟩)) = x n r
  rw [scatter_at]
  exact cut_pad (he ⟨n, r⟩) _

theorem retract : ∃ (I : Big →L[ℝ] X) (R : X →L[ℝ] Big), ∀ x, R (I x) = x := by
  obtain ⟨u, hu⟩ := pickCode
  exact ⟨(pack u hu).mkContinuous 1 (pack_bound u hu),
    (unpack u hu).mkContinuous 1 (unpack_bound u hu), unpack_pack u hu⟩

end

def best (m : ℕ) (x : Point N) := Classical.choose (top_chosen m x)

theorem best_spec (m : ℕ) (x : Point N) :
    (best m x).card ≤ m ∧ topRow m x = ∑ i ∈ best m x, x i ^ 2 :=
  Classical.choose_spec (top_chosen m x)

theorem best_out (m : ℕ) (x : Point N) (j : Coord N) (hj : j ∉ best m x) :
    (m : ℝ) * x j ^ 2 ≤ topRow m x := by
  let S := best m x
  obtain ⟨hc, hs⟩ := best_spec m x
  change S.card ≤ m at hc
  change topRow m x = ∑ i ∈ S, x i ^ 2 at hs
  change j ∉ S at hj
  by_cases hm : S.card = m
  · have ha : ∀ i ∈ S, x j ^ 2 ≤ x i ^ 2 := by
      intro i hi
      have hn : j ∉ S.erase i := Finset.notMem_mono (Finset.erase_subset _ _) hj
      have hh := le_topRow (m := m) x (S := insert j (S.erase i))
        (by rw [Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hi, hm])
      rw [Finset.sum_insert hn, hs] at hh
      linarith only [hh, Finset.sum_erase_add S (fun u => x u ^ 2) hi]
    have hb : (∑ _i ∈ S, x j ^ 2) ≤ ∑ i ∈ S, x i ^ 2 := Finset.sum_le_sum ha
    simpa only [Finset.sum_const, nsmul_eq_mul, hm, hs] using hb
  · have hh := le_topRow (m := m) x (S := insert j S)
      (by rw [Finset.card_insert_of_notMem hj]; omega)
    rw [Finset.sum_insert hj, ← hs] at hh
    have hz : x j ^ 2 = 0 := by linarith only [hh, sq_nonneg (x j)]
    rw [hz, mul_zero]
    exact top_nn _ _

def tailQ (m : ℕ) (x : Point N) : ℝ :=
  Real.sqrt ((m : ℝ) * ∑ j ∈ (best m x)ᶜ, x j ^ 4)

theorem tailQ_nn (m : ℕ) (x : Point N) : 0 ≤ tailQ m x := Real.sqrt_nonneg _

theorem tailQ_sq (m : ℕ) (x : Point N) :
    tailQ m x ^ 2 = (m : ℝ) * ∑ j ∈ (best m x)ᶜ, x j ^ 4 :=
  Real.sq_sqrt (by positivity)

theorem tailQ_zero (m : ℕ) : tailQ m (0 : Point N) = 0 := by
  simp [tailQ]

def tWeight (m : ℕ) (x : Point N) (j : Coord N) :=
  if j ∈ best m x then (0 : ℝ) else (m : ℝ) * x j ^ 2

theorem weight_bound {m : ℕ} {x : Point N} (h : topRow m x ≤ tailQ m x) (j : Coord N) :
    0 ≤ tWeight m x j ∧ tWeight m x j ≤ tailQ m x := by
  unfold tWeight
  split
  · exact ⟨le_rfl, tailQ_nn _ _⟩
  · rename_i hj
    exact ⟨by positivity, (best_out m x j hj).trans h⟩

theorem weight_eq (m : ℕ) (x : Point N) :
    (∑ j, tWeight m x j * x j ^ 2) = tailQ m x ^ 2 := by
  rw [← Finset.sum_add_sum_compl (best m x), tailQ_sq, Finset.mul_sum]
  have hz : (∑ j ∈ best m x, tWeight m x j * x j ^ 2) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [tWeight, hj]
  rw [hz, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [tWeight, if_neg (Finset.mem_compl.mp hj)]
  ring

theorem weight_sq (m : ℕ) (x : Point N) :
    (∑ j, tWeight m x j ^ 2) = (m : ℝ) * tailQ m x ^ 2 := by
  rw [← weight_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold tWeight
  split <;> ring

theorem weight_tail (m : ℕ) (x y : Point N) :
    (∑ j ∈ (best (2 * m) y)ᶜ, tWeight m x j * y j ^ 2) ≤
      3 / 4 * tailQ m x * tailQ (2 * m) y := by
  let U := (best (2 * m) y)ᶜ
  have hq := tailQ_nn m x
  have hr := tailQ_nn (2 * m) y
  have hu : (∑ j ∈ U, tWeight m x j ^ 2) ≤ (m : ℝ) * tailQ m x ^ 2 := by
    rw [← weight_sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hy : tailQ (2 * m) y ^ 2 = 2 * (m : ℝ) * ∑ j ∈ U, (y j ^ 2) ^ 2 := by
    rw [tailQ_sq]
    push_cast
    simp only [← pow_mul, U]
  apply (sq_le_sq₀ (Finset.sum_nonneg fun j _ =>
    mul_nonneg (by unfold tWeight; split <;> positivity) (sq_nonneg _)) (by positivity)).mp
  refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq U (tWeight m x) (fun j => y j ^ 2)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hu (by positivity)) ?_
  have he := congrArg (fun a : ℝ => tailQ m x ^ 2 * a) hy
  linarith only [he, sq_nonneg (tailQ m x * tailQ (2 * m) y)]

theorem weight_next {m : ℕ} {x : Point N} (h : topRow m x ≤ tailQ m x) (y : Point N) :
    (∑ j, tWeight m x j * y j ^ 2) ≤
      tailQ m x * (topRow (2 * m) y + 3 / 4 * tailQ (2 * m) y) := by
  let U := best (2 * m) y
  have hu : (∑ j ∈ U, tWeight m x j * y j ^ 2) ≤ tailQ m x * topRow (2 * m) y := by
    rw [(best_spec (2 * m) y).2, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (weight_bound h j).2 (sq_nonneg _)
  rw [← Finset.sum_add_sum_compl U]
  unfold U at *
  linarith only [hu, weight_tail m x y]

theorem tail_step (m : ℕ) (x y : Point N) :
    tailQ m x ≤ topRow m x + 5 / 4 * topRow (2 * m) y + 15 / 16 * tailQ (2 * m) y +
      5 * eu (x - y) := by
  by_cases h : tailQ m x ≤ topRow m x
  · linarith only [h, top_nn (2 * m) y, tailQ_nn (2 * m) y, eu_nn (x - y)]
  have hh := lt_of_not_ge h
  have hp : 0 < tailQ m x := lt_of_le_of_lt (top_nn m x) hh
  have hb : (∑ j, tWeight m x j * x j ^ 2) ≤
      ∑ j, (5 / 4 * (tWeight m x j * y j ^ 2) +
        5 * tailQ m x * (x - y) j ^ 2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hs : x j ^ 2 ≤ 5 / 4 * y j ^ 2 + 5 * (x - y) j ^ 2 := by
      change x j ^ 2 ≤ 5 / 4 * y j ^ 2 + 5 * (x j - y j) ^ 2
      linarith only [sq_nonneg (5 * y j - 4 * x j)]
    obtain ⟨hw, hw'⟩ := weight_bound hh.le j
    linarith only [mul_le_mul_of_nonneg_left hs hw,
      mul_le_mul_of_nonneg_right hw' (sq_nonneg ((x - y) j))]
  rw [weight_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hb
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold eu
  linarith only [hb, weight_next hh.le y, mul_nonneg hp.le (top_nn m x)]

def tailSum (x : Grid N) := ∑ l, ∑ t, tailQ (width t) (x l t)

theorem qShift (x : Signal N) :
    (∑ t, tailQ (2 * width t) (nextVal x t)) ≤ ∑ t, tailQ (width t) (x t) := by
  refine le_trans ?_ (sum_shift (fun t => tailQ (width t) (x t))
    (fun t => tailQ_nn _ _))
  refine Finset.sum_le_sum fun t _ => ?_
  unfold nextVal
  split
  · simp only [width, pow_succ']
    exact le_rfl
  · rw [tailQ_zero]

theorem tail_bound (x : Grid N) :
    tailSum x ≤ 36 * topSum x + 80 * diffSum x := by
  unfold tailSum topSum diffSum
  rw [Finset.mul_sum, Finset.mul_sum _ _ (80 : ℝ), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  have ht : (∑ t, topRow (2 * width t) (nextVal (x l) t)) ≤
      ∑ t, topRow (width t) (x l t) := by
    simpa using width_shift 0 (x l)
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => tail_step (width t) (x l t) (nextVal (x l) t))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  linarith only [hb, ht, qShift (x l)]

section

abbrev Slice (N : ℕ) (l : Level N) (t : Time N) :=
  PiLp 2 (fun _ : Atom N l t => Row4 (len l))

structure Cell (N : ℕ) (l : Level N) (t : Time N) where
  J : Point N →ₗ[ℝ] Slice N l t
  B : Slice N l t →ₗ[ℝ] Point N
  inverse : ∀ x, B (J x) = x
  lower : ∀ z, topRow (width t) (B z) + eu (B z) / Real.sqrt (len l : ℝ) ≤ 5 * ‖z‖ ^ 2
  upper : ∀ x, ‖J x‖ ^ 2 ≤ Real.sqrt ((width t : ℝ) * ∑ j, x j ^ 4) +
    2 * (eu x / Real.sqrt (len l : ℝ))
  contract : ∀ x, ‖J x‖ ^ 2 ≤ eu x
  sparse : ∀ x, (∃ i, ∀ j, j ≠ i → x j = 0) → ‖J x‖ ^ 2 = eu x

variable {l : Level N} {t : Time N}

theorem cell_bound (c : Cell N l t) (x : Point N) :
    ‖c.J x‖ ^ 2 ≤ 2 * topRow (width t) x + 2 * tailQ (width t) x +
      4 * (eu x / Real.sqrt (len l : ℝ)) := by
  let S := best (width t) x
  let a : Point N := fun i => if i ∈ S then x i else 0
  let b : Point N := fun i => if i ∈ S then 0 else x i
  have hx : x = a + b := by
    funext i
    by_cases h : i ∈ S <;> simp [a, b, h]
  have ha : eu a = topRow (width t) x := by
    unfold eu
    rw [← Finset.sum_add_sum_compl S, (best_spec (width t) x).2]
    have hz : (∑ i ∈ Sᶜ, a i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [a, Finset.mem_compl.mp hi]
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun i hi => by change i ∈ S at hi; simp [a, hi]
  have hb : (∑ i, b i ^ 4) = ∑ i ∈ Sᶜ, x i ^ 4 := by
    rw [← Finset.sum_add_sum_compl S]
    have hz : (∑ i ∈ S, b i ^ 4) = 0 := Finset.sum_eq_zero fun i hi => by simp [b, hi]
    rw [hz, zero_add]
    exact Finset.sum_congr rfl fun i hi => by simp [b, Finset.mem_compl.mp hi]
  have hc : eu b ≤ eu x := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : i ∈ S
    · simpa [b, h] using sq_nonneg (x i)
    · simp [b, h]
  have hu := c.upper b
  rw [hb] at hu
  change ‖c.J b‖ ^ 2 ≤ tailQ (width t) x + 2 * _ at hu
  have ht : ‖c.J x‖ ≤ ‖c.J a‖ + ‖c.J b‖ := by
    rw [hx, map_add]
    exact norm_add_le _ _
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht
  linarith only [hs, sq_nonneg (‖c.J a‖ - ‖c.J b‖), hu, c.contract a, ha,
    div_le_div_of_nonneg_right hc (Real.sqrt_nonneg (len l : ℝ))]

def sliceBlock (z : Block N) (l : Level N) (t : Time N) : Slice N l t :=
  WithLp.toLp 2 (fun a => z ⟨l,t,a⟩)

theorem slice_sq (z : Block N) :
    ‖z‖ ^ 2 = ∑ l, ∑ t, ‖sliceBlock z l t‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
  rfl

variable (c : ∀ l t, Cell N l t)

def cellJ : Grid N →ₗ[ℝ] Block N where
  toFun x := WithLp.toLp 2 (fun r => (c r.1 r.2.1).J (x r.1 r.2.1) r.2.2)
  map_add' := by
    intro x y
    apply PiLp.ext
    rintro ⟨l,t,a⟩
    exact congrArg (fun z : Slice N l t => z a) (map_add (c l t).J (x l t) (y l t))
  map_smul' := by
    intro d x
    apply PiLp.ext
    rintro ⟨l,t,a⟩
    exact congrArg (fun z : Slice N l t => z a) (map_smul (c l t).J d (x l t))

def cellB : Block N →ₗ[ℝ] Grid N where
  toFun z := fun l t => (c l t).B (sliceBlock z l t)
  map_add' := by
    intro y z
    funext l t
    exact map_add (c l t).B (sliceBlock y l t) (sliceBlock z l t)
  map_smul' := by
    intro d y
    funext l t
    exact map_smul (c l t).B d (sliceBlock y l t)

theorem cellJ_sq (x : Grid N) :
    ‖cellJ c x‖ ^ 2 = ∑ l, ∑ t, ‖(c l t).J (x l t)‖ ^ 2 :=
  slice_sq (cellJ c x)

theorem cell_regular (x : Grid N) : ‖cellJ c x‖ ^ 2 ≤ 1000 * smooth x := by
  have hb := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
    Finset.sum_le_sum (s := Finset.univ) fun t _ => cell_bound (c l t) (x l t)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  have ht : 0 ≤ topSum x := by simpa [widen, topSum] using widen_nn 0 x
  change (∑ l, ∑ t, ‖(c l t).J (x l t)‖ ^ 2) ≤
    2 * topSum x + 2 * tailSum x + 4 * baseSum x at hb
  rw [cellJ_sq]
  unfold smooth size
  linarith only [hb, tail_bound x, diff_nn x, base_nn x, ht]

def rowsOfCells : Rows N where
  J := cellJ c
  B := cellB c
  inverse := by
    intro x
    funext l t
    exact (c l t).inverse (x l t)
  lower := by
    intro z
    rw [slice_sq]
    unfold size topSum baseSum
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => (c l t).lower (sliceBlock z l t)
  upper := by
    intro x
    rw [cellJ_sq]
    exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun t _ => (c l t).upper (x l t)
  sparse := by
    intro x hx
    rw [cellJ_sq]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ =>
      (c l t).sparse _ (hx l t)
  regular := cell_regular c

theorem rowsExist (hc : ∀ l t, Nonempty (Cell N l t)) : Nonempty (Rows N) :=
  ⟨rowsOfCells fun l t => Classical.choice (hc l t)⟩

end

namespace RandomRow

section
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    (p : Ω → I → ℝ) (e : I → Ω ≃ Ω)
    (flip : ∀ i a, p (e i a) i = -p a i)
    (stay : ∀ i k, k ≠ i → ∀ a, p (e i a) k = p a k)

include flip stay

omit [Fintype Ω] in
theorem flipped_sum (i : I) (a : Ω) :
    ∑ k, p (e i a) k = (∑ k, p a k) - 2 * p a i := by
  have h : ∑ k ∈ Finset.univ.erase i, p (e i a) k =
      ∑ k ∈ Finset.univ.erase i, p a k :=
    Finset.sum_congr rfl fun k hk => stay i k (Finset.mem_erase.mp hk).1 a
  rw [← Finset.sum_erase_add _ (p (e i a)) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (p a) (Finset.mem_univ i), h, flip]
  ring

theorem flip_square (w : Ω → ℝ) (hw : ∀ i a, w (e i a) = w a) :
    ∑ a, w a * (∑ i, p a i) ^ 2 = ∑ i, ∑ a, w a * p a i ^ 2 := by
  calc
    _ = ∑ a, ∑ i, w a * (∑ k, p a k) * p a i := by
      simp only [← Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := Equiv.sum_comp (e i) (fun a => w a * (∑ k, p a k) * p a i)
      simp only [flipped_sum p e flip stay, hw, flip] at h
      have h' : ∑ a, w a * ((∑ k, p a k) - 2 * p a i) * -p a i =
          2 * (∑ a, w a * p a i ^ 2) - ∑ a, w a * (∑ k, p a k) * p a i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      linarith only [h, h']

theorem flip_four :
    (∑ a, (∑ i, p a i) ^ 4) =
    ∑ i, (3 * (∑ k, ∑ a, p a i ^ 2 * p a k ^ 2) - 2 * ∑ a, p a i ^ 4) := by
  calc
    _ = ∑ a, ∑ i, (∑ k, p a k) ^ 3 * p a i := by
      simp only [← Finset.mul_sum, ← pow_succ]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hw : ∀ k a, p (e k a) i ^ 2 = p a i ^ 2 := by
        intro k a
        by_cases h : i = k
        · subst k
          rw [flip, neg_sq]
        · rw [stay k i h]
      rw [← flip_square p e flip stay (fun a => p a i ^ 2) hw]
      have h := Equiv.sum_comp (e i) (fun a => (∑ k, p a k) ^ 3 * p a i)
      simp only [flipped_sum p e flip stay, flip] at h
      have h' : ∑ a, ((∑ k, p a k) - 2 * p a i) ^ 3 * -p a i =
          6 * (∑ a, p a i ^ 2 * (∑ k, p a k) ^ 2) -
          12 * (∑ a, p a i ^ 3 * (∑ k, p a k)) + 8 * (∑ a, p a i ^ 4) -
          ∑ a, (∑ k, p a k) ^ 3 * p a i := by
        rw [Finset.mul_sum _ _ (6 : ℝ), Finset.mul_sum _ _ (12 : ℝ), Finset.mul_sum _ _ (8 : ℝ), ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      have t := Equiv.sum_comp (e i) (fun a => p a i ^ 3 * (∑ k, p a k))
      simp only [flipped_sum p e flip stay, flip] at t
      have t' : ∑ a, (-p a i) ^ 3 * ((∑ k, p a k) - 2 * p a i) =
          2 * (∑ a, p a i ^ 4) - ∑ a, p a i ^ 3 * (∑ k, p a k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      linarith only [h, h', t, t']

end

section
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]

theorem remove_coord (i : I) (f : T → ℝ) (c : ℝ)
    (hf : ∑ x, f x = Fintype.card T * c) (g : ({k // k ≠ i} → T) → ℝ) :
    (∑ a : I → T, f (a i) * g (fun k => a k)) =
      c * ∑ a : I → T, g (fun k => a k) := by
  let E := Equiv.funSplitAt i T
  have h := Equiv.sum_comp E (fun y => f y.1 * g y.2)
  have t := Equiv.sum_comp E (fun y => g y.2)
  rw [Fintype.sum_prod_type] at h t
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hf, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h t
  change (∑ a, f (E a).1 * g (E a).2) = c * ∑ a, g (E a).2
  rw [h, t]
  ring

theorem count_one (i : I) (f : T → ℝ) (c : ℝ)
    (hf : ∑ x, f x = Fintype.card T * c) :
    (∑ a : I → T, f (a i)) = c * Fintype.card (I → T) := by
  simpa [nsmul_eq_mul] using remove_coord i f c hf (fun _ => 1)

theorem count_two (i k : I) (h : k ≠ i) (f g : T → ℝ) (c d : ℝ)
    (hf : ∑ x, f x = Fintype.card T * c) (hg : ∑ x, g x = Fintype.card T * d) :
    (∑ a : I → T, f (a i) * g (a k)) = c * (d * Fintype.card (I → T)) := by
  rw [← count_one k g d hg]
  exact remove_coord i f c hf (fun y => g (y ⟨k,h⟩))

end

abbrev Trial (m L : ℕ) := Bool × Fin m × Fin L
abbrev Draw (d m L : ℕ) := Fin d → Trial m L

variable {d m L : ℕ} [NeZero m] [NeZero L]

theorem pos_cast (n : ℕ) [NeZero n] : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n

def sel (x : Trial m L) : ℝ := if x.2.1 = 0 then 1 else 0

def hit (j : Fin L) (x : Trial m L) : ℝ := if x.2.2 = j then sel x else 0

def entry (a : Draw d m L) (i : Fin d) (j : Fin L) : ℝ :=
  (if (a i).1 then (1 : ℝ) else -1) * hit j (a i) *
    Real.sqrt ((m : ℝ) / Fintype.card (Draw d m L))

theorem hit_sum (j : Fin L) : (∑ x : Trial m L, hit j x) =
    Fintype.card (Trial m L) * (1 / ((m : ℝ) * L)) := by
  simp [Trial, Fintype.sum_prod_type, hit, sel]
  field_simp [(pos_cast m).ne', (pos_cast L).ne']

theorem sel_sum : (∑ x : Trial m L, sel x) =
    Fintype.card (Trial m L) * (1 / (m : ℝ)) := by
  have hs (x : Trial m L) : sel x = ∑ j, hit j x := by simp [hit]
  simp_rw [hs]
  rw [Finset.sum_comm]
  simp only [hit_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(pos_cast L).ne', (pos_cast m).ne']

theorem entry_sq (a : Draw d m L) (i : Fin d) (j : Fin L) :
    entry a i j ^ 2 = hit j (a i) * ((m : ℝ) / Fintype.card (Draw d m L)) := by
  rw [entry, mul_pow, Real.sq_sqrt (by positivity)]
  congr 1
  unfold hit sel
  split_ifs <;> norm_num

theorem entry_sum (i : Fin d) (j : Fin L) :
    (∑ a : Draw d m L, entry a i j ^ 2) = 1 / (L : ℝ) := by
  simp only [entry_sq, ← Finset.sum_mul]
  rw [count_one i _ _ (hit_sum (m := m) j)]
  change 1 / ((m : ℝ) * L) * Fintype.card (Draw d m L) * _ = _
  field_simp [(pos_cast m).ne', (pos_cast L).ne']

theorem entry_four (i : Fin d) (j : Fin L) :
    (∑ a : Draw d m L, entry a i j ^ 4) =
      (1 / (L : ℝ)) * (m / (Fintype.card (Draw d m L) : ℝ)) := by
  rw [← entry_sum (m := m) i j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show entry a i j ^ 4 = (entry a i j ^ 2) ^ 2 by ring, entry_sq]
  unfold hit sel
  split_ifs <;> ring

theorem entry_two (i k : Fin d) (h : k ≠ i) (j : Fin L) :
    (∑ a : Draw d m L, entry a i j ^ 2 * entry a k j ^ 2) =
      (1 / ((L : ℝ) * L)) / Fintype.card (Draw d m L) := by
  simp only [entry_sq, mul_mul_mul_comm (hit j _) ((m : ℝ) / Fintype.card (Draw d m L))
    (hit j _) ((m : ℝ) / Fintype.card (Draw d m L)), ← Finset.sum_mul]
  rw [count_two i k h _ _ _ _ (hit_sum (m := m) j) (hit_sum (m := m) j)]
  change 1 / ((m : ℝ) * L) * (1 / ((m : ℝ) * L) * Fintype.card (Draw d m L)) * _ = _
  field_simp [(pos_cast m).ne', (pos_cast L).ne']

def toss (i : Fin d) : Draw d m L ≃ Draw d m L :=
  { toFun := fun a k => if k = i then (!(a k).1, (a k).2) else a k
    invFun := fun a k => if k = i then (!(a k).1, (a k).2) else a k
    left_inv := by intro a; funext k; by_cases h : k = i <;> simp [h]
    right_inv := by intro a; funext k; by_cases h : k = i <;> simp [h] }

omit [NeZero L] in
theorem entry_flip (j : Fin L) (i : Fin d) (a : Draw d m L) :
    entry (toss i a) i j = -entry a i j := by
  cases h : (a i).1 <;> simp [entry, toss, h, hit, sel] <;> split_ifs <;> ring

omit [NeZero L] in
theorem entry_stay (j : Fin L) (i k : Fin d) (h : k ≠ i) (a : Draw d m L) :
    entry (toss i a) k j = entry a k j := by
  simp [entry, toss, h]

abbrev Space (d m L : ℕ) := PiLp 2 (fun _ : Draw d m L => Row4 L)

def analysisMap (m L : ℕ) [NeZero m] [NeZero L] :
    (Fin d → ℝ) →ₗ[ℝ] Space d m L where
  toFun x := WithLp.toLp 2 (fun a => WithLp.toLp 4 (fun j => ∑ i, entry a i j * x i))
  map_add' := by
    intro x y
    apply PiLp.ext
    intro a
    apply PiLp.ext
    intro j
    change (∑ i, entry a i j * (x i + y i)) =
      (∑ i, entry a i j * x i) + ∑ i, entry a i j * y i
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    apply PiLp.ext
    intro a
    apply PiLp.ext
    intro j
    change (∑ i, entry a i j * (c * x i)) = c * ∑ i, entry a i j * x i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def synth : Space d m L →ₗ[ℝ] (Fin d → ℝ) where
  toFun z := fun i => ∑ a, ∑ j, entry a i j * z a j
  map_add' := by
    intro x y
    funext i
    change (∑ a, ∑ j, entry a i j * (x a j + y a j)) =
      (∑ a, ∑ j, entry a i j * x a j) + ∑ a, ∑ j, entry a i j * y a j
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext i
    change (∑ a, ∑ j, entry a i j * (c * x a j)) = c * ∑ a, ∑ j, entry a i j * x a j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem analysis_apply (x : Fin d → ℝ) (a : Draw d m L) (j : Fin L) :
    analysisMap m L x a j = ∑ i, entry a i j * x i := rfl

omit [NeZero L] in
theorem synth_apply (z : Space d m L) (i : Fin d) :
    synth z i = ∑ a, ∑ j, entry a i j * z a j := rfl

theorem transpose (x : Fin d → ℝ) (z : Space d m L) :
    (∑ i, x i * synth z i) = ∑ a, ∑ j, analysisMap m L x a j * z a j := by
  simp only [synth_apply, Finset.mul_sum, analysis_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem gram (i k : Fin d) (j : Fin L) :
    (∑ a : Draw d m L, entry a i j * entry a k j) =
      if k = i then 1 / (L : ℝ) else 0 := by
  by_cases h : k = i
  · subst k
    simp only [← sq, entry_sum, if_true]
  rw [if_neg h]
  have h' := Equiv.sum_comp (toss (m := m) (L := L) i)
    (fun a => entry a i j * entry a k j)
  simp only [entry_flip, entry_stay j i k h, neg_mul, Finset.sum_neg_distrib] at h'
  linarith only [h']

theorem left_inverse (x : Fin d → ℝ) : synth (analysisMap m L x) = x := by
  funext i
  rw [synth_apply, Finset.sum_comm]
  have h : ∀ j : Fin L, (∑ a : Draw d m L, entry a i j * analysisMap m L x a j) =
      1 / (L : ℝ) * x i := by
    intro j
    simp only [analysis_apply, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, gram, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(pos_cast L).ne']

theorem l2_eq (x : Fin d → ℝ) :
    (∑ a : Draw d m L, ∑ j, analysisMap m L x a j ^ 2) = ∑ i, x i ^ 2 := by
  simpa only [left_inverse, sq] using (transpose x (analysisMap m L x)).symm

omit [NeZero L] in
theorem row_pow (v : Row4 L) : ‖v‖ ^ 4 = ∑ j, v j ^ 4 := by
  simpa only [Real.norm_eq_abs, Even.pow_abs (by norm_num : Even 4)] using row4_pow v

omit [NeZero L] in
theorem row_l2 (v : Row4 L) : ‖v‖ ^ 2 ≤ ∑ j, v j ^ 2 := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul, show 2 * 2 = (4 : ℕ) by norm_num, row_pow]
  simpa only [← pow_mul, show 2 * 2 = (4 : ℕ) by norm_num] using
    (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun j => v j ^ 2) fun _ _ => sq_nonneg _)

omit [NeZero L] in
theorem row_coord (v : Row4 L) (j : Fin L) : v j ^ 2 ≤ ‖v‖ ^ 2 := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul, ← pow_mul, show 2 * 2 = (4 : ℕ) by norm_num, row_pow]
  exact Finset.single_le_sum (f := fun k => v k ^ 4) (fun _ _ => by positivity)
    (Finset.mem_univ j)

theorem contraction (x : Fin d → ℝ) : ‖analysisMap m L x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← l2_eq (m := m) (L := L) x]
  exact Finset.sum_le_sum fun _ _ => row_l2 _

theorem one_coord (x : Fin d → ℝ) (hx : ∃ i, ∀ k, k ≠ i → x k = 0) :
    ‖analysisMap m L x‖ ^ 2 = ∑ i, x i ^ 2 := by
  obtain ⟨i,hi⟩ := hx
  apply le_antisymm (contraction x)
  rw [PiLp.norm_sq_eq_of_L2, ← l2_eq (m := m) (L := L) x]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem (a i).2.2 (Finset.mem_univ _)]
  · exact row_coord _ _
  · intro j _ hj
    rw [analysis_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [entry, hit, Ne.symm hj]
    · exact fun k _ hk => by rw [hi k hk, mul_zero]

theorem bucket_diag (x : Fin d → ℝ) (j : Fin L) (i : Fin d) :
    Fintype.card (Draw d m L) *
      (∑ a : Draw d m L, (entry a i j * x i) ^ 4) =
      (m : ℝ) / L * x i ^ 4 := by
  simp only [mul_pow, ← Finset.sum_mul, entry_four]
  field_simp [(pos_cast L).ne']

theorem bucket_pair (x : Fin d → ℝ) (j : Fin L) (i k : Fin d) (h : k ≠ i) :
    Fintype.card (Draw d m L) *
      (∑ a : Draw d m L, (entry a i j * x i) ^ 2 * (entry a k j * x k) ^ 2) =
      (1 / ((L : ℝ) * L)) * x i ^ 2 * x k ^ 2 := by
  simp only [mul_pow, mul_mul_mul_comm _ (x i ^ 2) _ (x k ^ 2),
    ← Finset.sum_mul, entry_two i k h]
  field_simp [(pos_cast L).ne']

theorem bucket_bound (x : Fin d → ℝ) (j : Fin L) :
    Fintype.card (Draw d m L) * (∑ a : Draw d m L, analysisMap m L x a j ^ 4) ≤
      (m : ℝ) / L * (∑ i, x i ^ 4) + 3 / ((L : ℝ) * L) * (∑ i, x i ^ 2) ^ 2 := by
  let p := fun (a : Draw d m L) i => entry a i j * x i
  let M : ℝ := Fintype.card (Draw d m L)
  have hf : ∀ i a, p (toss i a) i = -p a i := by
    intro i a
    simp only [p, entry_flip, neg_mul]
  have hs : ∀ i k, k ≠ i → ∀ a, p (toss i a) k = p a k := by
    intro i k h a
    simp only [p, entry_stay j i k h]
  change M * (∑ a, (∑ i, p a i) ^ 4) ≤ _
  have hdistr (u v : ℝ) :
      u * (∑ i, x i ^ 4) + v * (∑ i, x i ^ 2) ^ 2 =
        ∑ i, (u * x i ^ 4 + v * x i ^ 2 * ∑ k, x k ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [flip_four p toss hf hs, Finset.mul_sum, hdistr]
  refine Finset.sum_le_sum fun i _ => ?_
  let b := fun k => ∑ a, p a i ^ 2 * p a k ^ 2
  have hb : b i = ∑ a, p a i ^ 4 := by
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hd : M * b i = (m : ℝ) / L * x i ^ 4 := by
    rw [hb]
    exact bucket_diag x j i
  have hp : M * (∑ k ∈ Finset.univ.erase i, b k) ≤
      1 / ((L : ℝ) * L) * x i ^ 2 * ∑ k, x k ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply le_trans (b := ∑ k ∈ Finset.univ.erase i, 1 / ((L : ℝ) * L) * x i ^ 2 * x k ^ 2)
    · exact le_of_eq (Finset.sum_congr rfl fun k hk =>
        bucket_pair x j i k (Finset.mem_erase.mp hk).1)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  change M * (3 * (∑ k, b k) - 2 * (∑ a, p a i ^ 4)) ≤ _
  rw [← hb, ← Finset.sum_erase_add _ b (Finset.mem_univ i)]
  simp only [div_eq_mul_inv] at hd hp ⊢
  linarith only [hd, hp]

theorem cauchy_const {I : Type} [Fintype I] (f : I → ℝ) :
    (∑ i, f i) ^ 2 ≤ Fintype.card I * (∑ i, f i ^ 2) := by
  simpa [nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1) f

theorem fourth_power_bound (x : Fin d → ℝ) :
    (‖analysisMap m L x‖ ^ 2) ^ 2 ≤
      (m : ℝ) * (∑ i, x i ^ 4) + 3 / (L : ℝ) * (∑ i, x i ^ 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine le_trans (cauchy_const _) ?_
  simp only [← pow_mul, show 2 * 2 = (4 : ℕ) by norm_num, row_pow]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun j _ => bucket_bound (m := m) x j) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  field_simp [(pos_cast L).ne']

theorem fourth_bound (x : Fin d → ℝ) :
    ‖analysisMap m L x‖ ^ 2 ≤ Real.sqrt ((m : ℝ) * ∑ i, x i ^ 4) +
      2 * ((∑ i, x i ^ 2) / Real.sqrt (L : ℝ)) := by
  let A := (m : ℝ) * ∑ i, x i ^ 4
  let B := ∑ i, x i ^ 2
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hs : (B / Real.sqrt (L : ℝ)) ^ 2 = 1 / (L : ℝ) * B ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  refine le_trans (fourth_power_bound x) ?_
  change A + 3 / (L : ℝ) * B ^ 2 ≤ (Real.sqrt A + 2 * (B / Real.sqrt (L : ℝ))) ^ 2
  have hc : 0 ≤ Real.sqrt A * (B / Real.sqrt (L : ℝ)) := by positivity
  rw [show (3 : ℝ) / L = 3 * (1 / L) by ring]
  linarith only [hs, hc, Real.sq_sqrt ha, sq_nonneg (B / Real.sqrt (L : ℝ))]

omit [NeZero L] in
theorem row_l2_upper (z : Row4 L) :
    (∑ j, z j ^ 2) ≤ Real.sqrt (L : ℝ) * ‖z‖ ^ 2 := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, show 2 * 2 = (4 : ℕ) by norm_num,
    row_pow]
  refine (cauchy_const (fun j => z j ^ 2)).trans_eq ?_
  rw [Fintype.card_fin]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cancel_energy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ a * b) :
    a ≤ b := by
  rcases ha.eq_or_lt with h' | h'
  · rwa [← h']
  rw [sq] at h
  exact le_of_mul_le_mul_left h h'

theorem lower_eu (z : Space d m L) :
    (∑ i, synth z i ^ 2) / Real.sqrt (L : ℝ) ≤ ‖z‖ ^ 2 := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (pos_cast L)), mul_comm]
  apply cancel_energy (by positivity) (by positivity)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (f := fun a => ∑ j, analysisMap m L (synth z) a j ^ 2)
    (g := fun a => Real.sqrt (L : ℝ) * ‖z a‖ ^ 2)
    (r := fun a => ∑ j, analysisMap m L (synth z) a j * z a j)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun a _ => le_trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => analysisMap m L (synth z) a j)
        (fun j => z a j))
      (mul_le_mul_of_nonneg_left (row_l2_upper (z a)) (by positivity)))
  rw [← transpose, l2_eq, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2] at h
  simpa only [sq] using h

def amp (a : Draw d m L) (i : Fin d) := entry a i (a i).2.2

theorem amp_sq (a : Draw d m L) (i : Fin d) :
    amp a i ^ 2 = sel (a i) * ((m : ℝ) / Fintype.card (Draw d m L)) := by
  simp [amp, entry_sq, hit]

omit [NeZero L] in
theorem synth_amp (z : Space d m L) (i : Fin d) :
    synth z i = ∑ a, amp a i * z a (a i).2.2 := by
  rw [synth_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem (a i).2.2 (Finset.mem_univ _)]
  · rfl
  · intro j _ hj
    simp [entry, hit, Ne.symm hj]

def picked (S : Finset (Fin d)) (a : Draw d m L) := ∑ k ∈ S, sel (a k)

omit [NeZero L] in
theorem sel_nn (x : Trial m L) : 0 ≤ sel x := by unfold sel; split <;> norm_num

theorem amp_pick (i k : Fin d) :
    (∑ a : Draw d m L, sel (a k) * amp a i ^ 2) =
      if k = i then 1 else 1 / (m : ℝ) := by
  simp only [amp_sq, ← mul_assoc, ← Finset.sum_mul]
  by_cases h : k = i
  · subst k
    have hs : ∀ x : Trial m L, sel x * sel x = sel x := by
      intro x
      unfold sel
      split <;> simp
    simp only [if_true, hs]
    rw [count_one i _ _ (sel_sum (m := m) (L := L))]
    change 1 / (m : ℝ) * Fintype.card (Draw d m L) * _ = _
    field_simp [(pos_cast m).ne']
  · rw [if_neg h, count_two k i (Ne.symm h) _ _ _ _ (sel_sum (m := m) (L := L))
        (sel_sum (m := m) (L := L))]
    change 1 / (m : ℝ) * (1 / (m : ℝ) * Fintype.card (Draw d m L)) * _ = _
    field_simp [(pos_cast m).ne']

theorem pick_bound (S : Finset (Fin d)) (hS : S.card ≤ m) (i : Fin d) :
    (∑ a : Draw d m L, picked S a * amp a i ^ 2) ≤ 2 := by
  simp only [picked, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ k ∈ S, ((if k = i then 1 else 0) + 1 / (m : ℝ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [amp_pick]
      split <;> simp
    _ ≤ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul]
      have h : (S.card : ℝ) * (1 / (m : ℝ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_one, div_le_iff₀ (pos_cast m), one_mul]
        exact_mod_cast hS
      split <;> linarith

omit [NeZero L] in
theorem pick_cauchy (S : Finset (Fin d)) (z : Space d m L) (x : Fin d → ℝ)
    (a : Draw d m L) :
    (∑ i ∈ S, x i * (amp a i * z a (a i).2.2)) ^ 2 ≤
      ‖z a‖ ^ 2 * (picked S a * ∑ i ∈ S, amp a i ^ 2 * x i ^ 2) := by
  rw [← mul_assoc, picked, Finset.mul_sum _ _ (‖z a‖ ^ 2)]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => mul_nonneg (sq_nonneg _) (sel_nn _)
  · exact fun i _ => by positivity
  intro i _
  by_cases h : (a i).2.1 = 0
  · rw [show sel (a i) = 1 by simp [sel, h], mul_one]
    calc
      _ = z a (a i).2.2 ^ 2 * (amp a i ^ 2 * x i ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (row_coord _ _) (by positivity)
  · simp [sel, h, amp, entry, hit]

theorem lower_top (S : Finset (Fin d)) (hS : S.card ≤ m) (z : Space d m L) :
    (∑ i ∈ S, synth z i ^ 2) ≤ 2 * ‖z‖ ^ 2 := by
  let x := synth z
  have hp : (∑ i ∈ S, x i ^ 2) = ∑ a, ∑ i ∈ S, x i * (amp a i * z a (a i).2.2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← synth_amp, sq]
  have hq : (∑ a : Draw d m L, picked S a * ∑ i ∈ S, amp a i ^ 2 * x i ^ 2) ≤
      2 * (∑ i ∈ S, x i ^ 2) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (pick_bound S hS i) (sq_nonneg _)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun a _ => sq_nonneg ‖z a‖)
    (fun a _ => mul_nonneg (Finset.sum_nonneg (s := S) fun i _ => sel_nn (a i))
      (Finset.sum_nonneg (s := S) fun i _ => mul_nonneg (sq_nonneg (amp a i)) (sq_nonneg (x i))))
    (fun a _ => pick_cauchy S z x a)
  rw [← hp, ← PiLp.norm_sq_eq_of_L2] at h
  apply cancel_energy (by positivity) (by positivity)
  exact h.trans ((mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans_eq (by ring))

end RandomRow

theorem makeCell (N : ℕ) (l : Level N) (t : Time N) : Nonempty (Cell N l t) := by
  let : NeZero (width t) := ⟨by unfold width; positivity⟩
  let : NeZero (len l) := ⟨by cases l <;> simp [len]⟩
  refine ⟨{
    J := RandomRow.analysisMap (width t) (len l)
    B := RandomRow.synth
    inverse := RandomRow.left_inverse
    lower := ?_
    upper := RandomRow.fourth_bound
    contract := RandomRow.contraction
    sparse := RandomRow.one_coord
  }⟩
  intro z
  obtain ⟨S, hS, hs⟩ := top_chosen (width t) (RandomRow.synth z)
  rw [hs, eu]
  linarith only [RandomRow.lower_top S hS z, RandomRow.lower_eu z, sq_nonneg ‖z‖]

theorem makeRows (N : ℕ) : Nonempty (Rows N) := rowsExist (makeCell N)

namespace Dyadic

abbrev Op (N : ℕ) := Module.End ℝ (Signal N)

def shift : Op N where
  toFun := nextVal
  map_add' := by
    intro x y
    funext t
    simp only [Pi.add_apply, nextVal]
    split <;> simp
  map_smul' := by
    intro c x
    funext t
    simp only [Pi.smul_apply, nextVal, RingHom.id_apply]
    split <;> simp

theorem shift_apply (x : Signal N) (t : Time N) : shift x t = nextVal x t := rfl

theorem shift_pow (s : ℕ) (x : Signal N) (t : Time N) :
    (shift ^ s) x t = if h : t.val + s < times N then x ⟨t.val + s,h⟩ else 0 := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply, shift_apply, nextVal]
    split
    · rw [ih]
      simp only [Nat.add_assoc, Nat.add_comm 1 s]
    · rw [dif_neg (by omega)]

def mean (L : ℕ) : Op N :=
  (L : ℝ)⁻¹ • ∑ s ∈ Finset.range L, shift ^ (L+s)

theorem mean_apply (L : ℕ) (x : Signal N) :
    mean L x = (L : ℝ)⁻¹ • ∑ s ∈ Finset.range L, (shift ^ (L+s)) x := by
  rw [mean, LinearMap.smul_apply, LinearMap.sum_apply]

theorem mean_one : mean 1 = (shift : Op N) := by simp [mean]

theorem mean_end : mean (times N) = (0 : Op N) := by
  apply LinearMap.ext
  intro x
  rw [mean_apply]
  have h : ∀ s, (shift ^ (times N+s)) x = 0 := by
    intro s
    funext t
    rw [shift_pow, dif_neg (by omega)]
    rfl
  simp [h]

def U : Level N → Op N
  | none => 1
  | some i => mean (2 ^ i.val)

def V : Level N → Op N
  | none => shift
  | some i => mean (2 ^ (i.val + 1))

def high (l : Level N) : Op N := U l - V l

def low (l : Level N) : Op N :=
  (3 : ℝ) • (U l + V l) - (2 : ℝ) • (U l * U l + U l * V l + V l * V l)

def poly (X : Op N) := (3 : ℝ) • (X * X) - (2 : ℝ) • (X * X * X)

theorem commute_mean {T : Op N} (h : Commute T shift) (L : ℕ) :
    Commute T (mean L) := by
  unfold mean
  exact (Commute.sum_right _ _ _ fun i _ => h.pow_right _).smul_right _

theorem commute_U {T : Op N} (h : Commute T shift) (l : Level N) : Commute T (U l) := by
  cases l
  · exact Commute.one_right _
  · exact commute_mean h _

theorem commute_V {T : Op N} (h : Commute T shift) (l : Level N) : Commute T (V l) := by
  cases l
  · exact h
  · exact commute_mean h _

theorem commute_high {T : Op N} (h : Commute T shift) (l : Level N) : Commute T (high l) :=
  (commute_U h l).sub_right (commute_V h l)

theorem commute_low {T : Op N} (h : Commute T shift) (l : Level N) : Commute T (low l) := by
  have u := commute_U h l
  have v := commute_V h l
  exact ((u.add_right v).smul_right _).sub_right
    ((((u.mul_right u).add_right (u.mul_right v)).add_right (v.mul_right v)).smul_right _)

theorem band (l : Level N) : low l * high l = poly (U l) - poly (V l) := by
  have h := commute_V (commute_U (Commute.refl shift) l).symm l
  have h₂ : (U l + V l) * (U l - V l) = U l * U l - V l * V l := by
    rw [add_mul, mul_sub, mul_sub, h.eq]
    abel
  have h₃ : (U l * U l + U l * V l + V l * V l) * (U l - V l) =
      U l * U l * U l - V l * V l * V l := by
    rw [add_mul, add_mul, mul_sub, mul_sub, mul_sub,
      mul_assoc (U l) (V l) (U l), ← h.eq, ← mul_assoc,
      mul_assoc (V l) (V l) (U l), ← h.eq, ← mul_assoc (V l) (U l), ← h.eq]
    abel
  rw [low, high, sub_mul, smul_mul_assoc, smul_mul_assoc, h₂, h₃, smul_sub, smul_sub]
  unfold poly
  abel

theorem telescope : (∑ l : Level N, low l * high l) = (1 : Op N) := by
  let f := fun i : ℕ => poly (mean (2 ^ i) : Op N)
  have h : (∑ i : Fin (N+1), (f i.val - f (i.val+1))) = f 0 - f (N+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)), Finset.sum_range_sub']
  simp only [band, Fintype.sum_option, U, V]
  change poly (1 : Op N) - poly shift + (∑ i : Fin (N+1), (f i.val - f (i.val+1))) = _
  rw [h]
  have hf : f 0 = poly shift := by simp [f, mean_one]
  have hz : f (N+1) = 0 := by
    change poly (mean (times N) : Op N) = _
    rw [mean_end]
    simp [poly]
  rw [hf, hz, sub_zero, sub_add_cancel]
  simp only [poly, one_mul]
  module

def analysis : Signal N →ₗ[ℝ] Grid N where
  toFun x l := high l x
  map_add' := by intro x y; funext l; exact map_add (high l) x y
  map_smul' := by intro a x; funext l; exact map_smul (high l) a x

def synthesis : Grid N →ₗ[ℝ] Signal N where
  toFun x := ∑ l, low l (x l)
  map_add' := by intro x y; simp [Finset.sum_add_distrib]
  map_smul' := by intro a x; simp [Finset.smul_sum]

theorem inverse (x : Signal N) : synthesis (analysis x) = x := by
  change (∑ l, (low l * high l) x) = x
  rw [← LinearMap.sum_apply, telescope, Module.End.one_apply]

theorem top_add (m : ℕ) (x y : Point N) :
    topRow m (x+y) ≤ topRow m x + topRow m y +
      2 * (Real.sqrt (topRow m x) * Real.sqrt (topRow m y)) := by
  obtain ⟨S,hS,he⟩ := top_chosen m (x+y)
  have hc := (Real.sum_mul_le_sqrt_mul_sqrt S x y).trans
    (mul_le_mul (Real.sqrt_le_sqrt (le_topRow x hS)) (Real.sqrt_le_sqrt (le_topRow y hS))
      (by positivity) (by positivity))
  rw [he]
  simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linarith only [hc, le_topRow x hS, le_topRow y hS]

def mass (w : Time N → ℕ) (x : Signal N) := ∑ t, topRow (w t) (x t)

theorem mass_nn (w : Time N → ℕ) (x : Signal N) : 0 ≤ mass w x :=
  Finset.sum_nonneg fun _ _ => top_nn _ _

def gauge (w : Time N → ℕ) : Seminorm ℝ (Signal N) :=
  Seminorm.ofSMulLE (fun x => Real.sqrt (mass w x))
    (by simp [mass, top_zero])
    (by
      intro x y
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have h := Finset.sum_le_sum (s := Finset.univ) fun t _ => top_add (w t) (x t) (y t)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
      have hc := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun t => top_nn (w t) (x t))
        (fun t => top_nn (w t) (y t))
      rw [add_sq, Real.sq_sqrt (mass_nn _ _), Real.sq_sqrt (mass_nn _ _)]
      simp only [mass, Pi.add_apply]
      linarith only [h,hc])
    (by
      intro c x
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (mass_nn _ _), Real.norm_eq_abs, sq_abs]
      unfold mass
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      obtain ⟨S,hS,he⟩ := top_chosen (w t) ((c • x) t)
      rw [he]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (le_topRow (x t) hS) (sq_nonneg _))

theorem gauge_sq (w : Time N → ℕ) (x : Signal N) : gauge w x ^ 2 = mass w x :=
  Real.sq_sqrt (mass_nn w x)

theorem gauge_shift (w : Time N → ℕ) (hw : Monotone w) (x : Signal N) :
    gauge w (shift x) ≤ gauge w x := by
  apply (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp
  rw [gauge_sq, gauge_sq]
  refine le_trans ?_ (sum_shift (fun t => topRow (w t) (x t)) (fun t => top_nn _ _))
  refine Finset.sum_le_sum fun t _ => ?_
  rw [shift_apply, nextVal]
  split
  · rename_i h
    obtain ⟨S,hS,he⟩ := top_chosen (w t) (x ⟨t.val+1,h⟩)
    rw [he]
    exact le_topRow _ (hS.trans (hw (show t ≤ (⟨t.val+1,h⟩ : Time N) from Nat.le_succ _)))
  · rw [top_zero]

def hard : Seminorm ℝ (Signal N) := gauge width

def soft : Seminorm ℝ (Signal N) := gauge (fun _ => dim N)

theorem hard_shift (x : Signal N) : hard (shift x) ≤ hard x :=
  gauge_shift _ (fun _ _ h => Nat.pow_le_pow_right (by decide) h) x

theorem soft_shift (x : Signal N) : soft (shift x) ≤ soft x :=
  gauge_shift _ (fun _ _ _ => le_rfl) x

theorem hard_sq (x : Signal N) : hard x ^ 2 = ∑ t, topRow (width t) (x t) :=
  gauge_sq _ x

theorem soft_sq (x : Signal N) : soft x ^ 2 = ∑ t, eu (x t) := by
  rw [soft, gauge_sq]
  refine Finset.sum_congr rfl fun t _ => le_antisymm ?_ ?_
  · obtain ⟨S,_,he⟩ := top_chosen (dim N) (x t)
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  · exact le_topRow _ (by simp [Coord])

def delta : Op N := 1 - shift

theorem delta_apply (x : Signal N) : delta x = x - shift x := rfl

theorem mean_delta (L : ℕ) (x : Signal N) :
    delta (mean L x) = (L : ℝ)⁻¹ • ((shift ^ L) x - (shift ^ (L+L)) x) := by
  rw [mean_apply, map_smul, map_sum]
  have he (s : ℕ) : delta ((shift ^ (L+s)) x) =
      (shift ^ (L+s)) x - (shift ^ (L+(s+1))) x := by
    rw [delta_apply, ← Nat.add_assoc, pow_succ', Module.End.mul_apply]
  simp only [he]
  rw [Finset.sum_range_sub' (fun s => (shift ^ (L+s)) x), Nat.add_zero]

theorem len_pos (l : Level N) : 0 < (len l : ℝ) := by
  cases l <;> simp [len]

variable (p : Seminorm ℝ (Signal N)) (hp : ∀ x, p (shift x) ≤ p x)

theorem p_sum {I : Type} (S : Finset I) (x : I → Signal N) :
    p (∑ i ∈ S, x i) ≤ ∑ i ∈ S, p (x i) :=
  Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) S x

theorem p_avg {L : ℕ} (hL : 0 < L) (x : ℕ → Signal N) (a : ℝ)
    (ha : ∀ s, s < L → p (x s) ≤ a) :
    p ((L : ℝ)⁻¹ • ∑ s ∈ Finset.range L, x s) ≤ a := by
  rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (p_sum p _ _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.range L) fun i hi => ha i (Finset.mem_range.mp hi)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

include hp

theorem power_bound (s : ℕ) (x : Signal N) : p ((shift ^ s) x) ≤ p x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (hp _).trans ih

theorem power_diff (s : ℕ) (x : Signal N) :
    p (x - (shift ^ s) x) ≤ s * p (delta x) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have he : x - (shift ^ (s+1)) x = (x - (shift ^ s) x) + (shift ^ s) (delta x) := by
      rw [delta_apply, map_sub, pow_succ, Module.End.mul_apply]
      abel
    rw [he, Nat.cast_succ, add_mul, one_mul]
    exact (map_add_le_add p _ _).trans (add_le_add ih (power_bound p hp s _))

theorem mean_bound {L : ℕ} (hL : 0 < L) (x : Signal N) : p (mean L x) ≤ p x := by
  rw [mean_apply]
  exact p_avg p hL _ _ fun _ _ => power_bound p hp _ _

theorem mean_diff {L : ℕ} (hL : 0 < L) (x : Signal N) :
    p (x - mean L x) ≤ 2 * L * p (delta x) := by
  have he : x - mean L x = (L : ℝ)⁻¹ • ∑ s ∈ Finset.range L, (x - (shift ^ (L+s)) x) := by
    rw [mean_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ (by positivity)]
  rw [he]
  refine p_avg p hL _ _ fun s hs => (power_diff p hp (L+s) x).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show L + s ≤ 2 * L by omega))
    (apply_nonneg _ _)

theorem mean_smooth {L : ℕ} (hL : 0 < L) (x : Signal N) :
    (L : ℝ) * p (delta (mean L x)) ≤ 2 * p x := by
  rw [mean_delta, map_smul_eq_mul, Real.norm_of_nonneg (by positivity),
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, two_mul]
  exact (map_sub_le_add p _ _).trans
    (add_le_add (power_bound p hp L x) (power_bound p hp (L+L) x))

theorem U_bound (l : Level N) (x : Signal N) : p (U l x) ≤ p x := by
  cases l
  · exact le_rfl
  · exact mean_bound p hp (by positivity) x

theorem V_bound (l : Level N) (x : Signal N) : p (V l x) ≤ p x := by
  cases l
  · exact hp x
  · exact mean_bound p hp (by positivity) x

theorem U_diff (l : Level N) (x : Signal N) :
    p (x - U l x) ≤ 2 * len l * p (delta x) := by
  cases l
  · simp [U,len,apply_nonneg]
  · exact mean_diff p hp (by positivity) x

theorem V_diff (l : Level N) (x : Signal N) :
    p (x - V l x) ≤ 4 * len l * p (delta x) := by
  cases l with
  | none =>
    change p (delta x) ≤ _ * _ * _
    simp only [len,Nat.cast_one]
    linarith [apply_nonneg p (delta x)]
  | some i =>
    have h := mean_diff p hp (L := 2 ^ (i.val+1)) (by positivity) x
    simp only [V,len]
    simp only [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at h ⊢
    linarith only [h]

theorem U_smooth (l : Level N) (x : Signal N) :
    (len l : ℝ) * p (delta (U l x)) ≤ 2 * p x := by
  cases l
  · simp only [U, len, Nat.cast_one, one_mul, Module.End.one_apply, delta_apply, two_mul]
    exact (map_sub_le_add p _ _).trans (add_le_add le_rfl (hp x))
  · rename_i i
    exact mean_smooth p hp (L := 2 ^ i.val) (by positivity) x

theorem V_smooth (l : Level N) (x : Signal N) :
    (len l : ℝ) * p (delta (V l x)) ≤ 2 * p x := by
  cases l with
  | none =>
    simp only [V, len, Nat.cast_one, one_mul, delta_apply, two_mul]
    exact (map_sub_le_add p _ _).trans (add_le_add (hp x) ((hp _).trans (hp x)))
  | some i =>
    refine le_trans ?_ (mean_smooth p hp (L := 2 ^ (i.val+1)) (by positivity) x)
    simp only [len, V]
    refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ i.val)

omit hp

theorem combine (x y a b c : Signal N) :
    p ((3 : ℝ) • (x + y) - (2 : ℝ) • (a + b + c)) ≤
      3 * (p x + p y) + 2 * (p a + p b + p c) := by
  refine (map_sub_le_add p _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [map_add_le_add p x y, map_add_le_add p a b, map_add_le_add p (a+b) c]

theorem combine_diff (x y a b c z : Signal N) :
    p ((3 : ℝ) • (x + y) - (2 : ℝ) • (a + b + c)) ≤
      3 * (p (z-x) + p (z-y)) + 2 * (p (z-a) + p (z-b) + p (z-c)) := by
  have he : (3 : ℝ) • (x+y) - (2 : ℝ) • (a+b+c) =
      -((3 : ℝ) • ((z-x)+(z-y)) - (2 : ℝ) • ((z-a)+(z-b)+(z-c))) := by module
  rw [he, map_neg_eq_map]
  exact combine _ _ _ _ _ _

theorem low_apply (l : Level N) (x : Signal N) :
    low l x = (3 : ℝ) • (U l x + V l x) -
      (2 : ℝ) • (U l (U l x) + U l (V l x) + V l (V l x)) := rfl

include hp

theorem high_bound (l : Level N) (x : Signal N) : p (high l x) ≤ 2 * p x := by
  rw [two_mul]
  exact (map_sub_le_add p (U l x) (V l x)).trans (add_le_add (U_bound p hp _ _) (V_bound p hp _ _))

theorem low_bound (l : Level N) (x : Signal N) : p (low l x) ≤ 12 * p x := by
  rw [low_apply]
  refine (combine p _ _ _ _ _).trans ?_
  linarith only [U_bound p hp l x, V_bound p hp l x, U_bound p hp l (U l x),
    U_bound p hp l (V l x), V_bound p hp l (V l x)]

theorem high_smooth (l : Level N) (x : Signal N) :
    (len l : ℝ) * p (delta (high l x)) ≤ 4 * p x := by
  rw [high, LinearMap.sub_apply, map_sub]
  refine (mul_le_mul_of_nonneg_left (map_sub_le_add p _ _) (len_pos l).le).trans ?_
  linarith only [U_smooth p hp l x, V_smooth p hp l x]

theorem low_smooth (l : Level N) (x : Signal N) :
    (len l : ℝ) * p (delta (low l x)) ≤ 24 * p x := by
  rw [low_apply, map_sub, map_smul, map_smul, map_add, map_add, map_add]
  refine (mul_le_mul_of_nonneg_left (combine p _ _ _ _ _) (len_pos l).le).trans ?_
  linarith only [U_smooth p hp l x, V_smooth p hp l x, U_smooth p hp l (U l x),
    U_smooth p hp l (V l x), V_smooth p hp l (V l x), U_bound p hp l x, V_bound p hp l x]

theorem high_diff (l : Level N) (x : Signal N) :
    p (high l x) ≤ 6 * len l * p (delta x) := by
  have he : high l x = (x - V l x) - (x - U l x) := by
    rw [high, LinearMap.sub_apply]
    abel
  rw [he]
  refine (map_sub_le_add p _ _).trans ?_
  linarith only [U_diff p hp l x, V_diff p hp l x]

omit hp in
theorem prod_diff (T : Op N) (h : ∀ x, p (T x) ≤ p x) (x y : Signal N) :
    p (x - T y) ≤ p (x - T x) + p (x - y) := by
  have he : x - T y = x - T x + T (x - y) := by rw [map_sub]; abel
  rw [he]
  exact (map_add_le_add p _ _).trans (add_le_add le_rfl (h _))

theorem low_diff (l : Level N) (x : Signal N) :
    p (low l x) ≤ 54 * len l * p (delta x) := by
  rw [low_apply]
  refine (combine_diff p _ _ _ _ _ x).trans ?_
  linarith only [U_diff p hp l x, V_diff p hp l x,
    prod_diff p (U l) (U_bound p hp l) x (U l x),
    prod_diff p (U l) (U_bound p hp l) x (V l x),
    prod_diff p (V l) (V_bound p hp l) x (V l x)]

def bandMap (l k : Level N) : Op N := high l * low k

omit hp in
theorem band_swap (l k : Level N) (x : Signal N) : bandMap l k x = low k (high l x) := by
  rw [bandMap, (commute_low (commute_high (Commute.refl shift) l).symm k).eq,
    Module.End.mul_apply]

theorem band_lt (l k : Level N) (x : Signal N) :
    (len k : ℝ) * p (bandMap l k x) ≤ 144 * len l * p x := by
  refine (mul_le_mul_of_nonneg_left (high_diff p hp l (low k x)) (len_pos k).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (low_smooth p hp k x) (len_pos l).le]

theorem band_gt (l k : Level N) (x : Signal N) :
    (len l : ℝ) * p (bandMap l k x) ≤ 216 * len k * p x := by
  rw [band_swap]
  refine (mul_le_mul_of_nonneg_left (low_diff p hp k (high l x)) (len_pos l).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (high_smooth p hp l x) (len_pos k).le]

theorem band_smooth_l (l k : Level N) (x : Signal N) :
    (len l : ℝ) * p (delta (bandMap l k x)) ≤ 48 * p x := by
  refine (high_smooth p hp l (low k x)).trans ?_
  linarith only [low_bound p hp k x]

theorem band_smooth_k (l k : Level N) (x : Signal N) :
    (len k : ℝ) * p (delta (bandMap l k x)) ≤ 48 * p x := by
  rw [band_swap]
  refine (low_smooth p hp k (high l x)).trans ?_
  linarith only [high_bound p hp l x]

omit hp

def expo : Level N → ℕ
  | none => 0
  | some i => i.val

def gap (l k : Level N) := (expo l - expo k) + (expo k - expo l)

def wt (l k : Level N) : ℝ := (3/4 : ℝ) ^ gap l k

def ratio (l k : Level N) : ℝ := (2 : ℝ) ^ gap l k

theorem wt_nn (l k : Level N) : 0 ≤ wt l k := by unfold wt; positivity

theorem wt_symm (l k : Level N) : wt l k = wt k l := by
  unfold wt gap
  rw [Nat.add_comm]

theorem geom0 (n : ℕ) : (∑ i : Fin n, (3/4 : ℝ) ^ i.val) ≤ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, pow_succ, ← Finset.sum_mul]
    linarith

theorem geom_row (n i : ℕ) :
    (∑ j : Fin n, (3/4 : ℝ) ^ (i - j.val + (j.val - i))) ≤ 8 - 4 * (3/4 : ℝ) ^ i := by
  induction i generalizing n with
  | zero =>
    simpa [show (8 : ℝ) - 4 = 4 by norm_num] using geom0 n
  | succ i ih =>
    cases n with
    | zero =>
      have h := ih 0
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h ⊢
      rw [pow_succ]
      linarith
    | succ n =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_succ, Fin.val_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
        Nat.zero_sub, Nat.add_zero, pow_succ]
      linarith only [ih n, show 0 ≤ (3/4 : ℝ)^i by positivity]

theorem wt_row (l : Level N) : (∑ k, wt l k) ≤ 9 := by
  rw [Fintype.sum_option]
  change (3/4 : ℝ) ^ (expo l - 0 + (0 - expo l)) +
    (∑ j : Fin (N+1), (3/4 : ℝ) ^ (expo l - j.val + (j.val - expo l))) ≤ _
  rw [Nat.sub_zero, Nat.zero_sub, Nat.add_zero]
  linarith only [geom_row (N+1) (expo l), show 0 ≤ (3/4 : ℝ) ^ expo l by positivity]

theorem wt_col (k : Level N) : (∑ l, wt l k) ≤ 9 := by
  simp_rw [fun l => wt_symm l k]
  exact wt_row k

theorem ratio_ge (l k : Level N) : 1 ≤ ratio l k := by
  unfold ratio
  exact one_le_pow₀ (by norm_num)

theorem ratio_wt (l k : Level N) : 1 ≤ ratio l k * wt l k ^ 2 := by
  unfold ratio wt
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
  exact one_le_pow₀ (by norm_num)

theorem len_exp (l : Level N) : (len l : ℝ) = 2 ^ expo l := by
  cases l <;> simp [len,expo]

theorem len_ge (l : Level N) : 1 ≤ (len l : ℝ) := by
  rw [len_exp]
  exact one_le_pow₀ (by norm_num)

theorem ratio_cases (l k : Level N) :
    (len l : ℝ) = ratio l k * len k ∨ (len k : ℝ) = ratio l k * len l := by
  rw [len_exp, len_exp, ratio, ← pow_add, ← pow_add]
  unfold gap
  by_cases h : expo k ≤ expo l
  · left
    congr 1
    omega
  · right
    congr 1
    omega

theorem len_compare (l k : Level N) : Real.sqrt (len k : ℝ) ≤
    ratio l k * Real.sqrt (len l : ℝ) := by
  have hr := ratio_ge l k
  have hh : (len k : ℝ) ≤ ratio l k * len l := by
    rcases ratio_cases l k with h|h
    · rw [h]
      have h' := le_mul_of_one_le_left (len_pos k).le hr
      exact h'.trans (le_mul_of_one_le_left ((len_pos k).le.trans h') hr)
    · exact h.le
  have hp : 0 ≤ ratio l k := by linarith
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow, Real.sq_sqrt (len_pos l).le]
  exact ⟨by positivity, hh.trans (mul_le_mul_of_nonneg_right
    (by nlinarith : ratio l k ≤ ratio l k ^ 2) (len_pos l).le)⟩

include hp

theorem ratio_band (l k : Level N) (x : Signal N) :
    ratio l k * p (bandMap l k x) ≤ 216 * p x := by
  rcases ratio_cases l k with h|h
  · have he := band_gt p hp l k x
    rw [h] at he
    apply le_of_mul_le_mul_left _ (len_pos k)
    linarith only [he]
  · have he := band_lt p hp l k x
    rw [h] at he
    apply le_of_mul_le_mul_left _ (len_pos l)
    linarith only [he, mul_nonneg (len_pos l).le (apply_nonneg p x)]

theorem ratio_delta (l k : Level N) (x : Signal N) :
    ratio l k * p (delta (bandMap l k x)) ≤ 216 * p x := by
  have hr : 0 ≤ ratio l k := le_trans zero_le_one (ratio_ge l k)
  have h : ratio l k * p (delta (bandMap l k x)) ≤ 48 * p x := by
    rcases ratio_cases l k with h|h
    · refine le_trans ?_ (band_smooth_l p hp l k x)
      rw [h]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hr (len_ge k)) (apply_nonneg _ _)
    · refine le_trans ?_ (band_smooth_k p hp l k x)
      rw [h]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hr (len_ge l)) (apply_nonneg _ _)
  linarith only [h, apply_nonneg p x]

omit hp

theorem wt_convert (l k : Level N) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : ratio l k * a ≤ 216 * b) (h₂ : d * a ≤ 216 * c * b) (hd : 0 ≤ d) :
    a ^ 2 * d ≤ wt l k ^ 2 * (46656 * (b ^ 2 * c)) := by
  have hr := ratio_ge l k
  apply le_of_mul_le_mul_left _ (show 0 < ratio l k by linarith)
  have h := mul_le_mul h₁ h₂ (mul_nonneg hd ha) (by positivity)
  have hw := mul_le_mul_of_nonneg_right (ratio_wt l k) (show 0 ≤ 46656 * (b ^ 2 * c) by positivity)
  linarith only [h, hw]

theorem coeff_hard (l k : Level N) (x : Signal N) :
    hard (bandMap l k x) ^ 2 ≤ wt l k ^ 2 * (46656 * hard x ^ 2) := by
  have h := ratio_band hard hard_shift l k x
  have h' := (le_mul_of_one_le_left (apply_nonneg hard (bandMap l k x)) (ratio_ge l k)).trans h
  simpa using wt_convert l k (apply_nonneg _ _) (apply_nonneg _ _) zero_le_one h
    (d := 1) (by simpa using h') zero_le_one

theorem coeff_soft (l k : Level N) (x : Signal N) :
    soft (bandMap l k x) ^ 2 / Real.sqrt (len l : ℝ) ≤
    wt l k ^ 2 * (46656 * (soft x ^ 2 / Real.sqrt (len k : ℝ))) := by
  have h := ratio_band soft soft_shift l k x
  have hl := Real.sqrt_pos.mpr (len_pos l)
  have hk := Real.sqrt_pos.mpr (len_pos k)
  have h' := mul_le_mul_of_nonneg_right (len_compare l k) (apply_nonneg soft (bandMap l k x))
  have hh := wt_convert l k (apply_nonneg _ _) (apply_nonneg _ _) hl.le h (d := Real.sqrt (len k : ℝ))
    (by linarith only [h', mul_le_mul_of_nonneg_right h hl.le]) hk.le
  field_simp
  linarith only [hh]

theorem coeff_delta (l k : Level N) (x : Signal N) :
    soft (delta (bandMap l k x)) ^ 2 ≤
      wt l k ^ 2 * (46656 * (soft x ^ 2 / Real.sqrt (len k : ℝ))) := by
  have h := ratio_delta soft soft_shift l k x
  have hk := Real.sqrt_pos.mpr (len_pos k)
  have hc : Real.sqrt (len k : ℝ) ≤ (len k : ℝ) := by
    exact Real.sqrt_le_iff.mpr ⟨(len_pos k).le, by nlinarith [len_ge k]⟩
  have h' := (mul_le_mul_of_nonneg_right hc (apply_nonneg soft (delta (bandMap l k x)))).trans
    (band_smooth_k soft soft_shift l k x)
  have hh := wt_convert l k (apply_nonneg _ _) (apply_nonneg _ _) zero_le_one h
    (d := Real.sqrt (len k : ℝ)) (by linarith only [h', apply_nonneg soft x]) hk.le
  field_simp
  linarith only [hh]

theorem schur (y : Level N → Level N → ℝ) (f : Level N → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hy : ∀ l k, y l k ^ 2 ≤ wt l k ^ 2 * (46656 * f k)) :
    (∑ l, (∑ k, y l k) ^ 2) ≤ 4000000 * ∑ k, f k := by
  calc
    _ ≤ ∑ l, 9 * ∑ k, wt l k * (46656 * f k) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun k _ => wt_nn l k) (fun k _ => mul_nonneg (wt_nn l k)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 46656) (hf k)))
        (r := y l) (fun k _ => by rw [← mul_assoc, ← sq]; exact hy l k)
      refine h.trans (mul_le_mul_of_nonneg_right (wt_row l) ?_)
      exact Finset.sum_nonneg fun k _ => mul_nonneg (wt_nn l k) (mul_nonneg (by norm_num) (hf k))
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Finset.sum_mul]
      linarith only [mul_le_mul_of_nonneg_right (wt_col k) (hf k), hf k]

theorem project_apply (x : Grid N) (l : Level N) :
    analysis (synthesis x) l = ∑ k, bandMap l k (x k) := by
  change high l (∑ k, low k (x k)) = _
  rw [map_sum]
  rfl

theorem estimate_top (x : Grid N) :
    topSum (analysis (synthesis x)) ≤ 4000000 * topSum x := by
  have h := schur (fun l k => hard (bandMap l k (x k))) (fun k => hard (x k) ^ 2)
    (fun _ => sq_nonneg _) (fun l k => coeff_hard l k (x k))
  unfold topSum
  simp_rw [← hard_sq, project_apply]
  refine le_trans ?_ h
  refine Finset.sum_le_sum fun l _ => ?_
  exact (sq_le_sq₀ (apply_nonneg _ _) (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)).mpr
    (p_sum hard _ _)

def scale (l : Level N) := Real.sqrt (Real.sqrt (len l : ℝ))

theorem scale_sq (l : Level N) (a : ℝ) :
    (a / scale l) ^ 2 = a ^ 2 / Real.sqrt (len l : ℝ) := by
  rw [scale, div_pow, Real.sq_sqrt (by positivity)]

theorem base_eq (x : Grid N) : baseSum x = ∑ k, soft (x k) ^ 2 / Real.sqrt (len k : ℝ) := by
  simp only [baseSum, soft_sq, Finset.sum_div]

theorem estimate_base (x : Grid N) :
    baseSum (analysis (synthesis x)) ≤ 4000000 * baseSum x := by
  rw [base_eq, base_eq]
  have h := schur (fun l k => soft (bandMap l k (x k)) / scale l)
    (fun k => soft (x k) ^ 2 / Real.sqrt (len k : ℝ))
    (fun _ => by positivity) (fun l k => by rw [scale_sq]; exact coeff_soft l k (x k))
  refine le_trans ?_ h
  refine Finset.sum_le_sum fun l _ => ?_
  rw [project_apply, ← Finset.sum_div, scale_sq]
  exact div_le_div_of_nonneg_right
    ((sq_le_sq₀ (apply_nonneg _ _) (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)).mpr
      (p_sum soft _ _)) (by positivity)

theorem estimate_diff (x : Grid N) :
    diffSum (analysis (synthesis x)) ≤ 4000000 * baseSum x := by
  rw [base_eq]
  have h := schur (fun l k => soft (delta (bandMap l k (x k))))
    (fun k => soft (x k) ^ 2 / Real.sqrt (len k : ℝ))
    (fun _ => by positivity) (fun l k => coeff_delta l k (x k))
  refine le_trans ?_ h
  refine Finset.sum_le_sum fun l _ => ?_
  change (∑ t, eu (delta (analysis (synthesis x) l) t)) ≤ _
  rw [← soft_sq, project_apply, map_sum]
  exact (sq_le_sq₀ (apply_nonneg _ _) (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)).mpr
    (p_sum soft _ _)

theorem estimate (x : Grid N) :
    smooth (analysis (synthesis x)) ≤ 1000000000 * size x := by
  have ht : 0 ≤ topSum x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => top_nn _ _
  have hb : 0 ≤ baseSum x := by rw [base_eq]; positivity
  unfold smooth size
  linarith only [ht, hb, estimate_top x, estimate_base x, estimate_diff x]

def flat (x : Point N) : Signal N := fun _ => x

def gain (n L t : ℕ) : ℝ := (L : ℝ)⁻¹ * (min L (n - (t + L)) : ℕ)

theorem gain_flat (x : Point N) (L : ℕ) (t : Time N) :
    mean L (flat x) t = gain (times N) L t.val • x := by
  have hf : (Finset.range L).filter (fun s => t.val + (L+s) < times N) =
      Finset.range (min L (times N - (t.val + L))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    omega
  have he (s : ℕ) : (shift ^ (L+s)) (flat x) t =
      if t.val + (L+s) < times N then x else 0 := by
    rw [shift_pow]
    split <;> rfl
  rw [mean_apply, Pi.smul_apply, Finset.sum_apply]
  simp only [he]
  rw [← Finset.sum_filter, hf, Finset.sum_const, Finset.card_range, gain, mul_smul,
    Nat.cast_smul_eq_nsmul]

def response : Level N → ℕ → ℝ
  | none, t => 1 - gain (times N) 1 t
  | some i, t => gain (times N) (2 ^ i.val) t - gain (times N) (2 ^ (i.val+1)) t

theorem high_flat (x : Point N) (l : Level N) (t : Time N) :
    analysis (flat x) l t = response l t.val • x := by
  change (U l (flat x) - V l (flat x)) t = _
  rw [Pi.sub_apply]
  cases l with
  | none =>
    rw [U, V, ← mean_one, gain_flat, response, sub_smul, one_smul]
    rfl
  | some i =>
    rw [U, V, gain_flat, gain_flat, response, sub_smul]

theorem gain_range (n L t : ℕ) : 0 ≤ gain n L t ∧ gain n L t ≤ 1 := by
  unfold gain
  constructor
  · positivity
  · by_cases h : L = 0
    · simp [h]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact_mod_cast min_le_left _ _

theorem response_bound (l : Level N) (t : ℕ) : response l t ^ 2 ≤ 1 := by
  have h : -1 ≤ response l t ∧ response l t ≤ 1 := by
    cases l with
    | none =>
      rw [response]
      constructor <;> linarith [gain_range (times N) 1 t]
    | some i =>
      rw [response]
      constructor <;> linarith [gain_range (times N) (2^i.val) t,
        gain_range (times N) (2^(i.val+1)) t]
  nlinarith [h.1,h.2]

theorem gain_full {n L t : ℕ} (hL : 0 < L) (h : t + 2 * L ≤ n) : gain n L t = 1 := by
  rw [gain, min_eq_left (by omega), inv_mul_cancel₀ (by positivity)]

theorem response_zero (l : Level N) (t : ℕ) (h : t + 4 * len l ≤ times N) :
    response l t = 0 := by
  cases l with
  | none =>
    simp only [len] at h
    rw [response, gain_full (by decide) (by omega), sub_self]
  | some i =>
    simp only [len] at h
    rw [response, pow_succ, gain_full (by positivity) (by omega),
      gain_full (by positivity) (by omega), sub_self]

def power (l : Level N) := ∑ t : Time N, response l t.val ^ 2

theorem power_le (l : Level N) : power l ≤ 4 * len l := by
  unfold power
  rw [Fin.sum_univ_eq_sum_range (fun i => response l i ^ 2), ← Finset.sum_range_reflect]
  let m := min (times N) (4 * len l)
  have hm : m ≤ times N := min_le_left _ _
  have he : ∑ i ∈ Finset.range (times N), response l (times N-1-i) ^ 2 =
      ∑ i ∈ Finset.range m, response l (times N-1-i) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.range_mono hm)
    intro i hi hi'
    rw [Finset.mem_range] at hi hi'
    have h : times N - 1 - i + 4 * len l ≤ times N := by unfold m at hi'; omega
    rw [response_zero _ _ h]
    norm_num
  rw [he]
  refine (Finset.sum_le_sum fun i _ => response_bound l (times N-1-i)).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast (show m ≤ 4 * len l from min_le_right _ _)

def last : Level N := some (Fin.last N)

theorem response_last (t : ℕ) :
    response (last : Level N) t = ((2 ^ N : ℕ) : ℝ)⁻¹ * ((2 ^ N - t : ℕ) : ℝ) := by
  simp only [last, response, Fin.val_last, times, gain, pow_succ]
  rw [show 2^N * 2 - (t + 2^N * 2) = (0 : ℕ) by omega,
    show 2^N * 2 - (t + 2^N) = 2^N - t by omega,
    min_eq_right (Nat.sub_le _ _)]
  simp

theorem squares_lower (L : ℕ) :
    (L : ℝ) ^ 3 ≤ 3 * ∑ i ∈ Finset.range L, ((L - i : ℕ) : ℝ) ^ 2 := by
  have h : ∑ i ∈ Finset.range L, ((L - i : ℕ) : ℝ) ^ 2 =
      ∑ i ∈ Finset.range L, ((i : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun i => ((i : ℝ) + 1)^2)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show L - i = L - 1 - i + 1 by omega, Nat.cast_add, Nat.cast_one]
  rw [h]
  clear h
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith only [ih, Nat.cast_nonneg (α := ℝ) L]

theorem last_lower : (times N : ℝ) ≤ 6 * power (last : Level N) := by
  let L := 2 ^ N
  have hL : 0 < (L : ℝ) := by unfold L; positivity
  have he : times N = L * 2 := pow_succ _ _
  have hp : power (last : Level N) =
      (L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range (times N), ((L - i : ℕ) : ℝ) ^ 2 := by
    unfold power
    rw [Fin.sum_univ_eq_sum_range (fun i => response (last : Level N) i ^ 2)]
    simp only [response_last, mul_pow, ← Finset.mul_sum, L]
  have hs : (∑ i ∈ Finset.range L, ((L - i : ℕ) : ℝ) ^ 2) ≤
      ∑ i ∈ Finset.range (times N), ((L - i : ℕ) : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _
  rw [hp, he, Nat.cast_mul, Nat.cast_ofNat]
  rw [he] at hs
  field_simp
  linarith only [squares_lower L, hs]

def spike (i : Coord N) : Point N := fun j => if i = j then 1 else 0

def wave (i : Coord N) := flat (spike i)

theorem wave_sparse (i : Coord N) (l : Level N) (t : Time N) (j : Coord N) (h : j ≠ i) :
    analysis (wave i) l t j = 0 := by
  simp [wave, high_flat, spike, Ne.symm h]

theorem wave_large (i : Coord N) :
    (times N : ℝ) ≤ 6 * ∑ l, ∑ t, eu (analysis (wave i) l t) := by
  have he (l : Level N) (t : Time N) : eu (analysis (wave i) l t) = response l t.val ^ 2 := by
    rw [wave, high_flat, eu, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [spike]
    · intro j _ hj
      simp [spike, Ne.symm hj]
  simp only [he]
  refine last_lower.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Finset.single_le_sum (f := power) (fun _ _ => by unfold power; positivity)
    (Finset.mem_univ _)

def signsVec (s : Signs (dim N)) : Point N := fun j => if s j then 1 else -1

theorem signed_wave (s : Signs (dim N)) :
    signed (wave (N := N)) s = flat (signsVec (N := N) s) := by
  funext t j
  simp only [signed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wave, flat, spike, signsVec]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    simp [hi]

theorem fourth_sign (s : Signs (dim N)) (l : Level N) (t : Time N) :
    (∑ j, analysis (signed wave s) l t j ^ 4) = (dim N : ℝ) * response l t.val ^ 4 ∧
    eu (analysis (signed wave s) l t) = (dim N : ℝ) * response l t.val ^ 2 := by
  have h (j : Coord N) : signsVec (N := N) s j ^ 2 = 1 ∧ signsVec (N := N) s j ^ 4 = 1 := by
    cases hj : s j <;> norm_num [signsVec, hj]
  rw [signed_wave, high_flat, eu]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, fun j => (h j).1,
    fun j => (h j).2, mul_one, Finset.sum_const, Finset.card_univ, Coord, Fintype.card_fin,
    nsmul_eq_mul, and_self]

theorem n_pos (N : ℕ) : 0 < (times N : ℝ) := by unfold times; positivity

theorem count_dim (t : Time N) : (width t : ℝ) * times N ≤ (dim N : ℝ) := by
  have hw : width t ≤ 2 ^ times N := Nat.pow_le_pow_right (by decide) t.isLt.le
  exact_mod_cast (show width t * times N ≤ dim N by
    rw [dim, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hw)

theorem root_dim (t : Time N) :
    Real.sqrt ((width t : ℝ) * dim N) ≤ (dim N : ℝ) / Real.sqrt (times N : ℝ) := by
  have hn := Real.sqrt_pos.mpr (n_pos N)
  rw [le_div_iff₀ hn]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (count_dim t) (Nat.cast_nonneg (α := ℝ) (dim N))]

theorem signed_le (s : Signs (dim N)) (l : Level N) :
    (∑ t, (Real.sqrt ((width t : ℝ) * ∑ j, analysis (signed wave s) l t j ^ 4) +
      2 * (eu (analysis (signed wave s) l t) / Real.sqrt (len l : ℝ)))) ≤
    ((dim N : ℝ) / Real.sqrt (times N : ℝ) + 2 * (dim N / Real.sqrt (len l : ℝ))) * power l := by
  rw [power, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [(fourth_sign s l t).1, (fourth_sign s l t).2, ← mul_assoc,
    Real.sqrt_mul (by positivity), show response l t.val ^ 4 = (response l t.val ^ 2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (root_dim t) (sq_nonneg _)) (le_of_eq (by ring))

theorem sum_len_aux (n : ℕ) :
    1 + (∑ i : Fin n, (2 : ℝ) ^ i.val) = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    linarith only [ih]

theorem sum_root_aux (n : ℕ) :
    1 + (∑ i : Fin n, Real.sqrt ((2 : ℝ) ^ i.val)) ≤
      4 * Real.sqrt ((2 : ℝ) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ, Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 ^ n)]
    have h : (5 : ℝ) ≤ 4 * Real.sqrt 2 := by
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith only [ih, mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg ((2:ℝ)^n))]

theorem sum_len (N : ℕ) : (∑ l : Level N, (len l : ℝ)) = times N := by
  simpa [Fintype.sum_option, len, times] using sum_len_aux (N+1)

theorem sum_root (N : ℕ) : (∑ l : Level N, Real.sqrt (len l : ℝ)) ≤
    4 * Real.sqrt (times N : ℝ) := by
  simpa [Fintype.sum_option, len, times] using sum_root_aux (N+1)

theorem small_sum (N : ℕ) :
    (∑ l : Level N, ((dim N : ℝ) / Real.sqrt (times N : ℝ) +
      2 * (dim N / Real.sqrt (len l : ℝ))) * power l) ≤
      50 * (dim N : ℝ) * Real.sqrt (times N : ℝ) := by
  have hroot (y : ℝ) (hy : 0 < y) : (dim N : ℝ) / Real.sqrt y * y = dim N * Real.sqrt y := by
    have hp := Real.sqrt_pos.mpr hy
    field_simp
    rw [Real.sq_sqrt hy.le]
  calc
    _ ≤ ∑ l : Level N, (4 * ((dim N : ℝ) / Real.sqrt (times N : ℝ)) * len l +
        8 * (dim N : ℝ) * Real.sqrt (len l : ℝ)) := by
      refine Finset.sum_le_sum fun l _ => ?_
      refine (mul_le_mul_of_nonneg_left (power_le l) (by positivity)).trans ?_
      linarith only [hroot _ (len_pos l)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_len]
      linarith only [hroot _ (n_pos N), mul_le_mul_of_nonneg_left (sum_root N)
        (Nat.cast_nonneg (α := ℝ) (dim N)), show 0 ≤ (dim N : ℝ) * Real.sqrt (times N : ℝ)
          by positivity]

theorem wave_small (s : Signs (dim N)) :
    fourth (analysis (signed wave s)) ≤ 50 * (dim N : ℝ) * Real.sqrt (times N : ℝ) :=
  (Finset.sum_le_sum (s := Finset.univ) fun l _ => signed_le s l).trans (small_sum N)

end Dyadic

theorem makeFilters (N : ℕ) : Nonempty (Filters N) :=
  ⟨{
    A := Dyadic.analysis
    R := Dyadic.synthesis
    inverse := Dyadic.inverse
    estimate := Dyadic.estimate
    wave := Dyadic.wave
    sparse := Dyadic.wave_sparse
    large := Dyadic.wave_large
    small := Dyadic.wave_small
  }⟩

theorem witness :
    ∃ P : X →L[ℝ] X, P.comp P = P ∧
      ¬ test2 (LinearMap.range P.toLinearMap) ∧ test3 (LinearMap.range P.toLinearMap) := by
  classical
  let r := fun n => Classical.choice (makeRows n)
  let f := fun n => Classical.choice (makeFilters n)
  have hf : family (fun n => project (r n) (f n)) := by
    intro n
    exact ⟨projectId (r n) (f n), projectBound (r n) (f n),
      fun _ x hx => blockThree (r n) (f n) x hx, blockBad (r n) (f n)⟩
  obtain ⟨Q, hQ, h₂, h₃⟩ := assemble _ hf
  obtain ⟨I, R, hi⟩ := retract
  obtain ⟨P, hP, ⟨e⟩⟩ := liftProjection Q hQ I R hi
  exact ⟨P, hP, fun h => h₂ (iso2 e.symm h), iso3 e h₃⟩

end MixedCounter

open MixedCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370769.main) := by
  intro h
  obtain ⟨P, hp, h₂, h₃⟩ := witness
  have hinf : ¬ FiniteDimensional ℝ (LinearMap.range P.toLinearMap) := by
    intro hfin
    exact h₂ finite2
  rcases @h 2 4 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) P hp hinf with hu | hu
  · exact h₂ (iso2 (Classical.choice hu) hilbert2)
  · exact ambientNot3 (iso3 (Classical.choice hu).symm h₃)
