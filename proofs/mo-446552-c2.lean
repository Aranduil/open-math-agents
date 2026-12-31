import OMAStatements.S_mo_446552_c2
import Mathlib

/-! Proof of mo-446552-c2. Each clamp keeps an `n`-Lipschitz value `n`-Lipschitz. A clamp to an
interval containing `f x` never moves the value away from `f x`; for large `n` every step after
the one for `(k, j)` with `x ∈ F k j` is such a clamp, and that step lands within `2/(k+1)`. -/

namespace OMA.P_mo_446552_c2
open OMA.S_mo_446552_c2 Filter Topology

/-- `n`-Lipschitz in the form used by the statement. -/
def Lip (n : ℕ) (h : ℝ → ℝ) : Prop := ∀ x y, |h x - h y| ≤ (n : ℝ) * |x - y|

lemma infDist_lip (s : Set ℝ) (x y : ℝ) :
    |Metric.infDist x s - Metric.infDist y s| ≤ |x - y| := by
  have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := s)
  have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := s)
  rw [Real.dist_eq] at h1 h2
  rw [abs_sub_comm y x] at h2
  rw [abs_le]; constructor <;> linarith

lemma step_lip (F : ℕ → ℕ → Set ℝ) (a : ℕ → ℕ → ℝ) (n k j : ℕ) (h : ℝ → ℝ) (hh : Lip n h) :
    Lip n (fun x => step F a n k j x (h x)) := by
  intro x y
  unfold step
  split_ifs with hne
  · set dx := Metric.infDist x (F k j)
    set dy := Metric.infDist y (F k j)
    have hd : |dx - dy| ≤ |x - y| := infDist_lip _ x y
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : |(a k j + (δ k + n * dx)) - (a k j + (δ k + n * dy))| ≤ n * |x - y| := by
      rw [show (a k j + (δ k + n * dx)) - (a k j + (δ k + n * dy)) = n * (dx - dy) by ring,
        abs_mul, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left hd hn
    have e2 : |(a k j - (δ k + n * dx)) - (a k j - (δ k + n * dy))| ≤ n * |x - y| := by
      rw [show (a k j - (δ k + n * dx)) - (a k j - (δ k + n * dy)) = -(n * (dx - dy)) by ring,
        abs_neg, abs_mul, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left hd hn
    have e3 := abs_max_sub_max_le_max (a k j - (δ k + n * dx)) (h x) (a k j - (δ k + n * dy)) (h y)
    have e4 := abs_min_sub_min_le_max (a k j + (δ k + n * dx))
      (max (a k j - (δ k + n * dx)) (h x)) (a k j + (δ k + n * dy))
      (max (a k j - (δ k + n * dy)) (h y))
    have e5 : max |a k j - (δ k + n * dx) - (a k j - (δ k + n * dy))| |h x - h y| ≤ n * |x - y| :=
      max_le e2 (hh x y)
    exact e4.trans (max_le e1 (e3.trans e5))
  · exact hh x y

lemma foldr_lip (F : ℕ → ℕ → Set ℝ) (a : ℕ → ℕ → ℝ) (E : ℕ → ℕ × ℕ) (n : ℕ) (l : List ℕ) :
    Lip n (fun x => l.foldr (fun i z => step F a n (E i).1 (E i).2 x z) 0) := by
  induction l with
  | nil => intro x y; simp only [List.foldr_nil, sub_self, abs_zero]; positivity
  | cons i l ih =>
    simp only [List.foldr_cons]
    exact step_lip F a n (E i).1 (E i).2 _ ih

lemma formula_lip (F : ℕ → ℕ → Set ℝ) (a : ℕ → ℕ → ℝ) (E : ℕ → ℕ × ℕ) (n : ℕ) :
    Continuous (formula F a E n) ∧
      ∀ x y, |formula F a E n x - formula F a E n y| ≤ (n : ℝ) * |x - y| := by
  have hL : Lip n (formula F a E n) := foldr_lip F a E n _
  refine ⟨?_, hL⟩
  have : LipschitzWith (n : NNReal) (formula F a E n) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]; push_cast; exact hL x y
  exact this.continuous

/-- Clamping to an interval that contains `t` does not move a value away from `t`. -/
lemma clamp_closer (lo hi z t : ℝ) (h1 : lo ≤ t) (h2 : t ≤ hi) :
    |min hi (max lo z) - t| ≤ |z - t| := by
  rcases le_total lo z with h | h
  · rw [max_eq_right h]
    rcases le_total hi z with h' | h'
    · rw [min_eq_left h', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right h']
  · rw [max_eq_left h, min_eq_right (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith

/-- The interval of step `(k, j)` at `x` contains `t` (or the step is skipped). -/
def Good (F : ℕ → ℕ → Set ℝ) (a : ℕ → ℕ → ℝ) (n k j : ℕ) (x t : ℝ) : Prop :=
  (F k j).Nonempty → |t - a k j| ≤ δ k + n * Metric.infDist x (F k j)

lemma step_closer (F : ℕ → ℕ → Set ℝ) (a : ℕ → ℕ → ℝ) (n k j : ℕ) (x t z : ℝ)
    (hg : Good F a n k j x t) : |step F a n k j x z - t| ≤ |z - t| := by
  unfold step
  split_ifs with hne
  · have := abs_le.1 (hg hne)
    exact clamp_closer _ _ _ _ (by linarith) (by linarith)
  · exact le_rfl

lemma foldr_closer (F : ℕ → ℕ → Set ℝ) (a : ℕ → ℕ → ℝ) (E : ℕ → ℕ × ℕ) (n : ℕ) (x t : ℝ)
    (l : List ℕ) (hl : ∀ i ∈ l, Good F a n (E i).1 (E i).2 x t) (w : ℝ) :
    |l.foldr (fun i z => step F a n (E i).1 (E i).2 x z) w - t| ≤ |w - t| := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons]
    exact (step_closer F a n _ _ x t _ (hl i (by simp))).trans
      (ih fun i' hi' => hl i' (by simp [hi']))

lemma δ_pos (k : ℕ) : 0 < δ k := by unfold δ; positivity

lemma formula_tendsto (f : ℝ → ℝ) (F : ℕ → ℕ → Set ℝ) (a : ℕ → ℕ → ℝ) (hc : Cover f F a)
    (E : ℕ → ℕ × ℕ) (hE : Function.Surjective E) (x : ℝ) :
    Tendsto (fun n => formula F a E n x) atTop (𝓝 (f x)) := by
  obtain ⟨hcl, hcov, hbd⟩ := hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
  obtain ⟨j, hj⟩ := hcov k x
  obtain ⟨i0, hi0⟩ := hE (k, j)
  -- every step before `i0` is eventually good
  have hgood : ∀ i, ∀ᶠ n : ℕ in atTop, Good F a n (E i).1 (E i).2 x (f x) := by
    intro i
    set k' := (E i).1
    set j' := (E i).2
    by_cases hne : (F k' j').Nonempty
    · by_cases hx : x ∈ F k' j'
      · refine Filter.Eventually.of_forall fun n _ => ?_
        have := hbd k' j' x hx
        have : 0 ≤ (n : ℝ) * Metric.infDist x (F k' j') :=
          mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg
        linarith
      · have hpos : 0 < Metric.infDist x (F k' j') :=
          ((hcl k' j').notMem_iff_infDist_pos hne).1 hx
        obtain ⟨N, hN⟩ := exists_nat_ge (|f x - a k' j'| / Metric.infDist x (F k' j'))
        refine Filter.eventually_atTop.2 ⟨N, fun n hn _ => ?_⟩
        have h1 : |f x - a k' j'| ≤ N * Metric.infDist x (F k' j') := by
          rwa [div_le_iff₀ hpos] at hN
        have h2 : (N : ℝ) * Metric.infDist x (F k' j') ≤ n * Metric.infDist x (F k' j') :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hpos.le
        have := δ_pos k'
        linarith
    · exact Filter.Eventually.of_forall fun n h => absurd h hne
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range i0, Good F a n (E i).1 (E i).2 x (f x) :=
    (Filter.eventually_all_finset _).2 fun i _ => hgood i
  filter_upwards [hall, Filter.eventually_ge_atTop i0] with n hn hni
  -- split the list at `i0`
  have hsplit : List.range (n + 1) = List.range i0 ++ (i0 :: List.map (fun t => i0 + 1 + t)
      (List.range (n - i0))) := by
    have : n + 1 = i0 + (n - i0 + 1) := by omega
    rw [this, List.range_add, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, add_assoc, add_comm 1]
  unfold formula
  rw [hsplit, List.foldr_append, List.foldr_cons]
  set w := List.foldr (fun i z => step F a n (E i).1 (E i).2 x z) 0
    (List.map (fun t => i0 + 1 + t) (List.range (n - i0)))
  have hlast : |step F a n (E i0).1 (E i0).2 x w - f x| ≤ 2 * δ k := by
    rw [hi0]
    have hx : x ∈ F k j := hj
    have hne : (F k j).Nonempty := ⟨x, hx⟩
    have h0 : Metric.infDist x (F k j) = 0 := Metric.infDist_zero_of_mem hx
    unfold step
    rw [if_pos hne, h0, mul_zero, add_zero]
    have hb := abs_le.1 (hbd k j x hx)
    have hlo := min_le_left (a k j + δ k) (max (a k j - δ k) w)
    have hhi : a k j - δ k ≤ min (a k j + δ k) (max (a k j - δ k) w) :=
      le_min (by linarith [δ_pos k]) (le_max_left _ _)
    rw [abs_le]; constructor <;> linarith
  have hrest := foldr_closer F a E n x (f x) (List.range i0)
    (fun i hi => hn i (Finset.mem_range.2 (List.mem_range.1 hi))) (step F a n (E i0).1 (E i0).2 x w)
  rw [Real.dist_eq]
  have : 2 * δ k < ε := by unfold δ; linarith
  exact lt_of_le_of_lt (hrest.trans hlast) this

lemma cover_of_baire (f : ℝ → ℝ) (hf : BaireOne f) : ∃ F a, Cover f F a := by
  obtain ⟨g, hgc, hgl⟩ := hf
  let p : ℕ → ℚ × ℕ := fun j => (Denumerable.eqv (ℚ × ℕ)).symm j
  refine ⟨fun k j => {x | ∀ m, (p j).2 ≤ m → |g m x - (p j).1| ≤ δ k},
    fun k j => ((p j).1 : ℝ), ?_, ?_, ?_⟩
  · intro k j
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_le (((hgc m).sub continuous_const).abs) continuous_const
  · intro k x
    have hδ := δ_pos k
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show f x - δ k / 2 < f x by linarith)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (hgl x) (δ k / 2) (by linarith)
    refine ⟨Denumerable.eqv (ℚ × ℕ) (q, M), ?_⟩
    simp only [Set.mem_setOf_eq, p, Equiv.symm_apply_apply]
    intro m hm
    have := hM m hm
    rw [Real.dist_eq] at this
    have := abs_lt.1 this
    rw [abs_le]; constructor <;> linarith
  · intro k j x hx
    simp only [Set.mem_setOf_eq] at hx
    have hlim : Tendsto (fun m => |g m x - (p j).1|) atTop (𝓝 |f x - (p j).1|) :=
      ((hgl x).sub_const _).abs
    exact le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨(p j).2, hx⟩)

theorem main_stmt : ∀ f : ℝ → ℝ,
    (BaireOne f ↔ ∃ F a, Cover f F a) ∧
    ∀ F a, Cover f F a → ∀ E : ℕ → ℕ × ℕ, Function.Surjective E →
      (∀ n, Continuous (formula F a E n) ∧
        ∀ x y, |formula F a E n x - formula F a E n y| ≤ (n : ℝ) * |x - y|) ∧
      ∀ x, Tendsto (fun n => formula F a E n x) atTop (𝓝 (f x)) := by
  intro f
  refine ⟨⟨cover_of_baire f, ?_⟩, fun F a hc E hE =>
    ⟨formula_lip F a E, formula_tendsto f F a hc E hE⟩⟩
  rintro ⟨F, a, hc⟩
  have hE : Function.Surjective Nat.unpair := fun p => ⟨Nat.pair p.1 p.2, Nat.unpair_pair _ _⟩
  exact ⟨fun n => formula F a Nat.unpair n, fun n => (formula_lip F a _ n).1,
    formula_tendsto f F a hc _ hE⟩

end OMA.P_mo_446552_c2

theorem OMA.solution : type_of% @OMA.S_mo_446552_c2.main :=
  OMA.P_mo_446552_c2.main_stmt
