import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Structural properties of a minimal multi-base overhang obstruction (`H1`)

We prove `OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1.H1`.
Given a balanced `N`-block stack `s` with lowest rightmost block `i` that cannot be matched by
any balanced single-base `N`-block stack (assuming strong induction for all `M < N`), we establish:
1. `2 ≤ B` (number of bottom-layer blocks),
2. Cut-pressure lower bound `C N - C S.card < q j` for force-closed upward components `S`,
3. Row-two load and pressure bound `w j ≤ N - 1 ∧ q j ≤ 1 - (w j + 1/2) / (N - 1)`,
4. Row-two count and pressure width: `B ≤ |L2|` and `∃ u v ∈ L2, q v + B - 1 < q u`,
5. Row-three pressure width: `∃ u v ∈ L3, q v + 1 < q u` (for `9 ≤ N`),
6. Size and height lower bounds: `12 ≤ N` and `6 ≤ s.layer i`, via exact piecewise-linear
   moment-profile bounds verified by kernel `decide` for `N ≤ 53`, explicit single-base integer
   stack certificates `N = 4..54`, and an exponential-moment bound for `N ≥ 54`.

The single-base stack assembly primitives (`Open`, `shift`, `step`, `One`, `close`, `one_block`,
`finish`) and integer certificate verifier (`IntCert`) follow the `OMA.Grow` / `IntCert` design
from `R1.H3` (`@vince-gonzalez`) and `R1.H2` (`@Xavier Butler`).
-/

namespace OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H1

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
open OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1
open Finset

/-! ## Section 1: Statics basics and Clause 3 (`2 ≤ B`) -/

private noncomputable def harmC (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (1 / 2 : ℝ) / ((k : ℝ) + 1)

private lemma harmC_succ (n : ℕ) : harmC (n + 1) = harmC n + (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
  unfold harmC; rw [Finset.sum_range_succ]

private lemma w_ge_one {N : ℕ} {f : Fin N → Fin N → ℝ} {w : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k) (hw : ∀ j, w j = 1 + ∑ k, f k j) (j : Fin N) : 1 ≤ w j := by
  rw [hw j]; exact le_add_of_nonneg_right (sum_nonneg fun k _ => nn k j)

private lemma w_pos {N : ℕ} {f : Fin N → Fin N → ℝ} {w : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k) (hw : ∀ j, w j = 1 + ∑ k, f k j) (j : Fin N) : 0 < w j :=
  lt_of_lt_of_le zero_lt_one (w_ge_one nn hw j)

private lemma q_mem_Icc {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (j : Fin N) : q j ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) := by
  have hwp := w_pos nn hw j
  constructor
  · rw [← mul_le_mul_iff_right₀ hwp, hq j, hw j]
    have hsum : ∑ k, f k j * (s.x j - 1 / 2) ≤ ∑ k, f k j * p k j := by
      refine sum_le_sum fun k _ => ?_
      by_cases h0 : f k j = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (edge k j h0).2.2.1 (nn k j)
    rw [← sum_mul] at hsum
    linarith
  · rw [← mul_le_mul_iff_right₀ hwp, hq j, hw j]
    have hsum : ∑ k, f k j * p k j ≤ ∑ k, f k j * (s.x j + 1 / 2) := by
      refine sum_le_sum fun k _ => ?_
      by_cases h0 : f k j = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (edge k j h0).2.2.2 (nn k j)
    rw [← sum_mul] at hsum
    linarith

private lemma w_mul_q_sub_left_ge_half {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ}
    {w q : Fin N → ℝ} (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (j : Fin N) : (1 / 2 : ℝ) ≤ w j * (q j - (s.x j - 1 / 2)) := by
  have hsum : ∑ k, f k j * (s.x j - 1 / 2) ≤ ∑ k, f k j * p k j := by
    refine sum_le_sum fun k _ => ?_
    by_cases h0 : f k j = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (edge k j h0).2.2.1 (nn k j)
  rw [← sum_mul] at hsum
  have h1 := hq j
  have h2 := hw j
  have hmul : w j * (q j - (s.x j - 1 / 2)) = w j * q j - w j * (s.x j - 1 / 2) := by ring
  rw [hmul, h1, h2]
  linarith

private lemma x_lt_half_of_layer1 {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ}
    {w q : Fin N → ℝ} (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0) {j : Fin N} (hj : s.layer j = 1) : s.x j < 1 / 2 := by
  have h1 := w_mul_q_sub_left_ge_half nn edge hw hq j
  have hwp := w_pos nn hw j
  have hq0 := floor j hj
  nlinarith

/-- Reconstruct `IsBalanced s` from the internal force/moment balance data of `H1`. -/
private lemma recover_balanced {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j) : IsBalanced s := by
  refine ⟨valid,
    fun j o => match o with | none => if s.layer j = 1 then w j else 0 | some k => f j k,
    fun j o => match o with | none => q j | some k => p j k, ?_, ?_, ?_, ?_⟩
  · intro j o
    cases o with
    | none =>
      dsimp only
      split_ifs
      · exact (w_pos nn hw j).le
      · exact le_rfl
    | some k => exact nn j k
  · intro j o hne
    cases o with
    | none =>
      have hj : s.layer j = 1 := by by_contra h; simp [h] at hne
      exact ⟨by simp [supportLayer, hj], q_mem_Icc nn edge hw hq j, floor j hj⟩
    | some k => exact edge j k hne
  · intro j
    rw [Fintype.sum_option]
    by_cases hj : s.layer j = 1
    · have hz : ∀ k, f j k = 0 := by
        intro k; by_contra hne
        have := (edge j k hne).1; have := (valid.1 k).1; omega
      simp [hj, hz, hw j]
    · have hgt : 1 < s.layer j := by have := (valid.1 j).1; omega
      simp [hj, wt j hgt, hw j]
  · intro j
    rw [Fintype.sum_option]
    by_cases hj : s.layer j = 1
    · have hz : ∀ k, f j k = 0 := by
        intro k; by_contra hne
        have := (edge j k hne).1; have := (valid.1 k).1; omega
      simp [hj, hz, hq j]
    · have hgt : 1 < s.layer j := by have := (valid.1 j).1; omega
      simp [hj, mom j hgt, hq j]

/-- Total load on layer `k` equals the number of blocks in layers `≥ k`. -/
private lemma sum_layer_w {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ} {w : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ univ.filter (fun j => s.layer j = k), w j =
      ((univ.filter (fun j => k ≤ s.layer j)).card : ℝ) := by
  -- Downward induction on `d = N + 1 - k`
  suffices h : ∀ d k, 1 ≤ k → N + 1 - k = d →
      ∑ j ∈ univ.filter (fun j => s.layer j = k), w j =
        ((univ.filter (fun j => k ≤ s.layer j)).card : ℝ) from h (N + 1 - k) k hk rfl
  intro d
  induction d with
  | zero =>
    intro k hk hd
    have hgt : N < k := by omega
    have hemp1 : univ.filter (fun j : Fin N => s.layer j = k) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      have := (valid.1 j).2; omega
    have hemp2 : univ.filter (fun j : Fin N => k ≤ s.layer j) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      have := (valid.1 j).2; omega
    simp [hemp1, hemp2]
  | succ d ih =>
    intro k hk hd
    have hstep := ih (k + 1) (by omega) (by omega)
    have hsplit_card :
        (univ.filter (fun j : Fin N => k ≤ s.layer j)).card =
        (univ.filter (fun j : Fin N => s.layer j = k)).card +
        (univ.filter (fun j : Fin N => k + 1 ≤ s.layer j)).card := by
      have hunion :
          univ.filter (fun j : Fin N => k ≤ s.layer j) =
          univ.filter (fun j : Fin N => s.layer j = k) ∪
          univ.filter (fun j : Fin N => k + 1 ≤ s.layer j) := by
        ext j; simp only [mem_filter, mem_union, mem_univ, true_and]; omega
      have hdisj : Disjoint (univ.filter (fun j : Fin N => s.layer j = k))
          (univ.filter (fun j : Fin N => k + 1 ≤ s.layer j)) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    rw [hsplit_card, Nat.cast_add, ← hstep]
    have hsum_w :
        ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k), w j =
        ((univ.filter (fun j : Fin N => s.layer j = k)).card : ℝ) +
        ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k), ∑ u, f u j := by
      conv_lhs =>
        arg 2; ext j; rw [hw j]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_w]
    congr 1
    rw [Finset.sum_comm]
    have hfilter :
        ∑ u : Fin N, ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k), f u j =
        ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = k + 1),
          ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k), f u j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro u _ hu
      simp only [mem_filter, mem_univ, true_and] at hu
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj
      by_contra hne
      have := (edge u j hne).1; omega
    rw [hfilter]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [mem_filter, mem_univ, true_and] at hu
    rw [← wt u (by omega)]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro j _ hj
    simp only [mem_filter, mem_univ, true_and] at hj
    by_contra hne
    have := (edge u j hne).1; omega

/-- Clause 3: at least 2 blocks rest on the table (`2 ≤ B`). -/
private lemma clause3_two_bases {N : ℕ} (hN : 0 < N) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t) :
    2 ≤ (univ.filter fun k => s.layer k = 1).card := by
  set L1 := univ.filter fun k : Fin N => s.layer k = 1
  have hL1_ne : L1.Nonempty := by
    have hsum := sum_layer_w valid edge hw wt 1 le_rfl
    have hcard : (univ.filter (fun j : Fin N => 1 ≤ s.layer j)).card = N := by
      have : univ.filter (fun j : Fin N => 1 ≤ s.layer j) = univ := by
        ext j; simp [(valid.1 j).1]
      rw [this, Finset.card_univ, Fintype.card_fin]
    rw [hcard] at hsum
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    change ∑ j ∈ L1, w j = (N : ℝ) at hsum
    rw [hemp, Finset.sum_empty] at hsum
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith
  by_contra hlt
  have hcard1 : L1.card = 1 := by
    have := Finset.Nonempty.card_pos hL1_ne; omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard1
  have hsb : HasSingleBase s := by
    refine ⟨b, ?_, ?_⟩
    · have : b ∈ L1 := by rw [hb]; simp
      exact (mem_filter.mp this).2
    · intro k hk
      have : k ∈ L1 := mem_filter.mpr ⟨mem_univ _, hk⟩
      rw [hb] at this
      exact Finset.mem_singleton.mp this
  have hbal := recover_balanced valid nn edge hw hq floor wt mom
  have hoh : s.x i + 1 / 2 ≤ overhang hN s :=
    Finset.le_sup' (fun k : Fin N => s.x k + 1 / 2) (mem_univ i)
  exact hno ⟨s, hbal, hsb, hoh⟩

/-! ## Section 2: Single-base stack builder (`Open`/`One`/`IntCert`) and Clause 8 -/

private def Open (n m : ℕ) (z : ℝ) (c W Q : Fin m → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℝ) (l : ι → ℕ) (F p : ι → ι → ℝ) (R r : ι → Fin m → ℝ),
    Fintype.card ι + m = n ∧
    (∀ i, 2 ≤ l i ∧ l i ≤ n) ∧
    (∀ i j, i ≠ j → l i = l j → 1 ≤ |x i - x j|) ∧
    (∀ s t, s ≠ t → 1 ≤ |c s - c t|) ∧
    ((∃ i, z ≤ x i) ∨ ∃ s, z ≤ c s) ∧
    (∀ i j, 0 ≤ F i j) ∧ (∀ i s, 0 ≤ R i s) ∧
    (∀ i j, F i j ≠ 0 → l i = l j + 1 ∧ p i j ∈ Set.Icc (x i - 1 / 2) (x i + 1 / 2) ∧
      p i j ∈ Set.Icc (x j - 1 / 2) (x j + 1 / 2)) ∧
    (∀ i s, R i s ≠ 0 → l i = 2 ∧ r i s ∈ Set.Icc (x i - 1 / 2) (x i + 1 / 2) ∧
      r i s ∈ Set.Icc (c s - 1 / 2) (c s + 1 / 2)) ∧
    (∀ i, ∑ j, F i j + ∑ s, R i s = 1 + ∑ k, F k i) ∧
    (∀ i, ∑ j, F i j * p i j + ∑ s, R i s * r i s = x i + ∑ k, F k i * p k i) ∧
    (∀ s, W s = 1 + ∑ k, R k s) ∧ (∀ s, Q s = c s + ∑ k, R k s * r k s)

private lemma shift {n m : ℕ} {z : ℝ} {c W Q : Fin m → ℝ} (h : Open n m z c W Q) (a : ℝ) :
    Open n m (z + a) (fun s => c s + a) W (fun s => Q s + W s * a) := by
  obtain ⟨ι, _, x, l, F, p, R, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨ι, inferInstance, fun i => x i + a, l, F, fun i j => p i j + a, R, fun i s => r i s + a,
    h1, h2, ?_, ?_, ?_, h6, h7, ?_, ?_, h10, ?_, h12, ?_⟩
  · intro i j ij e; simpa using h3 i j ij e
  · intro i j ij; simpa using h4 i j ij
  · rcases h5 with ⟨i, h⟩ | ⟨i, h⟩
    · exact Or.inl ⟨i, by linarith⟩
    · exact Or.inr ⟨i, by linarith⟩
  · intro i j hf
    obtain ⟨u, ⟨v1, v2⟩, w1, w2⟩ := h8 i j hf
    exact ⟨u, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro i j hf
    obtain ⟨u, ⟨v1, v2⟩, w1, w2⟩ := h9 i j hf
    exact ⟨u, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro i
    have e := h11 i
    have e' := congrArg (· * a) (h10 i)
    simp only [mul_add, add_mul, sum_add_distrib, ← sum_mul] at e' ⊢
    linarith
  · intro s
    have e := h13 s
    have e' := h12 s
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    rw [e, e']; ring

private lemma step {n m m' : ℕ} {z : ℝ} {c W Q : Fin m → ℝ} (h : Open n m z c W Q) (hm : 1 ≤ m')
    (c' W' Q' : Fin m' → ℝ) (f g : Fin m → Fin m' → ℝ)
    (sp : ∀ s t, s ≠ t → 1 ≤ |c' s - c' t|)
    (f0 : ∀ s t, 0 ≤ f s t)
    (up : ∀ s t, f s t * (c s - 1 / 2) ≤ g s t ∧ g s t ≤ f s t * (c s + 1 / 2))
    (dn : ∀ s t, f s t * (c' t - 1 / 2) ≤ g s t ∧ g s t ≤ f s t * (c' t + 1 / 2))
    (ws : ∀ s, ∑ t, f s t = W s) (qs : ∀ s, ∑ t, g s t = Q s)
    (we : ∀ t, W' t = 1 + ∑ s, f s t) (qe : ∀ t, Q' t = c' t + ∑ s, g s t) :
    Open (n + m') m' z c' W' Q' := by
  obtain ⟨ι, _, x, l, F, p, R, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have fg : ∀ s t, f s t * (g s t / f s t) = g s t := by
    intro s t
    by_cases hf : f s t = 0
    · have a := up s t; rw [hf] at a ⊢; linarith [a.1, a.2]
    · field_simp
  have mid : ∀ a u v : ℝ, 0 ≤ a → a ≠ 0 → a * (v - 1 / 2) ≤ u ∧ u ≤ a * (v + 1 / 2) →
      u / a ∈ Set.Icc (v - 1 / 2) (v + 1 / 2) := by
    intro a u v a0 a1 ⟨e1, e2⟩
    have ap : 0 < a := lt_of_le_of_ne a0 (Ne.symm a1)
    exact ⟨by rw [le_div_iff₀ ap]; linarith, by rw [div_le_iff₀ ap]; linarith⟩
  refine ⟨ι ⊕ Fin m, inferInstance, Sum.elim x c, Sum.elim (fun i => l i + 1) (fun _ => 2),
    Sum.elim (fun i => Sum.elim (F i) (R i)) (fun _ _ => 0),
    Sum.elim (fun i => Sum.elim (p i) (r i)) (fun _ _ => 0),
    Sum.elim (fun _ _ => 0) f,
    Sum.elim (fun _ _ => 0) (fun s t => g s t / f s t), ?_, ?_, ?_, sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h1]
  · rintro (i | s)
    · have := h2 i; simp only [Sum.elim_inl]; omega
    · have := s.pos; simp only [Sum.elim_inr]; omega
  · rintro (i | s) (j | t) ij e
    · simp only [Sum.elim_inl] at e ⊢; exact h3 i j (fun h => ij (by rw [h])) (by omega)
    · have := h2 i; simp only [Sum.elim_inl, Sum.elim_inr] at e; omega
    · have := h2 j; simp only [Sum.elim_inl, Sum.elim_inr] at e; omega
    · exact h4 s t (fun h => ij (by rw [h]))
  · rcases h5 with ⟨i, h⟩ | ⟨i, h⟩
    · exact Or.inl ⟨Sum.inl i, h⟩
    · exact Or.inl ⟨Sum.inr i, h⟩
  · rintro (i | s) (j | t)
    · exact h6 i j
    · exact h7 i t
    · exact le_rfl
    · exact le_rfl
  · rintro (i | s) t
    · exact le_rfl
    · exact f0 s t
  · rintro (i | s) (j | t) hf
    · obtain ⟨a, b⟩ := h8 i j hf; exact ⟨by simp only [Sum.elim_inl]; omega, b⟩
    · obtain ⟨a, b⟩ := h9 i t hf; exact ⟨by simp only [Sum.elim_inl, Sum.elim_inr]; omega, b⟩
    · exact (hf rfl).elim
    · exact (hf rfl).elim
  · rintro (i | s) t hf
    · exact (hf rfl).elim
    · exact ⟨rfl, mid _ _ _ (f0 s t) hf (up s t), mid _ _ _ (f0 s t) hf (dn s t)⟩
  · rintro (i | s)
    · simpa [Fintype.sum_sum_type] using h10 i
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero, zero_add]
      rw [ws, h12]
  · rintro (i | s)
    · simpa [Fintype.sum_sum_type] using h11 i
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero, zero_add,
        zero_mul, fg]
      rw [qs, h13]
  · intro t
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add]
    exact we t
  · intro t
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add, zero_mul, fg]
    exact qe t

private def One (n : ℕ) (z : ℝ) : Prop :=
  ∃ c : ℝ, -1 / 2 ≤ c ∧ c ≤ 1 / 2 ∧ Open n 1 z (fun _ => c) (fun _ => n) (fun _ => 0)

private lemma One.mono {n : ℕ} {z z' : ℝ} (h : One n z) (le : z' ≤ z) : One n z' := by
  obtain ⟨c, c1, c2, ι, _, x, l, F, p, R, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨c, c1, c2, ι, inferInstance, x, l, F, p, R, r, h1, h2, h3, h4, ?_, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases h5 with ⟨i, hi⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨i, le.trans hi⟩
  · exact Or.inr ⟨s, le.trans hs⟩

private lemma close {n : ℕ} {z c q : ℝ} (hn : 0 < n)
    (h : Open n 1 z (fun _ => c) (fun _ => n) (fun _ => q))
    (lo : n * (c - 1 / 2) ≤ q) (hi : q ≤ n * (c + 1 / 2)) : One n (z - q / n) := by
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have e1 : c - 1 / 2 ≤ q / n := by rw [le_div_iff₀ np]; linarith
  have e2 : q / n ≤ c + 1 / 2 := by rw [div_le_iff₀ np]; linarith
  have k := shift h (-(q / n))
  refine ⟨c + -(q / n), by linarith, by linarith, ?_⟩
  have z0 : q + (n : ℝ) * -(q / n) = 0 := by field_simp; ring
  simp only [z0] at k
  exact k

private lemma one_block {n : ℕ} {z : ℝ} (h : One n z) : One (n + 1) (z + (1 / 2) / ((n : ℝ) + 1)) := by
  obtain ⟨c, c1, c2, h⟩ := h
  have np : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have k := step h le_rfl (fun _ => -1 / 2) (fun _ => ((n + 1 : ℕ) : ℝ)) (fun _ => -1 / 2) (fun _ _ => n)
    (fun _ _ => 0) (fun s t st => (st (Subsingleton.elim s t)).elim) (fun _ _ => np)
    (fun _ _ => ⟨by nlinarith, by nlinarith⟩) (fun _ _ => ⟨by nlinarith, by nlinarith⟩)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by push_cast; simp; ring) (fun _ => by simp)
  have k' := close (Nat.succ_pos n) k (by push_cast; nlinarith) (by push_cast; nlinarith)
  convert k' using 1
  push_cast; ring

private lemma column {M N : ℕ} {z : ℝ} (hMN : M ≤ N) (h : One M z) :
    One N (z + (harmC N - harmC M)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have h1 := one_block (ih (Nat.le_add_right M d))
    have hrew : M + (d + 1) = (M + d) + 1 := by omega
    rw [hrew]
    refine h1.mono ?_
    rw [harmC_succ (M + d)]
    push_cast
    linarith

private lemma finish {n : ℕ} {z : ℝ} (hn : 0 < n) (h : One n z) :
    ∃ t : Stack n, IsBalanced t ∧ HasSingleBase t ∧ z + 1 / 2 ≤ overhang hn t := by
  obtain ⟨c, c1, c2, ι, _, x, l, F, p, R, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hc : Fintype.card (ι ⊕ Fin 1) = n := by simp [h1]
  let e : Fin n ≃ ι ⊕ Fin 1 := (Fintype.equivFinOfCardEq hc).symm
  let X : ι ⊕ Fin 1 → ℝ := Sum.elim x (fun _ => c)
  let L : ι ⊕ Fin 1 → ℕ := Sum.elim l (fun _ => 1)
  let G : ι ⊕ Fin 1 → ι ⊕ Fin 1 → ℝ :=
    Sum.elim (fun i => Sum.elim (F i) (R i)) (fun _ _ => 0)
  let P : ι ⊕ Fin 1 → ι ⊕ Fin 1 → ℝ :=
    Sum.elim (fun i => Sum.elim (p i) (r i)) (fun _ _ => 0)
  let T : ι ⊕ Fin 1 → ℝ := Sum.elim (fun _ => 0) (fun _ => n)
  let t : Stack n := ⟨fun i => X (e i), fun i => L (e i)⟩
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have G0 : ∀ a b, 0 ≤ G a b := by
    rintro (i | s) (j | u)
    · exact h6 i j
    · exact h7 i u
    · exact le_rfl
    · exact le_rfl
  have T0 : ∀ a, 0 ≤ T a := by
    rintro (i | s)
    · exact le_rfl
    · exact np.le
  have contact : ∀ a b, G a b ≠ 0 → L a = L b + 1 ∧ P a b ∈ Set.Icc (X a - 1 / 2) (X a + 1 / 2) ∧
      P a b ∈ Set.Icc (X b - 1 / 2) (X b + 1 / 2) := by
    rintro (i | s) (j | u) hf
    · exact h8 i j hf
    · exact h9 i u hf
    · exact (hf rfl).elim
    · exact (hf rfl).elim
  have table : ∀ a, T a ≠ 0 → L a = 0 + 1 ∧ (0 : ℝ) ∈ Set.Icc (X a - 1 / 2) (X a + 1 / 2) := by
    rintro (i | s) hf
    · exact (hf rfl).elim
    · exact ⟨rfl, by simp only [X, Sum.elim_inr]; linarith, by simp only [X, Sum.elim_inr]; linarith⟩
  have force : ∀ a, T a + ∑ b, G a b = 1 + ∑ k, G k a := by
    rintro (i | s)
    · simpa [T, G, Fintype.sum_sum_type] using h10 i
    · have := h12 s
      simp only [T, G, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero]
      exact this
  have moment : ∀ a, ∑ b, G a b * P a b = X a + ∑ k, G k a * P k a := by
    rintro (i | s)
    · simpa [T, G, P, X, Fintype.sum_sum_type] using h11 i
    · have := h13 s
      simp only [G, P, X, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero,
        zero_mul]
      exact this
  refine ⟨t, ⟨⟨?_, ?_⟩, fun i j => j.elim (T (e i)) (fun b => G (e i) (e b)),
    fun i j => j.elim 0 (fun b => P (e i) (e b)), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    change 1 ≤ L (e i) ∧ L (e i) ≤ n
    rcases e i with j | s
    · have := h2 j; simp only [L, Sum.elim_inl]; omega
    · simp only [L, Sum.elim_inr]; omega
  · intro i j ij
    change L (e i) = L (e j) → 1 ≤ |X (e i) - X (e j)|
    have ne : e i ≠ e j := fun h => ij (e.injective h)
    revert ne
    rcases e i with a | a <;> rcases e j with b | b
    · intro ne q; exact h3 a b (fun h => ne (by rw [h])) q
    · intro ne q; have := h2 a; simp only [L, Sum.elim_inl, Sum.elim_inr] at q; omega
    · intro ne q; have := h2 b; simp only [L, Sum.elim_inl, Sum.elim_inr] at q; omega
    · intro ne; exact (ne (by rw [Subsingleton.elim a b])).elim
  · rintro i (_ | b)
    · exact T0 _
    · exact G0 _ _
  · rintro i (_ | b) hf
    · obtain ⟨a, b⟩ := table (e i) hf; exact ⟨a, b, le_refl (0 : ℝ)⟩
    · exact contact (e i) (e b) hf
  · intro i
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [Equiv.sum_comp e (fun b => G (e i) b), Equiv.sum_comp e (fun b => G b (e i))]
    exact force (e i)
  · intro i
    rw [Fintype.sum_option]
    simp only [Option.elim, mul_zero, zero_add]
    rw [Equiv.sum_comp e (fun b => G (e i) b * P (e i) b),
      Equiv.sum_comp e (fun b => G b (e i) * P b (e i))]
    exact moment (e i)
  · refine ⟨e.symm (Sum.inr 0), ?_, ?_⟩
    · change L (e (e.symm (Sum.inr 0))) = 1; rw [Equiv.apply_symm_apply]; rfl
    · intro i hi
      change L (e i) = 1 at hi
      rw [Equiv.eq_symm_apply]
      revert hi
      rcases e i with a | a
      · intro hi; have := h2 a; simp only [L, Sum.elim_inl] at hi; omega
      · intro _; rw [Subsingleton.elim a 0]
  · have key : ∀ a, z ≤ X a → z + 1 / 2 ≤ overhang hn t := by
      intro a ha
      have := le_sup' (fun i => t.x i + 1 / 2) (mem_univ (e.symm a))
      have ex : t.x (e.symm a) = X a := by
        change X (e (e.symm a)) = X a; rw [Equiv.apply_symm_apply]
      simp only [ex] at this
      unfold overhang
      linarith
    rcases h5 with ⟨i, h⟩ | ⟨i, h⟩
    · exact key (Sum.inl i) h
    · exact key (Sum.inr i) h

/-- Convert any balanced single-base stack `t : Stack M` into `One M (overhang hM t - 1/2)`. -/
private lemma ofSingleBase {M : ℕ} (hM : 0 < M) (t : Stack M) (hb : IsBalanced t)
    (hsb : HasSingleBase t) : One M (overhang hM t - 1 / 2) := by
  obtain ⟨b, hb1, hbu⟩ := hsb
  obtain ⟨f, p, w, q, nn, edge, hw, hq, floor, wt, mom⟩ := internal hb
  -- Total weight on base `b` is `M`
  have hwb : w b = (M : ℝ) := by
    have hsum := sum_layer_w hb.1 edge hw wt 1 le_rfl
    have hfilt1 : univ.filter (fun j : Fin M => t.layer j = 1) = {b} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨hbu j, fun h => h ▸ hb1⟩
    have hfilt2 : univ.filter (fun j : Fin M => 1 ≤ t.layer j) = univ := by
      ext j; simp [(hb.1.1 j).1]
    rw [hfilt1, Finset.sum_singleton, hfilt2, Finset.card_univ, Fintype.card_fin] at hsum
    exact hsum
  obtain ⟨i, hi_eq, _, _⟩ := outer hM t
  -- Build `Open M 1 (t.x i) (fun _ => t.x b) (fun _ => M) (fun _ => M * q b)`
  let ι := {j : Fin M // j ≠ b}
  have hcard : Fintype.card ι + 1 = M := by
    have h1 : Fintype.card ι = (univ.erase b).card := by
      rw [Fintype.card_subtype]
      congr 1; ext j; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (mem_univ b), Finset.card_univ, Fintype.card_fin]
    omega
  have hl2 : ∀ j : ι, 2 ≤ t.layer j.val ∧ t.layer j.val ≤ M := by
    intro j
    have h1 := hb.1.1 j.val
    have hne : t.layer j.val ≠ 1 := fun h => j.property (hbu j.val h)
    omega
  have hopen : Open M 1 (t.x i) (fun _ => t.x b) (fun _ => (M : ℝ)) (fun _ => (M : ℝ) * q b) := by
    refine ⟨ι, inferInstance, fun j => t.x j.val, fun j => t.layer j.val,
      fun j k => f j.val k.val, fun j k => p j.val k.val,
      fun j _ => f j.val b, fun j _ => p j.val b,
      hcard, hl2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j k hjk hle; exact hb.1.2 j.val k.val (fun h => hjk (Subtype.ext h)) hle
    · intro s u hne; exact (hne (Subsingleton.elim s u)).elim
    · by_cases hib : i = b
      · exact Or.inr ⟨0, by rw [hib]⟩
      · exact Or.inl ⟨⟨i, hib⟩, le_rfl⟩
    · intro j k; exact nn j.val k.val
    · intro j _; exact nn j.val b
    · intro j k hne; exact edge j.val k.val hne
    · intro j _ hne
      have h := edge j.val b hne
      rw [hb1] at h; exact h
    · intro j
      have hgt : 1 < t.layer j.val := by have := (hl2 j).1; omega
      have hwt := wt j.val hgt
      have hhw := hw j.val
      have hsplit_out : ∑ k : Fin M, f j.val k = f j.val b + ∑ k : ι, f j.val k.val := by
        rw [← Finset.add_sum_erase _ _ (mem_univ b)]
        congr 1
        refine Finset.sum_bij (fun k hk => ⟨k, (mem_erase.mp hk).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro k _; exact ⟨k.val, mem_erase.mpr ⟨k.property, mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      have hsplit_in : ∑ k : Fin M, f k j.val = f b j.val + ∑ k : ι, f k.val j.val := by
        rw [← Finset.add_sum_erase _ _ (mem_univ b)]
        congr 1
        refine Finset.sum_bij (fun k hk => ⟨k, (mem_erase.mp hk).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro k _; exact ⟨k.val, mem_erase.mpr ⟨k.property, mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      have hfb0 : f b j.val = 0 := by
        by_contra hne
        have := (edge b j.val hne).1; have := (hb.1.1 j.val).1; omega
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      linarith
    · intro j
      have hgt : 1 < t.layer j.val := by have := (hl2 j).1; omega
      have hmom := mom j.val hgt
      have hhq := hq j.val
      have hsplit_out : ∑ k : Fin M, f j.val k * p j.val k =
          f j.val b * p j.val b + ∑ k : ι, f j.val k.val * p j.val k.val := by
        rw [← Finset.add_sum_erase _ _ (mem_univ b)]
        congr 1
        refine Finset.sum_bij (fun k hk => ⟨k, (mem_erase.mp hk).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro k _; exact ⟨k.val, mem_erase.mpr ⟨k.property, mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      have hsplit_in : ∑ k : Fin M, f k j.val * p k j.val =
          f b j.val * p b j.val + ∑ k : ι, f k.val j.val * p k.val j.val := by
        rw [← Finset.add_sum_erase _ _ (mem_univ b)]
        congr 1
        refine Finset.sum_bij (fun k hk => ⟨k, (mem_erase.mp hk).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro k _; exact ⟨k.val, mem_erase.mpr ⟨k.property, mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      have hfb0 : f b j.val = 0 := by
        by_contra hne
        have := (edge b j.val hne).1; have := (hb.1.1 j.val).1; omega
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [hfb0, zero_mul, zero_add] at hsplit_in
      linarith
    · intro _
      have hsplit_in : ∑ k : Fin M, f k b = f b b + ∑ k : ι, f k.val b := by
        rw [← Finset.add_sum_erase _ _ (mem_univ b)]
        congr 1
        refine Finset.sum_bij (fun k hk => ⟨k, (mem_erase.mp hk).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro k _; exact ⟨k.val, mem_erase.mpr ⟨k.property, mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      have hfbb : f b b = 0 := by
        by_contra hne; have := (edge b b hne).1; omega
      have := hw b; rw [hwb, hsplit_in, hfbb, zero_add] at this; exact this
    · intro _
      have hsplit_in : ∑ k : Fin M, f k b * p k b = f b b * p b b + ∑ k : ι, f k.val b * p k.val b := by
        rw [← Finset.add_sum_erase _ _ (mem_univ b)]
        congr 1
        refine Finset.sum_bij (fun k hk => ⟨k, (mem_erase.mp hk).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro k _; exact ⟨k.val, mem_erase.mpr ⟨k.property, mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      have hfbb : f b b = 0 := by
        by_contra hne; have := (edge b b hne).1; omega
      have := hq b; rw [hwb, hsplit_in, hfbb, zero_mul, zero_add] at this; exact this
  have hqb_mem := q_mem_Icc nn edge hw hq b
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hone := close hM hopen (by nlinarith [hqb_mem.1]) (by nlinarith [hqb_mem.2])
  refine hone.mono ?_
  have hdiv : (M : ℝ) * q b / (M : ℝ) = q b := mul_div_cancel_left₀ _ hMpos.ne'
  rw [hdiv]
  have hqb0 := floor b hb1
  linarith [hi_eq]

/-- Using strong induction on `M < N` and harmonic extension `column`, any balanced `M`-stack `r`
yields a balanced single-base `N`-stack with overhang at least `overhang r + (C N - C M)`. -/
private lemma extend_from_ih {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hMN : M < N)
    (ih : ∀ m < N, ∀ (hm : 0 < m) (r : Stack m), IsBalanced r →
      ∃ t : Stack m, IsBalanced t ∧ HasSingleBase t ∧ overhang hm r ≤ overhang hm t)
    (r : Stack M) (hr : IsBalanced r) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧
      overhang hM r + (harmC N - harmC M) ≤ overhang hN t := by
  obtain ⟨t0, ht0, hsb0, hoh0⟩ := ih M hMN hM r hr
  have hone0 := ofSingleBase hM t0 ht0 hsb0
  have honeN := column hMN.le hone0
  obtain ⟨t, ht, hsb, hoh⟩ := finish hN honeN
  exact ⟨t, ht, hsb, by linarith⟩

/-- Clause 8: any force-closed upward subset `S` containing `i` with `S.card < N` must have
a bottom block (`layer = k + 1`) with `q j > C N - C S.card`. -/
private lemma clause8_cuts {N : ℕ} (hN : 0 < N)
    (ih : ∀ M < N, ∀ (hM : 0 < M) (r : Stack M), IsBalanced r →
      ∃ t : Stack M, IsBalanced t ∧ HasSingleBase t ∧ overhang hM r ≤ overhang hM t)
    {s : Stack N} {i : Fin N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t)
    (k : ℕ) (S : Finset (Fin N)) (hiS : i ∈ S) (hcard : S.card < N)
    (habove : ∀ j ∈ S, k < s.layer j)
    (hclosed : ∀ j b, k < s.layer b → f j b ≠ 0 → (j ∈ S ↔ b ∈ S)) :
    ∃ j ∈ S, s.layer j = k + 1 ∧ harmC N - harmC S.card < q j := by
  by_contra hnot
  push Not at hnot
  set M := S.card
  have hM : 0 < M := Finset.card_pos.mpr ⟨i, hiS⟩
  set δ := harmC N - harmC M
  let e : Fin M ≃ {j : Fin N // j ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let r : Stack M := ⟨fun a => s.x (e a).val - δ, fun a => s.layer (e a).val - k⟩
  let f' : Fin M → Fin M → ℝ := fun a b => f (e a).val (e b).val
  let p' : Fin M → Fin M → ℝ := fun a b => p (e a).val (e b).val - δ
  let w' : Fin M → ℝ := fun a => w (e a).val
  let q' : Fin M → ℝ := fun a => q (e a).val - δ
  -- Check layer bounds for `r`
  -- Wait: `r.layer a ≤ M` requires knowing every layer `1..r.layer a` is occupied in `S`!
  -- Prove by induction on `l` that if `a ∈ S` has `s.layer a = k + l` then `∃ b ∈ S, s.layer b = k + m` for all `1 ≤ m ≤ l`!
  have hchain : ∀ m (j : Fin N), j ∈ S → m < s.layer j - k →
      ∃ u ∈ S, s.layer u = k + (s.layer j - k - m) := by
    intro m
    induction m with
    | zero =>
      intro j hj _
      refine ⟨j, hj, ?_⟩
      have := habove j hj; omega
    | succ m ihm =>
      intro j hj hm
      have hgt1 : 1 < s.layer j := by have := habove j hj; omega
      obtain ⟨b, hne, _⟩ := support (w_ge_one nn hw) wt hgt1
      have hlb : s.layer j = s.layer b + 1 := (edge j b hne).1
      have hbk : k < s.layer b := by have := habove j hj; omega
      have hbS : b ∈ S := (hclosed j b hbk hne).mp hj
      obtain ⟨u, huS, hlu⟩ := ihm b hbS (by omega)
      refine ⟨u, huS, ?_⟩
      omega
  have hr_valid : IsValidPlacement r := by
    constructor
    · intro a
      have haS := (e a).property
      have ha_gt := habove (e a).val haS
      refine ⟨by dsimp [r]; omega, ?_⟩
      -- Map `t ∈ range (s.layer (e a).val - k)` injectively into `S` via `hchain`!
      set L := s.layer (e a).val - k
      have hmem : ∀ t ∈ range L, ∃ u ∈ S, s.layer u = k + (L - t) := by
        intro t ht
        exact hchain t (e a).val haS (mem_range.mp ht)
      choose g hgS hgl using hmem
      have hinj : Set.InjOn (fun t => if h : t ∈ range L then g t h else i) (range L : Set ℕ) := by
        intro t1 ht1 t2 ht2 heq
        simp only [Finset.mem_coe] at ht1 ht2
        simp only [ht1, ht2, ↓reduceDIte] at heq
        have h1 := hgl t1 ht1
        have h2 := hgl t2 ht2
        rw [heq] at h1
        have hlt1 := mem_range.mp ht1
        have hlt2 := mem_range.mp ht2
        omega
      have himg : (range L).image (fun t => if h : t ∈ range L then g t h else i) ⊆ S := by
        intro u hu
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
        simp only [ht, ↓reduceDIte]
        exact hgS t ht
      have hle := Finset.card_le_card himg
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
      exact hle
    · intro a b hab hle
      have hne : (e a).val ≠ (e b).val := fun h => hab (e.injective (Subtype.ext h))
      have ha := habove (e a).val (e a).property
      have hb := habove (e b).val (e b).property
      have hleq : s.layer (e a).val = s.layer (e b).val := by dsimp [r] at hle; omega
      have := valid.2 (e a).val (e b).val hne hleq
      dsimp [r]; simpa using this
  have hsum_in : ∀ b : Fin M, ∑ a : Fin M, f' a b = ∑ u : Fin N, f u (e b).val := by
    intro b
    have hsub : ∑ a : Fin M, f (e a).val (e b).val = ∑ u ∈ S, f u (e b).val := by
      refine Finset.sum_bij (fun a _ => (e a).val) ?_ ?_ ?_ ?_
      · intro a _; exact (e a).property
      · intro a1 _ a2 _ h; exact e.injective (Subtype.ext h)
      · intro u hu; exact ⟨e.symm ⟨u, hu⟩, mem_univ _, by simp⟩
      · intro _ _; rfl
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro u _ huS
    by_contra hne
    have hbk := habove (e b).val (e b).property
    exact huS ((hclosed u (e b).val hbk hne).mpr (e b).property)
  have hsum_in_m : ∀ b : Fin M,
      ∑ a : Fin M, f' a b * p' a b = ∑ u : Fin N, f u (e b).val * (p u (e b).val - δ) := by
    intro b
    have hsub : ∑ a : Fin M, f (e a).val (e b).val * (p (e a).val (e b).val - δ) =
        ∑ u ∈ S, f u (e b).val * (p u (e b).val - δ) := by
      refine Finset.sum_bij (fun a _ => (e a).val) ?_ ?_ ?_ ?_
      · intro a _; exact (e a).property
      · intro a1 _ a2 _ h; exact e.injective (Subtype.ext h)
      · intro u hu; exact ⟨e.symm ⟨u, hu⟩, mem_univ _, by simp⟩
      · intro _ _; rfl
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro u _ huS
    by_contra hne
    have hf0 : f u (e b).val ≠ 0 := fun h0 => hne (by simp [h0])
    have hbk := habove (e b).val (e b).property
    exact huS ((hclosed u (e b).val hbk hf0).mpr (e b).property)
  have hsum_out : ∀ a : Fin M, 1 < r.layer a → ∑ b : Fin M, f' a b = ∑ u : Fin N, f (e a).val u := by
    intro a ha
    have hsub : ∑ b : Fin M, f (e a).val (e b).val = ∑ u ∈ S, f (e a).val u := by
      refine Finset.sum_bij (fun b _ => (e b).val) ?_ ?_ ?_ ?_
      · intro b _; exact (e b).property
      · intro b1 _ b2 _ h; exact e.injective (Subtype.ext h)
      · intro u hu; exact ⟨e.symm ⟨u, hu⟩, mem_univ _, by simp⟩
      · intro _ _; rfl
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro u _ huS
    by_contra hne
    have hlu := (edge (e a).val u hne).1
    have huk : k < s.layer u := by dsimp [r] at ha; omega
    exact huS ((hclosed (e a).val u huk hne).mp (e a).property)
  have hsum_out_m : ∀ a : Fin M, 1 < r.layer a →
      ∑ b : Fin M, f' a b * p' a b = ∑ u : Fin N, f (e a).val u * (p (e a).val u - δ) := by
    intro a ha
    have hsub : ∑ b : Fin M, f (e a).val (e b).val * (p (e a).val (e b).val - δ) =
        ∑ u ∈ S, f (e a).val u * (p (e a).val u - δ) := by
      refine Finset.sum_bij (fun b _ => (e b).val) ?_ ?_ ?_ ?_
      · intro b _; exact (e b).property
      · intro b1 _ b2 _ h; exact e.injective (Subtype.ext h)
      · intro u hu; exact ⟨e.symm ⟨u, hu⟩, mem_univ _, by simp⟩
      · intro _ _; rfl
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro u _ huS
    by_contra hne
    have hf0 : f (e a).val u ≠ 0 := fun h0 => hne (by simp [h0])
    have hlu := (edge (e a).val u hf0).1
    have huk : k < s.layer u := by dsimp [r] at ha; omega
    exact huS ((hclosed (e a).val u huk hf0).mp (e a).property)
  have hr_bal : IsBalanced r := by
    refine recover_balanced hr_valid (f := f') (p := p') (w := w') (q := q')
      (fun a b => nn (e a).val (e b).val) ?_ ?_ ?_ ?_ ?_ ?_
    · intro a b hne
      obtain ⟨hl, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := edge (e a).val (e b).val hne
      have ha := habove (e a).val (e a).property
      have hb := habove (e b).val (e b).property
      exact ⟨by dsimp [r]; omega, ⟨by dsimp [r, p']; linarith, by dsimp [r, p']; linarith⟩,
        ⟨by dsimp [r, p']; linarith, by dsimp [r, p']; linarith⟩⟩
    · intro b; dsimp [w']; rw [hsum_in b, hw]
    · intro b
      dsimp [w', q', r]
      rw [hsum_in_m b]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h1 := hq (e b).val
      have h2 := hw (e b).val
      rw [mul_sub, h1, h2]
      ring
    · intro a ha
      have hgt := habove (e a).val (e a).property
      have hlay : s.layer (e a).val = k + 1 := by dsimp [r] at ha; omega
      have hle := hnot (e a).val (e a).property hlay
      dsimp [q']; linarith
    · intro a ha
      rw [hsum_out a ha]
      have hgt : 1 < s.layer (e a).val := by dsimp [r] at ha; omega
      exact wt (e a).val hgt
    · intro a ha
      rw [hsum_out_m a ha]
      have hgt : 1 < s.layer (e a).val := by dsimp [r] at ha; omega
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [mom (e a).val hgt, wt (e a).val hgt]
      dsimp [w', q']; ring
  obtain ⟨t, ht, hsb, hoh⟩ := extend_from_ih hN hM hcard ih r hr_bal
  have hri : s.x i - δ + 1 / 2 ≤ overhang hM r := by
    have := Finset.le_sup' (fun a : Fin M => r.x a + 1 / 2) (mem_univ (e.symm ⟨i, hiS⟩))
    have hx : r.x (e.symm ⟨i, hiS⟩) = s.x i - δ := by
      dsimp [r]; simp
    rw [hx] at this; exact this
  exact hno ⟨t, ht, hsb, by linarith⟩

/-! ## Section 3: Clause 7 (Row-two load and pressure bound) -/

private lemma clause7_row2_bound {N : ℕ} {s : Stack N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hB2 : 2 ≤ (univ.filter fun k => s.layer k = 1).card)
    {j : Fin N} (hj : s.layer j = 2) :
    w j ≤ (N : ℝ) - 1 ∧ q j ≤ 1 - (w j + 1 / 2) / ((N : ℝ) - 1) := by
  set L1 := univ.filter fun k : Fin N => s.layer k = 1
  set L2 := univ.filter fun k : Fin N => s.layer k = 2
  have hsumL1 : ∑ b ∈ L1, w b = (N : ℝ) := by
    have h1 := sum_layer_w valid edge hw wt 1 le_rfl
    have h2 : univ.filter (fun k : Fin N => 1 ≤ s.layer k) = univ := by
      ext k; simp [(valid.1 k).1]
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hsumL2 : ∑ k ∈ L2, w k = ((univ.filter fun k : Fin N => 2 ≤ s.layer k).card : ℝ) :=
    sum_layer_w valid edge hw wt 2 (by omega)
  have hcard2 : (univ.filter fun k : Fin N => 2 ≤ s.layer k).card + L1.card = N := by
    have hunion : univ.filter (fun k : Fin N => 2 ≤ s.layer k) ∪ L1 = univ := by
      ext k; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, L1]
      have := (valid.1 k).1; omega
    have hdisj : Disjoint (univ.filter fun k : Fin N => 2 ≤ s.layer k) L1 := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hW_le_N2 : w j ≤ (N : ℝ) - 2 := by
    have hjL2 : j ∈ L2 := mem_filter.mpr ⟨mem_univ _, hj⟩
    have hle : w j ≤ ∑ k ∈ L2, w k :=
      Finset.single_le_sum (fun k _ => (w_pos nn hw k).le) hjL2
    have hB_r : (2 : ℝ) ≤ (L1.card : ℝ) := by exact_mod_cast hB2
    have hcard_r : ((univ.filter fun k : Fin N => 2 ≤ s.layer k).card : ℝ) + (L1.card : ℝ) = (N : ℝ) := by
      exact_mod_cast hcard2
    linarith
  have hM_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have := w_ge_one nn hw j; linarith
  refine ⟨by linarith, ?_⟩
  -- Choose the rightmost support `b` of `j` (necessarily in `L1`)
  obtain ⟨b, hfb_ne, hbr⟩ := support (w_ge_one nn hw) wt (by omega : 1 < s.layer j)
  have hb1 : s.layer b = 1 := by have := (edge j b hfb_ne).1; omega
  have hbL1 : b ∈ L1 := mem_filter.mpr ⟨mem_univ _, hb1⟩
  have hx2_lt : s.x b < 1 / 2 := x_lt_half_of_layer1 nn edge hw hq floor hb1
  set M : ℝ := (N : ℝ) - 1
  set W : ℝ := w j
  set F2 : ℝ := f j b
  set F1 : ℝ := W - F2
  set u : ℝ := 1 / 2 - s.x b
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hW_ge1 : 1 ≤ W := w_ge_one nn hw j
  have hW_pos : 0 < W := by linarith
  have hF2_nn : 0 ≤ F2 := nn j b
  have hF1_eq : F1 = ∑ k ∈ univ.erase b, f j k := by
    have h1 := wt j (by omega : 1 < s.layer j)
    rw [← Finset.add_sum_erase _ _ (mem_univ b)] at h1
    dsimp [F1, F2, W]; linarith
  have hF1_nn : 0 ≤ F1 := by
    rw [hF1_eq]; exact Finset.sum_nonneg fun k _ => nn j k
  -- Bound `w b ≤ M - F1` using `∑_{k ∈ L1} w k = N` and `L1.card ≥ 2`
  have hwb_le : w b ≤ M - F1 := by
    have hother : ∑ k ∈ L1.erase b, w k = (N : ℝ) - w b := by
      have := Finset.add_sum_erase L1 w hbL1
      linarith
    have hother_ge : 1 + F1 ≤ ∑ k ∈ L1.erase b, w k := by
      have hcard_er : 1 ≤ (L1.erase b).card := by
        rw [Finset.card_erase_of_mem hbL1]; omega
      have h1 : ∑ k ∈ L1.erase b, (1 + f j k) ≤ ∑ k ∈ L1.erase b, w k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hw k]
        exact add_le_add le_rfl (Finset.single_le_sum (fun t _ => nn t k) (mem_univ j))
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have hsum_er : ∑ k ∈ L1.erase b, f j k = F1 := by
        rw [hF1_eq]
        refine Finset.sum_subset (Finset.erase_subset_erase b (Finset.subset_univ L1)) ?_
        intro k hk hnot
        by_contra hne
        have hk1 : s.layer k = 1 := by have := (edge j k hne).1; omega
        exact hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, mem_filter.mpr ⟨mem_univ _, hk1⟩⟩)
      have hcard_r : (1 : ℝ) ≤ ((L1.erase b).card : ℝ) := by exact_mod_cast hcard_er
      linarith
    dsimp [M]; linarith
  -- Bound moments from `b` and from `k ≠ b`
  have hleft : ∀ k, k ≠ b → f j k ≠ 0 → p j k ≤ s.x b - 1 / 2 := by
    intro k hne hnz
    have hk1 : s.layer k = 1 := by have := (edge j k hnz).1; omega
    have hsep := valid.2 k b hne (by omega)
    have hxk := hbr k hnz
    rw [abs_of_nonpos (sub_nonpos.mpr hxk)] at hsep
    linarith [(edge j k hnz).2.2.2]
  have hmom_other : ∑ k ∈ univ.erase b, f j k * p j k ≤ F1 * (s.x b - 1 / 2) := by
    rw [hF1_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    by_cases hnz : f j k = 0
    · simp [hnz]
    · exact mul_le_mul_of_nonneg_left (hleft k (Finset.mem_erase.mp hk).1 hnz) (nn j k)
  have hWq_eq : W * q j = F2 * p j b + ∑ k ∈ univ.erase b, f j k * p j k := by
    have := mom j (by omega : 1 < s.layer j)
    rw [← Finset.add_sum_erase _ _ (mem_univ b)] at this
    dsimp [W, F2]; linarith
  -- Way 1: `W * q j ≤ F2 - W * u`
  have hway1 : W * q j ≤ F2 - W * u := by
    have hp2 : p j b ≤ s.x b + 1 / 2 := (edge j b hfb_ne).2.2.2
    have h1 : F2 * p j b ≤ F2 * (s.x b + 1 / 2) := mul_le_mul_of_nonneg_left hp2 hF2_nn
    dsimp [F1, u] at hmom_other ⊢
    nlinarith
  -- Way 2: `W * q j ≤ (w b - W) * u - 1/2`
  have hway2 : W * q j ≤ (w b - W) * u - 1 / 2 := by
    have hqb0 : w b * q b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (w_pos nn hw b).le (floor b hb1)
    have hqb_eq := hq b
    have hwb_eq := hw b
    rw [← Finset.add_sum_erase _ _ (mem_univ j)] at hqb_eq hwb_eq
    have hother_b : (w b - 1 - F2) * (s.x b - 1 / 2) ≤ ∑ k ∈ univ.erase j, f k b * p k b := by
      have hsum_f : ∑ k ∈ univ.erase j, f k b = w b - 1 - F2 := by dsimp [F2]; linarith
      rw [← hsum_f, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hnz : f k b = 0
      · simp [hnz]
      · exact mul_le_mul_of_nonneg_left (edge k b hnz).2.2.1 (nn k b)
    dsimp [F1, F2, u] at hmom_other hWq_eq hother_b ⊢
    nlinarith
  -- Target RHS: `W * (1 - (W + 1/2) / M) = W - (W^2 + W/2) / M`
  rw [← mul_le_mul_iff_right₀ hW_pos]
  by_cases hwb_le_W : w b ≤ W
  · -- Then `(w b - W) * u ≤ 0`, so `W * q j ≤ -1/2 ≤ W * (1 - (W + 1/2) / M)`
    have h1 : W * q j ≤ -1 / 2 := by nlinarith
    have h2 : (0 : ℝ) ≤ W * (1 - (W + 1 / 2) / M) := by
      refine mul_nonneg hW_pos.le ?_
      rw [sub_nonneg, div_le_one hM_pos]
      dsimp [M, W]; linarith
    linarith
  · push Not at hwb_le_W
    have hMF1_gt_W : W < M - F1 := lt_of_lt_of_le hwb_le_W hwb_le
    have hMF1_pos : 0 < M - F1 := by linarith
    have hway2' : W * q j ≤ (M - F1 - W) * u - 1 / 2 := by nlinarith
    -- Eliminate `u`: `(M - F1) * (W * q j) ≤ (M - F1 - W) * F2 - W / 2`
    have helim : (M - F1) * (W * q j) ≤ (M - F1 - W) * F2 - W / 2 := by
      nlinarith [hway1, hway2', hMF1_gt_W]
    -- Show `((M - F1 - W) * F2 - W / 2) / (M - F1) ≤ W * (1 - (W + 1/2) / M)`
    -- Equivalently, `M * ((M - F1 - W) * F2 - W / 2) ≤ (M - F1) * (W * M - W * (W + 1/2))`
    have halg : M * ((M - F1 - W) * F2 - W / 2) ≤ (M - F1) * (W * M - W * (W + 1 / 2)) := by
      have hdiff :
          (M - F1) * (W * M - W * (W + 1 / 2)) - M * ((M - F1 - W) * F2 - W / 2) =
          F1 * ((M - W) ^ 2 + W / 2) + M * F1 * F2 := by
        dsimp [F1]; ring
      have hnn : 0 ≤ F1 * ((M - W) ^ 2 + W / 2) + M * F1 * F2 := by positivity
      linarith
    have h1 : W * q j ≤ ((M - F1 - W) * F2 - W / 2) / (M - F1) := by
      rw [le_div_iff₀ hMF1_pos]; linarith
    have h2 : ((M - F1 - W) * F2 - W / 2) / (M - F1) ≤ W * (1 - (W + 1 / 2) / M) := by
      have hrew : W * (1 - (W + 1 / 2) / M) = (W * M - W * (W + 1 / 2)) / M := by
        field_simp
      rw [hrew, div_le_div_iff₀ hMF1_pos hM_pos]
      linarith
    linarith

/-! ## Section 4: Clauses 4 and 5 (Row-two height, pressure width, and block count) -/

private lemma harmC_mono {m n : ℕ} (h : m ≤ n) : harmC m ≤ harmC n := by
  unfold harmC
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ => by positivity

private lemma one_1 : One 1 0 := by
  refine ⟨0, by norm_num, by norm_num, Empty, inferInstance, Empty.elim, Empty.elim,
    fun i _ => i.elim, fun i _ => i.elim, fun i _ => i.elim, fun i _ => i.elim,
    by simp, fun i => i.elim, fun i _ => i.elim,
    fun s t st => (st (Subsingleton.elim s t)).elim, Or.inr ⟨0, le_rfl⟩,
    fun i _ => i.elim, fun i _ => i.elim, fun i _ => i.elim, fun i _ => i.elim,
    fun i => i.elim, fun i => i.elim,
    fun _ => by simp, fun _ => by simp⟩

/-- A balanced 3-block `[1, 2]` single-base stack achieving overhang `1` (`z = 1/2`). -/
private lemma one_3_half : One 3 (1 / 2) := by
  refine ⟨0, by norm_num, by norm_num, Fin 2, inferInstance, ![-1 / 2, 1 / 2], ![2, 2],
    fun _ _ => 0, fun _ _ => 0, fun _ _ => 1, fun i _ => ![-1 / 2, 1 / 2] i,
    by simp, ?_, ?_, fun s t st => (st (Subsingleton.elim s t)).elim, ?_,
    fun _ _ => le_rfl, fun _ _ => zero_le_one,
    fun _ _ h => (h rfl).elim, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i j hij _
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · norm_num
    · norm_num
    · exact (hij rfl).elim
  · exact Or.inl ⟨1, by norm_num⟩
  · intro i _ _; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro _; norm_num [Fin.sum_univ_two]
  · intro _; norm_num [Fin.sum_univ_two]

/-- The lowest rightmost block `i` must lie in layer `≥ 2`. -/
private lemma two_le_layer_i {N : ℕ} (hN : 0 < N) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (hB2 : 2 ≤ (univ.filter fun k => s.layer k = 1).card)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t) :
    2 ≤ s.layer i := by
  by_contra hlt
  have hi1 : s.layer i = 1 := by have := (valid.1 i).1; omega
  set L2 := univ.filter fun k : Fin N => s.layer k = 2
  by_cases hL2 : L2.Nonempty
  · have hdisj : Disjoint (univ.filter fun k : Fin N => s.layer k = 1) L2 := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have h3 : 3 ≤ N := by
      have hcard := Finset.card_le_univ ((univ.filter fun k : Fin N => s.layer k = 1) ∪ L2)
      rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
      have hL2p : 1 ≤ L2.card := Finset.Nonempty.card_pos hL2
      omega
    have hxi : s.x i < 1 / 2 := x_lt_half_of_layer1 nn edge hw hq floor hi1
    have hone := column h3 one_3_half
    obtain ⟨t, ht, hsb, hoh⟩ := finish hN hone
    have hcm : harmC 3 ≤ harmC N := harmC_mono h3
    exact hno ⟨t, ht, hsb, by linarith⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hL2
    have hsum2 := sum_layer_w valid edge hw wt 2 (by omega)
    change ∑ j ∈ L2, w j = ((univ.filter fun j : Fin N => 2 ≤ s.layer j).card : ℝ) at hsum2
    rw [hL2, Finset.sum_empty] at hsum2
    have hall1 : ∀ k : Fin N, s.layer k = 1 := by
      intro k
      have hk1 := (valid.1 k).1
      by_contra hne
      have hk2 : k ∈ univ.filter (fun j : Fin N => 2 ≤ s.layer j) :=
        mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hpos : (0 : ℝ) < ((univ.filter fun j : Fin N => 2 ≤ s.layer j).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k, hk2⟩)
      linarith
    have hfz : ∀ k : Fin N, f k i = 0 := by
      intro k; by_contra hne
      have := (edge k i hne).1; have := hall1 k; omega
    have hwi : w i = 1 := by rw [hw i]; simp [hfz]
    have hqi : s.x i ≤ 0 := by
      have h1 := hq i; simp [hfz, hwi] at h1
      linarith [floor i hi1]
    have hone := column (by omega : 1 ≤ N) one_1
    obtain ⟨t, ht, hsb, hoh⟩ := finish hN hone
    have hcm : harmC 1 ≤ harmC N := harmC_mono (by omega)
    exact hno ⟨t, ht, hsb, by linarith⟩

/-- Unified base-replacement contradiction: replacing the `B` bottom-layer blocks by `K < B`
valid disjoint base blocks (`1 ≤ K`) supporting `L2` with nonpositive base moments yields a
balanced stack of size `< N` with the same overhang, contradicting `hno` via `ih`. -/
private lemma base_replace_contradiction {N : ℕ} (hN : 0 < N)
    (ih : ∀ M < N, ∀ (hM : 0 < M) (r : Stack M), IsBalanced r →
      ∃ t : Stack M, IsBalanced t ∧ HasSingleBase t ∧ overhang hM r ≤ overhang hM t)
    {s : Stack N} {i : Fin N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hi2 : 2 ≤ s.layer i)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t)
    {K : ℕ} (hK1 : 1 ≤ K) (hKB : K < (univ.filter fun k => s.layer k = 1).card)
    (c : Fin K → ℝ) (hsp : ∀ a b, a ≠ b → 1 ≤ |c a - c b|)
    (F' P' : Fin N → Fin K → ℝ)
    (hF'0 : ∀ j a, s.layer j = 2 → 0 ≤ F' j a)
    (hF'c : ∀ j a, s.layer j = 2 → F' j a ≠ 0 →
      P' j a ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      P' j a ∈ Set.Icc (c a - 1 / 2) (c a + 1 / 2))
    (hF'w : ∀ j, s.layer j = 2 → ∑ a, F' j a = w j)
    (hF'm : ∀ j, s.layer j = 2 → ∑ a, F' j a * P' j a = w j * q j)
    (hF'floor : ∀ a, c a + ∑ j ∈ univ.filter (fun k => s.layer k = 2), F' j a * P' j a ≤ 0) :
    False := by
  set U := univ.filter fun j : Fin N => 2 ≤ s.layer j
  set L1 := univ.filter fun j : Fin N => s.layer j = 1
  set L2 := univ.filter fun j : Fin N => s.layer j = 2
  have hcard_split : U.card + L1.card = N := by
    have hunion : U ∪ L1 = univ := by
      ext j; simp only [U, L1, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have := (valid.1 j).1; omega
    have hdisj : Disjoint U L1 := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  set M := U.card + K
  have hM_pos : 0 < M := by omega
  have hM_lt : M < N := by omega
  have hchain : ∀ m (j : Fin N), j ∈ U → m < s.layer j - 1 →
      ∃ u ∈ U, s.layer u = s.layer j - m := by
    intro m
    induction m with
    | zero => intro j hj _; exact ⟨j, hj, by omega⟩
    | succ m ihm =>
      intro j hj hm
      have hgt : 1 < s.layer j := by have := (mem_filter.mp hj).2; omega
      obtain ⟨b, hne, _⟩ := support (w_ge_one nn hw) wt hgt
      have hlb : s.layer j = s.layer b + 1 := (edge j b hne).1
      have hbU : b ∈ U := mem_filter.mpr ⟨mem_univ _, by omega⟩
      obtain ⟨u, huU, hlu⟩ := ihm b hbU (by omega)
      exact ⟨u, huU, by omega⟩
  have hlayer_le_M : ∀ j ∈ U, s.layer j ≤ M := by
    intro j hj
    set L := s.layer j - 1
    have hmem : ∀ t ∈ range L, ∃ u ∈ U, s.layer u = s.layer j - t :=
      fun t ht => hchain t j hj (mem_range.mp ht)
    choose g hgU hgl using hmem
    have hinj : Set.InjOn (fun t => if h : t ∈ range L then g t h else i) (range L : Set ℕ) := by
      intro t1 ht1 t2 ht2 heq
      simp only [Finset.mem_coe] at ht1 ht2
      simp only [ht1, ht2, ↓reduceDIte] at heq
      have h1 := hgl t1 ht1; have h2 := hgl t2 ht2; rw [heq] at h1
      have := mem_range.mp ht1; have := mem_range.mp ht2; omega
    have himg : (range L).image (fun t => if h : t ∈ range L then g t h else i) ⊆ U := by
      intro u hu; obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      simp only [ht, ↓reduceDIte]; exact hgU t ht
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
    have := (mem_filter.mp hj).2; omega
  let e : Fin M ≃ {j : Fin N // j ∈ U} ⊕ Fin K :=
    (Fintype.equivFinOfCardEq (by simp [M])).symm
  let X : {j : Fin N // j ∈ U} ⊕ Fin K → ℝ := Sum.elim (fun u => s.x u.val) c
  let L : {j : Fin N // j ∈ U} ⊕ Fin K → ℕ := Sum.elim (fun u => s.layer u.val) (fun _ => 1)
  let FF : ({j : Fin N // j ∈ U} ⊕ Fin K) → ({j : Fin N // j ∈ U} ⊕ Fin K) → ℝ :=
    Sum.elim
      (fun u => Sum.elim (fun v => f u.val v.val) (fun a => if s.layer u.val = 2 then F' u.val a else 0))
      (fun _ _ => 0)
  let PP : ({j : Fin N // j ∈ U} ⊕ Fin K) → ({j : Fin N // j ∈ U} ⊕ Fin K) → ℝ :=
    Sum.elim
      (fun u => Sum.elim (fun v => p u.val v.val) (fun a => P' u.val a))
      (fun _ _ => 0)
  let WW : ({j : Fin N // j ∈ U} ⊕ Fin K) → ℝ :=
    Sum.elim (fun u => w u.val) (fun a => 1 + ∑ u : {j : Fin N // j ∈ U},
      if s.layer u.val = 2 then F' u.val a else 0)
  let QQ : ({j : Fin N // j ∈ U} ⊕ Fin K) → ℝ :=
    Sum.elim (fun u => q u.val)
      (fun a => (c a + ∑ u : {j : Fin N // j ∈ U},
        (if s.layer u.val = 2 then F' u.val a else 0) * P' u.val a) / WW (Sum.inr a))
  have hWW_pos : ∀ a : Fin K, 0 < WW (Sum.inr a) := by
    intro a; dsimp [WW]
    refine add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun u _ => ?_)
    split_ifs with hu2
    · exact hF'0 u.val a hu2
    · exact le_rfl
  let r : Stack M := ⟨fun x => X (e x), fun x => L (e x)⟩
  have hr_valid : IsValidPlacement r := by
    constructor
    · intro x
      change 1 ≤ L (e x) ∧ L (e x) ≤ M
      rcases e x with u | a
      · have hu := (mem_filter.mp u.property).2
        have hle := hlayer_le_M u.val u.property
        exact ⟨by dsimp [L]; omega, hle⟩
      · exact ⟨by dsimp [L]; omega, by dsimp [L]; omega⟩
    · intro x y hxy hle
      have hne : e x ≠ e y := fun h => hxy (e.injective h)
      change L (e x) = L (e y) at hle
      change 1 ≤ |X (e x) - X (e y)|
      revert hne hle
      rcases e x with u | a <;> rcases e y with v | b
      · intro hne hle
        exact valid.2 u.val v.val (fun h => hne (by rw [Subtype.ext h])) hle
      · intro _ hle; have := (mem_filter.mp u.property).2; dsimp [L] at hle; omega
      · intro _ hle; have := (mem_filter.mp v.property).2; dsimp [L] at hle; omega
      · intro hne _; exact hsp a b (fun h => hne (by rw [h]))
  have hsum_U : ∀ (g : Fin N → ℝ), (∑ u : {j : Fin N // j ∈ U}, g u.val) = ∑ j ∈ U, g j := by
    intro g
    refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
    · intro u _; exact u.property
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro j hj; exact ⟨⟨j, hj⟩, mem_univ _, rfl⟩
    · intro _ _; rfl
  have hsum_L2 : ∀ (g : Fin N → ℝ),
      (∑ u : {j : Fin N // j ∈ U}, if s.layer u.val = 2 then g u.val else 0) =
      ∑ j ∈ L2, g j := by
    intro g
    rw [hsum_U (fun j => if s.layer j = 2 then g j else 0), ← Finset.sum_filter]
    congr 1; ext j; simp only [U, L2, mem_filter, mem_univ, true_and]; omega
  have hr_bal : IsBalanced r := by
    refine recover_balanced hr_valid
      (f := fun x y => FF (e x) (e y)) (p := fun x y => PP (e x) (e y))
      (w := fun x => WW (e x)) (q := fun x => QQ (e x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y
      rcases e x with u | a <;> rcases e y with v | b
      · exact nn u.val v.val
      · dsimp only [FF, Sum.elim_inl, Sum.elim_inr]
        split_ifs with hu2
        · exact hF'0 u.val b hu2
        · exact le_rfl
      · exact le_rfl
      · exact le_rfl
    · intro x y hne
      dsimp only [r]
      rcases h1 : e x with u | a <;> rcases h2 : e y with v | b <;>
        rw [h1, h2] at hne
      · exact edge u.val v.val hne
      · dsimp only [FF, Sum.elim_inl, Sum.elim_inr] at hne
        have hu2 : s.layer u.val = 2 := by by_contra h; simp [h] at hne
        simp only [hu2, ↓reduceIte] at hne
        dsimp only [X, L, PP, Sum.elim_inl, Sum.elim_inr]
        exact ⟨by omega, hF'c u.val b hu2 hne⟩
      · exact (hne rfl).elim
      · exact (hne rfl).elim
    · intro x
      rw [Equiv.sum_comp e (fun y => FF y (e x))]
      rcases e x with u | a
      · simp only [Fintype.sum_sum_type, FF, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero, WW]
        rw [hsum_U (fun j => f j u.val), hw u.val]
        congr 1
        symm
        refine Finset.sum_subset (Finset.subset_univ U) ?_
        intro j _ hjU; by_contra hne
        have hl := (edge j u.val hne).1
        have hu := (mem_filter.mp u.property).2
        exact hjU (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      · simp only [Fintype.sum_sum_type, FF, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero, WW]
    · intro x
      dsimp only [r]
      rw [Equiv.sum_comp e (fun y => FF y (e x) * PP y (e x))]
      rcases e x with u | a
      · simp only [Fintype.sum_sum_type, FF, PP, Sum.elim_inl, Sum.elim_inr, zero_mul,
          Finset.sum_const_zero, add_zero, WW, QQ, X]
        rw [hsum_U (fun j => f j u.val * p j u.val), hq u.val]
        congr 1
        symm
        refine Finset.sum_subset (Finset.subset_univ U) ?_
        intro j _ hjU; by_contra hne
        have hf0 : f j u.val ≠ 0 := fun h0 => hne (by simp [h0])
        have hl := (edge j u.val hf0).1
        have hu := (mem_filter.mp u.property).2
        exact hjU (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      · simp only [Fintype.sum_sum_type, FF, PP, Sum.elim_inl, Sum.elim_inr, zero_mul,
          Finset.sum_const_zero, add_zero, QQ, X]
        exact mul_div_cancel₀ _ (hWW_pos a).ne'
    · intro x hx
      dsimp only [r] at hx
      rcases h1 : e x with u | a <;> rw [h1] at hx
      · have := (mem_filter.mp u.property).2; dsimp [L] at hx; omega
      · dsimp only [QQ, Sum.elim_inr]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (hWW_pos a).le
        have hrew : (∑ u : {j : Fin N // j ∈ U},
            (if s.layer u.val = 2 then F' u.val a else 0) * P' u.val a) =
            ∑ j ∈ L2, F' j a * P' j a := by
          have : ∀ u : {j : Fin N // j ∈ U},
              (if s.layer u.val = 2 then F' u.val a else 0) * P' u.val a =
              if s.layer u.val = 2 then F' u.val a * P' u.val a else 0 := by
            intro u; split_ifs <;> ring
          simp_rw [this]
          exact hsum_L2 (fun j => F' j a * P' j a)
        rw [hrew]; exact hF'floor a
    · intro x hx
      dsimp only [r] at hx
      rw [Equiv.sum_comp e (fun y => FF (e x) y)]
      rcases h1 : e x with u | a <;> rw [h1] at hx
      · simp only [Fintype.sum_sum_type, FF, Sum.elim_inl, Sum.elim_inr, WW]
        by_cases hu2 : s.layer u.val = 2
        · have hz : ∀ v : {j : Fin N // j ∈ U}, f u.val v.val = 0 := by
            intro v; by_contra hne
            have hl := (edge u.val v.val hne).1
            have hv := (mem_filter.mp v.property).2; omega
          simp [hu2, hz, hF'w u.val hu2]
        · have hgt : 2 < s.layer u.val := by have := (mem_filter.mp u.property).2; omega
          simp only [hu2, ↓reduceIte, Finset.sum_const_zero, add_zero]
          rw [hsum_U (fun j => f u.val j), ← wt u.val (by omega)]
          refine Finset.sum_subset (Finset.subset_univ U) ?_
          intro j _ hjU; by_contra hne
          have hl := (edge u.val j hne).1
          exact hjU (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      · dsimp [L] at hx; omega
    · intro x hx
      dsimp only [r] at hx
      rw [Equiv.sum_comp e (fun y => FF (e x) y * PP (e x) y)]
      rcases h1 : e x with u | a <;> rw [h1] at hx
      · simp only [Fintype.sum_sum_type, FF, PP, Sum.elim_inl, Sum.elim_inr, WW, QQ]
        by_cases hu2 : s.layer u.val = 2
        · have hz : ∀ v : {j : Fin N // j ∈ U}, f u.val v.val = 0 := by
            intro v; by_contra hne
            have hl := (edge u.val v.val hne).1
            have hv := (mem_filter.mp v.property).2; omega
          simp [hu2, hz, hF'm u.val hu2]
        · have hgt : 2 < s.layer u.val := by have := (mem_filter.mp u.property).2; omega
          simp only [hu2, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
          rw [hsum_U (fun j => f u.val j * p u.val j), ← mom u.val (by omega)]
          refine Finset.sum_subset (Finset.subset_univ U) ?_
          intro j _ hjU; by_contra hne
          have hf0 : f u.val j ≠ 0 := fun h0 => hne (by simp [h0])
          have hl := (edge u.val j hf0).1
          exact hjU (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      · dsimp [L] at hx; omega
  obtain ⟨t, ht, hsb, hoh⟩ := extend_from_ih hN hM_pos hM_lt ih r hr_bal
  have hiU : i ∈ U := mem_filter.mpr ⟨mem_univ _, hi2⟩
  have hri : s.x i + 1 / 2 ≤ overhang hM_pos r := by
    have := Finset.le_sup' (fun x : Fin M => r.x x + 1 / 2) (mem_univ (e.symm (Sum.inl ⟨i, hiU⟩)))
    have hx : r.x (e.symm (Sum.inl ⟨i, hiU⟩)) = s.x i := by
      dsimp [r, X]; simp
    rw [hx] at this; exact this
  have hcm : harmC M ≤ harmC N := harmC_mono hM_lt.le
  exact hno ⟨t, ht, hsb, by linarith⟩

/-- Helper: rightmost base `b_B ∈ L1`, positive `M2 = max_{L2} q`, and `M2 ≤ x(b_B) + 1/2 < 1`. -/
private lemma row2_max_data {N : ℕ} (hN : 0 < N)
    (ih : ∀ M < N, ∀ (hM : 0 < M) (r : Stack M), IsBalanced r →
      ∃ t : Stack M, IsBalanced t ∧ HasSingleBase t ∧ overhang hM r ≤ overhang hM t)
    {s : Stack N} {i : Fin N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hB2 : 2 ≤ (univ.filter fun k => s.layer k = 1).card)
    (hi2 : 2 ≤ s.layer i)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t) :
    ∃ (bB umax : Fin N),
      s.layer bB = 1 ∧ (∀ b, s.layer b = 1 → s.x b ≤ s.x bB) ∧ s.x bB < 1 / 2 ∧
      s.layer umax = 2 ∧ (∀ j, s.layer j = 2 → q j ≤ q umax) ∧
      0 < q umax ∧ q umax ≤ s.x bB + 1 / 2 := by
  set L1 := univ.filter fun k : Fin N => s.layer k = 1
  set L2 := univ.filter fun k : Fin N => s.layer k = 2
  set U := univ.filter fun k : Fin N => 2 ≤ s.layer k
  have hL1_ne : L1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨bB, hbB_mem, hbB_max⟩ := Finset.exists_max_image L1 s.x hL1_ne
  have hbB1 : s.layer bB = 1 := (mem_filter.mp hbB_mem).2
  have hbB_r : ∀ b, s.layer b = 1 → s.x b ≤ s.x bB :=
    fun b hb => hbB_max b (mem_filter.mpr ⟨mem_univ _, hb⟩)
  have hxbB_lt : s.x bB < 1 / 2 := x_lt_half_of_layer1 nn edge hw hq floor hbB1
  have hiU : i ∈ U := mem_filter.mpr ⟨mem_univ _, hi2⟩
  have hU_lt : U.card < N := by
    have hdisj : Disjoint U L1 := by rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hcard := Finset.card_le_univ (U ∪ L1)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
    omega
  have hcut := clause8_cuts hN ih valid nn edge hw hq wt mom hno 1 U hiU hU_lt
    (fun j hj => by have := (mem_filter.mp hj).2; omega)
    (fun j b hb hne => by
      have hl := (edge j b hne).1
      simp only [U, mem_filter, mem_univ, true_and]; omega)
  obtain ⟨j0, _, hj02, hj0_gt⟩ := hcut
  have hL2_ne : L2.Nonempty := ⟨j0, mem_filter.mpr ⟨mem_univ _, hj02⟩⟩
  obtain ⟨umax, humax_mem, humax_max⟩ := Finset.exists_max_image L2 q hL2_ne
  have humax2 : s.layer umax = 2 := (mem_filter.mp humax_mem).2
  have humax_r : ∀ j, s.layer j = 2 → q j ≤ q umax :=
    fun j hj => humax_max j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have hharm_pos : 0 < harmC N - harmC U.card := by
    have h1 : harmC (U.card + 1) ≤ harmC N := harmC_mono (by omega)
    rw [harmC_succ] at h1
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) / ((U.card : ℝ) + 1) := by positivity
    linarith
  have hM2_pos : 0 < q umax := lt_of_lt_of_le (lt_trans hharm_pos hj0_gt) (humax_r j0 hj02)
  have hM2_le : q umax ≤ s.x bB + 1 / 2 := by
    have hwp := w_pos nn hw umax
    rw [← mul_le_mul_iff_right₀ hwp, ← mom umax (by omega), ← wt umax (by omega), Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hnz : f umax b = 0
    · simp [hnz]
    · have hb1 : s.layer b = 1 := by have := (edge umax b hnz).1; omega
      have hxb := hbB_r b hb1
      exact mul_le_mul_of_nonneg_left (by linarith [(edge umax b hnz).2.2.2]) (nn umax b)
  exact ⟨bB, umax, hbB1, hbB_r, hxbB_lt, humax2, humax_r, hM2_pos, hM2_le⟩

/-- Split helper for a row-2 block `j` relative to the rightmost base `bB` and `M2 = max_{L2} q`. -/
private lemma row2_split_props {N : ℕ} {s : Stack N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    {bB : Fin N} (hbB1 : s.layer bB = 1) (hbB_r : ∀ b, s.layer b = 1 → s.x b ≤ s.x bB)
    (hxbB_lt : s.x bB < 1 / 2) {M2 : ℝ} (hM2_le : M2 ≤ s.x bB + 1 / 2)
    {j : Fin N} (hj : s.layer j = 2) :
    0 ≤ w j - f j bB ∧
    w j * q j - f j bB * p j bB ≤ 0 ∧
    (f j bB ≠ 0 → q j < M2 - 1 →
      0 < w j - f j bB ∧
      p j bB ∈ Set.Icc (M2 - 1) M2 ∧
      (w j * q j - f j bB * p j bB) / (w j - f j bB) ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      (w j * q j - f j bB * p j bB) / (w j - f j bB) ∈ Set.Icc (M2 - 2) (M2 - 1)) := by
  have hwt := wt j (by omega)
  have hmom := mom j (by omega)
  rw [← Finset.add_sum_erase _ _ (mem_univ bB)] at hwt hmom
  have hfeq : ∑ b ∈ univ.erase bB, f j b = w j - f j bB := by linarith
  have hnum_eq : w j * q j - f j bB * p j bB = ∑ b ∈ univ.erase bB, f j b * p j b := by linarith
  have hFrem_nn : 0 ≤ w j - f j bB := by
    rw [← hfeq]; exact Finset.sum_nonneg fun b _ => nn j b
  have hsub_le : ∀ b ∈ univ.erase bB, f j b * p j b ≤ f j b * (s.x bB - 1 / 2) := by
    intro b hb
    by_cases hnz : f j b = 0
    · simp [hnz]
    · have hb1 : s.layer b = 1 := by have := (edge j b hnz).1; omega
      have hsep := valid.2 b bB (Finset.mem_erase.mp hb).1 (by omega)
      have hxb := hbB_r b hb1
      rw [abs_of_nonpos (sub_nonpos.mpr hxb)] at hsep
      exact mul_le_mul_of_nonneg_left (by linarith [(edge j b hnz).2.2.2]) (nn j b)
  have hmain_le : w j * q j - f j bB * p j bB ≤ 0 := by
    rw [hnum_eq]
    have h1 := Finset.sum_le_sum hsub_le
    rw [← Finset.sum_mul, hfeq] at h1
    exact h1.trans (mul_nonpos_of_nonneg_of_nonpos hFrem_nn (by linarith))
  refine ⟨hFrem_nn, hmain_le, fun hfb hlt => ?_⟩
  have hp_ge : M2 - 1 ≤ p j bB := by linarith [(edge j bB hfb).2.2.1]
  have hxj_le : s.x j - 1 / 2 ≤ q j := by
    have hwp := w_pos nn hw j
    rw [← mul_le_mul_iff_right₀ hwp, ← mom j (by omega), ← wt j (by omega), Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hnz : f j b = 0
    · simp [hnz]
    · exact mul_le_mul_of_nonneg_left (edge j b hnz).2.1.1 (nn j b)
  have hp_le : p j bB ≤ M2 := by linarith [(edge j bB hfb).2.1.2]
  have hFrem_pos : 0 < w j - f j bB := by
    by_contra hle
    have h0 : w j - f j bB = 0 := le_antisymm (le_of_not_gt hle) hFrem_nn
    have hz : ∀ b ∈ univ.erase bB, f j b = 0 := by
      intro b hb
      have hfeq0 : ∑ k ∈ univ.erase bB, f j k = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn j k)).mp hfeq0 b hb
    have hm0 : ∑ b ∈ univ.erase bB, f j b * p j b = 0 :=
      Finset.sum_eq_zero fun b hb => by simp [hz b hb]
    have hweq : f j bB = w j := by linarith
    have hmeq : w j * q j = w j * p j bB := by
      calc w j * q j = f j bB * p j bB + ∑ b ∈ univ.erase bB, f j b * p j b := hmom.symm
        _ = w j * p j bB := by rw [hm0, add_zero, hweq]
    have hwp := w_pos nn hw j
    have hqp : q j = p j bB := mul_left_cancel₀ hwp.ne' hmeq
    linarith
  have hmem_j : (w j * q j - f j bB * p j bB) / (w j - f j bB) ∈
      Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) := by
    rw [hnum_eq]
    constructor
    · rw [le_div_iff₀ hFrem_pos, ← hfeq, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hnz : f j b = 0
      · simp [hnz]
      · nlinarith [(edge j b hnz).2.1.1, nn j b]
    · rw [div_le_iff₀ hFrem_pos, ← hfeq, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hnz : f j b = 0
      · simp [hnz]
      · nlinarith [(edge j b hnz).2.1.2, nn j b]
  have hprem_lt : (w j * q j - f j bB * p j bB) / (w j - f j bB) ≤ M2 - 1 := by
    rw [div_le_iff₀ hFrem_pos]
    have hwp := w_pos nn hw j
    nlinarith [nn j bB]
  have hprem_ge : M2 - 2 ≤ (w j * q j - f j bB * p j bB) / (w j - f j bB) := by
    linarith [(edge j bB hfb).2.1.2, hmem_j.1]
  exact ⟨hFrem_pos, ⟨hp_ge, hp_le⟩, hmem_j, ⟨hprem_ge, hprem_lt⟩⟩

/-- Clause 5: `∃ u v ∈ L2, q v + B - 1 < q u`. -/
private lemma clause5_row2_width {N : ℕ} (hN : 0 < N)
    (ih : ∀ M < N, ∀ (hM : 0 < M) (r : Stack M), IsBalanced r →
      ∃ t : Stack M, IsBalanced t ∧ HasSingleBase t ∧ overhang hM r ≤ overhang hM t)
    {s : Stack N} {i : Fin N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hB2 : 2 ≤ (univ.filter fun k => s.layer k = 1).card)
    (hi2 : 2 ≤ s.layer i)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t) :
    ∃ u v, s.layer u = 2 ∧ s.layer v = 2 ∧
      q v + ((univ.filter fun k => s.layer k = 1).card : ℝ) - 1 < q u := by
  by_contra hnot
  push Not at hnot
  set B := (univ.filter fun k : Fin N => s.layer k = 1).card
  obtain ⟨bB, umax, hbB1, hbB_r, hxbB_lt, humax2, humax_r, hM2_pos, hM2_le⟩ :=
    row2_max_data hN ih valid nn edge hw hq floor wt mom hB2 hi2 hno
  set M2 := q umax
  set K := B - 1
  have hK1 : 1 ≤ K := by omega
  have hKB : K < B := by omega
  let c : Fin K → ℝ := fun a => M2 - 1 / 2 - (a.val : ℝ)
  have hsp : ∀ a b : Fin K, a ≠ b → 1 ≤ |c a - c b| := by
    intro a b hab
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    dsimp [c]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h1 : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith
  let idx (j : Fin N) : Fin K := ⟨min (K - 1) (Nat.floor (M2 - q j)), by omega⟩
  let prem (j : Fin N) : ℝ := (w j * q j - f j bB * p j bB) / (w j - f j bB)
  let F' (j : Fin N) (a : Fin K) : ℝ :=
    if M2 - 1 ≤ q j then (if a.val = 0 then w j else 0)
    else if f j bB = 0 then (if a = idx j then w j else 0)
    else if a.val = 0 then f j bB
    else if a.val = 1 then w j - f j bB
    else 0
  let P' (j : Fin N) (a : Fin K) : ℝ :=
    if M2 - 1 ≤ q j then q j
    else if f j bB = 0 then q j
    else if a.val = 0 then p j bB
    else prem j
  have hK2_of_lt : ∀ j, s.layer j = 2 → q j < M2 - 1 → 2 ≤ K := by
    intro j hj hlt
    have hle := hnot umax j humax2 hj
    change q umax ≤ q j + (B : ℝ) - 1 at hle
    have hB_gt2 : (2 : ℝ) < (B : ℝ) := by dsimp [M2] at hlt; linarith
    have : 2 < B := by exact_mod_cast hB_gt2
    omega
  have hidx_mem : ∀ j, s.layer j = 2 → q j < M2 - 1 →
      1 ≤ (idx j).val ∧ q j ∈ Set.Icc (c (idx j) - 1 / 2) (c (idx j) + 1 / 2) := by
    intro j hj hlt
    have hK2 := hK2_of_lt j hj hlt
    have hdiff_gt1 : (1 : ℝ) < M2 - q j := by linarith
    have hfl1 : 1 ≤ Nat.floor (M2 - q j) := Nat.le_floor (by push_cast; linarith)
    have hle_B : M2 - q j ≤ (K : ℝ) := by
      have h1 := hnot umax j humax2 hj
      have h1' : M2 ≤ q j + (B : ℝ) - 1 := h1
      have hK_eq : (K : ℝ) = (B : ℝ) - 1 := by
        have : K + 1 = B := by omega
        have h' : (K : ℝ) + 1 = (B : ℝ) := by exact_mod_cast this
        linarith
      linarith
    refine ⟨by dsimp [idx]; omega, ?_⟩
    dsimp [c, idx]
    by_cases hfl : Nat.floor (M2 - q j) ≤ K - 1
    · rw [Nat.min_eq_right hfl]
      have h1 : (Nat.floor (M2 - q j) : ℝ) ≤ M2 - q j := Nat.floor_le (by linarith)
      have h2 : M2 - q j < (Nat.floor (M2 - q j) : ℝ) + 1 := Nat.lt_floor_add_one _
      exact ⟨by linarith, by linarith⟩
    · rw [Nat.min_eq_left (by omega)]
      have hgeK : K ≤ Nat.floor (M2 - q j) := by omega
      have hK_le : (K : ℝ) ≤ M2 - q j :=
        (Nat.cast_le.mpr hgeK).trans (Nat.floor_le (by linarith))
      have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        have : (K - 1) + 1 = K := by omega
        have h' : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast this
        linarith
      rw [hKm1]
      exact ⟨by linarith, by linarith⟩
  refine base_replace_contradiction hN ih valid nn edge hw hq wt mom hi2 hno hK1 hKB c hsp F' P'
    ?_ ?_ ?_ ?_ ?_
  · intro j a hj
    have hspj := row2_split_props valid nn edge hw wt mom hbB1 hbB_r hxbB_lt hM2_le hj
    dsimp only [F']
    split_ifs
    · exact (w_pos nn hw j).le
    · exact le_rfl
    · exact (w_pos nn hw j).le
    · exact le_rfl
    · exact nn j bB
    · exact hspj.1
    · exact le_rfl
  · intro j a hj hne
    have hspj := row2_split_props valid nn edge hw wt mom hbB1 hbB_r hxbB_lt hM2_le hj
    dsimp only [F'] at hne
    dsimp only [P']
    by_cases hq1 : M2 - 1 ≤ q j
    · simp only [hq1, ↓reduceIte] at hne ⊢
      have ha0 : a.val = 0 := by by_contra h; simp [h] at hne
      have hqj_le : q j ≤ M2 := humax_r j hj
      exact ⟨q_mem_Icc nn edge hw hq j, by dsimp [c]; rw [ha0]; simp; constructor <;> linarith⟩
    · simp only [hq1, ↓reduceIte] at hne ⊢
      push Not at hq1
      by_cases hfb : f j bB = 0
      · simp only [hfb, ↓reduceIte] at hne ⊢
        have haeq : a = idx j := by by_contra h; simp [h] at hne
        rw [haeq]
        exact ⟨q_mem_Icc nn edge hw hq j, (hidx_mem j hj hq1).2⟩
      · simp only [hfb, ↓reduceIte] at hne ⊢
        obtain ⟨_, hp_mem, hprem_j, hprem_c⟩ := hspj.2.2 hfb hq1
        by_cases ha0 : a.val = 0
        · simp only [ha0, ↓reduceIte] at hne ⊢
          exact ⟨(edge j bB hfb).2.1, by dsimp [c]; rw [ha0]; simp; constructor <;> linarith [hp_mem.1, hp_mem.2]⟩
        · simp only [ha0, ↓reduceIte] at hne ⊢
          have ha1 : a.val = 1 := by by_contra h; simp [h] at hne
          exact ⟨hprem_j, by dsimp [c]; rw [ha1]; simp; constructor <;> linarith [hprem_c.1, hprem_c.2]⟩
  · intro j hj
    dsimp only [F']
    by_cases hq1 : M2 - 1 ≤ q j
    · simp only [hq1, ↓reduceIte]
      have h0 : (⟨0, hK1⟩ : Fin K) ∈ univ := mem_univ _
      rw [Finset.sum_eq_single ⟨0, hK1⟩]
      · simp
      · intro a _ ha; have : a.val ≠ 0 := fun h => ha (Fin.ext h); simp [this]
      · intro h; exact (h h0).elim
    · simp only [hq1, ↓reduceIte]
      push Not at hq1
      by_cases hfb : f j bB = 0
      · simp only [hfb, ↓reduceIte, Finset.sum_ite_eq', mem_univ]
      · simp only [hfb, ↓reduceIte]
        have hK2 := hK2_of_lt j hj hq1
        have hsplit : ∑ a : Fin K, (if a.val = 0 then f j bB else if a.val = 1 then w j - f j bB else 0) =
            f j bB + (w j - f j bB) := by
          rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin K))]
          simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin K)]
          · simp
          · intro a ha hne
            have h0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
            have h1 : a.val ≠ 1 := fun h => hne (Fin.ext h)
            simp [h0, h1]
          · intro h; exfalso; apply h
            exact Finset.mem_erase.mpr ⟨by intro heq; have := congrArg Fin.val heq; simp at this, mem_univ _⟩
        rw [hsplit]; ring
  · intro j hj
    have hspj := row2_split_props valid nn edge hw wt mom hbB1 hbB_r hxbB_lt hM2_le hj
    dsimp only [F', P']
    by_cases hq1 : M2 - 1 ≤ q j
    · simp only [hq1, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, hK1⟩]
      · simp
      · intro a _ ha; have : a.val ≠ 0 := fun h => ha (Fin.ext h); simp [this]
      · intro h; exact (h (mem_univ _)).elim
    · simp only [hq1, ↓reduceIte]
      push Not at hq1
      by_cases hfb : f j bB = 0
      · simp only [hfb, ↓reduceIte]
        rw [Finset.sum_eq_single (idx j)]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact (h (mem_univ _)).elim
      · simp only [hfb, ↓reduceIte]
        have hK2 := hK2_of_lt j hj hq1
        obtain ⟨hFrem_pos, _, _, _⟩ := hspj.2.2 hfb hq1
        rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin K))]
        simp only [↓reduceIte]
        have hrest : ∑ a ∈ univ.erase (⟨0, by omega⟩ : Fin K),
            (if a.val = 0 then f j bB else if a.val = 1 then w j - f j bB else 0) *
              (if a.val = 0 then p j bB else prem j) =
            (w j - f j bB) * prem j := by
          rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin K)]
          · simp
          · intro a ha hne
            have h0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
            have h1 : a.val ≠ 1 := fun h => hne (Fin.ext h)
            simp [h0, h1]
          · intro h; exfalso; apply h
            exact Finset.mem_erase.mpr ⟨by intro heq; have := congrArg Fin.val heq; simp at this, mem_univ _⟩
        rw [hrest]
        dsimp [prem]
        rw [mul_div_cancel₀ _ hFrem_pos.ne']
        ring
  · intro a
    by_cases ha0 : a.val = 0
    · -- Base `a = 0`: `c 0 = M2 - 1/2 ≤ s.x bB`, and each `j ∈ L2` contributes `≤ f j bB * p j bB`
      have hterm : ∀ j ∈ univ.filter (fun k : Fin N => s.layer k = 2),
          F' j a * P' j a ≤ f j bB * p j bB := by
        intro j hj
        have hj2 : s.layer j = 2 := (mem_filter.mp hj).2
        have hspj := row2_split_props valid nn edge hw wt mom hbB1 hbB_r hxbB_lt hM2_le hj2
        dsimp only [F', P']
        by_cases hq1 : M2 - 1 ≤ q j
        · simp only [hq1, ha0, ↓reduceIte]; linarith [hspj.2.1]
        · simp only [hq1, ↓reduceIte]
          push Not at hq1
          by_cases hfb : f j bB = 0
          · have hidx1 := (hidx_mem j hj2 hq1).1
            have hne : a ≠ idx j := fun h => by rw [h] at ha0; omega
            simp [hfb, hne]
          · simp [hfb, ha0]
      have hsum_le := Finset.sum_le_sum hterm
      have hsum_bB : ∑ j ∈ univ.filter (fun k : Fin N => s.layer k = 2), f j bB * p j bB =
          ∑ j : Fin N, f j bB * p j bB := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro j _ hj
        simp only [mem_filter, mem_univ, true_and] at hj
        by_contra hne
        have hf0 : f j bB ≠ 0 := fun h0 => hne (by simp [h0])
        have := (edge j bB hf0).1; omega
      have hqb0 : w bB * q bB ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (w_pos nn hw bB).le (floor bB hbB1)
      have hc0 : c a ≤ s.x bB := by dsimp [c]; rw [ha0]; simp; linarith
      linarith [hq bB, hsum_le, hsum_bB]
    · -- Base `a ≥ 1`: `c a + 1/2 = M2 - a ≤ M2 - 1 < 0`, so every term is `≤ 0` and `c a < 0`!
      have ha1 : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ a.val)
      have hca_ub : c a + 1 / 2 ≤ 0 := by dsimp [c]; linarith
      have hca_lt : c a ≤ 0 := by linarith
      have hsum_np : ∑ j ∈ univ.filter (fun k : Fin N => s.layer k = 2), F' j a * P' j a ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hj2 : s.layer j = 2 := (mem_filter.mp hj).2
        have hspj := row2_split_props valid nn edge hw wt mom hbB1 hbB_r hxbB_lt hM2_le hj2
        by_cases hnz : F' j a = 0
        · simp [hnz]
        · have hFnn : 0 ≤ F' j a := by
            dsimp only [F']
            split_ifs <;> first | exact (w_pos nn hw j).le | exact le_rfl | exact nn j bB | exact hspj.1
          have hP_le : P' j a ≤ c a + 1 / 2 := by
            dsimp only [F'] at hnz; dsimp only [P']
            by_cases hq1 : M2 - 1 ≤ q j
            · simp [hq1, ha0] at hnz
            · simp only [hq1, ↓reduceIte] at hnz ⊢
              push Not at hq1
              by_cases hfb : f j bB = 0
              · simp only [hfb, ↓reduceIte] at hnz ⊢
                have haeq : a = idx j := by by_contra h; simp [h] at hnz
                rw [haeq]; exact (hidx_mem j hj2 hq1).2.2
              · simp only [hfb, ha0, ↓reduceIte] at hnz ⊢
                have ha1' : a.val = 1 := by by_contra h; simp [h] at hnz
                obtain ⟨_, _, _, hprem_c⟩ := hspj.2.2 hfb hq1
                dsimp [c]; rw [ha1']; simp; linarith [hprem_c.2]
          exact mul_nonpos_of_nonneg_of_nonpos hFnn (hP_le.trans hca_ub)
      linarith

/-- Greedy right-to-left cover of a finite set `T ⊆ (-∞, U]` by at most `T.card` disjoint
unit intervals `[d a - 1/2, d a + 1/2]` with `d a ≤ U - 1/2`. -/
private lemma greedy_cover (T : Finset ℝ) :
    ∀ U : ℝ, (∀ x ∈ T, x ≤ U) →
      ∃ (k : ℕ) (d : Fin k → ℝ), k ≤ T.card ∧
        (∀ a, d a ≤ U - 1 / 2) ∧
        (∀ a b, a ≠ b → 1 ≤ |d a - d b|) ∧
        (∀ x ∈ T, ∃ a, x ∈ Set.Icc (d a - 1 / 2) (d a + 1 / 2)) := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    intro U hU
    by_cases hemp : T = ∅
    · exact ⟨0, Fin.elim0, by simp, fun a => a.elim0, fun a => a.elim0,
        fun x hx => by simp [hemp] at hx⟩
    · have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨tmax, htmax_mem, htmax_max⟩ := Finset.exists_max_image T id hne
      set T' := T.filter fun x => x < tmax - 1
      have hsub : T' ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have : tmax ∈ T' := heq ▸ htmax_mem
        have := (mem_filter.mp this).2
        linarith
      have hcard' : T'.card < n := hn ▸ Finset.card_lt_card hsub
      obtain ⟨k', d', hk', hd'U, hd'sp, hd'cov⟩ :=
        ih T'.card hcard' T' rfl (tmax - 1) (fun x hx => (mem_filter.mp hx).2.le)
      refine ⟨k' + 1, Fin.cons (tmax - 1 / 2) d', ?_, ?_, ?_, ?_⟩
      · have hle : T'.card + 1 ≤ T.card := Finset.card_lt_card hsub
        omega
      · intro a
        refine Fin.cases ?_ ?_ a
        · simp only [Fin.cons_zero]; linarith [hU tmax htmax_mem]
        · intro b; simp only [Fin.cons_succ]
          linarith [hd'U b, hU tmax htmax_mem]
      · intro a b hab
        revert b hab
        refine Fin.cases ?_ ?_ a
        · intro b; refine Fin.cases ?_ ?_ b
          · intro hab; exact (hab rfl).elim
          · intro b' _; simp only [Fin.cons_zero, Fin.cons_succ]
            have hle := hd'U b'
            rw [abs_of_nonneg (by linarith)]; linarith
        · intro a' b; refine Fin.cases ?_ ?_ b
          · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
            have hle := hd'U a'
            rw [abs_of_nonpos (by linarith)]; linarith
          · intro b' hab; simp only [Fin.cons_succ]
            exact hd'sp a' b' (fun h => hab (congrArg Fin.succ h))
      · intro x hx
        by_cases hlt : x < tmax - 1
        · obtain ⟨b, hb⟩ := hd'cov x (mem_filter.mpr ⟨hx, hlt⟩)
          exact ⟨b.succ, by simp only [Fin.cons_succ]; exact hb⟩
        · push Not at hlt
          refine ⟨0, ?_⟩
          simp only [Fin.cons_zero]
          have hxm : x ≤ tmax := htmax_max x hx
          exact ⟨by linarith, by linarith⟩

/-- Clause 4: `B ≤ |L2|`. -/
private lemma clause4_row2_card {N : ℕ} (hN : 0 < N)
    (ih : ∀ M < N, ∀ (hM : 0 < M) (r : Stack M), IsBalanced r →
      ∃ t : Stack M, IsBalanced t ∧ HasSingleBase t ∧ overhang hM r ≤ overhang hM t)
    {s : Stack N} {i : Fin N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hB2 : 2 ≤ (univ.filter fun k => s.layer k = 1).card)
    (hi2 : 2 ≤ s.layer i)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t) :
    (univ.filter fun k => s.layer k = 1).card ≤ (univ.filter fun k => s.layer k = 2).card := by
  by_contra hlt
  push Not at hlt
  set B := (univ.filter fun k : Fin N => s.layer k = 1).card
  set L2 := univ.filter fun k : Fin N => s.layer k = 2
  obtain ⟨bB, umax, hbB1, hbB_r, hxbB_lt, humax2, humax_r, hM2_pos, hM2_le⟩ :=
    row2_max_data hN ih valid nn edge hw hq floor wt mom hB2 hi2 hno
  set M2 := q umax
  set R := L2.filter fun j => q j < M2 - 1
  have hR_card : R.card ≤ B - 2 := by
    have humax_mem : umax ∈ L2 := mem_filter.mpr ⟨mem_univ _, humax2⟩
    have humax_not : umax ∉ R := by
      simp only [R, mem_filter]; intro h; linarith [h.2]
    have hsub : R ⊆ L2.erase umax := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => humax_not (h ▸ hj), (mem_filter.mp hj).1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem humax_mem] at hle
    omega
  let prem (j : Fin N) : ℝ := (w j * q j - f j bB * p j bB) / (w j - f j bB)
  let tgt (j : Fin N) : ℝ := if f j bB = 0 then q j else prem j
  set T := R.image tgt
  have hT_ub : ∀ x ∈ T, x ≤ M2 - 1 := by
    intro x hx
    obtain ⟨j, hjR, rfl⟩ := mem_image.mp hx
    have hj2 : s.layer j = 2 := (mem_filter.mp (mem_filter.mp hjR).1).2
    have hqlt : q j < M2 - 1 := (mem_filter.mp hjR).2
    dsimp [tgt]
    split_ifs with hfb
    · exact hqlt.le
    · exact ((row2_split_props valid nn edge hw wt mom hbB1 hbB_r hxbB_lt hM2_le hj2).2.2 hfb hqlt).2.2.2.2
  obtain ⟨k, d, hk_le, hd_ub, hd_sp, hd_cov⟩ := greedy_cover T (M2 - 1) hT_ub
  have hK_lt : k + 1 < B := by
    have h1 : T.card ≤ R.card := Finset.card_image_le
    omega
  let c : Fin (k + 1) → ℝ := Fin.cons (M2 - 1 / 2) d
  have hsp : ∀ a b : Fin (k + 1), a ≠ b → 1 ≤ |c a - c b| := by
    intro a b hab
    revert b hab
    refine Fin.cases ?_ ?_ a
    · intro b; refine Fin.cases ?_ ?_ b
      · intro hab; exact (hab rfl).elim
      · intro b' _; simp only [c, Fin.cons_zero, Fin.cons_succ]
        have := hd_ub b'; rw [abs_of_nonneg (by linarith)]; linarith
    · intro a' b; refine Fin.cases ?_ ?_ b
      · intro _; simp only [c, Fin.cons_zero, Fin.cons_succ]
        have := hd_ub a'; rw [abs_of_nonpos (by linarith)]; linarith
      · intro b' hab; simp only [c, Fin.cons_succ]
        exact hd_sp a' b' (fun h => hab (congrArg Fin.succ h))
  classical
  have hpick_ex : ∀ j, j ∈ R → ∃ a : Fin k, tgt j ∈ Set.Icc (d a - 1 / 2) (d a + 1 / 2) :=
    fun j hj => hd_cov (tgt j) (mem_image_of_mem tgt hj)
  let pick (j : Fin N) : Fin (k + 1) :=
    if h : j ∈ R then (Classical.choose (hpick_ex j h)).succ else 0
  have hpick_spec : ∀ j (h : j ∈ R),
      pick j ≠ 0 ∧ tgt j ∈ Set.Icc (c (pick j) - 1 / 2) (c (pick j) + 1 / 2) := by
    intro j h
    have hspec := Classical.choose_spec (hpick_ex j h)
    refine ⟨by dsimp [pick]; simp [h], ?_⟩
    simpa [pick, c, h] using hspec
  let F' (j : Fin N) (a : Fin (k + 1)) : ℝ :=
    if M2 - 1 ≤ q j then (if a = 0 then w j else 0)
    else if f j bB = 0 then (if a = pick j then w j else 0)
    else if a = 0 then f j bB
    else if a = pick j then w j - f j bB
    else 0
  let P' (j : Fin N) (a : Fin (k + 1)) : ℝ :=
    if M2 - 1 ≤ q j then q j
    else if f j bB = 0 then q j
    else if a = 0 then p j bB
    else prem j
  refine base_replace_contradiction hN ih valid nn edge hw hq wt mom hi2 hno
    (Nat.succ_pos k) hK_lt c hsp F' P' ?_ ?_ ?_ ?_ ?_
  · intro j a hj
    have hspj := row2_split_props valid nn edge hw wt mom hbB1 hbB_r hxbB_lt hM2_le hj
    dsimp only [F']
    split_ifs
    · exact (w_pos nn hw j).le
    · exact le_rfl
    · exact (w_pos nn hw j).le
    · exact le_rfl
    · exact nn j bB
    · exact hspj.1
    · exact le_rfl
  · intro j a hj hne
    have hspj := row2_split_props valid nn edge hw wt mom hbB1 hbB_r hxbB_lt hM2_le hj
    dsimp only [F'] at hne; dsimp only [P']
    by_cases hq1 : M2 - 1 ≤ q j
    · simp only [hq1, ↓reduceIte] at hne ⊢
      have ha0 : a = 0 := by by_contra h; simp [h] at hne
      rw [ha0]
      exact ⟨q_mem_Icc nn edge hw hq j, by simp [c]; constructor <;> linarith [humax_r j hj]⟩
    · simp only [hq1, ↓reduceIte] at hne ⊢
      push Not at hq1
      have hjR : j ∈ R := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hj⟩, hq1⟩
      obtain ⟨hpk_ne, hpk_mem⟩ := hpick_spec j hjR
      by_cases hfb : f j bB = 0
      · simp only [hfb, ↓reduceIte] at hne ⊢
        have haeq : a = pick j := by by_contra h; simp [h] at hne
        rw [haeq]
        have hmem_q : q j ∈ Set.Icc (c (pick j) - 1 / 2) (c (pick j) + 1 / 2) := by
          simpa [tgt, hfb] using hpk_mem
        exact ⟨q_mem_Icc nn edge hw hq j, hmem_q⟩
      · simp only [hfb, ↓reduceIte] at hne ⊢
        obtain ⟨_, hp_mem, hprem_j, _⟩ := hspj.2.2 hfb hq1
        by_cases ha0 : a = 0
        · simp only [ha0, ↓reduceIte] at hne ⊢
          exact ⟨(edge j bB hfb).2.1, by simp [c]; constructor <;> linarith [hp_mem.1, hp_mem.2]⟩
        · simp only [ha0, ↓reduceIte] at hne ⊢
          have haeq : a = pick j := by by_contra h; simp [h] at hne
          rw [haeq]
          have hmem_p : prem j ∈ Set.Icc (c (pick j) - 1 / 2) (c (pick j) + 1 / 2) := by
            simpa [tgt, hfb] using hpk_mem
          exact ⟨hprem_j, hmem_p⟩
  · intro j hj
    dsimp only [F']
    by_cases hq1 : M2 - 1 ≤ q j
    · simp only [hq1, ↓reduceIte, Finset.sum_ite_eq', mem_univ]
    · simp only [hq1, ↓reduceIte]
      push Not at hq1
      have hjR : j ∈ R := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hj⟩, hq1⟩
      obtain ⟨hpk_ne, _⟩ := hpick_spec j hjR
      by_cases hfb : f j bB = 0
      · simp only [hfb, ↓reduceIte, Finset.sum_ite_eq', mem_univ]
      · simp only [hfb, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (k + 1)))]
        simp only [↓reduceIte]
        have hrest : ∑ a ∈ univ.erase (0 : Fin (k + 1)),
            (if a = 0 then f j bB else if a = pick j then w j - f j bB else 0) = w j - f j bB := by
          rw [Finset.sum_eq_single (pick j)]
          · simp [hpk_ne]
          · intro a ha hne; have h0 := (Finset.mem_erase.mp ha).1; simp [h0, hne]
          · intro h; exact (h (Finset.mem_erase.mpr ⟨hpk_ne, mem_univ _⟩)).elim
        rw [hrest]; ring
  · intro j hj
    have hspj := row2_split_props valid nn edge hw wt mom hbB1 hbB_r hxbB_lt hM2_le hj
    dsimp only [F', P']
    by_cases hq1 : M2 - 1 ≤ q j
    · simp only [hq1, ↓reduceIte]
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact (h (mem_univ _)).elim
    · simp only [hq1, ↓reduceIte]
      push Not at hq1
      have hjR : j ∈ R := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hj⟩, hq1⟩
      obtain ⟨hpk_ne, _⟩ := hpick_spec j hjR
      by_cases hfb : f j bB = 0
      · simp only [hfb, ↓reduceIte]
        rw [Finset.sum_eq_single (pick j)]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact (h (mem_univ _)).elim
      · simp only [hfb, ↓reduceIte]
        obtain ⟨hFrem_pos, _, _, _⟩ := hspj.2.2 hfb hq1
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (k + 1)))]
        simp only [↓reduceIte]
        have hrest : ∑ a ∈ univ.erase (0 : Fin (k + 1)),
            (if a = 0 then f j bB else if a = pick j then w j - f j bB else 0) *
              (if a = 0 then p j bB else prem j) = (w j - f j bB) * prem j := by
          rw [Finset.sum_eq_single (pick j)]
          · simp [hpk_ne]
          · intro a ha hne; have h0 := (Finset.mem_erase.mp ha).1; simp [h0, hne]
          · intro h; exact (h (Finset.mem_erase.mpr ⟨hpk_ne, mem_univ _⟩)).elim
        rw [hrest]
        dsimp [prem]
        rw [mul_div_cancel₀ _ hFrem_pos.ne']
        ring
  · intro a
    refine Fin.cases ?_ ?_ a
    · -- `a = 0`
      have hterm : ∀ j ∈ L2, F' j 0 * P' j 0 ≤ f j bB * p j bB := by
        intro j hj
        have hj2 : s.layer j = 2 := (mem_filter.mp hj).2
        have hspj := row2_split_props valid nn edge hw wt mom hbB1 hbB_r hxbB_lt hM2_le hj2
        dsimp only [F', P']
        by_cases hq1 : M2 - 1 ≤ q j
        · simp only [hq1, ↓reduceIte]; linarith [hspj.2.1]
        · simp only [hq1, ↓reduceIte]
          push Not at hq1
          have hjR : j ∈ R := mem_filter.mpr ⟨hj, hq1⟩
          obtain ⟨hpk_ne, _⟩ := hpick_spec j hjR
          by_cases hfb : f j bB = 0
          · simp [hfb, hpk_ne.symm]
          · simp [hfb]
      have hsum_le := Finset.sum_le_sum hterm
      have hsum_bB : ∑ j ∈ L2, f j bB * p j bB = ∑ j : Fin N, f j bB * p j bB := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro j _ hj
        simp only [L2, mem_filter, mem_univ, true_and] at hj
        by_contra hne
        have hf0 : f j bB ≠ 0 := fun h0 => hne (by simp [h0])
        have := (edge j bB hf0).1; omega
      have hqb0 : w bB * q bB ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (w_pos nn hw bB).le (floor bB hbB1)
      have hc0 : c 0 ≤ s.x bB := by simp [c]; linarith
      linarith [hq bB, hsum_le, hsum_bB]
    · -- `a = b.succ`: `c b.succ = d b ≤ M2 - 3/2 < -1/2`, every contact `≤ d b + 1/2 ≤ M2 - 1 < 0`
      intro b
      have hdb_ub : d b + 1 / 2 ≤ 0 := by linarith [hd_ub b]
      have hdb_le : c b.succ ≤ 0 := by simp [c]; linarith [hd_ub b]
      have hsum_np : ∑ j ∈ L2, F' j b.succ * P' j b.succ ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hj2 : s.layer j = 2 := (mem_filter.mp hj).2
        have hspj := row2_split_props valid nn edge hw wt mom hbB1 hbB_r hxbB_lt hM2_le hj2
        by_cases hnz : F' j b.succ = 0
        · simp [hnz]
        · have hFnn : 0 ≤ F' j b.succ := by
            dsimp only [F']
            split_ifs
            · exact (w_pos nn hw j).le
            · exact le_rfl
            · exact (w_pos nn hw j).le
            · exact le_rfl
            · exact nn j bB
            · exact hspj.1
            · exact le_rfl
          have hP_le : P' j b.succ ≤ 0 := by
            dsimp only [F'] at hnz; dsimp only [P']
            by_cases hq1 : M2 - 1 ≤ q j
            · simp [hq1] at hnz
            · simp only [hq1, ↓reduceIte] at hnz ⊢
              push Not at hq1
              have hjR : j ∈ R := mem_filter.mpr ⟨hj, hq1⟩
              obtain ⟨_, hpk_mem⟩ := hpick_spec j hjR
              by_cases hfb : f j bB = 0
              · simp only [hfb, ↓reduceIte] at hnz ⊢
                linarith
              · simp only [hfb, ↓reduceIte, Fin.succ_ne_zero] at hnz ⊢
                obtain ⟨_, _, _, hprem_c⟩ := hspj.2.2 hfb hq1
                linarith [hprem_c.2]
          exact mul_nonpos_of_nonneg_of_nonpos hFnn hP_le
      linarith

/-! ## Section 5: Row-three pressure width (Clause 6, assuming `10 ≤ N` and `3 ≤ s.layer i`) -/

/-! ### Section 5A: Upper-stack (`U3`) single-base constructions (`C0`, `C1`, `C_corner`, `C2`, `C3'`) -/

/-- Every block `j` with `3 ≤ s.layer j` has `s.layer j - 2 ≤ |{u : 3 ≤ s.layer u}|`,
because downward force support populates every intermediate layer `3..s.layer j`. -/
private lemma layer_sub_two_le_card_U3 {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ}
    {w : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (j : Fin N) (hj : 3 ≤ s.layer j) :
    s.layer j - 2 ≤ (univ.filter fun u : Fin N => 3 ≤ s.layer u).card := by
  let U3 := univ.filter fun u : Fin N => 3 ≤ s.layer u
  have hpop : ∀ d : ℕ, d ≤ s.layer j - 3 → ∃ u ∈ U3, s.layer u = s.layer j - d := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩, by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨u, huU3, hlu⟩ := ih (by omega)
      have hlu_ge4 : 4 ≤ s.layer u := by omega
      have hsum_pos : 0 < ∑ k, f u k := by
        rw [wt u (by omega)]; exact w_pos nn hw u
      obtain ⟨k, _, hfk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
      have hlk := (edge u k hfk).1
      refine ⟨k, mem_filter.mpr ⟨mem_univ k, by omega⟩, by omega⟩
  have hsub : Finset.Icc 3 (s.layer j) ⊆ U3.image s.layer := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    obtain ⟨u, huU3, hlu⟩ := hpop (s.layer j - r) (by omega)
    exact Finset.mem_image.mpr ⟨u, huU3, by omega⟩
  have hcard1 : (Finset.Icc 3 (s.layer j)).card ≤ (U3.image s.layer).card :=
    Finset.card_le_card hsub
  have hcard2 : (U3.image s.layer).card ≤ U3.card := Finset.card_image_le
  rw [Nat.card_Icc] at hcard1
  change s.layer j - 2 ≤ U3.card
  omega

/-- Generic `Open` builder attaching the entire upper stack `U3 = {j : 3 ≤ s.layer j}`
(shifted down by 1 layer) onto `m` bottom blocks at positions `c : Fin m → ℝ`. -/
private lemma open_U3_of_support {N m : ℕ} {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (h3i : 3 ≤ s.layer i) (hm : 1 ≤ m)
    (c : Fin m → ℝ) (F2 P2 : Fin N → Fin m → ℝ)
    (hsp : ∀ a b, a ≠ b → 1 ≤ |c a - c b|)
    (hF2_nn : ∀ j a, 0 ≤ F2 j a)
    (hF2_supp : ∀ j a, F2 j a ≠ 0 → s.layer j = 3 ∧
      P2 j a ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      P2 j a ∈ Set.Icc (c a - 1 / 2) (c a + 1 / 2))
    (hF2_w : ∀ j, s.layer j = 3 → ∑ a, F2 j a = w j)
    (hF2_m : ∀ j, s.layer j = 3 → ∑ a, F2 j a * P2 j a = w j * q j) :
    let U3 := univ.filter fun j : Fin N => 3 ≤ s.layer j
    let L3 := univ.filter fun j : Fin N => s.layer j = 3
    Open (U3.card + m) m (s.x i) c
      (fun a => 1 + ∑ j ∈ L3, F2 j a)
      (fun a => c a + ∑ j ∈ L3, F2 j a * P2 j a) := by
  intro U3 L3
  let ι := {j : Fin N // 3 ≤ s.layer j}
  have hcard : Fintype.card ι + m = U3.card + m := by
    congr 1; exact Fintype.card_subtype _
  have hl_bounds : ∀ u : ι, 2 ≤ s.layer u.val - 1 ∧ s.layer u.val - 1 ≤ U3.card + m := by
    intro u
    have h1 : s.layer u.val - 2 ≤ U3.card := layer_sub_two_le_card_U3 nn edge hw wt u.val u.property
    have h3 := u.property
    omega
  refine ⟨ι, inferInstance, fun u => s.x u.val, fun u => s.layer u.val - 1,
    fun u v => f u.val v.val, fun u v => p u.val v.val,
    fun u a => F2 u.val a, fun u a => P2 u.val a,
    hcard, hl_bounds, ?_, hsp, Or.inl ⟨⟨i, h3i⟩, le_rfl⟩,
    fun u v => nn u.val v.val, fun u a => hF2_nn u.val a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv hleq
    dsimp only at hleq
    have hlu := u.property; have hlv := v.property
    exact valid.2 u.val v.val (fun h => huv (Subtype.ext h)) (by omega)
  · intro u v hne
    obtain ⟨hl, h1, h2⟩ := edge u.val v.val hne
    have hlu := u.property; have hlv := v.property
    exact ⟨by dsimp only; omega, h1, h2⟩
  · intro u a hne
    obtain ⟨hl, h1, h2⟩ := hF2_supp u.val a hne
    exact ⟨by dsimp only; omega, h1, h2⟩
  · intro u
    have hin : ∑ k : ι, f k.val u.val = ∑ k : Fin N, f k u.val := by
      have h1 : ∑ k : ι, f k.val u.val = ∑ k ∈ U3, f k u.val := by
        refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
        · intro k _; exact mem_filter.mpr ⟨mem_univ _, k.property⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro k hk; exact ⟨⟨k, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k _ hk
      simp only [U3, mem_filter, mem_univ, true_and] at hk
      by_contra hne
      have := (edge k u.val hne).1; have := u.property; omega
    by_cases hl3 : s.layer u.val = 3
    · have hout0 : ∑ v : ι, f u.val v.val = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        by_contra hne
        have := (edge u.val v.val hne).1; have := v.property; omega
      rw [hout0, zero_add, hF2_w u.val hl3, hin, hw u.val]
    · have hgt3 : 3 < s.layer u.val := by have := u.property; omega
      have hF2_0 : ∑ a : Fin m, F2 u.val a = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_contra hne
        have := (hF2_supp u.val a hne).1; omega
      have hout : ∑ v : ι, f u.val v.val = ∑ v : Fin N, f u.val v := by
        have h1 : ∑ v : ι, f u.val v.val = ∑ v ∈ U3, f u.val v := by
          refine Finset.sum_bij (fun v _ => v.val) ?_ ?_ ?_ ?_
          · intro v _; exact mem_filter.mpr ⟨mem_univ _, v.property⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro v hv; exact ⟨⟨v, (mem_filter.mp hv).2⟩, mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [h1]
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro v _ hv
        simp only [U3, mem_filter, mem_univ, true_and] at hv
        by_contra hne
        have := (edge u.val v hne).1; omega
      rw [hF2_0, add_zero, hout, wt u.val (by omega), hin, hw u.val]
  · intro u
    have hin : ∑ k : ι, f k.val u.val * p k.val u.val = ∑ k : Fin N, f k u.val * p k u.val := by
      have h1 : ∑ k : ι, f k.val u.val * p k.val u.val = ∑ k ∈ U3, f k u.val * p k u.val := by
        refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
        · intro k _; exact mem_filter.mpr ⟨mem_univ _, k.property⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro k hk; exact ⟨⟨k, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k _ hk
      simp only [U3, mem_filter, mem_univ, true_and] at hk
      by_contra hne
      have hf : f k u.val ≠ 0 := fun h0 => hne (by simp [h0])
      have := (edge k u.val hf).1; have := u.property; omega
    by_cases hl3 : s.layer u.val = 3
    · have hout0 : ∑ v : ι, f u.val v.val * p u.val v.val = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        by_contra hne
        have hf : f u.val v.val ≠ 0 := fun h0 => hne (by simp [h0])
        have := (edge u.val v.val hf).1; have := v.property; omega
      rw [hout0, zero_add, hF2_m u.val hl3, hin, hq u.val]
    · have hgt3 : 3 < s.layer u.val := by have := u.property; omega
      have hF2_0 : ∑ a : Fin m, F2 u.val a * P2 u.val a = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_contra hne
        have hf : F2 u.val a ≠ 0 := fun h0 => hne (by simp [h0])
        have := (hF2_supp u.val a hf).1; omega
      have hout : ∑ v : ι, f u.val v.val * p u.val v.val =
          ∑ v : Fin N, f u.val v * p u.val v := by
        have h1 : ∑ v : ι, f u.val v.val * p u.val v.val = ∑ v ∈ U3, f u.val v * p u.val v := by
          refine Finset.sum_bij (fun v _ => v.val) ?_ ?_ ?_ ?_
          · intro v _; exact mem_filter.mpr ⟨mem_univ _, v.property⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro v hv; exact ⟨⟨v, (mem_filter.mp hv).2⟩, mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [h1]
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro v _ hv
        simp only [U3, mem_filter, mem_univ, true_and] at hv
        by_contra hne
        have hf : f u.val v ≠ 0 := fun h0 => hne (by simp [h0])
        have := (edge u.val v hf).1; omega
      rw [hF2_0, add_zero, hout, mom u.val (by omega), hin, hq u.val]
  · intro a
    dsimp only
    congr 1
    have h1 : ∑ j ∈ L3, F2 j a = ∑ k ∈ univ.filter (fun k : ι => s.layer k.val = 3), F2 k.val a := by
      refine Finset.sum_bij (fun j hj => ⟨j, by have := (mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
      · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro k hk; exact ⟨k.val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩, rfl⟩
      · intro _ _; rfl
    rw [h1]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro k _ hk
    simp only [mem_filter, mem_univ, true_and] at hk
    by_contra hne
    exact hk (hF2_supp k.val a hne).1
  · intro a
    dsimp only
    congr 1
    have h1 : ∑ j ∈ L3, F2 j a * P2 j a =
        ∑ k ∈ univ.filter (fun k : ι => s.layer k.val = 3), F2 k.val a * P2 k.val a := by
      refine Finset.sum_bij (fun j hj => ⟨j, by have := (mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
      · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro k hk; exact ⟨k.val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩, rfl⟩
      · intro _ _; rfl
    rw [h1]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro k _ hk
    simp only [mem_filter, mem_univ, true_and] at hk
    by_contra hne
    have hf : F2 k.val a ≠ 0 := fun h0 => hne (by simp [h0])
    exact hk (hF2_supp k.val a hf).1

/-- Single-block placement `b*` at `c` below `U3`, plus `C0` harmonic lower bound. -/
private lemma open_U3_single {N : ℕ} {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (h3i : 3 ≤ s.layer i)
    (c : ℝ) (hc : ∀ j, s.layer j = 3 → q j ∈ Set.Icc (c - 1 / 2) (c + 1 / 2)) :
    let U3 := univ.filter fun j : Fin N => 3 ≤ s.layer j
    let L3 := univ.filter fun j : Fin N => s.layer j = 3
    Open (U3.card + 1) 1 (s.x i) (fun _ => c)
      (fun _ => (U3.card : ℝ) + 1)
      (fun _ => c + ∑ j ∈ L3, w j * q j) := by
  intro U3 L3
  have hsumw : ∑ j ∈ L3, w j = (U3.card : ℝ) := sum_layer_w valid edge hw wt 3 (by omega)
  have h := open_U3_of_support valid nn edge hw hq wt mom h3i le_rfl
    (fun _ => c) (fun j _ => if s.layer j = 3 then w j else 0) (fun j _ => q j)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim)
    (fun j _ => by split_ifs; exact (w_pos nn hw j).le; exact le_rfl)
    (fun j _ hne => by
      have hj3 : s.layer j = 3 := by by_contra h0; simp [h0] at hne
      exact ⟨hj3, q_mem_Icc nn edge hw hq j, hc j hj3⟩)
    (fun j hj3 => by simp [hj3])
    (fun j hj3 => by simp [hj3])
  convert h using 1
  · ext _
    have h1 : ∑ j ∈ L3, (if s.layer j = 3 then w j else 0) = ∑ j ∈ L3, w j :=
      Finset.sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
    rw [h1, hsumw]; ring
  · ext _; congr 1
    refine Finset.sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]

/-- `C0` lower bound on `q_c = (c + Sm) / (K + 1)` from `open_U3_single` + `close` + `column`. -/
private lemma C0_bound {N : ℕ} (hN : 0 < N) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t)
    (h3i : 3 ≤ s.layer i)
    (hKN : (univ.filter fun j : Fin N => 3 ≤ s.layer j).card + 1 ≤ N)
    (c : ℝ) (hc : ∀ j, s.layer j = 3 → q j ∈ Set.Icc (c - 1 / 2) (c + 1 / 2)) :
    let U3 := univ.filter fun j : Fin N => 3 ≤ s.layer j
    let L3 := univ.filter fun j : Fin N => s.layer j = 3
    harmC N - harmC (U3.card + 1) < (c + ∑ j ∈ L3, w j * q j) / ((U3.card : ℝ) + 1) := by
  intro U3 L3
  have hsumw : ∑ j ∈ L3, w j = (U3.card : ℝ) := sum_layer_w valid edge hw wt 3 (by omega)
  have hSm_lo : (U3.card : ℝ) * (c - 1 / 2) ≤ ∑ j ∈ L3, w j * q j := by
    rw [← hsumw, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hc j (mem_filter.mp hj).2).1 (w_pos nn hw j).le
  have hSm_hi : ∑ j ∈ L3, w j * q j ≤ (U3.card : ℝ) * (c + 1 / 2) := by
    rw [← hsumw, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hc j (mem_filter.mp hj).2).2 (w_pos nn hw j).le
  have hop := open_U3_single valid nn edge hw hq wt mom h3i c hc
  have hone : One (U3.card + 1) (s.x i - (c + ∑ j ∈ L3, w j * q j) / ((U3.card + 1 : ℕ) : ℝ)) :=
    close (Nat.succ_pos _) (by simpa [Nat.cast_add, Nat.cast_one] using hop)
      (by push_cast; linarith) (by push_cast; linarith)
  have hcol := column hKN hone
  obtain ⟨t, htb, htsb, hoh⟩ := finish hN hcol
  by_contra hle
  push Not at hle
  apply hno
  refine ⟨t, htb, htsb, ?_⟩
  push_cast at hoh
  linarith

/-- `C1` counterweight construction (2 blocks below `L3` at `q_t - 1` and `c_t`, then 1 block at
`q_t - 1/2`, then `one_block` + `column`), valid whenever `q_t ≤ c_t` (`δ_t ≤ 0`) and `K + 4 ≤ N`. -/
private lemma C1_bound {N : ℕ} (hN : 0 < N) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t)
    (h3i : 3 ≤ s.layer i)
    (hK4 : (univ.filter fun j : Fin N => 3 ≤ s.layer j).card + 4 ≤ N)
    (ct : ℝ) (hct : ∀ j, s.layer j = 3 → q j ∈ Set.Icc (ct - 1 / 2) (ct + 1 / 2))
    (hqt_le : (ct + ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = 3), w j * q j) /
      (((univ.filter fun j : Fin N => 3 ≤ s.layer j).card : ℝ) + 1) ≤ ct) :
    let U3 := univ.filter fun j : Fin N => 3 ≤ s.layer j
    let L3 := univ.filter fun j : Fin N => s.layer j = 3
    3 / (2 * ((U3.card : ℝ) + 3)) + 1 / (2 * ((U3.card : ℝ) + 4)) <
      (ct + ∑ j ∈ L3, w j * q j) / ((U3.card : ℝ) + 1) := by
  intro U3 L3
  set K := U3.card
  set Sm := ∑ j ∈ L3, w j * q j
  have hK1 : 1 ≤ K := Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h3i⟩⟩
  have hsumw : ∑ j ∈ L3, w j = (K : ℝ) := sum_layer_w valid edge hw wt 3 (by omega)
  have hWpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set qt := (ct + Sm) / ((K : ℝ) + 1)
  have hSm_eq : ct + Sm = ((K : ℝ) + 1) * qt := by dsimp [qt]; field_simp
  have hqt_lo : ct - 1 / 2 ≤ qt := by
    have hSm_lo : (K : ℝ) * (ct - 1 / 2) ≤ Sm := by
      rw [← hsumw, Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hct j (mem_filter.mp hj).2).1 (w_pos nn hw j).le
    rw [le_div_iff₀ hWpos]; linarith
  -- Layer of 2 blocks: `a = 0` at `qt - 1` (zero load from L3), `a = 1` at `ct` (all load from L3)
  let c2 : Fin 2 → ℝ := ![qt - 1, ct]
  have hop2 := open_U3_of_support valid nn edge hw hq wt mom h3i (by omega : 1 ≤ 2)
    c2 (fun j a => if s.layer j = 3 ∧ a = 1 then w j else 0) (fun j _ => q j)
    (by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · simp [c2]; rw [abs_of_nonpos (by linarith)]; linarith
      · simp [c2]; rw [abs_of_nonneg (by linarith)]; linarith
      · exact (hab rfl).elim)
    (fun j a => by split_ifs; exact (w_pos nn hw j).le; exact le_rfl)
    (fun j a hne => by
      have hcond : s.layer j = 3 ∧ a = 1 := by by_contra h0; simp [h0] at hne
      rcases hcond with ⟨hj3, rfl⟩
      exact ⟨hj3, q_mem_Icc nn edge hw hq j, by simpa [c2] using hct j hj3⟩)
    (fun j hj3 => by simp [hj3])
    (fun j hj3 => by simp [hj3])
  -- Simplify W2 and Q2
  have hW2 : (fun a : Fin 2 => 1 + ∑ j ∈ L3, if s.layer j = 3 ∧ a = 1 then w j else 0) =
      ![1, (K : ℝ) + 1] := by
    ext a; fin_cases a
    · simp
    · change 1 + ∑ j ∈ L3, (if s.layer j = 3 ∧ (1 : Fin 2) = 1 then w j else 0) = (K : ℝ) + 1
      have h1 : ∑ j ∈ L3, (if s.layer j = 3 ∧ (1 : Fin 2) = 1 then w j else 0) = ∑ j ∈ L3, w j :=
        Finset.sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
      rw [h1, hsumw]; ring
  have hQ2 : (fun a : Fin 2 => c2 a + ∑ j ∈ L3, (if s.layer j = 3 ∧ a = 1 then w j else 0) * q j) =
      ![qt - 1, ((K : ℝ) + 1) * qt] := by
    ext a; fin_cases a
    · simp [c2]
    · change ct + ∑ j ∈ L3, (if s.layer j = 3 ∧ (1 : Fin 2) = 1 then w j else 0) * q j =
        ((K : ℝ) + 1) * qt
      have h1 : ∑ j ∈ L3, (if s.layer j = 3 ∧ (1 : Fin 2) = 1 then w j else 0) * q j = Sm :=
        Finset.sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
      rw [h1, hSm_eq]
  dsimp only at hop2
  rw [hW2, hQ2] at hop2
  -- Step onto 1 block `d0` at `qt - 1/2` (weight `K + 3`, moment `(K + 3) * qt - 3/2`)
  have hop3 : Open (K + 2 + 1) 1 (s.x i) (fun _ => qt - 1 / 2)
      (fun _ => ((K + 3 : ℕ) : ℝ)) (fun _ => ((K : ℝ) + 3) * qt - 3 / 2) :=
    step hop2 le_rfl (fun _ => qt - 1 / 2) (fun _ => ((K + 3 : ℕ) : ℝ))
      (fun _ => ((K : ℝ) + 3) * qt - 3 / 2)
      (fun a _ => ![1, (K : ℝ) + 1] a) (fun a _ => ![qt - 1, ((K : ℝ) + 1) * qt] a)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
      (fun a _ => by
        fin_cases a
        · change (0 : ℝ) ≤ 1; norm_num
        · change (0 : ℝ) ≤ (K : ℝ) + 1; exact hWpos.le)
      (fun a _ => by
        fin_cases a
        · change 1 * (qt - 1 - 1 / 2) ≤ qt - 1 ∧ qt - 1 ≤ 1 * (qt - 1 + 1 / 2)
          constructor <;> linarith
        · change ((K : ℝ) + 1) * (ct - 1 / 2) ≤ ((K : ℝ) + 1) * qt ∧
            ((K : ℝ) + 1) * qt ≤ ((K : ℝ) + 1) * (ct + 1 / 2)
          constructor <;> nlinarith only [hWpos, hqt_lo, hqt_le])
      (fun a _ => by
        fin_cases a
        · change 1 * (qt - 1 / 2 - 1 / 2) ≤ qt - 1 ∧ qt - 1 ≤ 1 * (qt - 1 / 2 + 1 / 2)
          constructor <;> linarith
        · change ((K : ℝ) + 1) * (qt - 1 / 2 - 1 / 2) ≤ ((K : ℝ) + 1) * qt ∧
            ((K : ℝ) + 1) * qt ≤ ((K : ℝ) + 1) * (qt - 1 / 2 + 1 / 2)
          constructor <;> nlinarith only [hWpos])
      (fun a => by fin_cases a <;> simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton])
      (fun a => by fin_cases a <;> simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton])
      (fun _ => by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring)
      (fun _ => by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring)
  have hK3_pos : (0 : ℝ) < (K : ℝ) + 3 := by linarith [hWpos]
  have hK4_pos : (0 : ℝ) < (K : ℝ) + 4 := by linarith [hWpos]
  have hone3 : One (K + 3) (s.x i - (((K : ℝ) + 3) * qt - 3 / 2) / ((K + 3 : ℕ) : ℝ)) :=
    close (by omega) (by rwa [Nat.add_assoc] at hop3)
      (by push_cast; nlinarith only [hK3_pos]) (by push_cast; nlinarith only [hK3_pos])
  have hone4 := one_block hone3
  have hcol := column hK4 hone4
  obtain ⟨t, htb, htsb, hoh⟩ := finish hN hcol
  have hharm_ge : 0 ≤ harmC N - harmC (K + 4) := sub_nonneg.mpr (harmC_mono hK4)
  have hdiv_eq : (((K : ℝ) + 3) * qt - 3 / 2) / ((K + 3 : ℕ) : ℝ) =
      qt - 3 / (2 * ((K : ℝ) + 3)) := by
    push_cast; field_simp
  have h14_eq : (1 / 2 : ℝ) / (((K + 3 : ℕ) : ℝ) + 1) = 1 / (2 * ((K : ℝ) + 4)) := by
    have h4 : ((K + 3 : ℕ) : ℝ) + 1 = (K : ℝ) + 4 := by push_cast; ring
    rw [h4]; field_simp
  by_contra hle
  push Not at hle
  apply hno
  refine ⟨t, htb, htsb, ?_⟩
  rw [hdiv_eq, h14_eq] at hoh
  linarith

/-- `C_corner(lam = 1)` construction at `c' = m3 + 1/2`: splits load `1` from a block `u_min ∈ L3`
attaining `q u_min = c' - 1/2` onto counterweight `c' - 1`, then `step` + `one_block` + `column`. -/
private lemma C_corner_bound {N : ℕ} (hN : 0 < N) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t)
    (h3i : 3 ≤ s.layer i)
    (hK2 : 2 ≤ (univ.filter fun j : Fin N => 3 ≤ s.layer j).card)
    (hK4 : (univ.filter fun j : Fin N => 3 ≤ s.layer j).card + 4 ≤ N)
    (c' : ℝ) (uMin : Fin N) (huMin3 : s.layer uMin = 3) (huMin_q : q uMin = c' - 1 / 2)
    (hc' : ∀ j, s.layer j = 3 → q j ∈ Set.Icc (c' - 1 / 2) (c' + 1 / 2))
    (hdp_nn : 0 ≤ (c' + ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = 3), w j * q j) /
      (((univ.filter fun j : Fin N => 3 ≤ s.layer j).card : ℝ) + 1) - c')
    (hdp_ub : (((univ.filter fun j : Fin N => 3 ≤ s.layer j).card : ℝ) + 1) *
      ((c' + ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = 3), w j * q j) /
        (((univ.filter fun j : Fin N => 3 ≤ s.layer j).card : ℝ) + 1) - c') + 1 / 2 ≤
      ((univ.filter fun j : Fin N => 3 ≤ s.layer j).card : ℝ) / 4) :
    let U3 := univ.filter fun j : Fin N => 3 ≤ s.layer j
    let L3 := univ.filter fun j : Fin N => s.layer j = 3
    let qc := (c' + ∑ j ∈ L3, w j * q j) / ((U3.card : ℝ) + 1)
    let dp := qc - c'
    (3 / 2 + dp - (dp + 1 / 2) / (U3.card : ℝ)) / ((U3.card : ℝ) + 3) +
      1 / (2 * ((U3.card : ℝ) + 4)) < qc := by
  intro U3 L3 qc dp
  set K := U3.card
  set Sm := ∑ j ∈ L3, w j * q j
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK2r : (2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK2
  have hWpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hK3pos : (0 : ℝ) < (K : ℝ) + 3 := by positivity
  have hK4pos : (0 : ℝ) < (K : ℝ) + 4 := by positivity
  have hsumw : ∑ j ∈ L3, w j = (K : ℝ) := sum_layer_w valid edge hw wt 3 (by omega)
  have huMinL3 : uMin ∈ L3 := mem_filter.mpr ⟨mem_univ uMin, huMin3⟩
  have hwuMin : 1 ≤ w uMin := w_ge_one nn hw uMin
  have hSm_eq : c' + Sm = ((K : ℝ) + 1) * qc := by dsimp [qc, K, Sm]; field_simp
  have hSm_dp : Sm = (K : ℝ) * c' + ((K : ℝ) + 1) * dp := by
    have : qc = c' + dp := by dsimp [dp]; ring
    rw [this] at hSm_eq; linarith
  -- Layer of 2 blocks: `a = 0` at `c' - 1` (takes load `1` from `uMin`), `a = 1` at `c'` (takes rest)
  let c2 : Fin 2 → ℝ := ![c' - 1, c']
  let F2 : Fin N → Fin 2 → ℝ := fun j a =>
    if s.layer j = 3 then
      if a = 0 then (if j = uMin then 1 else 0)
      else (if j = uMin then w j - 1 else w j)
    else 0
  have hop2 := open_U3_of_support valid nn edge hw hq wt mom h3i (by omega : 1 ≤ 2)
    c2 F2 (fun j _ => q j)
    (by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · simp [c2]
      · simp [c2]
      · exact (hab rfl).elim)
    (fun j a => by
      dsimp only [F2]
      split_ifs
      · norm_num
      · exact le_rfl
      · linarith [w_ge_one nn hw j]
      · exact (w_pos nn hw j).le
      · exact le_rfl)
    (fun j a hne => by
      dsimp only [F2] at hne
      have hj3 : s.layer j = 3 := by by_contra h0; simp [h0] at hne
      refine ⟨hj3, q_mem_Icc nn edge hw hq j, ?_⟩
      fin_cases a
      · simp only [hj3, ↓reduceIte] at hne
        have hjeq : j = uMin := by by_contra h0; simp [h0] at hne
        subst hjeq; simp [c2, huMin_q]; linarith
      · simpa [c2] using hc' j hj3)
    (fun j hj3 => by
      simp only [Fin.sum_univ_two, F2, hj3, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      split_ifs <;> ring)
    (fun j hj3 => by
      simp only [Fin.sum_univ_two, F2, hj3, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      split_ifs <;> ring)
  set qR := c' + (((K : ℝ) + 1) * dp + 1 / 2) / (K : ℝ)
  have hW2 : (fun a : Fin 2 => 1 + ∑ j ∈ L3, F2 j a) = ![2, (K : ℝ)] := by
    ext a; fin_cases a
    · change 1 + ∑ j ∈ L3, F2 j 0 = 2
      have h1 : ∑ j ∈ L3, F2 j 0 = ∑ j ∈ L3, if j = uMin then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j hj => by simp [F2, (mem_filter.mp hj).2]
      rw [h1, Finset.sum_ite_eq' L3 uMin, if_pos huMinL3]; norm_num
    · change 1 + ∑ j ∈ L3, F2 j 1 = (K : ℝ)
      have h1 : ∑ j ∈ L3, F2 j 1 = (∑ j ∈ L3, w j) - ∑ j ∈ L3, if j = uMin then (1 : ℝ) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [F2, (mem_filter.mp hj).2, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        split_ifs <;> ring
      rw [h1, hsumw, Finset.sum_ite_eq' L3 uMin, if_pos huMinL3]; ring
  have hQ2 : (fun a : Fin 2 => c2 a + ∑ j ∈ L3, F2 j a * q j) = ![2 * c' - 3 / 2, (K : ℝ) * qR] := by
    ext a; fin_cases a
    · change (c' - 1) + ∑ j ∈ L3, F2 j 0 * q j = 2 * c' - 3 / 2
      have h1 : ∑ j ∈ L3, F2 j 0 * q j = ∑ j ∈ L3, if j = uMin then q j else 0 :=
        Finset.sum_congr rfl fun j hj => by
          simp only [F2, (mem_filter.mp hj).2, ↓reduceIte]; split_ifs <;> ring
      rw [h1, Finset.sum_ite_eq' L3 uMin, if_pos huMinL3, huMin_q]; ring
    · change c' + ∑ j ∈ L3, F2 j 1 * q j = (K : ℝ) * qR
      have h1 : ∑ j ∈ L3, F2 j 1 * q j = Sm - ∑ j ∈ L3, if j = uMin then q j else 0 := by
        dsimp only [Sm]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [F2, (mem_filter.mp hj).2, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        split_ifs <;> ring
      rw [h1, Finset.sum_ite_eq' L3 uMin, if_pos huMinL3, huMin_q, hSm_dp]
      dsimp only [qR]; field_simp; ring
  dsimp only at hop2
  rw [hW2, hQ2] at hop2
  have hqR_lo : c' ≤ qR := by
    dsimp [qR]
    have hnn : 0 ≤ (((K : ℝ) + 1) * dp + 1 / 2) / (K : ℝ) :=
      div_nonneg (by nlinarith only [hWpos, hdp_nn]) hKpos.le
    linarith
  have hqR_hi : qR ≤ c' + 1 / 4 := by
    dsimp [qR]
    have : (((K : ℝ) + 1) * dp + 1 / 2) / (K : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hKpos]; linarith
    linarith
  have hQ0_val : (qR - 1 / 2) + (2 * c' - 3 / 2) + (K : ℝ) * qR =
      ((K : ℝ) + 3) * qc - (3 / 2 + dp - (dp + 1 / 2) / (K : ℝ)) := by
    have hqc : qc = c' + dp := by dsimp [dp]; ring
    rw [hqc]; dsimp only [qR]; field_simp; ring
  have hop3 : Open (K + 2 + 1) 1 (s.x i) (fun _ => qR - 1 / 2)
      (fun _ => ((K + 3 : ℕ) : ℝ))
      (fun _ => ((K : ℝ) + 3) * qc - (3 / 2 + dp - (dp + 1 / 2) / (K : ℝ))) :=
    step hop2 le_rfl (fun _ => qR - 1 / 2) (fun _ => ((K + 3 : ℕ) : ℝ))
      (fun _ => ((K : ℝ) + 3) * qc - (3 / 2 + dp - (dp + 1 / 2) / (K : ℝ)))
      (fun a _ => ![2, (K : ℝ)] a) (fun a _ => ![2 * c' - 3 / 2, (K : ℝ) * qR] a)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
      (fun a _ => by
        fin_cases a
        · change (0 : ℝ) ≤ 2; norm_num
        · change (0 : ℝ) ≤ (K : ℝ); exact hKpos.le)
      (fun a _ => by
        fin_cases a
        · change 2 * (c' - 1 - 1 / 2) ≤ 2 * c' - 3 / 2 ∧ 2 * c' - 3 / 2 ≤ 2 * (c' - 1 + 1 / 2)
          constructor <;> linarith
        · change (K : ℝ) * (c' - 1 / 2) ≤ (K : ℝ) * qR ∧ (K : ℝ) * qR ≤ (K : ℝ) * (c' + 1 / 2)
          constructor <;> nlinarith only [hKpos, hqR_lo, hqR_hi])
      (fun a _ => by
        fin_cases a
        · change 2 * (qR - 1 / 2 - 1 / 2) ≤ 2 * c' - 3 / 2 ∧
            2 * c' - 3 / 2 ≤ 2 * (qR - 1 / 2 + 1 / 2)
          constructor <;> linarith
        · change (K : ℝ) * (qR - 1 / 2 - 1 / 2) ≤ (K : ℝ) * qR ∧
            (K : ℝ) * qR ≤ (K : ℝ) * (qR - 1 / 2 + 1 / 2)
          constructor <;> nlinarith only [hKpos])
      (fun a => by fin_cases a <;> simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton])
      (fun a => by fin_cases a <;> simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton])
      (fun _ => by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring)
      (fun _ => by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [hQ0_val])
  have hlo3 : ((K + 3 : ℕ) : ℝ) * (qR - 1 / 2 - 1 / 2) ≤
      ((K : ℝ) + 3) * qc - (3 / 2 + dp - (dp + 1 / 2) / (K : ℝ)) := by
    have hqc : qc = c' + dp := by dsimp [dp]; ring
    have hdp_le : dp ≤ 1 / 4 := by nlinarith only [hK2r, hdp_ub]
    have hdiv_nn : 0 ≤ (dp + 1 / 2) / (K : ℝ) := div_nonneg (by linarith) hKpos.le
    push_cast
    nlinarith only [hK2r, hqc, hdp_nn, hdp_le, hqR_hi, hdiv_nn]
  have hhi3 : ((K : ℝ) + 3) * qc - (3 / 2 + dp - (dp + 1 / 2) / (K : ℝ)) ≤
      ((K + 3 : ℕ) : ℝ) * (qR - 1 / 2 + 1 / 2) := by
    have hqc_le_qR : qc ≤ qR := by
      have hqc : qc = c' + dp := by dsimp [dp]; ring
      rw [hqc]; dsimp [qR]
      have : dp ≤ (((K : ℝ) + 1) * dp + 1 / 2) / (K : ℝ) := by
        rw [le_div_iff₀ hKpos]; linarith [hdp_nn]
      linarith
    have hnum_pos : 0 ≤ 3 / 2 + dp - (dp + 1 / 2) / (K : ℝ) := by
      have : (dp + 1 / 2) / (K : ℝ) ≤ (dp + 1 / 2) / 2 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hK2r
      linarith
    push_cast
    nlinarith only [hK3pos, hqc_le_qR, hnum_pos]
  have hone3 : One (K + 3) (s.x i -
      (((K : ℝ) + 3) * qc - (3 / 2 + dp - (dp + 1 / 2) / (K : ℝ))) / ((K + 3 : ℕ) : ℝ)) :=
    close (by omega) (by rwa [Nat.add_assoc] at hop3) hlo3 hhi3
  have hone4 := one_block hone3
  have hcol := column hK4 hone4
  obtain ⟨t, htb, htsb, hoh⟩ := finish hN hcol
  have hharm_ge : 0 ≤ harmC N - harmC (K + 4) := sub_nonneg.mpr (harmC_mono hK4)
  have hdiv_eq : (((K : ℝ) + 3) * qc - (3 / 2 + dp - (dp + 1 / 2) / (K : ℝ))) / ((K + 3 : ℕ) : ℝ) =
      qc - (3 / 2 + dp - (dp + 1 / 2) / (K : ℝ)) / ((K : ℝ) + 3) := by
    push_cast; field_simp
  have h14_eq : (1 / 2 : ℝ) / (((K + 3 : ℕ) : ℝ) + 1) = 1 / (2 * ((K : ℝ) + 4)) := by
    have h4 : ((K + 3 : ℕ) : ℝ) + 1 = (K : ℝ) + 4 := by push_cast; ring
    rw [h4]; field_simp
  by_contra hle
  push Not at hle
  apply hno
  refine ⟨t, htb, htsb, ?_⟩
  rw [hdiv_eq, h14_eq] at hoh
  linarith

/-- `C2` (`1 -> 2 -> 1`, pure-rational) construction below `Open (K+1) 1 (s.x i) ![ct] ![K+1] ![(K+1)*qt]`,
using 3 extra blocks (total `K + 4 ≤ N`). -/
private lemma C2_bound {N K : ℕ} (hN : 0 < N) (hK : 1 ≤ K) (hK4 : K + 4 ≤ N)
    {z ct qt fL α : ℝ}
    (hop : Open (K + 1) 1 z (fun _ => ct) (fun _ => (K : ℝ) + 1) (fun _ => ((K : ℝ) + 1) * qt))
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ z + 1 / 2 ≤ overhang hN t)
    (hd_pos : 0 < qt - ct) (hd_lt : qt - ct < 1 / 2)
    (hfL_pos : 0 < fL) (hfL_hi : 2 * fL < (K : ℝ) + 1)
    (hα_nn : 0 ≤ α) (hα_le : α ≤ qt - ct)
    (hpR_ub : fL * (1 - α) ≤ ((K : ℝ) + 1) * (1 / 2 - (qt - ct)))
    (hqRL : 2 * ((K : ℝ) + 1) * (1 + fL) * ((qt - ct) - α) ≤ fL * (((K : ℝ) + 1) - 2 * fL)) :
    let W : ℝ := (K : ℝ) + 1
    let d : ℝ := qt - ct
    let qR : ℝ := (α + W * d - fL * (α - 1 / 2)) / (1 + W - fL)
    (3 / 2 + 3 * d - 2 * α - qR) / ((K : ℝ) + 4) < qt := by
  intro W d qR
  have hW_pos : 0 < W := by dsimp [W]; positivity
  have hWfL_pos : 0 < W - fL := by dsimp [W]; linarith
  have h1WfL_pos : 0 < 1 + W - fL := by linarith
  have h1fL_pos : 0 < 1 + fL := by linarith
  have hW3_pos : 0 < W + 3 := by linarith
  -- Shift `hop` by `-ct` so top block is at `0` with moment `W * d`
  have hop0 : Open (K + 1) 1 (z - ct) (fun _ => 0) (fun _ => W) (fun _ => W * d) := by
    have hs := shift hop (-ct)
    convert hs using 1
    · ring
    · ext _; ring
    · ext _; dsimp [W, d]; ring
  set qL : ℝ := (α - 1 + fL * (α - 1 / 2)) / (1 + fL)
  have hqL_eq : (1 + fL) * qL = α - 1 + fL * (α - 1 / 2) := by dsimp [qL]; field_simp
  have hqR_eq : (1 + W - fL) * qR = α + W * d - fL * (α - 1 / 2) := by dsimp [qR]; field_simp
  -- Check contact bounds for step 1 (`0` -> `α - 1` and `α`)
  have hgR_lo : (W - fL) * (α - 1 / 2) ≤ W * d - fL * (α - 1 / 2) := by
    nlinarith only [hW_pos, hα_le]
  have hgR_hi : W * d - fL * (α - 1 / 2) ≤ (W - fL) * (1 / 2) := by
    have : fL * (1 - α) ≤ W * (1 / 2 - d) := hpR_ub
    linarith
  have hgR_lo0 : (W - fL) * (-1 / 2) ≤ W * d - fL * (α - 1 / 2) := by
    nlinarith only [hWfL_pos, hα_nn, hgR_lo]
  have hgR_hi1 : W * d - fL * (α - 1 / 2) ≤ (W - fL) * (α + 1 / 2) := by
    nlinarith only [hWfL_pos, hα_nn, hgR_hi]
  -- Step 1: 1 block -> 2 blocks at `c2 = ![α - 1, α]`
  let c2 : Fin 2 → ℝ := ![α - 1, α]
  have hop2 : Open (K + 1 + 2) 2 (z - ct) c2 ![1 + fL, 1 + W - fL]
      ![(1 + fL) * qL, (1 + W - fL) * qR] :=
    step hop0 (by omega : 1 ≤ 2) c2 ![1 + fL, 1 + W - fL] ![(1 + fL) * qL, (1 + W - fL) * qR]
      (fun _ a => ![fL, W - fL] a) (fun _ a => ![fL * (α - 1 / 2), W * d - fL * (α - 1 / 2)] a)
      (by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · simp [c2]
        · simp [c2]
        · exact (hab rfl).elim)
      (fun _ a => by fin_cases a <;> simp <;> linarith)
      (fun _ a => by
        fin_cases a <;> simp
        · constructor <;> nlinarith only [hfL_pos, hα_nn, hα_le, hd_lt]
        · constructor <;> linarith [hgR_lo0, hgR_hi])
      (fun _ a => by
        fin_cases a <;> simp [c2]
        · constructor <;> nlinarith only [hfL_pos]
        · constructor <;> linarith [hgR_lo, hgR_hi1])
      (fun _ => by simp [Fin.sum_univ_two])
      (fun _ => by simp [Fin.sum_univ_two])
      (fun a => by fin_cases a <;> (simp; try ring))
      (fun a => by fin_cases a <;> (simp [c2, hqL_eq, hqR_eq]; try ring))
  -- Check `qR - qL ≤ 1` and `qL ≤ qR` and `qL ∈ I(α - 1)`, `qR ∈ I(α)`
  have hqL_in : α - 3 / 2 ≤ qL ∧ qL ≤ α - 1 / 2 := by
    constructor
    · rw [le_div_iff₀ h1fL_pos]; nlinarith only [hfL_pos]
    · rw [div_le_iff₀ h1fL_pos]; linarith
  have hqR_in : α - 1 / 2 ≤ qR ∧ qR ≤ α + 1 / 2 := by
    constructor
    · rw [le_div_iff₀ h1WfL_pos]; linarith [hgR_lo]
    · rw [div_le_iff₀ h1WfL_pos]; linarith [hgR_hi1]
  have hqRL_le : qR - qL ≤ 1 := by
    have hdiff : (1 + W - fL) * (1 + fL) * (1 - (qR - qL)) =
        (1 / 2) * (fL * (W - 2 * fL) - 2 * W * (1 + fL) * (d - α)) := by
      have h1 : (1 + W - fL) * (1 + fL) * qR = (1 + fL) * ((1 + W - fL) * qR) := by ring
      have h2 : (1 + W - fL) * (1 + fL) * qL = (1 + W - fL) * ((1 + fL) * qL) := by ring
      rw [mul_sub, mul_one, mul_sub, h1, h2, hqR_eq, hqL_eq]
      ring
    have hprod_pos : 0 < (1 + W - fL) * (1 + fL) := mul_pos h1WfL_pos h1fL_pos
    have hhq : 2 * W * (1 + fL) * (d - α) ≤ fL * (W - 2 * fL) := hqRL
    nlinarith only [hdiff, hprod_pos, hhq]
  -- Step 2: 2 blocks -> 1 block at `qR - 1/2` (weight `W + 3 = K + 4`)
  set Qb0 : ℝ := qR - 3 / 2 + 2 * α + W * d
  have hQb0_eq : (qR - 1 / 2) + ((1 + fL) * qL + (1 + W - fL) * qR) = Qb0 := by
    rw [hqL_eq, hqR_eq]; dsimp [Qb0]; ring
  have hop3 : Open (K + 1 + 2 + 1) 1 (z - ct) (fun _ => qR - 1 / 2)
      (fun _ => ((K + 4 : ℕ) : ℝ)) (fun _ => Qb0) :=
    step hop2 le_rfl (fun _ => qR - 1 / 2) (fun _ => ((K + 4 : ℕ) : ℝ)) (fun _ => Qb0)
      (fun a _ => ![1 + fL, 1 + W - fL] a) (fun a _ => ![(1 + fL) * qL, (1 + W - fL) * qR] a)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
      (fun a _ => by fin_cases a <;> simp <;> linarith)
      (fun a _ => by
        fin_cases a <;> simp [c2]
        · constructor <;> nlinarith only [h1fL_pos, hqL_in.1, hqL_in.2]
        · constructor <;> nlinarith only [h1WfL_pos, hqR_in.1, hqR_in.2])
      (fun a _ => by
        fin_cases a <;> simp
        · constructor <;> nlinarith only [h1fL_pos, hqRL_le, hqL_in.2, hqR_in.1]
        · nlinarith only [h1WfL_pos])
      (fun a => by fin_cases a <;> simp)
      (fun a => by fin_cases a <;> simp)
      (fun _ => by simp [Fin.sum_univ_two]; dsimp [W]; ring)
      (fun _ => by simp [Fin.sum_univ_two]; linarith [hQb0_eq])
  have hlo3 : ((K + 4 : ℕ) : ℝ) * (qR - 1 / 2 - 1 / 2) ≤ Qb0 := by
    have : Qb0 = (qR - 1 / 2) + (1 + fL) * qL + (1 + W - fL) * qR := by linarith [hQb0_eq]
    rw [this]; dsimp [W]; push_cast
    nlinarith only [h1fL_pos, h1WfL_pos, hqRL_le]
  have hhi3 : Qb0 ≤ ((K + 4 : ℕ) : ℝ) * (qR - 1 / 2 + 1 / 2) := by
    have : Qb0 = (qR - 1 / 2) + (1 + fL) * qL + (1 + W - fL) * qR := by linarith [hQb0_eq]
    rw [this]; dsimp [W]; push_cast
    nlinarith only [h1fL_pos, h1WfL_pos, hqL_in.2, hqR_in.1]
  have hone4 : One (K + 4) ((z - ct) - Qb0 / ((K + 4 : ℕ) : ℝ)) :=
    close (by omega) (by simpa [Nat.add_assoc] using hop3) hlo3 hhi3
  have hcol := column hK4 hone4
  obtain ⟨t, htb, htsb, hoh⟩ := finish hN hcol
  have hharm_ge : 0 ≤ harmC N - harmC (K + 4) := sub_nonneg.mpr (harmC_mono hK4)
  have hdiff_eq : d - Qb0 / ((K + 4 : ℕ) : ℝ) = (3 / 2 + 3 * d - 2 * α - qR) / ((K : ℝ) + 4) := by
    dsimp [Qb0, W]; push_cast; field_simp; ring
  by_contra hle
  push Not at hle
  apply hno
  refine ⟨t, htb, htsb, ?_⟩
  have hqt_eq : ct + d = qt := by dsimp [d]; ring
  linarith

/-- Contradiction when `R = {j1, j2}` admits a valid 2-block row-2 replacement `(x_2, x_L')`
(`x_L' ≤ x_2 - 1` and `x_L' ≤ m3 + 1/2`), closing into a `(K + 3)`-block single-base stack. -/
private lemma C3_prime_contradiction {N : ℕ} (hN : 0 < N) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t)
    (h3i : 3 ≤ s.layer i)
    (hK3 : (univ.filter fun j : Fin N => 3 ≤ s.layer j).card + 3 ≤ N)
    (j1 j2 : Fin N) (hj2_2 : s.layer j2 = 2)
    (hk_le_x1 : ∀ k, s.layer k = 2 → k ≠ j2 → s.x k ≤ s.x j1)
    (xL' : ℝ) (hx1_le_xL' : s.x j1 ≤ xL') (hxL'_le : xL' ≤ s.x j2 - 1)
    (hxL'_m3 : ∀ u, s.layer u = 3 → xL' - 1 / 2 ≤ q u)
    (hQb0_le : (q j2 - 1 / 2) + w j2 * q j2 +
      (xL' + ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = 3),
        (w u * q u - f u j2 * p u j2)) ≤ 0)
    (hq1_lo : q j2 - 1 ≤ (xL' + ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = 3),
        (w u * q u - f u j2 * p u j2)) /
      (1 + ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = 3), (w u - f u j2))) :
    False := by
  set U3 := univ.filter fun j : Fin N => 3 ≤ s.layer j
  set L3 := univ.filter fun j : Fin N => s.layer j = 3
  set K := U3.card
  have hsumw : ∑ u ∈ L3, w u = (K : ℝ) := sum_layer_w valid edge hw wt 3 (by omega)
  have hfj2_le : ∀ u, s.layer u = 3 → f u j2 ≤ w u := by
    intro u hu3
    rw [← wt u (by omega)]
    exact Finset.single_le_sum (fun k _ => nn u k) (mem_univ j2)
  have hfull_m : ∀ u, s.layer u = 3 → f u j2 = w u → f u j2 * p u j2 = w u * q u := by
    intro u hu3 hfeq
    have hsum_er : ∑ k ∈ univ.erase j2, f u k = 0 := by
      have := wt u (by omega)
      rw [← Finset.add_sum_erase _ _ (mem_univ j2)] at this; linarith
    have hzero : ∀ k ∈ univ.erase j2, f u k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn u k)).mp hsum_er
    have hm := mom u (by omega)
    rw [← Finset.add_sum_erase _ _ (mem_univ j2)] at hm
    have hm_er : ∑ k ∈ univ.erase j2, f u k * p u k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hzero k hk, zero_mul]
    linarith
  have hrem_props : ∀ u, s.layer u = 3 → f u j2 ≠ w u →
      0 < w u - f u j2 ∧
      (w u * q u - f u j2 * p u j2) / (w u - f u j2) ∈ Set.Icc (s.x u - 1 / 2) (s.x u + 1 / 2) ∧
      (w u * q u - f u j2 * p u j2) / (w u - f u j2) ∈ Set.Icc (xL' - 1 / 2) (xL' + 1 / 2) := by
    intro u hu3 hne
    have hpos : 0 < w u - f u j2 :=
      lt_of_le_of_ne (sub_nonneg.mpr (hfj2_le u hu3)) (sub_ne_zero.mpr (Ne.symm hne)).symm
    have hsum_f : ∑ k ∈ univ.erase j2, f u k = w u - f u j2 := by
      have := wt u (by omega)
      rw [← Finset.add_sum_erase _ _ (mem_univ j2)] at this; linarith
    have hsum_m : ∑ k ∈ univ.erase j2, f u k * p u k = w u * q u - f u j2 * p u j2 := by
      have := mom u (by omega)
      rw [← Finset.add_sum_erase _ _ (mem_univ j2)] at this; linarith
    have hu_lo : (w u - f u j2) * (s.x u - 1 / 2) ≤ w u * q u - f u j2 * p u j2 := by
      rw [← hsum_f, ← hsum_m, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hfk : f u k = 0
      · simp [hfk]
      · exact mul_le_mul_of_nonneg_left (edge u k hfk).2.1.1 (nn u k)
    have hu_hi : w u * q u - f u j2 * p u j2 ≤ (w u - f u j2) * (s.x u + 1 / 2) := by
      rw [← hsum_f, ← hsum_m, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hfk : f u k = 0
      · simp [hfk]
      · exact mul_le_mul_of_nonneg_left (edge u k hfk).2.1.2 (nn u k)
    have hxL_hi : w u * q u - f u j2 * p u j2 ≤ (w u - f u j2) * (xL' + 1 / 2) := by
      rw [← hsum_f, ← hsum_m, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      by_cases hfk : f u k = 0
      · simp [hfk]
      · have hkne : k ≠ j2 := (mem_erase.mp hk).1
        have hk2 : s.layer k = 2 := by have := (edge u k hfk).1; omega
        have hpk : p u k ≤ xL' + 1 / 2 := by
          linarith [(edge u k hfk).2.2.2, hk_le_x1 k hk2 hkne, hx1_le_xL']
        exact mul_le_mul_of_nonneg_left hpk (nn u k)
    have hxL_lo : (w u - f u j2) * (xL' - 1 / 2) ≤ w u * q u - f u j2 * p u j2 := by
      by_cases hfj : f u j2 = 0
      · simp only [hfj, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left (hxL'_m3 u hu3) (w_pos nn hw u).le
      · have hx2_le : s.x j2 - 1 ≤ s.x u := by
          have := (edge u j2 hfj).2
          linarith [this.1.2, this.2.1]
        have : xL' - 1 / 2 ≤ s.x u - 1 / 2 := by linarith
        nlinarith
    refine ⟨hpos,
      ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩,
      ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩⟩
  let c2 : Fin 2 → ℝ := ![s.x j2, xL']
  let F2 : Fin N → Fin 2 → ℝ := fun u a =>
    if s.layer u = 3 then (if a = 0 then f u j2 else w u - f u j2) else 0
  let P2 : Fin N → Fin 2 → ℝ := fun u a =>
    if a = 0 then p u j2 else (w u * q u - f u j2 * p u j2) / (w u - f u j2)
  have hop2 := open_U3_of_support valid nn edge hw hq wt mom h3i (by omega : 1 ≤ 2)
    c2 F2 P2
    (by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · simp [c2]; rw [abs_of_nonneg (by linarith)]; linarith
      · simp [c2]; rw [abs_of_nonpos (by linarith)]; linarith
      · exact (hab rfl).elim)
    (fun u a => by
      dsimp only [F2]
      split_ifs with h1 h2
      · exact nn u j2
      · exact sub_nonneg.mpr (hfj2_le u h1)
      · exact le_rfl)
    (fun u a hne => by
      dsimp only [F2] at hne
      have hu3 : s.layer u = 3 := by by_contra h0; simp [h0] at hne
      fin_cases a
      · simp only [hu3, ↓reduceIte] at hne
        have h := edge u j2 hne
        exact ⟨hu3, h.2.1, by simpa [c2, P2] using h.2.2⟩
      · simp only [hu3, ↓reduceIte, Fin.isValue] at hne
        have hne' : f u j2 ≠ w u := fun h => hne (sub_eq_zero.mpr h.symm)
        obtain ⟨_, h1, h2⟩ := hrem_props u hu3 hne'
        exact ⟨hu3, by simpa [P2] using h1, by simpa [c2, P2] using h2⟩)
    (fun u hu3 => by simp [Fin.sum_univ_two, F2, hu3])
    (fun u hu3 => by
      simp only [Fin.sum_univ_two, F2, P2, hu3, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      by_cases hne : f u j2 = w u
      · have hfm := hfull_m u hu3 hne; rw [hne] at hfm ⊢; linarith
      · obtain ⟨hpos, _, _⟩ := hrem_props u hu3 hne
        rw [mul_div_cancel₀ _ hpos.ne']; ring)
  set g2 := ∑ u ∈ L3, f u j2
  set M2 := ∑ u ∈ L3, f u j2 * p u j2
  set GL := ∑ u ∈ L3, (w u - f u j2)
  set ML := ∑ u ∈ L3, (w u * q u - f u j2 * p u j2)
  have h1g2_eq : 1 + g2 = w j2 := by
    rw [hw j2]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro u _ hu
    simp only [L3, mem_filter, mem_univ, true_and] at hu
    by_contra hne
    have := (edge u j2 hne).1; omega
  have hM2_eq : s.x j2 + M2 = w j2 * q j2 := by
    rw [hq j2]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro u _ hu
    simp only [L3, mem_filter, mem_univ, true_and] at hu
    by_contra hne
    have hf : f u j2 ≠ 0 := fun h0 => hne (by simp [h0])
    have := (edge u j2 hf).1; omega
  have hW2 : (fun a : Fin 2 => 1 + ∑ u ∈ L3, F2 u a) = ![w j2, 1 + GL] := by
    ext a; fin_cases a
    · change 1 + ∑ u ∈ L3, F2 u 0 = w j2
      have h1 : ∑ u ∈ L3, F2 u 0 = g2 :=
        Finset.sum_congr rfl fun u hu => by simp [F2, (mem_filter.mp hu).2]
      rw [h1, h1g2_eq]
    · change 1 + ∑ u ∈ L3, F2 u 1 = 1 + GL
      have h1 : ∑ u ∈ L3, F2 u 1 = GL :=
        Finset.sum_congr rfl fun u hu => by simp [F2, (mem_filter.mp hu).2]
      rw [h1]
  have hQ2 : (fun a : Fin 2 => c2 a + ∑ u ∈ L3, F2 u a * P2 u a) = ![w j2 * q j2, xL' + ML] := by
    ext a; fin_cases a
    · change s.x j2 + ∑ u ∈ L3, F2 u 0 * P2 u 0 = w j2 * q j2
      have h1 : ∑ u ∈ L3, F2 u 0 * P2 u 0 = M2 :=
        Finset.sum_congr rfl fun u hu => by simp [F2, P2, (mem_filter.mp hu).2]
      rw [h1, hM2_eq]
    · change xL' + ∑ u ∈ L3, F2 u 1 * P2 u 1 = xL' + ML
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu3 : s.layer u = 3 := (mem_filter.mp hu).2
      simp only [F2, P2, hu3, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      by_cases hne : f u j2 = w u
      · have hfm := hfull_m u hu3 hne; rw [hne] at hfm ⊢; linarith
      · obtain ⟨hpos, _, _⟩ := hrem_props u hu3 hne
        rw [mul_div_cancel₀ _ hpos.ne']
  dsimp only at hop2
  rw [hW2, hQ2] at hop2
  have hGL_nn : 0 ≤ GL := Finset.sum_nonneg fun u hu => sub_nonneg.mpr (hfj2_le u (mem_filter.mp hu).2)
  have h1GL_pos : 0 < 1 + GL := by linarith
  have hML_lo : GL * (xL' - 1 / 2) ≤ ML := by
    dsimp [GL, ML]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu3 := (mem_filter.mp hu).2
    by_cases hne : f u j2 = w u
    · have hfm := hfull_m u hu3 hne; rw [hne] at hfm ⊢; linarith
    · obtain ⟨hpos, _, h2⟩ := hrem_props u hu3 hne
      have := (le_div_iff₀ hpos).mp h2.1; linarith
  have hML_hi : ML ≤ GL * (xL' + 1 / 2) := by
    dsimp [GL, ML]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu3 := (mem_filter.mp hu).2
    by_cases hne : f u j2 = w u
    · have hfm := hfull_m u hu3 hne; rw [hne] at hfm ⊢; linarith
    · obtain ⟨hpos, _, h2⟩ := hrem_props u hu3 hne
      have := (div_le_iff₀ hpos).mp h2.2; linarith
  have hq2_in := q_mem_Icc nn edge hw hq j2
  have hq1_hi : xL' + ML ≤ (1 + GL) * q j2 := by
    have : xL' + 1 / 2 ≤ q j2 := by linarith [hq2_in.1]
    nlinarith only [hGL_nn, hML_hi, this]
  have hq1_lo' : (1 + GL) * (q j2 - 1) ≤ xL' + ML := by
    have := (le_div_iff₀ h1GL_pos).mp hq1_lo; linarith
  have hWsum : 1 + (w j2 + (1 + GL)) = ((K + 3 : ℕ) : ℝ) := by
    have hsum : g2 + GL = (K : ℝ) := by
      rw [← hsumw]; dsimp [g2, GL]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    push_cast; linarith [h1g2_eq]
  set Qb0 : ℝ := (q j2 - 1 / 2) + w j2 * q j2 + (xL' + ML)
  have hop3 : Open (K + 2 + 1) 1 (s.x i) (fun _ => q j2 - 1 / 2)
      (fun _ => ((K + 3 : ℕ) : ℝ)) (fun _ => Qb0) :=
    step hop2 le_rfl (fun _ => q j2 - 1 / 2) (fun _ => ((K + 3 : ℕ) : ℝ)) (fun _ => Qb0)
      (fun a _ => ![w j2, 1 + GL] a) (fun a _ => ![w j2 * q j2, xL' + ML] a)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
      (fun a _ => by
        fin_cases a
        · change 0 ≤ w j2; exact (w_pos nn hw j2).le
        · change 0 ≤ 1 + GL; linarith)
      (fun a _ => by
        fin_cases a
        · change w j2 * (s.x j2 - 1 / 2) ≤ w j2 * q j2 ∧ w j2 * q j2 ≤ w j2 * (s.x j2 + 1 / 2)
          constructor <;> nlinarith only [w_pos nn hw j2, hq2_in.1, hq2_in.2]
        · change (1 + GL) * (xL' - 1 / 2) ≤ xL' + ML ∧ xL' + ML ≤ (1 + GL) * (xL' + 1 / 2)
          constructor <;> linarith)
      (fun a _ => by
        fin_cases a
        · change w j2 * (q j2 - 1 / 2 - 1 / 2) ≤ w j2 * q j2 ∧
            w j2 * q j2 ≤ w j2 * (q j2 - 1 / 2 + 1 / 2)
          constructor <;> nlinarith only [w_pos nn hw j2]
        · change (1 + GL) * (q j2 - 1 / 2 - 1 / 2) ≤ xL' + ML ∧
            xL' + ML ≤ (1 + GL) * (q j2 - 1 / 2 + 1 / 2)
          constructor <;> linarith)
      (fun a => by fin_cases a <;> simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton])
      (fun a => by fin_cases a <;> simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton])
      (fun _ => by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact hWsum.symm)
      (fun _ => by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp [Qb0]; ring)
  have hlo3 : ((K + 3 : ℕ) : ℝ) * (q j2 - 1 / 2 - 1 / 2) ≤ Qb0 := by
    rw [← hWsum]; dsimp [Qb0]; nlinarith only [w_pos nn hw j2, hq1_lo']
  have hhi3 : Qb0 ≤ ((K + 3 : ℕ) : ℝ) * (q j2 - 1 / 2 + 1 / 2) := by
    rw [← hWsum]; dsimp [Qb0]; nlinarith only [w_pos nn hw j2, hq1_hi]
  have hone3 : One (K + 3) (s.x i - Qb0 / ((K + 3 : ℕ) : ℝ)) :=
    close (by omega) (by simpa [Nat.add_assoc] using hop3) hlo3 hhi3
  have hcol := column hK3 hone3
  obtain ⟨t, htb, htsb, hoh⟩ := finish hN hcol
  have hdiv_np : Qb0 / ((K + 3 : ℕ) : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hQb0_le (by positivity)
  have hharm_ge : 0 ≤ harmC N - harmC (K + 3) := sub_nonneg.mpr (harmC_mono hK3)
  exact hno ⟨t, htb, htsb, by linarith⟩

/-! ### Section 5B: Pure algebraic contradiction (`clause6_alg_contradiction`) -/

private lemma alg_min_split (d d0 : ℝ) {a b rhs : ℝ}
    (h1 : d ≤ d0 → a < rhs) (h2 : d0 ≤ d → b < rhs) : min a b < rhs := by
  by_cases h : d ≤ d0
  · exact lt_of_le_of_lt (min_le_left _ _) (h1 h)
  · exact lt_of_le_of_lt (min_le_right _ _) (h2 (le_of_not_ge h))

private lemma alg_or_split (d m : ℝ) {P Q : Prop}
    (h1 : d ≤ m → P) (h2 : m ≤ d → Q) : P ∨ Q := by
  by_cases h : d ≤ m
  · exact Or.inl (h1 h)
  · exact Or.inr (h2 (le_of_not_ge h))

/-- Reusable concrete-`K` 3-interval contradiction helper for `K = 6..15`. -/
private lemma alg_contra_concrete_K (K : ℕ) (hK2 : 2 ≤ K) (δ Y c0 dcor fL dc0 : ℝ)
    (hδ0 : 0 < δ) (hY0 : Y < δ / ((K : ℝ) + 2))
    (hC0 : 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4)) < Y)
    (hub : (0 < ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ ∧
        Y ≤ ((K : ℝ) + 3) * (((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ) ^ 2 / (4 * (K : ℝ))) ∨
      (Y < δ / ((K : ℝ) + 2) - 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3)) ∧
        Y < (1 - δ - 2 * c0) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))))
    (hcor : ((K : ℝ) + 1) * δ + 1 / 2 ≤ (K : ℝ) / 4 →
      1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)) < Y)
    (hc2 : fL ≤ ((K : ℝ) + 1) * (1 / 2 - δ) →
      let W := (K : ℝ) + 1
      let dp := fL * (W - 2 * fL) / (2 * W * (1 + fL))
      (dp ≤ δ → (1 + 1 / (2 * (1 + fL)) + 3 * dp) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) < Y) ∧
      (δ ≤ dp → (3 / 2 + 3 * δ - (W * δ + fL / 2) / (1 + W - fL)) / ((K : ℝ) + 4) -
        3 / (2 * ((K : ℝ) + 3)) < Y))
    (hWdc : ((K : ℝ) + 1) * dcor + 1 / 2 ≤ (K : ℝ) / 4)
    (hfLcap : fL ≤ ((K : ℝ) + 1) * (1 / 2 - dc0))
    (hseg1 : ∀ d, 0 < d → d ≤ dcor →
      (0 < ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - d →
        min (d / ((K : ℝ) + 2))
          (((K : ℝ) + 3) * (((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - d) ^ 2 / (4 * (K : ℝ))) <
        1 / (2 * ((K : ℝ) + 4)) - d / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) ∧
      min (d / ((K : ℝ) + 2) - 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3)))
        ((1 - d - 2 * c0) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))) <
      1 / (2 * ((K : ℝ) + 4)) - d / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)))
    (hseg2 : ∀ d, dcor < d → d ≤ dc0 →
      let W := (K : ℝ) + 1
      let dp := fL * (W - 2 * fL) / (2 * W * (1 + fL))
      let lb := if dp ≤ d then (1 + 1 / (2 * (1 + fL)) + 3 * dp) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3))
                else (3 / 2 + 3 * d - (W * d + fL / 2) / (1 + W - fL)) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3))
      (0 < ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - d →
        min (d / ((K : ℝ) + 2))
          (((K : ℝ) + 3) * (((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - d) ^ 2 / (4 * (K : ℝ))) < lb) ∧
      min (d / ((K : ℝ) + 2) - 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3)))
        ((1 - d - 2 * c0) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))) < lb)
    (hSdc : ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) ≤ dc0)
    (hheart_dc : (1 - dc0 - 2 * c0) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3)) ≤
      1 / (((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4))) :
    False := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hWpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  by_cases h1 : δ ≤ dcor
  · have hlb := hcor (by nlinarith only [hWpos, h1, hWdc])
    obtain ⟨ha, hb⟩ := hseg1 δ hδ0 h1
    rcases hub with ⟨hSp, hYq⟩ | ⟨hY1, hY2⟩
    · have := ha hSp; have : Y ≤ min _ _ := le_min hY0.le hYq; linarith
    · have : Y ≤ min _ _ := le_min hY1.le hY2.le; linarith
  · push Not at h1
    by_cases h2 : δ ≤ dc0
    · have hc2' := hc2 (by nlinarith only [hWpos, h2, hfLcap])
      obtain ⟨ha, hb⟩ := hseg2 δ h1 h2
      have hlb : (if fL * (((K : ℝ) + 1) - 2 * fL) / (2 * ((K : ℝ) + 1) * (1 + fL)) ≤ δ
          then (1 + 1 / (2 * (1 + fL)) +
            3 * (fL * (((K : ℝ) + 1) - 2 * fL) / (2 * ((K : ℝ) + 1) * (1 + fL)))) / ((K : ℝ) + 4) -
            3 / (2 * ((K : ℝ) + 3))
          else (3 / 2 + 3 * δ - (((K : ℝ) + 1) * δ + fL / 2) / (1 + ((K : ℝ) + 1) - fL)) /
            ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3))) < Y := by
        split_ifs with hdp
        · exact hc2'.1 hdp
        · push Not at hdp; exact hc2'.2 hdp.le
      rcases hub with ⟨hSp, hYq⟩ | ⟨hY1, hY2⟩
      · have := ha hSp; have : Y ≤ min _ _ := le_min hY0.le hYq; linarith
      · have : Y ≤ min _ _ := le_min hY1.le hY2.le; linarith
    · push Not at h2
      rcases hub with ⟨hSp, _⟩ | ⟨_, hY2⟩
      · linarith
      · have : (1 - δ - 2 * c0) / (K : ℝ) ≤ (1 - dc0 - 2 * c0) / (K : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hKpos.le
        linarith

/-- Contradiction for `6 ≤ K ≤ 15` (10 concrete integer cases). -/
private lemma alg_contra_6_15 (K : ℕ) (hK6 : 6 ≤ K) (hK15 : K ≤ 15) (δ Y : ℝ)
    (hδ0 : 0 < δ) (hY0 : Y < δ / ((K : ℝ) + 2))
    (hC0 : 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4)) < Y)
    (hub_c0 : ∀ c0 : ℝ, 0 < c0 → c0 ^ 2 * ((K : ℝ) + 3) ≤ 3 →
      (0 < ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ ∧
        Y ≤ ((K : ℝ) + 3) * (((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ) ^ 2 / (4 * (K : ℝ))) ∨
      (Y < δ / ((K : ℝ) + 2) - 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3)) ∧
        Y < (1 - δ - 2 * c0) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))))
    (hcor : ((K : ℝ) + 1) * δ + 1 / 2 ≤ (K : ℝ) / 4 →
      1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)) < Y)
    (hc2 : ∀ fL : ℝ, 0 < fL → 2 * fL < (K : ℝ) + 1 → fL ≤ ((K : ℝ) + 1) * (1 / 2 - δ) →
      let W := (K : ℝ) + 1
      let dp := fL * (W - 2 * fL) / (2 * W * (1 + fL))
      (dp ≤ δ → (1 + 1 / (2 * (1 + fL)) + 3 * dp) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) < Y) ∧
      (δ ≤ dp → (3 / 2 + 3 * δ - (W * δ + fL / 2) / (1 + W - fL)) / ((K : ℝ) + 4) -
        3 / (2 * ((K : ℝ) + 3)) < Y)) :
    False := by
  rcases (by omega : K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12 ∨ K = 13 ∨ K = 14 ∨ K = 15)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- K = 6
    refine alg_contra_concrete_K 6 (by omega) δ Y (4 / 7) (14 / 100) (1 / 2) (28 / 100) hδ0 hY0 hC0
      (hub_c0 (4 / 7) (by norm_num) (by norm_num)) hcor (hc2 (1 / 2) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
    · intro d hd0 hd1; norm_num
      refine ⟨fun _ => alg_or_split d (13 / 100) (fun h => by linarith) (fun h => by nlinarith only [h, hd1]),
        Or.inl (by linarith)⟩
    · intro d hd0 hd1; dsimp only; norm_num; split_ifs with hdp
      · exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          alg_or_split d (185 / 1000) (fun h => by linarith) (fun h => by linarith)⟩
      · push Not at hdp
        exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          Or.inl (by linarith)⟩
  · -- K = 7
    refine alg_contra_concrete_K 7 (by omega) δ Y (1 / 2) (155 / 1000) (3 / 4) (34 / 100) hδ0 hY0 hC0
      (hub_c0 (1 / 2) (by norm_num) (by norm_num)) hcor (hc2 (3 / 4) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
    · intro d hd0 hd1; norm_num
      refine ⟨fun _ => alg_or_split d (15 / 100) (fun h => by linarith) (fun h => by nlinarith only [h, hd1]),
        Or.inl (by linarith)⟩
    · intro d hd0 hd1; dsimp only; norm_num; split_ifs with hdp
      · exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          alg_or_split d (225 / 1000) (fun h => by linarith) (fun h => by linarith)⟩
      · push Not at hdp
        exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          Or.inl (by linarith)⟩
  · -- K = 8
    refine alg_contra_concrete_K 8 (by omega) δ Y (1 / 2) (155 / 1000) (3 / 4) (34 / 100) hδ0 hY0 hC0
      (hub_c0 (1 / 2) (by norm_num) (by norm_num)) hcor (hc2 (3 / 4) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
    · intro d hd0 hd1; norm_num
      exact ⟨fun _ => Or.inl (by linarith), Or.inl (by linarith)⟩
    · intro d hd0 hd1; dsimp only; norm_num; split_ifs with hdp
      · exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          alg_or_split d (24 / 100) (fun h => by linarith) (fun h => by linarith)⟩
      · push Not at hdp
        exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          Or.inl (by linarith)⟩
  · -- K = 9
    refine alg_contra_concrete_K 9 (by omega) δ Y (1 / 2) (155 / 1000) (3 / 4) (34 / 100) hδ0 hY0 hC0
      (hub_c0 (1 / 2) (by norm_num) (by norm_num)) hcor (hc2 (3 / 4) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
    · intro d hd0 hd1; norm_num
      exact ⟨fun _ => Or.inl (by linarith), Or.inl (by linarith)⟩
    · intro d hd0 hd1; dsimp only; norm_num; split_ifs with hdp
      · exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          alg_or_split d (255 / 1000) (fun h => by linarith) (fun h => by linarith)⟩
      · push Not at hdp
        exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          Or.inl (by linarith)⟩
  · -- K = 10
    refine alg_contra_concrete_K 10 (by omega) δ Y (4 / 9) (175 / 1000) (9 / 10) (36 / 100) hδ0 hY0 hC0
      (hub_c0 (4 / 9) (by norm_num) (by norm_num)) hcor (hc2 (9 / 10) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
    · intro d hd0 hd1; norm_num
      refine ⟨fun _ => alg_or_split d (17 / 100) (fun h => by linarith) (fun h => by nlinarith only [h, hd1]),
        Or.inl (by linarith)⟩
    · intro d hd0 hd1; dsimp only; norm_num; split_ifs with hdp
      · exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          alg_or_split d (28 / 100) (fun h => by linarith) (fun h => by linarith)⟩
      · push Not at hdp
        exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          Or.inl (by linarith)⟩
  · -- K = 11
    refine alg_contra_concrete_K 11 (by omega) δ Y (4 / 9) (175 / 1000) (9 / 10) (36 / 100) hδ0 hY0 hC0
      (hub_c0 (4 / 9) (by norm_num) (by norm_num)) hcor (hc2 (9 / 10) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
    · intro d hd0 hd1; norm_num
      exact ⟨fun _ => Or.inl (by linarith), Or.inl (by linarith)⟩
    · intro d hd0 hd1; dsimp only; norm_num; split_ifs with hdp
      · exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          alg_or_split d (29 / 100) (fun h => by linarith) (fun h => by linarith)⟩
      · push Not at hdp
        exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          Or.inl (by linarith)⟩
  · -- K = 12
    refine alg_contra_concrete_K 12 (by omega) δ Y (2 / 5) (185 / 1000) (5 / 4) (40 / 100) hδ0 hY0 hC0
      (hub_c0 (2 / 5) (by norm_num) (by norm_num)) hcor (hc2 (5 / 4) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
    · intro d hd0 hd1; norm_num
      refine ⟨fun _ => alg_or_split d (18 / 100) (fun h => by linarith) (fun h => by nlinarith only [h, hd1]),
        Or.inl (by linarith)⟩
    · intro d hd0 hd1; dsimp only; norm_num; split_ifs with hdp
      · exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          alg_or_split d (32 / 100) (fun h => by linarith) (fun h => by linarith)⟩
      · push Not at hdp
        exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          Or.inl (by linarith)⟩
  · -- K = 13
    refine alg_contra_concrete_K 13 (by omega) δ Y (2 / 5) (185 / 1000) (5 / 4) (40 / 100) hδ0 hY0 hC0
      (hub_c0 (2 / 5) (by norm_num) (by norm_num)) hcor (hc2 (5 / 4) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
    · intro d hd0 hd1; norm_num
      exact ⟨fun _ => Or.inl (by linarith), Or.inl (by linarith)⟩
    · intro d hd0 hd1; dsimp only; norm_num; split_ifs with hdp
      · exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          alg_or_split d (335 / 1000) (fun h => by linarith) (fun h => by linarith)⟩
      · push Not at hdp
        exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          Or.inl (by linarith)⟩
  · -- K = 14
    refine alg_contra_concrete_K 14 (by omega) δ Y (2 / 5) (185 / 1000) (5 / 4) (40 / 100) hδ0 hY0 hC0
      (hub_c0 (2 / 5) (by norm_num) (by norm_num)) hcor (hc2 (5 / 4) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
    · intro d hd0 hd1; norm_num
      exact ⟨fun _ => Or.inl (by linarith), Or.inl (by linarith)⟩
    · intro d hd0 hd1; dsimp only; norm_num; split_ifs with hdp
      · exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          alg_or_split d (345 / 1000) (fun h => by linarith) (fun h => by linarith)⟩
      · push Not at hdp
        exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          Or.inl (by linarith)⟩
  · -- K = 15
    refine alg_contra_concrete_K 15 (by omega) δ Y (2 / 5) (185 / 1000) (5 / 4) (40 / 100) hδ0 hY0 hC0
      (hub_c0 (2 / 5) (by norm_num) (by norm_num)) hcor (hc2 (5 / 4) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
    · intro d hd0 hd1; norm_num
      exact ⟨fun _ => Or.inl (by linarith), Or.inl (by linarith)⟩
    · intro d hd0 hd1; dsimp only; norm_num; split_ifs with hdp
      · exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          alg_or_split d (355 / 1000) (fun h => by linarith) (fun h => by linarith)⟩
      · push Not at hdp
        exact ⟨fun hS => Or.inr (by nlinarith only [hd0, hd1, hdp, hS]),
          Or.inl (by linarith)⟩

/-- Shared contradiction for `16 ≤ K`, `195/1000 < δ ≤ 26/100` using `C2(0, 3/4)` vs `UB1a(0)`. -/
private lemma alg_contra_c2_075 (K : ℕ) (hK16 : 16 ≤ K) (δ Y : ℝ)
    (h1 : 195 / 1000 < δ) (h2 : δ ≤ 26 / 100) (hY0 : Y < δ / ((K : ℝ) + 2))
    (hc2 : let W := (K : ℝ) + 1
      let fL : ℝ := 3 / 4
      let dp := fL * (W - 2 * fL) / (2 * W * (1 + fL))
      (dp ≤ δ → (1 + 1 / (2 * (1 + fL)) + 3 * dp) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) < Y) ∧
      (δ ≤ dp → (3 / 2 + 3 * δ - (W * δ + fL / 2) / (1 + W - fL)) / ((K : ℝ) + 4) -
        3 / (2 * ((K : ℝ) + 3)) < Y)) :
    False := by
  have hK16r : (16 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK16
  set W : ℝ := (K : ℝ) + 1
  have hWpos : 0 < W := by dsimp [W]; positivity
  have hK2pos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hK3pos : (0 : ℝ) < (K : ℝ) + 3 := by positivity
  have hK4pos : (0 : ℝ) < (K : ℝ) + 4 := by positivity
  set dp := (3 / 4 : ℝ) * (W - 2 * (3 / 4)) / (2 * W * (1 + 3 / 4))
  have hdp_eq : dp = 3 * (2 * (K : ℝ) - 1) / (28 * W) := by dsimp [dp, W]; field_simp; ring
  by_cases hdp : dp ≤ δ
  · have hlb := hc2.1 hdp
    have hcomb : (1 + 1 / (2 * (1 + (3 / 4 : ℝ))) + 3 * dp) / ((K : ℝ) + 4) -
        3 / (2 * ((K : ℝ) + 3)) < (26 / 100) / ((K : ℝ) + 2) :=
      lt_of_lt_of_le (lt_trans hlb hY0) (div_le_div_of_nonneg_right h2 hK2pos.le)
    have hnum : 1 + 1 / (2 * (1 + (3 / 4 : ℝ))) + 3 * dp = (54 * W - 27) / (28 * W) := by
      rw [hdp_eq]; dsimp [W]; field_simp; ring
    rw [hnum] at hcomb
    have hmul : 0 < 28 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by positivity
    have hc := mul_lt_mul_of_pos_left hcomb hmul
    have heq1 : 28 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        ((54 * W - 27) / (28 * W) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3))) =
        (54 * W - 27) * ((K : ℝ) + 2) * ((K : ℝ) + 3) -
          42 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) := by field_simp; ring
    have heq2 : 28 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        ((26 / 100) / ((K : ℝ) + 2)) =
        (728 / 100) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by field_simp; ring
    rw [heq1, heq2] at hc
    have hexp : (54 * W - 27) * ((K : ℝ) + 2) * ((K : ℝ) + 3) -
        42 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) -
        (728 / 100) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) =
        (118 / 25) * (K : ℝ) ^ 3 - (1381 / 25) * (K : ℝ) ^ 2 - (6683 / 25) * (K : ℝ) - 6534 / 25 := by
      dsimp [W]; ring
    have hpos3 : 0 < (118 / 25) * (K : ℝ) ^ 3 - (1381 / 25) * (K : ℝ) ^ 2 -
        (6683 / 25) * (K : ℝ) - 6534 / 25 := by
      have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      have h2' : 0 ≤ ((K : ℝ) - 16) * (K : ℝ) ^ 2 := by nlinarith only [hK16r]
      nlinarith only [hK16r, h1', h2']
    linarith
  · push Not at hdp
    have hlb := hc2.2 hdp.le
    have h1W_pos : 0 < (K : ℝ) + 5 / 4 := by linarith
    have h1W_eq : 1 + W - 3 / 4 = (K : ℝ) + 5 / 4 := by dsimp [W]; ring
    have hcomb : (3 / 2 + 3 * δ - (W * δ + (3 / 4) / 2) / ((K : ℝ) + 5 / 4)) / ((K : ℝ) + 4) -
        3 / (2 * ((K : ℝ) + 3)) < δ / ((K : ℝ) + 2) := by
      rw [← h1W_eq]; exact lt_trans hlb hY0
    have hdp_lt : δ < 3 / 14 := by
      rw [hdp_eq] at hdp
      have : 3 * (2 * (K : ℝ) - 1) / (28 * W) < 3 / 14 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 28 * W)]; dsimp [W]; linarith
      linarith
    have hmono : (3 / 2 + 3 * (195 / 1000) - (W * (195 / 1000) + (3 / 4) / 2) / ((K : ℝ) + 5 / 4)) ≤
        (3 / 2 + 3 * δ - (W * δ + (3 / 4) / 2) / ((K : ℝ) + 5 / 4)) := by
      rw [← sub_nonneg]
      have : (3 / 2 + 3 * δ - (W * δ + (3 / 4) / 2) / ((K : ℝ) + 5 / 4)) -
          (3 / 2 + 3 * (195 / 1000) - (W * (195 / 1000) + (3 / 4) / 2) / ((K : ℝ) + 5 / 4)) =
          (δ - 195 / 1000) * (3 * ((K : ℝ) + 5 / 4) - W) / ((K : ℝ) + 5 / 4) := by field_simp; ring
      rw [this]; apply div_nonneg _ h1W_pos.le
      have : 0 ≤ 3 * ((K : ℝ) + 5 / 4) - W := by dsimp [W]; linarith
      nlinarith only [h1, this]
    have hcomb2 : (3 / 2 + 3 * (195 / 1000) - (W * (195 / 1000) + (3 / 4) / 2) / ((K : ℝ) + 5 / 4)) /
        ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) < (3 / 14) / ((K : ℝ) + 2) := by
      have h1' := div_le_div_of_nonneg_right hmono hK4pos.le
      have h2' := div_lt_div_of_pos_right hdp_lt hK2pos
      linarith
    have hmul : 0 < 2 * ((K : ℝ) + 5 / 4) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by positivity
    have hc := mul_lt_mul_of_pos_left hcomb2 hmul
    have heq1 : 2 * ((K : ℝ) + 5 / 4) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        ((3 / 2 + 3 * (195 / 1000) - (W * (195 / 1000) + (3 / 4) / 2) / ((K : ℝ) + 5 / 4)) /
          ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3))) =
        (2 * ((K : ℝ) + 5 / 4) * (417 / 200) - 2 * (W * (195 / 1000) + 3 / 8)) *
          ((K : ℝ) + 2) * ((K : ℝ) + 3) -
        3 * ((K : ℝ) + 5 / 4) * ((K : ℝ) + 2) * ((K : ℝ) + 4) := by field_simp; ring
    have heq2 : 2 * ((K : ℝ) + 5 / 4) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        ((3 / 14) / ((K : ℝ) + 2)) =
        (3 / 7) * ((K : ℝ) + 5 / 4) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by field_simp; ring
    rw [heq1, heq2] at hc
    have hexp : (2 * ((K : ℝ) + 5 / 4) * (417 / 200) - 2 * (W * (195 / 1000) + 3 / 8)) *
          ((K : ℝ) + 2) * ((K : ℝ) + 3) -
        3 * ((K : ℝ) + 5 / 4) * ((K : ℝ) + 2) * ((K : ℝ) + 4) -
        (3 / 7) * ((K : ℝ) + 5 / 4) * ((K : ℝ) + 3) * ((K : ℝ) + 4) =
        (123 / 350) * (K : ℝ) ^ 3 - (6477 / 2800) * (K : ℝ) ^ 2 -
          (34581 / 2800) * (K : ℝ) - 16791 / 1400 := by dsimp [W]; ring
    have hpos3 : 0 < (123 / 350) * (K : ℝ) ^ 3 - (6477 / 2800) * (K : ℝ) ^ 2 -
        (34581 / 2800) * (K : ℝ) - 16791 / 1400 := by
      have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      have h2' : 0 ≤ ((K : ℝ) - 16) * (K : ℝ) ^ 2 := by nlinarith only [hK16r]
      nlinarith only [hK16r, h1', h2']
    linarith

/-- Contradiction for `16 ≤ K ≤ 24` (`c0 = 1/3`). -/
private lemma alg_contra_16_24 (K : ℕ) (hK16 : 16 ≤ K) (hK24 : K ≤ 24) (δ Y : ℝ)
    (hY0 : Y < δ / ((K : ℝ) + 2))
    (hub : (0 < ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ ∧
        Y ≤ ((K : ℝ) + 3) * (((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ) ^ 2 / (4 * (K : ℝ))) ∨
      (Y < δ / ((K : ℝ) + 2) - 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3)) ∧
        Y < (1 - δ - 2 * (1 / 3)) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))))
    (hcor : ((K : ℝ) + 1) * δ + 1 / 2 ≤ (K : ℝ) / 4 →
      1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)) < Y)
    (hc2 : ∀ fL : ℝ, 0 < fL → 2 * fL < (K : ℝ) + 1 → fL ≤ ((K : ℝ) + 1) * (1 / 2 - δ) →
      let W := (K : ℝ) + 1
      let dp := fL * (W - 2 * fL) / (2 * W * (1 + fL))
      (dp ≤ δ → (1 + 1 / (2 * (1 + fL)) + 3 * dp) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) < Y) ∧
      (δ ≤ dp → (3 / 2 + 3 * δ - (W * δ + fL / 2) / (1 + W - fL)) / ((K : ℝ) + 4) -
        3 / (2 * ((K : ℝ) + 3)) < Y))
    (hhi15 : (2 / 5 : ℝ) < δ →
      (21 / 10 - 27 / (10 * ((K : ℝ) + 1))) / ((K : ℝ) + 4) -
        5 / (2 * (K : ℝ) * ((K : ℝ) + 1)) - 3 / (2 * ((K : ℝ) + 3)) < Y) :
    False := by
  have hK16r : (16 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK16
  have hK24r : (K : ℝ) ≤ 24 := Nat.cast_le.mpr hK24
  set W : ℝ := (K : ℝ) + 1
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hWpos : 0 < W := by dsimp [W]; positivity
  have hK2pos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hK3pos : (0 : ℝ) < (K : ℝ) + 3 := by positivity
  have hK4pos : (0 : ℝ) < (K : ℝ) + 4 := by positivity
  by_cases h1 : δ ≤ 195 / 1000
  · have hlb := hcor (by dsimp [W]; nlinarith only [hK16r, h1])
    have hcomb : 1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)) <
        δ / ((K : ℝ) + 2) := lt_trans hlb hY0
    have hmul : 0 < 2 * (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by positivity
    have hclear := mul_lt_mul_of_pos_left hcomb hmul
    have hlhs : 2 * (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        (1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) =
        (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) -
          2 * δ * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) -
          ((K : ℝ) + 2) * ((K : ℝ) + 4) := by field_simp
    have hrhs : 2 * (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        (δ / ((K : ℝ) + 2)) = 2 * δ * (K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by field_simp
    rw [hlhs, hrhs] at hclear
    have hδ_le : 2 * δ ≤ 39 / 100 := by linarith
    have hpos_coef : 0 ≤ ((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4)) := by positivity
    have hbd : 2 * δ * (((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4))) ≤
        (39 / 100) * (((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4))) := by
      nlinarith only [hδ_le, hpos_coef]
    have hexp : (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - ((K : ℝ) + 2) * ((K : ℝ) + 4) -
        (39 / 100) * (((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4))) =
        (11 / 50) * (K : ℝ) ^ 3 - (56 / 25) * (K : ℝ) ^ 2 - (741 / 50) * (K : ℝ) - 434 / 25 := by ring
    have hpos3 : 0 < (11 / 50) * (K : ℝ) ^ 3 - (56 / 25) * (K : ℝ) ^ 2 -
        (741 / 50) * (K : ℝ) - 434 / 25 := by
      have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      have h2' : 0 ≤ ((K : ℝ) - 16) * (K : ℝ) ^ 2 := by nlinarith only [hK16r]
      nlinarith only [hK16r, h1', h2']
    linarith
  push Not at h1
  by_cases h2 : δ ≤ 26 / 100
  · exact alg_contra_c2_075 K hK16 δ Y h1 h2 hY0
      (hc2 (3 / 4) (by norm_num) (by linarith) (by nlinarith only [hK16r, h2]))
  push Not at h2
  by_cases h3 : δ ≤ 2 / 5
  · -- `0.26 < δ ≤ 0.40`: `C2(0, 5/4)` (`dp(5/4) ≤ 0.25 < 0.26`) gives `Y > 1 / (3 * (K + 4))`, contradicting `hub`!
    have hc2' := hc2 (5 / 4) (by norm_num) (by linarith) (by nlinarith only [hK16r, h3])
    set dp := (5 / 4 : ℝ) * (W - 2 * (5 / 4)) / (2 * W * (1 + 5 / 4))
    have hdp_le : dp ≤ δ := by
      dsimp [dp]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * W * (1 + 5 / 4))]
      dsimp [W]; nlinarith only [hK16r, hK24r, h2]
    have hlb := hc2'.1 hdp_le
    have hid : 1 + 1 / (2 * (1 + (5 / 4 : ℝ))) + 3 * dp = 37 / 18 - 25 / (12 * W) := by
      dsimp [dp]; field_simp; ring
    rw [hid] at hlb
    have hlb_clean : 1 / (3 * ((K : ℝ) + 4)) < Y := by
      have hstep : 1 / (3 * ((K : ℝ) + 4)) ≤
          (37 / 18 - 25 / (12 * W)) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) := by
        rw [← sub_nonneg]
        have : (37 / 18 - 25 / (12 * W)) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) -
            1 / (3 * ((K : ℝ) + 4)) =
            (8 * (K : ℝ) ^ 2 - 97 * (K : ℝ) - 255) / (36 * W * ((K : ℝ) + 3) * ((K : ℝ) + 4)) := by
          dsimp [W]; field_simp; ring
        rw [this]; apply div_nonneg _ (by positivity); nlinarith only [hK16r]
      linarith
    rcases hub with ⟨hSp, hYq⟩ | ⟨_, hY2⟩
    · have hS_ub : ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ ≤ 17 / 100 := by
        have : ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) ≤ 23 / 54 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 3))]; linarith
        linarith
      have hYq_ub : ((K : ℝ) + 3) * (((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ) ^ 2 / (4 * (K : ℝ)) ≤
          ((K : ℝ) + 3) * (17 / 100) ^ 2 / (4 * (K : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hSp, hS_ub]) hK3pos.le
      have hcontra : ((K : ℝ) + 3) * (17 / 100) ^ 2 / (4 * (K : ℝ)) ≤ 1 / (3 * ((K : ℝ) + 4)) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ)) (by positivity : (0 : ℝ) < 3 * ((K : ℝ) + 4))]
        nlinarith only [hK16r, hK24r]
      linarith
    · have h1' : (1 - δ - 2 * (1 / 3)) / (K : ℝ) ≤ (11 / 150) / (K : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hKpos.le
      have h2' : (11 / 150) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3)) ≤ 1 / (3 * ((K : ℝ) + 4)) := by
        rw [← sub_nonneg]
        have : 1 / (3 * ((K : ℝ) + 4)) - ((11 / 150) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))) =
            (39 * (K : ℝ) ^ 2 - 377 * (K : ℝ) - 1932) / (150 * (K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) + 4)) := by
          field_simp; ring
        rw [this]; apply div_nonneg _ (by positivity); nlinarith only [hK16r]
      linarith
  · -- `0.40 < δ`: `hhi15` gives `Y > 1 / (6 * (K + 4))`, contradicting `hub`!
    push Not at h3
    have hlb := hhi15 h3
    have hlb_clean : 1 / (6 * ((K : ℝ) + 4)) < Y := by
      have hstep : 1 / (6 * ((K : ℝ) + 4)) ≤
          (21 / 10 - 27 / (10 * W)) / ((K : ℝ) + 4) - 5 / (2 * (K : ℝ) * W) - 3 / (2 * ((K : ℝ) + 3)) := by
        rw [← sub_nonneg]
        have : (21 / 10 - 27 / (10 * W)) / ((K : ℝ) + 4) - 5 / (2 * (K : ℝ) * W) - 3 / (2 * ((K : ℝ) + 3)) -
            1 / (6 * ((K : ℝ) + 4)) =
            (13 * (K : ℝ) ^ 3 - 149 * (K : ℝ) ^ 2 - 774 * (K : ℝ) - 900) /
              (30 * (K : ℝ) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4)) := by
          dsimp [W]; field_simp; ring
        rw [this]; apply div_nonneg _ (by positivity)
        have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
        have h2' : 0 ≤ ((K : ℝ) - 16) * (K : ℝ) ^ 2 := by nlinarith only [hK16r]
        nlinarith only [hK16r, h1', h2']
      linarith
    rcases hub with ⟨hSp, hYq⟩ | ⟨_, hY2⟩
    · have hS_ub : ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ ≤ 3 / 100 := by
        have : ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) ≤ 23 / 54 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 3))]; linarith
        linarith
      have hYq_ub : ((K : ℝ) + 3) * (((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ) ^ 2 / (4 * (K : ℝ)) ≤
          ((K : ℝ) + 3) * (3 / 100) ^ 2 / (4 * (K : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hSp, hS_ub]) hK3pos.le
      have hcontra : ((K : ℝ) + 3) * (3 / 100) ^ 2 / (4 * (K : ℝ)) ≤ 1 / (6 * ((K : ℝ) + 4)) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ)) (by positivity : (0 : ℝ) < 6 * ((K : ℝ) + 4))]
        nlinarith only [hK16r, hK24r]
      linarith
    · have h1' : (1 - δ - 2 * (1 / 3)) / (K : ℝ) ≤ (-1 / 15) / (K : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hKpos.le
      have h2' : (-1 / 15) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3)) ≤ 1 / (6 * ((K : ℝ) + 4)) := by
        rw [← sub_nonneg]
        have : 1 / (6 * ((K : ℝ) + 4)) - ((-1 / 15) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))) =
            (7 * (K : ℝ) ^ 2 - 61 * (K : ℝ) - 336) / (30 * (K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) + 4)) := by
          field_simp; ring
        rw [this]; apply div_nonneg _ (by positivity); nlinarith only [hK16r]
      linarith

/-- Contradiction for `25 ≤ K ≤ 89` (uses only `UB1a(0)` for `δ ≤ 0.40`, and `Y_ub_c0` for `δ > 0.40`). -/
private lemma alg_contra_25_89 (K : ℕ) (hK25 : 25 ≤ K) (hK89 : K ≤ 89) (δ Y : ℝ)
    (hY0 : Y < δ / ((K : ℝ) + 2))
    (hub_c0 : ∀ c0 : ℝ, 0 < c0 → c0 ^ 2 * ((K : ℝ) + 3) ≤ 3 →
      (0 < ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ ∧
        Y ≤ ((K : ℝ) + 3) * (((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ) ^ 2 / (4 * (K : ℝ))) ∨
      (Y < δ / ((K : ℝ) + 2) - 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3)) ∧
        Y < (1 - δ - 2 * c0) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))))
    (hcor : ((K : ℝ) + 1) * δ + 1 / 2 ≤ (K : ℝ) / 4 →
      1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)) < Y)
    (hc2 : ∀ fL : ℝ, 0 < fL → 2 * fL < (K : ℝ) + 1 → fL ≤ ((K : ℝ) + 1) * (1 / 2 - δ) →
      let W := (K : ℝ) + 1
      let dp := fL * (W - 2 * fL) / (2 * W * (1 + fL))
      (dp ≤ δ → (1 + 1 / (2 * (1 + fL)) + 3 * dp) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) < Y) ∧
      (δ ≤ dp → (3 / 2 + 3 * δ - (W * δ + fL / 2) / (1 + W - fL)) / ((K : ℝ) + 4) -
        3 / (2 * ((K : ℝ) + 3)) < Y))
    (hhi15 : (2 / 5 : ℝ) < δ →
      (21 / 10 - 27 / (10 * ((K : ℝ) + 1))) / ((K : ℝ) + 4) -
        5 / (2 * (K : ℝ) * ((K : ℝ) + 1)) - 3 / (2 * ((K : ℝ) + 3)) < Y) :
    False := by
  have hK25r : (25 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK25
  have hK89r : (K : ℝ) ≤ 89 := Nat.cast_le.mpr hK89
  set W : ℝ := (K : ℝ) + 1
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hWpos : 0 < W := by dsimp [W]; positivity
  have hK2pos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hK3pos : (0 : ℝ) < (K : ℝ) + 3 := by positivity
  have hK4pos : (0 : ℝ) < (K : ℝ) + 4 := by positivity
  by_cases h1 : δ ≤ 1 / 5
  · -- `δ ≤ 0.20`: `C1_cor` vs `δ / (K + 2)`
    have hlb := hcor (by dsimp [W]; nlinarith only [hK25r, h1])
    have hcomb : 1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)) <
        δ / ((K : ℝ) + 2) := lt_trans hlb hY0
    have hmul : 0 < 2 * (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by positivity
    have hc := mul_lt_mul_of_pos_left hcomb hmul
    have hlhs : 2 * (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        (1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) =
        (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) -
          2 * δ * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) -
          ((K : ℝ) + 2) * ((K : ℝ) + 4) := by field_simp
    have hrhs : 2 * (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        (δ / ((K : ℝ) + 2)) = 2 * δ * (K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by field_simp
    rw [hlhs, hrhs] at hc
    have hδ_le : 2 * δ ≤ 2 / 5 := by linarith
    have hpos_coef : 0 ≤ ((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4)) := by positivity
    have hbd : 2 * δ * (((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4))) ≤
        (2 / 5) * (((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4))) := by
      nlinarith only [hδ_le, hpos_coef]
    have hexp : (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - ((K : ℝ) + 2) * ((K : ℝ) + 4) -
        (2 / 5) * (((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4))) =
        (1 / 5) * (K : ℝ) ^ 3 - (12 / 5) * (K : ℝ) ^ 2 - (76 / 5) * (K : ℝ) - 88 / 5 := by ring
    have hpos3 : 0 < (1 / 5) * (K : ℝ) ^ 3 - (12 / 5) * (K : ℝ) ^ 2 -
        (76 / 5) * (K : ℝ) - 88 / 5 := by
      have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      have h2' : 0 ≤ ((K : ℝ) - 25) * (K : ℝ) ^ 2 := by nlinarith only [hK25r]
      nlinarith only [hK25r, h1', h2']
    linarith
  push Not at h1
  by_cases h2 : δ ≤ 26 / 100
  · exact alg_contra_c2_075 K (by omega) δ Y (by linarith) h2 hY0
      (hc2 (3 / 4) (by norm_num) (by linarith) (by nlinarith only [hK25r, h2]))
  push Not at h2
  by_cases h3 : δ ≤ 33 / 100
  · -- `0.26 < δ ≤ 0.33`: `C2(0, 1)` (`dp(1) = (W - 2)/(4*W) < 1/4 < 0.26`) vs `0.33 / (K + 2)`!
    have hc2' := hc2 1 (by norm_num) (by linarith) (by nlinarith only [hK25r, h3])
    set dp := (1 : ℝ) * (W - 2 * 1) / (2 * W * (1 + 1))
    have hdp_le : dp ≤ δ := by
      dsimp [dp]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * W * (1 + 1))]
      dsimp [W]; nlinarith only [hK25r, h2]
    have hlb := hc2'.1 hdp_le
    have hid : 1 + 1 / (2 * (1 + (1 : ℝ))) + 3 * dp = 2 - 3 / (2 * W) := by
      dsimp [dp]; field_simp; ring
    rw [hid] at hlb
    have hcomb : (2 - 3 / (2 * W)) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) <
        (33 / 100) / ((K : ℝ) + 2) :=
      lt_of_lt_of_le (lt_trans hlb hY0) (div_le_div_of_nonneg_right h3 hK2pos.le)
    have hmul : 0 < 2 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by positivity
    have hc := mul_lt_mul_of_pos_left hcomb hmul
    have heq1 : 2 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        ((2 - 3 / (2 * W)) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3))) =
        (4 * W - 3) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - 3 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) := by
      field_simp; ring
    have heq2 : 2 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) * ((33 / 100) / ((K : ℝ) + 2)) =
        (33 / 50) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by field_simp; ring
    rw [heq1, heq2] at hc
    have hexp : (4 * W - 3) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - 3 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) -
        (33 / 50) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) =
        (17 / 50) * (K : ℝ) ^ 3 - (132 / 25) * (K : ℝ) ^ 2 - (1277 / 50) * (K : ℝ) - 648 / 25 := by
      dsimp [W]; ring
    have hpos3 : 0 < (17 / 50) * (K : ℝ) ^ 3 - (132 / 25) * (K : ℝ) ^ 2 -
        (1277 / 50) * (K : ℝ) - 648 / 25 := by
      have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      have h2' : 0 ≤ ((K : ℝ) - 25) * (K : ℝ) ^ 2 := by nlinarith only [hK25r]
      nlinarith only [hK25r, h1', h2']
    linarith
  push Not at h3
  by_cases h4 : δ ≤ 2 / 5
  · -- `0.33 < δ ≤ 0.40`: `C2(0, 2)` (`dp(2) = (W - 4)/(3*W) < 0.33` for `K ≤ 89`) vs `0.40 / (K + 2)`!
    have hc2' := hc2 2 (by norm_num) (by linarith) (by nlinarith only [hK25r, h4])
    set dp := (2 : ℝ) * (W - 2 * 2) / (2 * W * (1 + 2))
    have hdp_le : dp ≤ δ := by
      dsimp [dp]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * W * (1 + 2))]
      dsimp [W]; nlinarith only [hK25r, hK89r, h3]
    have hlb := hc2'.1 hdp_le
    have hid : 1 + 1 / (2 * (1 + (2 : ℝ))) + 3 * dp = 13 / 6 - 4 / W := by
      dsimp [dp]; field_simp; ring
    rw [hid] at hlb
    have hcomb : (13 / 6 - 4 / W) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) <
        (2 / 5) / ((K : ℝ) + 2) :=
      lt_of_lt_of_le (lt_trans hlb hY0) (div_le_div_of_nonneg_right h4 hK2pos.le)
    have hmul : 0 < 6 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by positivity
    have hc := mul_lt_mul_of_pos_left hcomb hmul
    have heq1 : 6 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        ((13 / 6 - 4 / W) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3))) =
        (13 * W - 24) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - 9 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) := by
      field_simp; ring
    have heq2 : 6 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) * ((2 / 5) / ((K : ℝ) + 2)) =
        (12 / 5) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by field_simp; ring
    rw [heq1, heq2] at hc
    have hexp : (13 * W - 24) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - 9 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) -
        (12 / 5) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) =
        (8 / 5) * (K : ℝ) ^ 3 - (141 / 5) * (K : ℝ) ^ 2 - (743 / 5) * (K : ℝ) - 834 / 5 := by
      dsimp [W]; ring
    have hpos3 : 0 < (8 / 5) * (K : ℝ) ^ 3 - (141 / 5) * (K : ℝ) ^ 2 -
        (743 / 5) * (K : ℝ) - 834 / 5 := by
      have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      have h2' : 0 ≤ ((K : ℝ) - 25) * (K : ℝ) ^ 2 := by nlinarith only [hK25r]
      nlinarith only [hK25r, h1', h2']
    linarith
  · -- `0.40 < δ`: `hhi15` vs `Y_ub_c0` across the 3 bands `25..45`, `46..72`, `73..89`!
    push Not at h4
    have hlb := hhi15 h4
    have hband : ∀ (c0 ccut : ℝ), 0 < c0 → c0 ^ 2 * ((K : ℝ) + 3) ≤ 3 → 0 < ccut →
        ccut / ((K : ℝ) + 4) ≤
          (21 / 10 - 27 / (10 * W)) / ((K : ℝ) + 4) - 5 / (2 * (K : ℝ) * W) - 3 / (2 * ((K : ℝ) + 3)) →
        ((K : ℝ) + 3) * (1 / 10 : ℝ) ^ 2 / (4 * (K : ℝ)) ≤ ccut / ((K : ℝ) + 4) →
        (3 / 5 - 2 * c0) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3)) ≤ ccut / ((K : ℝ) + 4) →
        False := by
      intro c0 ccut hc0p hc0sq hcp hlb_ok hy1_ok hy2_ok
      rcases hub_c0 c0 hc0p hc0sq with ⟨hSp, hYq⟩ | ⟨_, hY2⟩
      · have hS_ub : ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ ≤ 1 / 10 := by
          have : ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 3))]; linarith
          linarith
        have hYq_ub : ((K : ℝ) + 3) * (((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ) ^ 2 / (4 * (K : ℝ)) ≤
            ((K : ℝ) + 3) * (1 / 10 : ℝ) ^ 2 / (4 * (K : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (by nlinarith only [hSp, hS_ub]) hK3pos.le
        linarith
      · have : (1 - δ - 2 * c0) / (K : ℝ) ≤ (3 / 5 - 2 * c0) / (K : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hKpos.le
        linarith
    by_cases hK45 : K ≤ 45
    · have hK45r : (K : ℝ) ≤ 45 := Nat.cast_le.mpr hK45
      refine hband (1 / 4) (3 / 10) (by norm_num) (by linarith) (by norm_num) ?_ ?_ ?_
      · rw [← sub_nonneg]
        have : (21 / 10 - 27 / (10 * W)) / ((K : ℝ) + 4) - 5 / (2 * (K : ℝ) * W) -
            3 / (2 * ((K : ℝ) + 3)) - (3 / 10) / ((K : ℝ) + 4) =
            (3 * (K : ℝ) ^ 3 - 55 * (K : ℝ) ^ 2 - 262 * (K : ℝ) - 300) /
              (10 * (K : ℝ) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4)) := by dsimp [W]; field_simp; ring
        rw [this]; apply div_nonneg _ (by positivity)
        have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
        have h2' : 0 ≤ ((K : ℝ) - 25) * (K : ℝ) ^ 2 := by nlinarith only [hK25r]
        nlinarith only [hK25r, h1', h2']
      · rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ)) hK4pos]; nlinarith only [hK25r, hK45r]
      · rw [← sub_nonneg]
        have : (3 / 10) / ((K : ℝ) + 4) - ((3 / 5 - 2 * (1 / 4)) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))) =
            (2 * (K : ℝ) ^ 2 - 28 * (K : ℝ) - 132) / (10 * (K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) + 4)) := by
          field_simp; ring
        rw [this]; apply div_nonneg _ (by positivity); nlinarith only [hK25r]
    push Not at hK45
    have hK46r : (46 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 46 ≤ K by omega)
    have hlb35 : (7 / 20 : ℝ) / ((K : ℝ) + 4) ≤
        (21 / 10 - 27 / (10 * W)) / ((K : ℝ) + 4) - 5 / (2 * (K : ℝ) * W) - 3 / (2 * ((K : ℝ) + 3)) := by
      rw [← sub_nonneg]
      have : (21 / 10 - 27 / (10 * W)) / ((K : ℝ) + 4) - 5 / (2 * (K : ℝ) * W) -
          3 / (2 * ((K : ℝ) + 3)) - (7 / 20) / ((K : ℝ) + 4) =
          (5 * (K : ℝ) ^ 3 - 114 * (K : ℝ) ^ 2 - 527 * (K : ℝ) - 600) /
            (20 * (K : ℝ) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4)) := by dsimp [W]; field_simp; ring
      rw [this]; apply div_nonneg _ (by positivity)
      have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      have h2' : 0 ≤ ((K : ℝ) - 46) * (K : ℝ) ^ 2 := by nlinarith only [hK46r]
      nlinarith only [hK46r, h1', h2']
    have hy1_35 : ((K : ℝ) + 3) * (1 / 10 : ℝ) ^ 2 / (4 * (K : ℝ)) ≤ (7 / 20) / ((K : ℝ) + 4) := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ)) hK4pos]; nlinarith only [hK46r, hK89r]
    by_cases hK72 : K ≤ 72
    · have hK72r : (K : ℝ) ≤ 72 := Nat.cast_le.mpr hK72
      refine hband (1 / 5) (7 / 20) (by norm_num) (by linarith) (by norm_num) hlb35 hy1_35 ?_
      rw [← sub_nonneg]
      have : (7 / 20) / ((K : ℝ) + 4) - ((3 / 5 - 2 * (1 / 5)) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))) =
          (3 * (K : ℝ) ^ 2 - 67 * (K : ℝ) - 288) / (20 * (K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) + 4)) := by
        field_simp; ring
      rw [this]; apply div_nonneg _ (by positivity); nlinarith only [hK46r]
    · push Not at hK72
      have hK73r : (73 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 73 ≤ K by omega)
      refine hband (1 / 6) (7 / 20) (by norm_num) (by linarith) (by norm_num) hlb35 hy1_35 ?_
      rw [← sub_nonneg]
      have : (7 / 20) / ((K : ℝ) + 4) - ((3 / 5 - 2 * (1 / 6)) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))) =
          (5 * (K : ℝ) ^ 2 - 229 * (K : ℝ) - 912) / (60 * (K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) + 4)) := by
        field_simp; ring
      rw [this]; apply div_nonneg _ (by positivity); nlinarith only [hK73r]

/-- Contradiction for all `90 ≤ K` using ONLY `UB1a(0): Y < δ / (K + 2)` (zero `GL`, zero `heart`)! -/
private lemma alg_contra_ge90 (K : ℕ) (hK90 : 90 ≤ K) (δ Y : ℝ)
    (hδ5 : δ < 1 / 2) (hY0 : Y < δ / ((K : ℝ) + 2))
    (hcor : ((K : ℝ) + 1) * δ + 1 / 2 ≤ (K : ℝ) / 4 →
      1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)) < Y)
    (hc2 : ∀ fL : ℝ, 0 < fL → 2 * fL < (K : ℝ) + 1 → fL ≤ ((K : ℝ) + 1) * (1 / 2 - δ) →
      let W := (K : ℝ) + 1
      let dp := fL * (W - 2 * fL) / (2 * W * (1 + fL))
      (dp ≤ δ → (1 + 1 / (2 * (1 + fL)) + 3 * dp) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) < Y) ∧
      (δ ≤ dp → (3 / 2 + 3 * δ - (W * δ + fL / 2) / (1 + W - fL)) / ((K : ℝ) + 4) -
        3 / (2 * ((K : ℝ) + 3)) < Y))
    (hhi15 : (2 / 5 : ℝ) < δ →
      (21 / 10 - 27 / (10 * ((K : ℝ) + 1))) / ((K : ℝ) + 4) -
        5 / (2 * (K : ℝ) * ((K : ℝ) + 1)) - 3 / (2 * ((K : ℝ) + 3)) < Y) :
    False := by
  have hK90r : (90 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK90
  set W : ℝ := (K : ℝ) + 1
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hWpos : 0 < W := by dsimp [W]; positivity
  have hK2pos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hK3pos : (0 : ℝ) < (K : ℝ) + 3 := by positivity
  have hK4pos : (0 : ℝ) < (K : ℝ) + 4 := by positivity
  by_cases h1 : δ ≤ 22 / 100
  · have hlb := hcor (by dsimp [W]; nlinarith only [hK90r, h1])
    have hcomb : 1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)) <
        δ / ((K : ℝ) + 2) := lt_trans hlb hY0
    have hmul : 0 < 2 * (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by positivity
    have hc := mul_lt_mul_of_pos_left hcomb hmul
    have hlhs : 2 * (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        (1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) =
        (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) -
          2 * δ * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) -
          ((K : ℝ) + 2) * ((K : ℝ) + 4) := by field_simp
    have hrhs : 2 * (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        (δ / ((K : ℝ) + 2)) = 2 * δ * (K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by field_simp
    rw [hlhs, hrhs] at hc
    have hδ_le : 2 * δ ≤ 11 / 25 := by linarith
    have hpos_coef : 0 ≤ ((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4)) := by positivity
    have hbd : 2 * δ * (((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4))) ≤
        (11 / 25) * (((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4))) := by
      nlinarith only [hδ_le, hpos_coef]
    have hexp : (K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - ((K : ℝ) + 2) * ((K : ℝ) + 4) -
        (11 / 25) * (((K : ℝ) + 3) * ((2 * (K : ℝ) + 2) * ((K : ℝ) + 4))) =
        (3 / 25) * (K : ℝ) ^ 3 - (76 / 25) * (K : ℝ) ^ 2 - (418 / 25) * (K : ℝ) - 464 / 25 := by ring
    have hpos3 : 0 < (3 / 25) * (K : ℝ) ^ 3 - (76 / 25) * (K : ℝ) ^ 2 -
        (418 / 25) * (K : ℝ) - 464 / 25 := by
      have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      have h2' : 0 ≤ ((K : ℝ) - 90) * (K : ℝ) ^ 2 := by nlinarith only [hK90r]
      nlinarith only [hK90r, h1', h2']
    linarith
  push Not at h1
  by_cases h2 : δ ≤ 3 / 10
  · -- `0.22 < δ ≤ 0.30`: `C2(0, 1)` vs `δ / (K + 2)`!
    have hc2' := hc2 1 (by norm_num) (by linarith) (by nlinarith only [hK90r, h2])
    set dp := (1 : ℝ) * (W - 2 * 1) / (2 * W * (1 + 1))
    by_cases hdp : dp ≤ δ
    · have hlb := hc2'.1 hdp
      have hid : 1 + 1 / (2 * (1 + (1 : ℝ))) + 3 * dp = 2 - 3 / (2 * W) := by
        dsimp [dp]; field_simp; ring
      rw [hid] at hlb
      have hcomb : (2 - 3 / (2 * W)) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) <
          (3 / 10) / ((K : ℝ) + 2) :=
        lt_of_lt_of_le (lt_trans hlb hY0) (div_le_div_of_nonneg_right h2 hK2pos.le)
      have hmul : 0 < 2 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by positivity
      have hc := mul_lt_mul_of_pos_left hcomb hmul
      have heq1 : 2 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
          ((2 - 3 / (2 * W)) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3))) =
          (4 * W - 3) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - 3 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) := by
        field_simp; ring
      have heq2 : 2 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) * ((3 / 10) / ((K : ℝ) + 2)) =
          (3 / 5) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by field_simp; ring
      rw [heq1, heq2] at hc
      have hexp : (4 * W - 3) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - 3 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) -
          (3 / 5) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) =
          (2 / 5) * (K : ℝ) ^ 3 - (24 / 5) * (K : ℝ) ^ 2 - (122 / 5) * (K : ℝ) - 126 / 5 := by
        dsimp [W]; ring
      have hpos3 : 0 < (2 / 5) * (K : ℝ) ^ 3 - (24 / 5) * (K : ℝ) ^ 2 -
          (122 / 5) * (K : ℝ) - 126 / 5 := by
        have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
        have h2' : 0 ≤ ((K : ℝ) - 90) * (K : ℝ) ^ 2 := by nlinarith only [hK90r]
        nlinarith only [hK90r, h1', h2']
      linarith
    · push Not at hdp
      have hlb := hc2'.2 hdp.le
      have hdp_lt : δ < 1 / 4 := by
        have : dp < 1 / 4 := by
          dsimp [dp]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * W * (1 + 1))]; linarith
        linarith
      have hrew : 3 / 2 + 3 * δ - (W * δ + 1 / 2) / (1 + W - 1) = 3 / 2 + 2 * δ - 1 / (2 * W) := by
        have hW1 : 1 + W - 1 = W := by ring
        rw [hW1]; field_simp; ring
      rw [hrew] at hlb
      have hcomb : (194 / 100 - 1 / (2 * W)) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) <
          (1 / 4) / ((K : ℝ) + 2) := by
        have h1' : (194 / 100 - 1 / (2 * W)) / ((K : ℝ) + 4) ≤
            (3 / 2 + 2 * δ - 1 / (2 * W)) / ((K : ℝ) + 4) :=
          div_le_div_of_nonneg_right (by linarith) hK4pos.le
        have h2' : δ / ((K : ℝ) + 2) < (1 / 4) / ((K : ℝ) + 2) :=
          div_lt_div_of_pos_right hdp_lt hK2pos
        linarith
      have hmul : 0 < 2 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by positivity
      have hc := mul_lt_mul_of_pos_left hcomb hmul
      have heq1 : 2 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
          ((194 / 100 - 1 / (2 * W)) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3))) =
          (97 / 25 * W - 1) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - 3 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) := by
        field_simp; ring
      have heq2 : 2 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) * ((1 / 4) / ((K : ℝ) + 2)) =
          (1 / 2) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by field_simp; ring
      rw [heq1, heq2] at hc
      have hexp : (97 / 25 * W - 1) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - 3 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) -
          (1 / 2) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) =
          (19 / 50) * (K : ℝ) ^ 3 - (68 / 25) * (K : ℝ) ^ 2 - (691 / 50) * (K : ℝ) - 318 / 25 := by
        dsimp [W]; ring
      have hpos3 : 0 < (19 / 50) * (K : ℝ) ^ 3 - (68 / 25) * (K : ℝ) ^ 2 -
          (691 / 50) * (K : ℝ) - 318 / 25 := by
        have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
        have h2' : 0 ≤ ((K : ℝ) - 90) * (K : ℝ) ^ 2 := by nlinarith only [hK90r]
        nlinarith only [hK90r, h1', h2']
      linarith
  push Not at h2
  by_cases h3 : δ ≤ 2 / 5
  · -- `0.30 < δ ≤ 0.40`: `C2(0, 3/2)` (`dp(3/2) < 0.30 < δ`) vs `0.40 / (K + 2)`!
    have hc2' := hc2 (3 / 2) (by norm_num) (by linarith) (by nlinarith only [hK90r, h3])
    set dp := (3 / 2 : ℝ) * (W - 2 * (3 / 2)) / (2 * W * (1 + 3 / 2))
    have hdp_le : dp ≤ δ := by
      dsimp [dp]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * W * (1 + 3 / 2))]
      dsimp [W]; nlinarith only [hK90r, h2]
    have hlb := hc2'.1 hdp_le
    have hid : 1 + 1 / (2 * (1 + (3 / 2 : ℝ))) + 3 * dp = 21 / 10 - 27 / (10 * W) := by
      dsimp [dp]; field_simp; ring
    rw [hid] at hlb
    have hcomb : (21 / 10 - 27 / (10 * W)) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) <
        (2 / 5) / ((K : ℝ) + 2) :=
      lt_of_lt_of_le (lt_trans hlb hY0) (div_le_div_of_nonneg_right h3 hK2pos.le)
    have hmul : 0 < 10 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by positivity
    have hc := mul_lt_mul_of_pos_left hcomb hmul
    have heq1 : 10 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        ((21 / 10 - 27 / (10 * W)) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3))) =
        (21 * W - 27) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - 15 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) := by
      field_simp; ring
    have heq2 : 10 * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) * ((2 / 5) / ((K : ℝ) + 2)) =
        4 * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by field_simp; ring
    rw [heq1, heq2] at hc
    have hexp : (21 * W - 27) * ((K : ℝ) + 2) * ((K : ℝ) + 3) - 15 * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) -
        4 * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) =
        2 * (K : ℝ) ^ 3 - 38 * (K : ℝ) ^ 2 - 190 * (K : ℝ) - 204 := by dsimp [W]; ring
    have hpos3 : 0 < 2 * (K : ℝ) ^ 3 - 38 * (K : ℝ) ^ 2 - 190 * (K : ℝ) - 204 := by
      have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      have h2' : 0 ≤ ((K : ℝ) - 90) * (K : ℝ) ^ 2 := by nlinarith only [hK90r]
      nlinarith only [hK90r, h1', h2']
    linarith
  · -- `0.40 < δ`: `hhi15` vs `1 / (2 * (K + 2))`!
    push Not at h3
    have hlb := hhi15 h3
    have hcomb : (21 / 10 - 27 / (10 * W)) / ((K : ℝ) + 4) - 5 / (2 * (K : ℝ) * W) -
        3 / (2 * ((K : ℝ) + 3)) < (1 / 2) / ((K : ℝ) + 2) :=
      lt_trans (lt_trans hlb hY0) (div_lt_div_of_pos_right hδ5 hK2pos)
    have hmul : 0 < 10 * (K : ℝ) * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by positivity
    have hc := mul_lt_mul_of_pos_left hcomb hmul
    have heq1 : 10 * (K : ℝ) * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        ((21 / 10 - 27 / (10 * W)) / ((K : ℝ) + 4) - 5 / (2 * (K : ℝ) * W) - 3 / (2 * ((K : ℝ) + 3))) =
        (K : ℝ) * (21 * W - 27) * ((K : ℝ) + 2) * ((K : ℝ) + 3) -
          25 * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) -
          15 * (K : ℝ) * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) := by field_simp; ring
    have heq2 : 10 * (K : ℝ) * W * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) *
        ((1 / 2) / ((K : ℝ) + 2)) =
        5 * (K : ℝ) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by field_simp; ring
    rw [heq1, heq2] at hc
    have hexp : (K : ℝ) * (21 * W - 27) * ((K : ℝ) + 2) * ((K : ℝ) + 3) -
          25 * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) -
          15 * (K : ℝ) * W * ((K : ℝ) + 2) * ((K : ℝ) + 4) -
          5 * (K : ℝ) * W * ((K : ℝ) + 3) * ((K : ℝ) + 4) =
        (K : ℝ) ^ 4 - 71 * (K : ℝ) ^ 3 - 434 * (K : ℝ) ^ 2 - 866 * (K : ℝ) - 600 := by
      dsimp [W]; ring
    have hpos4 : 0 < (K : ℝ) ^ 4 - 71 * (K : ℝ) ^ 3 - 434 * (K : ℝ) ^ 2 - 866 * (K : ℝ) - 600 := by
      have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      have h2' : (K : ℝ) ^ 3 * (K : ℝ) = (K : ℝ) ^ 4 := by ring
      have h3' : 0 ≤ ((K : ℝ) - 90) * (K : ℝ) ^ 3 := mul_nonneg (by linarith) (by positivity)
      have h4' : 0 ≤ ((K : ℝ) - 90) * (K : ℝ) ^ 2 := mul_nonneg (by linarith) (by positivity)
      nlinarith only [hK90r, h1', h2', h3', h4']
    linarith

/-- Helper for `16 ≤ K` and `δ > 2/5`: slides `t ∈ [0, s]` so `fL = 3/2` fits in `C2`. -/
private lemma alg_c2_hi15 (K : ℕ) (hK16 : 16 ≤ K) (δ s Y : ℝ)
    (hs0 : 0 ≤ s) (hδ_lt_half : δ < 1 / 2)
    (hδ_s : 3 / 2 - s ≤ ((K : ℝ) + 1) * (1 / 2 - δ))
    (hC2_wrap : ∀ (t fL : ℝ), 0 ≤ t → t ≤ s → 0 < fL → 2 * fL < (K : ℝ) + 1 →
      0 < δ - t * (K : ℝ) / ((K : ℝ) + 1) → δ - t * (K : ℝ) / ((K : ℝ) + 1) < 1 / 2 →
      fL ≤ ((K : ℝ) + 1) * (1 / 2 - (δ - t * (K : ℝ) / ((K : ℝ) + 1))) →
      let W := (K : ℝ) + 1
      let d := δ - t * (K : ℝ) / W
      let dp := fL * (W - 2 * fL) / (2 * W * (1 + fL))
      (dp ≤ d → (1 + 1 / (2 * (1 + fL)) + 3 * dp) / ((K : ℝ) + 4) - t / W -
        3 / (2 * ((K : ℝ) + 3)) < Y) ∧
      (d ≤ dp → (3 / 2 + 3 * d - (W * d + fL / 2) / (1 + W - fL)) / ((K : ℝ) + 4) - t / W -
        3 / (2 * ((K : ℝ) + 3)) < Y))
    (hδ40 : (2 / 5 : ℝ) < δ) :
    (21 / 10 - 27 / (10 * ((K : ℝ) + 1))) / ((K : ℝ) + 4) -
      5 / (2 * (K : ℝ) * ((K : ℝ) + 1)) - 3 / (2 * ((K : ℝ) + 3)) < Y := by
  have hK16r : (16 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK16
  set W : ℝ := (K : ℝ) + 1
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hWpos : 0 < W := by dsimp [W]; linarith
  set x := W * (1 / 2 - δ)
  by_cases hx : 3 / 2 ≤ x
  · have hc2 := hC2_wrap 0 (3 / 2) le_rfl hs0 (by norm_num) (by dsimp [W]; linarith)
      (by simpa using (by linarith : 0 < δ)) (by simpa using hδ_lt_half) (by simpa [x] using hx)
    have hdp_le : (3 / 2 : ℝ) * (W - 2 * (3 / 2)) / (2 * W * (1 + 3 / 2)) ≤ δ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * W * (1 + 3 / 2))]; dsimp [W]; nlinarith only [hK16r, hδ40]
    have hlb := hc2.1 (by simpa using hdp_le)
    have hid : 1 + 1 / (2 * (1 + (3 / 2 : ℝ))) + 3 * ((3 / 2) * (W - 2 * (3 / 2)) / (2 * W * (1 + 3 / 2))) =
        21 / 10 - 27 / (10 * W) := by field_simp; ring
    simp only [zero_div, sub_zero] at hlb
    rw [hid] at hlb
    have : 0 ≤ 5 / (2 * (K : ℝ) * W) := by positivity
    linarith
  · push Not at hx
    have hx_pos : 0 < x := mul_pos hWpos (by linarith)
    set t := min (3 / 2 - x) (5 / (2 * (K : ℝ)))
    have ht0 : 0 ≤ t := le_min (by linarith) (by positivity)
    have hts : t ≤ s := le_trans (min_le_left _ _) (by linarith)
    have ht_ub : t ≤ 5 / (2 * (K : ℝ)) := min_le_right _ _
    set dt := δ - t * (K : ℝ) / W
    have hK_t_le : t * (K : ℝ) ≤ 5 / 2 := by
      have := mul_le_mul_of_nonneg_right ht_ub hKpos.le
      have hrew : 5 / (2 * (K : ℝ)) * (K : ℝ) = 5 / 2 := by field_simp
      linarith
    have hWdt_eq : W * (1 / 2 - dt) = x + t * (K : ℝ) := by dsimp [dt, x]; field_simp; ring
    have hWdt_ge : 3 / 2 ≤ W * (1 / 2 - dt) := by
      rw [hWdt_eq]
      by_cases hm : 3 / 2 - x ≤ 5 / (2 * (K : ℝ))
      · have hteq : t = 3 / 2 - x := min_eq_left hm
        rw [hteq]; nlinarith only [hK16r, hx]
      · have hteq : t = 5 / (2 * (K : ℝ)) := min_eq_right (le_of_not_ge hm)
        rw [hteq]
        have : 5 / (2 * (K : ℝ)) * (K : ℝ) = 5 / 2 := by field_simp
        rw [this]; linarith
    have hdt_lo : 1 / 2 - 4 / W < dt := by
      have hWdt_lt : W * (1 / 2 - dt) < 4 := by rw [hWdt_eq]; linarith
      have h1' : 1 / 2 - dt < 4 / W := (lt_div_iff₀ hWpos).mpr (by linarith)
      linarith
    have hdt_pos : 0 < dt := by
      have : 4 / W < 1 / 2 := (div_lt_iff₀ hWpos).mpr (by dsimp [W]; linarith)
      linarith
    have hdt_lt : dt < 1 / 2 := by
      have : 0 ≤ t * (K : ℝ) / W := by positivity
      dsimp [dt]; linarith
    have hc2 := hC2_wrap t (3 / 2) ht0 hts (by norm_num) (by dsimp [W]; linarith)
      hdt_pos hdt_lt hWdt_ge
    have hdp_le : (3 / 2 : ℝ) * (W - 2 * (3 / 2)) / (2 * W * (1 + 3 / 2)) ≤ dt := by
      have h1' : (3 / 2 : ℝ) * (W - 2 * (3 / 2)) / (2 * W * (1 + 3 / 2)) ≤ 1 / 2 - 4 / W := by
        rw [← sub_nonneg]
        have : (1 / 2 - 4 / W) - (3 / 2 : ℝ) * (W - 2 * (3 / 2)) / (2 * W * (1 + 3 / 2)) =
            (2 * W - 31) / (10 * W) := by field_simp; ring
        rw [this]; apply div_nonneg (by dsimp [W]; linarith) (by positivity)
      linarith
    have hlb := hc2.1 hdp_le
    have hid : 1 + 1 / (2 * (1 + (3 / 2 : ℝ))) + 3 * ((3 / 2) * (W - 2 * (3 / 2)) / (2 * W * (1 + 3 / 2))) =
        21 / 10 - 27 / (10 * W) := by field_simp; ring
    rw [hid] at hlb
    have htW_ub : t / W ≤ 5 / (2 * (K : ℝ) * W) := by
      rw [div_le_div_iff₀ hWpos (by positivity : (0 : ℝ) < 2 * (K : ℝ) * W)]
      nlinarith only [hWpos, hK_t_le]
    linarith

/-- Master pure-real algebraic contradiction closing Clause 6 for all `K ≥ 1` (`10 ≤ N`, `K + 4 ≤ N`). -/
private lemma clause6_alg_contradiction (K N : ℕ) (hK : 1 ≤ K) (hN10 : 10 ≤ N) (hKN : K + 4 ≤ N)
    (q0 c q2 GL s : ℝ)
    (hGL_nn : 0 ≤ GL) (hGL_le : GL ≤ (K : ℝ))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hδ_s : 3 / 2 - s ≤ ((K : ℝ) + 1) * (1 / 2 - (q0 - c)))
    (hq2_ub : q2 ≤ (GL + 3 / 2) / ((K : ℝ) + 3))
    (hUB1a : q0 < q2 + ((q0 - c) - GL) / ((K : ℝ) + 2))
    (hUB2a : GL ≤ 1 → ((K : ℝ) + 1 - GL) * q0 ≤
      ((K : ℝ) + 1 - GL) * q2 - GL * (1 / 2 + (q0 - c)))
    (hheart : 1 < GL → q0 < q2 - ((q0 - c) + GL ^ 2 / (GL + 1)) / (K : ℝ))
    (hC0 : harmC N - harmC (K + 1) < q0)
    (hC1 : ∀ t, 0 ≤ t → t ≤ s → (q0 - c) - t * (K : ℝ) / ((K : ℝ) + 1) ≤ 0 →
      3 / (2 * ((K : ℝ) + 3)) + 1 / (2 * ((K : ℝ) + 4)) - t / ((K : ℝ) + 1) < q0)
    (hCcor : 2 ≤ K → 0 ≤ (q0 - c) - s * (K : ℝ) / ((K : ℝ) + 1) →
      ((K : ℝ) + 1) * ((q0 - c) - s * (K : ℝ) / ((K : ℝ) + 1)) + 1 / 2 ≤ (K : ℝ) / 4 →
      (3 / 2 + ((q0 - c) - s * (K : ℝ) / ((K : ℝ) + 1)) -
        (((q0 - c) - s * (K : ℝ) / ((K : ℝ) + 1)) + 1 / 2) / (K : ℝ)) / ((K : ℝ) + 3) +
        1 / (2 * ((K : ℝ) + 4)) - s / ((K : ℝ) + 1) < q0)
    (hC2 : ∀ t fL α, 0 ≤ t → t ≤ s →
      0 < (q0 - c) - t * (K : ℝ) / ((K : ℝ) + 1) →
      (q0 - c) - t * (K : ℝ) / ((K : ℝ) + 1) < 1 / 2 →
      0 < fL → 2 * fL < (K : ℝ) + 1 → 0 ≤ α →
      α ≤ (q0 - c) - t * (K : ℝ) / ((K : ℝ) + 1) →
      fL * (1 - α) ≤ ((K : ℝ) + 1) * (1 / 2 - ((q0 - c) - t * (K : ℝ) / ((K : ℝ) + 1))) →
      2 * ((K : ℝ) + 1) * (1 + fL) * (((q0 - c) - t * (K : ℝ) / ((K : ℝ) + 1)) - α) ≤
        fL * (((K : ℝ) + 1) - 2 * fL) →
      (3 / 2 + 3 * ((q0 - c) - t * (K : ℝ) / ((K : ℝ) + 1)) - 2 * α -
        (α + ((K : ℝ) + 1) * ((q0 - c) - t * (K : ℝ) / ((K : ℝ) + 1)) - fL * (α - 1 / 2)) /
          (1 + ((K : ℝ) + 1) - fL)) / ((K : ℝ) + 4) - t / ((K : ℝ) + 1) < q0) :
    False := by
  set δ : ℝ := q0 - c
  set W : ℝ := (K : ℝ) + 1
  set Y : ℝ := q0 - 3 / (2 * ((K : ℝ) + 3))
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hWpos : (0 : ℝ) < W := by dsimp [W]; positivity
  have hK2pos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hK3pos : (0 : ℝ) < (K : ℝ) + 3 := by positivity
  have hK4pos : (0 : ℝ) < (K : ℝ) + 4 := by positivity
  have hW_half_δ : 1 / 2 ≤ W * (1 / 2 - δ) := by linarith
  have hδ_lt_half : δ < 1 / 2 := by nlinarith only [hWpos, hW_half_δ]
  have hY_UB1a : Y < δ / ((K : ℝ) + 2) - GL / (((K : ℝ) + 2) * ((K : ℝ) + 3)) := by
    have hdiff : (GL + 3 / 2) / ((K : ℝ) + 3) + (δ - GL) / ((K : ℝ) + 2) - 3 / (2 * ((K : ℝ) + 3)) =
        δ / ((K : ℝ) + 2) - GL / (((K : ℝ) + 2) * ((K : ℝ) + 3)) := by field_simp; ring
    dsimp [Y]; linarith
  have hY_UB1a0 : Y < δ / ((K : ℝ) + 2) := by
    have : 0 ≤ GL / (((K : ℝ) + 2) * ((K : ℝ) + 3)) := by positivity
    linarith
  have hC0_K4 : 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4)) < Y := by
    have hmono : harmC (K + 4) ≤ harmC N := harmC_mono hKN
    have hstep : harmC (K + 4) - harmC (K + 1) =
        1 / (2 * ((K : ℝ) + 2)) + 1 / (2 * ((K : ℝ) + 3)) + 1 / (2 * ((K : ℝ) + 4)) := by
      rw [show K + 4 = (K + 3) + 1 by omega, harmC_succ,
          show K + 3 = (K + 2) + 1 by omega, harmC_succ,
          show K + 2 = (K + 1) + 1 by omega, harmC_succ]
      push_cast; field_simp; ring
    have hid : 1 / (2 * ((K : ℝ) + 2)) + 1 / (2 * ((K : ℝ) + 3)) + 1 / (2 * ((K : ℝ) + 4)) -
        3 / (2 * ((K : ℝ) + 3)) = 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4)) := by
      field_simp; ring
    dsimp [Y]; linarith
  have hY_pos : 0 < Y := lt_trans (by positivity) hC0_K4
  by_cases hδ_np : δ ≤ 0
  · have hY_neg : Y < 0 := lt_of_lt_of_le hY_UB1a0 (div_nonpos_of_nonpos_of_nonneg hδ_np hK2pos.le)
    linarith
  push Not at hδ_np
  have hY_ub_c0 : ∀ c0 : ℝ, 0 < c0 → c0 ^ 2 * ((K : ℝ) + 3) ≤ 3 →
      (0 < ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ ∧
        Y ≤ ((K : ℝ) + 3) * (((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ) ^ 2 / (4 * (K : ℝ))) ∨
      (Y < δ / ((K : ℝ) + 2) - 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3)) ∧
        Y < (1 - δ - 2 * c0) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3))) := by
    intro c0 hc0_pos hc0_sq
    by_cases hGL1 : GL ≤ 1
    · left
      set S : ℝ := ((K : ℝ) - 1) / (2 * ((K : ℝ) + 3)) - δ
      have h2 := hUB2a hGL1
      have hK1G_pos : 0 < (K : ℝ) + 1 - GL := by linarith
      have hq2_mul : ((K : ℝ) + 1 - GL) * q2 ≤
          ((K : ℝ) + 1 - GL) * ((GL + 3 / 2) / ((K : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_left hq2_ub hK1G_pos.le
      have hident : ((K : ℝ) + 1 - GL) * ((GL + 3 / 2) / ((K : ℝ) + 3)) - GL * (1 / 2 + δ) -
          ((K : ℝ) + 1 - GL) * (3 / (2 * ((K : ℝ) + 3))) =
          GL * (S - GL / ((K : ℝ) + 3)) := by dsimp [S]; field_simp; ring
      have hmain : ((K : ℝ) + 1 - GL) * Y ≤ GL * (S - GL / ((K : ℝ) + 3)) := by
        have : ((K : ℝ) + 1 - GL) * Y =
            ((K : ℝ) + 1 - GL) * q0 - ((K : ℝ) + 1 - GL) * (3 / (2 * ((K : ℝ) + 3))) := by
          dsimp [Y]; ring
        linarith
      have hKY : (K : ℝ) * Y ≤ GL * (S - GL / ((K : ℝ) + 3)) := by nlinarith only [hmain, hY_pos, hGL1]
      have hS_pos : 0 < S := by
        by_contra hS_np; push Not at hS_np
        have hGL_div : 0 ≤ GL / ((K : ℝ) + 3) := by positivity
        nlinarith only [hKY, hKpos, hY_pos, hGL_nn, hS_np, hGL_div]
      refine ⟨hS_pos, ?_⟩
      have hquad : GL * (S - GL / ((K : ℝ) + 3)) ≤ ((K : ℝ) + 3) * S ^ 2 / 4 := by
        rw [← sub_nonneg]
        have : ((K : ℝ) + 3) * S ^ 2 / 4 - GL * (S - GL / ((K : ℝ) + 3)) =
            (GL - ((K : ℝ) + 3) * S / 2) ^ 2 / ((K : ℝ) + 3) := by field_simp; ring
        rw [this]; positivity
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ))]; linarith
    · right
      push Not at hGL1
      have h1 : Y < δ / ((K : ℝ) + 2) - 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3)) := by
        have : 1 / (((K : ℝ) + 2) * ((K : ℝ) + 3)) ≤ GL / (((K : ℝ) + 2) * ((K : ℝ) + 3)) :=
          div_le_div_of_nonneg_right hGL1.le (by positivity)
        linarith
      have hh := hheart hGL1
      have hGL1_pos : 0 < GL + 1 := by linarith
      have hamgm : 2 * c0 ≤ 3 * (GL + 1) / ((K : ℝ) + 3) + 1 / (GL + 1) := by
        have h1' : 2 * c0 ≤ c0 ^ 2 * (GL + 1) + 1 / (GL + 1) := by
          rw [← sub_nonneg]
          have : c0 ^ 2 * (GL + 1) + 1 / (GL + 1) - 2 * c0 =
              (c0 * (GL + 1) - 1) ^ 2 / (GL + 1) := by field_simp; ring
          rw [this]; positivity
        have h2' : c0 ^ 2 * (GL + 1) ≤ 3 * (GL + 1) / ((K : ℝ) + 3) := by
          rw [le_div_iff₀ hK3pos]; nlinarith only [hc0_sq, hGL1_pos]
        linarith
      have hrew : (GL + 3 / 2) / ((K : ℝ) + 3) - (δ + GL ^ 2 / (GL + 1)) / (K : ℝ) -
          3 / (2 * ((K : ℝ) + 3)) =
          (1 - δ) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3)) -
            (3 * (GL + 1) / ((K : ℝ) + 3) + 1 / (GL + 1)) / (K : ℝ) := by field_simp; ring
      have hdiv_amgm : 2 * c0 / (K : ℝ) ≤ (3 * (GL + 1) / ((K : ℝ) + 3) + 1 / (GL + 1)) / (K : ℝ) :=
        div_le_div_of_nonneg_right hamgm hKpos.le
      have h2 : Y < (1 - δ - 2 * c0) / (K : ℝ) + 3 / ((K : ℝ) * ((K : ℝ) + 3)) := by
        have : (1 - δ - 2 * c0) / (K : ℝ) = (1 - δ) / (K : ℝ) - 2 * c0 / (K : ℝ) := by ring
        dsimp [Y]; linarith
      exact ⟨h1, h2⟩
  have hC1cor : 2 ≤ K → W * δ + 1 / 2 ≤ (K : ℝ) / 4 →
      1 / (2 * ((K : ℝ) + 4)) - δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)) < Y := by
    intro hK2 hWδ
    by_cases hdp : δ - s * (K : ℝ) / W ≤ 0
    · set t : ℝ := δ * W / (K : ℝ)
      have ht0 : 0 ≤ t := by positivity
      have hts : t ≤ s := by
        dsimp [t]; rw [div_le_iff₀ hKpos]
        have := (le_div_iff₀ hWpos).mp (by linarith : δ ≤ s * (K : ℝ) / W)
        nlinarith only [this, hWpos]
      have hdt0 : δ - t * (K : ℝ) / W ≤ 0 := by
        have : t * (K : ℝ) / W = δ := by dsimp [t]; field_simp
        linarith
      have hc1 := hC1 t ht0 hts hdt0
      have htW : t / W = δ / (K : ℝ) := by dsimp [t]; field_simp
      have hsub_pos : 0 < 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)) := by positivity
      dsimp [Y]; linarith
    · push Not at hdp
      set dp : ℝ := δ - s * (K : ℝ) / W
      have hWdp : W * dp + 1 / 2 ≤ (K : ℝ) / 4 := by
        have : 0 ≤ s * (K : ℝ) / W := by positivity
        nlinarith only [hWδ, hWpos, this]
      have hcor := hCcor hK2 hdp.le hWdp
      have hsW : s / W = (δ - dp) / (K : ℝ) := by dsimp [dp]; field_simp; ring
      have hK2r : (2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK2
      have hident : (3 / 2 + dp - (dp + 1 / 2) / (K : ℝ)) / ((K : ℝ) + 3) - s / W -
          3 / (2 * ((K : ℝ) + 3)) =
          dp * (1 / (K : ℝ) + ((K : ℝ) - 1) / ((K : ℝ) * ((K : ℝ) + 3))) -
            δ / (K : ℝ) - 1 / (2 * (K : ℝ) * ((K : ℝ) + 3)) := by rw [hsW]; field_simp; ring
      have hdp_term : 0 ≤ dp * (1 / (K : ℝ) + ((K : ℝ) - 1) / ((K : ℝ) * ((K : ℝ) + 3))) :=
        mul_nonneg hdp.le (add_nonneg (by positivity) (div_nonneg (by linarith) (by positivity)))
      dsimp [Y]; linarith
  have hC2_wrap : ∀ (t fL : ℝ), 0 ≤ t → t ≤ s → 0 < fL → 2 * fL < W →
      0 < δ - t * (K : ℝ) / W → δ - t * (K : ℝ) / W < 1 / 2 →
      fL ≤ W * (1 / 2 - (δ - t * (K : ℝ) / W)) →
      let d := δ - t * (K : ℝ) / W
      let dp := fL * (W - 2 * fL) / (2 * W * (1 + fL))
      (dp ≤ d → (1 + 1 / (2 * (1 + fL)) + 3 * dp) / ((K : ℝ) + 4) - t / W -
        3 / (2 * ((K : ℝ) + 3)) < Y) ∧
      (d ≤ dp → (3 / 2 + 3 * d - (W * d + fL / 2) / (1 + W - fL)) / ((K : ℝ) + 4) - t / W -
        3 / (2 * ((K : ℝ) + 3)) < Y) := by
    intro t fL ht0 hts hfL_pos hfL_hi hd_pos hd_lt hfL_cap d dp
    have h1fL : 0 < 1 + fL := by linarith
    have h1WfL : 0 < 1 + W - fL := by linarith
    constructor
    · intro hle
      set α := d - dp
      have hα_nn : 0 ≤ α := by linarith
      have hdp_pos : 0 < dp := by dsimp [dp]; exact div_pos (by nlinarith only [hfL_pos, hfL_hi]) (by positivity)
      have hα_le : α ≤ d := by linarith
      have hpR : fL * (1 - α) ≤ W * (1 / 2 - d) := by nlinarith only [hfL_pos, hα_nn, hfL_cap]
      have hqRL : 2 * W * (1 + fL) * (d - α) ≤ fL * (W - 2 * fL) := by
        have : d - α = dp := by dsimp [α]; ring
        rw [this]; dsimp [dp]; field_simp; exact le_rfl
      have hc2 := hC2 t fL α ht0 hts hd_pos hd_lt hfL_pos hfL_hi hα_nn hα_le hpR hqRL
      have hqR_eq : (α + W * d - fL * (α - 1 / 2)) / (1 + W - fL) = α + 1 / 2 - 1 / (2 * (1 + fL)) := by
        have hdp_eq : 2 * W * (1 + fL) * dp = fL * (W - 2 * fL) := by dsimp [dp]; field_simp
        have hα_eq : α = d - dp := rfl
        rw [hα_eq]; field_simp; nlinarith only [hdp_eq]
      rw [hqR_eq] at hc2
      have hnum : 3 / 2 + 3 * d - 2 * α - (α + 1 / 2 - 1 / (2 * (1 + fL))) =
          1 + 1 / (2 * (1 + fL)) + 3 * dp := by dsimp [α]; ring
      rw [hnum] at hc2; dsimp [Y]; linarith
    · intro hle
      have hpR : fL * (1 - 0) ≤ W * (1 / 2 - d) := by linarith
      have hqRL : 2 * W * (1 + fL) * (d - 0) ≤ fL * (W - 2 * fL) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * W * (1 + fL))).mp hle
        linarith
      have hc2 := hC2 t fL 0 ht0 hts hd_pos hd_lt hfL_pos hfL_hi le_rfl hd_pos.le hpR hqRL
      have hrew : (0 + W * d - fL * (0 - 1 / 2)) = W * d + fL / 2 := by ring
      have hrew2 : 3 / 2 + 3 * d - 2 * 0 = 3 / 2 + 3 * d := by ring
      rw [hrew, hrew2] at hc2; dsimp [Y]; linarith
  have hC2_t0 : ∀ fL : ℝ, 0 < fL → 2 * fL < W → fL ≤ W * (1 / 2 - δ) →
      let dp := fL * (W - 2 * fL) / (2 * W * (1 + fL))
      (dp ≤ δ → (1 + 1 / (2 * (1 + fL)) + 3 * dp) / ((K : ℝ) + 4) - 3 / (2 * ((K : ℝ) + 3)) < Y) ∧
      (δ ≤ dp → (3 / 2 + 3 * δ - (W * δ + fL / 2) / (1 + W - fL)) / ((K : ℝ) + 4) -
        3 / (2 * ((K : ℝ) + 3)) < Y) := by
    intro fL hfLp hfLhi hfLcap
    have h := hC2_wrap 0 fL le_rfl hs0 hfLp hfLhi (by simpa using hδ_np)
      (by simpa using hδ_lt_half) (by simpa using hfLcap)
    simpa using h
  -- Dispatch across `K ≤ 4`, `K = 5`, `6..15`, `16..24`, `25..89`, `90 ≤ K`
  by_cases hK4 : K ≤ 4
  · have h10 : harmC 10 - harmC (K + 1) < q0 :=
      lt_of_le_of_lt (sub_le_sub_right (harmC_mono hN10) _) hC0
    have hq0_ub : q0 < 3 / (2 * ((K : ℝ) + 3)) + δ / ((K : ℝ) + 2) := by dsimp [Y] at hY_UB1a0; linarith
    rcases (by omega : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4) with rfl | rfl | rfl | rfl <;>
    · simp only [harmC, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat,
        Nat.cast_one] at h10 hq0_ub hW_half_δ
      dsimp [W] at hW_half_δ; norm_num at h10 hq0_ub hW_half_δ; linarith
  by_cases hK5 : K = 5
  · subst hK5
    have h10 : harmC 10 - harmC 6 < q0 :=
      lt_of_le_of_lt (sub_le_sub_right (harmC_mono hN10) _) hC0
    have hY_big : (1 / 20 : ℝ) < Y := by
      simp only [harmC, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat] at h10
      dsimp [Y]; norm_num at h10 ⊢; linarith
    rcases hY_ub_c0 (3 / 5) (by norm_num) (by norm_num) with ⟨hS_pos, hY_le⟩ | ⟨_, hY_lt⟩
    · norm_num at hS_pos hY_le; nlinarith only [hY_big, hY_le, hS_pos, hδ_np]
    · norm_num at hY_lt; linarith
  by_cases hK15 : K ≤ 15
  · exact alg_contra_6_15 K (by omega) hK15 δ Y hδ_np hY_UB1a0 hC0_K4 hY_ub_c0
      (hC1cor (by omega)) hC2_t0
  -- Now `16 ≤ K`: build `hhi15` once via `alg_c2_hi15` for `16..24`, `25..89`, and `90 ≤ K`!
  have hK16 : 16 ≤ K := by omega
  have hhi15 : (2 / 5 : ℝ) < δ →
      (21 / 10 - 27 / (10 * ((K : ℝ) + 1))) / ((K : ℝ) + 4) -
        5 / (2 * (K : ℝ) * ((K : ℝ) + 1)) - 3 / (2 * ((K : ℝ) + 3)) < Y :=
    alg_c2_hi15 K hK16 δ s Y hs0 hδ_lt_half hδ_s hC2_wrap
  by_cases hK24 : K ≤ 24
  · exact alg_contra_16_24 K hK16 hK24 δ Y hY_UB1a0
      (hY_ub_c0 (1 / 3) (by norm_num) (by have : (K : ℝ) ≤ 24 := Nat.cast_le.mpr hK24; linarith))
      (hC1cor (by omega)) hC2_t0 hhi15
  by_cases hK89 : K ≤ 89
  · exact alg_contra_25_89 K (by omega) hK89 δ Y hY_UB1a0 hY_ub_c0 (hC1cor (by omega)) hC2_t0 hhi15
  · exact alg_contra_ge90 K (by omega) δ Y hδ_lt_half hY_UB1a0 (hC1cor (by omega)) hC2_t0 hhi15

/-! ### Section 5C: Row-three pressure width (`clause6_row3_width`, assuming `10 ≤ N`, `3 ≤ s.layer i`) -/

/-- If `3 ≤ s.layer i`, then layer 3 is nonempty (by descending support edges from `i`). -/
private lemma exists_layer3_of_ge3 {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ}
    {w : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    {i : Fin N} (h3i : 3 ≤ s.layer i) :
    ∃ u : Fin N, s.layer u = 3 := by
  have hpop : ∀ d : ℕ, d ≤ s.layer i - 3 → ∃ u : Fin N, s.layer u = s.layer i - d := by
    intro d
    induction d with
    | zero => intro _; exact ⟨i, by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨u, hlu⟩ := ih (by omega)
      have hsum_pos : 0 < ∑ k, f u k := by rw [wt u (by omega)]; exact w_pos nn hw u
      obtain ⟨k, _, hfk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
      have hlk := (edge u k hfk).1
      exact ⟨k, by omega⟩
  obtain ⟨u, hlu⟩ := hpop (s.layer i - 3) le_rfl
  exact ⟨u, by omega⟩

/-- Three distinct blocks in the same layer cannot all lie in a half-open interval `[a, a + 2)`. -/
private lemma card_le_two_same_layer_Ico {N : ℕ} {s : Stack N} (valid : IsValidPlacement s)
    (R : Finset (Fin N)) (l : ℕ) (hRl : ∀ j ∈ R, s.layer j = l)
    (a : ℝ) (hRa : ∀ j ∈ R, a ≤ s.x j ∧ s.x j < a + 2) : R.card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, v, hv, z, hz, huv, huz, hvz⟩ := Finset.two_lt_card.mp hgt
  have h1 : 1 ≤ |s.x u - s.x v| := valid.2 u v huv (by rw [hRl u hu, hRl v hv])
  have h2 : 1 ≤ |s.x u - s.x z| := valid.2 u z huz (by rw [hRl u hu, hRl z hz])
  have h3 : 1 ≤ |s.x v - s.x z| := valid.2 v z hvz (by rw [hRl v hv, hRl z hz])
  have hu' := hRa u hu; have hv' := hRa v hv; have hz' := hRa z hz
  rcases le_abs.mp h1 with h1a | h1b <;>
  rcases le_abs.mp h2 with h2a | h2b <;>
  rcases le_abs.mp h3 with h3a | h3b <;> linarith

/-- Two distinct blocks in the same layer cannot both lie in `(-1/2, 1/2)`. -/
private lemma card_le_one_same_layer_Ioo {N : ℕ} {s : Stack N} (valid : IsValidPlacement s)
    (R : Finset (Fin N)) (l : ℕ) (hRl : ∀ j ∈ R, s.layer j = l)
    (hRa : ∀ j ∈ R, -1 / 2 < s.x j ∧ s.x j < 1 / 2) : R.card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  have h1 : 1 ≤ |s.x u - s.x v| := valid.2 u v huv (by rw [hRl u hu, hRl v hv])
  have hu' := hRa u hu; have hv' := hRa v hv
  rcases le_abs.mp h1 with h1a | h1b <;> linarith

/-- Helper extracting the `R.card = 2`, `C3'`-fails algebraic reduction out of `clause6_row3_width`
to keep kernel heartbeat usage well below 200k. -/
private lemma clause6_R2_alg {N : ℕ} (hN : 0 < N) {s : Stack N} {i uMin : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t)
    (hN10 : 10 ≤ N) (h3i : 3 ≤ s.layer i)
    (K : ℕ) (hKeq : (univ.filter fun j : Fin N => 3 ≤ s.layer j).card = K)
    (hK1 : 1 ≤ K) (hKN4 : K + 4 ≤ N)
    (huMin3 : s.layer uMin = 3)
    (M3 m3 sgap c Sm q0 δ q2 x2 GL : ℝ)
    (hsgap_def : sgap = 1 - (M3 - m3)) (hc_def : c = M3 - 1 / 2)
    (hSm_def : Sm = ∑ u ∈ univ.filter fun j : Fin N => s.layer j = 3, w u * q u)
    (hq0_def : q0 = (c + Sm) / ((K : ℝ) + 1)) (hδ_def : δ = q0 - c)
    (hsgap0 : 0 ≤ sgap) (hsgap1 : sgap ≤ 1)
    (hm3_def : m3 = q uMin)
    (hct_mem : ∀ t : ℝ, 0 ≤ t → t ≤ sgap →
      ∀ u, s.layer u = 3 → q u ∈ Set.Icc (c + t - 1 / 2) (c + t + 1 / 2))
    (hSm_eq : c + Sm = ((K : ℝ) + 1) * q0)
    (hδ_s : 3 / 2 - sgap ≤ ((K : ℝ) + 1) * (1 / 2 - δ))
    (hC0 : harmC N - harmC (K + 1) < q0)
    (hc_le_x2 : c ≤ x2)
    (hGL_nn : 0 ≤ GL) (hGL_le : GL ≤ (K : ℝ))
    (hq2_ub : q2 ≤ (GL + 3 / 2) / ((K : ℝ) + 3))
    (h2x2_Sm : 2 * x2 + Sm < ((K : ℝ) + 2) * q2 - GL)
    (hE1_x2 : (1 - GL) * x2 + Sm + GL / 2 ≤ ((K : ℝ) + 1 - GL) * q2) :
    False := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hWpos : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have h1GL_pos : 0 < 1 + GL := by linarith
  have hSm_δ : Sm = (K : ℝ) * q0 + δ := by linarith [hSm_eq, hδ_def]
  have hUB1a : q0 < q2 + (δ - GL) / ((K : ℝ) + 2) := by
    have hK2pos : (0 : ℝ) < (K : ℝ) + 2 := by linarith
    have hmul : ((K : ℝ) + 2) * q0 < ((K : ℝ) + 2) * q2 + (δ - GL) := by
      linarith [h2x2_Sm, hc_le_x2, hSm_δ, hδ_def]
    have hdiv : ((K : ℝ) + 2) * q0 < ((K : ℝ) + 2) * (q2 + (δ - GL) / ((K : ℝ) + 2)) := by
      have hrew : ((K : ℝ) + 2) * (q2 + (δ - GL) / ((K : ℝ) + 2)) =
          ((K : ℝ) + 2) * q2 + (δ - GL) := by field_simp
      linarith
    exact lt_of_mul_lt_mul_left hdiv hK2pos.le
  have hUB2a : GL ≤ 1 → ((K : ℝ) + 1 - GL) * q0 ≤
      ((K : ℝ) + 1 - GL) * q2 - GL * (1 / 2 + δ) := by
    intro hGL1
    have h1 : (1 - GL) * (q0 - δ) ≤ (1 - GL) * x2 := by nlinarith only [hGL1, hc_le_x2, hδ_def]
    linarith [h1, hE1_x2, hSm_δ]
  have hheart : 1 < GL → q0 < q2 - (δ + GL ^ 2 / (GL + 1)) / (K : ℝ) := by
    intro hGL1
    have hGL1_pos' : 0 < GL + 1 := by linarith
    have hmul_a : (GL - 1) * (2 * x2 + Sm) < (GL - 1) * (((K : ℝ) + 2) * q2 - GL) :=
      mul_lt_mul_of_pos_left h2x2_Sm (by linarith)
    have hcomb : (GL + 1) * Sm < (K : ℝ) * (GL + 1) * q2 - GL ^ 2 := by linarith [hmul_a, hE1_x2]
    have hdiv1 : Sm < (K : ℝ) * q2 - GL ^ 2 / (GL + 1) := by
      have hmul : (GL + 1) * Sm < (GL + 1) * ((K : ℝ) * q2 - GL ^ 2 / (GL + 1)) := by
        have hrew : (GL + 1) * ((K : ℝ) * q2 - GL ^ 2 / (GL + 1)) =
            (K : ℝ) * (GL + 1) * q2 - GL ^ 2 := by
          rw [mul_sub, mul_div_cancel₀ _ hGL1_pos'.ne']; ring
        linarith
      exact lt_of_mul_lt_mul_left hmul hGL1_pos'.le
    have hdiv2 : (K : ℝ) * q0 < (K : ℝ) * (q2 - (δ + GL ^ 2 / (GL + 1)) / (K : ℝ)) := by
      have hrew : (K : ℝ) * (q2 - (δ + GL ^ 2 / (GL + 1)) / (K : ℝ)) =
          (K : ℝ) * q2 - δ - GL ^ 2 / (GL + 1) := by
        rw [mul_sub, mul_div_cancel₀ _ hKpos.ne']; ring
      linarith [hdiv1, hSm_δ, hrew]
    exact lt_of_mul_lt_mul_left hdiv2 hKpos.le
  have hqt_fn : ∀ t : ℝ, (c + t + Sm) / ((K : ℝ) + 1) = q0 + t / ((K : ℝ) + 1) := fun t => by
    rw [hq0_def]; ring
  have hdt_fn : ∀ t : ℝ, (q0 + t / ((K : ℝ) + 1)) - (c + t) =
      (q0 - c) - t * (K : ℝ) / ((K : ℝ) + 1) := fun t => by field_simp; ring
  have hδ_eq : q0 - c = δ := hδ_def.symm
  refine clause6_alg_contradiction K N hK1 hN10 hKN4 q0 c q2 GL sgap
    hGL_nn hGL_le hsgap0 hsgap1 (by rw [hδ_eq]; exact hδ_s) hq2_ub
    (by rw [hδ_eq]; exact hUB1a) (fun h => by rw [hδ_eq]; exact hUB2a h)
    (fun h => by rw [hδ_eq]; exact hheart h) hC0 ?_ ?_ ?_
  · intro t ht0 hts hdt
    have hqt := hqt_fn t
    have hdt' : (c + t + Sm) / ((K : ℝ) + 1) ≤ c + t := by linarith [hqt, hdt_fn t, hdt]
    have h := C1_bound hN valid nn edge hw hq wt mom hno h3i (by rw [hKeq]; exact hKN4)
      (c + t) (hct_mem t ht0 hts) (by rw [hKeq, ← hSm_def]; exact hdt')
    dsimp only at h; rw [hKeq, ← hSm_def, hqt] at h; linarith
  · intro hK2 hdp0 hdp_ub
    have hqc := hqt_fn sgap
    have hdp_eq : (c + sgap + Sm) / ((K : ℝ) + 1) - (c + sgap) =
        (q0 - c) - sgap * (K : ℝ) / ((K : ℝ) + 1) := by rw [hqc]; exact hdt_fn sgap
    have huMin_q' : q uMin = (c + sgap) - 1 / 2 := by linarith [hsgap_def, hc_def, hm3_def]
    have h := C_corner_bound hN valid nn edge hw hq wt mom hno h3i (by rw [hKeq]; exact hK2)
      (by rw [hKeq]; exact hKN4) (c + sgap) uMin huMin3 huMin_q' (hct_mem sgap hsgap0 le_rfl)
      (by rw [hKeq, ← hSm_def, hdp_eq]; exact hdp0)
      (by rw [hKeq, ← hSm_def, hdp_eq]; exact hdp_ub)
    dsimp only at h; rw [hKeq, ← hSm_def, hdp_eq, hqc] at h; linarith
  · intro t fL α ht0 hts hd0 hd5 hfLp hfLhi hα0 hαd hpR hqRL
    have hqt := hqt_fn t
    have hdt_eq := hdt_fn t
    have hop := open_U3_single valid nn edge hw hq wt mom h3i (c + t) (hct_mem t ht0 hts)
    dsimp only at hop
    have hop' : Open (K + 1) 1 (s.x i) (fun _ => c + t) (fun _ => (K : ℝ) + 1)
        (fun _ => ((K : ℝ) + 1) * (q0 + t / ((K : ℝ) + 1))) := by
      rw [hKeq, ← hSm_def] at hop
      convert hop using 1
      ext _; rw [← hqt, mul_div_cancel₀ _ hWpos.ne']
    have h := C2_bound hN hK1 hKN4 hop' hno (by rw [hdt_eq]; exact hd0)
      (by rw [hdt_eq]; exact hd5) hfLp hfLhi hα0 (by rw [hdt_eq]; exact hαd)
      (by rw [hdt_eq]; exact hpR) (by rw [hdt_eq]; exact hqRL)
    dsimp only at h; rw [hdt_eq] at h; linarith

/-- Clause 6: assuming `10 ≤ N`, `3 ≤ s.layer i`, `2 ≤ B`, `B ≤ |L2|`, and `hno`,
there exist `u, v` in layer 3 with `q v + 1 < q u`. -/
private lemma clause6_row3_width {N : ℕ} (hN : 0 < N) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t)
    (hN10 : 10 ≤ N) (h3i : 3 ≤ s.layer i)
    (hB2 : 2 ≤ (univ.filter fun k : Fin N => s.layer k = 1).card)
    (hL2B : (univ.filter fun k : Fin N => s.layer k = 1).card ≤
      (univ.filter fun k : Fin N => s.layer k = 2).card) :
    ∃ u v : Fin N, s.layer u = 3 ∧ s.layer v = 3 ∧ q v + 1 < q u := by
  by_contra hwidth
  push Not at hwidth
  set L1 := univ.filter fun j : Fin N => s.layer j = 1
  set L2 := univ.filter fun j : Fin N => s.layer j = 2
  set L3 := univ.filter fun j : Fin N => s.layer j = 3
  set U3 := univ.filter fun j : Fin N => 3 ≤ s.layer j
  set K := U3.card
  -- `1 ≤ K` and `K + 4 ≤ N`
  have hK1 : 1 ≤ K := Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h3i⟩⟩
  have hKN4 : K + 4 ≤ N := by
    have hd12 : Disjoint L1 L2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd12_3 : Disjoint (L1 ∪ L2) U3 := Finset.disjoint_left.mpr fun j hj12 hj3 => by
      simp only [L1, L2, U3, mem_union, mem_filter, mem_univ, true_and] at hj12 hj3
      omega
    have hcard_le : (L1 ∪ L2 ∪ U3).card ≤ N := by
      simpa using Finset.card_le_univ (L1 ∪ L2 ∪ U3)
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12] at hcard_le
    omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hWpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hsumw : ∑ u ∈ L3, w u = (K : ℝ) := sum_layer_w valid edge hw wt 3 (by omega)
  -- Layer 3 is nonempty; pick `uMax`, `uMin` maximizing / minimizing `q` on `L3`
  obtain ⟨u0, hu03⟩ := exists_layer3_of_ge3 nn edge hw wt h3i
  have hL3ne : L3.Nonempty := ⟨u0, mem_filter.mpr ⟨mem_univ u0, hu03⟩⟩
  obtain ⟨uMax, huMax_mem, huMax_ge⟩ := Finset.exists_max_image L3 q hL3ne
  obtain ⟨uMin, huMin_mem, huMin_le⟩ := Finset.exists_min_image L3 q hL3ne
  have huMax3 : s.layer uMax = 3 := (mem_filter.mp huMax_mem).2
  have huMin3 : s.layer uMin = 3 := (mem_filter.mp huMin_mem).2
  set M3 : ℝ := q uMax
  set m3 : ℝ := q uMin
  set sgap : ℝ := 1 - (M3 - m3)
  set c : ℝ := M3 - 1 / 2
  set Sm : ℝ := ∑ u ∈ L3, w u * q u
  set q0 : ℝ := (c + Sm) / ((K : ℝ) + 1)
  set δ : ℝ := q0 - c
  have hsgap0 : 0 ≤ sgap := by
    have := hwidth uMax uMin huMax3 huMin3; dsimp [sgap, M3, m3]; linarith
  have hsgap1 : sgap ≤ 1 := by
    have := huMax_ge uMin huMin_mem; dsimp [sgap, M3, m3]; linarith
  have hct_mem : ∀ t : ℝ, 0 ≤ t → t ≤ sgap →
      ∀ u, s.layer u = 3 → q u ∈ Set.Icc (c + t - 1 / 2) (c + t + 1 / 2) := by
    intro t ht0 hts u hu3
    have hu_mem : u ∈ L3 := mem_filter.mpr ⟨mem_univ u, hu3⟩
    have hlo := huMin_le u hu_mem
    have hhi := huMax_ge u hu_mem
    constructor <;> dsimp [c, sgap, M3, m3] at * <;> linarith
  have hSm_eq : c + Sm = ((K : ℝ) + 1) * q0 := by dsimp [q0]; field_simp
  -- Key slack inequality `3/2 - sgap ≤ (K + 1) * (1/2 - δ)`
  have hδ_s : 3 / 2 - sgap ≤ ((K : ℝ) + 1) * (1 / 2 - δ) := by
    have hsplit : Sm = w uMin * m3 + ∑ u ∈ L3.erase uMin, w u * q u := by
      dsimp [Sm]; rw [← Finset.add_sum_erase _ _ huMin_mem]
    have hrest : ∑ u ∈ L3.erase uMin, w u * q u ≤ (∑ u ∈ L3.erase uMin, w u) * M3 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_left (huMax_ge u (Finset.mem_of_mem_erase hu)) (w_pos nn hw u).le
    have hsum_er : ∑ u ∈ L3.erase uMin, w u = (K : ℝ) - w uMin := by
      have := Finset.add_sum_erase L3 w huMin_mem; linarith [hsumw]
    have hwMin : 1 ≤ w uMin := w_ge_one nn hw uMin
    have hSm_ub : Sm ≤ (K : ℝ) * (c + 1 / 2) - (1 - sgap) := by
      rw [hsum_er] at hrest
      have h1 : w uMin * m3 + ((K : ℝ) - w uMin) * M3 = (K : ℝ) * M3 - w uMin * (1 - sgap) := by
        dsimp [sgap]; ring
      have h2 : 1 - sgap ≤ w uMin * (1 - sgap) := by nlinarith only [hwMin, hsgap1]
      have hM3c : M3 = c + 1 / 2 := by dsimp [c]; ring
      rw [hM3c] at h1 hrest
      linarith only [hsplit, hrest, h1, h2]
    have hq0_eq : q0 = c + δ := by dsimp [δ]; ring
    rw [hq0_eq] at hSm_eq
    linarith only [hSm_ub, hSm_eq]
  -- `C0` lower bound: `harmC N - harmC (K + 1) < q0` and in particular `0 < q0`
  have hC0 : harmC N - harmC (K + 1) < q0 :=
    C0_bound hN valid nn edge hw hq wt mom hno h3i (by change K + 1 ≤ N; omega) c
      (by simpa using hct_mem 0 le_rfl hsgap0)
  have hq0_pos : 0 < q0 := by
    have hlt : harmC (K + 1) < harmC N := by
      have h1 : harmC (K + 1) < harmC (K + 2) := by
        rw [harmC_succ (K + 1)]
        have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) / (((K + 1 : ℕ) : ℝ) + 1) :=
          div_pos (by norm_num) (by push_cast; linarith [hKpos])
        linarith only [hpos1]
      exact lt_of_lt_of_le h1 (harmC_mono (by omega))
    linarith only [hC0, hlt]
  have hcSm_pos : 0 < c + Sm := by nlinarith only [hWpos, hq0_pos, hSm_eq]
  -- Useful identity: `Sm = ∑ j ∈ L2, ∑ u ∈ L3, f u j * p u j`
  have hSm_L2 : Sm = ∑ j ∈ L2, ∑ u ∈ L3, f u j * p u j := by
    dsimp only [Sm]
    have h1 : ∑ u ∈ L3, w u * q u = ∑ u ∈ L3, ∑ j ∈ L2, f u j * p u j := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu3 : s.layer u = 3 := (mem_filter.mp hu).2
      rw [← mom u (by omega)]
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro j _ hj
      simp only [mem_filter, mem_univ, true_and] at hj
      by_contra hne
      have hf : f u j ≠ 0 := fun h0 => hne (by simp [h0])
      have := (edge u j hf).1; omega
    rw [h1, Finset.sum_comm]
  -- Useful identity for any `j ∈ L2`: `w j * q j = s.x j + ∑ u ∈ L3, f u j * p u j`
  have hMj_eq : ∀ j, s.layer j = 2 → w j * q j = s.x j + ∑ u ∈ L3, f u j * p u j := by
    intro j hj2
    rw [hq j]; congr 1
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro u _ hu
    simp only [mem_filter, mem_univ, true_and] at hu
    by_contra hne
    have hf : f u j ≠ 0 := fun h0 => hne (by simp [h0])
    have := (edge u j hf).1; omega
  -- Helper: if every `j ∈ L2` has `s.x j ≤ X`, then every `u ∈ L3` has `q u ≤ X + 1/2` (hence `c ≤ X`)
  have hc_le_of_L2 : ∀ X : ℝ, (∀ j, s.layer j = 2 → s.x j ≤ X) → c ≤ X := by
    intro X hX
    have huMax_ub : q uMax ≤ X + 1 / 2 := by
      have hm := mom uMax (by omega)
      have hle : w uMax * q uMax ≤ w uMax * (X + 1 / 2) := by
        rw [← hm, ← wt uMax (by omega), Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hfj : f uMax j = 0
        · simp [hfj]
        · have hj2 : s.layer j = 2 := by have := (edge uMax j hfj).1; omega
          have hp := (edge uMax j hfj).2.2.2
          exact mul_le_mul_of_nonneg_left (by linarith [hX j hj2]) (nn uMax j)
      exact le_of_mul_le_mul_left hle (w_pos nn hw uMax)
    dsimp [c, M3]; linarith
  -- Also `M3 > 0`, because if `M3 ≤ 0` then `c ≤ -1/2` and `Sm ≤ 0` contradicting `c + Sm > 0`
  have hM3_pos : 0 < M3 := by
    by_contra hle; push Not at hle
    have hSm_np : Sm ≤ 0 := Finset.sum_nonpos fun u hu =>
      mul_nonpos_of_nonneg_of_nonpos (w_pos nn hw u).le (le_trans (huMax_ge u hu) hle)
    dsimp [c] at hcSm_pos; linarith
  -- Pick rightmost base `bB ∈ L1` (`x0 = s.x bB < 1/2`)
  have hL1ne : L1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨bB, hbB_mem, hbB_max⟩ := Finset.exists_max_image L1 s.x hL1ne
  have hbB1 : s.layer bB = 1 := (mem_filter.mp hbB_mem).2
  set x0 : ℝ := s.x bB
  have hx0_lt : x0 < 1 / 2 := x_lt_half_of_layer1 nn edge hw hq floor hbB1
  -- Every `j ∈ L2` has `q j ≤ x0 + 1/2` and `s.x j < x0 + 1`
  have hqL2_ub : ∀ j, s.layer j = 2 → q j ≤ x0 + 1 / 2 := by
    intro j hj2
    have hle : w j * q j ≤ w j * (x0 + 1 / 2) := by
      rw [← mom j (by omega), ← wt j (by omega), Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hfb : f j b = 0
      · simp [hfb]
      · have hb1 : s.layer b = 1 := by have := (edge j b hfb).1; omega
        have hxb : s.x b ≤ x0 := hbB_max b (mem_filter.mpr ⟨mem_univ b, hb1⟩)
        exact mul_le_mul_of_nonneg_left (by linarith [(edge j b hfb).2.2.2]) (nn j b)
    exact le_of_mul_le_mul_left hle (w_pos nn hw j)
  have hxL2_lt : ∀ j, s.layer j = 2 → s.x j < x0 + 1 := by
    intro j hj2
    have h1 := w_mul_q_sub_left_ge_half nn edge hw hq j
    have h2 := hqL2_ub j hj2
    have hwj := w_pos nn hw j
    nlinarith only [h1, h2, hwj]
  -- Helper: any `j ∈ L2` with `s.x j ≤ -1/2` has `∑ u ∈ L3, f u j * p u j ≤ 0`
  have hM_nonpos : ∀ j, s.x j ≤ -1 / 2 → ∑ u ∈ L3, f u j * p u j ≤ 0 := by
    intro j hxj
    refine Finset.sum_nonpos fun u _ => ?_
    by_cases hf : f u j = 0
    · simp [hf]
    · exact mul_nonpos_of_nonneg_of_nonpos (nn u j) (by linarith [(edge u j hf).2.2.2])
  -- Helper: for any `j ∈ L2`, `w j * q j ≤ f j bB * p j bB` (since all other bases have `x_b ≤ x0 - 1`, so `p ≤ x0 - 1/2 < 0`)
  have hqj_le_bB : ∀ j, s.layer j = 2 → w j * q j ≤ f j bB * p j bB := by
    intro j hj2
    rw [← mom j (by omega), ← Finset.add_sum_erase _ _ (mem_univ bB)]
    have hrest : ∑ b ∈ univ.erase bB, f j b * p j b ≤ 0 := by
      refine Finset.sum_nonpos fun b hb => ?_
      by_cases hfb : f j b = 0
      · simp [hfb]
      · have hbne : b ≠ bB := (mem_erase.mp hb).1
        have hb1 : s.layer b = 1 := by have := (edge j b hfb).1; omega
        have hxb_le : s.x b ≤ x0 := hbB_max b (mem_filter.mpr ⟨mem_univ b, hb1⟩)
        have hsp : 1 ≤ |x0 - s.x b| := valid.2 bB b hbne.symm (by rw [hbB1, hb1])
        have hxb_lt : s.x b ≤ x0 - 1 := by rw [abs_of_nonneg (by linarith)] at hsp; linarith
        exact mul_nonpos_of_nonneg_of_nonpos (nn j b) (by linarith [(edge j b hfb).2.2.2])
    linarith
  -- =========================================================================
  -- Case 1: `x0 ≤ -1/2` (5-line contradiction)
  -- =========================================================================
  by_cases hx0_le : x0 ≤ -1 / 2
  · set R0 := L2.filter fun j : Fin N => -1 / 2 < s.x j
    have hR0_card : R0.card ≤ 1 :=
      card_le_one_same_layer_Ioo valid R0 2 (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).2)
        (fun j hj => ⟨(mem_filter.mp hj).2, by linarith [hxL2_lt j (mem_filter.mp (mem_filter.mp hj).1).2]⟩)
    by_cases hR0e : R0 = ∅
    · have hall : ∀ j, s.layer j = 2 → s.x j ≤ -1 / 2 := by
        intro j hj2; by_contra hgt; push Not at hgt
        have : j ∈ R0 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ j, hj2⟩, hgt⟩
        simp [hR0e] at this
      have hc_le : c ≤ -1 / 2 := hc_le_of_L2 (-1 / 2) hall
      dsimp [c] at hc_le; linarith
    · have hR0_pos : 0 < R0.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR0e)
      obtain ⟨j1, hj1_eq⟩ := Finset.card_eq_one.mp (show R0.card = 1 by omega)
      have hj1_mem : j1 ∈ R0 := by rw [hj1_eq]; simp
      have hj1L2 : j1 ∈ L2 := (mem_filter.mp hj1_mem).1
      have hj1_2 : s.layer j1 = 2 := (mem_filter.mp hj1L2).2
      have hxj1_gt : -1 / 2 < s.x j1 := (mem_filter.mp hj1_mem).2
      have hoth : ∀ j, s.layer j = 2 → j ≠ j1 → s.x j ≤ -1 / 2 := by
        intro j hj2 hne; by_contra hgt; push Not at hgt
        have : j ∈ R0 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ j, hj2⟩, hgt⟩
        rw [hj1_eq, mem_singleton] at this; exact hne this
      have hc_le : c ≤ s.x j1 := hc_le_of_L2 (s.x j1) fun j hj2 => by
        by_cases h : j = j1
        · rw [h]
        · linarith [hoth j hj2 h]
      have hMj1_le : ∑ u ∈ L3, f u j1 * p u j1 ≤ -s.x j1 := by
        have h1 := hMj_eq j1 hj1_2
        have h2 : w j1 * q j1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (w_pos nn hw j1).le
          (by linarith [hqL2_ub j1 hj1_2])
        linarith
      have hSm_le : Sm ≤ -s.x j1 := by
        rw [hSm_L2, ← Finset.add_sum_erase _ _ hj1L2]
        have hrest : ∑ j ∈ L2.erase j1, ∑ u ∈ L3, f u j * p u j ≤ 0 :=
          Finset.sum_nonpos fun j hj =>
            hM_nonpos j (hoth j (mem_filter.mp (mem_of_mem_erase hj)).2 (mem_erase.mp hj).1)
        linarith
      linarith
  -- =========================================================================
  -- Case 2: `-1/2 < x0 < 1/2`. Classify `R = {j ∈ L2 : f j bB ≠ 0 ∨ -1/2 < s.x j}`.
  -- =========================================================================
  push Not at hx0_le
  set R := L2.filter fun j : Fin N => f j bB ≠ 0 ∨ -1 / 2 < s.x j
  have hR_Ico : ∀ j ∈ R, x0 - 1 ≤ s.x j ∧ s.x j < x0 + 1 := by
    intro j hj
    have hj2 : s.layer j = 2 := (mem_filter.mp (mem_filter.mp hj).1).2
    refine ⟨?_, hxL2_lt j hj2⟩
    rcases (mem_filter.mp hj).2 with hfb | hxgt
    · have := (edge j bB hfb).2; linarith [this.1.2, this.2.1]
    · linarith
  have hR_card : R.card ≤ 2 :=
    card_le_two_same_layer_Ico valid R 2 (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).2)
      (x0 - 1) (fun j hj => by obtain ⟨h1, h2⟩ := hR_Ico j hj; exact ⟨h1, by linarith⟩)
  -- Helper: `bB` balance over `R`: `x0 + ∑ j ∈ R, f j bB * p j bB ≤ 0`
  have hbB_bal : x0 + ∑ j ∈ R, f j bB * p j bB ≤ 0 := by
    have hqb0 : w bB * q bB ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (w_pos nn hw bB).le (floor bB hbB1)
    have hsum : ∑ j ∈ R, f j bB * p j bB = ∑ j : Fin N, f j bB * p j bB := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hjR
      by_contra hne
      have hfb : f j bB ≠ 0 := fun h0 => hne (by simp [h0])
      have hj2 : s.layer j = 2 := by have := (edge j bB hfb).1; omega
      exact hjR (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ j, hj2⟩, Or.inl hfb⟩)
    rw [hsum]; linarith [hq bB]
  -- Case 2a: `R.card = 0`
  by_cases hR0 : R.card = 0
  · have hall : ∀ j, s.layer j = 2 → s.x j ≤ -1 / 2 := by
      intro j hj2; by_contra hgt; push Not at hgt
      have : j ∈ R := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ j, hj2⟩, Or.inr hgt⟩
      have := Finset.card_pos.mpr ⟨j, this⟩; omega
    have hc_le : c ≤ -1 / 2 := hc_le_of_L2 (-1 / 2) hall
    dsimp [c] at hc_le; linarith
  -- Case 2b: `R.card = 1` (`R = {j1}`)
  by_cases hR1 : R.card = 1
  · obtain ⟨j1, hj1_eq⟩ := Finset.card_eq_one.mp hR1
    have hj1R : j1 ∈ R := by simp [hj1_eq]
    have hj1L2 : j1 ∈ L2 := (mem_filter.mp hj1R).1
    have hj1_2 : s.layer j1 = 2 := (mem_filter.mp hj1L2).2
    have hoth : ∀ j, s.layer j = 2 → j ≠ j1 → s.x j ≤ -1 / 2 := by
      intro j hj2 hne; by_contra hgt; push Not at hgt
      have : j ∈ R := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ j, hj2⟩, Or.inr hgt⟩
      rw [hj1_eq, mem_singleton] at this; exact hne this
    have hxj1_gt : -1 / 2 < s.x j1 := by
      by_contra hle; push Not at hle
      have hc_le : c ≤ -1 / 2 := hc_le_of_L2 (-1 / 2) fun j hj2 => by
        by_cases h : j = j1
        · rw [h]; exact hle
        · exact hoth j hj2 h
      dsimp [c] at hc_le; linarith
    have hc_le : c ≤ s.x j1 := hc_le_of_L2 (s.x j1) fun j hj2 => by
      by_cases h : j = j1
      · rw [h]
      · linarith [hoth j hj2 h]
    have hbal1 : x0 + f j1 bB * p j1 bB ≤ 0 := by
      rw [hj1_eq, Finset.sum_singleton] at hbB_bal; exact hbB_bal
    have hSm_le : Sm ≤ ∑ u ∈ L3, f u j1 * p u j1 := by
      rw [hSm_L2, ← Finset.add_sum_erase _ _ hj1L2]
      have hrest : ∑ j ∈ L2.erase j1, ∑ u ∈ L3, f u j * p u j ≤ 0 :=
        Finset.sum_nonpos fun j hj =>
          hM_nonpos j (hoth j (mem_filter.mp (mem_of_mem_erase hj)).2 (mem_erase.mp hj).1)
      linarith
    have hcSm_ub : c + Sm < 1 / 2 := by
      have h1 := hMj_eq j1 hj1_2
      have h2 := hqj_le_bB j1 hj1_2
      linarith
    have hq0_ub : q0 < 1 / (2 * ((K : ℝ) + 1)) := by
      rw [lt_div_iff₀ (by linarith [hWpos] : (0 : ℝ) < 2 * ((K : ℝ) + 1))]; linarith [hSm_eq]
    -- Compare against `C0` (`K + 4 ≤ N` ⇒ `q0 > 1/(2(K+2)) + 1/(2(K+3)) + 1/(2(K+4)) > 1/(2(K+1))`)
    have hC0_3 : 1 / (2 * ((K : ℝ) + 2)) + 1 / (2 * ((K : ℝ) + 3)) + 1 / (2 * ((K : ℝ) + 4)) < q0 := by
      have hmono : harmC (K + 4) ≤ harmC N := harmC_mono hKN4
      have hstep : harmC (K + 4) - harmC (K + 1) =
          1 / (2 * ((K : ℝ) + 2)) + 1 / (2 * ((K : ℝ) + 3)) + 1 / (2 * ((K : ℝ) + 4)) := by
        rw [show K + 4 = (K + 3) + 1 by omega, harmC_succ,
            show K + 3 = (K + 2) + 1 by omega, harmC_succ,
            show K + 2 = (K + 1) + 1 by omega, harmC_succ]
        push_cast; field_simp; ring
      linarith
    have hcontra : 1 / (2 * ((K : ℝ) + 1)) <
        1 / (2 * ((K : ℝ) + 2)) + 1 / (2 * ((K : ℝ) + 3)) + 1 / (2 * ((K : ℝ) + 4)) := by
      rw [← sub_pos]
      have hden_pos : (0 : ℝ) < 2 * ((K : ℝ) + 1) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4) := by
        have h2 : (0 : ℝ) < (K : ℝ) + 2 := by linarith
        have h3 : (0 : ℝ) < (K : ℝ) + 3 := by linarith
        have h4 : (0 : ℝ) < (K : ℝ) + 4 := by linarith
        exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hWpos) h2) h3) h4
      have : 1 / (2 * ((K : ℝ) + 2)) + 1 / (2 * ((K : ℝ) + 3)) + 1 / (2 * ((K : ℝ) + 4)) -
          1 / (2 * ((K : ℝ) + 1)) =
          (2 * (K : ℝ) ^ 3 + 12 * (K : ℝ) ^ 2 + 18 * (K : ℝ) + 2) /
            (2 * ((K : ℝ) + 1) * ((K : ℝ) + 2) * ((K : ℝ) + 3) * ((K : ℝ) + 4)) := by
        field_simp; ring
      rw [this]; apply div_pos _ hden_pos
      have h1' : (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      nlinarith only [hKpos, h1']
    linarith
  -- =========================================================================
  -- Case 2c: `R.card = 2` (`R = {j1, j2}` with `s.x j1 + 1 ≤ s.x j2`)
  -- =========================================================================
  have hR2 : R.card = 2 := by omega
  obtain ⟨a, b, hab, hRab⟩ := Finset.card_eq_two.mp hR2
  -- Order `j1, j2` so `s.x j1 + 1 ≤ s.x j2`
  have haL2 : a ∈ L2 := (mem_filter.mp (by rw [hRab]; simp : a ∈ R)).1
  have hbL2 : b ∈ L2 := (mem_filter.mp (by rw [hRab]; simp : b ∈ R)).1
  have hsp_ab : 1 ≤ |s.x a - s.x b| :=
    valid.2 a b hab (by rw [(mem_filter.mp haL2).2, (mem_filter.mp hbL2).2])
  obtain ⟨j1, j2, hj12_ne, hRj12, hx12⟩ :
      ∃ j1 j2 : Fin N, j1 ≠ j2 ∧ R = {j1, j2} ∧ s.x j1 + 1 ≤ s.x j2 := by
    rcases le_abs.mp hsp_ab with h1 | h2
    · exact ⟨b, a, hab.symm, by rw [hRab, Finset.pair_comm], by linarith⟩
    · exact ⟨a, b, hab, hRab, by linarith⟩
  have hj1R : j1 ∈ R := by rw [hRj12]; simp
  have hj2R : j2 ∈ R := by rw [hRj12]; simp
  have hj1L2 : j1 ∈ L2 := (mem_filter.mp hj1R).1
  have hj2L2 : j2 ∈ L2 := (mem_filter.mp hj2R).1
  have hj1_2 : s.layer j1 = 2 := (mem_filter.mp hj1L2).2
  have hj2_2 : s.layer j2 = 2 := (mem_filter.mp hj2L2).2
  -- Every `k ∈ L2` with `k ≠ j1` and `k ≠ j2` has `s.x k ≤ -1/2` AND `s.x k ≤ s.x j1 - 1 < s.x j1`
  have hoth_le_half : ∀ k, s.layer k = 2 → k ≠ j1 → k ≠ j2 → s.x k ≤ -1 / 2 := by
    intro k hk2 hk1 hk2'; by_contra hgt; push Not at hgt
    have : k ∈ R := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ k, hk2⟩, Or.inr hgt⟩
    rw [hRj12, mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> contradiction
  have hk_le_x1 : ∀ k, s.layer k = 2 → k ≠ j2 → s.x k ≤ s.x j1 := by
    intro k hk2 hkj2
    by_cases hkj1 : k = j1
    · rw [hkj1]
    · have hxk : s.x k ≤ -1 / 2 := hoth_le_half k hk2 hkj1 hkj2
      have hxj1_lo : -3 / 2 < s.x j1 := by linarith [(hR_Ico j1 hj1R).1]
      have hsp := valid.2 k j1 hkj1 (by rw [hk2, hj1_2])
      rcases le_abs.mp hsp with h1 | h2 <;> linarith
  have hc_le_x2 : c ≤ s.x j2 := hc_le_of_L2 (s.x j2) fun k hk2 => by
    by_cases hkj2 : k = j2
    · rw [hkj2]
    · linarith [hk_le_x1 k hk2 hkj2]
  -- Define `g2, M2, GL, ML`
  set g2 : ℝ := ∑ u ∈ L3, f u j2
  set M2 : ℝ := ∑ u ∈ L3, f u j2 * p u j2
  set GL : ℝ := ∑ u ∈ L3, (w u - f u j2)
  set ML : ℝ := ∑ u ∈ L3, (w u * q u - f u j2 * p u j2)
  have hfj2_le : ∀ u, s.layer u = 3 → f u j2 ≤ w u := fun u hu3 => by
    rw [← wt u (by omega)]; exact Finset.single_le_sum (fun k _ => nn u k) (mem_univ j2)
  have hGL_nn : 0 ≤ GL := Finset.sum_nonneg fun u hu => sub_nonneg.mpr (hfj2_le u (mem_filter.mp hu).2)
  have hg2_nn : 0 ≤ g2 := Finset.sum_nonneg fun u _ => nn u j2
  have hg2_GL : g2 + GL = (K : ℝ) := by
    rw [← hsumw]; dsimp [g2, GL]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hGL_le : GL ≤ (K : ℝ) := by linarith
  have hM2_ML : M2 + ML = Sm := by
    dsimp [M2, ML, Sm]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hwj2_eq : w j2 = 1 + (K : ℝ) - GL := by
    have h1 : w j2 = 1 + g2 := by
      rw [hw j2]; congr 1
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro u _ hu; simp only [mem_filter, mem_univ, true_and] at hu
      by_contra hne; have := (edge u j2 hne).1; omega
    linarith
  have hM2_eq : s.x j2 + M2 = w j2 * q j2 := (hMj_eq j2 hj2_2).symm
  -- `w j1 ≤ 1 + GL`
  have hwj1_le : w j1 ≤ 1 + GL := by
    have h1 : w j1 = 1 + ∑ u ∈ L3, f u j1 := by
      rw [hw j1]; congr 1
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro u _ hu; simp only [mem_filter, mem_univ, true_and] at hu
      by_contra hne; have := (edge u j1 hne).1; omega
    have hle_sum : ∑ u ∈ L3, f u j1 ≤ ∑ u ∈ L3, (w u - f u j2) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hu3 : s.layer u = 3 := (mem_filter.mp hu).2
      have hsub : f u j1 + f u j2 ≤ ∑ k : Fin N, f u k := by
        rw [← Finset.sum_pair hj12_ne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => nn u k
      linarith [wt u (by omega)]
    rw [h1]; linarith
  -- `ML ≤ GL * (s.x j1 + 1/2)` (hence `ML ≤ GL * (s.x j2 - 1/2)`)
  have hML_ub1 : ML ≤ GL * (s.x j1 + 1 / 2) := by
    dsimp [ML, GL]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu3 : s.layer u = 3 := (mem_filter.mp hu).2
    have hsum_f : ∑ k ∈ univ.erase j2, f u k = w u - f u j2 := by
      have := wt u (by omega); rw [← Finset.add_sum_erase _ _ (mem_univ j2)] at this; linarith
    have hsum_m : ∑ k ∈ univ.erase j2, f u k * p u k = w u * q u - f u j2 * p u j2 := by
      have := mom u (by omega); rw [← Finset.add_sum_erase _ _ (mem_univ j2)] at this; linarith
    rw [← hsum_f, ← hsum_m, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    by_cases hfk : f u k = 0
    · simp [hfk]
    · have hk2 : s.layer k = 2 := by have := (edge u k hfk).1; omega
      have hpk : p u k ≤ s.x j1 + 1 / 2 := by
        linarith [(edge u k hfk).2.2.2, hk_le_x1 k hk2 (mem_erase.mp hk).1]
      exact mul_le_mul_of_nonneg_left hpk (nn u k)
  have hML_ub2 : ML ≤ GL * (s.x j2 - 1 / 2) := by nlinarith only [hGL_nn, hML_ub1, hx12]
  -- `s.x j1 + ML ≤ f j1 bB * p j1 bB`
  have hx1ML_le : s.x j1 + ML ≤ f j1 bB * p j1 bB := by
    have hML_le_Mj1 : ML ≤ ∑ u ∈ L3, f u j1 * p u j1 := by
      have hsplit : Sm = M2 + ∑ j ∈ L2.erase j2, ∑ u ∈ L3, f u j * p u j := by
        rw [hSm_L2, ← Finset.add_sum_erase _ _ hj2L2]
      have hsplit2 : ∑ j ∈ L2.erase j2, ∑ u ∈ L3, f u j * p u j =
          (∑ u ∈ L3, f u j1 * p u j1) + ∑ j ∈ (L2.erase j2).erase j1, ∑ u ∈ L3, f u j * p u j := by
        rw [← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hj12_ne, hj1L2⟩)]
      have hrest : ∑ j ∈ (L2.erase j2).erase j1, ∑ u ∈ L3, f u j * p u j ≤ 0 :=
        Finset.sum_nonpos fun k hk => by
          have hk1 := (mem_erase.mp hk).1
          have hk2' := (mem_erase.mp (mem_of_mem_erase hk)).1
          have hk2 := (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hk))).2
          exact hM_nonpos k (hoth_le_half k hk2 hk1 hk2')
      linarith [hM2_ML]
    linarith [hMj_eq j1 hj1_2, hqj_le_bB j1 hj1_2]
  -- `bB` balance: `x0 + f j1 bB * p j1 bB + f j2 bB * p j2 bB ≤ 0`
  have hbal2 : x0 + f j1 bB * p j1 bB + f j2 bB * p j2 bB ≤ 0 := by
    rw [hRj12, Finset.sum_pair hj12_ne] at hbB_bal; linarith
  -- Lower bound on `f j1 bB * p j1 bB`: `(1 + GL) * (x0 - 1/2) ≤ f j1 bB * p j1 bB`
  have hf1p1_ge : (1 + GL) * (x0 - 1 / 2) ≤ f j1 bB * p j1 bB := by
    have hf1_le : f j1 bB ≤ 1 + GL := by
      have : f j1 bB ≤ w j1 := by
        rw [← wt j1 (by omega)]; exact Finset.single_le_sum (fun b _ => nn j1 b) (mem_univ bB)
      linarith
    by_cases hf1 : f j1 bB = 0
    · rw [hf1, zero_mul]; nlinarith only [hGL_nn, hx0_lt]
    · have hp1 := (edge j1 bB hf1).2.2.1
      have h1 : f j1 bB * (x0 - 1 / 2) ≤ f j1 bB * p j1 bB :=
        mul_le_mul_of_nonneg_left hp1 (nn j1 bB)
      have h2 : (1 + GL) * (x0 - 1 / 2) ≤ f j1 bB * (x0 - 1 / 2) := by
        nlinarith only [hf1_le, hx0_lt]
      linarith
  -- Key `bB` balance inequality: `x0 + w j2 * q j2 + (1 + GL) * (x0 - 1/2) ≤ 0`
  have hbB_key : x0 + w j2 * q j2 + (1 + GL) * (x0 - 1 / 2) ≤ 0 := by
    linarith [hqj_le_bB j2 hj2_2]
  -- Eliminate `x0` using `q j2 ≤ x0 + 1/2` ⇒ `q j2 ≤ (GL + 3/2) / (K + 3)`!
  have hq2_ub : q j2 ≤ (GL + 3 / 2) / ((K : ℝ) + 3) := by
    have hq2x0 := hqL2_ub j2 hj2_2
    have hmul : ((K : ℝ) + 3) * q j2 ≤ GL + 3 / 2 := by
      rw [hwj2_eq] at hbB_key
      nlinarith only [hbB_key, hq2x0, hGL_nn]
    exact (le_div_iff₀ (by linarith [hKpos] : (0 : ℝ) < (K : ℝ) + 3)).mpr (by linarith)
  -- Construct `xL' = s.x j1 + (1 + GL) * max 0 (q j2 - 1 - (s.x j1 + ML)/(1 + GL))`
  have h1GL_pos : 0 < 1 + GL := by linarith
  set qbL : ℝ := (s.x j1 + ML) / (1 + GL)
  set DL : ℝ := max 0 (q j2 - 1 - qbL)
  set xL' : ℝ := s.x j1 + (1 + GL) * DL
  have hDL_nn : 0 ≤ DL := le_max_left _ _
  have hx1_le_xL' : s.x j1 ≤ xL' := by dsimp [xL']; nlinarith only [h1GL_pos, hDL_nn]
  have hxL'ML_eq : xL' + ML = max (s.x j1 + ML) ((1 + GL) * (q j2 - 1)) := by
    have hqbL : (1 + GL) * qbL = s.x j1 + ML := by dsimp [qbL]; field_simp
    by_cases h : 0 ≤ q j2 - 1 - qbL
    · have hDL : DL = q j2 - 1 - qbL := max_eq_right h
      have hmax : max (s.x j1 + ML) ((1 + GL) * (q j2 - 1)) = (1 + GL) * (q j2 - 1) :=
        max_eq_right (by nlinarith only [h, hqbL, h1GL_pos])
      rw [hmax]; dsimp [xL']; rw [hDL]; nlinarith only [hqbL]
    · push Not at h
      have hDL : DL = 0 := max_eq_left h.le
      have hmax : max (s.x j1 + ML) ((1 + GL) * (q j2 - 1)) = s.x j1 + ML :=
        max_eq_left (by nlinarith only [h, hqbL, h1GL_pos])
      rw [hmax]; dsimp [xL']; rw [hDL]; ring
  -- Also `x0 + w j2 * q j2 + (xL' + ML) ≤ 0`!
  have hbal_xL' : x0 + w j2 * q j2 + (xL' + ML) ≤ 0 := by
    rw [hxL'ML_eq]
    have h1 : x0 + w j2 * q j2 + (s.x j1 + ML) ≤ 0 := by
      have hq2 := hqj_le_bB j2 hj2_2
      linarith only [hbal2, hx1ML_le, hq2]
    have h2 : x0 + w j2 * q j2 + (1 + GL) * (q j2 - 1) ≤ 0 := by
      have hq2x0 := hqL2_ub j2 hj2_2
      nlinarith only [hbB_key, hq2x0, h1GL_pos]
    rcases le_total (s.x j1 + ML) ((1 + GL) * (q j2 - 1)) with hle | hle
    · rw [max_eq_right hle]; exact h2
    · rw [max_eq_left hle]; exact h1
  -- Split on `xL' ≤ s.x j2 - 1` (`C3'` valid vs `C3'` fails)
  by_cases hxL'_le : xL' ≤ s.x j2 - 1
  · by_cases hxL'_m3 : xL' ≤ m3 + 1 / 2
    · -- `C3'` contradiction!
      have hQb0 : (q j2 - 1 / 2) + w j2 * q j2 + (xL' + ML) ≤ 0 := by
        have hq2x0 := hqL2_ub j2 hj2_2
        linarith only [hbal_xL', hq2x0]
      have hq1_lo : q j2 - 1 ≤ (xL' + ML) / (1 + GL) := by
        rw [le_div_iff₀ h1GL_pos, hxL'ML_eq]
        have hle := le_max_right (s.x j1 + ML) ((1 + GL) * (q j2 - 1))
        linarith only [hle]
      exact C3_prime_contradiction hN valid nn edge hw hq wt mom hno h3i (by change K + 3 ≤ N; omega)
        j1 j2 hj2_2 hk_le_x1 xL' hx1_le_xL' hxL'_le
        (fun u hu3 => by
          have hle := huMin_le u (mem_filter.mpr ⟨mem_univ u, hu3⟩)
          linarith only [hxL'_m3, hle])
        hQb0 hq1_lo
    · -- `m3 + 1/2 < xL'`: then `c < xL'` and `c + 1 < s.x j2`, contradicting `hbal_xL'`!
      push Not at hxL'_m3
      have hwid := hwidth uMax uMin huMax3 huMin3
      have hM3c : c + 1 / 2 = M3 := by dsimp [c]; ring
      have hc_lt_xL' : c < xL' := by linarith only [hxL'_m3, hwid, hM3c]
      have hsum_neg : x0 + s.x j2 + xL' + Sm ≤ 0 := by linarith only [hbal_xL', hM2_eq, hM2_ML]
      linarith only [hx0_le, hM3_pos, hM3c, hcSm_pos, hc_lt_xL', hxL'_le, hsum_neg]
  · -- `C3'` fails: `s.x j2 - 1 < xL'`, so `DL > 0` and `s.x j2 - 1 + ML < (1 + GL) * (q j2 - 1)`!
    push Not at hxL'_le
    have hDL_pos : 0 < DL := by
      by_contra hnp; push Not at hnp
      have h0 : DL = 0 := le_antisymm hnp hDL_nn
      have hxe : xL' = s.x j1 := by dsimp [xL']; rw [h0]; ring
      linarith only [hxL'_le, hxe, hx12]
    have hE2 : s.x j2 - 1 + ML < (1 + GL) * (q j2 - 1) := by
      have hDL_eq : DL = q j2 - 1 - qbL := by
        rcases max_choice 0 (q j2 - 1 - qbL) with h0 | h1
        · linarith only [hDL_pos, h0]
        · exact h1
      have hqbL : (1 + GL) * qbL = s.x j1 + ML := by dsimp [qbL]; field_simp
      have hxL'ML : xL' + ML = (1 + GL) * (q j2 - 1) := by
        dsimp [xL']; rw [hDL_eq]; nlinarith only [hqbL]
      linarith only [hxL'_le, hxL'ML]
    have h2x2_Sm : 2 * s.x j2 + Sm < ((K : ℝ) + 2) * q j2 - GL := by
      have h1 : w j2 * q j2 = (1 + (K : ℝ) - GL) * q j2 := by rw [hwj2_eq]
      linarith only [hM2_eq, hM2_ML, h1, hE2]
    have hE1_x2 : (1 - GL) * s.x j2 + Sm + GL / 2 ≤ ((K : ℝ) + 1 - GL) * q j2 := by
      have h1 : w j2 * q j2 = (1 + (K : ℝ) - GL) * q j2 := by rw [hwj2_eq]
      linarith only [hM2_eq, hM2_ML, h1, hML_ub2]
    exact clause6_R2_alg hN valid nn edge hw hq wt mom hno hN10 h3i K rfl hK1 hKN4 huMin3
      M3 m3 sgap c Sm q0 δ (q j2) (s.x j2) GL rfl rfl rfl rfl rfl hsgap0 hsgap1 rfl hct_mem
      hSm_eq hδ_s hC0 hc_le_x2 hGL_nn hGL_le hq2_ub h2x2_Sm hE1_x2


/-! =========================================================================
    SECTION 6A: Integer Single-Base Stack Certificates (`IntCert`)
    ========================================================================= -/

private lemma sp1 (c : Fin 1 → ℝ) : ∀ s t, s ≠ t → 1 ≤ |c s - c t| :=
  fun s t st => (st (Subsingleton.elim s t)).elim

/-- Integer-scaled certificate for a balanced single-base stack of `N` blocks.
Block `0` is the unique bottom-layer block (`layer = 1`), with table reaction `N` at `p = 0`. -/
private structure IntCert where
  N : ℕ
  D : ℕ
  Df : ℕ
  x : List ℤ
  layer : List ℕ
  edges : List (ℕ × ℕ × ℤ × ℤ)
  ohNum : ℤ
  ohDen : ℕ

private def IntCert.edgeF (c : IntCert) (u v : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.1 == u && e.2.1 == v).map (·.2.2.1)).sum

private def IntCert.edgeM (c : IntCert) (u v : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.1 == u && e.2.1 == v).map (·.2.2.2)).sum

private def IntCert.outF (c : IntCert) (u : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.1 == u).map (·.2.2.1)).sum

private def IntCert.inF (c : IntCert) (v : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.2.1 == v).map (·.2.2.1)).sum

private def IntCert.outM (c : IntCert) (u : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.1 == u).map (·.2.2.2)).sum

private def IntCert.inM (c : IntCert) (v : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.2.1 == v).map (·.2.2.2)).sum

private def IntCert.valid (c : IntCert) : Bool :=
  (0 < c.N) && (0 < c.D) && (0 < c.Df) && (0 < c.ohDen) &&
  (c.x.length == c.N) && (c.layer.length == c.N) &&
  (c.layer.getD 0 0 == 1) &&
  (-(c.D : ℤ) ≤ 2 * c.x.getD 0 0) && (2 * c.x.getD 0 0 ≤ (c.D : ℤ)) &&
  ((List.range c.N).all fun u =>
    if u == 0 then true else (2 ≤ c.layer.getD u 0) && (c.layer.getD u 0 ≤ c.N)) &&
  ((List.range c.N).all fun u =>
    (List.range c.N).all fun v =>
      if u != v && c.layer.getD u 0 == c.layer.getD v 0 then
        (c.D : ℤ) ≤ ((c.x.getD u 0 - c.x.getD v 0).natAbs : ℤ)
      else true) &&
  (c.edges.all fun e =>
    (e.1 < c.N) && (e.2.1 < c.N) && (0 < e.2.2.1) &&
    (c.layer.getD e.1 0 == c.layer.getD e.2.1 0 + 1) &&
    (e.2.2.1 * (2 * c.x.getD e.1 0 - (c.D : ℤ)) ≤ 2 * e.2.2.2) &&
    (2 * e.2.2.2 ≤ e.2.2.1 * (2 * c.x.getD e.1 0 + (c.D : ℤ))) &&
    (e.2.2.1 * (2 * c.x.getD e.2.1 0 - (c.D : ℤ)) ≤ 2 * e.2.2.2) &&
    (2 * e.2.2.2 ≤ e.2.2.1 * (2 * c.x.getD e.2.1 0 + (c.D : ℤ)))) &&
  ((c.N : ℤ) * (c.Df : ℤ) == (c.Df : ℤ) + c.inF 0) &&
  (0 == c.x.getD 0 0 * (c.Df : ℤ) + c.inM 0) &&
  ((List.range c.N).all fun u =>
    if u == 0 then true
    else
      (c.outF u == (c.Df : ℤ) + c.inF u) &&
      (c.outM u == c.x.getD u 0 * (c.Df : ℤ) + c.inM u)) &&
  ((List.range c.N).any fun u =>
    c.ohNum * (2 * (c.D : ℤ)) ≤ (2 * c.x.getD u 0 + (c.D : ℤ)) * (c.ohDen : ℤ))

private lemma sum_fin_filter_map {α : Type*} (N : ℕ) (L : List α) (p : α → ℕ) (g : α → ℤ)
    (hp : ∀ a ∈ L, p a < N) :
    (∑ i : Fin N, ((L.filter fun a => p a == i.val).map g).sum) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha : p a < N := hp a (by simp)
    have hrest : ∀ b ∈ rest, p b < N := fun b hb => hp b (by simp [hb])
    have hstep :
        (∑ i : Fin N, (((a :: rest).filter fun x => p x == i.val).map g).sum) =
          (∑ i : Fin N, if p a = i.val then g a else 0) +
          (∑ i : Fin N, ((rest.filter fun x => p x == i.val).map g).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : p a = i.val
      · simp [h]
      · simp [h]
    rw [hstep, ih hrest, List.map_cons, List.sum_cons]
    have hite : (∑ i : Fin N, if p a = i.val then g a else 0) = g a := by
      have : (∑ i : Fin N, if p a = i.val then g a else 0) =
          ∑ i : Fin N, if i = ⟨p a, ha⟩ then g a else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i = ⟨p a, ha⟩
        · subst h; simp
        · have hne : p a ≠ i.val := fun heq => h (Fin.ext heq.symm)
          simp [h, hne]
      rw [this, Finset.sum_ite_eq']
      simp
    rw [hite]

private lemma list_sum_nonneg {α : Type*} (L : List α) (f : α → ℤ) (hf : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hf a (by simp)
    have h2 := ih (fun b hb => hf b (by simp [hb]))
    omega

private lemma list_sum_linear_bounds {α : Type*} (L : List α) (f m : α → ℤ) (A B : ℤ)
    (h : ∀ a ∈ L, f a * A ≤ 2 * m a ∧ 2 * m a ≤ f a * B) :
    (L.map f).sum * A ≤ 2 * (L.map m).sum ∧ 2 * (L.map m).sum ≤ (L.map f).sum * B := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    constructor <;> nlinarith

/-- Any valid `IntCert` yields a balanced single-base stack `One c.N (c.ohNum / c.ohDen - 1/2)`. -/
private lemma IntCert.toOne (c : IntCert) (hc : c.valid = true) :
    One c.N ((c.ohNum : ℝ) / (c.ohDen : ℝ) - 1 / 2) := by
  unfold IntCert.valid at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN, hD⟩, hDf⟩, hOhDen⟩, _⟩, _⟩, hL0⟩, hx0_lo⟩, hx0_hi⟩,
    hLayers⟩, hSpace⟩, hEdges⟩, hBalF0⟩, hBalM0⟩, hBalU⟩, ⟨u_oh, hu_oh_lt, hu_oh⟩⟩
  have hD_pos : (0 : ℝ) < (c.D : ℝ) := Nat.cast_pos.mpr hD
  have hDf_pos : (0 : ℝ) < (c.Df : ℝ) := Nat.cast_pos.mpr hDf
  have hOhDen_pos : (0 : ℝ) < (c.ohDen : ℝ) := Nat.cast_pos.mpr hOhDen
  -- No edge starts at 0 since `layer 0 = 1` and `layer e.2.1 ≥ 1`.
  have hLayer_ge1 : ∀ u < c.N, 1 ≤ c.layer.getD u 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; omega
    · have h := hLayers u hu
      simp only [hu0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      omega
  have hEdge_src_ne0 : ∀ e ∈ c.edges, e.1 ≠ 0 := by
    intro e he h0
    have h := hEdges e he
    have hv := hLayer_ge1 e.2.1 h.1.1.1.1.1.1.2
    have hEq := h.1.1.1.1.2
    rw [h0, hL0] at hEq
    omega
  -- Edge force/moment properties for any `u, v : ℕ`
  have hEF_nonneg : ∀ u v, 0 ≤ c.edgeF u v := by
    intro u v
    apply list_sum_nonneg
    intro e he
    have he' := (List.mem_filter.mp he).1
    have h := hEdges e he'
    omega
  have hEF_layer : ∀ u v, c.edgeF u v ≠ 0 → c.layer.getD u 0 = c.layer.getD v 0 + 1 := by
    intro u v hne
    have hnonempty : (c.edges.filter fun e => e.1 == u && e.2.1 == v) ≠ [] := by
      intro hemp; apply hne; unfold IntCert.edgeF; simp [hemp]
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hnonempty
    obtain ⟨he_mem, he_pred⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
    have h := hEdges e he_mem
    rw [← he_pred.1, ← he_pred.2]
    exact h.1.1.1.1.2
  have hEM_up : ∀ u v,
      c.edgeF u v * (2 * c.x.getD u 0 - (c.D : ℤ)) ≤ 2 * c.edgeM u v ∧
      2 * c.edgeM u v ≤ c.edgeF u v * (2 * c.x.getD u 0 + (c.D : ℤ)) := by
    intro u v
    apply list_sum_linear_bounds
    intro e he
    obtain ⟨he_mem, he_pred⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
    have h := hEdges e he_mem
    rw [← he_pred.1]
    exact ⟨h.1.1.1.2, h.1.1.2⟩
  have hEM_dn : ∀ u v,
      c.edgeF u v * (2 * c.x.getD v 0 - (c.D : ℤ)) ≤ 2 * c.edgeM u v ∧
      2 * c.edgeM u v ≤ c.edgeF u v * (2 * c.x.getD v 0 + (c.D : ℤ)) := by
    intro u v
    apply list_sum_linear_bounds
    intro e he
    obtain ⟨he_mem, he_pred⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
    have h := hEdges e he_mem
    rw [← he_pred.2]
    exact ⟨h.1.2, h.2⟩
  have hEF_zero_src : ∀ v, c.edgeF 0 v = 0 := by
    intro v
    unfold IntCert.edgeF
    have : (c.edges.filter fun e => e.1 == 0 && e.2.1 == v) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      intro h0 _; exact hEdge_src_ne0 e he h0
    simp [this]
  have hEM_zero_src : ∀ v, c.edgeM 0 v = 0 := by
    intro v
    unfold IntCert.edgeM
    have : (c.edges.filter fun e => e.1 == 0 && e.2.1 == v) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      intro h0 _; exact hEdge_src_ne0 e he h0
    simp [this]
  -- Sum identities over `Fin c.N`
  have hSum_outF : ∀ u, (∑ v : Fin c.N, c.edgeF u v) = c.outF u := by
    intro u
    unfold IntCert.outF
    have h := sum_fin_filter_map c.N (c.edges.filter fun e => e.1 == u) (·.2.1) (·.2.2.1)
      (fun e he => (hEdges e (List.mem_filter.mp he).1).1.1.1.1.1.1.2)
    rw [← h]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold IntCert.edgeF
    congr 2
    rw [List.filter_filter]
    congr 1; funext e; simp [Bool.and_comm]
  have hSum_outM : ∀ u, (∑ v : Fin c.N, c.edgeM u v) = c.outM u := by
    intro u
    unfold IntCert.outM
    have h := sum_fin_filter_map c.N (c.edges.filter fun e => e.1 == u) (·.2.1) (·.2.2.2)
      (fun e he => (hEdges e (List.mem_filter.mp he).1).1.1.1.1.1.1.2)
    rw [← h]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold IntCert.edgeM
    congr 2
    rw [List.filter_filter]
    congr 1; funext e; simp [Bool.and_comm]
  have hSum_inF : ∀ v, (∑ u : Fin c.N, c.edgeF u v) = c.inF v := by
    intro v
    unfold IntCert.inF
    have h := sum_fin_filter_map c.N (c.edges.filter fun e => e.2.1 == v) (·.1) (·.2.2.1)
      (fun e he => (hEdges e (List.mem_filter.mp he).1).1.1.1.1.1.1.1)
    rw [← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold IntCert.edgeF
    congr 2
    rw [List.filter_filter]
  have hSum_inM : ∀ v, (∑ u : Fin c.N, c.edgeM u v) = c.inM v := by
    intro v
    unfold IntCert.inM
    have h := sum_fin_filter_map c.N (c.edges.filter fun e => e.2.1 == v) (·.1) (·.2.2.2)
      (fun e he => (hEdges e (List.mem_filter.mp he).1).1.1.1.1.1.1.1)
    rw [← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold IntCert.edgeM
    congr 2
    rw [List.filter_filter]
  -- Now construct `One c.N (c.ohNum / c.ohDen - 1/2)` with `ι = Fin (c.N - 1)`!
  obtain ⟨m, hm⟩ : ∃ m, c.N = m + 1 := ⟨c.N - 1, by omega⟩
  let X (u : ℕ) : ℝ := (c.x.getD u 0 : ℝ) / (c.D : ℝ)
  let Ff (u v : ℕ) : ℝ := (c.edgeF u v : ℝ) / (c.Df : ℝ)
  let Mm (u v : ℕ) : ℝ := (c.edgeM u v : ℝ) / ((c.D : ℝ) * (c.Df : ℝ))
  let Pp (u v : ℕ) : ℝ := Mm u v / Ff u v
  have hFP : ∀ u v, Ff u v * Pp u v = Mm u v := by
    intro u v
    by_cases h0 : Ff u v = 0
    · have hF0 : c.edgeF u v = 0 := by
        have : (c.edgeF u v : ℝ) = 0 := by
          dsimp only [Ff] at h0; exact (div_eq_zero_iff.mp h0).resolve_right hDf_pos.ne'
        exact_mod_cast this
      have hM0 : c.edgeM u v = 0 := by
        have hu := hEM_up u v; rw [hF0] at hu; omega
      simp [h0, Mm, hM0]
    · dsimp only [Pp]; field_simp
  have hP_mem : ∀ u v, Ff u v ≠ 0 →
      Pp u v ∈ Set.Icc (X u - 1 / 2) (X u + 1 / 2) ∧
      Pp u v ∈ Set.Icc (X v - 1 / 2) (X v + 1 / 2) := by
    intro u v hne
    have hFnn : 0 ≤ Ff u v := div_nonneg (by exact_mod_cast hEF_nonneg u v) hDf_pos.le
    have hFpos : 0 < Ff u v := lt_of_le_of_ne hFnn (Ne.symm hne)
    have hup := hEM_up u v
    have hdn := hEM_dn u v
    have hup1 : (c.edgeF u v : ℝ) * (2 * (c.x.getD u 0 : ℝ) - (c.D : ℝ)) ≤ 2 * (c.edgeM u v : ℝ) := by
      exact_mod_cast hup.1
    have hup2 : 2 * (c.edgeM u v : ℝ) ≤ (c.edgeF u v : ℝ) * (2 * (c.x.getD u 0 : ℝ) + (c.D : ℝ)) := by
      exact_mod_cast hup.2
    have hdn1 : (c.edgeF u v : ℝ) * (2 * (c.x.getD v 0 : ℝ) - (c.D : ℝ)) ≤ 2 * (c.edgeM u v : ℝ) := by
      exact_mod_cast hdn.1
    have hdn2 : 2 * (c.edgeM u v : ℝ) ≤ (c.edgeF u v : ℝ) * (2 * (c.x.getD v 0 : ℝ) + (c.D : ℝ)) := by
      exact_mod_cast hdn.2
    have hMul : ∀ w : ℕ,
        ((c.edgeF u v : ℝ) * (2 * (c.x.getD w 0 : ℝ) - (c.D : ℝ)) ≤ 2 * (c.edgeM u v : ℝ)) →
        (2 * (c.edgeM u v : ℝ) ≤ (c.edgeF u v : ℝ) * (2 * (c.x.getD w 0 : ℝ) + (c.D : ℝ))) →
        Pp u v ∈ Set.Icc (X w - 1 / 2) (X w + 1 / 2) := by
      intro w h1 h2
      dsimp only [Pp, Mm, Ff, X]
      have hEFpos : (0 : ℝ) < (c.edgeF u v : ℝ) := by
        dsimp only [Ff] at hFpos; exact (div_pos_iff_of_pos_right hDf_pos).mp hFpos
      constructor
      · rw [le_div_iff₀ (div_pos hEFpos hDf_pos)]
        have hrew : ((c.x.getD w 0 : ℝ) / (c.D : ℝ) - 1 / 2) * ((c.edgeF u v : ℝ) / (c.Df : ℝ)) =
            ((c.edgeF u v : ℝ) * (2 * (c.x.getD w 0 : ℝ) - (c.D : ℝ))) / (2 * (c.D : ℝ) * (c.Df : ℝ)) := by
          field_simp
        have hrew2 : (c.edgeM u v : ℝ) / ((c.D : ℝ) * (c.Df : ℝ)) =
            (2 * (c.edgeM u v : ℝ)) / (2 * (c.D : ℝ) * (c.Df : ℝ)) := by
          field_simp
        rw [hrew, hrew2]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · rw [div_le_iff₀ (div_pos hEFpos hDf_pos)]
        have hrew : ((c.x.getD w 0 : ℝ) / (c.D : ℝ) + 1 / 2) * ((c.edgeF u v : ℝ) / (c.Df : ℝ)) =
            ((c.edgeF u v : ℝ) * (2 * (c.x.getD w 0 : ℝ) + (c.D : ℝ))) / (2 * (c.D : ℝ) * (c.Df : ℝ)) := by
          field_simp
        have hrew2 : (c.edgeM u v : ℝ) / ((c.D : ℝ) * (c.Df : ℝ)) =
            (2 * (c.edgeM u v : ℝ)) / (2 * (c.D : ℝ) * (c.Df : ℝ)) := by
          field_simp
        rw [hrew, hrew2]
        exact div_le_div_of_nonneg_right h2 (by positivity)
    exact ⟨hMul u hup1 hup2, hMul v hdn1 hdn2⟩
  -- Helper to split sums over `Fin (m + 1)` into `0` and `Fin m` (`succ`)
  have hSplitF_out : ∀ u, (∑ j : Fin m, Ff u (j.val + 1)) + Ff u 0 = (c.outF u : ℝ) / (c.Df : ℝ) := by
    intro u
    have h := hSum_outF u
    rw [hm] at h
    have hr : (∑ v : Fin (m + 1), (c.edgeF u v.val : ℝ)) = (c.outF u : ℝ) := by exact_mod_cast h
    rw [Fin.sum_univ_succ] at hr
    dsimp only [Ff]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
    have hcomm : (∑ x : Fin m, (c.edgeF u (x.val + 1) : ℝ)) + (c.edgeF u 0 : ℝ) = (c.outF u : ℝ) := by
      simpa [add_comm] using hr
    rw [hcomm]
  have hSplitM_out : ∀ u, (∑ j : Fin m, Mm u (j.val + 1)) + Mm u 0 =
      (c.outM u : ℝ) / ((c.D : ℝ) * (c.Df : ℝ)) := by
    intro u
    have h := hSum_outM u
    rw [hm] at h
    have hr : (∑ v : Fin (m + 1), (c.edgeM u v.val : ℝ)) = (c.outM u : ℝ) := by exact_mod_cast h
    rw [Fin.sum_univ_succ] at hr
    dsimp only [Mm]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
    have hcomm : (∑ x : Fin m, (c.edgeM u (x.val + 1) : ℝ)) + (c.edgeM u 0 : ℝ) = (c.outM u : ℝ) := by
      simpa [add_comm] using hr
    rw [hcomm]
  have hSplitF_in : ∀ v, (∑ k : Fin m, Ff (k.val + 1) v) = (c.inF v : ℝ) / (c.Df : ℝ) := by
    intro v
    have h := hSum_inF v
    rw [hm] at h
    have hr : (∑ u : Fin (m + 1), (c.edgeF u.val v : ℝ)) = (c.inF v : ℝ) := by exact_mod_cast h
    rw [Fin.sum_univ_succ] at hr
    simp only [Fin.val_zero, hEF_zero_src, Int.cast_zero, zero_add, Fin.val_succ] at hr
    dsimp only [Ff]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hr]
  have hSplitM_in : ∀ v, (∑ k : Fin m, Mm (k.val + 1) v) = (c.inM v : ℝ) / ((c.D : ℝ) * (c.Df : ℝ)) := by
    intro v
    have h := hSum_inM v
    rw [hm] at h
    have hr : (∑ u : Fin (m + 1), (c.edgeM u.val v : ℝ)) = (c.inM v : ℝ) := by exact_mod_cast h
    rw [Fin.sum_univ_succ] at hr
    simp only [Fin.val_zero, hEM_zero_src, Int.cast_zero, zero_add, Fin.val_succ] at hr
    dsimp only [Mm]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hr]
  refine ⟨X 0, ?_, ?_, Fin m, inferInstance, fun i => X (i.val + 1),
    fun i => c.layer.getD (i.val + 1) 0,
    fun i j => Ff (i.val + 1) (j.val + 1), fun i j => Pp (i.val + 1) (j.val + 1),
    fun i _ => Ff (i.val + 1) 0, fun i _ => Pp (i.val + 1) 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [X]
    rw [le_div_iff₀ hD_pos]
    have : -(c.D : ℝ) ≤ 2 * (c.x.getD 0 0 : ℝ) := by exact_mod_cast hx0_lo
    linarith
  · dsimp only [X]
    rw [div_le_iff₀ hD_pos]
    have : 2 * (c.x.getD 0 0 : ℝ) ≤ (c.D : ℝ) := by exact_mod_cast hx0_hi
    linarith
  · simp [hm]
  · intro i
    have hi : i.val + 1 < c.N := by omega
    have h := hLayers (i.val + 1) hi
    simp only [Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  · intro i j hij hEq
    have hi : i.val + 1 < c.N := by omega
    have hj : j.val + 1 < c.N := by omega
    have hne : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
    have h := hSpace (i.val + 1) hi (j.val + 1) hj
    simp only [bne_iff_ne, hne, ne_eq, not_false_eq_true, hEq, and_self,
      ↓reduceIte, decide_eq_true_eq] at h
    have hr : (c.D : ℝ) ≤ |((c.x.getD (i.val + 1) 0 : ℝ) - (c.x.getD (j.val + 1) 0 : ℝ))| := by
      have hcast : ((c.D : ℤ) : ℝ) ≤ (((c.x.getD (i.val + 1) 0 - c.x.getD (j.val + 1) 0).natAbs : ℤ) : ℝ) := by
        exact_mod_cast h
      rw [Int.cast_natCast] at hcast
      have habs : (((c.x.getD (i.val + 1) 0 - c.x.getD (j.val + 1) 0).natAbs : ℤ) : ℝ) =
          |((c.x.getD (i.val + 1) 0 : ℝ) - (c.x.getD (j.val + 1) 0 : ℝ))| := by
        rw [Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
      linarith
    dsimp only [X]
    rw [← sub_div, abs_div, abs_of_pos hD_pos, one_le_div hD_pos]
    exact hr
  · exact sp1 _
  · have hoh_real : (c.ohNum : ℝ) / (c.ohDen : ℝ) - 1 / 2 ≤ X u_oh := by
      have h1 : (c.ohNum : ℝ) * (2 * (c.D : ℝ)) ≤
          (2 * (c.x.getD u_oh 0 : ℝ) + (c.D : ℝ)) * (c.ohDen : ℝ) := by exact_mod_cast hu_oh
      dsimp only [X]
      rw [sub_le_iff_le_add]
      have hrew : (c.x.getD u_oh 0 : ℝ) / (c.D : ℝ) + 1 / 2 =
          (2 * (c.x.getD u_oh 0 : ℝ) + (c.D : ℝ)) / (2 * (c.D : ℝ)) := by field_simp
      rw [hrew, div_le_div_iff₀ hOhDen_pos (by positivity)]
      exact h1
    by_cases hu0 : u_oh = 0
    · exact Or.inr ⟨0, hu0 ▸ hoh_real⟩
    · exact Or.inl ⟨⟨u_oh - 1, by omega⟩, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ u_oh)] using hoh_real⟩
  · intro i j; exact div_nonneg (by exact_mod_cast hEF_nonneg _ _) hDf_pos.le
  · intro i _; exact div_nonneg (by exact_mod_cast hEF_nonneg _ _) hDf_pos.le
  · intro i j hne
    have hne' : c.edgeF (i.val + 1) (j.val + 1) ≠ 0 := by
      intro h0; apply hne; simp [Ff, h0]
    exact ⟨hEF_layer _ _ hne', hP_mem _ _ hne⟩
  · intro i _ hne
    have hne' : c.edgeF (i.val + 1) 0 ≠ 0 := by
      intro h0; apply hne; simp [Ff, h0]
    have hL := hEF_layer _ _ hne'
    rw [hL0] at hL
    exact ⟨hL, hP_mem _ _ hne⟩
  · intro i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [hSplitF_out, hSplitF_in]
    have hi : i.val + 1 < c.N := by omega
    have h := hBalU (i.val + 1) hi
    simp only [beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true] at h
    have hf : (c.outF (i.val + 1) : ℝ) = (c.Df : ℝ) + (c.inF (i.val + 1) : ℝ) := by exact_mod_cast h.1
    rw [hf, add_div, div_self hDf_pos.ne']
  · intro i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hFP]
    rw [hSplitM_out, hSplitM_in]
    have hi : i.val + 1 < c.N := by omega
    have h := hBalU (i.val + 1) hi
    simp only [beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true] at h
    have hm_eq : (c.outM (i.val + 1) : ℝ) =
        (c.x.getD (i.val + 1) 0 : ℝ) * (c.Df : ℝ) + (c.inM (i.val + 1) : ℝ) := by exact_mod_cast h.2
    rw [hm_eq, add_div]
    dsimp only [X]
    congr 1
    field_simp
  · intro _
    rw [hSplitF_in]
    have hf : (c.N : ℝ) * (c.Df : ℝ) = (c.Df : ℝ) + (c.inF 0 : ℝ) := by exact_mod_cast hBalF0
    have hdiv : ((c.N : ℝ) * (c.Df : ℝ)) / (c.Df : ℝ) = ((c.Df : ℝ) + (c.inF 0 : ℝ)) / (c.Df : ℝ) :=
      congrArg (· / (c.Df : ℝ)) hf
    rw [mul_div_cancel_right₀ _ hDf_pos.ne', add_div, div_self hDf_pos.ne'] at hdiv
    exact hdiv
  · intro _
    simp only [hFP]
    rw [hSplitM_in]
    have hm_eq : (0 : ℝ) = (c.x.getD 0 0 : ℝ) * (c.Df : ℝ) + (c.inM 0 : ℝ) := by exact_mod_cast hBalM0
    dsimp only [X]
    have hdiv : ((c.x.getD 0 0 : ℝ) * (c.Df : ℝ) + (c.inM 0 : ℝ)) / ((c.D : ℝ) * (c.Df : ℝ)) = 0 := by
      rw [← hm_eq, zero_div]
    rw [add_div] at hdiv
    have hcancel : (c.x.getD 0 0 : ℝ) * (c.Df : ℝ) / ((c.D : ℝ) * (c.Df : ℝ)) =
        (c.x.getD 0 0 : ℝ) / (c.D : ℝ) := by field_simp
    rw [hcancel] at hdiv
    exact hdiv.symm


private lemma no_single_base_lt_of_cert {N M : ℕ} (hN : 0 < N) (hMN : M ≤ N)
    {s : Stack N} {i : Fin N}
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t)
    (c : IntCert) (hMc : c.N = M) (hc : c.valid = true) :
    (c.ohNum : ℝ) / (c.ohDen : ℝ) + (harmC N - harmC M) < s.x i + 1 / 2 := by
  by_contra hle; push Not at hle
  have honeM : One M ((c.ohNum : ℝ) / (c.ohDen : ℝ) - 1 / 2) := hMc ▸ c.toOne hc
  have honeN := column hMN honeM
  obtain ⟨t, ht, hsb, hoh⟩ := finish hN honeN
  exact hno ⟨t, ht, hsb, by linarith⟩

private lemma tgt_lt_of_cert {N M : ℕ} (hN : 0 < N) (hMN : M ≤ N)
    {s : Stack N} {i : Fin N}
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t)
    (c : IntCert) (hMc : c.N = M) (hc : c.valid = true) :
    (c.ohNum : ℝ) / (c.ohDen : ℝ) < s.x i + 1 / 2 := by
  have h1 := no_single_base_lt_of_cert hN hMN hno c hMc hc
  have h2 := harmC_mono hMN
  linarith

private def cert4 : IntCert :=
  { N := 4, D := 2000, Df := 200,
    x := [43, -112, 1330, -1261],
    layer := [1, 3, 2, 2],
    edges := [(1, 2, 81, 26855), (1, 3, 119, -49255), (2, 0, 281, 292855), (3, 0, 319, -301455)],
    ohNum := 233, ohDen := 200 }
private lemma cert4_valid : cert4.valid = true := by decide

private def cert5 : IntCert :=
  { N := 5, D := 2000, Df := 200,
    x := [171, -678, -452, 1529, -570],
    layer := [1, 4, 3, 2, 2],
    edges := [(1, 2, 200, -135600), (2, 3, 112, 59248), (2, 4, 288, -285248), (3, 0, 312, 365048), (4, 0, 488, -399248)],
    ohNum := 2529, ohDen := 2000 }
private lemma cert5_valid : cert5.valid = true := by decide

private def cert6 : IntCert :=
  { N := 6, D := 2000, Df := 200,
    x := [-255, 21, 1866, -652, 653, -1633],
    layer := [1, 4, 3, 3, 2, 2],
    edges := [(1, 2, 55, 47630), (1, 3, 145, -43430), (2, 4, 255, 420830), (3, 4, 200, -68187), (3, 5, 145, -105643), (4, 0, 655, 483243), (5, 0, 345, -432243)],
    ohNum := 1433, ohDen := 1000 }
private lemma cert6_valid : cert6.valid = true := by decide

private def cert7 : IntCert :=
  { N := 7, D := 2000, Df := 200,
    x := [-233, -294, 171, 2048, -853, 775, -1614],
    layer := [1, 5, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -58800), (2, 3, 77, 81744), (2, 4, 323, -106344), (3, 5, 277, 491344), (4, 5, 286, -64350), (4, 6, 237, -212594), (5, 0, 763, 581994), (6, 0, 437, -535394)],
    ohNum := 381, ohDen := 250 }
private lemma cert7_valid : cert7.valid = true := by decide

private def cert8 : IntCert :=
  { N := 8, D := 2000, Df := 200,
    x := [-167, -90, 676, -1371, 2199, -420, 897, -1724],
    layer := [1, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -18000), (2, 4, 91, 109976), (2, 5, 309, 7224), (3, 5, 200, -274200), (4, 6, 291, 549776), (5, 6, 343, -35254), (5, 7, 366, -315722), (6, 0, 834, 693922), (7, 0, 566, -660522)],
    ohNum := 3199, ohDen := 2000 }
private lemma cert8_valid : cert8.valid = true := by decide

private def cert9 : IntCert :=
  { N := 9, D := 2000, Df := 200,
    x := [-425, -179, 457, 2418, -582, 1169, -1199, 270, -1929],
    layer := [1, 6, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -35800), (2, 3, 67, 95006), (2, 4, 333, -39406), (3, 5, 267, 578606), (4, 5, 210, 35566), (4, 6, 323, -191372), (5, 7, 677, 847972), (6, 7, 305, -222322), (6, 8, 218, -208850), (7, 0, 1182, 679650), (8, 0, 418, -594650)],
    ohNum := 1709, ohDen := 1000 }
private lemma cert9_valid : cert9.valid = true := by decide

private def cert10 : IntCert :=
  { N := 10, D := 2000, Df := 200,
    x := [-461, -28, -540, 568, 2555, -376, 1312, -1464, 349, -1915],
    layer := [1, 7, 6, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -5600), (2, 3, 400, -113600), (3, 4, 65, 101075), (3, 5, 535, -101075), (4, 6, 265, 612075), (5, 6, 239, 74627), (5, 7, 496, -250902), (6, 8, 704, 949102), (7, 8, 447, -290875), (7, 9, 249, -252827), (8, 0, 1351, 728027), (9, 0, 449, -635827)],
    ohNum := 711, ohDen := 400 }
private lemma cert10_valid : cert10.valid = true := by decide

private def cert11 : IntCert :=
  { N := 11, D := 2000, Df := 200,
    x := [-523, -84, 748, 2706, -482, 1509, -1172, 679, -1381, 41, -2041],
    layer := [1, 7, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -16800), (2, 3, 50, 85300), (2, 4, 350, 47500), (3, 5, 250, 626500), (4, 5, 148, 75332), (4, 6, 402, -124232), (5, 7, 598, 1003632), (6, 7, 246, -78966), (6, 8, 356, -279666), (7, 9, 1044, 1060466), (8, 9, 332, -318314), (8, 10, 224, -237552), (9, 0, 1576, 750352), (10, 0, 424, -645752)],
    ohNum := 1853, ohDen := 1000 }
private lemma cert11_valid : cert11.valid = true := by decide

private def cert12 : IntCert :=
  { N := 12, D := 2000, Df := 200,
    x := [-516, -292, 0, 848, 2843, -362, 1633, -1248, 747, -1752, 51, -1952],
    layer := [1, 8, 7, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -58400), (2, 3, 400, -58400), (3, 4, 54, 99649), (3, 5, 546, 11551), (4, 6, 254, 668249), (5, 6, 183, 116327), (5, 7, 563, -177176), (6, 8, 637, 1111176), (7, 8, 295, -73969), (7, 9, 468, -352807), (8, 10, 1132, 1186607), (9, 10, 389, -368419), (9, 11, 279, -334788), (10, 0, 1721, 828388), (11, 0, 479, -725188)],
    ohNum := 3843, ohDen := 2000 }
private lemma cert12_valid : cert12.valid = true := by decide

private def cert13 : IntCert :=
  { N := 13, D := 10000, Df := 1000,
    x := [-2377, -4469, 5025, -5823, 14830, 3742, -6264, 8789, -1884, 4310, -6247, 692, -10324],
    layer := [1, 7, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 42, 1065), (1, 3, 958, -4470065), (2, 4, 263, 2585290), (2, 5, 779, 2440775), (3, 5, 1, -823), (3, 6, 1957, -10292242), (4, 7, 1263, 17415290), (5, 7, 947, 3589744), (5, 8, 833, 2592208), (6, 8, 2957, -16556242), (7, 9, 3210, 29794034), (8, 9, 1589, -1096126), (8, 10, 3201, -14751908), (9, 11, 5799, 33007908), (10, 11, 2291, -9856838), (10, 12, 1910, -11142070), (11, 0, 9090, 23843070), (12, 0, 2910, -21466070)],
    ohNum := 1983, ohDen := 1000 }
private lemma cert13_valid : cert13.valid = true := by decide

private def cert14 : IntCert :=
  { N := 14, D := 2000, Df := 200,
    x := [-431, -1818, -921, 1074, -929, 3069, 996, -1006, 1856, -193, 947, -1055, 207, -1796],
    layer := [1, 8, 7, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -363600), (2, 3, 2, 152), (2, 4, 398, -547952), (3, 5, 55, 113930), (3, 6, 147, 101022), (4, 6, 13, -16), (4, 7, 585, -733736), (5, 8, 255, 727730), (6, 8, 197, 169116), (6, 9, 163, 131090), (7, 9, 785, -934936), (8, 10, 652, 1268046), (9, 10, 344, -17261), (9, 11, 804, -825185), (10, 12, 1196, 1440185), (11, 12, 510, -403303), (11, 13, 494, -632882), (12, 0, 1906, 1078282), (13, 0, 694, -992082)],
    ohNum := 4069, ohDen := 2000 }
private lemma cert14_valid : cert14.valid = true := by decide

private def cert15 : IntCert :=
  { N := 15, D := 2000, Df := 200,
    x := [-596, 759, -239, 1183, 3178, 190, -1812, 1987, -815, 1118, -1562, 434, -1569, -127, -2129],
    layer := [1, 9, 8, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 151800), (2, 3, 400, 104000), (3, 4, 48, 104665), (3, 5, 552, 235935), (4, 7, 248, 740265), (5, 7, 169, 167282), (5, 8, 583, 106653), (6, 8, 200, -362400), (7, 9, 617, 1304947), (8, 9, 274, 32870), (8, 10, 709, -451617), (9, 11, 1091, 1561417), (10, 11, 365, -205860), (10, 12, 544, -558157), (11, 13, 1656, 1442357), (12, 13, 441, -495901), (12, 14, 303, -376056), (13, 0, 2297, 921056), (14, 0, 503, -801856)],
    ohNum := 2089, ohDen := 1000 }
private lemma cert15_valid : cert15.valid = true := by decide

private def cert16 : IntCert :=
  { N := 16, D := 2000, Df := 200,
    x := [-570, -359, 0, 1285, -1177, 3280, 493, -1510, 2083, -779, 1203, -799, 506, -1497, -78, -2081],
    layer := [1, 9, 8, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -71800), (2, 4, 400, -71800), (3, 5, 50, 114108), (3, 6, 150, 142892), (4, 6, 17, -8585), (4, 7, 583, -298615), (5, 8, 250, 770108), (6, 8, 176, 190966), (6, 9, 191, 41941), (7, 9, 783, -600615), (8, 10, 626, 1377674), (9, 10, 290, 59555), (9, 11, 884, -774029), (10, 12, 1116, 1677829), (11, 12, 403, -198229), (11, 13, 681, -735600), (12, 14, 1719, 1580800), (13, 14, 493, -530156), (13, 15, 388, -504844), (14, 0, 2412, 1035044), (15, 0, 588, -921044)],
    ohNum := 107, ohDen := 50 }
private lemma cert16_valid : cert16.valid = true := by decide

private def cert17 : IntCert :=
  { N := 17, D := 2000, Df := 200,
    x := [-538, -705, 0, 1661, -342, -2344, 3374, 656, -1346, 2173, -276, 1288, -714, 578, -1425, -19, -2021],
    layer := [1, 9, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -141000), (2, 4, 400, -141000), (3, 6, 51, 121180), (3, 7, 149, 211020), (4, 7, 8, -2733), (4, 8, 592, -206667), (5, 8, 200, -468800), (6, 9, 251, 795980), (7, 9, 180, 211699), (7, 10, 177, 127788), (8, 10, 992, -944667), (9, 11, 631, 1442279), (10, 11, 304, 88290), (10, 12, 1065, -960369), (11, 13, 1135, 1788169), (12, 13, 427, -179236), (12, 14, 838, -923933), (13, 15, 1762, 1724533), (14, 15, 555, -564299), (14, 16, 483, -644634), (15, 0, 2517, 1156434), (16, 0, 683, -1048834)],
    ohNum := 2187, ohDen := 1000 }
private lemma cert17_valid : cert17.valid = true := by decide

private def cert18 : IntCert :=
  { N := 18, D := 2000, Df := 200,
    x := [-515, -421, -381, 1628, -374, -2377, 3461, 1127, -875, 2254, 216, -1786, 1361, -641, 639, -1363, 25, -1978],
    layer := [1, 9, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -84200), (2, 4, 196, 120769), (2, 5, 204, -281169), (3, 6, 53, 130550), (3, 7, 147, 195050), (4, 8, 396, 45969), (5, 8, 404, -756569), (6, 9, 253, 822750), (7, 9, 186, 233678), (7, 10, 161, 186772), (8, 10, 87, -67998), (8, 11, 913, -817602), (9, 12, 639, 1507228), (10, 12, 319, 115995), (10, 13, 129, 45979), (11, 13, 1113, -1174802), (12, 14, 1158, 1895423), (13, 14, 460, -164817), (13, 15, 982, -1092206), (14, 16, 1818, 1858406), (15, 16, 610, -593141), (15, 17, 572, -771665), (16, 0, 2628, 1270265), (17, 0, 772, -1167265)],
    ohNum := 4461, ohDen := 2000 }
private lemma cert18_valid : cert18.valid = true := by decide

private def cert19 : IntCert :=
  { N := 19, D := 2000, Df := 200,
    x := [-651, -108, -395, 1614, -388, -2390, 3546, 988, -1015, 2355, -81, 1485, -517, 799, -1204, 230, -1773, -246, -2249],
    layer := [1, 10, 9, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -21600), (2, 4, 278, 69321), (2, 5, 122, -169921), (3, 6, 48, 122307), (3, 7, 152, 200493), (4, 7, 1, -10), (4, 8, 477, -8269), (5, 8, 322, -647921), (6, 9, 248, 831507), (7, 9, 169, 229396), (7, 10, 184, 168687), (8, 10, 999, -859190), (9, 11, 617, 1531903), (10, 11, 276, 134551), (10, 12, 1107, -841254), (11, 13, 1093, 1963454), (12, 13, 376, -74772), (12, 14, 931, -869882), (13, 15, 1669, 2048482), (14, 15, 454, -348624), (14, 16, 677, -762058), (15, 17, 2323, 1745858), (16, 17, 517, -643109), (16, 18, 360, -473549), (17, 0, 3040, 1053549), (18, 0, 560, -923349)],
    ohNum := 2273, ohDen := 1000 }
private lemma cert19_valid : cert19.valid = true := by decide

private def cert20 : IntCert :=
  { N := 20, D := 10000, Df := 1000,
    x := [-3111, -1073, -3442, 8185, -1818, -11821, 18179, 7535, -4443, 12192, 2189, -7814, 7809, -2194, 4336, -5667, 1467, -8536, -985, -10988],
    layer := [1, 10, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 1000, -1073000), (2, 4, 1090, 1694844), (2, 5, 910, -6209844), (3, 6, 247, 3255953), (3, 7, 753, 4929047), (4, 8, 2090, -123156), (5, 8, 1910, -18030844), (6, 9, 1247, 21434953), (7, 9, 865, 6223860), (7, 10, 888, 6240187), (8, 10, 557, -1563937), (8, 11, 4443, -21033063), (9, 12, 3112, 39850813), (10, 12, 1423, 4000994), (10, 13, 1022, 2864256), (11, 13, 5443, -28847063), (12, 14, 5535, 51660807), (13, 14, 1931, -1275564), (13, 15, 5534, -26901243), (14, 16, 8466, 54721243), (15, 16, 2415, -8525758), (15, 17, 4119, -24042485), (16, 18, 11881, 47662485), (17, 18, 2842, -17001408), (17, 19, 2277, -15577077), (18, 0, 15723, 29676077), (19, 0, 3277, -26565077)],
    ohNum := 23179, ohDen := 10000 }
private lemma cert20_valid : cert20.valid = true := by decide

private def cert21 : IntCert :=
  { N := 21, D := 2000, Df := 200,
    x := [-603, 301, -99, 1911, -91, -2094, 3708, 1496, -854, 2507, 381, -1621, 1626, -377, -2379, 923, -1079, 338, -1664, -164, -2166],
    layer := [1, 10, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 60200), (2, 4, 336, 110556), (2, 5, 64, -70156), (3, 6, 51, 138218), (3, 7, 149, 243982), (4, 7, 44, 21944), (4, 8, 492, 70412), (5, 8, 264, -488956), (6, 9, 251, 879818), (7, 9, 178, 268754), (7, 10, 215, 296372), (8, 10, 956, -589344), (9, 12, 629, 1649972), (10, 12, 296, 185898), (10, 13, 1075, -402670), (11, 13, 1, -1374), (11, 14, 199, -322826), (12, 15, 1125, 2161070), (13, 15, 408, -30304), (13, 16, 868, -449140), (14, 16, 399, -798626), (15, 17, 1733, 2315366), (16, 17, 517, -340773), (16, 18, 950, -1122793), (17, 19, 2450, 2042193), (18, 19, 621, -721463), (18, 20, 529, -734130), (19, 0, 3271, 1287930), (20, 0, 729, -1167330)],
    ohNum := 1177, ohDen := 500 }
private lemma cert21_valid : cert21.valid = true := by decide

private def cert22 : IntCert :=
  { N := 22, D := 10000, Df := 1000,
    x := [-2964, -1721, 1907, 11919, 1916, -8087, 18943, 7265, -2738, -12741, 12918, 2915, -7088, 8466, -1537, -11540, 4891, -5112, 1896, -8107, -699, -10702],
    layer := [1, 10, 9, 8, 8, 8, 7, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 1000, -1721000), (2, 4, 1664, 1224203), (2, 5, 336, -1038203), (3, 6, 259, 3611977), (3, 7, 741, 8307023), (4, 7, 317, 718902), (4, 8, 2347, 2421301), (5, 8, 856, -5408002), (5, 9, 480, -3717201), (6, 10, 1259, 22554977), (7, 10, 913, 7231763), (7, 11, 1145, 9059162), (8, 11, 4203, -5724701), (9, 12, 1480, -16458201), (10, 13, 3172, 42704740), (11, 13, 1545, 5359527), (11, 14, 4803, 889934), (12, 15, 2480, -23546201), (13, 16, 5717, 56530267), (14, 16, 2161, -228969), (14, 17, 3642, -418097), (15, 17, 3480, -35086201), (16, 18, 8878, 61192298), (17, 18, 2788, -8646852), (17, 19, 5334, -31969446), (18, 20, 12666, 54441446), (19, 20, 3355, -19108164), (19, 21, 2979, -20968282), (20, 0, 17021, 34634282), (21, 0, 3979, -31670282)],
    ohNum := 23943, ohDen := 10000 }
private lemma cert22_valid : cert22.valid = true := by decide

private def cert23 : IntCert :=
  { N := 23, D := 20000, Df := 2000,
    x := [-6853, -5865, 4132, 24144, 4141, -15862, 38575, 12751, -7252, 26646, 3017, -18891, 17966, -2037, -22040, 11132, -8871, 5531, -15434, 804, -19199, -3266, -23269],
    layer := [1, 11, 10, 9, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 2000, -11730000), (2, 4, 1716, 9930105), (2, 5, 2284, -13396105), (3, 6, 479, 13688697), (3, 7, 1521, 34599303), (4, 7, 1580, 12349144), (4, 8, 2136, 5862961), (5, 8, 4284, -45120105), (6, 9, 2479, 90838697), (7, 9, 1669, 27787187), (7, 10, 3432, 44663260), (8, 10, 4071, -15080077), (8, 11, 4349, -38681067), (9, 12, 6148, 171917884), (10, 12, 2712, 21612227), (10, 13, 6791, 14004956), (11, 14, 6349, -76463067), (12, 15, 10860, 229462111), (13, 15, 3615, 4103261), (13, 16, 5176, 5827695), (14, 16, 8349, -120543067), (15, 17, 16475, 255829372), (16, 17, 4411, -19698123), (16, 18, 11114, -112759249), (17, 19, 22886, 247193249), (18, 19, 5106, -46939040), (18, 20, 8008, -96688209), (19, 21, 29992, 201862209), (20, 21, 5777, -76626337), (20, 22, 4231, -58459872), (21, 0, 37769, 118703872), (22, 0, 6231, -104997872)],
    ohNum := 1943, ohDen := 800 }
private lemma cert23_valid : cert23.valid = true := by decide

private def cert24 : IntCert :=
  { N := 24, D := 2000, Df := 200,
    x := [-666, 866, -132, 2302, 299, -1703, 3921, 1684, -318, -2320, 2727, 470, -1624, 1862, -157, -2160, 1176, -1128, 611, -1392, 132, -1870, -289, -2291],
    layer := [1, 11, 10, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 173200), (2, 4, 273, 236382), (2, 5, 127, -89582), (3, 6, 49, 143229), (3, 7, 151, 317171), (4, 7, 244, 262637), (4, 8, 229, 33545), (5, 8, 327, -430182), (6, 10, 249, 927429), (7, 10, 167, 288763), (7, 11, 428, 627845), (8, 11, 137, -72346), (8, 12, 619, -387891), (9, 12, 200, -464000), (10, 13, 616, 1761592), (11, 13, 275, 237687), (11, 14, 490, 411812), (12, 14, 1012, -1168557), (12, 15, 7, -8134), (13, 16, 1091, 2371679), (14, 16, 371, 66233), (14, 17, 1331, -854378), (15, 17, 207, -440134), (16, 18, 1662, 2673112), (17, 18, 456, -176427), (17, 19, 1282, -1343685), (18, 20, 2318, 2618885), (19, 20, 547, -473415), (19, 21, 935, -1148670), (20, 22, 3065, 2171870), (21, 22, 633, -814351), (21, 23, 502, -708319), (22, 0, 3898, 1299719), (23, 0, 702, -1166519)],
    ohNum := 4921, ohDen := 2000 }
private lemma cert24_valid : cert24.valid = true := by decide

private def cert25 : IntCert :=
  { N := 25, D := 20000, Df := 2000,
    x := [-6567, -4140, 15854, -4149, 23624, 3621, -16382, 39969, 19829, -174, -20177, 28005, 3784, -21470, 19256, -1476, -24140, 12308, -8985, 6529, -18410, 1584, -21644, -2727, -23922],
    layer := [1, 11, 10, 10, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 732, 4287337), (1, 3, 1268, -12567337), (2, 5, 2732, 35995337), (3, 6, 3268, -20865337), (4, 7, 490, 14686330), (4, 8, 1510, 32561670), (5, 8, 4204, 41332761), (5, 9, 528, 1904576), (6, 10, 5268, -53629337), (7, 11, 2490, 94624330), (8, 11, 1715, 30883411), (8, 12, 5999, 82669020), (9, 12, 2528, 1556576), (10, 13, 7268, -93983337), (11, 14, 6205, 181517741), (12, 14, 2838, 26278284), (12, 15, 7689, 65515312), (13, 15, 3820, -43828152), (13, 16, 5448, -93095185), (14, 17, 11043, 246308025), (15, 17, 3896, 9001760), (15, 18, 9613, 9733400), (16, 18, 7448, -141375185), (17, 19, 16939, 279925785), (18, 19, 4894, -16974815), (18, 20, 14167, -132636970), (19, 21, 23833, 276008970), (20, 21, 5827, -49023100), (20, 22, 10340, -120433870), (21, 23, 31660, 230153870), (22, 23, 6759, -86005066), (22, 24, 5581, -77716804), (23, 0, 40419, 138694804), (24, 0, 7581, -125560804)],
    ohNum := 49969, ohDen := 20000 }
private lemma cert25_valid : cert25.valid = true := by decide

private def cert27 : IntCert :=
  { N := 27, D := 2000, Df := 200,
    x := [-189, 827, -170, 2442, 440, -1563, 4136, 1732, -270, -2272, 2942, 939, -1092, -3094, 2072, -367, -2369, 1383, -1026, 811, -1191, 325, -1678, -100, -2102, 718, -1284],
    layer := [1, 12, 11, 10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 165400), (2, 4, 316, 178869), (2, 5, 84, -47469), (3, 6, 49, 153769), (3, 7, 151, 334631), (4, 8, 516, 266869), (5, 8, 284, -360069), (6, 10, 249, 980969), (7, 10, 170, 330518), (7, 11, 181, 350513), (8, 11, 875, -41168), (8, 12, 125, -106032), (9, 12, 169, -353029), (9, 13, 31, -101371), (10, 14, 619, 1899887), (11, 14, 279, 299630), (11, 15, 977, 197515), (12, 16, 494, -677461), (13, 16, 231, -720171), (14, 17, 1098, 2613917), (15, 17, 381, 146781), (15, 18, 796, -22666), (16, 18, 925, -1871432), (17, 19, 1679, 3037298), (18, 19, 474, -88322), (18, 20, 1447, -2010976), (19, 21, 2353, 3111176), (20, 21, 563, -378927), (20, 22, 1084, -1870249), (21, 23, 3116, 2797249), (22, 23, 642, -704859), (22, 24, 642, -1500990), (23, 25, 2909, 2373269), (23, 26, 1049, -300879), (24, 26, 842, -1921390), (25, 0, 3109, 2516869), (26, 0, 2091, -2479069)],
    ohNum := 321, ohDen := 125 }
private lemma cert27_valid : cert27.valid = true := by decide

private def cert30 : IntCert :=
  { N := 30, D := 2000, Df := 200,
    x := [-396, -1071, -73, 2789, 787, -1216, -3218, 4368, 1784, -218, -2221, 3184, 853, -1191, 2324, 322, -1695, 1653, -885, 1110, -892, 663, -1339, 284, -1718, 1156, -847, -2849, 277, -1725],
    layer := [1, 13, 12, 11, 11, 11, 11, 10, 10, 10, 10, 9, 9, 9, 8, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 3, 2, 2],
    edges := [(1, 2, 200, -214200), (2, 5, 400, -228800), (3, 7, 46, 155048), (3, 8, 154, 402752), (4, 8, 48, 38846), (4, 9, 152, 118554), (5, 9, 380, -202918), (5, 10, 220, -269082), (6, 10, 200, -643600), (7, 11, 246, 1028648), (8, 11, 162, 354209), (8, 12, 240, 444189), (9, 12, 711, -102430), (9, 13, 21, -25534), (10, 13, 620, -1356882), (11, 14, 608, 2019657), (12, 14, 259, 343616), (12, 15, 892, 168743), (13, 16, 841, -1620616), (14, 17, 1067, 2828073), (15, 17, 336, 220215), (15, 18, 756, 12928), (16, 18, 1041, -1959616), (17, 19, 1603, 3378888), (18, 19, 392, 44189), (18, 20, 1605, -2167877), (19, 21, 2195, 3645077), (20, 21, 438, -146506), (20, 22, 1367, -2199771), (21, 23, 2833, 3631171), (22, 23, 579, -413050), (22, 24, 988, -2054521), (23, 25, 2414, 3094048), (23, 26, 1198, 180873), (24, 26, 913, -1683425), (24, 27, 275, -714696), (25, 28, 2614, 3325248), (26, 28, 1276, -918918), (26, 29, 1035, -753034), (27, 29, 475, -1284496), (28, 0, 4090, 2461730), (29, 0, 1710, -2382530)],
    ohNum := 671, ohDen := 250 }
private lemma cert30_valid : cert30.valid = true := by decide

private def cert35 : IntCert :=
  { N := 35, D := 2000, Df := 200,
    x := [-713, 364, -634, 2757, 755, -1248, 4656, 2097, 95, -1907, 3472, 1093, -910, 2620, 537, -1465, 1962, -40, 1432, -570, -2572, 1000, -1002, -3005, 643, -2257, 1522, -481, -2483, 638, -1364, 95, -2300, -366, -2421],
    layer := [1, 15, 14, 13, 13, 13, 12, 12, 12, 12, 11, 11, 11, 10, 10, 10, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 72800), (2, 4, 75, 27296), (2, 5, 325, -81296), (3, 6, 46, 168298), (3, 7, 154, 383102), (4, 7, 2, 2200), (4, 8, 273, 176096), (5, 8, 525, -330896), (6, 10, 246, 1099498), (7, 10, 158, 390971), (7, 11, 198, 413731), (8, 12, 998, -135800), (9, 12, 200, -381400), (10, 13, 604, 2184869), (11, 13, 246, 399028), (11, 14, 152, 233303), (12, 14, 1, -460), (12, 15, 1397, -698740), (13, 16, 1050, 3107897), (14, 16, 316, 304813), (14, 17, 37, 35430), (15, 17, 1597, -991740), (16, 18, 1566, 3805110), (17, 18, 361, 156950), (17, 19, 1473, -1121260), (18, 21, 2127, 4248460), (19, 21, 385, 897), (19, 22, 1288, -1236157), (20, 23, 200, -514400), (21, 24, 2712, 4449357), (22, 24, 554, -196383), (22, 25, 934, -1240174), (23, 25, 400, -1115400), (24, 26, 2305, 3781561), (24, 27, 1161, 600013), (25, 27, 896, -1324569), (25, 28, 638, -1482405), (26, 29, 2505, 4085961), (27, 29, 867, -311450), (27, 30, 1390, -509306), (28, 30, 838, -1979005), (29, 31, 3572, 3902111), (30, 31, 1003, -905410), (30, 32, 1425, -1855701), (31, 33, 4775, 3015701), (32, 33, 931, -1269444), (32, 34, 694, -1046257), (33, 0, 5906, 1673057), (34, 0, 894, -1530457)],
    ohNum := 707, ohDen := 250 }
private lemma cert35_valid : cert35.valid = true := by decide

private def cert46 : IntCert :=
  { N := 46, D := 2000, Df := 200,
    x := [-649, 1212, 214, 3671, 1668, -334, -2336, 5117, 2562, 560, -1443, 3986, 1983, -251, -2253, 3178, 1175, -827, -2829, 2536, 534, -1469, -3471, 2038, 36, -1979, 1633, -370, -2372, 1281, -721, -2724, 982, -1021, -3023, 732, -1296, 1640, -362, -2364, 727, -1302, 217, -1786, -249, -2251],
    layer := [1, 17, 16, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 13, 13, 12, 12, 12, 12, 11, 11, 11, 11, 10, 10, 10, 9, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 242400), (2, 4, 47, 51049), (2, 5, 353, 234151), (3, 7, 39, 161027), (3, 8, 161, 573173), (4, 8, 6, 9388), (4, 9, 241, 375261), (5, 9, 535, 175360), (5, 10, 18, -8009), (6, 10, 200, -467200), (7, 11, 239, 1184427), (8, 11, 137, 409367), (8, 12, 230, 685594), (9, 12, 130, 128139), (9, 13, 846, 534482), (10, 13, 215, -268457), (10, 14, 203, -495352), (11, 15, 576, 2390994), (12, 15, 210, 457859), (12, 16, 350, 752474), (13, 16, 106, 18855), (13, 17, 1155, 196970), (14, 17, 152, -277327), (14, 18, 251, -668625), (15, 19, 986, 3484453), (16, 19, 261, 401580), (16, 20, 395, 604749), (17, 20, 1253, -120506), (17, 21, 254, -125251), (18, 21, 18, -44391), (18, 22, 433, -1190034), (19, 23, 1447, 4393233), (20, 23, 295, 307052), (20, 24, 1553, 283991), (21, 25, 472, -463442), (22, 25, 633, -1884234), (23, 26, 1942, 5107885), (24, 26, 337, 214006), (24, 27, 1416, 77185), (25, 27, 3, -4102), (25, 28, 1302, -2739374), (26, 29, 2479, 5648491), (27, 29, 355, 100578), (27, 30, 1264, -101495), (28, 31, 1502, -3213774), (29, 32, 3034, 6005269), (30, 32, 367, -5834), (30, 33, 1097, -239861), (31, 34, 1702, -3758574), (32, 35, 3601, 6195835), (33, 35, 730, -194026), (33, 36, 567, -250035), (34, 36, 1902, -4363174), (35, 37, 2987, 5166841), (35, 38, 1544, 981368), (36, 38, 1332, -1810985), (36, 39, 1337, -3061424), (37, 40, 3187, 5494841), (38, 40, 1028, -278536), (38, 41, 2048, -623481), (39, 41, 1537, -3534224), (40, 42, 4415, 5361705), (41, 42, 1274, -994622), (41, 43, 2511, -3423483), (42, 44, 5889, 4410483), (43, 44, 1406, -1751965), (43, 45, 1305, -2028718), (44, 0, 7495, 2608718), (45, 0, 1505, -2478918)],
    ohNum := 6117, ohDen := 2000 }
private lemma cert46_valid : cert46.valid = true := by decide

private def cert54 : IntCert :=
  { N := 54, D := 4000, Df := 400,
    x := [-1274, 2009, 4006, 8371, 4369, 366, -3636, 11103, 6132, 2130, -1873, 8709, 4682, 680, -3322, 6986, 2932, -1071, -5073, 5621, 1542, -2460, -6463, 4508, 288, -3714, 3563, -1359, -5361, 4353, 350, -3652, -7654, 2802, -1204, -5207, 2084, -2865, 3857, -145, -5609, 2078, -1924, -7014, 1120, -3441, -246, -6210, -401, -6496, 1251, -2752, -411, -5055],
    layer := [1, 20, 19, 18, 18, 18, 18, 17, 17, 17, 17, 16, 16, 16, 16, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 13, 12, 12, 12, 11, 11, 11, 11, 10, 10, 10, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 400, 803600), (2, 4, 397, 1547696), (2, 5, 403, 858304), (3, 7, 99, 901430), (3, 8, 301, 2446970), (4, 8, 797, 3295296), (5, 9, 404, 954862), (5, 10, 399, 49842), (6, 10, 400, -1454400), (7, 11, 499, 5342630), (8, 11, 330, 2214773), (8, 12, 1168, 5980293), (9, 12, 50, 134243), (9, 13, 754, 1672619), (10, 13, 961, -1266281), (10, 14, 238, -887477), (11, 15, 1229, 11041003), (12, 15, 542, 2703780), (12, 16, 1076, 5283556), (13, 16, 450, 420431), (13, 17, 1665, 257907), (14, 17, 523, -1604483), (14, 18, 115, -611794), (15, 19, 2171, 16539183), (16, 19, 715, 2590483), (16, 20, 1211, 4286304), (17, 20, 2360, -1075447), (17, 21, 228, -699529), (18, 22, 515, -2640994), (19, 23, 3286, 21378066), (20, 23, 881, 2211815), (20, 24, 3090, 1615842), (21, 24, 128, -59236), (21, 25, 500, -1624293), (22, 25, 915, -5226194), (23, 26, 4567, 25393081), (24, 26, 2324, 3636226), (24, 27, 1294, -1964420), (25, 27, 862, -2892986), (25, 28, 953, -5443101), (26, 29, 5367, 25937091), (26, 30, 1924, 4517416), (27, 30, 1148, -1891067), (27, 31, 1408, -3509939), (28, 31, 364, -1992836), (28, 32, 989, -5594665), (29, 33, 5767, 27678291), (30, 33, 1107, 890338), (30, 34, 2365, 1876011), (31, 34, 939, -3006589), (31, 35, 1233, -3956986), (32, 35, 1389, -8656265), (33, 36, 7274, 29689429), (34, 36, 1679, 145097), (34, 37, 2025, -1757275), (35, 37, 3022, -14696051), (36, 38, 5992, 24443016), (36, 39, 3361, 6225110), (37, 39, 2652, -5683342), (37, 40, 2795, -11915984), (38, 41, 6392, 25985816), (39, 41, 1857, 149532), (39, 42, 4556, 334236), (40, 42, 1706, -6690835), (40, 43, 1489, -7468749), (41, 44, 8649, 26966548), (42, 44, 4399, -3859002), (42, 45, 2263, -3267197), (43, 45, 1889, -10274349), (44, 46, 13448, 23555546), (45, 46, 2162, -4850617), (45, 47, 2390, -10067329), (46, 48, 16010, 18606529), (47, 49, 2790, -12551329), (48, 50, 13111, 20933348), (48, 51, 3299, -2487219), (49, 51, 3190, -15149729), (50, 52, 13511, 21433748), (51, 52, 3583, -8630884), (51, 53, 3306, -10106864), (52, 0, 17494, 12638464), (53, 0, 3706, -12128864)],
    ohNum := 13103, ohDen := 4000 }
private lemma cert54_valid : cert54.valid = true := by decide


/-! =========================================================================
    SECTION 6B: Exponential-moment upper bound (`54 ≤ N → 6 ≤ s.layer i`)
    ========================================================================= -/

/-- Exact 2-point convexity of `Real.exp` using only `Real.log_le_sub_one_of_pos`. -/
private lemma exp_convex_pair {a b θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.exp ((1 - θ) * a + θ * b) ≤ (1 - θ) * Real.exp a + θ * Real.exp b := by
  set M : ℝ := (1 - θ) * Real.exp a + θ * Real.exp b
  have hM : 0 < M := by
    have ha := Real.exp_pos a; have hb := Real.exp_pos b
    by_cases hθ : θ = 0
    · dsimp [M]; rw [hθ]; linarith
    · dsimp [M]; nlinarith [lt_of_le_of_ne h0 (Ne.symm hθ)]
  have hla : a - Real.log M ≤ Real.exp a / M - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos a) hM)
    rwa [Real.log_div (Real.exp_pos a).ne' hM.ne', Real.log_exp] at h
  have hlb : b - Real.log M ≤ Real.exp b / M - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos b) hM)
    rwa [Real.log_div (Real.exp_pos b).ne' hM.ne', Real.log_exp] at h
  have hcomb : (1 - θ) * (a - Real.log M) + θ * (b - Real.log M) ≤
      (1 - θ) * (Real.exp a / M - 1) + θ * (Real.exp b / M - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left hla (by linarith)) (mul_le_mul_of_nonneg_left hlb h0)
  have hrhs : (1 - θ) * (Real.exp a / M - 1) + θ * (Real.exp b / M - 1) = 0 := by
    have : (1 - θ) * (Real.exp a / M - 1) + θ * (Real.exp b / M - 1) = M / M - 1 := by
      dsimp [M]; ring
    rw [this, div_self hM.ne', sub_self]
  have hle : (1 - θ) * a + θ * b ≤ Real.log M := by linarith
  calc Real.exp ((1 - θ) * a + θ * b) ≤ Real.exp (Real.log M) := Real.exp_le_exp.mpr hle
    _ = M := Real.exp_log hM

private noncomputable def M3 : ℝ :=
  ((Real.exp 3 - 1) / 3) * Real.exp (3 / (Real.exp 3 - 1) - 1)

/-- Sharp 3-line MGF bound for `λ = 3` on a unit interval via `Real.add_one_le_exp`. -/
private lemma mgf3_le (p : ℝ) :
    (1 - p) * Real.exp (-3 * p) + p * Real.exp (3 * (1 - p)) ≤ M3 := by
  set A : ℝ := (Real.exp 3 - 1) / 3
  have he3 : (1 : ℝ) < Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ); linarith
  have hA : 0 < A := by dsimp [A]; linarith
  have he3_ne : Real.exp 3 - 1 ≠ 0 := by linarith
  have h1 : (1 - p) + p * Real.exp 3 = A * (1 + (3 * p - (1 - 1 / A))) := by
    dsimp [A]; field_simp [he3_ne]; ring
  have hexp := Real.add_one_le_exp (3 * p - (1 - 1 / A))
  have h2 : ((1 - p) + p * Real.exp 3) * Real.exp (-3 * p) ≤
      A * Real.exp (3 * p - (1 - 1 / A)) * Real.exp (-3 * p) := by
    rw [h1]
    have hmul : A * (1 + (3 * p - (1 - 1 / A))) ≤ A * Real.exp (3 * p - (1 - 1 / A)) :=
      mul_le_mul_of_nonneg_left (by linarith) hA.le
    exact mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  have hlhs : ((1 - p) + p * Real.exp 3) * Real.exp (-3 * p) =
      (1 - p) * Real.exp (-3 * p) + p * Real.exp (3 * (1 - p)) := by
    rw [add_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hrhs : A * Real.exp (3 * p - (1 - 1 / A)) * Real.exp (-3 * p) = M3 := by
    rw [mul_assoc, ← Real.exp_add]
    dsimp [M3, A]
    congr 1; congr 1; field_simp; ring
  linarith

private lemma one_le_M3 : (1 : ℝ) ≤ M3 := by
  have h := mgf3_le 0; simpa using h

private lemma exp_one_bounds : (2718 / 1000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < (2719 / 1000 : ℝ) := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 8) (by omega)
  simp only [abs_one, one_pow, one_mul, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial, Nat.cast_ofNat, Nat.cast_one] at hb
  rw [abs_le] at hb
  constructor <;> norm_num at hb ⊢ <;> linarith

private lemma harmC_diff_ge_half_log (M N : ℕ) (hMN : M ≤ N) :
    (1 / 2 : ℝ) * Real.log (((N : ℝ) + 1) / ((M : ℝ) + 1)) ≤ harmC N - harmC M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := ih (Nat.le_add_right M d)
    have hrew : M + (d + 1) = (M + d) + 1 := by omega
    rw [hrew, harmC_succ]
    have hMd : (0 : ℝ) < ((M + d : ℕ) : ℝ) + 1 := by positivity
    have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hlog : Real.log ((((M + d : ℕ) : ℝ) + 2) / (((M + d : ℕ) : ℝ) + 1)) ≤
        1 / (((M + d : ℕ) : ℝ) + 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < ((M + d : ℕ) : ℝ) + 2) hMd)
      have hsub : (((M + d : ℕ) : ℝ) + 2) / (((M + d : ℕ) : ℝ) + 1) - 1 =
          1 / (((M + d : ℕ) : ℝ) + 1) := by field_simp; ring
      linarith
    have hsplit : (((((M + d : ℕ) + 1 : ℕ) : ℝ) + 1) / ((M : ℝ) + 1)) =
        ((((M + d : ℕ) : ℝ) + 2) / (((M + d : ℕ) : ℝ) + 1)) *
        ((((M + d : ℕ) : ℝ) + 1) / ((M : ℝ) + 1)) := by
      push_cast; field_simp; ring
    rw [hsplit, Real.log_mul (div_pos (by linarith) hMd).ne' (div_pos hMd hM).ne']
    have hdiv_eq : (1 / 2 : ℝ) * (1 / (((M + d : ℕ) : ℝ) + 1)) = (1 / 2 : ℝ) / (((M + d : ℕ) : ℝ) + 1) := by ring
    linarith

private lemma exp_bound_ge54_num :
    ¬ ((3 / 2 : ℝ) * Real.exp 1 * Real.exp (27309 / 4000 : ℝ) < 54 * M3 ^ 4) := by
  intro hkey
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have he3_lo : (2718 / 1000 : ℝ) ^ 3 < Real.exp 3 := by
    have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ he_lo (by norm_num) (by omega)
  have he3_hi : Real.exp 3 < (2719 / 1000 : ℝ) ^ 3 := by
    have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ he_hi (by positivity) (by omega)
  have hM3_ub : M3 < 278 / 100 := by
    have hA_ub : (Real.exp 3 - 1) / 3 < ((2719 / 1000 : ℝ) ^ 3 - 1) / 3 := by linarith
    have hA_pos : 0 < (Real.exp 3 - 1) / 3 := by linarith [show (1 : ℝ) < (2718 / 1000 : ℝ) ^ 3 by norm_num]
    have hx_lo : (842 / 1000 : ℝ) ≤ 1 - 3 / (Real.exp 3 - 1) := by
      have h1 : 3 / (Real.exp 3 - 1) ≤ 3 / ((2718 / 1000 : ℝ) ^ 3 - 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      norm_num at h1 ⊢; linarith
    have hexp_pos_lb : (1 + (842 / 1000 : ℝ) + (842 / 1000) ^ 2 / 2 + (842 / 1000) ^ 3 / 6) ≤
        Real.exp (1 - 3 / (Real.exp 3 - 1)) := by
      have h1 := Real.sum_le_exp_of_nonneg (x := (842 / 1000 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h1
      exact le_trans (by norm_num at h1 ⊢; linarith) (Real.exp_le_exp.mpr hx_lo)
    have hexp_neg_ub : Real.exp (3 / (Real.exp 3 - 1) - 1) ≤
        1 / (1 + (842 / 1000 : ℝ) + (842 / 1000) ^ 2 / 2 + (842 / 1000) ^ 3 / 6) := by
      rw [show (3 / (Real.exp 3 - 1) - 1 : ℝ) = -(1 - 3 / (Real.exp 3 - 1)) by ring, Real.exp_neg,
        one_div]
      exact inv_anti₀ (by norm_num) hexp_pos_lb
    unfold M3
    have hexp_pos := Real.exp_pos (3 / (Real.exp 3 - 1) - 1)
    have hmul : ((Real.exp 3 - 1) / 3) * Real.exp (3 / (Real.exp 3 - 1) - 1) <
        (((2719 / 1000 : ℝ) ^ 3 - 1) / 3) *
        (1 / (1 + (842 / 1000 : ℝ) + (842 / 1000) ^ 2 / 2 + (842 / 1000) ^ 3 / 6)) := by
      nlinarith
    norm_num at hmul ⊢; linarith
  have hlhs_lb : (3700 : ℝ) < (3 / 2 : ℝ) * Real.exp 1 * Real.exp (27309 / 4000 : ℝ) := by
    have he7 : (2718 / 1000 : ℝ) ^ 7 < Real.exp 7 := by
      have : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_lt_pow_left₀ he_lo (by norm_num) (by omega)
    have hsplit : Real.exp 1 * Real.exp (27309 / 4000 : ℝ) = Real.exp 7 * Real.exp (3309 / 4000 : ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    have hrem : (1 + (3309 / 4000 : ℝ) + (3309 / 4000) ^ 2 / 2 + (3309 / 4000) ^ 3 / 6) ≤
        Real.exp (3309 / 4000 : ℝ) := by
      have h1 := Real.sum_le_exp_of_nonneg (x := (3309 / 4000 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h1
      norm_num at h1 ⊢; linarith
    rw [mul_assoc, hsplit]
    have hprod : (2718 / 1000 : ℝ) ^ 7 *
        (1 + (3309 / 4000 : ℝ) + (3309 / 4000) ^ 2 / 2 + (3309 / 4000) ^ 3 / 6) <
        Real.exp 7 * Real.exp (3309 / 4000 : ℝ) := by
      have := Real.exp_pos (7 : ℝ)
      nlinarith
    norm_num at hprod ⊢; linarith
  have hrhs_ub : 54 * M3 ^ 4 < 3300 := by
    have hM3_nn : 0 ≤ M3 := le_trans zero_le_one one_le_M3
    have h4 : M3 ^ 4 < (278 / 100 : ℝ) ^ 4 := pow_lt_pow_left₀ hM3_ub hM3_nn (by omega)
    norm_num at h4 ⊢; linarith
  linarith

/-- Exponential-moment upper bound: for `N ≥ 54`, if `s.x i + 1/2 > 13103/4000 + harmC N - harmC 54`,
then `6 ≤ s.layer i`. -/
private lemma exp_bound_ge54 {N : ℕ} (hN54 : 54 ≤ N) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hoh : (13103 / 4000 : ℝ) + (harmC N - harmC 54) < s.x i + 1 / 2) :
    6 ≤ s.layer i := by
  by_contra hlt; push Not at hlt
  let E : ℕ → ℝ := fun k =>
    ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k), w j * Real.exp (3 * q j)
  -- Step 1: `E 1 ≤ N`
  have hE1 : E 1 ≤ (N : ℝ) := by
    have hsum1 := sum_layer_w valid edge hw wt 1 le_rfl
    have hcard : (univ.filter fun j : Fin N => 1 ≤ s.layer j).card = N := by
      have : univ.filter (fun j : Fin N => 1 ≤ s.layer j) = univ := by
        ext j; simp [(valid.1 j).1]
      rw [this, Finset.card_univ, Fintype.card_fin]
    rw [hcard] at hsum1
    calc E 1 ≤ ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = 1), w j * 1 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hq0 := floor j (mem_filter.mp hj).2
          have hexp : Real.exp (3 * q j) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact mul_le_mul_of_nonneg_left hexp (w_pos nn hw j).le
      _ = (N : ℝ) := by simp [hsum1]
  -- Step 2: `E (k + 1) ≤ M3 * E k` for `1 ≤ k`
  have hstep : ∀ k, 1 ≤ k → E (k + 1) ≤ M3 * E k := by
    intro k hk
    -- Jensen on each `j` in layer `k + 1`
    have hjensen : ∀ j : Fin N, s.layer j = k + 1 →
        w j * Real.exp (3 * q j) ≤ ∑ b : Fin N, f j b * Real.exp (3 * p j b) := by
      intro j hj
      have hterm : ∀ b : Fin N,
          f j b * Real.exp (3 * q j) + 3 * Real.exp (3 * q j) * (f j b * (p j b - q j)) ≤
          f j b * Real.exp (3 * p j b) := by
        intro b
        have h1 := Real.add_one_le_exp (3 * (p j b - q j))
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (nn j b) (Real.exp_pos (3 * q j)).le)
        have hlhs : f j b * Real.exp (3 * q j) * (3 * (p j b - q j) + 1) =
            f j b * Real.exp (3 * q j) + 3 * Real.exp (3 * q j) * (f j b * (p j b - q j)) := by ring
        have hrhs : f j b * Real.exp (3 * q j) * Real.exp (3 * (p j b - q j)) =
            f j b * Real.exp (3 * p j b) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        linarith
      have hsum := Finset.sum_le_sum fun b (_ : b ∈ univ) => hterm b
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, wt j (by omega)] at hsum
      have hzero : ∑ b : Fin N, f j b * (p j b - q j) = 0 := by
        have : ∑ b : Fin N, f j b * (p j b - q j) =
            (∑ b : Fin N, f j b * p j b) - (∑ b : Fin N, f j b) * q j := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [this, mom j (by omega), wt j (by omega), sub_self]
      rw [hzero, mul_zero, add_zero] at hsum
      exact hsum
    -- Upper bound per block `b` in layer `k`
    have hblock : ∀ b : Fin N, ∑ j : Fin N, f j b * Real.exp (3 * p j b) ≤ M3 * (w b * Real.exp (3 * q b)) := by
      intro b
      set xa := s.x b - 1 / 2
      set xb := s.x b + 1 / 2
      have hconv : ∀ u ∈ Set.Icc xa xb,
          Real.exp (3 * u) ≤ (xb - u) * Real.exp (3 * xa) + (u - xa) * Real.exp (3 * xb) := by
        intro u hu
        have hθ0 : 0 ≤ u - xa := by linarith [hu.1]
        have hθ1 : u - xa ≤ 1 := by dsimp [xa, xb] at hu ⊢; linarith [hu.2]
        have h1m : 1 - (u - xa) = xb - u := by dsimp [xa, xb]; ring
        have heq : (1 - (u - xa)) * (3 * xa) + (u - xa) * (3 * xb) = 3 * u := by
          dsimp [xa, xb]; ring
        have hc := exp_convex_pair (a := 3 * xa) (b := 3 * xb) hθ0 hθ1
        rw [heq, h1m] at hc; exact hc
      have hx_conv := hconv (s.x b) ⟨by dsimp [xa]; linarith, by dsimp [xb]; linarith⟩
      have hf_conv : ∀ j : Fin N, f j b * Real.exp (3 * p j b) ≤
          f j b * ((xb - p j b) * Real.exp (3 * xa) + (p j b - xa) * Real.exp (3 * xb)) := by
        intro j
        by_cases h0 : f j b = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hconv (p j b) (edge j b h0).2.2) (nn j b)
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ univ) => hf_conv j
      have hcomb : Real.exp (3 * s.x b) + ∑ j : Fin N, f j b * Real.exp (3 * p j b) ≤
          (w b * (xb - q b)) * Real.exp (3 * xa) + (w b * (q b - xa)) * Real.exp (3 * xb) := by
        have h1 : (xb - s.x b) * Real.exp (3 * xa) + (s.x b - xa) * Real.exp (3 * xb) +
            ∑ j : Fin N, f j b * ((xb - p j b) * Real.exp (3 * xa) + (p j b - xa) * Real.exp (3 * xb)) =
            (w b * (xb - q b)) * Real.exp (3 * xa) + (w b * (q b - xa)) * Real.exp (3 * xb) := by
          have hrew : ∑ j : Fin N, f j b * ((xb - p j b) * Real.exp (3 * xa) + (p j b - xa) * Real.exp (3 * xb)) =
              ((∑ j : Fin N, f j b) * xb - ∑ j : Fin N, f j b * p j b) * Real.exp (3 * xa) +
              ((∑ j : Fin N, f j b * p j b) - (∑ j : Fin N, f j b) * xa) * Real.exp (3 * xb) := by
            simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
            congr 1
            · congr 1
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            · congr 1
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          rw [hrew]
          have hwb := hw b; have hqb := hq b
          have hA : xb - s.x b + ((∑ j, f j b) * xb - ∑ j, f j b * p j b) = w b * (xb - q b) := by
            linarith [show w b * xb = (1 + ∑ j, f j b) * xb by rw [hwb]]
          have hB : s.x b - xa + ((∑ j, f j b * p j b) - (∑ j, f j b) * xa) = w b * (q b - xa) := by
            linarith [show w b * xa = (1 + ∑ j, f j b) * xa by rw [hwb]]
          calc (xb - s.x b) * Real.exp (3 * xa) + (s.x b - xa) * Real.exp (3 * xb) +
                (((∑ j, f j b) * xb - ∑ j, f j b * p j b) * Real.exp (3 * xa) +
                 ((∑ j, f j b * p j b) - (∑ j, f j b) * xa) * Real.exp (3 * xb))
              = (xb - s.x b + ((∑ j, f j b) * xb - ∑ j, f j b * p j b)) * Real.exp (3 * xa) +
                (s.x b - xa + ((∑ j, f j b * p j b) - (∑ j, f j b) * xa)) * Real.exp (3 * xb) := by ring
            _ = (w b * (xb - q b)) * Real.exp (3 * xa) + (w b * (q b - xa)) * Real.exp (3 * xb) := by
                rw [hA, hB]
        linarith
      set pb : ℝ := q b - xa
      have h1pb : 1 - pb = xb - q b := by dsimp [pb, xa, xb]; ring
      have hfac : (w b * (xb - q b)) * Real.exp (3 * xa) + (w b * (q b - xa)) * Real.exp (3 * xb) =
          (w b * Real.exp (3 * q b)) * ((1 - pb) * Real.exp (-3 * pb) + pb * Real.exp (3 * (1 - pb))) := by
        rw [← h1pb]
        have he1 : Real.exp (3 * q b) * Real.exp (-3 * pb) = Real.exp (3 * xa) := by
          rw [← Real.exp_add]; congr 1; dsimp [pb]; ring
        have he2 : Real.exp (3 * q b) * Real.exp (3 * (1 - pb)) = Real.exp (3 * xb) := by
          rw [← Real.exp_add]; congr 1; dsimp [pb, xa, xb]; ring
        calc (w b * (1 - pb)) * Real.exp (3 * xa) + (w b * pb) * Real.exp (3 * xb)
            = (w b * (1 - pb)) * (Real.exp (3 * q b) * Real.exp (-3 * pb)) +
              (w b * pb) * (Real.exp (3 * q b) * Real.exp (3 * (1 - pb))) := by rw [he1, he2]
          _ = (w b * Real.exp (3 * q b)) * ((1 - pb) * Real.exp (-3 * pb) + pb * Real.exp (3 * (1 - pb))) := by ring
      have hmgf := mgf3_le pb
      have hpos : 0 ≤ w b * Real.exp (3 * q b) := mul_nonneg (w_pos nn hw b).le (Real.exp_pos _).le
      have hbound : (w b * (xb - q b)) * Real.exp (3 * xa) + (w b * (q b - xa)) * Real.exp (3 * xb) ≤
          M3 * (w b * Real.exp (3 * q b)) := by
        rw [hfac]; nlinarith
      linarith [Real.exp_pos (3 * s.x b)]
    calc E (k + 1)
        ≤ ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k + 1),
            ∑ b : Fin N, f j b * Real.exp (3 * p j b) :=
          Finset.sum_le_sum fun j hj => hjensen j (mem_filter.mp hj).2
      _ = ∑ b : Fin N, ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k + 1),
            f j b * Real.exp (3 * p j b) := Finset.sum_comm
      _ = ∑ b ∈ univ.filter (fun b : Fin N => s.layer b = k),
            ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k + 1),
            f j b * Real.exp (3 * p j b) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro b _ hb
          simp only [mem_filter, mem_univ, true_and] at hb
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj1 := (mem_filter.mp hj).2
          by_contra hne
          have hfb : f j b ≠ 0 := fun h0 => hne (by simp [h0])
          have := (edge j b hfb).1; omega
      _ ≤ ∑ b ∈ univ.filter (fun b : Fin N => s.layer b = k),
            ∑ j : Fin N, f j b * Real.exp (3 * p j b) :=
          Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
              mul_nonneg (nn j b) (Real.exp_pos _).le
      _ ≤ ∑ b ∈ univ.filter (fun b : Fin N => s.layer b = k), M3 * (w b * Real.exp (3 * q b)) :=
          Finset.sum_le_sum fun b _ => hblock b
      _ = M3 * E k := by rw [← Finset.mul_sum]
  -- Step 3: Induction `E k ≤ N * M3 ^ (k - 1)` for `1 ≤ k`
  have hEk : ∀ k, 1 ≤ k → E k ≤ (N : ℝ) * M3 ^ (k - 1) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simpa using hE1
    | succ d ih =>
      have h1 := hstep (1 + d) (by omega)
      have h2 := ih (by omega)
      have hM3_nn : 0 ≤ M3 := le_trans zero_le_one one_le_M3
      have hrew : 1 + (d + 1) = (1 + d) + 1 := by omega
      rw [hrew, Nat.add_sub_cancel]
      have hpow : M3 * ((N : ℝ) * M3 ^ d) = (N : ℝ) * M3 ^ (1 + d) := by rw [add_comm 1 d]; ring
      have hmul := mul_le_mul_of_nonneg_left h2 hM3_nn
      simp only [Nat.add_sub_cancel_left] at hmul
      linarith
  -- Step 4: Upper bound `w i * exp (3 * q i) ≤ N * M3 ^ 4`
  have hi1 : 1 ≤ s.layer i := (valid.1 i).1
  have hwi_ub : w i * Real.exp (3 * q i) ≤ (N : ℝ) * M3 ^ 4 := by
    have hmem : i ∈ univ.filter (fun j : Fin N => s.layer j = s.layer i) :=
      mem_filter.mpr ⟨mem_univ i, rfl⟩
    have hsingle : w i * Real.exp (3 * q i) ≤ E (s.layer i) :=
      Finset.single_le_sum (f := fun j => w j * Real.exp (3 * q j))
        (fun j _ => mul_nonneg (w_pos nn hw j).le (Real.exp_pos _).le) hmem
    have hpow : M3 ^ (s.layer i - 1) ≤ M3 ^ 4 :=
      pow_le_pow_right₀ one_le_M3 (by omega)
    have h1 := hEk (s.layer i) hi1
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  -- Step 5: Lower bound `(3/2 * e) * exp (3 * (s.x i - 1/2)) ≤ w i * exp (3 * q i)`
  have hwi_lb : (3 / 2 : ℝ) * Real.exp 1 * Real.exp (3 * (s.x i - 1 / 2)) ≤ w i * Real.exp (3 * q i) := by
    have hwp := w_pos nn hw i
    have hq_lo : s.x i - 1 / 2 + 1 / (2 * w i) ≤ q i := by
      have h := w_mul_q_sub_left_ge_half nn edge hw hq i
      have h1 : 1 / (2 * w i) ≤ q i - (s.x i - 1 / 2) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * w i)]; linarith
      linarith
    have hexp_q : Real.exp (3 * (s.x i - 1 / 2)) * Real.exp (3 / (2 * w i)) ≤ Real.exp (3 * q i) := by
      rw [← Real.exp_add]
      have h3 : 3 * (1 / (2 * w i)) = 3 / (2 * w i) := by ring
      exact Real.exp_le_exp.mpr (by linarith)
    have he_trick : (3 / 2 : ℝ) * Real.exp 1 ≤ w i * Real.exp (3 / (2 * w i)) := by
      have h := Real.add_one_le_exp (3 / (2 * w i) - 1)
      have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg hwp.le (Real.exp_pos 1).le)
      have hrhs : w i * Real.exp 1 * Real.exp (3 / (2 * w i) - 1) = w i * Real.exp (3 / (2 * w i)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hlhs : w i * Real.exp 1 * (3 / (2 * w i) - 1 + 1) = (3 / 2 : ℝ) * Real.exp 1 := by
        field_simp; ring
      linarith
    have h1 := mul_le_mul_of_nonneg_right he_trick (Real.exp_pos (3 * (s.x i - 1 / 2))).le
    have h2 := mul_le_mul_of_nonneg_left hexp_q hwp.le
    nlinarith
  -- Step 6: Combine with `hoh` and `harmC_diff_ge_half_log` (square to avoid `rpow`!)
  have hxi_lo : (9103 / 4000 : ℝ) + (1 / 2 : ℝ) * Real.log (((N : ℝ) + 1) / 55) < s.x i - 1 / 2 := by
    have hl := harmC_diff_ge_half_log 54 N hN54
    have h55 : ((54 : ℕ) : ℝ) + 1 = 55 := by norm_num
    rw [h55] at hl; linarith
  have hsq_le : ((3 / 2 : ℝ) * Real.exp 1 * Real.exp (3 * (s.x i - 1 / 2))) ^ 2 ≤ ((N : ℝ) * M3 ^ 4) ^ 2 := by
    have hl_nn : 0 ≤ (3 / 2 : ℝ) * Real.exp 1 * Real.exp (3 * (s.x i - 1 / 2)) := by positivity
    nlinarith
  have hexp6 : Real.exp (27309 / 2000 : ℝ) * (((N : ℝ) + 1) / 55) ^ 3 <
      (Real.exp (3 * (s.x i - 1 / 2))) ^ 2 := by
    have hN1 : (0 : ℝ) < ((N : ℝ) + 1) / 55 := by positivity
    have hlhs : Real.exp (27309 / 2000 : ℝ) * (((N : ℝ) + 1) / 55) ^ 3 =
        Real.exp (27309 / 2000 + 3 * Real.log (((N : ℝ) + 1) / 55)) := by
      rw [Real.exp_add, show (3 : ℝ) * Real.log (((N : ℝ) + 1) / 55) =
        ((3 : ℕ) : ℝ) * Real.log (((N : ℝ) + 1) / 55) by norm_num, Real.exp_nat_mul, Real.exp_log hN1]
    have hrhs : (Real.exp (3 * (s.x i - 1 / 2))) ^ 2 = Real.exp (6 * (s.x i - 1 / 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hlhs, hrhs]
    exact Real.exp_lt_exp.mpr (by linarith)
  -- Monotonicity: `55^3 / 54^2 ≤ (N + 1)^3 / N^2` for `N ≥ 54`
  have hmono_N : (1 / (54 : ℝ) ^ 2) ≤ (((N : ℝ) + 1) / 55) ^ 3 / (N : ℝ) ^ 2 := by
    have hNr : (54 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN54
    have hd : 0 ≤ (N : ℝ) - 54 := by linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hrew : ((((N : ℝ) + 1) / 55) ^ 3) * (54 : ℝ) ^ 2 - 1 * (N : ℝ) ^ 2 =
        (((N : ℝ) - 54) * (8494200 + 314765 * ((N : ℝ) - 54) + 2916 * ((N : ℝ) - 54) ^ 2)) / 166375 := by
      ring
    have hnum : 0 ≤ ((N : ℝ) - 54) * (8494200 + 314765 * ((N : ℝ) - 54) + 2916 * ((N : ℝ) - 54) ^ 2) := by
      positivity
    linarith [div_nonneg hnum (by norm_num : (0 : ℝ) ≤ 166375)]
  -- Therefore `((3/2 * e) * exp (27309/4000))^2 < (54 * M3^4)^2`, hence `(3/2 * e) * exp (27309/4000) < 54 * M3^4`
  have hkey : (3 / 2 : ℝ) * Real.exp 1 * Real.exp (27309 / 4000 : ℝ) < 54 * M3 ^ 4 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : ((3 / 2 : ℝ) * Real.exp 1) ^ 2 * (Real.exp (27309 / 2000 : ℝ) * (((N : ℝ) + 1) / 55) ^ 3) <
        ((N : ℝ) * M3 ^ 4) ^ 2 := by
      have hpos_c : 0 < ((3 / 2 : ℝ) * Real.exp 1) ^ 2 := by positivity
      have hmul := mul_lt_mul_of_pos_left hexp6 hpos_c
      have hrew : ((3 / 2 : ℝ) * Real.exp 1 * Real.exp (3 * (s.x i - 1 / 2))) ^ 2 =
          ((3 / 2 : ℝ) * Real.exp 1) ^ 2 * (Real.exp (3 * (s.x i - 1 / 2))) ^ 2 := by ring
      linarith
    have h2 : ((3 / 2 : ℝ) * Real.exp 1) ^ 2 * Real.exp (27309 / 2000 : ℝ) * (1 / (54 : ℝ) ^ 2) <
        M3 ^ 8 := by
      have hdiv : ((3 / 2 : ℝ) * Real.exp 1) ^ 2 * Real.exp (27309 / 2000 : ℝ) *
          ((((N : ℝ) + 1) / 55) ^ 3 / (N : ℝ) ^ 2) < M3 ^ 8 := by
        have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)).mpr (by linarith :
          ((3 / 2 : ℝ) * Real.exp 1) ^ 2 * (Real.exp (27309 / 2000 : ℝ) * (((N : ℝ) + 1) / 55) ^ 3) <
          M3 ^ 8 * (N : ℝ) ^ 2)
        have hrew : ((3 / 2 : ℝ) * Real.exp 1) ^ 2 * (Real.exp (27309 / 2000 : ℝ) * (((N : ℝ) + 1) / 55) ^ 3) / (N : ℝ) ^ 2 =
            ((3 / 2 : ℝ) * Real.exp 1) ^ 2 * Real.exp (27309 / 2000 : ℝ) *
            ((((N : ℝ) + 1) / 55) ^ 3 / (N : ℝ) ^ 2) := by ring
        linarith
      have hc_nn : 0 ≤ ((3 / 2 : ℝ) * Real.exp 1) ^ 2 * Real.exp (27309 / 2000 : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hmono_N hc_nn
      linarith
    have hsq_lt : ((3 / 2 : ℝ) * Real.exp 1 * Real.exp (27309 / 4000 : ℝ)) ^ 2 < (54 * M3 ^ 4) ^ 2 := by
      have he2 : (Real.exp (27309 / 4000 : ℝ)) ^ 2 = Real.exp (27309 / 2000 : ℝ) := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
      have hmul := mul_lt_mul_of_pos_right h2 (by norm_num : (0 : ℝ) < (54 : ℝ) ^ 2)
      have hlhs : ((3 / 2 : ℝ) * Real.exp 1) ^ 2 * Real.exp (27309 / 2000 : ℝ) * (1 / (54 : ℝ) ^ 2) * (54 : ℝ) ^ 2 =
          ((3 / 2 : ℝ) * Real.exp 1 * Real.exp (27309 / 4000 : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, he2]; ring
      have hrhs : M3 ^ 8 * (54 : ℝ) ^ 2 = (54 * M3 ^ 4) ^ 2 := by ring
      linarith
    have hnn1 : 0 ≤ (3 / 2 : ℝ) * Real.exp 1 * Real.exp (27309 / 4000 : ℝ) := by positivity
    have hnn2 : 0 ≤ 54 * M3 ^ 4 := by have := one_le_M3; positivity
    nlinarith
  exact exp_bound_ge54_num hkey


/-! =========================================================================
    SECTION 6C: Adaptive Integer Moment-Profile DP Verifier & Soundness
    ========================================================================= -/

private def dpS : ℤ := 4096

private def quadLe (A B C D u : ℤ) : Bool :=
  let uD := u * D
  decide (C ≤ uD) && decide (A + B + C ≤ uD) &&
  (if A < 0 && 0 < B && B < -2 * A then decide (B * B - 4 * A * C ≤ (-4 * A) * uD) else true)

private def quadLt (A B C : ℤ) : Bool :=
  decide (C < 0) && decide (A + B + C < 0) &&
  (if A < 0 && 0 < B && B < -2 * A then decide (B * B - 4 * A * C < 0) else true)

private def evalGrid (U : List ℤ) (W_step : ℤ) (M : ℕ) (idx : ℤ) : ℤ :=
  if idx ≥ (M : ℤ) then 0
  else if idx < 0 then U.getD 0 0 + W_step * (-idx)
  else U.getD idx.toNat 0

private def checkL2Cand (N : ℕ) (z_num : ℤ) (G : ℕ) (x_num x_den u : ℤ) : Bool :=
  let A0 := ((N - 1 : ℕ) : ℤ) * (x_den - 2 * x_num) - x_den
  let Acap := ((N - 2 : ℕ) : ℤ) * (2 * x_den)
  let A := if A0 ≤ 0 then 0 else if A0 > Acap then Acap else A0
  let Gz : ℤ := (G : ℤ)
  if 2 * x_den * z_num ≥ Gz * (2 * x_num - x_den) then
    let diff := Gz * (2 * x_num + x_den) - 2 * x_den * z_num
    if diff ≤ 0 then decide (0 ≤ u)
    else decide (A * diff * dpS ≤ u * (4 * Gz * x_den * x_den))
  else
    let num := Gz * A + ((N - 2 : ℕ) : ℤ) * (Gz * (2 * x_num - x_den) - 2 * x_den * z_num)
    decide (num * dpS ≤ u * (2 * Gz * x_den))

private def allNat (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allNat k f && f k

private def checkNoninc (U : List ℤ) (M : ℕ) : Bool :=
  (U.length == M + 1) && (U.getD M 0 == 0) &&
  allNat M (fun m => decide (U.getD (m + 1) 0 ≤ U.getD m 0))

private def verifyL2 (U : List ℤ) (N : ℕ) (a_n b_n bD z_min : ℤ) (M G : ℕ) : Bool :=
  checkNoninc U M &&
  let Gz : ℤ := (G : ℤ)
  let stepS := dpS / Gz
  let p4 : ℤ := 2 - (N : ℤ)
  let q4 : ℤ := 2 * ((N - 1 : ℕ) : ℤ)
  allNat (M + 1) fun m =>
    let u := U.getD m 0
    let z_num := z_min + (m : ℤ)
    if b_n * 2 ≤ -bD then
      if z_num < 0 then decide (((N - 2 : ℕ) : ℤ) * (-z_num) * stepS ≤ u) else decide (0 ≤ u)
    else
      let p3 := 2 * z_num + Gz
      let q3 := 2 * Gz
      let p5 := 2 * ((N - 1 : ℕ) : ℤ) * z_num - Gz
      let q5 := 4 * Gz * ((N - 1 : ℕ) : ℤ)
      checkL2Cand N z_num G a_n bD u &&
      checkL2Cand N z_num G b_n bD u &&
      (if a_n * q3 ≤ p3 * bD && p3 * bD ≤ b_n * q3 then checkL2Cand N z_num G p3 q3 u else true) &&
      (if a_n * q4 ≤ p4 * bD && p4 * bD ≤ b_n * q4 then checkL2Cand N z_num G p4 q4 u else true) &&
      (if a_n * q5 ≤ p5 * bD && p5 * bD ≤ b_n * q5 && p5 * q3 ≤ p3 * q5 then checkL2Cand N z_num G p5 q5 u else true)

private def findMk (U : List ℤ) (z_min : ℤ) (M : ℕ) : ℕ → ℤ
  | 0 => if U.getD 0 0 > 0 then min (z_min + (M : ℤ)) (z_min + 1) else z_min
  | m + 1 =>
    if U.getD (m + 1) 0 > 0 then min (z_min + (M : ℤ)) (z_min + (m + 1 : ℤ) + 1)
    else findMk U z_min M m

private def verifyStep (U U' : List ℤ) (W_prev W_cap : ℕ) (M_k_num z_min : ℤ) (M G nsub : ℕ) : Bool :=
  checkNoninc U' M &&
  let halfS : ℤ := dpS / 2
  let fiveHalfS : ℤ := 5 * halfS
  let Gz : ℤ := (G : ℤ)
  let stepS := dpS / Gz
  let W_step := (W_prev : ℤ) * stepS
  let cap := (W_cap : ℤ) * stepS
  allNat (M + 1) fun m =>
    let u' := U'.getD m 0
    if m < M && decide (U'.getD (m + 1) 0 + cap ≤ u') then true
    else
      let um := U.getD m 0
      decide (0 ≤ u') && decide (um - halfS ≤ u') &&
      (allNat G fun j =>
        let va := evalGrid U W_step M ((m : ℤ) + (j : ℤ) - Gz)
        let vb := evalGrid U W_step M ((m : ℤ) + (j : ℤ) + 1 - Gz)
        let dv := vb - va
        let v0 := va - halfS
        quadLe dv (v0 + (j : ℤ) * dv) ((j : ℤ) * v0) Gz u') &&
      let zm := z_min + (m : ℤ)
      if zm < M_k_num then
        if nsub == 0 then
          allNat G fun j =>
            let va := evalGrid U W_step M ((m : ℤ) + (j : ℤ) - Gz)
            let vb := evalGrid U W_step M ((m : ℤ) + (j : ℤ) + 1 - Gz)
            let P0 := Gz * (va - um - fiveHalfS)
            let dP := Gz * (vb - va)
            let jz : ℤ := (j : ℤ)
            quadLe (dpS + dP) (2 * dpS * jz + P0 + jz * dP)
              (dpS * jz * jz + jz * P0 + Gz * Gz * (um - halfS)) (Gz * Gz) u'
        else
          let K := G * nsub
          let Kz : ℤ := (K : ℤ)
          let nsubz : ℤ := (nsub : ℤ)
          let dzN := (M_k_num - zm) * nsubz
          let subUnit := dpS / (2 * Kz)
          allNat G fun j =>
            let v0 := evalGrid U W_step M ((m : ℤ) + (j : ℤ) - Gz)
            let v1 := evalGrid U W_step M ((m : ℤ) + (j : ℤ) + 1 - Gz)
            let dv := v1 - v0
            let dP := Gz * dv
            allNat nsub fun q =>
              let r := j * nsub + q
              let vaN := nsubz * v0 + (q : ℤ) * dv
              let rz : ℤ := (r : ℤ)
              let r1z : ℤ := rz + 1
              let denAl := dzN + Kz - r1z
              let rhs := u' + (3 * rz + Kz) * subUnit
              let ok2a :=
                if r1z * denAl ≥ Kz * dzN then
                  decide (r1z * vaN ≤ rhs * (Kz * nsubz))
                else
                  decide (dzN * vaN ≤ rhs * (denAl * nsubz))
              if ok2a then true
              else
                let P0 := Gz * vaN - Kz * (um + fiveHalfS)
                quadLe (dpS + dP) (2 * dpS * rz + P0 + rz * dP)
                  (dpS * rz * rz + rz * P0 + Kz * Kz * (um - halfS)) (Kz * Kz) u'
      else true

private def verifyL2Final (U : List ℤ) (z_min : ℤ) (M G : ℕ) (tgtNum tgtDen : ℤ) : Bool :=
  let num := (tgtNum - tgtDen) * (G : ℤ) - z_min * tgtDen
  if num ≥ (M : ℤ) * tgtDen then true
  else if num < 0 then false
  else
    let k := (num / tgtDen).toNat
    let rem := num % tgtDen
    let v := (tgtDen - rem) * U.getD k 0 + (if k + 1 ≤ M then rem * U.getD (k + 1) 0 else 0)
    decide (2 * v < dpS * tgtDen)

private def verifyFinal (U : List ℤ) (z_min : ℤ) (M G : ℕ) (tgtNum tgtDen : ℤ) : Bool :=
  let Wcell := 2 * tgtDen
  let Gz : ℤ := (G : ℤ)
  let D := Gz * Wcell
  let y0 := (tgtNum - 2 * tgtDen) * 2 * Gz
  let ymid := (2 * tgtNum - 3 * tgtDen) * Gz
  let y1 := (tgtNum - tgtDen) * 2 * Gz
  if y0 < z_min * Wcell || y1 > (z_min + (M : ℤ)) * Wcell then false
  else
    let SW := dpS * Wcell
    allNat M fun k =>
      let za := (z_min + (k : ℤ)) * Wcell
      let zb := (z_min + (k : ℤ) + 1) * Wcell
      let uk := U.getD k 0
      let uk1 := U.getD (k + 1) 0
      let lo1 := max za y0
      let hi1 := min zb ymid
      let ok1 :=
        if lo1 ≤ hi1 then
          let ta := lo1 - y0
          let dt := hi1 - lo1
          let va := uk * (zb - lo1) + uk1 * (lo1 - za)
          let vb := uk * (zb - hi1) + uk1 * (hi1 - za)
          let dv := vb - va
          quadLt (2 * dt * dv) (2 * (ta * dv + dt * va) - SW * dt) (2 * ta * va - SW * (D + ta))
        else true
      let lo2 := max za ymid
      let hi2 := min zb y1
      let ok2 :=
        if lo2 ≤ hi2 then
          let v_lo := uk * (zb - lo2) + uk1 * (lo2 - za)
          let v_hi := uk * (zb - hi2) + uk1 * (hi2 - za)
          decide (v_lo * D < SW * (2 * D - (lo2 - y0))) &&
          decide (v_hi * D < SW * (2 * D - (hi2 - y0)))
        else true
      ok1 && ok2

private def verifyLayers (N : ℕ) (tgtNum tgtDen z_min : ℤ) (M G nsub : ℕ) (useC6 : Bool)
    (U : List ℤ) (W_prev : ℕ) (M_k_num : ℤ) (k : ℕ) (rem : ℕ) : List (List ℤ) → Bool
  | [] =>
    let W_cap : ℤ :=
      if useC6 then (if k == 3 then (N : ℤ) - 4 else (N : ℤ) - (k : ℤ) - 2)
      else (N : ℤ) - (k : ℤ) - 1
    verifyFinal U z_min M G tgtNum tgtDen && (decide (rem ≤ 1) || decide (W_cap ≤ 0))
  | U' :: rest =>
    if !verifyFinal U z_min M G tgtNum tgtDen then false
    else if rem ≤ 1 then true
    else
      let W_cap : ℤ :=
        if useC6 then (if k == 3 then (N : ℤ) - 4 else (N : ℤ) - (k : ℤ) - 2)
        else (N : ℤ) - (k : ℤ) - 1
      if W_cap ≤ 0 then true
      else
        verifyStep U U' W_prev W_cap.toNat M_k_num z_min M G nsub &&
        verifyLayers N tgtNum tgtDen z_min M G nsub useC6 U' W_cap.toNat (findMk U' z_min M M) (k + 1) (rem - 1) rest

private structure BinCert where
  a_n : ℤ
  b_n : ℤ
  bD : ℤ
  z_min : ℤ
  M : ℕ
  G : ℕ
  nsub : ℕ
  tabs : List (List ℤ)

private def verifyBin (N : ℕ) (tgtNum tgtDen : ℤ) (maxL : ℕ) (useC6 : Bool) (bc : BinCert) : Bool :=
  match bc.tabs with
  | [] => false
  | U2 :: rest =>
    (bc.bD > 0) && (bc.G > 0) && (dpS % (bc.G : ℤ) == 0) &&
    (bc.nsub == 0 || dpS % (2 * (bc.G : ℤ) * (bc.nsub : ℤ)) == 0) &&
    verifyL2 U2 N bc.a_n bc.b_n bc.bD bc.z_min bc.M bc.G &&
    verifyL2Final U2 bc.z_min bc.M bc.G tgtNum tgtDen &&
    let M_num : ℤ :=
      if bc.b_n * 2 ≤ -bc.bD then 0
      else -((-((2 * bc.b_n + bc.bD) * (bc.G : ℤ))) / (2 * bc.bD))
    verifyLayers N tgtNum tgtDen bc.z_min bc.M bc.G bc.nsub useC6 U2 (N - 2) M_num 3 (maxL - 2) rest

private def binsCoverAux (curN curD : ℤ) : List BinCert → Bool
  | [] => decide (2 * curN ≥ curD)
  | bc :: rest =>
    decide (bc.bD > 0) && decide (bc.a_n * curD ≤ curN * bc.bD) &&
    binsCoverAux bc.b_n bc.bD rest

private def verifyAdaptive (N : ℕ) (tgtNum tgtDen : ℤ) (maxL : ℕ) (useC6 : Bool) (bins : List BinCert) : Bool :=
  match bins with
  | [] => false
  | b0 :: rest =>
    decide (b0.bD > 0) && decide (2 * b0.b_n ≤ -b0.bD) &&
    binsCoverAux (-1) 2 rest &&
    bins.all (verifyBin N tgtNum tgtDen maxL useC6)

/-! ### Soundness helpers for `allNat`, `quadLe`, `quadLt`, `findMk`, `binsCoverAux` -/

private lemma allNat_true {n : ℕ} {f : ℕ → Bool} (h : allNat n f = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro k hk
    by_cases heq : k = n
    · rw [heq]; exact h.2
    · exact ih h.1 k (by omega)

private lemma quadLe_sound {A B C D u : ℤ} (h : quadLe A B C D u = true)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (A : ℝ) * s ^ 2 + (B : ℝ) * s + (C : ℝ) ≤ (u : ℝ) * (D : ℝ) := by
  unfold quadLe at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hC, hABC⟩, hV⟩
  have hCr : (C : ℝ) ≤ (u : ℝ) * (D : ℝ) := by exact_mod_cast hC
  have hABCr : (A : ℝ) + (B : ℝ) + (C : ℝ) ≤ (u : ℝ) * (D : ℝ) := by exact_mod_cast hABC
  by_cases hA : (0 : ℤ) ≤ A
  · have hAr : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hid : (A : ℝ) * s ^ 2 + (B : ℝ) * s + (C : ℝ) =
        (1 - s) * (C : ℝ) + s * ((A : ℝ) + (B : ℝ) + (C : ℝ)) - (A : ℝ) * (s * (1 - s)) := by ring
    have hnn : 0 ≤ (A : ℝ) * (s * (1 - s)) := mul_nonneg hAr (mul_nonneg hs0 (by linarith))
    by_cases hs : s = 0
    · subst hs; linarith
    · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      nlinarith
  · push Not at hA
    have hAr : (A : ℝ) < 0 := by exact_mod_cast hA
    by_cases hB0 : B ≤ 0
    · have hBr : (B : ℝ) ≤ 0 := by exact_mod_cast hB0
      nlinarith
    · push Not at hB0
      by_cases hBhi : -2 * A ≤ B
      · have hBhir : -2 * (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBhi
        have hdiff : ((A : ℝ) + (B : ℝ) + (C : ℝ)) - ((A : ℝ) * s ^ 2 + (B : ℝ) * s + (C : ℝ)) =
            (1 - s) * ((A : ℝ) * (1 + s) + (B : ℝ)) := by ring
        have hge : 0 ≤ (A : ℝ) * (1 + s) + (B : ℝ) := by nlinarith
        have hprod : 0 ≤ (1 - s) * ((A : ℝ) * (1 + s) + (B : ℝ)) := mul_nonneg (by linarith) hge
        linarith
      · push Not at hBhi
        simp only [hA, hB0, hBhi, and_self, ↓reduceIte, decide_eq_true_eq] at hV
        have hVr : (B : ℝ) ^ 2 - 4 * (A : ℝ) * (C : ℝ) ≤ (-4 * (A : ℝ)) * ((u : ℝ) * (D : ℝ)) := by
          have : ((B * B - 4 * A * C : ℤ) : ℝ) ≤ (((-4 * A) * (u * D) : ℤ) : ℝ) := by exact_mod_cast hV
          push_cast at this; linarith
        have hsq : 0 ≤ (2 * (A : ℝ) * s + (B : ℝ)) ^ 2 := sq_nonneg _
        have hid : 4 * (A : ℝ) * ((A : ℝ) * s ^ 2 + (B : ℝ) * s + (C : ℝ) - (u : ℝ) * (D : ℝ)) =
            (2 * (A : ℝ) * s + (B : ℝ)) ^ 2 - ((B : ℝ) ^ 2 - 4 * (A : ℝ) * (C : ℝ) - (-4 * (A : ℝ)) * ((u : ℝ) * (D : ℝ))) := by
          ring
        nlinarith

private lemma quadLt_sound {A B C : ℤ} (h : quadLt A B C = true)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (A : ℝ) * s ^ 2 + (B : ℝ) * s + (C : ℝ) < 0 := by
  unfold quadLt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hC, hABC⟩, hV⟩
  have hCr : (C : ℝ) < 0 := by exact_mod_cast hC
  have hABCr : (A : ℝ) + (B : ℝ) + (C : ℝ) < 0 := by exact_mod_cast hABC
  by_cases hA : (0 : ℤ) ≤ A
  · have hAr : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hid : (A : ℝ) * s ^ 2 + (B : ℝ) * s + (C : ℝ) =
        (1 - s) * (C : ℝ) + s * ((A : ℝ) + (B : ℝ) + (C : ℝ)) - (A : ℝ) * (s * (1 - s)) := by ring
    have hnn : 0 ≤ (A : ℝ) * (s * (1 - s)) := mul_nonneg hAr (mul_nonneg hs0 (by linarith))
    by_cases hs : s = 0
    · subst hs; linarith
    · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      nlinarith
  · push Not at hA
    have hAr : (A : ℝ) < 0 := by exact_mod_cast hA
    by_cases hB0 : B ≤ 0
    · have hBr : (B : ℝ) ≤ 0 := by exact_mod_cast hB0
      nlinarith
    · push Not at hB0
      by_cases hBhi : -2 * A ≤ B
      · have hBhir : -2 * (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBhi
        have hdiff : ((A : ℝ) + (B : ℝ) + (C : ℝ)) - ((A : ℝ) * s ^ 2 + (B : ℝ) * s + (C : ℝ)) =
            (1 - s) * ((A : ℝ) * (1 + s) + (B : ℝ)) := by ring
        have hge : 0 ≤ (A : ℝ) * (1 + s) + (B : ℝ) := by nlinarith
        have hprod : 0 ≤ (1 - s) * ((A : ℝ) * (1 + s) + (B : ℝ)) := mul_nonneg (by linarith) hge
        linarith
      · push Not at hBhi
        simp only [hA, hB0, hBhi, and_self, ↓reduceIte, decide_eq_true_eq] at hV
        have hVr : (B : ℝ) ^ 2 - 4 * (A : ℝ) * (C : ℝ) < 0 := by
          have : ((B * B - 4 * A * C : ℤ) : ℝ) < 0 := by exact_mod_cast hV
          push_cast at this; linarith
        have hsq : 0 ≤ (2 * (A : ℝ) * s + (B : ℝ)) ^ 2 := sq_nonneg _
        have hid : 4 * (A : ℝ) * ((A : ℝ) * s ^ 2 + (B : ℝ) * s + (C : ℝ)) =
            (2 * (A : ℝ) * s + (B : ℝ)) ^ 2 - ((B : ℝ) ^ 2 - 4 * (A : ℝ) * (C : ℝ)) := by ring
        nlinarith

private lemma findMk_zero (U : List ℤ) (z_min : ℤ) (M : ℕ) (hM0 : U.getD M 0 = 0)
    (hnoninc : ∀ m < M, U.getD (m + 1) 0 ≤ U.getD m 0) :
    ∀ k ≤ M, (∀ j, k < j → j ≤ M → U.getD j 0 ≤ 0) →
      ∃ m : ℕ, m ≤ M ∧ findMk U z_min M k = z_min + (m : ℤ) ∧ U.getD m 0 ≤ 0 := by
  intro k
  induction k with
  | zero =>
    intro _ hall
    unfold findMk
    split_ifs with h0
    · by_cases hM : M = 0
      · subst hM; rw [hM0] at h0; omega
      · refine ⟨1, by omega, ?_, hall 1 (by omega) (by omega)⟩
        have : (1 : ℤ) ≤ (M : ℤ) := by omega
        omega
    · refine ⟨0, Nat.zero_le M, by ring, by omega⟩
  | succ k ih =>
    intro hkM hall
    unfold findMk
    split_ifs with h1
    · by_cases hlt : k + 1 < M
      · refine ⟨k + 2, by omega, ?_, hall (k + 2) (by omega) (by omega)⟩
        have : (k + 1 : ℤ) + 1 ≤ (M : ℤ) := by omega
        omega
      · have heq : k + 1 = M := by omega
        rw [heq, hM0] at h1; omega
    · refine ih (by omega) fun j hj1 hj2 => ?_
      by_cases hj : j = k + 1
      · rw [hj]; omega
      · exact hall j (by omega) hj2

private lemma binsCoverAux_mem {curN curD : ℤ} (hcurD : 0 < curD) {rest : List BinCert}
    (hcov : binsCoverAux curN curD rest = true) {x0 : ℝ}
    (hlo : (curN : ℝ) / (curD : ℝ) ≤ x0) (hhi : x0 < 1 / 2) :
    ∃ bc ∈ rest, 0 < bc.bD ∧ (bc.a_n : ℝ) / (bc.bD : ℝ) ≤ x0 ∧ x0 ≤ (bc.b_n : ℝ) / (bc.bD : ℝ) := by
  induction rest generalizing curN curD with
  | nil =>
    simp only [binsCoverAux, decide_eq_true_eq] at hcov
    have hcurD' : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hge : (1 / 2 : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
      have hcr : (curD : ℝ) ≤ 2 * (curN : ℝ) := by exact_mod_cast hcov
      rw [le_div_iff₀ hcurD']; linarith
    linarith
  | cons bc tl ih =>
    simp only [binsCoverAux, Bool.and_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with ⟨⟨hbD, hale⟩, htl⟩
    have hbD' : (0 : ℝ) < (bc.bD : ℝ) := by exact_mod_cast hbD
    have hcurD' : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have ha_le : (bc.a_n : ℝ) / (bc.bD : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
      rw [div_le_div_iff₀ hbD' hcurD']; exact_mod_cast hale
    by_cases hx : x0 ≤ (bc.b_n : ℝ) / (bc.bD : ℝ)
    · exact ⟨bc, List.mem_cons_self, hbD, le_trans ha_le hlo, hx⟩
    · push Not at hx
      obtain ⟨bc', hmem, h1, h2, h3⟩ := ih hbD htl hx.le
      exact ⟨bc', List.mem_cons_of_mem _ hmem, h1, h2, h3⟩

/-! ### Moment-profile `Lprof` and its static inequalities -/

private noncomputable def Lprof {N : ℕ} (s : Stack N) (w q : Fin N → ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = k), w u * max 0 (q u - z)

private lemma Lprof_nonneg {N : ℕ} {s : Stack N} {f : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k) (hw : ∀ j, w j = 1 + ∑ k, f k j) (k : ℕ) (z : ℝ) :
    0 ≤ Lprof s w q k z :=
  Finset.sum_nonneg fun u _ => mul_nonneg (w_pos nn hw u).le (le_max_left _ _)

private lemma Lprof_anti {N : ℕ} {s : Stack N} {f : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k) (hw : ∀ j, w j = 1 + ∑ k, f k j) (k : ℕ) {z1 z2 : ℝ} (h : z1 ≤ z2) :
    Lprof s w q k z2 ≤ Lprof s w q k z1 :=
  Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith)) (w_pos nn hw u).le

private lemma Lprof_slope {N : ℕ} {s : Stack N} {f : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k) (hw : ∀ j, w j = 1 + ∑ k, f k j) (k : ℕ) {z1 z2 : ℝ} (h : z1 ≤ z2) :
    Lprof s w q k z1 ≤ Lprof s w q k z2 +
      (∑ u ∈ univ.filter (fun u : Fin N => s.layer u = k), w u) * (z2 - z1) := by
  unfold Lprof
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  have hwp := (w_pos nn hw u).le
  have hm : max 0 (q u - z1) ≤ max 0 (q u - z2) + (z2 - z1) := by
    rcases le_total 0 (q u - z1) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total 0 (q u - z2) with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; linarith
    · rw [max_eq_left h1]; linarith [le_max_left (0 : ℝ) (q u - z2)]
  calc w u * max 0 (q u - z1) ≤ w u * (max 0 (q u - z2) + (z2 - z1)) :=
        mul_le_mul_of_nonneg_left hm hwp
    _ = w u * max 0 (q u - z2) + w u * (z2 - z1) := by ring

private lemma Lprof_le_lerp {N : ℕ} {s : Stack N} {f : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k) (hw : ∀ j, w j = 1 + ∑ k, f k j) (k : ℕ)
    {z1 z2 θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Lprof s w q k ((1 - θ) * z1 + θ * z2) ≤ (1 - θ) * Lprof s w q k z1 + θ * Lprof s w q k z2 := by
  unfold Lprof
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  have hwp := (w_pos nn hw u).le
  have hconv : max 0 (q u - ((1 - θ) * z1 + θ * z2)) ≤
      (1 - θ) * max 0 (q u - z1) + θ * max 0 (q u - z2) := by
    have ha : (0 : ℝ) ≤ (1 - θ) * max 0 (q u - z1) + θ * max 0 (q u - z2) :=
      add_nonneg (mul_nonneg (by linarith) (le_max_left _ _)) (mul_nonneg h0 (le_max_left _ _))
    have hb : q u - ((1 - θ) * z1 + θ * z2) ≤ (1 - θ) * max 0 (q u - z1) + θ * max 0 (q u - z2) := by
      have h1' : (1 - θ) * (q u - z1) ≤ (1 - θ) * max 0 (q u - z1) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
      have h2' : θ * (q u - z2) ≤ θ * max 0 (q u - z2) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) h0
      linarith
    exact max_le ha hb
  calc w u * max 0 (q u - ((1 - θ) * z1 + θ * z2))
      ≤ w u * ((1 - θ) * max 0 (q u - z1) + θ * max 0 (q u - z2)) :=
        mul_le_mul_of_nonneg_left hconv hwp
    _ = (1 - θ) * (w u * max 0 (q u - z1)) + θ * (w u * max 0 (q u - z2)) := by ring

private lemma q_le_of_Lprof_nonpos {N : ℕ} {s : Stack N} {f : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k) (hw : ∀ j, w j = 1 + ∑ k, f k j) {k : ℕ} {z : ℝ}
    (hz : Lprof s w q k z ≤ 0) {u : Fin N} (hu : s.layer u = k) : q u ≤ z := by
  have hmem : u ∈ univ.filter (fun v : Fin N => s.layer v = k) := mem_filter.mpr ⟨mem_univ u, hu⟩
  have hterm : w u * max 0 (q u - z) ≤ Lprof s w q k z := by
    unfold Lprof
    exact Finset.single_le_sum (f := fun v => w v * max 0 (q v - z))
      (fun v _ => mul_nonneg (w_pos nn hw v).le (le_max_left _ _)) hmem
  have hwp := w_pos nn hw u
  have hmax : max 0 (q u - z) ≤ 0 := by nlinarith
  linarith [le_max_right (0 : ℝ) (q u - z)]

private lemma Lprof_le_evalGrid {N : ℕ} {s : Stack N} {f : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k) (hw : ∀ j, w j = 1 + ∑ k, f k j) {k M G W_prev : ℕ}
    (hG : 0 < G) (hdiv : dpS % (G : ℤ) = 0) {z_min : ℤ} {U : List ℤ}
    (hUM : U.getD M 0 = 0)
    (hW : ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = k), w u ≤ (W_prev : ℝ))
    (hgrid : ∀ m ≤ M, Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) ≤ (U.getD m 0 : ℝ) / (dpS : ℝ))
    (idx : ℤ) :
    Lprof s w q k (((z_min + idx : ℤ) : ℝ) / (G : ℝ)) ≤
      (evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M idx : ℝ) / (dpS : ℝ) := by
  have hGp : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hSp : (0 : ℝ) < (dpS : ℝ) := by norm_num [dpS]
  unfold evalGrid
  split_ifs with hhi hlo
  · have hle : ((z_min + (M : ℤ) : ℤ) : ℝ) / (G : ℝ) ≤ ((z_min + idx : ℤ) : ℝ) / (G : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : z_min + (M : ℤ) ≤ z_min + idx)) hGp.le
    have h1 := Lprof_anti (s := s) (q := q) nn hw k hle
    have h2 := hgrid M le_rfl
    rw [hUM] at h2; simpa using le_trans h1 h2
  · have hle : ((z_min + idx : ℤ) : ℝ) / (G : ℝ) ≤ ((z_min : ℤ) : ℝ) / (G : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : z_min + idx ≤ z_min)) hGp.le
    have h1 := Lprof_slope (s := s) (q := q) nn hw k hle
    have h0 := hgrid 0 (Nat.zero_le M)
    simp only [Nat.cast_zero, add_zero] at h0
    have hdiff : ((z_min : ℤ) : ℝ) / (G : ℝ) - ((z_min + idx : ℤ) : ℝ) / (G : ℝ) = (-idx : ℝ) / (G : ℝ) := by
      push_cast; ring
    have hidx_r : (idx : ℝ) < 0 := by exact_mod_cast hlo
    have hdiff_nn : 0 ≤ (-idx : ℝ) / (G : ℝ) := div_nonneg (by linarith) hGp.le
    have hstep_eq : ((dpS / (G : ℤ) : ℤ) : ℝ) * (G : ℝ) = (dpS : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel_of_emod_eq_zero hdiv
    have hrhs : (((U.getD 0 0 + (W_prev : ℤ) * (dpS / (G : ℤ)) * -idx : ℤ) : ℝ)) / (dpS : ℝ) =
        (U.getD 0 0 : ℝ) / (dpS : ℝ) + (W_prev : ℝ) * ((-idx : ℝ) / (G : ℝ)) := by
      push_cast
      have hGne : (G : ℝ) ≠ 0 := hGp.ne'
      have hSne : (dpS : ℝ) ≠ 0 := hSp.ne'
      have hnum : ((U.getD 0 0 : ℝ) + (W_prev : ℝ) * ((dpS / (G : ℤ) : ℤ) : ℝ) * -(idx : ℝ)) * (G : ℝ) =
          (U.getD 0 0 : ℝ) * (G : ℝ) + (dpS : ℝ) * ((W_prev : ℝ) * -(idx : ℝ)) := by
        linear_combination (W_prev : ℝ) * (-(idx : ℝ)) * hstep_eq
      rw [div_eq_iff hSne, add_mul, div_mul_cancel₀ _ hSne]
      have hGeq : ((U.getD 0 0 : ℝ) + (W_prev : ℝ) * ((dpS / (G : ℤ) : ℤ) : ℝ) * -(idx : ℝ)) * (G : ℝ) =
          ((U.getD 0 0 : ℝ) + (W_prev : ℝ) * (-(idx : ℝ) / (G : ℝ)) * (dpS : ℝ)) * (G : ℝ) := by
        rw [hnum]; field_simp
      exact mul_right_cancel₀ hGne hGeq
    rw [hdiff] at h1
    rw [hrhs]
    have hWmul := mul_le_mul_of_nonneg_right hW hdiff_nn
    linarith
  · push Not at hhi hlo
    have hnat : (idx.toNat : ℤ) = idx := Int.toNat_of_nonneg hlo
    have hle : idx.toNat ≤ M := by omega
    have hg := hgrid idx.toNat hle
    rwa [hnat] at hg

/-! ### Layer-2 model bound (`L2Model`) and `verifyL2_sound` -/

private noncomputable def L2Model (N : ℕ) (x0 z : ℝ) : ℝ :=
  let A := min ((N : ℝ) - 2) (max 0 (((N : ℝ) - 1) * (1 / 2 - x0) - 1 / 2))
  if x0 - 1 / 2 ≤ z then A * max 0 (x0 + 1 / 2 - z)
  else A + ((N : ℝ) - 2) * (x0 - 1 / 2 - z)

private lemma L2_point_bound {N N_hi : ℕ} (hN_le : N ≤ N_hi) {s : Stack N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hB2 : 2 ≤ (univ.filter fun k : Fin N => s.layer k = 1).card) :
    ∃ x0 : ℝ, x0 < 1 / 2 ∧
      (∀ u, s.layer u = 2 → q u ≤ x0 + 1 / 2) ∧
      (x0 ≤ -1 / 2 → ∀ z, Lprof s w q 2 z ≤ ((N_hi : ℝ) - 2) * max 0 (-z)) ∧
      (∀ z, Lprof s w q 2 z ≤ L2Model N_hi x0 z) := by
  set L1 := univ.filter fun k : Fin N => s.layer k = 1
  set L2 := univ.filter fun k : Fin N => s.layer k = 2
  have hL1ne : L1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨bB, hbB_mem, hbB_max⟩ := Finset.exists_max_image L1 s.x hL1ne
  have hbB1 : s.layer bB = 1 := (mem_filter.mp hbB_mem).2
  set x0 : ℝ := s.x bB
  have hx0_lt : x0 < 1 / 2 := x_lt_half_of_layer1 nn edge hw hq floor hbB1
  have hsum2_le : ∑ j ∈ L2, w j ≤ (N_hi : ℝ) - 2 := by
    have hsum := sum_layer_w valid edge hw wt 2 (by omega)
    have hdisj : Disjoint L1 (univ.filter fun j : Fin N => 2 ≤ s.layer j) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    have hcard : L1.card + (univ.filter fun j : Fin N => 2 ≤ s.layer j).card ≤ N := by
      have := Finset.card_le_univ (L1 ∪ univ.filter fun j : Fin N => 2 ≤ s.layer j)
      rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this; exact this
    have hle : ((univ.filter fun j : Fin N => 2 ≤ s.layer j).card : ℝ) ≤ (N_hi : ℝ) - 2 := by
      have : (univ.filter fun j : Fin N => 2 ≤ s.layer j).card + 2 ≤ N_hi := by omega
      have : ((univ.filter fun j : Fin N => 2 ≤ s.layer j).card : ℝ) + 2 ≤ (N_hi : ℝ) := by exact_mod_cast this
      linarith
    change ∑ j ∈ L2, w j = _ at hsum; linarith
  have hq_ub : ∀ u, s.layer u = 2 → q u ≤ x0 + 1 / 2 := by
    intro u hu2
    have hle : w u * q u ≤ w u * (x0 + 1 / 2) := by
      rw [← mom u (by omega), ← wt u (by omega), Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hfb : f u b = 0
      · simp [hfb]
      · have hb1 : s.layer b = 1 := by have := (edge u b hfb).1; omega
        have hxb : s.x b ≤ x0 := hbB_max b (mem_filter.mpr ⟨mem_univ b, hb1⟩)
        exact mul_le_mul_of_nonneg_left (by linarith [(edge u b hfb).2.2.2]) (nn u b)
    exact le_of_mul_le_mul_left hle (w_pos nn hw u)
  -- Core bound for `z ≥ x0 - 1/2`
  have hge_bound : ∀ z, x0 - 1 / 2 ≤ z →
      Lprof s w q 2 z ≤ min ((N_hi : ℝ) - 2) (max 0 (((N_hi : ℝ) - 1) * (1 / 2 - x0) - 1 / 2)) *
        max 0 (x0 + 1 / 2 - z) := by
    intro z hz
    by_cases hhi : x0 + 1 / 2 ≤ z
    · have hzero : Lprof s w q 2 z = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hqu := hq_ub u (mem_filter.mp hu).2
        rw [max_eq_left (by linarith), mul_zero]
      rw [hzero, max_eq_left (a := (0 : ℝ)) (b := x0 + 1 / 2 - z) (by linarith), mul_zero]
    · push Not at hhi
      set θ : ℝ := x0 + 1 / 2 - z
      have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
      have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
      rw [max_eq_right hθ0]
      set S := L2.filter fun u => z < q u
      have hL2_S : Lprof s w q 2 z = ∑ u ∈ S, w u * (q u - z) := by
        unfold Lprof
        rw [← Finset.sum_subset (Finset.filter_subset (fun u => z < q u) L2)]
        · refine Finset.sum_congr rfl fun u hu => ?_
          rw [max_eq_right (by linarith [(mem_filter.mp hu).2])]
        · intro u hu hnot
          simp only [mem_filter, hu, true_and, not_lt] at hnot
          rw [max_eq_left (by linarith), mul_zero]
      -- Drop all `b ≠ bB` since `s.x b ≤ x0 - 1`, hence `p u b ≤ x0 - 1/2 ≤ z`
      have hdrop : Lprof s w q 2 z ≤ ∑ u ∈ S, f u bB * (p u bB - z) := by
        rw [hL2_S]
        refine Finset.sum_le_sum fun u hu => ?_
        have hu2 : s.layer u = 2 := (mem_filter.mp (mem_filter.mp hu).1).2
        have hrew : w u * (q u - z) = ∑ b : Fin N, f u b * (p u b - z) := by
          rw [mul_sub, ← mom u (by omega), ← wt u (by omega), Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hrew, ← Finset.add_sum_erase _ _ (mem_univ bB)]
        have hrest : ∑ b ∈ univ.erase bB, f u b * (p u b - z) ≤ 0 := by
          refine Finset.sum_nonpos fun b hb => ?_
          by_cases hfb : f u b = 0
          · simp [hfb]
          · have hb1 : s.layer b = 1 := by have := (edge u b hfb).1; omega
            have hne : b ≠ bB := (mem_erase.mp hb).1
            have hxb_le : s.x b ≤ x0 := hbB_max b (mem_filter.mpr ⟨mem_univ b, hb1⟩)
            have hsp := valid.2 b bB hne (by rw [hb1, hbB1])
            rw [abs_of_nonpos (sub_nonpos.mpr hxb_le)] at hsp
            have hp : p u b ≤ z := by linarith [(edge u b hfb).2.2.2]
            exact mul_nonpos_of_nonneg_of_nonpos (nn u b) (by linarith)
        linarith
      set F : ℝ := ∑ u ∈ S, f u bB
      set MS : ℝ := ∑ u ∈ S, f u bB * p u bB
      set WB : ℝ := ∑ u ∈ L2, f u bB
      have hF_nn : 0 ≤ F := Finset.sum_nonneg fun u _ => nn u bB
      have hF_le_WB : F ≤ WB :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => nn u bB
      have hWB_le : WB ≤ (N_hi : ℝ) - 2 := by
        have h1 : WB ≤ ∑ u ∈ L2, w u := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu2 : s.layer u = 2 := (mem_filter.mp hu).2
          rw [← wt u (by omega)]
          exact Finset.single_le_sum (fun b _ => nn u b) (mem_univ bB)
        linarith
      have hF_le : F ≤ (N_hi : ℝ) - 2 := le_trans hF_le_WB hWB_le
      have hMS_sub : ∑ u ∈ S, f u bB * (p u bB - z) = MS - F * z := by
        dsimp [MS, F]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      -- Bound 1: `MS - F * z ≤ F * θ`
      have hb1 : MS - F * z ≤ F * θ := by
        rw [← hMS_sub]; dsimp [F, θ]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hfu : f u bB = 0
        · simp [hfu]
        · exact mul_le_mul_of_nonneg_left (by linarith [(edge u bB hfu).2.2.2]) (nn u bB)
      -- Bound 2: `MS - F * z ≤ (N_hi - 1) * (1/2 - x0) - 1/2 - F * (1 - θ)`
      have hb2 : MS - F * z ≤ ((N_hi : ℝ) - 1) * (1 / 2 - x0) - 1 / 2 - F * (1 - θ) := by
        have hbal : x0 + ∑ u ∈ L2, f u bB * p u bB ≤ 0 := by
          have hq0 := floor bB hbB1
          have hw0 := w_pos nn hw bB
          have h1 : x0 + ∑ u : Fin N, f u bB * p u bB ≤ 0 := by
            have := hq bB; nlinarith
          have hsub : ∑ u ∈ L2, f u bB * p u bB = ∑ u : Fin N, f u bB * p u bB := by
            refine Finset.sum_subset (Finset.filter_subset _ _) ?_
            intro u _ hu
            simp only [L2, mem_filter, mem_univ, true_and] at hu
            by_contra hne
            have hfu : f u bB ≠ 0 := fun h0 => hne (by simp [h0])
            have := (edge u bB hfu).1; omega
          linarith
        have hsplit : ∑ u ∈ L2, f u bB * p u bB = MS + ∑ u ∈ L2 \ S, f u bB * p u bB := by
          dsimp [MS]; exact (Finset.sum_sdiff (Finset.filter_subset (fun u => z < q u) L2)).symm.trans (add_comm _ _)
        have hrest_lb : (WB - F) * (x0 - 1 / 2) ≤ ∑ u ∈ L2 \ S, f u bB * p u bB := by
          have hcard_f : ∑ u ∈ L2 \ S, f u bB = WB - F := by
            have := Finset.sum_sdiff (Finset.filter_subset (fun u => z < q u) L2) (f := fun u => f u bB)
            dsimp [WB, F]; linarith
          rw [← hcard_f, Finset.sum_mul]
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hfu : f u bB = 0
          · simp [hfu]
          · exact mul_le_mul_of_nonneg_left (edge u bB hfu).2.2.1 (nn u bB)
        have hWB_mono : WB * (1 / 2 - x0) ≤ ((N_hi : ℝ) - 2) * (1 / 2 - x0) :=
          mul_le_mul_of_nonneg_right hWB_le (by linarith)
        dsimp [θ]; linarith
      -- Convex combination `(1 - θ) * hb1 + θ * hb2` cancels `F`!
      have hA2 : MS - F * z ≤ (((N_hi : ℝ) - 1) * (1 / 2 - x0) - 1 / 2) * θ := by
        have h1 := mul_le_mul_of_nonneg_left hb1 (by linarith : 0 ≤ 1 - θ)
        have h2 := mul_le_mul_of_nonneg_left hb2 hθ0
        nlinarith
      have hA1 : MS - F * z ≤ ((N_hi : ℝ) - 2) * θ := by
        have := mul_le_mul_of_nonneg_right hF_le hθ0; linarith
      have h0_le : 0 ≤ Lprof s w q 2 z := Lprof_nonneg nn hw 2 z
      have hle_min : Lprof s w q 2 z ≤ min ((N_hi : ℝ) - 2) (max 0 (((N_hi : ℝ) - 1) * (1 / 2 - x0) - 1 / 2)) * θ := by
        rw [min_mul_of_nonneg _ _ hθ0]
        refine le_min (by linarith) ?_
        rw [max_mul_of_nonneg _ _ hθ0, zero_mul]
        rcases le_total 0 ((((N_hi : ℝ) - 1) * (1 / 2 - x0) - 1 / 2) * θ) with hp | hp
        · rw [max_eq_right hp]; linarith
        · rw [max_eq_left hp]; linarith [h0_le]
      exact hle_min
  refine ⟨x0, hx0_lt, hq_ub, ?_, ?_⟩
  · intro hx0_le z
    have hq0 : ∀ u ∈ L2, q u ≤ 0 := fun u hu => by linarith [hq_ub u (mem_filter.mp hu).2]
    calc Lprof s w q 2 z ≤ ∑ u ∈ L2, w u * max 0 (-z) := by
          refine Finset.sum_le_sum fun u hu =>
            mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith [hq0 u hu])) (w_pos nn hw u).le
      _ = (∑ u ∈ L2, w u) * max 0 (-z) := by rw [← Finset.sum_mul]
      _ ≤ ((N_hi : ℝ) - 2) * max 0 (-z) := mul_le_mul_of_nonneg_right hsum2_le (le_max_left _ _)
  · intro z
    unfold L2Model
    dsimp only
    split_ifs with hz
    · exact hge_bound z hz
    · push Not at hz
      have hslope := Lprof_slope (s := s) (q := q) nn hw 2 hz.le
      have hbd := hge_bound (x0 - 1 / 2) le_rfl
      have hmax1 : max (0 : ℝ) (x0 + 1 / 2 - (x0 - 1 / 2)) = 1 := by
        rw [show x0 + 1 / 2 - (x0 - 1 / 2) = 1 by ring]; norm_num
      rw [hmax1, mul_one] at hbd
      have hWmul := mul_le_mul_of_nonneg_right hsum2_le (by linarith : 0 ≤ x0 - 1 / 2 - z)
      linarith

private lemma checkL2Cand_sound {N : ℕ} (hN2 : 2 ≤ N) {z_num x_num x_den u : ℤ} {G : ℕ}
    (hG : 0 < G) (hxD : 0 < x_den)
    (hok : checkL2Cand N z_num G x_num x_den u = true) :
    L2Model N ((x_num : ℝ) / (x_den : ℝ)) ((z_num : ℝ) / (G : ℝ)) ≤ (u : ℝ) / (dpS : ℝ) := by
  have hGp : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hxDp : (0 : ℝ) < (x_den : ℝ) := by exact_mod_cast hxD
  have hSp : (0 : ℝ) < (dpS : ℝ) := by norm_num [dpS]
  unfold checkL2Cand at hok
  dsimp only at hok
  set A0 : ℤ := ((N - 1 : ℕ) : ℤ) * (x_den - 2 * x_num) - x_den
  set Acap : ℤ := ((N - 2 : ℕ) : ℤ) * (2 * x_den)
  set Aint : ℤ := if A0 ≤ 0 then 0 else if A0 > Acap then Acap else A0
  have hA_eq : min ((N : ℝ) - 2) (max 0 (((N : ℝ) - 1) * (1 / 2 - (x_num : ℝ) / (x_den : ℝ)) - 1 / 2)) =
      (Aint : ℝ) / (2 * (x_den : ℝ)) := by
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hN2' : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub hN2]; simp
    have hA0r : ((N : ℝ) - 1) * (1 / 2 - (x_num : ℝ) / (x_den : ℝ)) - 1 / 2 = (A0 : ℝ) / (2 * (x_den : ℝ)) := by
      dsimp [A0]; push_cast; rw [hN1]; field_simp
    have hAcapr : (N : ℝ) - 2 = (Acap : ℝ) / (2 * (x_den : ℝ)) := by
      dsimp [Acap]; push_cast; rw [hN2']; field_simp
    rw [hA0r, hAcapr]
    dsimp [Aint]
    split_ifs with h1 h2
    · have h1r : (A0 : ℝ) ≤ 0 := by exact_mod_cast h1
      have hcap_nn : (0 : ℝ) ≤ (Acap : ℝ) / (2 * (x_den : ℝ)) := by
        rw [← hAcapr]
        have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h1r (by positivity)), min_eq_right hcap_nn]; simp
    · push Not at h1
      have h1r : (0 : ℝ) < (A0 : ℝ) := by exact_mod_cast h1
      have h2r : (Acap : ℝ) < (A0 : ℝ) := by exact_mod_cast h2
      rw [max_eq_right (div_nonneg h1r.le (by positivity)),
        min_eq_left (div_le_div_of_nonneg_right h2r.le (by positivity))]
    · push Not at h1 h2
      have h1r : (0 : ℝ) < (A0 : ℝ) := by exact_mod_cast h1
      have h2r : (A0 : ℝ) ≤ (Acap : ℝ) := by exact_mod_cast h2
      rw [max_eq_right (div_nonneg h1r.le (by positivity)),
        min_eq_right (div_le_div_of_nonneg_right h2r (by positivity))]
  unfold L2Model; dsimp only; rw [hA_eq]
  split_ifs at hok with hge hdiff
  · have hger : (x_num : ℝ) / (x_den : ℝ) - 1 / 2 ≤ (z_num : ℝ) / (G : ℝ) := by
      have : (G : ℝ) * (2 * (x_num : ℝ) - (x_den : ℝ)) ≤ 2 * (x_den : ℝ) * (z_num : ℝ) := by exact_mod_cast hge
      have hrew : (z_num : ℝ) / (G : ℝ) - ((x_num : ℝ) / (x_den : ℝ) - 1 / 2) =
          (2 * (x_den : ℝ) * (z_num : ℝ) - (G : ℝ) * (2 * (x_num : ℝ) - (x_den : ℝ))) / (2 * (G : ℝ) * (x_den : ℝ)) := by
        field_simp
      linarith [div_nonneg (by linarith : 0 ≤ 2 * (x_den : ℝ) * (z_num : ℝ) - (G : ℝ) * (2 * (x_num : ℝ) - (x_den : ℝ))) (by positivity : (0 : ℝ) ≤ 2 * (G : ℝ) * (x_den : ℝ))]
    have hdiffr : (x_num : ℝ) / (x_den : ℝ) + 1 / 2 - (z_num : ℝ) / (G : ℝ) ≤ 0 := by
      have : (G : ℝ) * (2 * (x_num : ℝ) + (x_den : ℝ)) - 2 * (x_den : ℝ) * (z_num : ℝ) ≤ 0 := by exact_mod_cast hdiff
      have hrew : (x_num : ℝ) / (x_den : ℝ) + 1 / 2 - (z_num : ℝ) / (G : ℝ) =
          ((G : ℝ) * (2 * (x_num : ℝ) + (x_den : ℝ)) - 2 * (x_den : ℝ) * (z_num : ℝ)) / (2 * (G : ℝ) * (x_den : ℝ)) := by
        field_simp
      rw [hrew]; exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
    rw [if_pos hger, max_eq_left hdiffr, mul_zero]
    simp only [decide_eq_true_eq] at hok
    exact div_nonneg (by exact_mod_cast hok) hSp.le
  · push Not at hdiff
    have hger : (x_num : ℝ) / (x_den : ℝ) - 1 / 2 ≤ (z_num : ℝ) / (G : ℝ) := by
      have : (G : ℝ) * (2 * (x_num : ℝ) - (x_den : ℝ)) ≤ 2 * (x_den : ℝ) * (z_num : ℝ) := by exact_mod_cast hge
      have hrew : (z_num : ℝ) / (G : ℝ) - ((x_num : ℝ) / (x_den : ℝ) - 1 / 2) =
          (2 * (x_den : ℝ) * (z_num : ℝ) - (G : ℝ) * (2 * (x_num : ℝ) - (x_den : ℝ))) / (2 * (G : ℝ) * (x_den : ℝ)) := by
        field_simp
      linarith [div_nonneg (by linarith : 0 ≤ 2 * (x_den : ℝ) * (z_num : ℝ) - (G : ℝ) * (2 * (x_num : ℝ) - (x_den : ℝ))) (by positivity : (0 : ℝ) ≤ 2 * (G : ℝ) * (x_den : ℝ))]
    have hdiffr : 0 < (x_num : ℝ) / (x_den : ℝ) + 1 / 2 - (z_num : ℝ) / (G : ℝ) := by
      have : 0 < (G : ℝ) * (2 * (x_num : ℝ) + (x_den : ℝ)) - 2 * (x_den : ℝ) * (z_num : ℝ) := by exact_mod_cast hdiff
      have hrew : (x_num : ℝ) / (x_den : ℝ) + 1 / 2 - (z_num : ℝ) / (G : ℝ) =
          ((G : ℝ) * (2 * (x_num : ℝ) + (x_den : ℝ)) - 2 * (x_den : ℝ) * (z_num : ℝ)) / (2 * (G : ℝ) * (x_den : ℝ)) := by
        field_simp
      rw [hrew]; exact div_pos this (by positivity)
    rw [if_pos hger, max_eq_right hdiffr.le]
    simp only [decide_eq_true_eq] at hok
    have hokr : (Aint : ℝ) * ((G : ℝ) * (2 * (x_num : ℝ) + (x_den : ℝ)) - 2 * (x_den : ℝ) * (z_num : ℝ)) * (dpS : ℝ) ≤
        (u : ℝ) * (4 * (G : ℝ) * (x_den : ℝ) * (x_den : ℝ)) := by
      have : ((Aint * ((G : ℤ) * (2 * x_num + x_den) - 2 * x_den * z_num) * dpS : ℤ) : ℝ) ≤
          ((u * (4 * (G : ℤ) * x_den * x_den) : ℤ) : ℝ) := by exact_mod_cast hok
      push_cast at this; linarith
    have hlhs : (Aint : ℝ) / (2 * (x_den : ℝ)) * ((x_num : ℝ) / (x_den : ℝ) + 1 / 2 - (z_num : ℝ) / (G : ℝ)) =
        ((Aint : ℝ) * ((G : ℝ) * (2 * (x_num : ℝ) + (x_den : ℝ)) - 2 * (x_den : ℝ) * (z_num : ℝ))) /
        (4 * (G : ℝ) * (x_den : ℝ) * (x_den : ℝ)) := by field_simp; ring
    rw [hlhs, div_le_div_iff₀ (by positivity) hSp]
    linarith
  · push Not at hge
    have hlt : ¬ ((x_num : ℝ) / (x_den : ℝ) - 1 / 2 ≤ (z_num : ℝ) / (G : ℝ)) := by
      have : 2 * (x_den : ℝ) * (z_num : ℝ) < (G : ℝ) * (2 * (x_num : ℝ) - (x_den : ℝ)) := by exact_mod_cast hge
      have hrew : (x_num : ℝ) / (x_den : ℝ) - 1 / 2 - (z_num : ℝ) / (G : ℝ) =
          ((G : ℝ) * (2 * (x_num : ℝ) - (x_den : ℝ)) - 2 * (x_den : ℝ) * (z_num : ℝ)) / (2 * (G : ℝ) * (x_den : ℝ)) := by
        field_simp
      have hpos : 0 < (x_num : ℝ) / (x_den : ℝ) - 1 / 2 - (z_num : ℝ) / (G : ℝ) := by
        rw [hrew]; exact div_pos (by linarith) (by positivity)
      linarith
    rw [if_neg hlt]
    simp only [decide_eq_true_eq] at hok
    have hN2' : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub hN2]; simp
    have hokr : ((G : ℝ) * (Aint : ℝ) + ((N : ℝ) - 2) * ((G : ℝ) * (2 * (x_num : ℝ) - (x_den : ℝ)) - 2 * (x_den : ℝ) * (z_num : ℝ))) * (dpS : ℝ) ≤
        (u : ℝ) * (2 * (G : ℝ) * (x_den : ℝ)) := by
      have : ((((G : ℤ) * Aint + ((N - 2 : ℕ) : ℤ) * ((G : ℤ) * (2 * x_num - x_den) - 2 * x_den * z_num)) * dpS : ℤ) : ℝ) ≤
          ((u * (2 * (G : ℤ) * x_den) : ℤ) : ℝ) := by exact_mod_cast hok
      push_cast at this; rw [hN2'] at this; linarith
    have hlhs : (Aint : ℝ) / (2 * (x_den : ℝ)) + ((N : ℝ) - 2) * ((x_num : ℝ) / (x_den : ℝ) - 1 / 2 - (z_num : ℝ) / (G : ℝ)) =
        ((G : ℝ) * (Aint : ℝ) + ((N : ℝ) - 2) * ((G : ℝ) * (2 * (x_num : ℝ) - (x_den : ℝ)) - 2 * (x_den : ℝ) * (z_num : ℝ))) /
        (2 * (G : ℝ) * (x_den : ℝ)) := by field_simp
    rw [hlhs, div_le_div_iff₀ (by positivity) hSp]
    linarith

/-- On any interval `[a, b]`, `L2Model N x0 z` is maximized at one of `{a, b, z+1/2, xc, xv}` in `[a, b]`. -/
private lemma L2Model_le_of_cands {N : ℕ} (hN2 : 2 ≤ N) {a b z u : ℝ} (hu0 : 0 ≤ u)
    {x0 : ℝ} (ha : a ≤ x0) (hb : x0 ≤ b)
    (hca : L2Model N a z ≤ u) (hcb : L2Model N b z ≤ u)
    (hc3 : a ≤ z + 1 / 2 → z + 1 / 2 ≤ b → L2Model N (z + 1 / 2) z ≤ u)
    (hc4 : a ≤ -1 / 2 + 1 / (2 * ((N : ℝ) - 1)) → -1 / 2 + 1 / (2 * ((N : ℝ) - 1)) ≤ b →
      L2Model N (-1 / 2 + 1 / (2 * ((N : ℝ) - 1))) z ≤ u)
    (hc5 : a ≤ (z - 1 / (2 * ((N : ℝ) - 1))) / 2 → (z - 1 / (2 * ((N : ℝ) - 1))) / 2 ≤ b →
      (z - 1 / (2 * ((N : ℝ) - 1))) / 2 ≤ z + 1 / 2 →
      L2Model N ((z - 1 / (2 * ((N : ℝ) - 1))) / 2) z ≤ u) :
    L2Model N x0 z ≤ u := by
  have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN1p : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN2nn : (0 : ℝ) ≤ (N : ℝ) - 2 := by linarith
  set xc : ℝ := -1 / 2 + 1 / (2 * ((N : ℝ) - 1))
  set xv : ℝ := (z - 1 / (2 * ((N : ℝ) - 1))) / 2
  have hxc_val : ((N : ℝ) - 1) * (1 / 2 - xc) - 1 / 2 = (N : ℝ) - 2 := by
    dsimp [xc]; field_simp; ring
  have hA_le_xc : ∀ x, x ≤ xc → min ((N : ℝ) - 2) (max 0 (((N : ℝ) - 1) * (1 / 2 - x) - 1 / 2)) = (N : ℝ) - 2 := by
    intro x hx
    have hge : (N : ℝ) - 2 ≤ ((N : ℝ) - 1) * (1 / 2 - x) - 1 / 2 := by nlinarith [hxc_val]
    rw [max_eq_right (le_trans hN2nn hge), min_eq_left hge]
  have hA_ge_xc : ∀ x, xc ≤ x → min ((N : ℝ) - 2) (max 0 (((N : ℝ) - 1) * (1 / 2 - x) - 1 / 2)) =
      max 0 (((N : ℝ) - 1) * (1 / 2 - x) - 1 / 2) := by
    intro x hx
    have hle : ((N : ℝ) - 1) * (1 / 2 - x) - 1 / 2 ≤ (N : ℝ) - 2 := by nlinarith [hxc_val]
    exact min_eq_right (max_le hN2nn hle)
  unfold L2Model; dsimp only
  split_ifs with hz
  · -- Case `x0 - 1/2 ≤ z` (i.e. `x0 ≤ z + 1/2`)
    by_cases h0 : x0 + 1 / 2 - z ≤ 0
    · rw [max_eq_left h0, mul_zero]; exact hu0
    · push Not at h0
      rw [max_eq_right h0.le]
      by_cases hxc : x0 ≤ xc
      · rw [hA_le_xc x0 hxc]
        set xhi := min b (min xc (z + 1 / 2))
        have hx0_le : x0 ≤ xhi := le_min hb (le_min hxc (by linarith))
        have hxhi_xc : xhi ≤ xc := le_trans (min_le_right b (min xc (z + 1 / 2))) (min_le_left xc (z + 1 / 2))
        have hxhi_z : xhi - 1 / 2 ≤ z := by
          have := le_trans (min_le_right b (min xc (z + 1 / 2))) (min_le_right xc (z + 1 / 2))
          linarith
        have hval : L2Model N xhi z = ((N : ℝ) - 2) * (xhi + 1 / 2 - z) := by
          unfold L2Model; dsimp only; rw [if_pos hxhi_z, hA_le_xc xhi hxhi_xc, max_eq_right (by linarith)]
        have hxhi_u : L2Model N xhi z ≤ u := by
          rcases min_choice b (min xc (z + 1 / 2)) with heq | heq
          · rw [show xhi = b from heq]; exact hcb
          · rcases min_choice xc (z + 1 / 2) with heq2 | heq2
            · rw [show xhi = xc by linarith]; exact hc4 (by linarith) (by linarith [min_le_left b (min xc (z + 1 / 2))])
            · rw [show xhi = z + 1 / 2 by linarith]; exact hc3 (by linarith) (by linarith [min_le_left b (min xc (z + 1 / 2))])
        have hmul := mul_le_mul_of_nonneg_left (by linarith : x0 + 1 / 2 - z ≤ xhi + 1 / 2 - z) hN2nn
        linarith
      · push Not at hxc
        rw [hA_ge_xc x0 hxc.le]
        by_cases hpos : ((N : ℝ) - 1) * (1 / 2 - x0) - 1 / 2 ≤ 0
        · rw [max_eq_left hpos, zero_mul]; exact hu0
        · push Not at hpos
          rw [max_eq_right hpos.le]
          set L := max a xc
          set R := min b (z + 1 / 2)
          have hLx0 : L ≤ x0 := max_le ha hxc.le
          have hx0R : x0 ≤ R := le_min hb (by linarith)
          have hr2 : x0 < 1 / 2 - 1 / (2 * ((N : ℝ) - 1)) := by
            have hrew : ((N : ℝ) - 1) * (1 / 2 - x0 - 1 / (2 * ((N : ℝ) - 1))) =
                ((N : ℝ) - 1) * (1 / 2 - x0) - 1 / 2 := by field_simp
            nlinarith
          have hr1_lt_xv : z - 1 / 2 < xv := by dsimp [xv]; linarith
          have hxv_lt_r2 : xv < 1 / 2 - 1 / (2 * ((N : ℝ) - 1)) := by dsimp [xv]; linarith
          -- Helper: for any `y ∈ [L, R]` with `z - 1/2 < y < 1/2 - 1/(2*(N-1))`, `Q(y) = L2Model N y z`
          have hQ_eq : ∀ y, L ≤ y → y ≤ R → z - 1 / 2 ≤ y → y ≤ 1 / 2 - 1 / (2 * ((N : ℝ) - 1)) →
              (((N : ℝ) - 1) * (1 / 2 - y) - 1 / 2) * (y + 1 / 2 - z) = L2Model N y z := by
            intro y hLy hyR hy1 hy2
            have hyxc : xc ≤ y := le_trans (le_max_right _ _) hLy
            have hyz : y - 1 / 2 ≤ z := by linarith [le_trans hyR (min_le_right b (z + 1 / 2))]
            have hApos : 0 ≤ ((N : ℝ) - 1) * (1 / 2 - y) - 1 / 2 := by
              have hrew : ((N : ℝ) - 1) * (1 / 2 - y - 1 / (2 * ((N : ℝ) - 1))) =
                  ((N : ℝ) - 1) * (1 / 2 - y) - 1 / 2 := by field_simp
              nlinarith
            unfold L2Model; dsimp only
            rw [if_pos hyz, hA_ge_xc y hyxc, max_eq_right hApos, max_eq_right (by linarith)]
          have hQ_id : ∀ y, (((N : ℝ) - 1) * (1 / 2 - y) - 1 / 2) * (y + 1 / 2 - z) -
              (((N : ℝ) - 1) * (1 / 2 - x0) - 1 / 2) * (x0 + 1 / 2 - z) =
              ((N : ℝ) - 1) * (x0 - y) * (x0 + y - 2 * xv) := by
            intro y
            have h2xv : 2 * ((N : ℝ) - 1) * xv = ((N : ℝ) - 1) * z - 1 / 2 := by
              dsimp [xv]; field_simp
            linear_combination (x0 - y) * h2xv
          by_cases h1 : xv < L
          · have hLu : L2Model N L z ≤ u := by
              rcases max_choice a xc with heq | heq
              · rw [show L = a from heq]; exact hca
              · rw [show L = xc from heq]
                have ha_xc : a ≤ xc := heq ▸ le_max_left a xc
                have hxc_b : xc ≤ b := le_trans (heq ▸ le_trans hLx0 hx0R) (min_le_left b (z + 1 / 2))
                exact hc4 ha_xc hxc_b
            have hQle : (((N : ℝ) - 1) * (1 / 2 - x0) - 1 / 2) * (x0 + 1 / 2 - z) ≤
                (((N : ℝ) - 1) * (1 / 2 - L) - 1 / 2) * (L + 1 / 2 - z) := by
              have hid := hQ_id L
              have hprod : 0 ≤ ((N : ℝ) - 1) * (x0 - L) * (x0 + L - 2 * xv) := by
                exact mul_nonneg (mul_nonneg hN1p.le (by linarith)) (by linarith)
              linarith
            have hLeq := hQ_eq L le_rfl (le_trans hLx0 hx0R) (by linarith) (by linarith)
            linarith
          · push Not at h1
            by_cases h2 : R < xv
            · have hRu : L2Model N R z ≤ u := by
                rcases min_choice b (z + 1 / 2) with heq | heq
                · rw [show R = b from heq]; exact hcb
                · rw [show R = z + 1 / 2 from heq]
                  have ha_z : a ≤ z + 1 / 2 := le_trans ha (heq ▸ hx0R)
                  have hz_b : z + 1 / 2 ≤ b := heq ▸ min_le_left b (z + 1 / 2)
                  exact hc3 ha_z hz_b
              have hQle : (((N : ℝ) - 1) * (1 / 2 - x0) - 1 / 2) * (x0 + 1 / 2 - z) ≤
                  (((N : ℝ) - 1) * (1 / 2 - R) - 1 / 2) * (R + 1 / 2 - z) := by
                have hid := hQ_id R
                have hprod : 0 ≤ ((N : ℝ) - 1) * (x0 - R) * (x0 + R - 2 * xv) := by
                  have h1' : x0 - R ≤ 0 := by linarith
                  have h2' : x0 + R - 2 * xv ≤ 0 := by linarith
                  have h3' : 0 ≤ (x0 - R) * (x0 + R - 2 * xv) := mul_nonneg_of_nonpos_of_nonpos h1' h2'
                  nlinarith
                linarith
              have hReq := hQ_eq R (le_trans hLx0 hx0R) le_rfl (by linarith) (by linarith)
              linarith
            · push Not at h2
              have hxvu : L2Model N xv z ≤ u :=
                hc5 (le_trans (le_max_left _ _) h1) (le_trans h2 (min_le_left _ _)) (le_trans h2 (min_le_right _ _))
              have hQle : (((N : ℝ) - 1) * (1 / 2 - x0) - 1 / 2) * (x0 + 1 / 2 - z) ≤
                  (((N : ℝ) - 1) * (1 / 2 - xv) - 1 / 2) * (xv + 1 / 2 - z) := by
                have hid := hQ_id xv
                have hsq : 0 ≤ ((N : ℝ) - 1) * (x0 - xv) ^ 2 := mul_nonneg hN1p.le (sq_nonneg _)
                have hrew : ((N : ℝ) - 1) * (x0 - xv) * (x0 + xv - 2 * xv) = ((N : ℝ) - 1) * (x0 - xv) ^ 2 := by ring
                linarith
              have hxveq := hQ_eq xv h1 h2 hr1_lt_xv.le hxv_lt_r2.le
              linarith
  · -- Case `z < x0 - 1/2`
    push Not at hz
    by_cases hxc : x0 ≤ xc
    · rw [hA_le_xc x0 hxc]
      set xhi := min b xc
      have hx0_le : x0 ≤ xhi := le_min hb hxc
      have hxhi_xc : xhi ≤ xc := min_le_right _ _
      have hval : L2Model N xhi z = ((N : ℝ) - 2) + ((N : ℝ) - 2) * (xhi - 1 / 2 - z) := by
        unfold L2Model; dsimp only; rw [if_neg (by linarith), hA_le_xc xhi hxhi_xc]
      have hxhi_u : L2Model N xhi z ≤ u := by
        rcases min_choice b xc with heq | heq
        · rw [show xhi = b from heq]; exact hcb
        · rw [show xhi = xc from heq]; exact hc4 (by linarith) (by linarith [min_le_left b xc])
      have hmul := mul_le_mul_of_nonneg_left (by linarith : x0 - 1 / 2 - z ≤ xhi - 1 / 2 - z) hN2nn
      linarith
    · push Not at hxc
      rw [hA_ge_xc x0 hxc.le]
      by_cases hpos : 0 ≤ ((N : ℝ) - 1) * (1 / 2 - x0) - 1 / 2
      · rw [max_eq_right hpos]
        set xlo := max a (max xc (z + 1 / 2))
        have hxlo_le : xlo ≤ x0 := max_le ha (max_le hxc.le (by linarith))
        have hxlo_xc : xc ≤ xlo := le_trans (le_max_left xc (z + 1 / 2)) (le_max_right a (max xc (z + 1 / 2)))
        have hxlo_z : z + 1 / 2 ≤ xlo := le_trans (le_max_right xc (z + 1 / 2)) (le_max_right a (max xc (z + 1 / 2)))
        have hpos_lo : 0 ≤ ((N : ℝ) - 1) * (1 / 2 - xlo) - 1 / 2 := by
          have := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 - x0 ≤ 1 / 2 - xlo) hN1p.le
          linarith
        have hval : L2Model N xlo z = (((N : ℝ) - 1) * (1 / 2 - xlo) - 1 / 2) + ((N : ℝ) - 2) * (xlo - 1 / 2 - z) := by
          unfold L2Model; dsimp only; rw [hA_ge_xc xlo hxlo_xc, max_eq_right hpos_lo]
          split_ifs with heq
          · have hze : xlo - 1 / 2 = z := le_antisymm heq (by linarith)
            have h1 : xlo + 1 / 2 - z = 1 := by linarith
            rw [h1, max_eq_right (by norm_num), hze]; ring
          · rfl
        have hxlo_u : L2Model N xlo z ≤ u := by
          rcases max_choice a (max xc (z + 1 / 2)) with heq | heq
          · rw [show xlo = a from heq]; exact hca
          · rcases max_choice xc (z + 1 / 2) with heq2 | heq2
            · rw [show xlo = xc by linarith]
              have ha_xc : a ≤ xc := by linarith [le_max_left a (max xc (z + 1 / 2))]
              exact hc4 ha_xc (by linarith)
            · rw [show xlo = z + 1 / 2 by linarith]
              have ha_z : a ≤ z + 1 / 2 := by linarith [le_max_left a (max xc (z + 1 / 2))]
              exact hc3 ha_z (by linarith)
        have hdiff : ((((N : ℝ) - 1) * (1 / 2 - xlo) - 1 / 2) + ((N : ℝ) - 2) * (xlo - 1 / 2 - z)) -
            ((((N : ℝ) - 1) * (1 / 2 - x0) - 1 / 2) + ((N : ℝ) - 2) * (x0 - 1 / 2 - z)) = x0 - xlo := by ring
        linarith
      · push Not at hpos
        rw [max_eq_left hpos.le, zero_add]
        have hval : ((N : ℝ) - 2) * (b - 1 / 2 - z) ≤ L2Model N b z := by
          unfold L2Model; dsimp only; rw [if_neg (by linarith)]
          have hAnn : 0 ≤ min ((N : ℝ) - 2) (max 0 (((N : ℝ) - 1) * (1 / 2 - b) - 1 / 2)) :=
            le_min hN2nn (le_max_left _ _)
          linarith
        have hmul := mul_le_mul_of_nonneg_left (by linarith : x0 - 1 / 2 - z ≤ b - 1 / 2 - z) hN2nn
        linarith

private lemma verifyL2_sound {N N_hi : ℕ} (hN2 : 2 ≤ N_hi)
    {s : Stack N} {w q : Fin N → ℝ}
    {U : List ℤ} {a_n b_n bD z_min : ℤ} {M G : ℕ}
    (hbD : 0 < bD) (hG : 0 < G) (hdiv : dpS % (G : ℤ) = 0)
    {x0 : ℝ}
    (hx_neg : x0 ≤ -1 / 2 → ∀ z, Lprof s w q 2 z ≤ ((N_hi : ℝ) - 2) * max 0 (-z))
    (hx_mod : ∀ z, Lprof s w q 2 z ≤ L2Model N_hi x0 z)
    (hbin : (b_n * 2 ≤ -bD → x0 ≤ -1 / 2) ∧ (¬ b_n * 2 ≤ -bD → (a_n : ℝ) / (bD : ℝ) ≤ x0 ∧ x0 ≤ (b_n : ℝ) / (bD : ℝ)))
    (hok : verifyL2 U N_hi a_n b_n bD z_min M G = true) :
    U.getD M 0 = 0 ∧
    ∀ m ≤ M, Lprof s w q 2 (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) ≤ (U.getD m 0 : ℝ) / (dpS : ℝ) := by
  unfold verifyL2 at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨hni, hall⟩
  unfold checkNoninc at hni
  simp only [Bool.and_eq_true, beq_iff_eq] at hni
  refine ⟨hni.1.2, fun m hm => ?_⟩
  have hm_ok := allNat_true hall m (by omega)
  have hGp : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hbDp : (0 : ℝ) < (bD : ℝ) := by exact_mod_cast hbD
  have hSp : (0 : ℝ) < (dpS : ℝ) := by norm_num [dpS]
  have hN2r : (2 : ℝ) ≤ (N_hi : ℝ) := by exact_mod_cast hN2
  by_cases hneg : b_n * 2 ≤ -bD
  · rw [if_pos hneg] at hm_ok
    have hx0 := hbin.1 hneg
    have h1 := hx_neg hx0 (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ))
    by_cases hzneg : z_min + (m : ℤ) < 0
    · rw [if_pos hzneg] at hm_ok
      have hneg_r : -(((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) > 0 := by
        have : ((z_min + (m : ℤ) : ℤ) : ℝ) < 0 := by exact_mod_cast hzneg
        exact neg_pos.mpr (div_neg_of_neg_of_pos this hGp)
      rw [max_eq_right hneg_r.le] at h1
      simp only [decide_eq_true_eq] at hm_ok
      have hstep_eq : ((dpS / (G : ℤ) : ℤ) : ℝ) * (G : ℝ) = (dpS : ℝ) := by
        exact_mod_cast Int.ediv_mul_cancel_of_emod_eq_zero hdiv
      have hN2' : ((N_hi - 2 : ℕ) : ℝ) = (N_hi : ℝ) - 2 := by rw [Nat.cast_sub hN2]; simp
      have hle : ((N_hi : ℝ) - 2) * (-(((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ))) ≤ (U.getD m 0 : ℝ) / (dpS : ℝ) := by
        have hmr : (((N_hi - 2 : ℕ) : ℝ) * (-((z_min + (m : ℤ) : ℤ) : ℝ)) * ((dpS / (G : ℤ) : ℤ) : ℝ)) ≤ (U.getD m 0 : ℝ) := by
          have hcast : ((((N_hi - 2 : ℕ) : ℤ) * -(z_min + (m : ℤ)) * (dpS / (G : ℤ)) : ℤ) : ℝ) ≤ (U.getD m 0 : ℝ) := by
            exact_mod_cast hm_ok
          push_cast at hcast ⊢; linarith
        rw [hN2'] at hmr
        rw [le_div_iff₀ hSp]
        have hlhs : ((N_hi : ℝ) - 2) * -(((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) * (dpS : ℝ) =
            ((N_hi : ℝ) - 2) * -((z_min + (m : ℤ) : ℤ) : ℝ) * ((dpS / (G : ℤ) : ℤ) : ℝ) := by
          have hGne : (G : ℝ) ≠ 0 := hGp.ne'
          rw [← hstep_eq]; field_simp
        linarith
      exact le_trans h1 hle
    · rw [if_neg hzneg] at hm_ok
      push Not at hzneg
      have hnn : 0 ≤ ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) := div_nonneg (by exact_mod_cast hzneg) hGp.le
      rw [max_eq_left (by linarith), mul_zero] at h1
      simp only [decide_eq_true_eq] at hm_ok
      exact le_trans h1 (div_nonneg (by exact_mod_cast hm_ok) hSp.le)
  · rw [if_neg hneg] at hm_ok
    obtain ⟨ha, hb⟩ := hbin.2 hneg
    simp only [Bool.and_eq_true] at hm_ok
    rcases hm_ok with ⟨⟨⟨⟨hca, hcb⟩, hc3⟩, hc4⟩, hc5⟩
    have hu0 : 0 ≤ (U.getD m 0 : ℝ) / (dpS : ℝ) := by
      have ha_ok := checkL2Cand_sound hN2 hG hbD hca
      have hL2nn : 0 ≤ L2Model N_hi ((a_n : ℝ) / (bD : ℝ)) (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) := by
        unfold L2Model; dsimp only
        have hN2nn : (0 : ℝ) ≤ (N_hi : ℝ) - 2 := by linarith
        have hAnn : 0 ≤ min ((N_hi : ℝ) - 2) (max 0 (((N_hi : ℝ) - 1) * (1 / 2 - (a_n : ℝ) / (bD : ℝ)) - 1 / 2)) :=
          le_min hN2nn (le_max_left _ _)
        split_ifs with h1
        · exact mul_nonneg hAnn (le_max_left _ _)
        · push Not at h1; exact add_nonneg hAnn (mul_nonneg hN2nn (by linarith))
      linarith
    refine le_trans (hx_mod _) (L2Model_le_of_cands hN2 hu0 ha hb
      (checkL2Cand_sound hN2 hG hbD hca) (checkL2Cand_sound hN2 hG hbD hcb) ?_ ?_ ?_)
    · intro hlo hhi
      have h3_eq : (((2 * (z_min + (m : ℤ)) + (G : ℤ) : ℤ) : ℝ) / ((2 * (G : ℤ) : ℤ) : ℝ)) =
          ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + 1 / 2 := by push_cast; field_simp
      have h1' : a_n * (2 * (G : ℤ)) ≤ (2 * (z_min + (m : ℤ)) + (G : ℤ)) * bD := by
        have : (a_n : ℝ) * (2 * (G : ℝ)) ≤ (2 * ((z_min + (m : ℤ) : ℤ) : ℝ) + (G : ℝ)) * (bD : ℝ) := by
          rw [← h3_eq] at hlo; rw [div_le_div_iff₀ hbDp (by positivity)] at hlo; push_cast at hlo ⊢; linarith
        exact_mod_cast this
      have h2' : (2 * (z_min + (m : ℤ)) + (G : ℤ)) * bD ≤ b_n * (2 * (G : ℤ)) := by
        have : (2 * ((z_min + (m : ℤ) : ℤ) : ℝ) + (G : ℝ)) * (bD : ℝ) ≤ (b_n : ℝ) * (2 * (G : ℝ)) := by
          rw [← h3_eq] at hhi; rw [div_le_div_iff₀ (by positivity) hbDp] at hhi; push_cast at hhi ⊢; linarith
        exact_mod_cast this
      rw [if_pos (by simp [h1', h2'])] at hc3
      rw [← h3_eq]; exact checkL2Cand_sound hN2 hG (by omega) hc3
    · intro hlo hhi
      have hN1' : ((N_hi - 1 : ℕ) : ℝ) = (N_hi : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hN1p : (0 : ℝ) < (N_hi : ℝ) - 1 := by linarith
      have h4_eq : (((2 - (N_hi : ℤ) : ℤ) : ℝ) / ((2 * ((N_hi - 1 : ℕ) : ℤ) : ℤ) : ℝ)) =
          -1 / 2 + 1 / (2 * ((N_hi : ℝ) - 1)) := by push_cast; rw [hN1']; field_simp; ring
      have hq4p : (0 : ℤ) < 2 * ((N_hi - 1 : ℕ) : ℤ) := by omega
      have hq4pr : (0 : ℝ) < ((2 * ((N_hi - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hq4p
      have h1' : a_n * (2 * ((N_hi - 1 : ℕ) : ℤ)) ≤ (2 - (N_hi : ℤ)) * bD := by
        rw [← h4_eq] at hlo; rw [div_le_div_iff₀ hbDp hq4pr] at hlo; exact_mod_cast hlo
      have h2' : (2 - (N_hi : ℤ)) * bD ≤ b_n * (2 * ((N_hi - 1 : ℕ) : ℤ)) := by
        rw [← h4_eq] at hhi; rw [div_le_div_iff₀ hq4pr hbDp] at hhi; exact_mod_cast hhi
      rw [if_pos (by simp [h1', h2'])] at hc4
      rw [← h4_eq]; exact checkL2Cand_sound hN2 hG hq4p hc4
    · intro hlo hhi hle3
      have hN1' : ((N_hi - 1 : ℕ) : ℝ) = (N_hi : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hN1p : (0 : ℝ) < (N_hi : ℝ) - 1 := by linarith
      have h5_eq : (((2 * ((N_hi - 1 : ℕ) : ℤ) * (z_min + (m : ℤ)) - (G : ℤ) : ℤ) : ℝ) /
          ((4 * (G : ℤ) * ((N_hi - 1 : ℕ) : ℤ) : ℤ) : ℝ)) =
          (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) - 1 / (2 * ((N_hi : ℝ) - 1))) / 2 := by
        push_cast; rw [hN1']; field_simp; ring
      have h3_eq : (((2 * (z_min + (m : ℤ)) + (G : ℤ) : ℤ) : ℝ) / ((2 * (G : ℤ) : ℤ) : ℝ)) =
          ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + 1 / 2 := by push_cast; field_simp
      have hq5p : (0 : ℤ) < 4 * (G : ℤ) * ((N_hi - 1 : ℕ) : ℤ) := by
        have : (0 : ℤ) < (G : ℤ) := by omega
        have : (0 : ℤ) < ((N_hi - 1 : ℕ) : ℤ) := by omega
        positivity
      have hq5pr : (0 : ℝ) < ((4 * (G : ℤ) * ((N_hi - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hq5p
      have hq3pr : (0 : ℝ) < ((2 * (G : ℤ) : ℤ) : ℝ) := by positivity
      have h1' : a_n * (4 * (G : ℤ) * ((N_hi - 1 : ℕ) : ℤ)) ≤
          (2 * ((N_hi - 1 : ℕ) : ℤ) * (z_min + (m : ℤ)) - (G : ℤ)) * bD := by
        rw [← h5_eq] at hlo; rw [div_le_div_iff₀ hbDp hq5pr] at hlo; exact_mod_cast hlo
      have h2' : (2 * ((N_hi - 1 : ℕ) : ℤ) * (z_min + (m : ℤ)) - (G : ℤ)) * bD ≤
          b_n * (4 * (G : ℤ) * ((N_hi - 1 : ℕ) : ℤ)) := by
        rw [← h5_eq] at hhi; rw [div_le_div_iff₀ hq5pr hbDp] at hhi; exact_mod_cast hhi
      have h3' : (2 * ((N_hi - 1 : ℕ) : ℤ) * (z_min + (m : ℤ)) - (G : ℤ)) * (2 * (G : ℤ)) ≤
          (2 * (z_min + (m : ℤ)) + (G : ℤ)) * (4 * (G : ℤ) * ((N_hi - 1 : ℕ) : ℤ)) := by
        rw [← h5_eq, ← h3_eq] at hle3; rw [div_le_div_iff₀ hq5pr hq3pr] at hle3; exact_mod_cast hle3
      rw [if_pos (by simp [h1', h2', h3'])] at hc5
      rw [← h5_eq]; exact checkL2Cand_sound hN2 hG hq5p hc5

/-! ### Static layer-step inequality (`layer_step_ineqs`) and `verifyStep_sound` -/

private lemma layer_step_ineqs {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    {k : ℕ} (hk : 2 ≤ k) {M_k : ℝ} (hMk : ∀ u, s.layer u = k → q u ≤ M_k) (z : ℝ) :
    Lprof s w q (k + 1) z ≤ max 0 (Lprof s w q k z - 1 / 2) ∨
    (∃ t ∈ Set.Ioo (0 : ℝ) 1, Lprof s w q (k + 1) z ≤ t * (Lprof s w q k (z + t - 1) - 1 / 2)) ∨
    (z < M_k ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      Lprof s w q (k + 1) z ≤ max t ((M_k - z) / (M_k - z + 1 - t)) * Lprof s w q k (z + t - 1) - (3 * t + 1) / 2 ∧
      Lprof s w q (k + 1) z ≤ t ^ 2 + t * (Lprof s w q k (z + t - 1) - Lprof s w q k z - 5 / 2) + Lprof s w q k z - 1 / 2) := by
  set Lk := univ.filter fun u : Fin N => s.layer u = k
  set Lk1 := univ.filter fun j : Fin N => s.layer j = k + 1
  set S := Lk1.filter fun j => z < q j
  set B := Lk.filter fun u => z ≤ s.x u - 1 / 2
  set C := Lk.filter fun u => s.x u - 1 / 2 < z ∧ z < s.x u + 1 / 2
  have hdisj_BC : Disjoint B C := by
    rw [Finset.disjoint_filter]; intro u _ hB hC; linarith
  -- Rewrite `Lprof (k+1) z = ∑ u ∈ Lk, ∑ j ∈ S, f j u * (p j u - z)`
  have hL_eq : Lprof s w q (k + 1) z = ∑ u ∈ Lk, ∑ j ∈ S, f j u * (p j u - z) := by
    have h1 : Lprof s w q (k + 1) z = ∑ j ∈ S, w j * (q j - z) := by
      unfold Lprof
      rw [← Finset.sum_subset (Finset.filter_subset (fun j => z < q j) Lk1)]
      · refine Finset.sum_congr rfl fun j hj => by rw [max_eq_right (by linarith [(mem_filter.mp hj).2])]
      · intro j hj hnot
        simp only [mem_filter, hj, true_and, not_lt] at hnot
        rw [max_eq_left (by linarith), mul_zero]
    have h2 : ∑ j ∈ S, w j * (q j - z) = ∑ j ∈ S, ∑ u ∈ Lk, f j u * (p j u - z) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : s.layer j = k + 1 := (mem_filter.mp (mem_filter.mp hj).1).2
      rw [mul_sub, ← mom j (by omega), ← wt j (by omega), Finset.sum_mul, ← Finset.sum_sub_distrib]
      have hsub : ∑ u ∈ Lk, (f j u * p j u - f j u * z) = ∑ u : Fin N, (f j u * p j u - f j u * z) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro u _ hu; simp only [Lk, mem_filter, mem_univ, true_and] at hu
        by_contra hne
        have hfu : f j u ≠ 0 := fun h0 => hne (by simp [h0])
        have := (edge j u hfu).1; omega
      rw [← hsub]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [h1, h2, Finset.sum_comm]
  -- Drop `A = Lk \ (B ∪ C)` since `s.x u + 1/2 ≤ z` ⇒ `p j u ≤ z`
  have hdrop : Lprof s w q (k + 1) z ≤
      (∑ u ∈ C, ∑ j ∈ S, f j u * (p j u - z)) + (∑ u ∈ B, ∑ j ∈ S, f j u * (p j u - z)) := by
    rw [hL_eq, add_comm, ← Finset.sum_union hdisj_BC]
    have hsub : B ∪ C ⊆ Lk := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_sdiff hsub]
    have hA_np : ∑ u ∈ Lk \ (B ∪ C), ∑ j ∈ S, f j u * (p j u - z) ≤ 0 := by
      refine Finset.sum_nonpos fun u hu => Finset.sum_nonpos fun j _ => ?_
      have huLk : u ∈ Lk := (mem_sdiff.mp hu).1
      have hnot : u ∉ B ∪ C := (mem_sdiff.mp hu).2
      have hle : s.x u + 1 / 2 ≤ z := by
        by_contra hgt; push Not at hgt
        apply hnot; rw [mem_union]
        by_cases h1 : z ≤ s.x u - 1 / 2
        · exact Or.inl (mem_filter.mpr ⟨huLk, h1⟩)
        · exact Or.inr (mem_filter.mpr ⟨huLk, lt_of_not_ge h1, hgt⟩)
      by_cases hfu : f j u = 0
      · simp [hfu]
      · exact mul_nonpos_of_nonneg_of_nonpos (nn j u) (by linarith [(edge j u hfu).2.2.2])
    linarith
  -- Bound on each `u ∈ B`: `∑ j ∈ S, f j u * (p j u - z) ≤ w u * (q u - z) - (s.x u - z)`
  have hB_elem : ∀ u ∈ B, ∑ j ∈ S, f j u * (p j u - z) ≤ w u * (q u - z) - (s.x u - z) := by
    intro u hu
    have hzu : z ≤ s.x u - 1 / 2 := (mem_filter.mp hu).2
    have hle : ∑ j ∈ S, f j u * (p j u - z) ≤ ∑ j : Fin N, f j u * (p j u - z) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
      by_cases hfu : f j u = 0
      · simp [hfu]
      · exact mul_nonneg (nn j u) (by linarith [(edge j u hfu).2.2.1])
    have heq : ∑ j : Fin N, f j u * (p j u - z) = w u * (q u - z) - (s.x u - z) := by
      have h1 : ∑ j : Fin N, f j u * (p j u - z) = (∑ j, f j u * p j u) - (∑ j, f j u) * z := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [h1, mul_sub, hq u, hw u]; ring
    linarith
  -- Also `C.card ≤ 1` (since blocks in `C` lie in `(z - 1/2, z + 1/2)`)
  have hC_card : C.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp hgt
    have h1 := mem_filter.mp hu1; have h2 := mem_filter.mp hu2
    have hsp := valid.2 u1 u2 hne (by rw [(mem_filter.mp h1.1).2, (mem_filter.mp h2.1).2])
    rcases le_abs.mp hsp with ha | hb <;> linarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2]
  -- Case 1: `C = ∅`
  by_cases hC0 : C = ∅
  · left
    rw [hC0, Finset.sum_empty, zero_add] at hdrop
    by_cases hB0 : B = ∅
    · rw [hB0, Finset.sum_empty] at hdrop; exact le_trans hdrop (le_max_left _ _)
    · obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hB0
      have hsumB : ∑ u ∈ B, ∑ j ∈ S, f j u * (p j u - z) ≤
          (∑ u ∈ B, w u * (q u - z)) - 1 / 2 := by
        have h1 : ∑ u ∈ B, ∑ j ∈ S, f j u * (p j u - z) ≤ ∑ u ∈ B, (w u * (q u - z) - (s.x u - z)) :=
          Finset.sum_le_sum hB_elem
        rw [Finset.sum_sub_distrib] at h1
        have h2 : (1 / 2 : ℝ) ≤ ∑ u ∈ B, (s.x u - z) := by
          have hnn : ∀ u ∈ B, 0 ≤ s.x u - z := fun u hu => by linarith [(mem_filter.mp hu).2]
          have hsing := Finset.single_le_sum hnn hu0
          linarith [(mem_filter.mp hu0).2]
        linarith
      have hQB : ∑ u ∈ B, w u * (q u - z) ≤ Lprof s w q k z := by
        unfold Lprof
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun u => z ≤ s.x u - 1 / 2) Lk)
          (fun u _ _ => mul_nonneg (w_pos nn hw u).le (le_max_left _ _)) |> le_trans ?_
        exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (w_pos nn hw u).le
      exact le_trans (by linarith) (le_max_right _ _)
  -- Case 2: `C = {u*}`
  · have hC1 : C.card = 1 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hC0); omega
    obtain ⟨uStar, huStar_eq⟩ := Finset.card_eq_one.mp hC1
    have huStarC : uStar ∈ C := by rw [huStar_eq]; simp
    have huStarLk : uStar ∈ Lk := (mem_filter.mp huStarC).1
    have huStar_k : s.layer uStar = k := (mem_filter.mp huStarLk).2
    have huStar_strad := (mem_filter.mp huStarC).2
    set t : ℝ := s.x uStar + 1 / 2 - z
    have ht0 : 0 < t := by dsimp [t]; linarith [huStar_strad.2]
    have ht1 : t < 1 := by dsimp [t]; linarith [huStar_strad.1]
    set y : ℝ := z + t - 1
    have hy_eq : y = s.x uStar - 1 / 2 := by dsimp [y, t]; ring
    set Qu : ℝ := w uStar * (q uStar - y)
    have hQu_ge : 1 / 2 ≤ Qu := by dsimp [Qu]; rw [hy_eq]; exact w_mul_q_sub_left_ge_half nn edge hw hq uStar
    -- Prove `M_{u*} := ∑ j ∈ S, f j uStar * (p j uStar - z) ≤ t * (Qu - 1/2)`
    set Mu : ℝ := ∑ j ∈ S, f j uStar * (p j uStar - z)
    have hMu_ub : Mu ≤ t * (Qu - 1 / 2) := by
      by_cases hMp : Mu ≤ 0
      · exact le_trans hMp (mul_nonneg ht0.le (by linarith))
      · push Not at hMp
        set Fu : ℝ := ∑ j ∈ S, f j uStar
        have hMu_le_Ft : Mu ≤ Fu * t := by
          dsimp [Mu, Fu]; rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hfu : f j uStar = 0
          · simp [hfu]
          · exact mul_le_mul_of_nonneg_left (by dsimp [t]; linarith [(edge j uStar hfu).2.2.2]) (nn j uStar)
        have hQu_lb : 1 / 2 + Mu + Fu * (1 - t) ≤ Qu := by
          have h1 : Qu = 1 / 2 + ∑ j : Fin N, f j uStar * (p j uStar - y) := by
            dsimp [Qu]; rw [mul_sub, hq uStar, hw uStar]
            have : ∑ j : Fin N, f j uStar * (p j uStar - y) = (∑ j, f j uStar * p j uStar) - (∑ j, f j uStar) * y := by
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            rw [this, hy_eq]; ring
          have h2 : ∑ j ∈ S, f j uStar * (p j uStar - y) ≤ ∑ j : Fin N, f j uStar * (p j uStar - y) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
            by_cases hfu : f j uStar = 0
            · simp [hfu]
            · exact mul_nonneg (nn j uStar) (by rw [hy_eq]; linarith [(edge j uStar hfu).2.2.1])
          have h3 : ∑ j ∈ S, f j uStar * (p j uStar - y) = Mu + Fu * (1 - t) := by
            dsimp [Mu, Fu, y]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          linarith
        nlinarith
    rw [huStar_eq, Finset.sum_singleton] at hdrop
    -- Subcase 2a: `B = ∅` (E1!)
    by_cases hB0 : B = ∅
    · right; left
      rw [hB0, Finset.sum_empty, add_zero] at hdrop
      have hQu_le : Qu ≤ Lprof s w q k y := by
        unfold Lprof
        have h1 := Finset.single_le_sum (f := fun u => w u * max 0 (q u - y))
          (fun u _ => mul_nonneg (w_pos nn hw u).le (le_max_left _ _)) huStarLk
        have h2 : Qu ≤ w uStar * max 0 (q uStar - y) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (w_pos nn hw uStar).le
        linarith
      exact ⟨t, ⟨ht0, ht1⟩, by nlinarith⟩
    -- Subcase 2b: `B ≠ ∅` (E2a AND E2b!)
    · right; right
      obtain ⟨uB0, huB0⟩ := Finset.nonempty_iff_ne_empty.mpr hB0
      have hMk_gt : z < M_k := by
        have h1 := w_mul_q_sub_left_ge_half nn edge hw hq uB0
        have hwp := w_pos nn hw uB0
        have hqgt : z < q uB0 := by have := (mem_filter.mp huB0).2; nlinarith
        have hle := hMk uB0 (mem_filter.mp (mem_filter.mp huB0).1).2
        linarith
      -- Every `u ∈ B` has `s.x u ≥ s.x uStar + 1 = z + t + 1/2`
      have hB_sep : ∀ u ∈ B, z + t + 1 / 2 ≤ s.x u := by
        intro u hu
        have huLk : u ∈ Lk := (mem_filter.mp hu).1
        have hne : u ≠ uStar := fun h => by
          have := (mem_filter.mp hu).2; rw [h] at this; linarith [huStar_strad.1]
        have hsp := valid.2 u uStar hne (by rw [(mem_filter.mp huLk).2, huStar_k])
        have hgt : s.x uStar < s.x u := by linarith [(mem_filter.mp hu).2, huStar_strad.2]
        rw [abs_of_pos (sub_pos.mpr hgt)] at hsp
        dsimp [t]; linarith
      set QB : ℝ := ∑ u ∈ B, w u * (q u - z)
      set WB : ℝ := ∑ u ∈ B, w u
      have hWB_ge1 : 1 ≤ WB := by
        have h1 := Finset.single_le_sum (fun u _ => (w_pos nn hw u).le) huB0
        linarith [w_ge_one nn hw uB0]
      have hQB_nn : 0 ≤ QB := by
        refine Finset.sum_nonneg fun u hu => ?_
        have h1 := w_mul_q_sub_left_ge_half nn edge hw hq u
        have h2 := (mem_filter.mp hu).2
        nlinarith [w_pos nn hw u]
      have hMB_ub : ∑ u ∈ B, ∑ j ∈ S, f j u * (p j u - z) ≤ QB - (t + 1 / 2) := by
        have h1 := Finset.sum_le_sum hB_elem
        rw [Finset.sum_sub_distrib] at h1
        have h2 : t + 1 / 2 ≤ ∑ u ∈ B, (s.x u - z) := by
          have hnn : ∀ u ∈ B, 0 ≤ s.x u - z := fun u hu => by linarith [hB_sep u hu]
          have hsing := Finset.single_le_sum hnn huB0
          linarith [hB_sep uB0 huB0]
        linarith
      -- `Qu + QB + (1 - t) * WB ≤ Lprof k y` (since `uStar ∉ B`!)
      have hLy_ge : Qu + QB + (1 - t) * WB ≤ Lprof s w q k y := by
        have huStar_notB : uStar ∉ B := fun h => by linarith [(mem_filter.mp h).2, huStar_strad.1]
        have hsub : insert uStar B ⊆ Lk := Finset.insert_subset huStarLk (Finset.filter_subset _ _)
        have hsum_sub : ∑ u ∈ insert uStar B, w u * max 0 (q u - y) ≤ Lprof s w q k y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
            mul_nonneg (w_pos nn hw u).le (le_max_left _ _)
        rw [Finset.sum_insert huStar_notB] at hsum_sub
        have h1 : Qu ≤ w uStar * max 0 (q uStar - y) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (w_pos nn hw uStar).le
        have h2 : QB + (1 - t) * WB ≤ ∑ u ∈ B, w u * max 0 (q u - y) := by
          have heq : QB + (1 - t) * WB = ∑ u ∈ B, w u * (q u - y) := by
            dsimp [QB, WB, y]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => by ring
          rw [heq]
          exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (w_pos nn hw u).le
        linarith
      have hQB_le_Lz : QB ≤ Lprof s w q k z := by
        unfold Lprof
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => w u * max 0 (q u - z))
          (Finset.filter_subset (fun u => z ≤ s.x u - 1 / 2) Lk)
          (fun u _ _ => mul_nonneg (w_pos nn hw u).le (le_max_left _ _))
        have h2 : QB ≤ ∑ u ∈ B, w u * max 0 (q u - z) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (w_pos nn hw u).le
        linarith
      have hcomb : Lprof s w q (k + 1) z ≤ t * Qu + QB - (3 * t + 1) / 2 := by
        linarith [hdrop, hMu_ub, hMB_ub]
      refine ⟨hMk_gt, t, ⟨ht0, ht1⟩, ?_, ?_⟩
      · -- E2a: `QB ≤ (M_k - z) * WB` ⇒ `t * Qu + QB ≤ max t α * Lprof k y`
        have hQB_Mk : QB ≤ (M_k - z) * WB := by
          dsimp [QB, WB]; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun u hu => ?_
          have hqu := hMk u (mem_filter.mp (mem_filter.mp hu).1).2
          have hwp := (w_pos nn hw u).le
          nlinarith
        set dz : ℝ := M_k - z
        have hdz_pos : 0 < dz := by dsimp [dz]; linarith
        set α : ℝ := dz / (dz + 1 - t)
        have hden_pos : 0 < dz + 1 - t := by linarith
        have hα_pos : 0 < α := div_pos hdz_pos hden_pos
        have hinv_α : (1 / α) * QB ≤ QB + (1 - t) * WB := by
          have hrew : (1 / α) * QB = QB + ((1 - t) / dz) * QB := by
            dsimp [α]; field_simp; ring
          rw [hrew]
          have h1 : ((1 - t) / dz) * QB ≤ ((1 - t) / dz) * (dz * WB) :=
            mul_le_mul_of_nonneg_left hQB_Mk (div_nonneg (by linarith) hdz_pos.le)
          have h2 : ((1 - t) / dz) * (dz * WB) = (1 - t) * WB := by field_simp
          linarith
        have hsum_le : Qu + (1 / α) * QB ≤ Lprof s w q k y := by linarith
        have hlin : t * Qu + QB ≤ max t α * (Qu + (1 / α) * QB) := by
          have h1 : t * Qu ≤ max t α * Qu := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
          have h2 : α * ((1 / α) * QB) ≤ max t α * ((1 / α) * QB) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) hQB_nn)
          have h3 : α * ((1 / α) * QB) = QB := by field_simp
          linarith
        have hmax_nn : 0 ≤ max t α := le_trans ht0.le (le_max_left _ _)
        nlinarith [mul_le_mul_of_nonneg_left hsum_le hmax_nn]
      · -- E2b: `Qu ≤ Lprof k y - QB - (1 - t)` and `QB ≤ Lprof k z`
        have hQu_ub : Qu ≤ Lprof s w q k y - QB - (1 - t) := by nlinarith [hLy_ge, hWB_ge1, ht1]
        nlinarith [hcomb, hQu_ub, hQB_le_Lz, ht0, ht1]

private lemma verifyStep_sound {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    {k M G nsub W_prev W_cap : ℕ} (hk : 2 ≤ k) (hG : 0 < G) (hdiv : dpS % (G : ℤ) = 0)
    (hdiv2 : nsub = 0 ∨ dpS % (2 * (G : ℤ) * (nsub : ℤ)) = 0)
    {M_k_num z_min : ℤ} {U U' : List ℤ}
    (hUM : U.getD M 0 = 0)
    (hWprev : ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = k), w u ≤ (W_prev : ℝ))
    (hWcap : ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = k + 1), w u ≤ (W_cap : ℝ))
    (hMk : ∀ u, s.layer u = k → q u ≤ (M_k_num : ℝ) / (G : ℝ))
    (hgrid : ∀ m ≤ M, Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) ≤ (U.getD m 0 : ℝ) / (dpS : ℝ))
    (hok : verifyStep U U' W_prev W_cap M_k_num z_min M G nsub = true) :
    U'.getD M 0 = 0 ∧ (∀ m < M, U'.getD (m + 1) 0 ≤ U'.getD m 0) ∧
    ∀ m ≤ M, Lprof s w q (k + 1) (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) ≤ (U'.getD m 0 : ℝ) / (dpS : ℝ) := by
  unfold verifyStep at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨hni, hall⟩
  unfold checkNoninc at hni
  simp only [Bool.and_eq_true, beq_iff_eq] at hni
  have hUM' : U'.getD M 0 = 0 := hni.1.2
  have hnoninc' : ∀ m < M, U'.getD (m + 1) 0 ≤ U'.getD m 0 := fun m hm => by
    have := allNat_true hni.2 m hm; simpa [decide_eq_true_eq] using this
  refine ⟨hUM', hnoninc', ?_⟩
  have hGp : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hSp : (0 : ℝ) < (dpS : ℝ) := by norm_num [dpS]
  have hstep_eq : ((dpS / (G : ℤ) : ℤ) : ℝ) * (G : ℝ) = (dpS : ℝ) := by
    exact_mod_cast Int.ediv_mul_cancel_of_emod_eq_zero hdiv
  have hhalfS : ((dpS / 2 : ℤ) : ℝ) = (dpS : ℝ) / 2 := by norm_num [dpS]
  -- Single-point helper: when the non-shortcut check passes at `m ≤ M`, `Lprof (k+1) z_m ≤ U'[m] / dpS`.
  have hpoint : ∀ m ≤ M,
      (decide (0 ≤ U'.getD m 0) && decide (U.getD m 0 - dpS / 2 ≤ U'.getD m 0) &&
        (allNat G fun j =>
          let va := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) - (G : ℤ))
          let vb := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ))
          let dv := vb - va
          let v0 := va - dpS / 2
          quadLe dv (v0 + (j : ℤ) * dv) ((j : ℤ) * v0) (G : ℤ) (U'.getD m 0)) &&
        if z_min + (m : ℤ) < M_k_num then
          if nsub == 0 then
            allNat G fun j =>
              let va := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) - (G : ℤ))
              let vb := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ))
              let P0 := (G : ℤ) * (va - U.getD m 0 - 5 * (dpS / 2))
              let dP := (G : ℤ) * (vb - va)
              let jz : ℤ := (j : ℤ)
              quadLe (dpS + dP) (2 * dpS * jz + P0 + jz * dP)
                (dpS * jz * jz + jz * P0 + (G : ℤ) * (G : ℤ) * (U.getD m 0 - dpS / 2)) ((G : ℤ) * (G : ℤ)) (U'.getD m 0)
          else
            let K := G * nsub
            let Kz : ℤ := (K : ℤ)
            let nsubz : ℤ := (nsub : ℤ)
            let dzN := (M_k_num - (z_min + (m : ℤ))) * nsubz
            let subUnit := dpS / (2 * Kz)
            allNat G fun j =>
              let v0 := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) - (G : ℤ))
              let v1 := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ))
              let dv := v1 - v0
              let dP := (G : ℤ) * dv
              allNat nsub fun q =>
                let r := j * nsub + q
                let vaN := nsubz * v0 + (q : ℤ) * dv
                let rz : ℤ := (r : ℤ)
                let r1z : ℤ := rz + 1
                let denAl := dzN + Kz - r1z
                let rhs := U'.getD m 0 + (3 * rz + Kz) * subUnit
                let ok2a :=
                  if r1z * denAl ≥ Kz * dzN then
                    decide (r1z * vaN ≤ rhs * (Kz * nsubz))
                  else
                    decide (dzN * vaN ≤ rhs * (denAl * nsubz))
                if ok2a then true
                else
                  let P0 := (G : ℤ) * vaN - Kz * (U.getD m 0 + 5 * (dpS / 2))
                  quadLe (dpS + dP) (2 * dpS * rz + P0 + rz * dP)
                    (dpS * rz * rz + rz * P0 + Kz * Kz * (U.getD m 0 - dpS / 2)) (Kz * Kz) (U'.getD m 0)
        else true) = true →
      Lprof s w q (k + 1) (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) ≤ (U'.getD m 0 : ℝ) / (dpS : ℝ) := by
    intro m hm hm_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨⟨⟨h0u, hbase⟩, hE1⟩, hE2⟩
    have hL_eval := Lprof_le_evalGrid nn hw hG hdiv hUM hWprev hgrid
    have hgm := hgrid m hm
    -- Helper: split `t ∈ (0, 1)` into cell `j < G` and local `sr ∈ [0, 1]`
    have hcell : ∀ {t : ℝ}, 0 < t → t < 1 →
        ∃ j < G, ∃ sr : ℝ, 0 ≤ sr ∧ sr ≤ 1 ∧ t = ((j : ℝ) + sr) / (G : ℝ) ∧
          Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + t - 1) ≤
            ((1 - sr) * (evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) - (G : ℤ)) : ℝ) +
              sr * (evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ)) : ℝ)) / (dpS : ℝ) := by
      intro t ht0 ht1
      set j : ℕ := Int.toNat ⌊t * (G : ℝ)⌋
      have hnn : 0 ≤ ⌊t * (G : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg ht0.le hGp.le)
      have hj_eq : (j : ℝ) = (⌊t * (G : ℝ)⌋ : ℝ) := by dsimp [j]; exact_mod_cast Int.toNat_of_nonneg hnn
      have hjt_lo : (j : ℝ) ≤ t * (G : ℝ) := by rw [hj_eq]; exact Int.floor_le _
      have hjt_hi : t * (G : ℝ) < (j : ℝ) + 1 := by rw [hj_eq]; exact Int.lt_floor_add_one _
      have hjG : j < G := by
        have hlt : (j : ℝ) < (G : ℝ) := by nlinarith
        exact_mod_cast hlt
      set sr : ℝ := t * (G : ℝ) - (j : ℝ)
      have hs0 : 0 ≤ sr := by dsimp [sr]; linarith
      have hs1 : sr ≤ 1 := by dsimp [sr]; linarith
      have ht_eq : t = ((j : ℝ) + sr) / (G : ℝ) := by dsimp [sr]; field_simp; ring
      have hy_lerp : ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + t - 1 =
          (1 - sr) * (((z_min + ((m : ℤ) + (j : ℤ) - (G : ℤ)) : ℤ) : ℝ) / (G : ℝ)) +
          sr * (((z_min + ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ)) : ℤ) : ℝ) / (G : ℝ)) := by
        dsimp [sr]; push_cast; field_simp; ring
      refine ⟨j, hjG, sr, hs0, hs1, ht_eq, ?_⟩
      rw [hy_lerp]
      have h1 := Lprof_le_lerp (s := s) (q := q) nn hw k hs0 hs1
        (z1 := ((z_min + ((m : ℤ) + (j : ℤ) - (G : ℤ)) : ℤ) : ℝ) / (G : ℝ))
        (z2 := ((z_min + ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ)) : ℤ) : ℝ) / (G : ℝ))
      have h2 := hL_eval ((m : ℤ) + (j : ℤ) - (G : ℤ))
      have h3 := hL_eval ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ))
      have hm1 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - sr)
      have hm2 := mul_le_mul_of_nonneg_left h3 hs0
      linarith [show (1 - sr) * ((evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) - (G : ℤ)) : ℝ) / (dpS : ℝ)) +
          sr * ((evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ)) : ℝ) / (dpS : ℝ)) =
          ((1 - sr) * (evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) - (G : ℤ)) : ℝ) +
            sr * (evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ)) : ℝ)) / (dpS : ℝ) by ring]
    rcases layer_step_ineqs valid nn edge hw hq wt mom hk hMk (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) with
      hB | ⟨t, ht, hE1_t⟩ | ⟨hzm_lt, t, ht, hE2a_t, hE2b_t⟩
    · have h0r : (0 : ℝ) ≤ (U'.getD m 0 : ℝ) / (dpS : ℝ) := div_nonneg (by exact_mod_cast h0u) hSp.le
      have hbr : (U.getD m 0 : ℝ) / (dpS : ℝ) - 1 / 2 ≤ (U'.getD m 0 : ℝ) / (dpS : ℝ) := by
        have hsub : (U.getD m 0 : ℝ) - ((dpS / 2 : ℤ) : ℝ) ≤ (U'.getD m 0 : ℝ) := by exact_mod_cast hbase
        rw [hhalfS] at hsub
        have hdiv_le := div_le_div_of_nonneg_right hsub hSp.le
        have hrew : ((U.getD m 0 : ℝ) - (dpS : ℝ) / 2) / (dpS : ℝ) = (U.getD m 0 : ℝ) / (dpS : ℝ) - 1 / 2 := by
          field_simp
        linarith
      exact le_trans hB (max_le h0r (by linarith))
    · obtain ⟨j, hjG, sr, hs0, hs1, ht_eq, hLy⟩ := hcell ht.1 ht.2
      have hqok := quadLe_sound (allNat_true hE1 j hjG) hs0 hs1
      set va := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) - (G : ℤ))
      set vb := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ))
      have h1 : t * (Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + t - 1) - 1 / 2) ≤
          (((j : ℝ) + sr) / (G : ℝ)) * (((1 - sr) * (va : ℝ) + sr * (vb : ℝ)) / (dpS : ℝ) - 1 / 2) := by
        rw [← ht_eq]; exact mul_le_mul_of_nonneg_left (by linarith) ht.1.le
      have hident : (((j : ℝ) + sr) / (G : ℝ)) * (((1 - sr) * (va : ℝ) + sr * (vb : ℝ)) / (dpS : ℝ) - 1 / 2) =
          (((vb - va : ℤ) : ℝ) * sr ^ 2 +
            ((va - dpS / 2 + (j : ℤ) * (vb - va) : ℤ) : ℝ) * sr +
            ((j : ℤ) * (va - dpS / 2) : ℤ) : ℝ) / ((G : ℝ) * (dpS : ℝ)) := by
        push_cast; rw [hhalfS]; field_simp; ring
      rw [hident] at h1
      have h2 : (((vb - va : ℤ) : ℝ) * sr ^ 2 + ((va - dpS / 2 + (j : ℤ) * (vb - va) : ℤ) : ℝ) * sr +
          ((j : ℤ) * (va - dpS / 2) : ℤ) : ℝ) / ((G : ℝ) * (dpS : ℝ)) ≤ (U'.getD m 0 : ℝ) / (dpS : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hSp]
        have hmul := mul_le_mul_of_nonneg_right hqok hSp.le
        have hGr : ((G : ℤ) : ℝ) = (G : ℝ) := by simp
        rw [hGr] at hmul
        linarith
      linarith
    · -- E2 branch: first prove `z_min + m < M_k_num`
      have hzm_int : z_min + (m : ℤ) < M_k_num := by
        have : ((z_min + (m : ℤ) : ℤ) : ℝ) < (M_k_num : ℝ) := by
          rwa [div_lt_div_iff_of_pos_right hGp] at hzm_lt
        exact_mod_cast this
      rw [if_pos hzm_int] at hE2
      by_cases hns0 : nsub = 0
      · -- Pure quadratic E2b (`nsub = 0`)
        simp only [hns0, beq_self_eq_true, ↓reduceIte] at hE2
        obtain ⟨j, hjG, sr, hs0, hs1, ht_eq, hLy⟩ := hcell ht.1 ht.2
        have hqok := quadLe_sound (allNat_true hE2 j hjG) hs0 hs1
        set va := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) - (G : ℤ))
        set vb := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ))
        have h1 : t ^ 2 + t * (Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + t - 1) -
              Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) - 5 / 2) +
              Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) - 1 / 2 ≤
            (((j : ℝ) + sr) / (G : ℝ)) ^ 2 +
            (((j : ℝ) + sr) / (G : ℝ)) * (((1 - sr) * (va : ℝ) + sr * (vb : ℝ)) / (dpS : ℝ) -
              (U.getD m 0 : ℝ) / (dpS : ℝ) - 5 / 2) + (U.getD m 0 : ℝ) / (dpS : ℝ) - 1 / 2 := by
          rw [← ht_eq]
          have h1a := mul_le_mul_of_nonneg_left hLy ht.1.le
          have h1b := mul_le_mul_of_nonneg_left hgm (by linarith [ht.2] : 0 ≤ 1 - t)
          linarith
        have hident : (((j : ℝ) + sr) / (G : ℝ)) ^ 2 +
            (((j : ℝ) + sr) / (G : ℝ)) * (((1 - sr) * (va : ℝ) + sr * (vb : ℝ)) / (dpS : ℝ) -
              (U.getD m 0 : ℝ) / (dpS : ℝ) - 5 / 2) + (U.getD m 0 : ℝ) / (dpS : ℝ) - 1 / 2 =
            (((dpS + (G : ℤ) * (vb - va) : ℤ) : ℝ) * sr ^ 2 +
              ((2 * dpS * (j : ℤ) + (G : ℤ) * (va - U.getD m 0 - 5 * (dpS / 2)) + (j : ℤ) * ((G : ℤ) * (vb - va)) : ℤ) : ℝ) * sr +
              ((dpS * (j : ℤ) * (j : ℤ) + (j : ℤ) * ((G : ℤ) * (va - U.getD m 0 - 5 * (dpS / 2))) + (G : ℤ) * (G : ℤ) * (U.getD m 0 - dpS / 2) : ℤ) : ℝ)) /
            (((G : ℝ) * (G : ℝ)) * (dpS : ℝ)) := by
          push_cast; rw [hhalfS]; field_simp; ring
        rw [hident] at h1
        have h2 : (((dpS + (G : ℤ) * (vb - va) : ℤ) : ℝ) * sr ^ 2 +
            ((2 * dpS * (j : ℤ) + (G : ℤ) * (va - U.getD m 0 - 5 * (dpS / 2)) + (j : ℤ) * ((G : ℤ) * (vb - va)) : ℤ) : ℝ) * sr +
            ((dpS * (j : ℤ) * (j : ℤ) + (j : ℤ) * ((G : ℤ) * (va - U.getD m 0 - 5 * (dpS / 2))) + (G : ℤ) * (G : ℤ) * (U.getD m 0 - dpS / 2) : ℤ) : ℝ)) /
            (((G : ℝ) * (G : ℝ)) * (dpS : ℝ)) ≤ (U'.getD m 0 : ℝ) / (dpS : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hSp]
          have hmul := mul_le_mul_of_nonneg_right hqok hSp.le
          have hG2 : (((G : ℤ) * (G : ℤ) : ℤ) : ℝ) = (G : ℝ) * (G : ℝ) := by push_cast; ring
          rw [hG2] at hmul
          linarith
        linarith
      · -- Hybrid E2a || E2b (`nsub > 0`)
        have hns_pos : 0 < nsub := Nat.pos_of_ne_zero hns0
        have hdivK : dpS % (2 * (G : ℤ) * (nsub : ℤ)) = 0 := hdiv2.resolve_left hns0
        simp only [beq_iff_eq, hns0, ↓reduceIte] at hE2
        obtain ⟨j, hjG, sr, hs0, hs1, ht_eq, hLy_coarse⟩ := hcell ht.1 ht.2
        have hns_r : (0 : ℝ) < (nsub : ℝ) := Nat.cast_pos.mpr hns_pos
        -- Subdivide `sr ∈ [0, 1]` into subcell `q < nsub` and local `σ ∈ [0, 1]`
        -- Note `sr = 1` is impossible since `sr = t * G - j < 1`! Actually `sr ≤ 1` and if `sr = 1` take `q = nsub - 1, σ = 1`!
        obtain ⟨qIdx, hq_lt, σ, hσ0, hσ1, hsr_eq⟩ :
            ∃ qIdx < nsub, ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ sr = ((qIdx : ℝ) + σ) / (nsub : ℝ) := by
          by_cases h1 : sr < 1
          · set qIdx : ℕ := Int.toNat ⌊sr * (nsub : ℝ)⌋
            have hnn : 0 ≤ ⌊sr * (nsub : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg hs0 hns_r.le)
            have hq_eq : (qIdx : ℝ) = (⌊sr * (nsub : ℝ)⌋ : ℝ) := by dsimp [qIdx]; exact_mod_cast Int.toNat_of_nonneg hnn
            have hq_lo : (qIdx : ℝ) ≤ sr * (nsub : ℝ) := by rw [hq_eq]; exact Int.floor_le _
            have hq_hi : sr * (nsub : ℝ) < (qIdx : ℝ) + 1 := by rw [hq_eq]; exact Int.lt_floor_add_one _
            have hqlt : qIdx < nsub := by
              have hlt : (qIdx : ℝ) < (nsub : ℝ) := by nlinarith only [hq_lo, h1, hns_r]
              exact_mod_cast hlt
            exact ⟨qIdx, hqlt, sr * (nsub : ℝ) - (qIdx : ℝ), by linarith only [hq_lo], by linarith only [hq_hi], by field_simp; ring⟩
          · have hsr1 : sr = 1 := le_antisymm hs1 (le_of_not_gt h1)
            refine ⟨nsub - 1, by omega, 1, by norm_num, le_rfl, ?_⟩
            rw [hsr1, Nat.cast_sub hns_pos]; push_cast; field_simp; ring
        have hok_q := allNat_true (allNat_true hE2 j hjG) qIdx hq_lt
        set v0 := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) - (G : ℤ))
        set v1 := evalGrid U ((W_prev : ℤ) * (dpS / (G : ℤ))) M ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ))
        set r : ℕ := j * nsub + qIdx
        set K : ℕ := G * nsub
        have hKp : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
        have ht_sub : t = ((r : ℝ) + σ) / (K : ℝ) := by
          rw [ht_eq, hsr_eq]; dsimp [r, K]; push_cast; field_simp; ring
        have hsub_eq : ((dpS / (2 * ((K : ℕ) : ℤ)) : ℤ) : ℝ) * (2 * (K : ℝ)) = (dpS : ℝ) := by
          have hdivK' : dpS % (2 * (K : ℤ)) = 0 := by
            dsimp [K]; simpa [mul_assoc] using hdivK
          have hd : (dpS / (2 * (K : ℤ))) * (2 * (K : ℤ)) = dpS :=
            Int.ediv_mul_cancel_of_emod_eq_zero hdivK'
          have : (((dpS / (2 * (K : ℤ))) * (2 * (K : ℤ)) : ℤ) : ℝ) = (dpS : ℝ) := by exact_mod_cast hd
          push_cast at this; linarith only [this]
        by_cases hok2a :
            (if ((r : ℤ) + 1) * ((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1)) ≥
                (K : ℤ) * ((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ)) then
              decide (((r : ℤ) + 1) * ((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0)) ≤
                (U'.getD m 0 + (3 * (r : ℤ) + (K : ℤ)) * (dpS / (2 * (K : ℤ)))) * ((K : ℤ) * (nsub : ℤ)))
            else
              decide (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ)) * ((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0)) ≤
                (U'.getD m 0 + (3 * (r : ℤ) + (K : ℤ)) * (dpS / (2 * (K : ℤ)))) *
                  (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1)) * (nsub : ℤ)))) = true
        · -- Subbranch E2a holds!
          -- First bound `Lprof k (z_m + t - 1) ≤ vaN / (nsub * dpS)`
          have hLy_vaN : Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + t - 1) ≤
              (((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0) : ℤ) : ℝ) / ((nsub : ℝ) * (dpS : ℝ)) := by
            have hanti : Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + t - 1) ≤
                Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + (r : ℝ) / (K : ℝ) - 1) :=
              Lprof_anti (s := s) (q := q) nn hw k (by
                rw [ht_sub]
                have hrK : (r : ℝ) / (K : ℝ) ≤ ((r : ℝ) + σ) / (K : ℝ) :=
                  div_le_div_of_nonneg_right (by linarith only [hσ0]) hKp.le
                linarith only [hrK])
            have hlerp_pt : ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + (r : ℝ) / (K : ℝ) - 1 =
                (1 - (qIdx : ℝ) / (nsub : ℝ)) * (((z_min + ((m : ℤ) + (j : ℤ) - (G : ℤ)) : ℤ) : ℝ) / (G : ℝ)) +
                ((qIdx : ℝ) / (nsub : ℝ)) * (((z_min + ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ)) : ℤ) : ℝ) / (G : ℝ)) := by
              dsimp [r, K]; push_cast; field_simp; ring
            have hq0 : 0 ≤ (qIdx : ℝ) / (nsub : ℝ) := by positivity
            have hq1 : (qIdx : ℝ) / (nsub : ℝ) ≤ 1 := (div_le_one hns_r).mpr (by exact_mod_cast hq_lt.le)
            have h1 := Lprof_le_lerp (s := s) (q := q) nn hw k hq0 hq1
              (z1 := ((z_min + ((m : ℤ) + (j : ℤ) - (G : ℤ)) : ℤ) : ℝ) / (G : ℝ))
              (z2 := ((z_min + ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ)) : ℤ) : ℝ) / (G : ℝ))
            have h2 := hL_eval ((m : ℤ) + (j : ℤ) - (G : ℤ))
            have h3 := hL_eval ((m : ℤ) + (j : ℤ) + 1 - (G : ℤ))
            have hm1 := mul_le_mul_of_nonneg_left h2 (by linarith only [hq1] : 0 ≤ 1 - (qIdx : ℝ) / (nsub : ℝ))
            have hm2 := mul_le_mul_of_nonneg_left h3 hq0
            have heq : (1 - (qIdx : ℝ) / (nsub : ℝ)) * ((v0 : ℝ) / (dpS : ℝ)) + ((qIdx : ℝ) / (nsub : ℝ)) * ((v1 : ℝ) / (dpS : ℝ)) =
                (((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0) : ℤ) : ℝ) / ((nsub : ℝ) * (dpS : ℝ)) := by
              push_cast; field_simp; ring
            rw [hlerp_pt] at hanti
            dsimp only [v0, v1] at heq
            linarith only [hanti, h1, hm1, hm2, heq]
          have hvaN_nn : 0 ≤ (((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0) : ℤ) : ℝ) / ((nsub : ℝ) * (dpS : ℝ)) :=
            le_trans (Lprof_nonneg nn hw k _) hLy_vaN
          -- Bound `t ≤ (r+1)/K` and `dz/(dz + 1 - t) ≤ dzN / denAl`
          have hr1_le : r + 1 ≤ K := by
            have h1 : j + 1 ≤ G := hjG
            have h2 : j * nsub + qIdx + 1 ≤ (j + 1) * nsub := by nlinarith only [hq_lt]
            have h3 : (j + 1) * nsub ≤ G * nsub := Nat.mul_le_mul_right nsub h1
            dsimp [r, K]; omega
          have ht_le_sb : t ≤ ((r : ℝ) + 1) / (K : ℝ) := by
            rw [ht_sub]; exact div_le_div_of_nonneg_right (by linarith only [hσ1]) hKp.le
          have hdz_pos : 0 < (M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) := by linarith only [hzm_lt]
          have hdenAl_pos : (0 : ℤ) < (M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1) := by
            have h1 : (0 : ℤ) < M_k_num - (z_min + (m : ℤ)) := by omega
            have h2 : (0 : ℤ) < (nsub : ℤ) := by omega
            have h3 : (r : ℤ) + 1 ≤ (K : ℤ) := by exact_mod_cast hr1_le
            nlinarith only [h1, h2, h3]
          have hdenAl_posr : (0 : ℝ) < (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1) : ℤ) : ℝ) := by
            exact_mod_cast hdenAl_pos
          have hal_le : ((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) /
              (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) + 1 - t) ≤
              (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) : ℤ) : ℝ) /
              (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1) : ℤ) : ℝ) := by
            have hrew : (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) : ℤ) : ℝ) /
                (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1) : ℤ) : ℝ) =
                ((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) /
                (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) + 1 - ((r : ℝ) + 1) / (K : ℝ)) := by
              dsimp [K]; push_cast; field_simp
            rw [hrew]
            have hden2 : 0 < ((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) + 1 - ((r : ℝ) + 1) / (K : ℝ) := by
              have hrK : ((r : ℝ) + 1) / (K : ℝ) ≤ 1 := (div_le_one hKp).mpr (by exact_mod_cast hr1_le)
              linarith only [hdz_pos, hrK]
            exact div_le_div_of_nonneg_left hdz_pos.le hden2 (by linarith only [ht_le_sb])
          have hshift : (3 * ((r : ℝ) / (K : ℝ)) + 1) / 2 ≤ (3 * t + 1) / 2 := by
            rw [ht_sub]
            have hrK : (r : ℝ) / (K : ℝ) ≤ ((r : ℝ) + σ) / (K : ℝ) :=
              div_le_div_of_nonneg_right (by linarith only [hσ0]) hKp.le
            linarith only [hrK]
          have hrhs_eq : (((U'.getD m 0 + (3 * (r : ℤ) + (K : ℤ)) * (dpS / (2 * (K : ℤ))) : ℤ) : ℝ)) / (dpS : ℝ) =
              (U'.getD m 0 : ℝ) / (dpS : ℝ) + (3 * ((r : ℝ) / (K : ℝ)) + 1) / 2 := by
            push_cast
            have h2Kne : 2 * (K : ℝ) ≠ 0 := by positivity
            have hdiv_eq : ((dpS / (2 * (K : ℤ)) : ℤ) : ℝ) = (dpS : ℝ) / (2 * (K : ℝ)) :=
              eq_div_of_mul_eq h2Kne hsub_eq
            rw [hdiv_eq]; field_simp
          split_ifs at hok2a with hcmp
          · simp only [decide_eq_true_eq] at hok2a
            have hcmp_r : (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) : ℤ) : ℝ) /
                (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1) : ℤ) : ℝ) ≤
                ((r : ℝ) + 1) / (K : ℝ) := by
              rw [div_le_div_iff₀ hdenAl_posr hKp]
              have hr : (((K : ℤ) * ((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ)) : ℤ) : ℝ) ≤
                  ((((r : ℤ) + 1) * ((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1)) : ℤ) : ℝ) := by
                exact_mod_cast hcmp
              push_cast at hr ⊢; linarith only [hr]
            have hmax_le : max t (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) /
                (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) + 1 - t)) ≤
                ((r : ℝ) + 1) / (K : ℝ) := max_le ht_le_sb (le_trans hal_le hcmp_r)
            have hprod : ((r : ℝ) + 1) / (K : ℝ) *
                ((((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0) : ℤ) : ℝ) / ((nsub : ℝ) * (dpS : ℝ))) ≤
                (U'.getD m 0 : ℝ) / (dpS : ℝ) + (3 * ((r : ℝ) / (K : ℝ)) + 1) / 2 := by
              rw [← hrhs_eq, div_mul_div_comm, div_le_div_iff₀ (by positivity) hSp]
              have hr : ((((r : ℤ) + 1) * ((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0)) : ℤ) : ℝ) ≤
                  (((U'.getD m 0 + (3 * (r : ℤ) + (K : ℤ)) * (dpS / (2 * (K : ℤ)))) * ((K : ℤ) * (nsub : ℤ)) : ℤ) : ℝ) := by
                exact_mod_cast hok2a
              have hmul := mul_le_mul_of_nonneg_right hr hSp.le
              push_cast at hmul ⊢; linarith only [hmul]
            have h1 : max t (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) /
                (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) + 1 - t)) *
                Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + t - 1) ≤
                ((r : ℝ) + 1) / (K : ℝ) *
                ((((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0) : ℤ) : ℝ) / ((nsub : ℝ) * (dpS : ℝ))) := by
              have hnn1 : 0 ≤ max t (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) /
                  (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) + 1 - t)) :=
                le_trans ht.1.le (le_max_left _ _)
              have hnn2 : 0 ≤ Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + t - 1) := Lprof_nonneg nn hw k _
              exact mul_le_mul hmax_le hLy_vaN hnn2 (le_trans hnn1 hmax_le)
            linarith only [hE2a_t, h1, hprod, hshift]
          · push Not at hcmp
            simp only [decide_eq_true_eq] at hok2a
            have hcmp_r : ((r : ℝ) + 1) / (K : ℝ) ≤
                (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) : ℤ) : ℝ) /
                (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1) : ℤ) : ℝ) := by
              rw [div_le_div_iff₀ hKp hdenAl_posr]
              have hr : ((((r : ℤ) + 1) * ((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1)) : ℤ) : ℝ) ≤
                  (((K : ℤ) * ((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ)) : ℤ) : ℝ) := by
                exact_mod_cast hcmp.le
              push_cast at hr ⊢; linarith only [hr]
            have hmax_le : max t (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) /
                (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) + 1 - t)) ≤
                (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) : ℤ) : ℝ) /
                (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1) : ℤ) : ℝ) :=
              max_le (le_trans ht_le_sb hcmp_r) hal_le
            have hprod : (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) : ℤ) : ℝ) /
                (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1) : ℤ) : ℝ) *
                ((((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0) : ℤ) : ℝ) / ((nsub : ℝ) * (dpS : ℝ))) ≤
                (U'.getD m 0 : ℝ) / (dpS : ℝ) + (3 * ((r : ℝ) / (K : ℝ)) + 1) / 2 := by
              rw [← hrhs_eq, div_mul_div_comm, div_le_div_iff₀ (by positivity) hSp]
              have hr : ((((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ)) * ((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0)) : ℤ) : ℝ) ≤
                  (((U'.getD m 0 + (3 * (r : ℤ) + (K : ℤ)) * (dpS / (2 * (K : ℤ)))) *
                    (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1)) * (nsub : ℤ)) : ℤ) : ℝ) := by
                exact_mod_cast hok2a
              have hmul := mul_le_mul_of_nonneg_right hr hSp.le
              push_cast at hmul ⊢; linarith only [hmul]
            have h1 : max t (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) /
                (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) + 1 - t)) *
                Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + t - 1) ≤
                (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) : ℤ) : ℝ) /
                (((M_k_num - (z_min + (m : ℤ))) * (nsub : ℤ) + (K : ℤ) - ((r : ℤ) + 1) : ℤ) : ℝ) *
                ((((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0) : ℤ) : ℝ) / ((nsub : ℝ) * (dpS : ℝ))) := by
              have hnn1 : 0 ≤ max t (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) /
                  (((M_k_num : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) + 1 - t)) :=
                le_trans ht.1.le (le_max_left _ _)
              have hnn2 : 0 ≤ Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + t - 1) := Lprof_nonneg nn hw k _
              exact mul_le_mul hmax_le hLy_vaN hnn2 (le_trans hnn1 hmax_le)
            linarith only [hE2a_t, h1, hprod, hshift]
        · -- Subbranch E2b holds!
          rw [if_neg hok2a] at hok_q
          have hqok := quadLe_sound hok_q hσ0 hσ1
          have h1 : t ^ 2 + t * (Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) + t - 1) -
                Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) - 5 / 2) +
                Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) - 1 / 2 ≤
              (((r : ℝ) + σ) / (K : ℝ)) ^ 2 +
              (((r : ℝ) + σ) / (K : ℝ)) * (((1 - ((qIdx : ℝ) + σ) / (nsub : ℝ)) * (v0 : ℝ) +
                (((qIdx : ℝ) + σ) / (nsub : ℝ)) * (v1 : ℝ)) / (dpS : ℝ) -
                (U.getD m 0 : ℝ) / (dpS : ℝ) - 5 / 2) + (U.getD m 0 : ℝ) / (dpS : ℝ) - 1 / 2 := by
            rw [← ht_sub, ← hsr_eq]
            have h1a := mul_le_mul_of_nonneg_left hLy_coarse ht.1.le
            have h1b := mul_le_mul_of_nonneg_left hgm (by linarith only [ht.2] : 0 ≤ 1 - t)
            linarith only [h1a, h1b]
          have hident : (((r : ℝ) + σ) / (K : ℝ)) ^ 2 +
              (((r : ℝ) + σ) / (K : ℝ)) * (((1 - ((qIdx : ℝ) + σ) / (nsub : ℝ)) * (v0 : ℝ) +
                (((qIdx : ℝ) + σ) / (nsub : ℝ)) * (v1 : ℝ)) / (dpS : ℝ) -
                (U.getD m 0 : ℝ) / (dpS : ℝ) - 5 / 2) + (U.getD m 0 : ℝ) / (dpS : ℝ) - 1 / 2 =
              (((dpS + (G : ℤ) * (v1 - v0) : ℤ) : ℝ) * σ ^ 2 +
                ((2 * dpS * (r : ℤ) + ((G : ℤ) * ((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0)) -
                  (K : ℤ) * (U.getD m 0 + 5 * (dpS / 2))) + (r : ℤ) * ((G : ℤ) * (v1 - v0)) : ℤ) : ℝ) * σ +
                ((dpS * (r : ℤ) * (r : ℤ) + (r : ℤ) * ((G : ℤ) * ((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0)) -
                  (K : ℤ) * (U.getD m 0 + 5 * (dpS / 2))) + (K : ℤ) * (K : ℤ) * (U.getD m 0 - dpS / 2) : ℤ) : ℝ)) /
              (((K : ℝ) * (K : ℝ)) * (dpS : ℝ)) := by
            dsimp [K, r]; push_cast; rw [hhalfS]; field_simp; ring
          rw [hident] at h1
          have h2 : (((dpS + (G : ℤ) * (v1 - v0) : ℤ) : ℝ) * σ ^ 2 +
              ((2 * dpS * (r : ℤ) + ((G : ℤ) * ((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0)) -
                (K : ℤ) * (U.getD m 0 + 5 * (dpS / 2))) + (r : ℤ) * ((G : ℤ) * (v1 - v0)) : ℤ) : ℝ) * σ +
              ((dpS * (r : ℤ) * (r : ℤ) + (r : ℤ) * ((G : ℤ) * ((nsub : ℤ) * v0 + (qIdx : ℤ) * (v1 - v0)) -
                (K : ℤ) * (U.getD m 0 + 5 * (dpS / 2))) + (K : ℤ) * (K : ℤ) * (U.getD m 0 - dpS / 2) : ℤ) : ℝ)) /
              (((K : ℝ) * (K : ℝ)) * (dpS : ℝ)) ≤ (U'.getD m 0 : ℝ) / (dpS : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hSp]
            have hmul := mul_le_mul_of_nonneg_right hqok hSp.le
            have hK2 : (((K : ℤ) * (K : ℤ) : ℤ) : ℝ) = (K : ℝ) * (K : ℝ) := by push_cast; ring
            rw [hK2] at hmul
            linarith only [hmul]
          linarith only [hE2b_t, h1, h2]
  -- Backward induction on `d = M - m`
  suffices h : ∀ d m, m ≤ M → M - m = d →
      Lprof s w q (k + 1) (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) ≤ (U'.getD m 0 : ℝ) / (dpS : ℝ) by
    intro m hm; exact h (M - m) m hm rfl
  intro d
  induction d with
  | zero =>
    intro m hm hd
    have heq : m = M := by omega
    subst m
    have hm_ok := allNat_true hall M (by omega)
    rw [if_neg (by simp)] at hm_ok
    exact hpoint M le_rfl hm_ok
  | succ d ih =>
    intro m hm hd
    have hm_lt : m < M := by omega
    have hm_ok := allNat_true hall m (by omega)
    by_cases hshort : U'.getD (m + 1) 0 + (W_cap : ℤ) * (dpS / (G : ℤ)) ≤ U'.getD m 0
    · have hih := ih (m + 1) (by omega) (by omega)
      have hle_z : ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) ≤ ((z_min + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (G : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : z_min + (m : ℤ) ≤ z_min + ((m + 1 : ℕ) : ℤ))) hGp.le
      have hsl := Lprof_slope (s := s) (q := q) nn hw (k + 1) hle_z
      have hdiff : ((z_min + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (G : ℝ) - ((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ) =
          1 / (G : ℝ) := by push_cast; ring
      rw [hdiff] at hsl
      have hWmul := mul_le_mul_of_nonneg_right hWcap (by positivity : (0 : ℝ) ≤ 1 / (G : ℝ))
      have hsh_r : (U'.getD (m + 1) 0 : ℝ) / (dpS : ℝ) + (W_cap : ℝ) * (1 / (G : ℝ)) ≤ (U'.getD m 0 : ℝ) / (dpS : ℝ) := by
        have h1 : (U'.getD (m + 1) 0 : ℝ) + (W_cap : ℝ) * ((dpS / (G : ℤ) : ℤ) : ℝ) ≤ (U'.getD m 0 : ℝ) := by
          have : ((U'.getD (m + 1) 0 + (W_cap : ℤ) * (dpS / (G : ℤ)) : ℤ) : ℝ) ≤ (U'.getD m 0 : ℝ) := by exact_mod_cast hshort
          push_cast at this; linarith
        have h2 : (W_cap : ℝ) * (1 / (G : ℝ)) = ((W_cap : ℝ) * ((dpS / (G : ℤ) : ℤ) : ℝ)) / (dpS : ℝ) := by
          have hstep_val : ((dpS / (G : ℤ) : ℤ) : ℝ) = (dpS : ℝ) / (G : ℝ) :=
            eq_div_of_mul_eq hGp.ne' hstep_eq
          rw [hstep_val]; field_simp
        rw [h2, ← add_div]
        exact div_le_div_of_nonneg_right h1 hSp.le
      linarith
    · rw [if_neg (fun h => by simp only [decide_eq_true_eq] at h; exact hshort h.2)] at hm_ok
      exact hpoint m hm hm_ok

/-! ### Final-layer soundness (`verifyL2Final_sound`, `verifyFinal_sound`) -/

private lemma verifyL2Final_sound {N : ℕ} {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    {U : List ℤ} {z_min tgtNum tgtDen : ℤ} {M G : ℕ}
    (hG : 0 < G) (htD : 0 < tgtDen) (hUM : U.getD M 0 = 0)
    (hgrid : ∀ m ≤ M, Lprof s w q 2 (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) ≤ (U.getD m 0 : ℝ) / (dpS : ℝ))
    (htgt : (tgtNum : ℝ) / (tgtDen : ℝ) ≤ s.x i + 1 / 2)
    (hok : verifyL2Final U z_min M G tgtNum tgtDen = true) :
    s.layer i ≠ 2 := by
  intro hi2
  have hGp : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have htDp : (0 : ℝ) < (tgtDen : ℝ) := by exact_mod_cast htD
  have hSp : (0 : ℝ) < (dpS : ℝ) := by norm_num [dpS]
  have hL2_ge : (1 / 2 : ℝ) ≤ Lprof s w q 2 ((tgtNum : ℝ) / (tgtDen : ℝ) - 1) := by
    have h1 := w_mul_q_sub_left_ge_half nn edge hw hq i
    have hmem : i ∈ univ.filter (fun u : Fin N => s.layer u = 2) := mem_filter.mpr ⟨mem_univ i, hi2⟩
    have h2 : w i * max 0 (q i - (s.x i - 1 / 2)) ≤ Lprof s w q 2 (s.x i - 1 / 2) := by
      unfold Lprof
      exact Finset.single_le_sum (f := fun u => w u * max 0 (q u - (s.x i - 1 / 2)))
        (fun u _ => mul_nonneg (w_pos nn hw u).le (le_max_left _ _)) hmem
    have h3 : w i * (q i - (s.x i - 1 / 2)) ≤ w i * max 0 (q i - (s.x i - 1 / 2)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (w_pos nn hw i).le
    have h4 := Lprof_anti (s := s) (q := q) nn hw 2 (by linarith : (tgtNum : ℝ) / (tgtDen : ℝ) - 1 ≤ s.x i - 1 / 2)
    linarith
  unfold verifyL2Final at hok; dsimp only at hok
  set num : ℤ := (tgtNum - tgtDen) * (G : ℤ) - z_min * tgtDen
  by_cases hhi : num ≥ (M : ℤ) * tgtDen
  · have hge : ((z_min + (M : ℤ) : ℤ) : ℝ) / (G : ℝ) ≤ (tgtNum : ℝ) / (tgtDen : ℝ) - 1 := by
      have hr : (M : ℝ) * (tgtDen : ℝ) ≤ ((tgtNum : ℝ) - (tgtDen : ℝ)) * (G : ℝ) - (z_min : ℝ) * (tgtDen : ℝ) := by
        have : ((M : ℤ) * tgtDen : ℤ) ≤ num := hhi
        have hr' : (((M : ℤ) * tgtDen : ℤ) : ℝ) ≤ (num : ℝ) := by exact_mod_cast this
        dsimp [num] at hr'; push_cast at hr'; linarith
      have hrew : (tgtNum : ℝ) / (tgtDen : ℝ) - 1 - ((z_min + (M : ℤ) : ℤ) : ℝ) / (G : ℝ) =
          (((tgtNum : ℝ) - (tgtDen : ℝ)) * (G : ℝ) - (z_min : ℝ) * (tgtDen : ℝ) - (M : ℝ) * (tgtDen : ℝ)) /
          ((G : ℝ) * (tgtDen : ℝ)) := by push_cast; field_simp; ring
      linarith [div_nonneg (by linarith : 0 ≤ ((tgtNum : ℝ) - (tgtDen : ℝ)) * (G : ℝ) - (z_min : ℝ) * (tgtDen : ℝ) - (M : ℝ) * (tgtDen : ℝ))
        (by positivity : (0 : ℝ) ≤ (G : ℝ) * (tgtDen : ℝ))]
    have h1 := Lprof_anti (s := s) (q := q) nn hw 2 hge
    have h2 := hgrid M le_rfl
    rw [hUM, Int.cast_zero, zero_div] at h2; linarith
  · rw [if_neg hhi] at hok
    by_cases hlo : num < 0
    · rw [if_pos hlo] at hok; simp at hok
    · rw [if_neg hlo] at hok
      push Not at hhi hlo
      simp only [decide_eq_true_eq] at hok
      set k : ℕ := (num / tgtDen).toNat
      set rem : ℤ := num % tgtDen
      have hdm := Int.mul_ediv_add_emod num tgtDen
      have hq_nn : 0 ≤ num / tgtDen := Int.ediv_nonneg hlo htD.le
      have hk_eq : (k : ℤ) = num / tgtDen := Int.toNat_of_nonneg hq_nn
      have hrem0 : 0 ≤ rem := Int.emod_nonneg num htD.ne'
      have hrem_lt : rem < tgtDen := Int.emod_lt_of_pos num htD
      have hk_lt : k < M := by
        have : (k : ℤ) * tgtDen ≤ num := by rw [hk_eq]; linarith
        have : (k : ℤ) * tgtDen < (M : ℤ) * tgtDen := lt_of_le_of_lt this hhi
        have : (k : ℤ) < (M : ℤ) := by nlinarith
        omega
      have hk1_le : k + 1 ≤ M := by omega
      rw [if_pos hk1_le] at hok
      set θ : ℝ := (rem : ℝ) / (tgtDen : ℝ)
      have hθ0 : 0 ≤ θ := div_nonneg (by exact_mod_cast hrem0) htDp.le
      have hθ1 : θ ≤ 1 := (div_le_one htDp).mpr (by exact_mod_cast hrem_lt.le)
      have hy_lerp : (tgtNum : ℝ) / (tgtDen : ℝ) - 1 =
          (1 - θ) * (((z_min + (k : ℤ) : ℤ) : ℝ) / (G : ℝ)) +
          θ * (((z_min + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (G : ℝ)) := by
        have hnum_r : ((tgtNum : ℝ) - (tgtDen : ℝ)) * (G : ℝ) - (z_min : ℝ) * (tgtDen : ℝ) =
            (tgtDen : ℝ) * (k : ℝ) + (rem : ℝ) := by
          have : (num : ℝ) = (tgtDen : ℝ) * (num / tgtDen : ℤ) + (rem : ℝ) := by exact_mod_cast hdm.symm
          dsimp [num] at this; rw [← hk_eq] at this; push_cast at this; linarith
        dsimp [θ]; push_cast; field_simp; linarith
      have hlerp := Lprof_le_lerp (s := s) (q := q) nn hw 2 hθ0 hθ1
        (z1 := ((z_min + (k : ℤ) : ℤ) : ℝ) / (G : ℝ))
        (z2 := ((z_min + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (G : ℝ))
      have hg1 := hgrid k hk_lt.le
      have hg2 := hgrid (k + 1) hk1_le
      have hm1 := mul_le_mul_of_nonneg_left hg1 (by linarith : 0 ≤ 1 - θ)
      have hm2 := mul_le_mul_of_nonneg_left hg2 hθ0
      have hlt_half : (1 - θ) * ((U.getD k 0 : ℝ) / (dpS : ℝ)) + θ * ((U.getD (k + 1) 0 : ℝ) / (dpS : ℝ)) < 1 / 2 := by
        have hr : (2 * ((tgtDen - rem) * U.getD k 0 + rem * U.getD (k + 1) 0 : ℤ) : ℝ) < ((dpS * tgtDen : ℤ) : ℝ) := by
          exact_mod_cast hok
        push_cast at hr
        have hlhs : (1 - θ) * ((U.getD k 0 : ℝ) / (dpS : ℝ)) + θ * ((U.getD (k + 1) 0 : ℝ) / (dpS : ℝ)) =
            (((tgtDen : ℝ) - (rem : ℝ)) * (U.getD k 0 : ℝ) + (rem : ℝ) * (U.getD (k + 1) 0 : ℝ)) /
            ((dpS : ℝ) * (tgtDen : ℝ)) := by dsimp [θ]; field_simp
        rw [hlhs, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [hy_lerp] at hL2_ge; linarith

private lemma verifyFinal_sound {N : ℕ} {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (early : ∀ j, s.layer j < s.layer i → s.x j < s.x i)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    {k : ℕ} (hk : 2 ≤ k) {U : List ℤ} {z_min tgtNum tgtDen : ℤ} {M G : ℕ}
    (hG : 0 < G) (htD : 0 < tgtDen)
    (hgrid : ∀ m ≤ M, Lprof s w q k (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) ≤ (U.getD m 0 : ℝ) / (dpS : ℝ))
    (htgt : (tgtNum : ℝ) / (tgtDen : ℝ) ≤ s.x i + 1 / 2)
    (hok : verifyFinal U z_min M G tgtNum tgtDen = true) :
    s.layer i ≠ k + 1 := by
  intro hi_eq
  -- Step 1: By `support` + `early`, `i` has a unique support `u*` in layer `k` with `s.x u* = s.x i - 1 + t`, `t ∈ (0, 1)`
  obtain ⟨uStar, hfuStar, hmax_u⟩ := support (w_ge_one nn hw) wt (by omega : 1 < s.layer i)
  have huStar_k : s.layer uStar = k := by have := (edge i uStar hfuStar).1; omega
  have hxu_lt : s.x uStar < s.x i := early uStar (by omega)
  set z0 : ℝ := s.x i - 1 / 2
  set t : ℝ := s.x uStar + 1 / 2 - z0
  have ht1 : t < 1 := by dsimp [t, z0]; linarith
  have ht0 : 0 < t := by
    by_contra hle; push Not at hle
    have hqi_le : q i ≤ z0 := by
      have hmul : w i * q i ≤ w i * z0 := by
        rw [← mom i (by omega), ← wt i (by omega), Finset.sum_mul]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hfu : f i u = 0
        · simp [hfu]
        · have hle_u := hmax_u u hfu
          have hp := (edge i u hfu).2.2.2
          exact mul_le_mul_of_nonneg_left (by dsimp [t, z0] at hle ⊢; linarith) (nn i u)
      exact le_of_mul_le_mul_left hmul (w_pos nn hw i)
    have := w_mul_q_sub_left_ge_half nn edge hw hq i
    dsimp [z0] at hqi_le
    nlinarith [w_pos nn hw i]
  -- Unique support: any `u ≠ uStar` has `f i u = 0`
  have huniq : ∀ u : Fin N, u ≠ uStar → f i u = 0 := by
    intro u hne; by_contra hfu
    have hu_k : s.layer u = k := by have := (edge i u hfu).1; omega
    have hle_u := hmax_u u hfu
    have hsp := valid.2 u uStar hne (by rw [hu_k, huStar_k])
    rw [abs_of_nonpos (sub_nonpos.mpr hle_u)] at hsp
    have hp1 := (edge i u hfu).2.1.1
    have hp2 := (edge i u hfu).2.2.2
    dsimp [t, z0] at ht1; linarith
  have hfi_eq : f i uStar = w i := by
    rw [← wt i (by omega), Finset.sum_eq_single uStar (fun u _ hne => huniq u hne) (by simp)]
  have hfp_eq : f i uStar * p i uStar = w i * q i := by
    rw [← mom i (by omega), Finset.sum_eq_single uStar (fun u _ hne => by simp [huniq u hne]) (by simp)]
  have hwi_ge1 : 1 ≤ w i := w_ge_one nn hw i
  have hwi_ge_t : 1 ≤ 2 * t * w i := by
    have h1 := w_mul_q_sub_left_ge_half nn edge hw hq i
    have h2 : p i uStar ≤ z0 + t := by dsimp [t]; linarith [(edge i uStar hfuStar).2.2.2]
    have h3 : q i ≤ z0 + t := by
      have : w i * q i ≤ w i * (z0 + t) := by rw [← hfp_eq, hfi_eq]; exact mul_le_mul_of_nonneg_left h2 (w_pos nn hw i).le
      exact le_of_mul_le_mul_left this (w_pos nn hw i)
    dsimp [z0] at h3; nlinarith
  -- Bound `Lprof k (T - 2 + t) ≥ 1 + w i * (1 - t)`
  set y : ℝ := (tgtNum : ℝ) / (tgtDen : ℝ) - 2 + t
  have hy_le : y ≤ s.x uStar - 1 / 2 := by dsimp [y, t, z0]; linarith
  have hLy_ge : 1 + w i * (1 - t) ≤ Lprof s w q k y := by
    have hanti := Lprof_anti (s := s) (q := q) nn hw k hy_le
    have hmem : uStar ∈ univ.filter (fun u : Fin N => s.layer u = k) := mem_filter.mpr ⟨mem_univ uStar, huStar_k⟩
    have hsing : w uStar * max 0 (q uStar - (s.x uStar - 1 / 2)) ≤ Lprof s w q k (s.x uStar - 1 / 2) := by
      unfold Lprof
      exact Finset.single_le_sum (f := fun u => w u * max 0 (q u - (s.x uStar - 1 / 2)))
        (fun u _ => mul_nonneg (w_pos nn hw u).le (le_max_left _ _)) hmem
    have hQu : 1 + w i * (1 - t) ≤ w uStar * (q uStar - (s.x uStar - 1 / 2)) := by
      have h1 : w uStar * (q uStar - (s.x uStar - 1 / 2)) =
          1 / 2 + ∑ j : Fin N, f j uStar * (p j uStar - (s.x uStar - 1 / 2)) := by
        rw [mul_sub, hq uStar, hw uStar]
        have : ∑ j : Fin N, f j uStar * (p j uStar - (s.x uStar - 1 / 2)) =
            (∑ j, f j uStar * p j uStar) - (∑ j, f j uStar) * (s.x uStar - 1 / 2) := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [this]; ring
      have h2 : f i uStar * (p i uStar - (s.x uStar - 1 / 2)) ≤
          ∑ j : Fin N, f j uStar * (p j uStar - (s.x uStar - 1 / 2)) :=
        Finset.single_le_sum (f := fun j => f j uStar * (p j uStar - (s.x uStar - 1 / 2)))
          (fun j _ => by
            by_cases hfj : f j uStar = 0
            · simp [hfj]
            · exact mul_nonneg (nn j uStar) (by linarith [(edge j uStar hfj).2.2.1])) (mem_univ i)
      have h3 : f i uStar * (p i uStar - (s.x uStar - 1 / 2)) =
          w i * (q i - (s.x i - 1 / 2)) + w i * (1 - t) := by
        rw [mul_sub, hfp_eq, hfi_eq]; dsimp [t, z0]; ring
      have h4 := w_mul_q_sub_left_ge_half nn edge hw hq i
      linarith
    have hmax := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (q uStar - (s.x uStar - 1 / 2))) (w_pos nn hw uStar).le
    linarith
  -- Step 2: Unpack `verifyFinal` and locate grid cell `c < M` containing `y`
  unfold verifyFinal at hok; dsimp only at hok
  set Wcell : ℤ := 2 * tgtDen
  set D : ℤ := (G : ℤ) * Wcell
  set y0 : ℤ := (tgtNum - 2 * tgtDen) * 2 * (G : ℤ)
  set ymid : ℤ := (2 * tgtNum - 3 * tgtDen) * (G : ℤ)
  set y1 : ℤ := (tgtNum - tgtDen) * 2 * (G : ℤ)
  have hGp : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have htDp : (0 : ℝ) < (tgtDen : ℝ) := by exact_mod_cast htD
  have hSp : (0 : ℝ) < (dpS : ℝ) := by norm_num [dpS]
  have hWp : (0 : ℝ) < (Wcell : ℝ) := by dsimp [Wcell]; push_cast; linarith
  have hDp : (0 : ℝ) < (D : ℝ) := by dsimp [D]; push_cast; positivity
  by_cases hbad : (decide (y0 < z_min * Wcell) || decide (y1 > (z_min + (M : ℤ)) * Wcell)) = true
  · rw [if_pos hbad] at hok; simp at hok
  · rw [if_neg hbad] at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
    rcases hbad with ⟨hy0_ge, hy1_le⟩
    have hy_lo : ((z_min : ℤ) : ℝ) / (G : ℝ) ≤ y := by
      have hr : (z_min : ℝ) * (Wcell : ℝ) ≤ (y0 : ℝ) := by exact_mod_cast hy0_ge
      have hy0_eq : (y0 : ℝ) / (D : ℝ) = (tgtNum : ℝ) / (tgtDen : ℝ) - 2 := by
        dsimp [y0, D, Wcell]; push_cast; field_simp
      have : ((z_min : ℤ) : ℝ) / (G : ℝ) ≤ (y0 : ℝ) / (D : ℝ) := by
        rw [div_le_div_iff₀ hGp hDp]; dsimp [D]; push_cast; nlinarith
      dsimp [y]; linarith
    have hy_hi : y < ((z_min + (M : ℤ) : ℤ) : ℝ) / (G : ℝ) := by
      have hr : (y1 : ℝ) ≤ ((z_min + (M : ℤ) : ℤ) : ℝ) * (Wcell : ℝ) := by exact_mod_cast hy1_le
      have hy1_eq : (y1 : ℝ) / (D : ℝ) = (tgtNum : ℝ) / (tgtDen : ℝ) - 1 := by
        dsimp [y1, D, Wcell]; push_cast; field_simp
      have : (y1 : ℝ) / (D : ℝ) ≤ ((z_min + (M : ℤ) : ℤ) : ℝ) / (G : ℝ) := by
        rw [div_le_div_iff₀ hDp hGp]; dsimp [D]; push_cast at hr ⊢; nlinarith
      dsimp [y]; linarith
    -- Locate cell `c < M` such that `(z_min + c)/G ≤ y ≤ (z_min + c + 1)/G`
    set c : ℕ := Int.toNat ⌊y * (G : ℝ) - (z_min : ℝ)⌋
    have hfl_nn : 0 ≤ ⌊y * (G : ℝ) - (z_min : ℝ)⌋ := by
      apply Int.floor_nonneg.mpr
      have : (z_min : ℝ) ≤ y * (G : ℝ) := (div_le_iff₀ hGp).mp hy_lo
      linarith
    have hc_eq : (c : ℝ) = (⌊y * (G : ℝ) - (z_min : ℝ)⌋ : ℝ) := by
      dsimp [c]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hc_lo : ((z_min + (c : ℤ) : ℤ) : ℝ) / (G : ℝ) ≤ y := by
      have h1 : (c : ℝ) ≤ y * (G : ℝ) - (z_min : ℝ) := by rw [hc_eq]; exact Int.floor_le _
      rw [div_le_iff₀ hGp]; push_cast; linarith
    have hc_hi : y ≤ ((z_min + ((c + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (G : ℝ) := by
      have h1 : y * (G : ℝ) - (z_min : ℝ) < (c : ℝ) + 1 := by rw [hc_eq]; exact Int.lt_floor_add_one _
      rw [le_div_iff₀ hGp]; push_cast; linarith
    have hcM : c < M := by
      have h1 : y * (G : ℝ) < (z_min : ℝ) + (M : ℝ) := by
        have := (lt_div_iff₀ hGp).mp hy_hi; push_cast at this; linarith
      have h2 : (c : ℝ) ≤ y * (G : ℝ) - (z_min : ℝ) := by rw [hc_eq]; exact Int.floor_le _
      have : (c : ℝ) < (M : ℝ) := by linarith
      exact_mod_cast this
    have hc_ok := allNat_true hok c hcM
    simp only [Bool.and_eq_true] at hc_ok
    rcases hc_ok with ⟨hok1, hok2⟩
    set za : ℤ := (z_min + (c : ℤ)) * Wcell
    set zb : ℤ := (z_min + (c : ℤ) + 1) * Wcell
    set uk : ℤ := U.getD c 0
    set uk1 : ℤ := U.getD (c + 1) 0
    have hyD_lo : (za : ℝ) ≤ y * (D : ℝ) := by
      dsimp [za, D]; push_cast; rw [div_le_iff₀ hGp] at hc_lo; push_cast at hc_lo; nlinarith
    have hyD_hi : y * (D : ℝ) ≤ (zb : ℝ) := by
      dsimp [zb, D]; push_cast; rw [le_div_iff₀ hGp] at hc_hi; push_cast at hc_hi; nlinarith
    have hy0_eq : (y0 : ℝ) = ((tgtNum : ℝ) / (tgtDen : ℝ) - 2) * (D : ℝ) := by
      dsimp [y0, D, Wcell]; push_cast; field_simp
    have hymid_eq : (ymid : ℝ) = ((tgtNum : ℝ) / (tgtDen : ℝ) - 3 / 2) * (D : ℝ) := by
      dsimp [ymid, D, Wcell]; push_cast; field_simp
    have hy1_eq : (y1 : ℝ) = ((tgtNum : ℝ) / (tgtDen : ℝ) - 1) * (D : ℝ) := by
      dsimp [y1, D, Wcell]; push_cast; field_simp
    -- Linear interpolation upper bound on `Lprof k y` in terms of `y * D ∈ [za, zb]`
    have hLy_lin : Lprof s w q k y ≤
        ((uk : ℝ) * ((zb : ℝ) - y * (D : ℝ)) + (uk1 : ℝ) * (y * (D : ℝ) - (za : ℝ))) / ((dpS : ℝ) * (Wcell : ℝ)) := by
      set θ : ℝ := (y * (D : ℝ) - (za : ℝ)) / (Wcell : ℝ)
      have hzb_za : (zb : ℝ) - (za : ℝ) = (Wcell : ℝ) := by dsimp [za, zb]; push_cast; ring
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith only [hyD_lo]) hWp.le
      have hθ1 : θ ≤ 1 := (div_le_one hWp).mpr (by linarith only [hyD_hi, hzb_za])
      have hylerp : y = (1 - θ) * (((z_min + (c : ℤ) : ℤ) : ℝ) / (G : ℝ)) +
          θ * (((z_min + ((c + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (G : ℝ)) := by
        dsimp [θ, za, D]; push_cast; field_simp; ring
      have h1 := Lprof_le_lerp (s := s) (q := q) nn hw k hθ0 hθ1
        (z1 := ((z_min + (c : ℤ) : ℤ) : ℝ) / (G : ℝ))
        (z2 := ((z_min + ((c + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (G : ℝ))
      rw [← hylerp] at h1
      have hg1 := hgrid c hcM.le
      have hg2 := hgrid (c + 1) (by omega)
      have hm1 := mul_le_mul_of_nonneg_left hg1 (by linarith only [hθ1] : 0 ≤ 1 - θ)
      have hm2 := mul_le_mul_of_nonneg_left hg2 hθ0
      have hzb_eq : (zb : ℝ) = (za : ℝ) + (Wcell : ℝ) := by linarith only [hzb_za]
      have hrhs : (1 - θ) * ((uk : ℝ) / (dpS : ℝ)) + θ * ((uk1 : ℝ) / (dpS : ℝ)) =
          ((uk : ℝ) * ((zb : ℝ) - y * (D : ℝ)) + (uk1 : ℝ) * (y * (D : ℝ) - (za : ℝ))) / ((dpS : ℝ) * (Wcell : ℝ)) := by
        dsimp [θ]; rw [hzb_eq]; field_simp; ring
      dsimp only [uk, uk1] at hrhs
      linarith only [h1, hm1, hm2, hrhs]
    -- Split on `t ≤ 1/2` vs `1/2 < t`
    by_cases ht_half : t ≤ 1 / 2
    · -- Part 1: `y * D ∈ [max za y0, min zb ymid]`
      set lo1 : ℤ := max za y0
      set hi1 : ℤ := min zb ymid
      have hyD_ge_y0 : (y0 : ℝ) ≤ y * (D : ℝ) := by dsimp [y]; rw [hy0_eq]; nlinarith only [ht0, hDp]
      have hyD_le_ymid : y * (D : ℝ) ≤ (ymid : ℝ) := by dsimp [y]; rw [hymid_eq]; nlinarith only [ht_half, hDp]
      have hlo_le_yD : (lo1 : ℝ) ≤ y * (D : ℝ) := by
        dsimp [lo1]; rw [Int.cast_max]; exact max_le hyD_lo hyD_ge_y0
      have hyD_le_hi : y * (D : ℝ) ≤ (hi1 : ℝ) := by
        dsimp [hi1]; rw [Int.cast_min]; exact le_min hyD_hi hyD_le_ymid
      have hlo_le_hi : lo1 ≤ hi1 := by
        have : (lo1 : ℝ) ≤ (hi1 : ℝ) := le_trans hlo_le_yD hyD_le_hi
        exact_mod_cast this
      rw [if_pos hlo_le_hi] at hok1
      -- Express `y * D = (lo1 : ℝ) + sr * ((hi1 - lo1 : ℤ) : ℝ)` with `sr ∈ [0, 1]`
      obtain ⟨sr, hs0, hs1, hyD_eq⟩ :
          ∃ sr : ℝ, 0 ≤ sr ∧ sr ≤ 1 ∧ y * (D : ℝ) = (lo1 : ℝ) + sr * ((hi1 - lo1 : ℤ) : ℝ) := by
        by_cases heq : lo1 = hi1
        · refine ⟨0, le_rfl, zero_le_one, ?_⟩
          have h1 : (hi1 : ℝ) = (lo1 : ℝ) := by exact_mod_cast heq.symm
          have h2 : y * (D : ℝ) = (lo1 : ℝ) := by linarith only [hlo_le_yD, hyD_le_hi, h1]
          rw [h2]; ring
        · have hpos : (0 : ℝ) < ((hi1 - lo1 : ℤ) : ℝ) := by
            have : (lo1 : ℝ) < (hi1 : ℝ) := by exact_mod_cast (lt_of_le_of_ne hlo_le_hi heq)
            push_cast; linarith only [this]
          refine ⟨(y * (D : ℝ) - (lo1 : ℝ)) / ((hi1 - lo1 : ℤ) : ℝ),
            div_nonneg (by linarith only [hlo_le_yD]) hpos.le,
            (div_le_one hpos).mpr (by push_cast; linarith only [hyD_le_hi]), ?_⟩
          field_simp; ring
      have hqlt := quadLt_sound hok1 hs0 hs1
      have htD_eq : t * (D : ℝ) = ((lo1 - y0 : ℤ) : ℝ) + sr * ((hi1 - lo1 : ℤ) : ℝ) := by
        have : t * (D : ℝ) = y * (D : ℝ) - (y0 : ℝ) := by dsimp [y]; rw [hy0_eq]; ring
        rw [this, hyD_eq]; push_cast; ring
      -- From `hwi_ge_t` and `hLy_ge`: `1 + t ≤ 2 * t * Lprof k y`
      have hlb : 1 + t ≤ 2 * t * Lprof s w q k y := by
        have h1 : 2 * t * (1 + w i * (1 - t)) ≤ 2 * t * Lprof s w q k y :=
          mul_le_mul_of_nonneg_left hLy_ge (by linarith only [ht0])
        have h2 : 1 + t ≤ 2 * t * (1 + w i * (1 - t)) := by nlinarith only [ht_half, ht0, hwi_ge_t]
        linarith only [h1, h2]
      -- Contradict `hqlt`!
      have hcomb : 2 * (t * (D : ℝ)) * ((uk : ℝ) * ((zb : ℝ) - y * (D : ℝ)) + (uk1 : ℝ) * (y * (D : ℝ) - (za : ℝ))) -
          ((dpS : ℝ) * (Wcell : ℝ)) * ((D : ℝ) + t * (D : ℝ)) ≥ 0 := by
        have h1 := mul_le_mul_of_nonneg_left hLy_lin (by linarith only [ht0] : 0 ≤ 2 * t)
        have h2 : 1 + t ≤ 2 * t * (((uk : ℝ) * ((zb : ℝ) - y * (D : ℝ)) + (uk1 : ℝ) * (y * (D : ℝ) - (za : ℝ))) /
            ((dpS : ℝ) * (Wcell : ℝ))) := le_trans hlb h1
        have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (dpS : ℝ) * (Wcell : ℝ) * (D : ℝ))
        have hrhs : 2 * t * (((uk : ℝ) * ((zb : ℝ) - y * (D : ℝ)) + (uk1 : ℝ) * (y * (D : ℝ) - (za : ℝ))) /
            ((dpS : ℝ) * (Wcell : ℝ))) * ((dpS : ℝ) * (Wcell : ℝ) * (D : ℝ)) =
            2 * (t * (D : ℝ)) * ((uk : ℝ) * ((zb : ℝ) - y * (D : ℝ)) + (uk1 : ℝ) * (y * (D : ℝ) - (za : ℝ))) := by
          field_simp
        have hlhs : (1 + t) * ((dpS : ℝ) * (Wcell : ℝ) * (D : ℝ)) =
            ((dpS : ℝ) * (Wcell : ℝ)) * ((D : ℝ) + t * (D : ℝ)) := by ring
        linarith only [hmul, hrhs, hlhs]
      have hident : 2 * (t * (D : ℝ)) * ((uk : ℝ) * ((zb : ℝ) - y * (D : ℝ)) + (uk1 : ℝ) * (y * (D : ℝ) - (za : ℝ))) -
          ((dpS : ℝ) * (Wcell : ℝ)) * ((D : ℝ) + t * (D : ℝ)) =
          ((2 * (hi1 - lo1) * ((uk * (zb - hi1) + uk1 * (hi1 - za)) - (uk * (zb - lo1) + uk1 * (lo1 - za))) : ℤ) : ℝ) * sr ^ 2 +
          ((2 * ((lo1 - y0) * ((uk * (zb - hi1) + uk1 * (hi1 - za)) - (uk * (zb - lo1) + uk1 * (lo1 - za))) +
            (hi1 - lo1) * (uk * (zb - lo1) + uk1 * (lo1 - za))) - dpS * Wcell * (hi1 - lo1) : ℤ) : ℝ) * sr +
          ((2 * (lo1 - y0) * (uk * (zb - lo1) + uk1 * (lo1 - za)) - dpS * Wcell * (D + (lo1 - y0)) : ℤ) : ℝ) := by
        rw [htD_eq, hyD_eq]; push_cast; ring
      linarith only [hcomb, hident, hqlt]
    · -- Part 2: `1/2 < t`, `y * D ∈ [max za ymid, min zb y1]`
      push Not at ht_half
      set lo2 : ℤ := max za ymid
      set hi2 : ℤ := min zb y1
      have hyD_ge_ymid : (ymid : ℝ) ≤ y * (D : ℝ) := by dsimp [y]; rw [hymid_eq]; nlinarith only [ht_half, hDp]
      have hyD_le_y1 : y * (D : ℝ) ≤ (y1 : ℝ) := by dsimp [y]; rw [hy1_eq]; nlinarith only [ht1, hDp]
      have hlo_le_yD : (lo2 : ℝ) ≤ y * (D : ℝ) := by
        dsimp [lo2]; rw [Int.cast_max]; exact max_le hyD_lo hyD_ge_ymid
      have hyD_le_hi : y * (D : ℝ) ≤ (hi2 : ℝ) := by
        dsimp [hi2]; rw [Int.cast_min]; exact le_min hyD_hi hyD_le_y1
      have hlo_le_hi : lo2 ≤ hi2 := by
        have : (lo2 : ℝ) ≤ (hi2 : ℝ) := le_trans hlo_le_yD hyD_le_hi
        exact_mod_cast this
      rw [if_pos hlo_le_hi] at hok2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2
      rcases hok2 with ⟨hlo_lt, hhi_lt⟩
      have hlo_r : ((uk : ℝ) * ((zb : ℝ) - (lo2 : ℝ)) + (uk1 : ℝ) * ((lo2 : ℝ) - (za : ℝ))) * (D : ℝ) <
          ((dpS : ℝ) * (Wcell : ℝ)) * (2 * (D : ℝ) - ((lo2 : ℝ) - (y0 : ℝ))) := by
        have hcast : (((uk * (zb - lo2) + uk1 * (lo2 - za)) * D : ℤ) : ℝ) <
            ((dpS * Wcell * (2 * D - (lo2 - y0)) : ℤ) : ℝ) := by exact_mod_cast hlo_lt
        push_cast at hcast; linarith only [hcast]
      have hhi_r : ((uk : ℝ) * ((zb : ℝ) - (hi2 : ℝ)) + (uk1 : ℝ) * ((hi2 : ℝ) - (za : ℝ))) * (D : ℝ) <
          ((dpS : ℝ) * (Wcell : ℝ)) * (2 * (D : ℝ) - ((hi2 : ℝ) - (y0 : ℝ))) := by
        have hcast : (((uk * (zb - hi2) + uk1 * (hi2 - za)) * D : ℤ) : ℝ) <
            ((dpS * Wcell * (2 * D - (hi2 - y0)) : ℤ) : ℝ) := by exact_mod_cast hhi_lt
        push_cast at hcast; linarith only [hcast]
      -- By linearity on `[lo2, hi2]`, strict inequality holds at `y * D`!
      have hyD_lt : ((uk : ℝ) * ((zb : ℝ) - y * (D : ℝ)) + (uk1 : ℝ) * (y * (D : ℝ) - (za : ℝ))) * (D : ℝ) <
          ((dpS : ℝ) * (Wcell : ℝ)) * (2 * (D : ℝ) - (y * (D : ℝ) - (y0 : ℝ))) := by
        by_cases heq : lo2 = hi2
        · have h1 : (hi2 : ℝ) = (lo2 : ℝ) := by exact_mod_cast heq.symm
          have hy_eq : y * (D : ℝ) = (lo2 : ℝ) := by linarith only [hlo_le_yD, hyD_le_hi, h1]
          rw [hy_eq]; exact hlo_r
        · have hpos : (0 : ℝ) < (hi2 : ℝ) - (lo2 : ℝ) := by
            have : lo2 < hi2 := lt_of_le_of_ne hlo_le_hi heq; exact_mod_cast (by omega : (0 : ℤ) < hi2 - lo2)
          set α : ℝ := (y * (D : ℝ) - (lo2 : ℝ)) / ((hi2 : ℝ) - (lo2 : ℝ))
          have hα0 : 0 ≤ α := div_nonneg (by linarith only [hlo_le_yD]) hpos.le
          have hα1 : α ≤ 1 := (div_le_one hpos).mpr (by linarith only [hyD_le_hi])
          have hlin : y * (D : ℝ) = (1 - α) * (lo2 : ℝ) + α * (hi2 : ℝ) := by dsimp [α]; field_simp; ring
          have hcomb : (1 - α) * (((uk : ℝ) * ((zb : ℝ) - (lo2 : ℝ)) + (uk1 : ℝ) * ((lo2 : ℝ) - (za : ℝ))) * (D : ℝ)) +
              α * (((uk : ℝ) * ((zb : ℝ) - (hi2 : ℝ)) + (uk1 : ℝ) * ((hi2 : ℝ) - (za : ℝ))) * (D : ℝ)) <
              (1 - α) * (((dpS : ℝ) * (Wcell : ℝ)) * (2 * (D : ℝ) - ((lo2 : ℝ) - (y0 : ℝ)))) +
              α * (((dpS : ℝ) * (Wcell : ℝ)) * (2 * (D : ℝ) - ((hi2 : ℝ) - (y0 : ℝ)))) := by
            by_cases hαz : α = 0
            · rw [hαz]; linarith only [hlo_r]
            · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
              nlinarith only [hα0, hα1, hαp, hlo_r, hhi_r]
          have hl : (1 - α) * (((uk : ℝ) * ((zb : ℝ) - (lo2 : ℝ)) + (uk1 : ℝ) * ((lo2 : ℝ) - (za : ℝ))) * (D : ℝ)) +
              α * (((uk : ℝ) * ((zb : ℝ) - (hi2 : ℝ)) + (uk1 : ℝ) * ((hi2 : ℝ) - (za : ℝ))) * (D : ℝ)) =
              ((uk : ℝ) * ((zb : ℝ) - y * (D : ℝ)) + (uk1 : ℝ) * (y * (D : ℝ) - (za : ℝ))) * (D : ℝ) := by
            rw [hlin]; ring
          have hr : (1 - α) * (((dpS : ℝ) * (Wcell : ℝ)) * (2 * (D : ℝ) - ((lo2 : ℝ) - (y0 : ℝ)))) +
              α * (((dpS : ℝ) * (Wcell : ℝ)) * (2 * (D : ℝ) - ((hi2 : ℝ) - (y0 : ℝ)))) =
              ((dpS : ℝ) * (Wcell : ℝ)) * (2 * (D : ℝ) - (y * (D : ℝ) - (y0 : ℝ))) := by
            rw [hlin]; ring
          linarith only [hcomb, hl, hr]
      -- Meanwhile from `hLy_ge` and `hwi_ge1`: `2 - t ≤ Lprof k y`!
      have hlb2 : 2 - t ≤ Lprof s w q k y := by nlinarith only [hLy_ge, hwi_ge1, ht1]
      have hle2 := le_trans hlb2 hLy_lin
      have hmul := mul_le_mul_of_nonneg_right hle2 (by positivity : 0 ≤ (dpS : ℝ) * (Wcell : ℝ) * (D : ℝ))
      have hlhs_eq : (2 - t) * ((dpS : ℝ) * (Wcell : ℝ) * (D : ℝ)) =
          ((dpS : ℝ) * (Wcell : ℝ)) * (2 * (D : ℝ) - (y * (D : ℝ) - (y0 : ℝ))) := by
        have : y * (D : ℝ) - (y0 : ℝ) = t * (D : ℝ) := by dsimp [y]; rw [hy0_eq]; ring
        rw [this]; ring
      have hrhs_eq : (((uk : ℝ) * ((zb : ℝ) - y * (D : ℝ)) + (uk1 : ℝ) * (y * (D : ℝ) - (za : ℝ))) /
          ((dpS : ℝ) * (Wcell : ℝ))) * ((dpS : ℝ) * (Wcell : ℝ) * (D : ℝ)) =
          ((uk : ℝ) * ((zb : ℝ) - y * (D : ℝ)) + (uk1 : ℝ) * (y * (D : ℝ) - (za : ℝ))) * (D : ℝ) := by
        field_simp
      rw [hlhs_eq, hrhs_eq] at hmul
      exact not_lt_of_ge hmul hyD_lt

/-! ### Layer weight cap and master `verifyAdaptive_sound` -/

private lemma layer_nonempty_below {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ} {w : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    {u : Fin N} {m : ℕ} (hm1 : 1 ≤ m) (hmu : m ≤ s.layer u) :
    (univ.filter fun j : Fin N => s.layer j = m).Nonempty := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmu
  induction d generalizing u with
  | zero => exact ⟨u, mem_filter.mpr ⟨mem_univ u, by omega⟩⟩
  | succ d ih =>
    obtain ⟨b, hfb, _⟩ := support (w_ge_one nn hw) wt (by omega : 1 < s.layer u)
    have hb : s.layer u = s.layer b + 1 := (edge u b hfb).1
    exact ih (u := b) (by omega) (by omega)

private lemma layer_weight_cap {N N_hi : ℕ} (hN_le : N ≤ N_hi) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (hB2 : 2 ≤ (univ.filter fun k : Fin N => s.layer k = 1).card)
    (hL2 : (univ.filter fun k : Fin N => s.layer k = 1).card ≤
      (univ.filter fun k : Fin N => s.layer k = 2).card)
    (useC6 : Bool) (hC6 : useC6 = true → ∃ u v, s.layer u = 3 ∧ s.layer v = 3 ∧ q v + 1 < q u)
    (k : ℕ) (hk3 : 3 ≤ k) (hki : k ≤ s.layer i) :
    let W_cap : ℤ :=
      if useC6 then (if k == 3 then (N_hi : ℤ) - 4 else (N_hi : ℤ) - (k : ℤ) - 2)
      else (N_hi : ℤ) - (k : ℤ) - 1
    1 ≤ (W_cap : ℝ) ∧
    ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = k), w u ≤ (W_cap : ℝ) := by
  have hsum := sum_layer_w valid edge hw wt k (by omega)
  -- Sum of cardinalities of layers `1 .. k-1` plus `{j : k ≤ layer j}` is `N`
  have hpart : (∑ m ∈ Finset.Ico 1 k, (univ.filter fun j : Fin N => s.layer j = m).card) +
      (univ.filter fun j : Fin N => k ≤ s.layer j).card ≤ N := by
    have hdisj : Disjoint (Finset.Ico 1 k |>.biUnion fun m => univ.filter fun j : Fin N => s.layer j = m)
        (univ.filter fun j : Fin N => k ≤ s.layer j) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_biUnion, Finset.mem_Ico, mem_filter, mem_univ, true_and] at hj1 hj2
      rcases hj1 with ⟨m, ⟨_, hmk⟩, hjm⟩; omega
    have hcard_u := Finset.card_le_univ
      ((Finset.Ico 1 k |>.biUnion fun m => univ.filter fun j : Fin N => s.layer j = m) ∪
        (univ.filter fun j : Fin N => k ≤ s.layer j))
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard_u
    have hbi : (Finset.Ico 1 k |>.biUnion fun m => univ.filter fun j : Fin N => s.layer j = m).card =
        ∑ m ∈ Finset.Ico 1 k, (univ.filter fun j : Fin N => s.layer j = m).card := by
      apply Finset.card_biUnion
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact hab (by omega)
    linarith
  have hne_k : 1 ≤ (univ.filter fun j : Fin N => k ≤ s.layer j).card :=
    Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hki⟩⟩
  have hge_each : ∀ m ∈ Finset.Ico 3 k, 1 ≤ (univ.filter fun j : Fin N => s.layer j = m).card := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    exact Finset.Nonempty.card_pos (layer_nonempty_below nn edge hw wt (u := i) (by omega) (by omega))
  have hIco_split : ∑ m ∈ Finset.Ico 1 k, (univ.filter fun j : Fin N => s.layer j = m).card =
      (univ.filter fun j : Fin N => s.layer j = 1).card +
      (univ.filter fun j : Fin N => s.layer j = 2).card +
      ∑ m ∈ Finset.Ico 3 k, (univ.filter fun j : Fin N => s.layer j = m).card := by
    have h1 : Finset.Ico 1 k = insert 1 (insert 2 (Finset.Ico 3 k)) := by
      ext m; simp only [Finset.mem_Ico, mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hsum3 : k - 3 ≤ ∑ m ∈ Finset.Ico 3 k, (univ.filter fun j : Fin N => s.layer j = m).card := by
    have h1 := Finset.sum_le_sum fun m hm => hge_each m hm
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h1; exact h1
  have hne_kr : (1 : ℝ) ≤ ((univ.filter fun j : Fin N => k ≤ s.layer j).card : ℝ) := by exact_mod_cast hne_k
  dsimp only
  split_ifs with hC6_b hk3_eq
  · have h4 : 4 + (univ.filter fun j : Fin N => k ≤ s.layer j).card ≤ N := by omega
    have hcap_ge : ((univ.filter fun j : Fin N => k ≤ s.layer j).card : ℝ) ≤ ((N_hi : ℤ) - 4 : ℤ) := by
      have : (univ.filter fun j : Fin N => k ≤ s.layer j).card + 4 ≤ N_hi := by omega
      have : ((univ.filter fun j : Fin N => k ≤ s.layer j).card : ℝ) + 4 ≤ (N_hi : ℝ) := by exact_mod_cast this
      push_cast; linarith
    exact ⟨by linarith, by linarith⟩
  · have hk4 : 4 ≤ k := by simp only [beq_iff_eq] at hk3_eq; omega
    obtain ⟨u, v, hu3, hv3, hqv⟩ := hC6 hC6_b
    have huv : u ≠ v := fun h => by rw [h] at hqv; linarith
    have hL3_2 : 2 ≤ (univ.filter fun j : Fin N => s.layer j = 3).card := by
      have hsub : ({u, v} : Finset (Fin N)) ⊆ univ.filter fun j : Fin N => s.layer j = 3 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hu3, hv3]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair huv] at hc; exact hc
    have hsum3_plus : k - 2 ≤ ∑ m ∈ Finset.Ico 3 k, (univ.filter fun j : Fin N => s.layer j = m).card := by
      have h3mem : 3 ∈ Finset.Ico 3 k := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.add_sum_erase _ _ h3mem]
      have hrest : k - 4 ≤ ∑ m ∈ (Finset.Ico 3 k).erase 3, (univ.filter fun j : Fin N => s.layer j = m).card := by
        have h1 := Finset.sum_le_sum (s := (Finset.Ico 3 k).erase 3) fun m hm => hge_each m (Finset.mem_of_mem_erase hm)
        simp only [Finset.sum_const, Finset.card_erase_of_mem h3mem, Nat.card_Ico, smul_eq_mul, mul_one] at h1
        omega
      omega
    have hcap_ge : ((univ.filter fun j : Fin N => k ≤ s.layer j).card : ℝ) ≤ ((N_hi : ℤ) - (k : ℤ) - 2 : ℤ) := by
      have : (univ.filter fun j : Fin N => k ≤ s.layer j).card + k + 2 ≤ N_hi := by omega
      have : ((univ.filter fun j : Fin N => k ≤ s.layer j).card : ℝ) + (k : ℝ) + 2 ≤ (N_hi : ℝ) := by exact_mod_cast this
      push_cast; linarith
    exact ⟨by linarith, by linarith⟩
  · have hcap_ge : ((univ.filter fun j : Fin N => k ≤ s.layer j).card : ℝ) ≤ ((N_hi : ℤ) - (k : ℤ) - 1 : ℤ) := by
      have : (univ.filter fun j : Fin N => k ≤ s.layer j).card + k + 1 ≤ N_hi := by omega
      have : ((univ.filter fun j : Fin N => k ≤ s.layer j).card : ℝ) + (k : ℝ) + 1 ≤ (N_hi : ℝ) := by exact_mod_cast this
      push_cast; linarith
    exact ⟨by linarith, by linarith⟩

private lemma verifyLayers_sound {N N_hi : ℕ} (hN_le : N ≤ N_hi) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (early : ∀ j, s.layer j < s.layer i → s.x j < s.x i)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hB2 : 2 ≤ (univ.filter fun k : Fin N => s.layer k = 1).card)
    (hL2 : (univ.filter fun k : Fin N => s.layer k = 1).card ≤
      (univ.filter fun k : Fin N => s.layer k = 2).card)
    {tgtNum tgtDen z_min : ℤ} {M G nsub : ℕ} {useC6 : Bool}
    (htD : 0 < tgtDen) (hG : 0 < G) (hdiv : dpS % (G : ℤ) = 0)
    (hdiv2 : nsub = 0 ∨ dpS % (2 * (G : ℤ) * (nsub : ℤ)) = 0)
    (htgt : (tgtNum : ℝ) / (tgtDen : ℝ) ≤ s.x i + 1 / 2)
    (hC6 : useC6 = true → ∃ u v, s.layer u = 3 ∧ s.layer v = 3 ∧ q v + 1 < q u) :
    ∀ (rest : List (List ℤ)) (U : List ℤ) (W_prev : ℕ) (M_k_num : ℤ) (k rem : ℕ),
      3 ≤ k → k ≤ s.layer i → s.layer i < k + rem →
      U.getD M 0 = 0 →
      (∑ u ∈ univ.filter (fun u : Fin N => s.layer u = k - 1), w u ≤ (W_prev : ℝ)) →
      (∀ u, s.layer u = k - 1 → q u ≤ (M_k_num : ℝ) / (G : ℝ)) →
      (∀ m ≤ M, Lprof s w q (k - 1) (((z_min + (m : ℤ) : ℤ) : ℝ) / (G : ℝ)) ≤ (U.getD m 0 : ℝ) / (dpS : ℝ)) →
      verifyLayers N_hi tgtNum tgtDen z_min M G nsub useC6 U W_prev M_k_num k rem rest = true →
      False := by
  intro rest
  induction rest with
  | nil =>
    intro U W_prev M_k_num k rem hk3 hki hlt hUM hWprev hMk hgrid hok
    unfold verifyLayers at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hfin, hrem | hWle⟩
    · have hne := verifyFinal_sound valid early nn edge hw hq wt mom (k := k - 1) (by omega) hG htD hgrid htgt hfin
      have : k - 1 + 1 = k := by omega
      rw [this] at hne; omega
    · have ⟨h1, _⟩ := layer_weight_cap hN_le valid nn edge hw wt hB2 hL2 useC6 hC6 k hk3 hki
      have : ((if useC6 = true then if (k == 3) = true then (N_hi : ℤ) - 4 else (N_hi : ℤ) - (k : ℤ) - 2
        else (N_hi : ℤ) - (k : ℤ) - 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hWle
      linarith
  | cons U' tl ih =>
    intro U W_prev M_k_num k rem hk3 hki hlt hUM hWprev hMk hgrid hok
    unfold verifyLayers at hok; dsimp only at hok
    by_cases hfin : verifyFinal U z_min M G tgtNum tgtDen = true
    · simp only [hfin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hne := verifyFinal_sound valid early nn edge hw hq wt mom (k := k - 1) (by omega) hG htD hgrid htgt hfin
      have hk1 : k + 1 ≤ s.layer i := by
        have hk_eq : k - 1 + 1 = k := by omega
        rw [hk_eq] at hne; omega
      by_cases hrem1 : rem ≤ 1
      · omega
      · simp only [hrem1, ↓reduceIte] at hok
        have ⟨hW1, hWcap⟩ := layer_weight_cap hN_le valid nn edge hw wt hB2 hL2 useC6 hC6 k hk3 hki
        set Wc : ℤ := if useC6 = true then (if k == 3 then (N_hi : ℤ) - 4 else (N_hi : ℤ) - (k : ℤ) - 2)
          else (N_hi : ℤ) - (k : ℤ) - 1
        have hWc_pos : (0 : ℤ) < Wc := by
          have : (1 : ℝ) ≤ (Wc : ℝ) := hW1
          have : (0 : ℝ) < (Wc : ℝ) := by linarith
          exact_mod_cast this
        have hnot_le : ¬ Wc ≤ 0 := by omega
        simp only [hnot_le, ↓reduceIte, Bool.and_eq_true] at hok
        rcases hok with ⟨hstep, hrec⟩
        have hWc_nat : (Wc.toNat : ℝ) = (Wc : ℝ) := by
          have : (Wc.toNat : ℤ) = Wc := Int.toNat_of_nonneg hWc_pos.le
          exact_mod_cast this
        have hWcap' : ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = (k - 1) + 1), w u ≤ (Wc.toNat : ℝ) := by
          rw [show k - 1 + 1 = k by omega, hWc_nat]; exact hWcap
        obtain ⟨hUM', hni', hgrid'⟩ := verifyStep_sound valid nn edge hw hq wt mom (k := k - 1) (by omega) hG hdiv hdiv2
          hUM hWprev hWcap' hMk hgrid hstep
        rw [show k - 1 + 1 = k by omega] at hgrid'
        obtain ⟨m0, hm0M, hMk_eq, hU'm0⟩ := findMk_zero U' z_min M hUM' hni' M le_rfl (fun j hj1 hj2 => by omega)
        have hMk' : ∀ u, s.layer u = k → q u ≤ (findMk U' z_min M M : ℝ) / (G : ℝ) := by
          intro u hu
          rw [hMk_eq]
          have hL0 : Lprof s w q k (((z_min + (m0 : ℤ) : ℤ) : ℝ) / (G : ℝ)) ≤ 0 := by
            have h1 := hgrid' m0 hm0M
            have h2 : (U'.getD m0 0 : ℝ) / (dpS : ℝ) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hU'm0) (by norm_num [dpS])
            linarith
          have hqle := q_le_of_Lprof_nonpos nn hw hL0 hu
          push_cast at hqle ⊢; exact hqle
        have hWcap_k : ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = (k + 1) - 1), w u ≤ (Wc.toNat : ℝ) := by
          rw [Nat.add_sub_cancel, hWc_nat]; exact hWcap
        exact ih U' Wc.toNat (findMk U' z_min M M) (k + 1) (rem - 1) (by omega) hk1 (by omega)
          hUM' hWcap_k hMk' (by simpa only [Nat.add_sub_cancel] using hgrid') hrec
    · simp only [hfin, Bool.not_false, ↓reduceIte] at hok; simp at hok

private lemma verifyAdaptive_sound {N N_hi : ℕ} (hN_le : N ≤ N_hi) (hN2 : 2 ≤ N_hi)
    {s : Stack N} {i : Fin N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (early : ∀ j, s.layer j < s.layer i → s.x j < s.x i)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hB2 : 2 ≤ (univ.filter fun k : Fin N => s.layer k = 1).card)
    (hL2 : (univ.filter fun k : Fin N => s.layer k = 1).card ≤
      (univ.filter fun k : Fin N => s.layer k = 2).card)
    (h2i : 2 ≤ s.layer i)
    (tgtNum tgtDen : ℤ) (htD : 0 < tgtDen)
    (htgt : (tgtNum : ℝ) / (tgtDen : ℝ) ≤ s.x i + 1 / 2)
    (maxL : ℕ) (hhi : s.layer i ≤ maxL)
    (useC6 : Bool)
    (hC6 : useC6 = true → 3 ≤ s.layer i → ∃ u v, s.layer u = 3 ∧ s.layer v = 3 ∧ q v + 1 < q u)
    (bins : List BinCert)
    (hok : verifyAdaptive N_hi tgtNum tgtDen maxL useC6 bins = true) :
    False := by
  obtain ⟨x0, hx0_lt, hq_ub, hx_neg, hx_mod⟩ :=
    L2_point_bound hN_le valid nn edge hw hq floor wt mom hB2
  cases bins with
  | nil => simp [verifyAdaptive] at hok
  | cons b0 rest =>
    unfold verifyAdaptive at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    rcases hok with ⟨⟨⟨hb0D, hb0_neg⟩, hcov⟩, hall_bins⟩
    -- Pick the active `bc ∈ b0 :: rest` covering `x0`
    obtain ⟨bc, hbc_mem, hbc_D, hbin_cond⟩ :
        ∃ bc ∈ b0 :: rest, 0 < bc.bD ∧
          ((bc.b_n * 2 ≤ -bc.bD → x0 ≤ -1 / 2) ∧
           (¬ bc.b_n * 2 ≤ -bc.bD → (bc.a_n : ℝ) / (bc.bD : ℝ) ≤ x0 ∧ x0 ≤ (bc.b_n : ℝ) / (bc.bD : ℝ))) := by
      by_cases hx_le : x0 ≤ -1 / 2
      · exact ⟨b0, List.mem_cons_self, hb0D, ⟨fun _ => hx_le, fun h => (h (by omega)).elim⟩⟩
      · push Not at hx_le
        have hlo : ((-1 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) ≤ x0 := by norm_num; linarith
        obtain ⟨bc, hmem, hbD, ha, hb⟩ := binsCoverAux_mem (by norm_num : (0 : ℤ) < 2) hcov hlo hx0_lt
        refine ⟨bc, List.mem_cons_of_mem _ hmem, hbD, ?_, fun _ => ⟨ha, hb⟩⟩
        intro hneg
        have hbr : (bc.b_n : ℝ) / (bc.bD : ℝ) ≤ -1 / 2 := by
          have hbDp : (0 : ℝ) < (bc.bD : ℝ) := by exact_mod_cast hbD
          rw [div_le_iff₀ hbDp]
          have : 2 * (bc.b_n : ℝ) ≤ -(bc.bD : ℝ) := by exact_mod_cast (by omega : 2 * bc.b_n ≤ -bc.bD)
          linarith
        linarith
    have hbc_ok := hall_bins bc hbc_mem
    unfold verifyBin at hbc_ok
    cases htabs : bc.tabs with
    | nil => rw [htabs] at hbc_ok; simp at hbc_ok
    | cons U2 tab_rest =>
      rw [htabs] at hbc_ok
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hbc_ok
      rcases hbc_ok with ⟨⟨⟨⟨⟨⟨_, hG⟩, hdiv⟩, hdiv2⟩, hL2ok⟩, hL2fin⟩, hlay⟩
      obtain ⟨hUM, hgrid⟩ := verifyL2_sound hN2 hbc_D hG hdiv hx_neg hx_mod hbin_cond hL2ok
      have hne2 := verifyL2Final_sound nn edge hw hq hG htD hUM hgrid htgt hL2fin
      have h3i : 3 ≤ s.layer i := by omega
      -- Total weight on layer 2 is `≤ N_hi - 2`
      have hW2 : ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = 2), w u ≤ ((N_hi - 2 : ℕ) : ℝ) := by
        have hsum := sum_layer_w valid edge hw wt 2 (by omega)
        have hdisj : Disjoint (univ.filter fun j : Fin N => s.layer j = 1)
            (univ.filter fun j : Fin N => 2 ≤ s.layer j) := by
          rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
        have hcard := Finset.card_le_univ
          ((univ.filter fun j : Fin N => s.layer j = 1) ∪ univ.filter fun j : Fin N => 2 ≤ s.layer j)
        rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
        have : (univ.filter fun j : Fin N => 2 ≤ s.layer j).card ≤ N_hi - 2 := by omega
        have : ((univ.filter fun j : Fin N => 2 ≤ s.layer j).card : ℝ) ≤ ((N_hi - 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      -- Upper bound `M_num / G` on `q u` for `u ∈ L2`
      have hGp : (0 : ℝ) < (bc.G : ℝ) := Nat.cast_pos.mpr hG
      have hMk2 : ∀ u, s.layer u = 2 →
          q u ≤ ((if bc.b_n * 2 ≤ -bc.bD then 0
            else -(-((2 * bc.b_n + bc.bD) * (bc.G : ℤ)) / (2 * bc.bD)) : ℤ) : ℝ) / (bc.G : ℝ) := by
        intro u hu2
        have hqu := hq_ub u hu2
        split_ifs with hneg
        · have hx0 := hbin_cond.1 hneg; simp; linarith
        · have hx0 := (hbin_cond.2 hneg).2
          have hbDp : (0 : ℝ) < (bc.bD : ℝ) := by exact_mod_cast hbc_D
          have hceil : ((2 * bc.b_n + bc.bD) * (bc.G : ℤ) : ℤ) ≤
              (-(-((2 * bc.b_n + bc.bD) * (bc.G : ℤ)) / (2 * bc.bD))) * (2 * bc.bD) := by
            have hdm := Int.mul_ediv_add_emod (-((2 * bc.b_n + bc.bD) * (bc.G : ℤ))) (2 * bc.bD)
            have hmod := Int.emod_nonneg (-((2 * bc.b_n + bc.bD) * (bc.G : ℤ))) (by omega : 2 * bc.bD ≠ 0)
            nlinarith
          have hceil_r : (2 * (bc.b_n : ℝ) + (bc.bD : ℝ)) * (bc.G : ℝ) ≤
              ((-(-((2 * bc.b_n + bc.bD) * (bc.G : ℤ)) / (2 * bc.bD)) : ℤ) : ℝ) * (2 * (bc.bD : ℝ)) := by
            have hcast : (((2 * bc.b_n + bc.bD) * (bc.G : ℤ) : ℤ) : ℝ) ≤
                (((-(-((2 * bc.b_n + bc.bD) * (bc.G : ℤ)) / (2 * bc.bD))) * (2 * bc.bD) : ℤ) : ℝ) := by
              exact_mod_cast hceil
            push_cast at hcast ⊢; linarith
          have hle : (bc.b_n : ℝ) / (bc.bD : ℝ) + 1 / 2 ≤
              ((-(-((2 * bc.b_n + bc.bD) * (bc.G : ℤ)) / (2 * bc.bD)) : ℤ) : ℝ) / (bc.G : ℝ) := by
            have hlhs : (bc.b_n : ℝ) / (bc.bD : ℝ) + 1 / 2 =
                (2 * (bc.b_n : ℝ) + (bc.bD : ℝ)) / (2 * (bc.bD : ℝ)) := by field_simp
            rw [hlhs, div_le_div_iff₀ (by positivity) hGp]; linarith
          linarith
      exact verifyLayers_sound hN_le valid early nn edge hw hq wt mom hB2 hL2 htD hG hdiv hdiv2 htgt
        (fun h => hC6 h h3i) tab_rest U2 (N_hi - 2) _ 3 (maxL - 2) le_rfl h3i (by omega)
        hUM hW2 hMk2 hgrid hlay


/-! =========================================================================
    SECTION 6D: Adaptive DP Certificates (`N = 4..53`), Clauses 1 & 2, and `OMA.solution`
    ========================================================================= -/

private def cert_N4 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[8192,6144,4096,2048,0,0,0,0,0,0,0,0,0]]⟩, ⟨-1, 1, 2, -4, 12, 4, 0, [[9558,7510,5462,3606,2134,1046,342,22,0,0,0,0,0]]⟩]
private lemma ok_N4 : verifyAdaptive 4 233 200 4 false cert_N4 = true := by decide
private def cert_N5 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[12288,9216,6144,3072,0,0,0,0,0,0,0,0,0], [6166,5142,4118,3094,2070,1046,342,22,0,0,0,0,0]]⟩, ⟨-1, 1, 2, -4, 12, 4, 0, [[13824,10752,7744,5184,3136,1600,576,64,0,0,0,0,0], [6785,5761,4737,3713,2689,1665,821,301,49,0,0,0,0]]⟩]
private lemma ok_N5 : verifyAdaptive 5 2529 2000 5 false cert_N5 = true := by decide
private def cert_N6 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[16384,12288,8192,4096,0,0,0,0,0,0,0,0,0], [11328,9280,7232,5184,3136,1600,576,64,0,0,0,0,0], [6717,5693,4669,3645,2621,1597,821,301,49,0,0,0,0]]⟩, ⟨-1, 1, 2, -4, 12, 4, 0, [[18023,13927,10036,6772,4148,2164,820,116,0,0,0,0,0], [12227,10179,8131,6083,4035,2425,1287,532,139,1,0,0,0], [7138,6114,5090,4066,3042,2018,1130,503,154,8,0,0,0]]⟩]
private lemma ok_N6 : verifyAdaptive 6 1433 1000 6 false cert_N6 = true := by decide
private def cert_N7 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[20480,15360,10240,5120,0,0,0,0,0,0,0,0,0], [15988,12916,9844,6772,4148,2164,820,116,0,0,0,0,0], [12033,9985,7937,5889,3954,2404,1287,532,139,1,0,0,0], [7043,6019,4995,3971,2947,1923,1078,482,147,8,0,0,0]]⟩, ⟨-1, 1, 2, -4, 12, 4, 0, [[22187,17067,12331,8363,5163,2731,1067,171,0,0,0,0,0], [17132,14060,10988,7916,5229,3199,1769,791,250,18,0,0,0], [12822,10774,8726,6678,4630,2940,1703,837,312,58,0,0,0], [7444,6420,5396,4372,3348,2324,1361,675,247,41,0,0,0]]⟩]
private lemma ok_N7 : verifyAdaptive 7 381 250 7 false cert_N7 = true := by decide
private def cert_N8 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[24576,18432,12288,6144,0,0,0,0,0,0,0,0,0], [20651,16555,12459,8363,5163,2731,1067,171,0,0,0,0,0], [17079,14007,10935,7863,5281,3212,1769,791,250,18,0,0,0], [12789,10741,8693,6645,4597,2918,1707,850,316,59,0,0,0], [7427,6403,5379,4355,3331,2307,1348,666,242,40,0,0,0]]⟩, ⟨-1, 1, 2, -4, 12, 4, 0, [[26332,20197,14629,9957,6181,3301,1317,229,0,0,0,0,0], [22039,17943,13847,9751,6431,3983,2260,1068,371,50,0,0,0], [18069,14997,11925,8853,6099,3873,2288,1192,491,136,3,0,0], [13415,11367,9319,7271,5223,3441,2074,1107,461,132,4,0,0], [7758,6734,5710,4686,3662,2638,1614,862,354,89,1,0,0]]⟩]
private lemma ok_N8 : verifyAdaptive 8 3199 2000 8 false cert_N8 = true := by decide
private def cert_N9 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[28672,21504,14336,7168,0,0,0,0,0,0,0,0,0], [25317,20197,15077,9957,6181,3301,1317,229,0,0,0,0,0], [22127,18031,13935,9839,6610,4021,2260,1068,371,50,0,0,0], [18134,15062,11990,8918,6152,3930,2351,1235,503,139,3,0,0], [13457,11409,9361,7313,5265,3476,2099,1126,475,141,6,0,0], [7777,6753,5729,4705,3681,2657,1633,876,362,93,1,0,0]]⟩, ⟨-1, 1, 2, -4, 12, 4, 0, [[30464,23328,16928,11552,7200,3872,1568,288,0,0,0,0,0], [27420,22300,17180,12060,7639,4771,2758,1351,499,91,0,0,0], [23900,19804,15708,11612,7859,5026,2945,1560,697,231,23,0,0], [19548,16476,13404,10332,7287,4853,2954,1649,769,267,37,0,0], [14423,12375,10327,8279,6231,4241,2635,1512,729,259,40,0,0], [8237,7213,6189,5165,4141,3117,2093,1197,562,188,20,0,0]]⟩]
private lemma ok_N9 : verifyAdaptive 9 1709 1000 9 false cert_N9 = true := by decide
private def cert_N10 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[32768,24576,16384,8192,0,0,0,0,0,0,0,0,0], [29984,23840,17696,11552,7200,3872,1568,288,0,0,0,0,0], [24301,20205,16109,12013,7939,4831,2758,1351,499,91,0,0,0], [19845,16773,13701,10629,7557,5034,3024,1629,711,234,23,0,0], [14636,12588,10540,8492,6444,4412,2763,1599,777,278,43,0,0], [8346,7322,6298,5274,4250,3226,2202,1271,611,212,28,0,0]]⟩, ⟨-4, -2, 8, -4, 12, 4, 0, [[34589,26461,19229,12800,6400,0,0,0,0,0,0,0,0], [32591,26447,20303,14159,8773,5420,2873,1129,185,0,0,0,0], [25874,21778,17682,13586,9490,6077,3553,1894,860,280,25,0,0], [20951,17879,14807,11735,8663,5940,3730,2158,1064,402,86,0,0], [15339,13291,11243,9195,7147,5099,3339,2002,1054,429,113,1,0], [8725,7701,6677,5653,4629,3605,2581,1559,822,331,78,0,0]]⟩, ⟨-2, 0, 8, -4, 12, 4, 0, [[33792,25600,19200,13149,8221,4096,0,0,0,0,0,0,0], [32548,26404,20260,14116,8840,5571,3259,1607,578,64,0,0,0], [25847,21751,17655,13559,9463,6062,3564,1936,921,336,56,0,0], [20931,17859,14787,11715,8643,5924,3717,2150,1062,404,89,0,0], [15327,13279,11231,9183,7135,5087,3329,1995,1048,426,112,1,0], [8718,7694,6670,5646,4622,3598,2574,1554,819,329,77,0,0]]⟩, ⟨0, 2, 4, -4, 12, 4, 0, [[32768,24576,16384,12288,8192,4445,1821,349,0,0,0,0,0], [31050,24906,18762,13203,7936,5184,3136,1632,630,137,0,0,0], [25094,20998,16902,12806,8710,5583,3201,1696,821,301,50,0,0], [20393,17321,14249,11177,8105,5480,3367,1916,919,328,56,0,0], [14986,12938,10890,8842,6794,4746,3045,1795,910,349,75,0,0], [8530,7506,6482,5458,4434,3410,2386,1409,712,268,50,0,0]]⟩]
private lemma ok_N10 : verifyAdaptive 10 711 400 10 true cert_N10 = true := by decide
private def cert_N11 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[36864,27648,18432,9216,0,0,0,0,0,0,0,0,0], [34653,27485,20317,13149,8221,4445,1821,349,0,0,0,0,0], [29750,24630,19510,14390,9270,5642,3259,1639,631,137,0,0,0], [25752,21656,17560,13464,9368,6225,3723,2029,937,339,57,0,0], [20862,17790,14718,11646,8574,5867,3682,2177,1115,436,104,0,0], [15282,13234,11186,9138,7090,5042,3292,1969,1032,418,111,1,0], [8693,7669,6645,5621,4597,3573,2549,1535,804,321,74,0,0]]⟩, ⟨-8, -6, 16, -4, 12, 4, 0, [[38708,29594,21120,12672,4224,0,0,0,0,0,0,0,0], [36922,29754,22586,15418,9572,5604,2692,836,71,0,0,0,0], [31085,25965,20845,15725,10605,6716,3948,2081,898,272,14,0,0], [26677,22581,18485,14389,10293,6983,4314,2490,1249,493,121,1,0], [21544,18472,15400,12328,9256,6434,4173,2522,1354,574,176,10,0], [15729,13681,11633,9585,7537,5489,3659,2229,1222,540,171,13,0], [8902,7878,6854,5830,4806,3782,2758,1734,949,405,114,3,0]]⟩, ⟨-6, -4, 16, -8, 24, 8, 1, [[38400,33792,29568,25402,21530,17920,14336,10752,7168,3584,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [36229,32645,29061,25477,21893,18309,14725,12195,9962,7957,6181,4629,3301,2197,1317,661,229,21,0,0,0,0,0,0,0], [31007,28447,25887,23327,20767,18207,15647,13087,10527,8163,6420,5095,3972,3024,2222,1576,1055,651,360,158,45,1,0,0,0], [26622,24574,22526,20478,18430,16382,14334,12286,10238,8508,6938,5528,4278,3206,2308,1653,1163,780,484,272,124,38,2,0,0], [21503,19967,18431,16895,15359,13823,12287,10751,9215,7743,6399,5183,4125,3234,2484,1844,1318,895,560,318,148,47,4,0,0], [15701,14677,13653,12629,11605,10581,9557,8533,7509,6485,5461,4485,3619,2850,2200,1645,1183,815,523,309,157,59,10,0,0], [8879,8367,7855,7343,6831,6319,5807,5295,4783,4271,3759,3247,2735,2223,1721,1288,922,628,394,223,102,31,2,0,0]]⟩, ⟨-4, -2, 16, -8, 24, 8, 1, [[37888,33280,28672,25088,21504,17978,14746,11776,8832,5888,2944,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [37428,33844,30260,26676,23092,19508,15924,12340,9982,8053,6357,4913,3657,2589,1705,1005,489,157,9,0,0,0,0,0,0], [31426,28866,26306,23746,21186,18626,16066,13506,10946,8816,6940,5289,3997,3050,2268,1628,1121,720,423,210,76,11,0,0,0], [26920,24872,22824,20776,18728,16680,14632,12584,10536,8780,7184,5748,4471,3430,2560,1844,1271,821,498,277,128,41,3,0,0], [21728,20192,18656,17120,15584,14048,12512,10976,9440,7949,6587,5352,4283,3369,2599,1941,1396,958,610,361,183,69,12,0,0], [15852,14828,13804,12780,11756,10732,9708,8684,7660,6636,5612,4622,3739,2956,2289,1720,1244,866,565,340,178,71,15,0,0], [8958,8446,7934,7422,6910,6398,5886,5374,4862,4350,3838,3326,2814,2302,1791,1348,971,667,424,245,117,39,4,0,0]]⟩, ⟨-2, 0, 16, -8, 24, 8, 4, [[37376,32768,28160,23552,20608,17664,14720,11834,9242,6912,4608,2304,0,0,0,0,0,0,0,0,0,0,0,0,0], [37376,33792,30208,26624,23040,19456,15872,12388,9769,7965,6350,4927,3719,2702,1885,1217,697,321,89,1,0,0,0,0,0], [31363,28803,26243,23683,21123,18563,16003,13443,10883,8787,6915,5286,3952,2988,2242,1619,1123,726,433,223,86,17,0,0,0], [26875,24827,22779,20731,18683,16635,14587,12539,10491,8739,7146,5714,4442,3410,2549,1835,1267,818,490,267,120,38,2,0,0], [21694,20158,18622,17086,15550,14014,12478,10942,9406,7918,6558,5327,4259,3348,2581,1926,1384,948,602,356,180,68,11,0,0], [15829,14805,13781,12757,11733,10709,9685,8661,7637,6613,5589,4601,3721,2940,2275,1709,1234,858,558,335,175,69,14,0,0], [8946,8434,7922,7410,6898,6386,5874,5362,4850,4338,3826,3314,2802,2290,1780,1339,963,661,419,241,114,38,3,0,0]]⟩, ⟨0, 2, 4, -4, 12, 4, 0, [[36864,27648,18432,13824,9216,5018,2074,410,0,0,0,0,0], [36128,28960,21792,15474,9480,5977,3641,1924,765,188,1,0,0], [30852,25732,20612,15492,10372,6735,3933,2134,1051,414,93,0,0], [26512,22416,18320,14224,10128,6848,4207,2459,1252,491,124,1,0], [21421,18349,15277,12205,9133,6331,4085,2460,1311,546,167,9,0], [15647,13599,11551,9503,7455,5407,3592,2181,1187,516,160,10,0], [8865,7841,6817,5793,4769,3745,2721,1697,922,389,106,2,0]]⟩]
private lemma ok_N11 : verifyAdaptive 11 1853 1000 11 true cert_N11 = true := by decide
private def cert_N12 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[40960,30720,20480,10240,0,0,0,0,0,0,0,0,0], [39322,31130,22938,14746,9242,5018,2074,410,0,0,0,0,0], [35203,29059,22915,16771,10627,6453,3763,1930,766,188,1,0,0]]⟩, ⟨-8, -6, 16, -4, 12, 4, 0, [[42822,32728,23360,14016,4672,0,0,0,0,0,0,0,0], [42205,34013,25821,17629,10703,6287,3039,959,93,0,0,0,0], [37173,31029,24885,18741,12597,7818,4572,2419,1079,346,30,0,0]]⟩, ⟨-6, -4, 16, -4, 12, 4, 1, [[42496,32704,23832,15872,7936,0,0,0,0,0,0,0,0], [42752,34560,26368,18176,11162,6947,3730,1506,274,0,0,0,0], [37665,31521,25377,19233,13089,8104,4773,2635,1280,467,80,0,0]]⟩, ⟨-4, -2, 16, -8, 24, 8, 1, [[41984,36864,31744,27776,23808,19912,16344,13056,9792,6528,3264,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [42650,38554,34458,30362,26266,22170,18074,13978,11186,9046,7161,5548,4143,2945,1951,1161,575,193,15,0,0,0,0,0,0], [37642,34570,31498,28426,25354,22282,19210,16138,13066,10236,8014,6117,4616,3535,2655,1923,1348,886,536,283,115,26,0,0,0]]⟩, ⟨-2, 0, 16, -8, 24, 8, 2, [[41472,36352,31232,26112,22848,19584,16320,13128,10264,7680,5120,2560,0,0,0,0,0,0,0,0,0,0,0,0,0], [42664,38568,34472,30376,26280,22352,18256,14488,10975,8961,7159,5568,4223,3084,2167,1412,820,388,116,4,0,0,0,0,0], [37515,34443,31371,28299,25227,22155,19083,16011,12939,10270,8115,6278,4698,3477,2632,1919,1351,897,550,302,130,37,1,0,0]]⟩, ⟨0, 2, 4, -4, 12, 4, 0, [[40960,30720,20480,15360,10240,5592,2328,472,0,0,0,0,0], [41216,33024,24832,17757,11037,6772,4148,2217,903,241,3,0,0], [37032,30888,24744,18600,12456,7903,4679,2575,1287,532,143,2,0]]⟩]
private lemma ok_N12 : verifyAdaptive 12 3843 2000 5 true cert_N12 = true := by decide
private def cert_N13 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[45056,33792,22528,11264,0,0,0,0,0,0,0,0,0], [44263,35047,25831,16615,10264,5592,2328,472,0,0,0,0,0], [41195,34027,26859,19691,12523,7385,4307,2223,904,241,3,0,0]]⟩, ⟨-8, -6, 16, -4, 12, 4, 0, [[46934,35862,25600,15360,5120,0,0,0,0,0,0,0,0], [47493,38277,29061,19845,11834,6970,3386,1082,116,0,0,0,0], [43388,36220,29052,21884,14716,8924,5197,2758,1262,423,49,0,0]]⟩, ⟨-6, -4, 16, -8, 24, 8, 1, [[46592,40960,35840,30806,26134,21760,17408,13056,8704,4352,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [46144,41536,36928,32320,27712,23104,18496,15089,12354,9895,7711,5799,4159,2791,1695,871,319,39,0,0,0,0,0,0,0], [43061,39477,35893,32309,28725,25141,21557,17973,14538,11342,8411,6571,5158,3974,2967,2135,1472,942,554,277,102,16,0,0,0]]⟩, ⟨-4, -2, 16, -8, 24, 8, 1, [[46080,40448,34816,30464,26112,21846,17942,14336,10752,7168,3584,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [47872,43264,38656,34048,29440,24832,20224,15616,12391,10039,7966,6184,4629,3301,2197,1317,661,229,21,0,0,0,0,0,0], [43876,40292,36708,33124,29540,25956,22372,18788,15204,12022,9109,6945,5235,4023,3044,2225,1577,1056,651,360,158,45,1,0,0]]⟩, ⟨-2, 0, 16, -8, 24, 8, 2, [[45568,39936,34304,28672,25088,21504,17920,14422,11286,8448,5632,2816,0,0,0,0,0,0,0,0,0,0,0,0,0], [47712,43104,38496,33888,29280,25056,20480,16233,12306,9957,7968,6211,4728,3471,2450,1607,943,455,143,7,0,0,0,0,0], [43762,40178,36594,33010,29426,25842,22258,18674,15090,11913,9232,7151,5366,3984,3026,2228,1583,1071,672,386,183,62,6,0,0]]⟩, ⟨0, 2, 4, -4, 12, 4, 0, [[45056,33792,22528,16896,11264,6166,2582,534,0,0,0,0,0], [46311,37095,27879,20047,12602,7567,4655,2512,1042,296,9,0,0], [43429,36261,29093,21925,14757,9081,5435,3017,1526,659,199,10,0]]⟩]
private lemma ok_N13 : verifyAdaptive 13 1983 1000 5 true cert_N13 = true := by decide
private def cert_N14 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[49152,36864,24576,12288,0,0,0,0,0,0,0,0,0], [49362,39122,28882,18642,11286,6166,2582,534,0,0,0,0,0], [47261,39069,30877,22685,14493,8390,4874,2517,1042,296,9,0,0]]⟩, ⟨-8, -6, 16, -4, 12, 4, 0, [[51043,38996,27840,16704,5568,0,0,0,0,0,0,0,0], [52784,42544,32304,22064,12966,7654,3734,1206,140,0,0,0,0], [49620,41428,33236,25044,16852,10031,5823,3100,1447,502,71,0,0]]⟩, ⟨-6, -4, 16, -8, 24, 8, 1, [[50688,44544,38976,33508,28436,23680,18944,14208,9472,4736,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [51136,46016,40896,35776,30656,25536,20416,16538,13551,10864,8476,6384,4588,3088,1884,976,364,48,0,0,0,0,0,0,0], [49055,44959,40863,36767,32671,28575,24479,20383,16574,13025,9765,7313,5759,4452,3342,2418,1683,1094,655,341,135,29,0,0,0]]⟩, ⟨-4, -2, 16, -8, 24, 8, 1, [[50176,44032,37888,33152,28416,23780,19540,15616,11712,7808,3904,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [53095,47975,42855,37735,32615,27495,22375,17255,13597,11034,8772,6821,5116,3658,2444,1474,748,266,28,0,0,0,0,0,0], [50123,46027,41931,37835,33739,29643,25547,21451,17355,13821,10580,7774,5856,4513,3437,2534,1809,1228,770,440,206,67,6,0,0]]⟩, ⟨-2, 0, 16, -8, 24, 8, 2, [[49664,43520,37376,31232,27328,23424,19520,15716,12308,9216,6144,3072,0,0,0,0,0,0,0,0,0,0,0,0,0], [52800,47680,42560,37440,32340,27669,22704,17979,13761,10954,8778,6854,5235,3858,2733,1803,1067,523,171,11,0,0,0,0,0], [50107,46011,41915,37819,33723,29627,25531,21435,17339,13670,10590,8024,6054,4514,3421,2539,1818,1249,802,473,240,92,16,0,0]]⟩, ⟨0, 2, 32, -16, 48, 16, 1, [[49152,46080,43008,39936,36864,33792,30720,27648,24576,23040,21504,19968,18432,16896,15360,13824,12288,10760,9316,7968,6640,5312,3984,2656,1328,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [51410,48850,46290,43730,41170,38610,36050,33490,30930,28744,26560,24448,22224,20208,17920,16000,13916,11831,10251,9283,8363,7491,6667,5891,5163,4483,3852,3270,2747,2275,1858,1485,1155,866,619,413,249,126,45,5,0,0,0,0,0,0,0,0,0], [49463,47415,45367,43319,41271,39223,37175,35127,33079,31031,28983,26935,24887,22839,20791,18743,16695,14647,12717,11382,10215,9080,7977,6993,6104,5248,4454,3725,3177,2764,2390,2046,1735,1455,1202,980,783,611,464,339,237,154,91,46,17,2,0,0,0]]⟩, ⟨2, 4, 32, -4, 12, 4, 0, [[48896,36608,24320,17264,11952,6740,2240,0,0,0,0,0,0], [51154,40914,30674,21511,13861,7857,4959,2740,1177,306,2,0,0], [49545,41353,33161,24969,16777,9874,6006,3305,1636,742,239,20,0]]⟩, ⟨2, 4, 16, -4, 12, 4, 0, [[48640,36352,24064,15680,11200,6720,2836,0,0,0,0,0,0], [50898,40658,30418,20433,13258,7121,4577,2593,1178,352,14,0,0], [49070,40878,32686,24494,16302,9335,5691,3065,1426,642,202,14,0]]⟩, ⟨2, 4, 8, -4, 12, 4, 0, [[49152,36864,24576,12288,8448,5632,2816,596,0,0,0,0,0], [49362,39122,28882,18642,11550,6166,3227,1886,910,286,17,0,0], [47426,39234,31042,22850,14658,8390,4945,2573,1060,361,65,0,0]]⟩]
private lemma ok_N14 : verifyAdaptive 14 4069 2000 5 true cert_N14 = true := by decide
private def cert_N15 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[53248,39936,26624,13312,0,0,0,0,0,0,0,0,0], [54464,43200,31936,20672,12308,6740,2836,596,0,0,0,0,0], [53342,44126,34910,25694,16478,9397,5443,2813,1183,353,18,0,0]]⟩, ⟨-8, -6, 16, -4, 12, 4, 0, [[55150,42131,30080,18048,6016,0,0,0,0,0,0,0,0], [58080,46816,35552,24288,14098,8338,4082,1330,164,0,0,0,0], [55863,46647,37431,28215,18999,11157,6451,3442,1634,582,94,0,0]]⟩, ⟨-6, -4, 16, -8, 24, 8, 1, [[54784,48128,42112,36211,30739,25600,20480,15360,10240,5120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [56128,50496,44864,39232,33600,27968,22336,17987,14748,11834,9242,6970,5018,3386,2074,1082,410,58,0,0,0,0,0,0,0], [55059,50451,45843,41235,36627,32019,27411,22803,18619,14717,11127,8056,6362,4931,3719,2702,1896,1248,757,406,169,43,1,0,0]]⟩, ⟨-4, -2, 16, -8, 24, 8, 1, [[54272,47616,40960,35840,30720,25715,21139,16896,12672,8448,4224,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [58317,52685,47053,41421,35789,30157,24525,18893,14804,12030,9579,7458,5604,4016,2692,1632,836,304,36,0,0,0,0,0,0], [56378,51770,47162,42554,37946,33338,28730,24122,19514,15629,12058,8845,6478,5005,3832,2845,2043,1402,892,521,256,92,13,0,0]]⟩, ⟨-2, 0, 16, -8, 24, 8, 2, [[53760,47104,40448,33792,29568,25344,21120,17011,13331,9984,6656,3328,0,0,0,0,0,0,0,0,0,0,0,0,0], [57856,52224,46592,40960,35400,30249,24928,19724,15129,11952,9589,7499,5742,4246,3018,2000,1192,592,200,16,0,0,0,0,0], [56392,51784,47176,42568,37960,33352,28744,24136,19528,15438,12051,8935,6732,5030,3819,2853,2055,1430,934,563,299,123,29,0,0]]⟩, ⟨0, 2, 16, -8, 24, 8, 4, [[53248,46592,39936,33280,26624,23296,19968,16640,13312,10099,7315,4864,2432,0,0,0,0,0,0,0,0,0,0,0,0], [56512,50880,45248,39616,33984,29216,24558,19992,15518,11246,9160,7312,5672,4250,3044,2082,1319,760,354,102,2,0,0,0,0], [55945,51337,46729,42121,37513,32905,28297,23689,19081,14473,11384,8973,6872,5055,3579,2709,1977,1392,920,560,301,126,33,1,0]]⟩, ⟨2, 4, 16, -4, 12, 4, 0, [[52736,39424,26112,17024,12160,7296,3091,0,0,0,0,0,0], [56000,44736,33472,22627,14793,7842,5058,2882,1329,410,22,0,0], [55449,46233,37017,27801,18598,10482,6441,3489,1652,773,261,28,0]]⟩, ⟨2, 4, 8, -4, 12, 4, 0, [[53248,39936,26624,13312,9216,6144,3072,659,0,0,0,0,0], [54464,43200,31936,20672,12976,6918,3606,2134,1046,342,28,0,0], [53671,44455,35239,26023,16888,9397,5626,2977,1264,448,104,1,0]]⟩]
private lemma ok_N15 : verifyAdaptive 15 2089 1000 5 true cert_N15 = true := by decide
private def cert_N16 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[57344,43008,28672,14336,0,0,0,0,0,0,0,0,0], [59570,47282,34994,22706,13331,7315,3091,659,0,0,0,0,0], [59434,49194,38954,28714,18474,10408,6014,3109,1333,411,28,0,0]]⟩, ⟨-8, -6, 16, -4, 12, 4, 0, [[59256,45266,32320,19392,6464,0,0,0,0,0,0,0,0], [63378,51090,38802,26514,15231,9023,4431,1455,189,0,0,0,0], [62117,51877,41637,31397,21157,12596,7080,3786,1822,663,120,0,0]]⟩, ⟨-6, -4, 16, -8, 24, 8, 0, [[58880,51712,45248,38914,33042,27520,22016,16512,11008,5504,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [64722,58578,52434,46290,40146,34002,27892,22012,16218,12804,10008,7556,5448,3684,2264,1188,456,68,0,0,0,0,0,0,0], [63254,58134,53014,47894,42774,37654,32534,27414,22294,17763,13709,10050,7523,5455,4097,2990,2110,1402,860,473,206,59,2,0,0]]⟩, ⟨-4, -2, 16, -8, 24, 8, 1, [[58368,51200,44032,38528,33024,27650,22738,18176,13632,9088,4544,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [63403,57259,51115,44971,38827,32770,26676,20532,16011,13027,10386,8095,6091,4373,2939,1789,923,341,43,0,0,0,0,0,0], [62582,57462,52342,47222,42102,36982,31862,26742,21622,17392,13518,10016,7099,5500,4228,3157,2277,1577,1018,604,308,118,22,0,0]]⟩, ⟨-2, 0, 16, -8, 24, 8, 2, [[57856,50688,43520,36352,31808,27264,22720,18306,14354,10752,7168,3584,0,0,0,0,0,0,0,0,0,0,0,0,0], [62912,56768,50624,44480,38460,32830,27152,21470,16494,12949,10401,8143,6250,4635,3303,2197,1317,661,229,21,0,0,0,0,0], [62680,57560,52440,47320,42200,37080,31960,26840,21720,17217,13517,10123,7411,5546,4218,3167,2293,1612,1069,655,361,158,45,1,0]]⟩, ⟨0, 2, 16, -8, 24, 8, 2, [[57344,50176,43008,35840,28672,25088,21504,17920,14336,10882,7890,5248,2624,0,0,0,0,0,0,0,0,0,0,0,0], [61618,55474,49330,43186,37042,31933,26944,22032,17152,12570,9957,7957,6181,4642,3334,2294,1465,852,404,122,4,0,0,0,0], [62542,57422,52302,47182,42062,36942,31822,26702,21582,16462,12888,9994,7677,5677,4032,3023,2222,1576,1056,654,364,163,50,3,0]]⟩, ⟨2, 4, 16, -4, 12, 4, 0, [[56832,42496,28160,18368,13120,7872,3346,0,0,0,0,0,0], [61106,48818,36530,24825,16333,8630,5540,3172,1480,469,32,0,0], [61649,51409,41169,30929,20902,11636,7197,3923,1893,907,322,47,0]]⟩, ⟨2, 4, 8, -4, 12, 4, 0, [[57344,43008,28672,14336,9984,6656,3328,722,0,0,0,0,0], [59570,47282,34994,22706,14406,7810,3999,2383,1183,399,40,0,0], [59780,49540,39300,29060,19126,10504,6315,3405,1503,545,148,6,0]]⟩]
private lemma ok_N16 : verifyAdaptive 16 107 50 5 true cert_N16 = true := by decide
private def cert_N17 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[61440,46080,30720,15360,0,0,0,0,0,0,0,0,0], [64677,51365,38053,24741,14354,7890,3346,722,0,0,0,0,0], [65534,54270,43006,31742,20478,11461,6585,3407,1484,470,41,0,0]]⟩, ⟨-4, -2, 8, -4, 12, 4, 0, [[63360,48400,35344,23552,11776,0,0,0,0,0,0,0,0], [70174,56862,43550,30397,17809,10775,5879,2455,503,0,0,0,0], [69843,58579,47315,36051,24787,15290,8321,4617,2370,973,268,6,0]]⟩, ⟨-4, -2, 16, -8, 24, 8, 1, [[62464,54784,47104,41216,35328,29584,24336,19456,14592,9728,4864,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [68438,61782,55126,48470,41814,35372,28826,22170,17221,14024,11194,8733,6579,4731,3187,1947,1011,379,51,0,0,0,0,0,0], [68770,63138,57506,51874,46242,40610,34978,29346,23714,19143,14978,11190,7792,5995,4626,3470,2514,1754,1145,689,362,146,33,0,0]]⟩, ⟨-2, 0, 16, -8, 24, 8, 1, [[61952,54272,46592,38912,34048,29184,24320,19600,15376,11520,7680,3840,0,0,0,0,0,0,0,0,0,0,0,0,0], [68261,61605,54949,48293,42080,36160,30208,23916,18828,13947,11213,8788,6759,5024,3588,2395,1443,731,259,27,0,0,0,0,0], [69695,64063,58431,52799,47167,41535,35903,30271,24639,19245,15257,11584,8469,6322,4619,3483,2535,1796,1206,749,424,196,63,4,0]]⟩, ⟨0, 2, 16, -8, 24, 8, 0, [[61440,53760,46080,38400,30720,26880,23040,19200,15360,11664,8464,5632,2816,0,0,0,0,0,0,0,0,0,0,0,0], [66725,60069,53413,46757,40101,34611,29250,24017,18912,14041,10755,8603,6691,5034,3625,2506,1611,944,455,143,7,0,0,0,0], [69101,63469,57837,52205,46573,40941,35309,29677,24045,18539,14392,11078,8510,6357,4542,3339,2470,1761,1195,749,429,203,70,8,0]]⟩, ⟨2, 4, 16, -4, 12, 4, 0, [[60928,45568,30208,19712,14080,8448,3600,0,0,0,0,0,0], [66213,52901,39589,27025,17875,9599,6023,3463,1632,529,42,0,0], [67853,56589,45325,34061,23210,13207,7956,4388,2164,1043,386,69,0]]⟩, ⟨2, 4, 8, -4, 12, 4, 0, [[61440,46080,30720,15360,10752,7168,3584,784,0,0,0,0,0], [64677,51365,38053,24741,15837,8704,4394,2634,1322,458,53,0,0], [65893,54629,43365,32101,21368,12003,7008,3836,1744,643,196,17,0]]⟩]
private lemma ok_N17 : verifyAdaptive 17 2187 1000 5 true cert_N17 = true := by decide
private def cert_N18 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[65536,49152,32768,16384,0,0,0,0,0,0,0,0,0], [69786,55450,41114,26778,15376,8464,3600,784,0,0,0,0,0], [71640,59352,47064,34776,22488,12756,7157,3705,1635,529,54,0,0]]⟩, ⟨-4, -2, 8, -4, 12, 4, 0, [[67464,51536,37648,25088,12544,0,0,0,0,0,0,0,0], [75421,61085,46749,32728,19330,11542,6309,2645,549,0,0,0,0], [76305,64017,51729,39441,27153,16804,9064,5044,2591,1077,310,11,0]]⟩, ⟨-4, -2, 16, -8, 24, 8, 1, [[66560,58368,50176,43904,37632,31520,25936,20736,15552,10368,5184,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [73472,66304,59136,51968,44800,37976,30976,23808,18434,15021,12002,9371,7068,5090,3436,2106,1100,418,60,0,0,0,0,0,0], [74960,68816,62672,56528,50384,44240,38096,31952,25809,20899,16444,12369,8702,6495,5024,3784,2750,1931,1273,774,417,175,46,1,0]]⟩, ⟨-2, 0, 16, -8, 24, 8, 1, [[66048,57856,49664,41472,36288,31104,25920,20896,16400,12288,8192,4096,0,0,0,0,0,0,0,0,0,0,0,0,0], [73370,66202,59034,51866,45208,38896,32443,25784,20327,14946,12025,9434,7268,5413,3874,2592,1568,800,288,32,0,0,0,0,0], [76048,69904,63760,57616,51472,45328,39184,33040,26941,21076,16791,12816,9279,6882,5020,3800,2782,1982,1344,844,489,236,82,10,0]]⟩, ⟨0, 2, 16, -8, 24, 8, 0, [[65536,57344,49152,40960,32768,28672,24576,20480,16384,12448,9040,6016,3008,0,0,0,0,0,0,0,0,0,0,0,0], [71834,64666,57498,50330,43162,37291,31557,25959,20498,15288,11552,9248,7200,5427,3916,2718,1758,1037,506,164,10,0,0,0,0], [75521,69377,63233,57089,50945,44801,38657,32513,26380,20485,15904,12328,9291,6967,5000,3656,2718,1948,1334,848,495,246,92,15,0]]⟩, ⟨2, 4, 16, -4, 12, 4, 0, [[65024,48640,32256,21056,15040,9024,3856,0,0,0,0,0,0], [71322,56986,42650,29227,19420,10571,6506,3754,1784,589,53,0,0], [74061,61773,49485,37197,25522,14791,8719,4857,2437,1181,452,93,0]]⟩, ⟨2, 4, 8, -4, 12, 4, 0, [[65536,49152,32768,16384,11520,7680,3840,848,0,0,0,0,0], [69786,55450,41114,26778,17270,9602,4789,2885,1461,517,68,0,0], [72012,59724,47436,35148,23614,13507,7706,4271,1987,741,247,31,0]]⟩]
private lemma ok_N18 : verifyAdaptive 18 4461 2000 5 true cert_N18 = true := by decide
private def cert_N19 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[69632,52224,34816,17408,0,0,0,0,0,0,0,0,0], [74896,59536,44176,28816,16400,9040,3856,848,0,0,0,0,0], [77753,64441,51129,37817,24505,14058,7729,4004,1788,590,68,0,0]]⟩, ⟨-4, -2, 8, -4, 12, 4, 0, [[71567,54671,39951,26624,13312,0,0,0,0,0,0,0,0], [80669,65309,49949,35061,20853,12309,6740,2836,596,0,0,0,0], [82769,69457,56145,42833,29521,18323,9809,5472,2813,1183,353,18,0]]⟩, ⟨-4, -2, 16, -8, 24, 8, 0, [[70656,61952,53248,46592,39936,33455,27535,22016,16512,11008,5504,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [80016,72336,64656,57088,49552,42153,35135,28502,22525,16573,12810,10010,7556,5448,3684,2264,1188,456,68,0,0,0,0,0,0], [83515,76859,70203,63547,56891,50235,43579,36923,30277,23688,18508,14166,10301,7715,5534,4099,2991,2110,1402,860,473,206,59,2,0]]⟩, ⟨-2, 0, 16, -8, 24, 8, 0, [[70144,61440,52736,44032,38528,33024,27520,22191,17423,13056,8704,4352,0,0,0,0,0,0,0,0,0,0,0,0,0], [78480,70800,63120,55440,48526,41689,34930,28362,22260,17317,12838,10080,7778,5803,4160,2791,1695,871,319,39,0,0,0,0,0], [82767,76111,69455,62799,56143,49487,42831,36175,29527,23770,18356,14121,10390,7763,5750,4118,3030,2168,1483,943,555,277,102,16,0]]⟩, ⟨0, 2, 16, -8, 24, 8, 0, [[69632,60928,52224,43520,34816,30464,26112,21760,17408,13231,9615,6400,3200,0,0,0,0,0,0,0,0,0,0,0,0], [76944,69264,61584,53904,46224,39973,33865,27903,22084,16536,12351,9895,7711,5820,4208,2931,1905,1130,557,185,13,0,0,0,0], [81866,75210,68554,61898,55242,48586,41930,35274,28716,22435,17423,13585,10107,7579,5461,3974,2967,2135,1475,949,562,290,115,24,0]]⟩, ⟨2, 4, 16, -4, 12, 4, 0, [[69120,51712,34304,22400,16000,9600,4111,0,0,0,0,0,0], [76432,61072,45712,31430,20967,11546,6989,4045,1937,650,65,0,0], [80271,66959,53647,40335,27836,16380,9484,5329,2710,1320,519,119,0]]⟩, ⟨2, 4, 8, -4, 12, 4, 0, [[69632,52224,34816,17408,12288,8192,4096,911,0,0,0,0,0], [74896,59536,44176,28816,18704,10500,5184,3136,1600,576,83,0,0], [78133,64821,51509,38197,25862,15014,8407,4709,2229,840,301,49,0]]⟩]
private lemma ok_N19 : verifyAdaptive 19 2273 1000 5 true cert_N19 = true := by decide
private def cert_N20 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[73728,55296,36864,18432,0,0,0,0,0,0,0,0,0], [80008,63624,47240,30856,17423,9615,4111,911,0,0,0,0,0], [83869,69533,55197,40861,26525,15363,8302,4303,1941,651,84,0,0]]⟩, ⟨-4, -2, 8, -4, 12, 4, 0, [[75669,57806,42254,28160,14080,0,0,0,0,0,0,0,0], [85916,69532,53148,37394,22378,13076,7171,3027,643,0,0,0,0], [89233,74897,60561,46225,31889,19846,10595,5900,3035,1296,396,26,0]]⟩, ⟨-4, -2, 16, -8, 24, 8, 0, [[74752,65536,56320,49280,42240,35390,29134,23296,17472,11648,5824,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [85128,76936,68744,60729,52748,44913,37482,30476,24148,17849,13618,10648,8045,5807,3933,2423,1277,495,77,0,0,0,0,0,0], [89898,82730,75562,68394,61226,54058,46890,39722,32680,25701,20057,15430,11305,8339,5997,4414,3233,2289,1532,947,530,239,74,4,0]]⟩, ⟨-2, 0, 16, -8, 24, 8, 0, [[74240,65024,55808,46592,40768,34944,29120,23486,18446,13824,9216,4608,0,0,0,0,0,0,0,0,0,0,0,0,0], [83592,75400,67208,59016,51687,44441,37277,30318,23849,18648,13651,10730,8287,6193,4446,2989,1821,941,349,45,0,0,0,0,0], [89124,81956,74788,67620,60452,53284,46116,38948,31891,25805,19907,15395,11412,8407,6242,4438,3280,2355,1623,1044,621,319,124,24,0]]⟩, ⟨0, 2, 4, -4, 14, 4, 0, [[73728,55296,36864,27648,18432,10190,4366,974,0,0,0,0,0,0,0], [82056,65672,49288,36176,23673,13162,8221,4599,2094,712,100,0,0,0,0], [88149,73813,59477,45141,31056,18978,11145,6141,3261,1656,658,163,1,0,0]]⟩]
private lemma ok_N20 : verifyAdaptive 20 23179 10000 5 true cert_N20 = true := by decide
private def cert_N21 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[77824,58368,38912,19456,0,0,0,0,0,0,0,0,0], [85120,67712,50304,32896,18446,10190,4366,974,0,0,0,0,0], [89988,74628,59268,43908,28548,16671,8876,4602,2094,712,100,0,0]]⟩, ⟨-4, -2, 8, -4, 12, 4, 0, [[79770,60941,44557,29696,14848,0,0,0,0,0,0,0,0], [91165,73757,56349,39728,23904,13843,7602,3218,690,0,0,0,0], [95700,80340,64980,49620,34260,21372,11560,6329,3258,1409,440,34,0]]⟩, ⟨-4, -2, 16, -8, 24, 8, 0, [[78848,69120,59392,51968,44544,37325,30733,24576,18432,12288,6144,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [90240,81536,72832,64370,55944,47675,39831,32451,25772,19127,14427,11287,8534,6166,4182,2582,1366,534,86,0,0,0,0,0,0], [96283,88603,80923,73243,65563,57883,50203,42523,35084,27716,21611,16699,12324,8965,6464,4730,3476,2468,1662,1035,587,273,89,8,0]]⟩, ⟨-2, 0, 16, -8, 24, 8, 0, [[78336,68608,58880,49152,43008,36864,30720,24781,19469,14592,9728,4864,0,0,0,0,0,0,0,0,0,0,0,0,0], [88704,80000,71296,62592,54849,47193,39624,32274,25439,19980,14606,11380,8797,6583,4732,3187,1947,1011,379,51,0,0,0,0,0], [95482,87802,80122,72442,64762,57082,49402,41722,34257,27842,21547,16672,12440,9054,6744,4790,3530,2543,1764,1146,689,362,146,33,0]]⟩, ⟨0, 2, 4, -4, 14, 4, 0, [[77824,58368,38912,29184,19456,10765,4621,1037,0,0,0,0,0,0,0], [87168,69760,52352,38487,25263,14201,8731,4899,2247,773,116,0,0,0,0], [94418,79058,63698,48338,33398,20648,12175,6639,3549,1804,729,192,2,0,0]]⟩]
private lemma ok_N21 : verifyAdaptive 21 1177 500 5 true cert_N21 = true := by decide
private def cert_N22 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[81920,61440,40960,20480,0,0,0,0,0,0,0,0,0], [90234,71802,53370,34938,19469,10765,4621,1037,0,0,0,0,0], [96110,79726,63342,46958,30574,17982,9449,4901,2247,773,116,0,0]]⟩, ⟨-4, -2, 8, -4, 12, 4, 0, [[83871,64077,46861,31232,15616,0,0,0,0,0,0,0,0], [96414,77982,59550,42064,25431,14610,8033,3409,737,0,0,0,0], [102167,85783,69399,53015,36631,22902,12529,6758,3481,1522,485,44,0]]⟩, ⟨-2, 0, 8, -4, 14, 4, 1, [[82944,62464,46848,32333,20493,10240,0,0,0,0,0,0,0,0,0], [95354,76922,59142,42180,27648,15936,9368,5021,2074,410,0,0,0,0,0], [102805,86421,70037,53653,37640,23664,13690,7430,3982,1958,771,188,1,0,0]]⟩, ⟨0, 2, 4, -4, 14, 4, 0, [[81920,61440,40960,30720,20480,11341,4877,1101,0,0,0,0,0,0,0], [92282,73850,55418,40799,26854,15243,9242,5199,2401,836,133,0,0,0,0], [100610,84226,67842,51537,35742,22321,13209,7139,3838,1952,801,222,5,0,0]]⟩]
private lemma ok_N22 : verifyAdaptive 22 23943 10000 5 true cert_N22 = true := by decide
private def cert_N23 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[86016,64512,43008,21504,0,0,0,0,0,0,0,0,0], [95348,75892,56436,36980,20493,11341,4877,1101,0,0,0,0,0], [102235,84827,67419,50011,32603,19295,10023,5202,2401,836,133,0,0]]⟩, ⟨-1, 1, 2, -4, 14, 4, 0, [[87971,67212,49164,33932,21516,11916,5132,1164,0,0,0,0,0,0,0], [101663,82207,62751,45084,29978,17717,9879,5501,2555,898,150,0,0,0,0], [109939,92531,75123,57715,40733,26005,14958,8235,4407,2128,876,253,10,0,0]]⟩]
private lemma ok_N23 : verifyAdaptive 23 1943 800 5 true cert_N23 = true := by decide
private def cert_N24 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[90112,67584,45056,22528,0,0,0,0,0,0,0,0,0], [100462,79982,59502,39022,21516,11916,5132,1164,0,0,0,0,0], [108361,89929,71497,53065,34633,20610,10597,5501,2555,898,150,0,0]]⟩, ⟨-1, 1, 2, -4, 14, 4, 0, [[92071,70348,51468,35532,22540,12492,5388,1228,0,0,0,0,0,0,0], [106912,86432,65952,47456,31646,18809,10392,5802,2710,960,168,0,0,0,0], [116309,97877,79445,61013,43182,27740,16028,8768,4708,2278,949,285,16,0,0]]⟩]
private lemma ok_N24 : verifyAdaptive 24 4921 2000 5 true cert_N24 = true := by decide
private def cert_N25_26 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[98304,73728,49152,24576,0,0,0,0,0,0,0,0,0], [110693,88165,65637,43109,23563,13067,5643,1291,0,0,0,0,0], [120619,100139,79659,59179,38699,23246,11746,6102,2864,1023,186,0,0]]⟩, ⟨-2, 0, 4, -4, 14, 4, 0, [[100271,76619,56075,38731,24587,12288,0,0,0,0,0,0,0,0,0], [117250,94722,72356,52200,34981,20159,11416,6168,2582,534,0,0,0,0,0], [128976,108496,88016,67536,48059,30715,18173,9617,5156,2545,1046,296,9,0,0]]⟩, ⟨0, 2, 4, -4, 14, 4, 0, [[98304,73728,49152,36864,24576,13643,5899,1355,0,0,0,0,0,0,0], [112741,90213,67685,50054,33225,19422,11286,6401,3019,1086,204,0,0,0,0], [125139,104659,84179,64344,45126,29031,17374,9162,5000,2552,1106,351,31,0,0]]⟩]
private lemma ok_N25_26 : verifyAdaptive 26 49969 20000 5 true cert_N25_26 = true := by decide
private def cert_N27_29 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[110592,82944,55296,27648,0,0,0,0,0,0,0,0,0], [126041,100441,74841,49241,26634,14794,6410,1482,0,0,0,0,0], [139014,115462,91910,68358,44806,27207,13470,7005,3329,1212,242,0,0]]⟩, ⟨-2, 0, 4, -4, 14, 4, 0, [[112567,86026,62986,43530,27658,13824,0,0,0,0,0,0,0,0,0], [132700,107100,81963,59320,39989,23332,12954,7030,2964,627,0,0,0,0,0], [147955,124403,100851,77299,55373,35872,21406,11186,6038,2989,1259,382,23,0,0]]⟩, ⟨0, 2, 4, -4, 14, 4, 0, [[110592,82944,55296,41472,27648,15370,6666,1546,0,0,0,0,0,0,0], [128089,102489,76889,57000,38009,22566,12819,7304,3484,1275,261,0,0,0,0], [143545,119993,96441,73958,52173,34077,20518,10845,5874,3006,1348,452,59,0,0]]⟩]
private lemma ok_N27_29 : verifyAdaptive 29 321 125 5 true cert_N27_29 = true := by decide
private def cert_N30_34 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[131072,98304,65536,32768,0,0,0,0,0,0,0,0,0], [151627,120907,90187,59467,31752,17672,7688,1800,0,0,0,0,0], [169690,141018,112346,83674,55002,33826,16871,8510,4106,1529,338,0,0]]⟩, ⟨-1, 1, 2, -4, 14, 4, 0, [[133058,101704,74504,51528,32776,18248,7944,1864,0,0,0,0,0,0,0], [158454,127734,97977,71191,48342,29752,15518,8812,4261,1592,358,0,0,0,0], [179522,150850,122178,93576,67574,45138,26822,14921,7723,3794,1759,629,115,0,0]]⟩]
private lemma ok_N30_34 : verifyAdaptive 34 671 250 5 true cert_N30_34 = true := by decide
private def cert_N35_45 : List BinCert := [⟨-2, -1, 2, -4, 12, 4, 0, [[176128,132096,88064,44032,0,0,0,0,0,0,0,0,0], [207927,165943,123959,81975,43014,24006,10502,2502,0,0,0,0,0], [237215,197279,157343,117407,77471,48423,24993,11827,5821,2232,559,6,0]]⟩, ⟨-1, 1, 2, -4, 14, 4, 0, [[178130,136198,99846,69126,44038,24582,10758,2566,0,0,0,0,0,0,0], [215119,173135,133213,97322,66738,41828,22633,12129,5977,2296,579,7,0,0,0], [247997,208061,168125,129397,94444,64333,39681,22640,11325,5751,2678,1033,263,3,0]]⟩]
private lemma ok_N35_45 : verifyAdaptive 45 707 250 5 true cert_N35_45 = true := by decide
private def cert_N46_53 : List BinCert := [⟨-2, -1, 2, -4, 14, 4, 0, [[208896,156672,104448,52224,0,0,0,0,0,0,0,0,0,0,0], [248879,198703,148527,98351,51206,28614,12550,3014,0,0,0,0,0,0,0], [286342,238214,190086,141958,93830,59057,30906,14242,7071,2746,723,20,0,0,0]]⟩, ⟨-1, 1, 2, -4, 14, 4, 0, [[210905,161285,118277,81925,52229,29189,12805,3077,0,0,0,0,0,0,0], [256333,206157,158841,116333,80125,50620,27860,14544,7227,2811,744,22,0,0,0], [297803,249675,201547,155455,113997,78309,49077,28294,14169,7186,3354,1334,380,18,0]]⟩]
private lemma ok_N46_53 : verifyAdaptive 53 6117 2000 5 true cert_N46_53 = true := by decide


private lemma dp_contra {N N_hi : ℕ} (hN : 0 < N) (hN_le : N ≤ N_hi) (hN2 : 2 ≤ N_hi)
    {s : Stack N} {i : Fin N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (early : ∀ j, s.layer j < s.layer i → s.x j < s.x i)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hB2 : 2 ≤ (univ.filter fun k : Fin N => s.layer k = 1).card)
    (hL2 : (univ.filter fun k : Fin N => s.layer k = 1).card ≤
      (univ.filter fun k : Fin N => s.layer k = 2).card)
    (h2i : 2 ≤ s.layer i)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t)
    {M : ℕ} (hMN : M ≤ N) (c : IntCert) (hMc : c.N = M) (hc : c.valid = true) (hohD : 0 < (c.ohDen : ℤ))
    (maxL : ℕ) (hhi : s.layer i ≤ maxL)
    (useC6 : Bool)
    (hC6 : useC6 = true → 3 ≤ s.layer i → ∃ u v, s.layer u = 3 ∧ s.layer v = 3 ∧ q v + 1 < q u)
    (bins : List BinCert)
    (hok : verifyAdaptive N_hi c.ohNum (c.ohDen : ℤ) maxL useC6 bins = true) :
    False := by
  have htgt : (c.ohNum : ℝ) / ((c.ohDen : ℤ) : ℝ) ≤ s.x i + 1 / 2 := by
    have h1 := (tgt_lt_of_cert hN hMN hno c hMc hc).le
    simpa using h1
  exact verifyAdaptive_sound hN_le hN2 valid early nn edge hw hq floor wt mom hB2 hL2 h2i
    c.ohNum (c.ohDen : ℤ) hohD htgt maxL hhi useC6 hC6 bins hok

/-- Clause 1: any minimal multi-base obstruction has at least 12 blocks (`12 ≤ N`). -/
private lemma clause1_size_ge12 {N : ℕ} (hN : 0 < N) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (early : ∀ j, s.layer j < s.layer i → s.x j < s.x i)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hB2 : 2 ≤ (univ.filter fun k : Fin N => s.layer k = 1).card)
    (hL2 : (univ.filter fun k : Fin N => s.layer k = 1).card ≤
      (univ.filter fun k : Fin N => s.layer k = 2).card)
    (h2i : 2 ≤ s.layer i)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t) :
    12 ≤ N := by
  have hN4 : 4 ≤ N := by
    have hdisj : Disjoint (univ.filter fun k : Fin N => s.layer k = 1)
        (univ.filter fun k : Fin N => s.layer k = 2) := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hcard := Finset.card_le_univ
      ((univ.filter fun k : Fin N => s.layer k = 1) ∪ (univ.filter fun k : Fin N => s.layer k = 2))
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
    omega
  by_contra hlt; push Not at hlt
  have hli : s.layer i ≤ N := (valid.1 i).2
  have hcases : N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
      le_rfl cert4 rfl cert4_valid (by decide) 4 hli false (fun h => by simp at h) cert_N4 ok_N4
  · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
      le_rfl cert5 rfl cert5_valid (by decide) 5 hli false (fun h => by simp at h) cert_N5 ok_N5
  · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
      le_rfl cert6 rfl cert6_valid (by decide) 6 hli false (fun h => by simp at h) cert_N6 ok_N6
  · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
      le_rfl cert7 rfl cert7_valid (by decide) 7 hli false (fun h => by simp at h) cert_N7 ok_N7
  · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
      le_rfl cert8 rfl cert8_valid (by decide) 8 hli false (fun h => by simp at h) cert_N8 ok_N8
  · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
      le_rfl cert9 rfl cert9_valid (by decide) 9 hli false (fun h => by simp at h) cert_N9 ok_N9
  · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
      le_rfl cert10 rfl cert10_valid (by decide) 10 hli true
      (fun _ h3i => clause6_row3_width hN valid nn edge hw hq floor wt mom hno (by omega) h3i hB2 hL2)
      cert_N10 ok_N10
  · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
      le_rfl cert11 rfl cert11_valid (by decide) 11 hli true
      (fun _ h3i => clause6_row3_width hN valid nn edge hw hq floor wt mom hno (by omega) h3i hB2 hL2)
      cert_N11 ok_N11

/-- Clause 2: for `12 ≤ N`, the lowest rightmost block `i` lies in layer `≥ 6`. -/
private lemma clause2_layer_ge6 {N : ℕ} (hN : 0 < N) (hN12 : 12 ≤ N) {s : Stack N} {i : Fin N}
    {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (early : ∀ j, s.layer j < s.layer i → s.x j < s.x i)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hB2 : 2 ≤ (univ.filter fun k : Fin N => s.layer k = 1).card)
    (hL2 : (univ.filter fun k : Fin N => s.layer k = 1).card ≤
      (univ.filter fun k : Fin N => s.layer k = 2).card)
    (h2i : 2 ≤ s.layer i)
    (hno : ¬ ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t) :
    6 ≤ s.layer i := by
  by_cases h54 : 54 ≤ N
  · have hoh := no_single_base_lt_of_cert hN h54 hno cert54 rfl cert54_valid
    have hoh' : (13103 / 4000 : ℝ) + (harmC N - harmC 54) < s.x i + 1 / 2 := by
      have hval : (cert54.ohNum : ℝ) / (cert54.ohDen : ℝ) = (13103 / 4000 : ℝ) := by
        dsimp [cert54]; norm_num
      linarith
    exact exp_bound_ge54 h54 valid nn edge hw hq floor wt mom hoh'
  · push Not at h54
    by_contra hlt; push Not at hlt
    have h5 : s.layer i ≤ 5 := by omega
    have hC6 : true = true → 3 ≤ s.layer i → ∃ u v, s.layer u = 3 ∧ s.layer v = 3 ∧ q v + 1 < q u :=
      fun _ h3i => clause6_row3_width hN valid nn edge hw hq floor wt mom hno (by omega) h3i hB2 hL2
    by_cases h24 : N ≤ 24
    · have hcases : N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 ∨ N = 18 ∨
          N = 19 ∨ N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 24 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert12 rfl cert12_valid (by decide) 5 h5 true hC6 cert_N12 ok_N12
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert13 rfl cert13_valid (by decide) 5 h5 true hC6 cert_N13 ok_N13
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert14 rfl cert14_valid (by decide) 5 h5 true hC6 cert_N14 ok_N14
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert15 rfl cert15_valid (by decide) 5 h5 true hC6 cert_N15 ok_N15
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert16 rfl cert16_valid (by decide) 5 h5 true hC6 cert_N16 ok_N16
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert17 rfl cert17_valid (by decide) 5 h5 true hC6 cert_N17 ok_N17
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert18 rfl cert18_valid (by decide) 5 h5 true hC6 cert_N18 ok_N18
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert19 rfl cert19_valid (by decide) 5 h5 true hC6 cert_N19 ok_N19
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert20 rfl cert20_valid (by decide) 5 h5 true hC6 cert_N20 ok_N20
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert21 rfl cert21_valid (by decide) 5 h5 true hC6 cert_N21 ok_N21
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert22 rfl cert22_valid (by decide) 5 h5 true hC6 cert_N22 ok_N22
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert23 rfl cert23_valid (by decide) 5 h5 true hC6 cert_N23 ok_N23
      · exact dp_contra hN le_rfl (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          le_rfl cert24 rfl cert24_valid (by decide) 5 h5 true hC6 cert_N24 ok_N24
    · push Not at h24
      by_cases h26 : N ≤ 26
      · exact dp_contra hN h26 (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
          (by omega : 25 ≤ N) cert25 rfl cert25_valid (by decide) 5 h5 true hC6 cert_N25_26 ok_N25_26
      · push Not at h26
        by_cases h29 : N ≤ 29
        · exact dp_contra hN h29 (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
            (by omega : 27 ≤ N) cert27 rfl cert27_valid (by decide) 5 h5 true hC6 cert_N27_29 ok_N27_29
        · push Not at h29
          by_cases h34 : N ≤ 34
          · exact dp_contra hN h34 (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
              (by omega : 30 ≤ N) cert30 rfl cert30_valid (by decide) 5 h5 true hC6 cert_N30_34 ok_N30_34
          · push Not at h34
            by_cases h45 : N ≤ 45
            · exact dp_contra hN h45 (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
                (by omega : 35 ≤ N) cert35 rfl cert35_valid (by decide) 5 h5 true hC6 cert_N35_45 ok_N35_45
            · push Not at h45
              exact dp_contra hN (by omega : N ≤ 53) (by omega) valid early nn edge hw hq floor wt mom hB2 hL2 h2i hno
                (by omega : 46 ≤ N) cert46 rfl cert46_valid (by decide) 5 h5 true hC6 cert_N46_53 ok_N46_53

private theorem h1_proof :
    OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1.H1 := by
  intro N hN ih s i f p w q B C valid _ early nn edge hw hq floor wt mom
  by_cases hsb : ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1 / 2 ≤ overhang hN t
  · exact Or.inl hsb
  · right
    have hB2 := clause3_two_bases hN valid nn edge hw hq floor wt mom hsb
    have h2i := two_le_layer_i hN valid nn edge hw hq floor wt hB2 hsb
    have hL2 := clause4_row2_card hN ih valid nn edge hw hq floor wt mom hB2 h2i hsb
    have hC5 := clause5_row2_width hN ih valid nn edge hw hq floor wt mom hB2 h2i hsb
    have hC7 : ∀ j, s.layer j = 2 → w j ≤ (N : ℝ) - 1 ∧ q j ≤ 1 - (w j + 1 / 2) / ((N : ℝ) - 1) :=
      fun j hj => clause7_row2_bound valid nn edge hw hq floor wt mom hB2 hj
    have hC8 : ∀ k (S : Finset (Fin N)), i ∈ S → S.card < N → (∀ j ∈ S, k < s.layer j) →
        (∀ j b, k < s.layer b → f j b ≠ 0 → (j ∈ S ↔ b ∈ S)) →
        ∃ j ∈ S, s.layer j = k + 1 ∧ harmC N - harmC S.card < q j :=
      fun k S hiS hcard habove hclosed =>
        clause8_cuts hN ih valid nn edge hw hq wt mom hsb k S hiS hcard habove hclosed
    have hN12 := clause1_size_ge12 hN valid early nn edge hw hq floor wt mom hB2 hL2 h2i hsb
    have h6i := clause2_layer_ge6 hN hN12 valid early nn edge hw hq floor wt mom hB2 hL2 h2i hsb
    have hC6 := clause6_row3_width hN valid nn edge hw hq floor wt mom hsb (by omega) (by omega) hB2 hL2
    exact ⟨hN12, h6i, hB2, hL2, hC5, hC6, hC7, hC8⟩

end OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H1

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1.H1 :=
  OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H1.h1_proof
