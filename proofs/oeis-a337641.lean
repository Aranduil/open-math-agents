import OMAStatements.S_oeis_a337641

/-!
# OEIS A337641: Blomberg's conjecture, with attainment

Sources and credit.
* The upper bound (at most 7 sides) is the work of pull request #401931 of this repository
  (`proofs/oeis-a337641-c2.lean`, author account `chelindos-eng`, Apache-2.0). Its text is reused below
  unchanged, apart from the namespace of the statement and the removal of its final `OMA.solution`.
* New part (namespace `PEM_A337641`, at the end): an explicit heptagon for every `n = 9k` and `n = 9k + 1`,
  `k ≥ 1`. Hence 7 is attained for infinitely many arm lengths, and in particular the statement below.
  That 7 occurs for n = 9 was already observed numerically in the OEIS entry (L. Blomberg, 2020).
-/


/-!
# Proof of OEIS A337641 (Every region in the central square has at most 7 sides)

Direct proof via:
1. Exact line classification of `drawing n` on `(0, 1)²` into diagonals and four lattice-chord
   families `F1, F2, F3, F4`, plus polygonal closure & extreme-point bound `sideCount ≤ |E|`.
2. Constructive Bézout witness uniqueness (`≤ 1` essential side per half-family) + `D₄` reduction
   to `T_B = {y < x, x + y < 1}`, showing `sideCount ≥ 8` forces two nested empty 4-gons `Q_V`
   (`F3 ∪ F4`) and `Q_H` (`F1 ∪ F2`) with mutually interior vertices.
3. Axis-Aligned Diamond Structure Theorem (Lemma 3): `Q_V` has vertically aligned vertices
   `(p/q, k/q)` and `(p/q, (k+1)/q)` with maximal slopes; dually `Q_H` has `(m/s, r/s)` and
   `((m+1)/s, r/s)`.
4. Small-denominator elimination (`q ≥ 3, s ≥ 3`, Lemma 4) and full arithmetic impossibility of the
   resulting `DiamondSystem` (Lemmas 5–7, Cases I–IV + finite kernel-decided certificates).
-/

namespace OEIS_A337641_Geom

open OMA.S_oeis_a337641
open scoped Classical

noncomputable section

inductive AllLine where
  | x0
  | x1
  | y0
  | y1
  | diag1
  | diag2
  | f1 (a b : ℤ)
  | f2 (a b : ℤ)
  | f3 (a b : ℤ)
  | f4 (a b : ℤ)
  deriving DecidableEq

def AllLine.coeffA : AllLine → ℝ
  | .x0 => 1
  | .x1 => -1
  | .y0 => 0
  | .y1 => 0
  | .diag1 => 1
  | .diag2 => 1
  | .f1 _ _ => 1
  | .f2 _ _ => 1
  | .f3 a b => (b - a : ℤ)
  | .f4 a b => (b - a : ℤ)

def AllLine.coeffB : AllLine → ℝ
  | .x0 => 0
  | .x1 => 0
  | .y0 => 1
  | .y1 => -1
  | .diag1 => -1
  | .diag2 => 1
  | .f1 a b => -((b - a : ℤ) : ℝ)
  | .f2 a b => ((b - a : ℤ) : ℝ)
  | .f3 _ _ => -1
  | .f4 _ _ => 1

def AllLine.coeffC : AllLine → ℝ
  | .x0 => 0
  | .x1 => 1
  | .y0 => 0
  | .y1 => 1
  | .diag1 => 0
  | .diag2 => -1
  | .f1 a _ => -(a : ℝ)
  | .f2 _ b => -(b : ℝ)
  | .f3 a _ => (a : ℝ)
  | .f4 _ b => -(b : ℝ)

def AllLine.eval (L : AllLine) (q : Point) : ℝ :=
  L.coeffA * q.1 + L.coeffB * q.2 + L.coeffC

lemma AllLine.normal_ne_zero (L : AllLine) : L.coeffA ≠ 0 ∨ L.coeffB ≠ 0 := by
  cases L <;> simp [AllLine.coeffA, AllLine.coeffB]

lemma AllLine.normal_sq_pos (L : AllLine) : 0 < L.coeffA ^ 2 + L.coeffB ^ 2 := by
  rcases L.normal_ne_zero with h | h <;> positivity

def AllLine.sgn (p : Point) (L : AllLine) : ℝ :=
  if 0 ≤ L.eval p then 1 else -1

def AllLine.sA (p : Point) (L : AllLine) : ℝ := L.sgn p * L.coeffA
def AllLine.sB (p : Point) (L : AllLine) : ℝ := L.sgn p * L.coeffB
def AllLine.sC (p : Point) (L : AllLine) : ℝ := L.sgn p * L.coeffC

def AllLine.sEval (p : Point) (L : AllLine) (q : Point) : ℝ :=
  L.sgn p * L.eval q

lemma AllLine.sEval_eq (p : Point) (L : AllLine) (q : Point) :
    L.sEval p q = L.sA p * q.1 + L.sB p * q.2 + L.sC p := by
  simp [AllLine.sEval, AllLine.sA, AllLine.sB, AllLine.sC, AllLine.eval]
  ring

lemma AllLine.sEval_affine (p : Point) (L : AllLine) (t : ℝ) (q₁ q₂ : Point) :
    L.sEval p ((1 - t) • q₁ + t • q₂) = (1 - t) * L.sEval p q₁ + t * L.sEval p q₂ := by
  simp only [AllLine.sEval_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

lemma AllLine.sEval_pos_self {p : Point} {L : AllLine} (h : L.eval p ≠ 0) :
    0 < L.sEval p p := by
  unfold AllLine.sEval AllLine.sgn
  split_ifs with hp
  · have : 0 < L.eval p := lt_of_le_of_ne hp h.symm
    linarith
  · have : L.eval p < 0 := lt_of_not_ge hp
    linarith

lemma AllLine.sEval_eq_zero_iff (p : Point) (L : AllLine) (q : Point) :
    L.sEval p q = 0 ↔ L.eval q = 0 := by
  unfold AllLine.sEval AllLine.sgn
  split_ifs <;> simp

lemma AllLine.sNormal_sq_pos (p : Point) (L : AllLine) : 0 < L.sA p ^ 2 + L.sB p ^ 2 := by
  have h1 : L.sgn p ^ 2 = 1 := by unfold AllLine.sgn; split_ifs <;> norm_num
  have h2 : L.sA p ^ 2 + L.sB p ^ 2 = L.sgn p ^ 2 * (L.coeffA ^ 2 + L.coeffB ^ 2) := by
    simp [AllLine.sA, AllLine.sB]; ring
  rw [h2, h1, one_mul]
  exact L.normal_sq_pos

lemma AllLine.continuous_sEval (p : Point) (L : AllLine) : Continuous (L.sEval p) := by
  have h : L.sEval p = fun q => L.sA p * q.1 + L.sB p * q.2 + L.sC p := funext (L.sEval_eq p)
  rw [h]
  fun_prop

def paramPairs (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) 0) ×ˢ (Finset.Icc 1 ((n : ℤ) + 1))).filter (fun ab => 2 ≤ ab.2 - ab.1)

def drawingLines (n : ℕ) : Finset AllLine :=
  {.diag1, .diag2} ∪
  (paramPairs n).image (fun ab => AllLine.f1 ab.1 ab.2) ∪
  (paramPairs n).image (fun ab => AllLine.f2 ab.1 ab.2) ∪
  (paramPairs n).image (fun ab => AllLine.f3 ab.1 ab.2) ∪
  (paramPairs n).image (fun ab => AllLine.f4 ab.1 ab.2)

def squareLines : Finset AllLine := {.x0, .x1, .y0, .y1}

def allLinesFinset (n : ℕ) : Finset AllLine := squareLines ∪ drawingLines n

def unitSquareOpen : Set Point := {q | 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1}

lemma mem_paramPairs {n : ℕ} {a b : ℤ} :
    (a, b) ∈ paramPairs n ↔ -(n : ℤ) ≤ a ∧ a ≤ 0 ∧ 1 ≤ b ∧ b ≤ (n : ℤ) + 1 ∧ 2 ≤ b - a := by
  simp [paramPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc]

def AllLine.valid (n : ℕ) : AllLine → Prop
  | .x0 | .x1 | .y0 | .y1 | .diag1 | .diag2 => True
  | .f1 a b | .f2 a b | .f3 a b | .f4 a b =>
      -(n : ℤ) ≤ a ∧ a ≤ 0 ∧ 1 ≤ b ∧ b ≤ (n : ℤ) + 1 ∧ 2 ≤ b - a

lemma valid_of_mem_allLinesFinset {n : ℕ} {L : AllLine} (hL : L ∈ allLinesFinset n) :
    L.valid n := by
  simp only [allLinesFinset, squareLines, drawingLines, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image] at hL
  rcases hL with (rfl | rfl | rfl | rfl) | ((((rfl | rfl) | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨⟨a, b⟩, hab, rfl⟩
  all_goals try trivial
  all_goals exact mem_paramPairs.mp hab

def AllLine.iA : AllLine → ℤ
  | .x0 => 1 | .x1 => -1 | .y0 => 0 | .y1 => 0 | .diag1 => 1 | .diag2 => 1
  | .f1 _ _ => 1 | .f2 _ _ => 1 | .f3 a b => b - a | .f4 a b => b - a

def AllLine.iB : AllLine → ℤ
  | .x0 => 0 | .x1 => 0 | .y0 => 1 | .y1 => -1 | .diag1 => -1 | .diag2 => 1
  | .f1 a b => -(b - a) | .f2 a b => b - a | .f3 _ _ => -1 | .f4 _ _ => 1

def AllLine.iC : AllLine → ℤ
  | .x0 => 0 | .x1 => 1 | .y0 => 0 | .y1 => 1 | .diag1 => 0 | .diag2 => -1
  | .f1 a _ => -a | .f2 _ b => -b | .f3 a _ => a | .f4 _ b => -b

lemma AllLine.coeff_cast (L : AllLine) :
    L.coeffA = (L.iA : ℝ) ∧ L.coeffB = (L.iB : ℝ) ∧ L.coeffC = (L.iC : ℝ) := by
  cases L <;> simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC, AllLine.iA, AllLine.iB, AllLine.iC]

lemma not_proportional_of_ne {n : ℕ} {L₁ L₂ : AllLine}
    (h₁ : L₁.valid n) (h₂ : L₂.valid n) (hne : L₁ ≠ L₂) :
    L₁.coeffA * L₂.coeffB ≠ L₁.coeffB * L₂.coeffA ∨
    L₁.coeffA * L₂.coeffC ≠ L₁.coeffC * L₂.coeffA ∨
    L₁.coeffB * L₂.coeffC ≠ L₁.coeffC * L₂.coeffB := by
  by_contra h
  push Not at h
  rcases h with ⟨hAB, hAC, hBC⟩
  rcases L₁.coeff_cast with ⟨hA1, hB1, hC1⟩
  rcases L₂.coeff_cast with ⟨hA2, hB2, hC2⟩
  simp only [hA1, hB1, hC1, hA2, hB2, hC2] at hAB hAC hBC
  have iAB : L₁.iA * L₂.iB = L₁.iB * L₂.iA := by exact_mod_cast hAB
  have iAC : L₁.iA * L₂.iC = L₁.iC * L₂.iA := by exact_mod_cast hAC
  have iBC : L₁.iB * L₂.iC = L₁.iC * L₂.iB := by exact_mod_cast hBC
  apply hne
  cases L₁ <;> cases L₂
  all_goals simp only [AllLine.iA, AllLine.iB, AllLine.iC, AllLine.valid] at h₁ h₂ iAB iAC iBC ⊢
  all_goals try rfl
  all_goals try omega
  all_goals try nlinarith
  all_goals congr <;> omega

lemma eq_of_eval_zero_two {n : ℕ} {L₁ L₂ : AllLine}
    (h₁ : L₁.valid n) (h₂ : L₂.valid n) (hne : L₁ ≠ L₂)
    {q₁ q₂ : Point} (hq11 : L₁.eval q₁ = 0) (hq12 : L₂.eval q₁ = 0)
    (hq21 : L₁.eval q₂ = 0) (hq22 : L₂.eval q₂ = 0) : q₁ = q₂ := by
  have hdet : L₁.coeffA * L₂.coeffB ≠ L₁.coeffB * L₂.coeffA := by
    intro hAB
    have hnp := not_proportional_of_ne h₁ h₂ hne
    rcases hnp with h | hAC | hBC
    · exact h hAB
    · apply hAC
      have e1 : L₁.coeffA * q₁.1 + L₁.coeffB * q₁.2 + L₁.coeffC = 0 := hq11
      have e2 : L₂.coeffA * q₁.1 + L₂.coeffB * q₁.2 + L₂.coeffC = 0 := hq12
      linear_combination L₁.coeffA * e2 - L₂.coeffA * e1 - q₁.2 * hAB
    · apply hBC
      have e1 : L₁.coeffA * q₁.1 + L₁.coeffB * q₁.2 + L₁.coeffC = 0 := hq11
      have e2 : L₂.coeffA * q₁.1 + L₂.coeffB * q₁.2 + L₂.coeffC = 0 := hq12
      linear_combination L₁.coeffB * e2 - L₂.coeffB * e1 + q₁.1 * hAB
  have dx : (L₁.coeffA * L₂.coeffB - L₁.coeffB * L₂.coeffA) * (q₁.1 - q₂.1) = 0 := by
    have e11 : L₁.coeffA * q₁.1 + L₁.coeffB * q₁.2 + L₁.coeffC = 0 := hq11
    have e12 : L₂.coeffA * q₁.1 + L₂.coeffB * q₁.2 + L₂.coeffC = 0 := hq12
    have e21 : L₁.coeffA * q₂.1 + L₁.coeffB * q₂.2 + L₁.coeffC = 0 := hq21
    have e22 : L₂.coeffA * q₂.1 + L₂.coeffB * q₂.2 + L₂.coeffC = 0 := hq22
    linear_combination L₂.coeffB * (e11 - e21) - L₁.coeffB * (e12 - e22)
  have dy : (L₁.coeffA * L₂.coeffB - L₁.coeffB * L₂.coeffA) * (q₁.2 - q₂.2) = 0 := by
    have e11 : L₁.coeffA * q₁.1 + L₁.coeffB * q₁.2 + L₁.coeffC = 0 := hq11
    have e12 : L₂.coeffA * q₁.1 + L₂.coeffB * q₁.2 + L₂.coeffC = 0 := hq12
    have e21 : L₁.coeffA * q₂.1 + L₁.coeffB * q₂.2 + L₁.coeffC = 0 := hq21
    have e22 : L₂.coeffA * q₂.1 + L₂.coeffB * q₂.2 + L₂.coeffC = 0 := hq22
    linear_combination -L₂.coeffA * (e11 - e21) + L₁.coeffA * (e12 - e22)
  have hd0 : L₁.coeffA * L₂.coeffB - L₁.coeffB * L₂.coeffA ≠ 0 := sub_ne_zero.mpr hdet
  have hx : q₁.1 = q₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp dx).resolve_left hd0)
  have hy : q₁.2 = q₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp dy).resolve_left hd0)
  exact Prod.ext hx hy

private lemma seg_mem_cross_horiz {n : ℕ} {a b : ℤ}
    (ha1 : -(n : ℤ) ≤ a) (ha2 : a ≤ (n : ℤ) + 1)
    (hb1 : -(n : ℤ) ≤ b) (hb2 : b ≤ (n : ℤ) + 1) :
    segment ℝ (fromLattice (a, 0)) (fromLattice (b, 1)) ⊆ cross n := by
  intro q hq
  rw [segment_eq_image] at hq
  rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  left
  simp only [fromLattice, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Int.cast_zero, Int.cast_one,
    mul_zero, mul_one, zero_add]
  have ha1' : -(n : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have ha2' : (a : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast ha2
  have hb1' : -(n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hb2' : (b : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hb2
  refine ⟨by nlinarith, by nlinarith, ht0, ht1⟩

private lemma seg_mem_cross_vert {n : ℕ} {a b : ℤ}
    (ha1 : -(n : ℤ) ≤ a) (ha2 : a ≤ (n : ℤ) + 1)
    (hb1 : -(n : ℤ) ≤ b) (hb2 : b ≤ (n : ℤ) + 1) :
    segment ℝ (fromLattice (0, a)) (fromLattice (1, b)) ⊆ cross n := by
  intro q hq
  rw [segment_eq_image] at hq
  rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  right
  simp only [fromLattice, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Int.cast_zero, Int.cast_one,
    mul_zero, mul_one, zero_add]
  have ha1' : -(n : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have ha2' : (a : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast ha2
  have hb1' : -(n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hb2' : (b : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hb2
  refine ⟨by nlinarith, by nlinarith, ht0, ht1⟩

private lemma no_mixed_arm_cut {n : ℕ} {k m : ℤ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hsub : segment ℝ (fromLattice (1, -m)) (fromLattice (-k, 1)) ⊆ cross n)
    {q : Point} (hqU : q ∈ unitSquareOpen)
    (hq : q ∈ segment ℝ (fromLattice (1, -m)) (fromLattice (-k, 1))) : False := by
  rw [segment_eq_image] at hq
  rcases hq with ⟨t, ⟨ht0, ht1⟩, hqt⟩
  have hqx : (1 - t) * 1 + t * (-(k : ℝ)) = q.1 := by
    have := congrArg Prod.fst hqt; simpa [fromLattice] using this
  have hqy : (1 - t) * (-(m : ℝ)) + t * 1 = q.2 := by
    have := congrArg Prod.snd hqt; simpa [fromLattice] using this
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  by_cases hkm : k = 1 ∧ m = 1
  · rcases hkm with ⟨rfl, rfl⟩
    simp at hqx hqy
    linarith [hqU.1, hqU.2.2.1]
  · have hkm2 : (2 : ℝ) ≤ (k : ℝ) * (m : ℝ) := by
      have : (2 : ℤ) ≤ k * m := by
        rcases eq_or_lt_of_le hk with rfl | hk2 <;> rcases eq_or_lt_of_le hm with rfl | hm2
        · exact absurd ⟨rfl, rfl⟩ hkm
        · omega
        · omega
        · nlinarith
      exact_mod_cast this
    set s : ℝ := (1 / ((k : ℝ) + 1) + (m : ℝ) / ((m : ℝ) + 1)) / 2
    have hfrac : 1 / ((k : ℝ) + 1) < (m : ℝ) / ((m : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hs_gt : 1 / ((k : ℝ) + 1) < s := by dsimp [s]; linarith
    have hs_lt : s < (m : ℝ) / ((m : ℝ) + 1) := by dsimp [s]; linarith
    have hs0 : 0 ≤ s := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hs1 : s ≤ 1 := by
      have : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      linarith
    have hw_mem : (1 - s) • fromLattice (1, -m) + s • fromLattice (-k, 1) ∈ cross n :=
      hsub (by rw [segment_eq_image]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    have hwx : ((1 - s) • fromLattice (1, -m) + s • fromLattice (-k, 1)).1 < 0 := by
      simp only [fromLattice, Prod.smul_fst, Prod.fst_add, smul_eq_mul, Int.cast_one, Int.cast_neg]
      have : 1 < s * ((k : ℝ) + 1) := (div_lt_iff₀ (by linarith)).mp hs_gt
      linarith
    have hwy : ((1 - s) • fromLattice (1, -m) + s • fromLattice (-k, 1)).2 < 0 := by
      simp only [fromLattice, Prod.smul_snd, Prod.snd_add, smul_eq_mul, Int.cast_one, Int.cast_neg]
      have : s * ((m : ℝ) + 1) < (m : ℝ) := (lt_div_iff₀ (by linarith)).mp hs_lt
      linarith
    rcases hw_mem with hH | hV <;> linarith

private lemma mem_cross_reflectX {n : ℕ} {q : Point} (hq : q ∈ cross n) :
    (1 - q.1, q.2) ∈ cross n := by
  rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left; refine ⟨by linarith, by linarith, h3, h4⟩
  · right; refine ⟨h1, h2, by linarith, by linarith⟩

private lemma mem_cross_reflectY {n : ℕ} {q : Point} (hq : q ∈ cross n) :
    (q.1, 1 - q.2) ∈ cross n := by
  rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left; refine ⟨h1, h2, by linarith, by linarith⟩
  · right; refine ⟨by linarith, by linarith, h3, h4⟩

private lemma seg_reflectX {n : ℕ} {u v : ℤ × ℤ}
    (hsub : segment ℝ (fromLattice u) (fromLattice v) ⊆ cross n) :
    segment ℝ (fromLattice (1 - u.1, u.2)) (fromLattice (1 - v.1, v.2)) ⊆ cross n := by
  intro q hq
  rw [segment_eq_image] at hq
  rcases hq with ⟨t, ht, rfl⟩
  have h1 := hsub (by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩)
  have h2 := mem_cross_reflectX h1
  convert h2 using 1
  ext <;> simp [fromLattice] <;> ring

private lemma seg_reflectY {n : ℕ} {u v : ℤ × ℤ}
    (hsub : segment ℝ (fromLattice u) (fromLattice v) ⊆ cross n) :
    segment ℝ (fromLattice (u.1, 1 - u.2)) (fromLattice (v.1, 1 - v.2)) ⊆ cross n := by
  intro q hq
  rw [segment_eq_image] at hq
  rcases hq with ⟨t, ht, rfl⟩
  have h1 := hsub (by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩)
  have h2 := mem_cross_reflectY h1
  convert h2 using 1
  ext <;> simp [fromLattice] <;> ring

private lemma no_mixed_arm_any {n : ℕ} {u v : ℤ × ℤ}
    (hu_in : fromLattice u ∈ cross n) (hv_in : fromLattice v ∈ cross n)
    (hu_y : u.2 ≤ -1 ∨ 2 ≤ u.2) (hv_x : v.1 ≤ -1 ∨ 2 ≤ v.1)
    (hsub : segment ℝ (fromLattice u) (fromLattice v) ⊆ cross n)
    {q : Point} (hqU : q ∈ unitSquareOpen)
    (hq : q ∈ segment ℝ (fromLattice u) (fromLattice v)) : False := by
  have hu_x : u.1 = 0 ∨ u.1 = 1 := by
    rcases hu_in with ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩
    · simp only [fromLattice] at h3 h4
      have : (0 : ℤ) ≤ u.2 ∧ u.2 ≤ 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
      omega
    · simp only [fromLattice] at h3 h4
      have : (0 : ℤ) ≤ u.1 ∧ u.1 ≤ 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
      omega
  have hv_y : v.2 = 0 ∨ v.2 = 1 := by
    rcases hv_in with ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩
    · simp only [fromLattice] at h3 h4
      have : (0 : ℤ) ≤ v.2 ∧ v.2 ≤ 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
      omega
    · simp only [fromLattice] at h3 h4
      have : (0 : ℤ) ≤ v.1 ∧ v.1 ≤ 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
      omega
  suffices hred : ∀ (u' v' : ℤ × ℤ),
      (u'.1 = 0 ∨ u'.1 = 1) → u'.2 ≤ -1 → v'.1 ≤ -1 → (v'.2 = 0 ∨ v'.2 = 1) →
      segment ℝ (fromLattice u') (fromLattice v') ⊆ cross n →
      ∀ q' ∈ unitSquareOpen, q' ∈ segment ℝ (fromLattice u') (fromLattice v') → False by
    rcases hv_x with hvx | hvx <;> rcases hu_y with huy | huy
    · exact hred u v hu_x huy hvx hv_y hsub q hqU hq
    · refine hred (u.1, 1 - u.2) (v.1, 1 - v.2) hu_x (by omega) hvx (by omega)
        (seg_reflectY hsub) (q.1, 1 - q.2)
        ⟨hqU.1, hqU.2.1, by linarith [hqU.2.2.2], by linarith [hqU.2.2.1]⟩ ?_
      rw [segment_eq_image] at hq ⊢
      rcases hq with ⟨t, ht, rfl⟩
      exact ⟨t, ht, by ext <;> simp [fromLattice] <;> ring⟩
    · refine hred (1 - u.1, u.2) (1 - v.1, v.2) (by omega) huy (by omega) hv_y
        (seg_reflectX hsub) (1 - q.1, q.2)
        ⟨by linarith [hqU.2.1], by linarith [hqU.1], hqU.2.2.1, hqU.2.2.2⟩ ?_
      rw [segment_eq_image] at hq ⊢
      rcases hq with ⟨t, ht, rfl⟩
      exact ⟨t, ht, by ext <;> simp [fromLattice] <;> ring⟩
    · refine hred (1 - u.1, 1 - u.2) (1 - v.1, 1 - v.2) (by omega) (by omega) (by omega) (by omega)
        (seg_reflectY (seg_reflectX hsub)) (1 - q.1, 1 - q.2)
        ⟨by linarith [hqU.2.1], by linarith [hqU.1], by linarith [hqU.2.2.2], by linarith [hqU.2.2.1]⟩ ?_
      rw [segment_eq_image] at hq ⊢
      rcases hq with ⟨t, ht, rfl⟩
      exact ⟨t, ht, by ext <;> simp [fromLattice] <;> ring⟩
  intro u' v' hu'x hu'y hv'x hv'y hsub' q' hq'U hq'
  rcases hu'x with hu0 | hu1
  · -- u'.1 = 0, v'.1 ≤ -1 ⇒ every point on segment has x ≤ 0
    rw [segment_eq_image] at hq'
    rcases hq' with ⟨t, ⟨ht0, ht1⟩, hqt⟩
    have hqx : (1 - t) * (u'.1 : ℝ) + t * (v'.1 : ℝ) = q'.1 := by
      have := congrArg Prod.fst hqt; simpa [fromLattice] using this
    have hv1 : (v'.1 : ℝ) ≤ -1 := by exact_mod_cast hv'x
    rw [hu0] at hqx; simp at hqx
    nlinarith [hq'U.1]
  · rcases hv'y with hv0 | hv1
    · -- v'.2 = 0, u'.2 ≤ -1 ⇒ every point on segment has y ≤ 0
      rw [segment_eq_image] at hq'
      rcases hq' with ⟨t, ⟨ht0, ht1⟩, hqt⟩
      have hqy : (1 - t) * (u'.2 : ℝ) + t * (v'.2 : ℝ) = q'.2 := by
        have := congrArg Prod.snd hqt; simpa [fromLattice] using this
      have hu2 : (u'.2 : ℝ) ≤ -1 := by exact_mod_cast hu'y
      rw [hv0] at hqy; simp at hqy
      nlinarith [hq'U.2.2.1]
    · -- u' = (1, -m), v' = (-k, 1) with k, m ≥ 1
      have hu_eq : u' = (1, -(-u'.2)) := by ext <;> simp [hu1]
      have hv_eq : v' = (-(-v'.1), 1) := by ext <;> simp [hv1]
      rw [hu_eq, hv_eq] at hsub' hq'
      exact no_mixed_arm_cut (by omega) (by omega) hsub' hq'U hq'

theorem mem_drawing_iff_exists_line {n : ℕ} {q : Point} (hqU : q ∈ unitSquareOpen) :
    q ∈ drawing n ↔ ∃ L ∈ drawingLines n, L.eval q = 0 := by
  constructor
  · rintro ⟨u, v, huv, hsub, hq⟩
    have hu_in : fromLattice u ∈ cross n := hsub (left_mem_segment ℝ _ _)
    have hv_in : fromLattice v ∈ cross n := hsub (right_mem_segment ℝ _ _)
    have h_horiz : ∀ (u' v' : ℤ × ℤ),
        fromLattice u' ∈ cross n → fromLattice v' ∈ cross n →
        (0 ≤ u'.2 ∧ u'.2 ≤ 1) → (0 ≤ v'.2 ∧ v'.2 ≤ 1) →
        q ∈ segment ℝ (fromLattice u') (fromLattice v') →
        ∃ L ∈ drawingLines n, L.eval q = 0 := by
      intro u' v' hu' hv' huy hvy hq'
      rw [segment_eq_image] at hq'
      rcases hq' with ⟨t, ⟨ht0, ht1⟩, hqt⟩
      have hqx : (1 - t) * (u'.1 : ℝ) + t * (v'.1 : ℝ) = q.1 := by
        have := congrArg Prod.fst hqt; simpa [fromLattice] using this
      have hqy : (1 - t) * (u'.2 : ℝ) + t * (v'.2 : ℝ) = q.2 := by
        have := congrArg Prod.snd hqt; simpa [fromLattice] using this
      have hu_x_rng : -(n : ℤ) ≤ u'.1 ∧ u'.1 ≤ (n : ℤ) + 1 := by
        rcases hu' with ⟨h1, h2, _, _⟩ | ⟨_, _, h3, h4⟩
        · simp only [fromLattice] at h1 h2; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        · simp only [fromLattice] at h3 h4
          have : (0 : ℤ) ≤ u'.1 ∧ u'.1 ≤ 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
          omega
      have hv_x_rng : -(n : ℤ) ≤ v'.1 ∧ v'.1 ≤ (n : ℤ) + 1 := by
        rcases hv' with ⟨h1, h2, _, _⟩ | ⟨_, _, h3, h4⟩
        · simp only [fromLattice] at h1 h2; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        · simp only [fromLattice] at h3 h4
          have : (0 : ℤ) ≤ v'.1 ∧ v'.1 ≤ 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
          omega
      have h01 : ∀ (a b : ℤ), -(n : ℤ) ≤ a → a ≤ (n : ℤ) + 1 →
          -(n : ℤ) ≤ b → b ≤ (n : ℤ) + 1 →
          (1 - q.2) * (a : ℝ) + q.2 * (b : ℝ) = q.1 →
          ∃ L ∈ drawingLines n, L.eval q = 0 := by
        intro a b ha1 ha2 hb1 hb2 hlin
        by_cases ha0 : a ≤ 0
        · have hb_ge1 : 1 ≤ b := by
            by_contra h
            have hb0 : (b : ℝ) ≤ 0 := by exact_mod_cast (show b ≤ 0 by omega)
            have ha0' : (a : ℝ) ≤ 0 := by exact_mod_cast ha0
            nlinarith [hqU.1, hqU.2.2.1, hqU.2.2.2]
          by_cases hd : b - a = 1
          · have ha_eq : a = 0 := by omega
            have hb_eq : b = 1 := by omega
            refine ⟨.diag1, by simp [drawingLines], ?_⟩
            subst ha_eq; subst hb_eq; simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hlin ⊢
            linarith
          · refine ⟨.f1 a b, ?_, ?_⟩
            · simp only [drawingLines, Finset.mem_union, Finset.mem_image]
              left; left; left; right
              exact ⟨(a, b), mem_paramPairs.mpr ⟨ha1, ha0, hb_ge1, hb2, by omega⟩, rfl⟩
            · simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
              linarith
        · have ha_ge1 : 1 ≤ a := by omega
          have hb0 : b ≤ 0 := by
            by_contra h
            have hb1' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
            have ha1' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge1
            nlinarith [hqU.2.1, hqU.2.2.1, hqU.2.2.2]
          by_cases hd : a - b = 1
          · have ha_eq : a = 1 := by omega
            have hb_eq : b = 0 := by omega
            refine ⟨.diag2, by simp [drawingLines], ?_⟩
            subst ha_eq; subst hb_eq; simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hlin ⊢
            linarith
          · refine ⟨.f2 b a, ?_, ?_⟩
            · simp only [drawingLines, Finset.mem_union, Finset.mem_image]
              left; left; right
              exact ⟨(b, a), mem_paramPairs.mpr ⟨hb1, hb0, ha_ge1, ha2, by omega⟩, rfl⟩
            · simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
              linarith
      have hcases : (u'.2 = 0 ∧ v'.2 = 1) ∨ (u'.2 = 1 ∧ v'.2 = 0) := by
        have hu01 : u'.2 = 0 ∨ u'.2 = 1 := by omega
        have hv01 : v'.2 = 0 ∨ v'.2 = 1 := by omega
        rcases hu01 with h1 | h1 <;> rcases hv01 with h2 | h2
        · rw [h1, h2] at hqy; simp at hqy; linarith [hqU.2.2.1]
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · rw [h1, h2] at hqy; simp at hqy; linarith [hqU.2.2.2]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hqy; simp at hqy
        exact h01 u'.1 v'.1 hu_x_rng.1 hu_x_rng.2 hv_x_rng.1 hv_x_rng.2 (by rw [← hqy]; exact hqx)
      · rw [h1, h2] at hqy; simp at hqy
        have ht_eq : t = 1 - q.2 := by linarith
        exact h01 v'.1 u'.1 hv_x_rng.1 hv_x_rng.2 hu_x_rng.1 hu_x_rng.2 (by rw [ht_eq] at hqx; linarith)
    have h_vert : ∀ (u' v' : ℤ × ℤ),
        fromLattice u' ∈ cross n → fromLattice v' ∈ cross n →
        (0 ≤ u'.1 ∧ u'.1 ≤ 1) → (0 ≤ v'.1 ∧ v'.1 ≤ 1) →
        q ∈ segment ℝ (fromLattice u') (fromLattice v') →
        ∃ L ∈ drawingLines n, L.eval q = 0 := by
      intro u' v' hu' hv' hux hvx hq'
      rw [segment_eq_image] at hq'
      rcases hq' with ⟨t, ⟨ht0, ht1⟩, hqt⟩
      have hqx : (1 - t) * (u'.1 : ℝ) + t * (v'.1 : ℝ) = q.1 := by
        have := congrArg Prod.fst hqt; simpa [fromLattice] using this
      have hqy : (1 - t) * (u'.2 : ℝ) + t * (v'.2 : ℝ) = q.2 := by
        have := congrArg Prod.snd hqt; simpa [fromLattice] using this
      have hu_y_rng : -(n : ℤ) ≤ u'.2 ∧ u'.2 ≤ (n : ℤ) + 1 := by
        rcases hu' with ⟨_, _, h3, h4⟩ | ⟨h1, h2, _, _⟩
        · simp only [fromLattice] at h3 h4
          have : (0 : ℤ) ≤ u'.2 ∧ u'.2 ≤ 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
          omega
        · simp only [fromLattice] at h1 h2; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hv_y_rng : -(n : ℤ) ≤ v'.2 ∧ v'.2 ≤ (n : ℤ) + 1 := by
        rcases hv' with ⟨_, _, h3, h4⟩ | ⟨h1, h2, _, _⟩
        · simp only [fromLattice] at h3 h4
          have : (0 : ℤ) ≤ v'.2 ∧ v'.2 ≤ 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
          omega
        · simp only [fromLattice] at h1 h2; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have h01 : ∀ (a b : ℤ), -(n : ℤ) ≤ a → a ≤ (n : ℤ) + 1 →
          -(n : ℤ) ≤ b → b ≤ (n : ℤ) + 1 →
          (1 - q.1) * (a : ℝ) + q.1 * (b : ℝ) = q.2 →
          ∃ L ∈ drawingLines n, L.eval q = 0 := by
        intro a b ha1 ha2 hb1 hb2 hlin
        by_cases ha0 : a ≤ 0
        · have hb_ge1 : 1 ≤ b := by
            by_contra h
            have hb0 : (b : ℝ) ≤ 0 := by exact_mod_cast (show b ≤ 0 by omega)
            have ha0' : (a : ℝ) ≤ 0 := by exact_mod_cast ha0
            nlinarith [hqU.1, hqU.2.1, hqU.2.2.1]
          by_cases hd : b - a = 1
          · have ha_eq : a = 0 := by omega
            have hb_eq : b = 1 := by omega
            refine ⟨.diag1, by simp [drawingLines], ?_⟩
            subst ha_eq; subst hb_eq; simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hlin ⊢
            linarith
          · refine ⟨.f3 a b, ?_, ?_⟩
            · simp only [drawingLines, Finset.mem_union, Finset.mem_image]
              left; right
              exact ⟨(a, b), mem_paramPairs.mpr ⟨ha1, ha0, hb_ge1, hb2, by omega⟩, rfl⟩
            · simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
              linarith
        · have ha_ge1 : 1 ≤ a := by omega
          have hb0 : b ≤ 0 := by
            by_contra h
            have hb1' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
            have ha1' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge1
            nlinarith [hqU.1, hqU.2.1, hqU.2.2.2]
          by_cases hd : a - b = 1
          · have ha_eq : a = 1 := by omega
            have hb_eq : b = 0 := by omega
            refine ⟨.diag2, by simp [drawingLines], ?_⟩
            subst ha_eq; subst hb_eq; simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hlin ⊢
            linarith
          · refine ⟨.f4 b a, ?_, ?_⟩
            · simp only [drawingLines, Finset.mem_union, Finset.mem_image]
              right
              exact ⟨(b, a), mem_paramPairs.mpr ⟨hb1, hb0, ha_ge1, ha2, by omega⟩, rfl⟩
            · simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
              linarith
      have hcases : (u'.1 = 0 ∧ v'.1 = 1) ∨ (u'.1 = 1 ∧ v'.1 = 0) := by
        have hu01 : u'.1 = 0 ∨ u'.1 = 1 := by omega
        have hv01 : v'.1 = 0 ∨ v'.1 = 1 := by omega
        rcases hu01 with h1 | h1 <;> rcases hv01 with h2 | h2
        · rw [h1, h2] at hqx; simp at hqx; linarith [hqU.1]
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · rw [h1, h2] at hqx; simp at hqx; linarith [hqU.2.1]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hqx; simp at hqx
        exact h01 u'.2 v'.2 hu_y_rng.1 hu_y_rng.2 hv_y_rng.1 hv_y_rng.2 (by rw [← hqx]; exact hqy)
      · rw [h1, h2] at hqx; simp at hqx
        have ht_eq : t = 1 - q.1 := by linarith
        exact h01 v'.2 u'.2 hv_y_rng.1 hv_y_rng.2 hu_y_rng.1 hu_y_rng.2 (by rw [ht_eq] at hqy; linarith)
    by_cases hH : (0 ≤ u.2 ∧ u.2 ≤ 1) ∧ (0 ≤ v.2 ∧ v.2 ≤ 1)
    · exact h_horiz u v hu_in hv_in hH.1 hH.2 hq
    · by_cases hV : (0 ≤ u.1 ∧ u.1 ≤ 1) ∧ (0 ≤ v.1 ∧ v.1 ≤ 1)
      · exact h_vert u v hu_in hv_in hV.1 hV.2 hq
      · exfalso
        have hu_arm : (0 ≤ u.2 ∧ u.2 ≤ 1) ∨ (0 ≤ u.1 ∧ u.1 ≤ 1) := by
          rcases hu_in with ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩
          · simp only [fromLattice] at h3 h4; exact Or.inl ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
          · simp only [fromLattice] at h3 h4; exact Or.inr ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
        have hv_arm : (0 ≤ v.2 ∧ v.2 ≤ 1) ∨ (0 ≤ v.1 ∧ v.1 ≤ 1) := by
          rcases hv_in with ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩
          · simp only [fromLattice] at h3 h4; exact Or.inl ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
          · simp only [fromLattice] at h3 h4; exact Or.inr ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
        by_cases huy : 0 ≤ u.2 ∧ u.2 ≤ 1
        · have hvy : v.2 ≤ -1 ∨ 2 ≤ v.2 := by omega
          have hvx : 0 ≤ v.1 ∧ v.1 ≤ 1 := by rcases hv_arm with h | h; omega; exact h
          have hux : u.1 ≤ -1 ∨ 2 ≤ u.1 := by omega
          exact no_mixed_arm_any hv_in hu_in hvy hux
            (by rw [segment_symm]; exact hsub) hqU (by rw [segment_symm]; exact hq)
        · have huy' : u.2 ≤ -1 ∨ 2 ≤ u.2 := by omega
          have hux : 0 ≤ u.1 ∧ u.1 ≤ 1 := by rcases hu_arm with h | h; omega; exact h
          have hvx : v.1 ≤ -1 ∨ 2 ≤ v.1 := by omega
          exact no_mixed_arm_any hu_in hv_in huy' hvx hsub hqU hq
  · -- Reverse direction: every line in drawingLines n lies in drawing n on (0,1)²
    rintro ⟨L, hL, heval⟩
    simp only [drawingLines, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hL
    rcases hL with ((((rfl | rfl) | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨⟨a, b⟩, hab, rfl⟩
    · -- diag1
      refine ⟨(0, 0), (1, 1), by decide, seg_mem_cross_horiz (by omega) (by omega) (by omega) (by omega), ?_⟩
      rw [segment_eq_image]
      refine ⟨q.2, ⟨le_of_lt hqU.2.2.1, le_of_lt hqU.2.2.2⟩, ?_⟩
      simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at heval
      ext <;> simp [fromLattice] <;> linarith
    · -- diag2
      refine ⟨(1, 0), (0, 1), by decide, seg_mem_cross_horiz (by omega) (by omega) (by omega) (by omega), ?_⟩
      rw [segment_eq_image]
      refine ⟨q.2, ⟨le_of_lt hqU.2.2.1, le_of_lt hqU.2.2.2⟩, ?_⟩
      simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at heval
      ext <;> simp [fromLattice] <;> linarith
    · -- f1 a b
      have h := mem_paramPairs.mp hab
      refine ⟨(a, 0), (b, 1), by intro heq; exact absurd (congrArg Prod.snd heq) (by omega),
        seg_mem_cross_horiz h.1 (by omega) (by omega) h.2.2.2.1, ?_⟩
      rw [segment_eq_image]
      refine ⟨q.2, ⟨le_of_lt hqU.2.2.1, le_of_lt hqU.2.2.2⟩, ?_⟩
      simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at heval
      ext <;> simp [fromLattice] <;> linarith
    · -- f2 a b
      have h := mem_paramPairs.mp hab
      refine ⟨(b, 0), (a, 1), by intro heq; exact absurd (congrArg Prod.snd heq) (by omega),
        seg_mem_cross_horiz (by omega) h.2.2.2.1 h.1 (by omega), ?_⟩
      rw [segment_eq_image]
      refine ⟨q.2, ⟨le_of_lt hqU.2.2.1, le_of_lt hqU.2.2.2⟩, ?_⟩
      simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at heval
      ext <;> simp [fromLattice] <;> linarith
    · -- f3 a b
      have h := mem_paramPairs.mp hab
      refine ⟨(0, a), (1, b), by intro heq; exact absurd (congrArg Prod.fst heq) (by omega),
        seg_mem_cross_vert h.1 (by omega) (by omega) h.2.2.2.1, ?_⟩
      rw [segment_eq_image]
      refine ⟨q.1, ⟨le_of_lt hqU.1, le_of_lt hqU.2.1⟩, ?_⟩
      simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at heval
      ext <;> simp [fromLattice] <;> linarith
    · -- f4 a b
      have h := mem_paramPairs.mp hab
      refine ⟨(0, b), (1, a), by intro heq; exact absurd (congrArg Prod.fst heq) (by omega),
        seg_mem_cross_vert (by omega) h.2.2.2.1 h.1 (by omega), ?_⟩
      rw [segment_eq_image]
      refine ⟨q.1, ⟨le_of_lt hqU.1, le_of_lt hqU.2.1⟩, ?_⟩
      simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at heval
      ext <;> simp [fromLattice] <;> linarith

def polyOpen (S : Finset AllLine) (p : Point) : Set Point :=
  {q | ∀ L ∈ S, 0 < L.sEval p q}

def polyClosed (S : Finset AllLine) (p : Point) : Set Point :=
  {q | ∀ L ∈ S, 0 ≤ L.sEval p q}

def essentialOf (S : Finset AllLine) (p : Point) : Finset AllLine :=
  S.filter fun L =>
    ∃ q₁ ∈ polyClosed S p, ∃ q₂ ∈ polyClosed S p, q₁ ≠ q₂ ∧ L.eval q₁ = 0 ∧ L.eval q₂ = 0

lemma mem_essentialOf {S : Finset AllLine} {p : Point} {L : AllLine} :
    L ∈ essentialOf S p ↔ L ∈ S ∧
      ∃ q₁ ∈ polyClosed S p, ∃ q₂ ∈ polyClosed S p, q₁ ≠ q₂ ∧ L.eval q₁ = 0 ∧ L.eval q₂ = 0 := by
  simp [essentialOf]

lemma eval_ne_zero_of_mem_openRegions {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    {L : AllLine} (hL : L ∈ allLinesFinset n) : L.eval p ≠ 0 := by
  have hpU : p ∈ unitSquareOpen := hp.1
  simp only [allLinesFinset, squareLines, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hL
  rcases hL with (rfl | rfl | rfl | rfl) | hD
  · simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hpU.1]
  · simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hpU.2.1]
  · simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hpU.2.2.1]
  · simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hpU.2.2.2]
  · intro h0
    exact hp.2 ((mem_drawing_iff_exists_line hpU).mpr ⟨L, hD, h0⟩)

lemma mem_unitSquareOpen_of_polyOpen {S : Finset AllLine} {p q : Point}
    (hSq : squareLines ⊆ S) (hp : p ∈ unitSquareOpen) (hq : q ∈ polyOpen S p) :
    q ∈ unitSquareOpen := by
  have hx0 : 0 < AllLine.x0.sEval p q := hq .x0 (hSq (by simp [squareLines]))
  have hx1 : 0 < AllLine.x1.sEval p q := hq .x1 (hSq (by simp [squareLines]))
  have hy0 : 0 < AllLine.y0.sEval p q := hq .y0 (hSq (by simp [squareLines]))
  have hy1 : 0 < AllLine.y1.sEval p q := hq .y1 (hSq (by simp [squareLines]))
  have h1 : 0 ≤ AllLine.x0.eval p := by simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.1]
  have h2 : 0 ≤ AllLine.x1.eval p := by simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.2.1]
  have h3 : 0 ≤ AllLine.y0.eval p := by simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.2.2.1]
  have h4 : 0 ≤ AllLine.y1.eval p := by simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.2.2.2]
  simp only [AllLine.sEval, AllLine.sgn] at hx0 hx1 hy0 hy1
  rw [if_pos h1] at hx0; rw [if_pos h2] at hx1; rw [if_pos h3] at hy0; rw [if_pos h4] at hy1
  simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hx0 hx1 hy0 hy1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem connectedComponentIn_eq_polyOpen {n : ℕ} {p : Point} (hp : p ∈ openRegions n) :
    connectedComponentIn (openRegions n) p = polyOpen (allLinesFinset n) p := by
  apply Set.Subset.antisymm
  · intro q hq L hL
    have hpre : IsPreconnected ((L.sEval p) '' connectedComponentIn (openRegions n) p) :=
      isPreconnected_connectedComponentIn.image _ (L.continuous_sEval p).continuousOn
    have hp_mem : p ∈ connectedComponentIn (openRegions n) p :=
      mem_connectedComponentIn hp
    have hfp_pos : 0 < L.sEval p p :=
      AllLine.sEval_pos_self (eval_ne_zero_of_mem_openRegions hp hL)
    by_contra hle
    push Not at hle
    have h0_mem : (0 : ℝ) ∈ (L.sEval p) '' connectedComponentIn (openRegions n) p :=
      hpre.ordConnected.out ⟨q, hq, rfl⟩ ⟨p, hp_mem, rfl⟩ ⟨hle, le_of_lt hfp_pos⟩
    rcases h0_mem with ⟨r, hr, hr0⟩
    have hr_open : r ∈ openRegions n := connectedComponentIn_subset (openRegions n) p hr
    have hne := eval_ne_zero_of_mem_openRegions hr_open hL
    exact hne ((AllLine.sEval_eq_zero_iff p L r).mp hr0)
  · have hconv : Convex ℝ (polyOpen (allLinesFinset n) p) := by
      intro x hx y hy a b ha hb hab L hL
      have hx' := hx L hL
      have hy' := hy L hL
      have haff : L.sEval p (a • x + b • y) = a * L.sEval p x + b * L.sEval p y := by
        have ha' : a = 1 - b := by linarith
        rw [ha']; exact L.sEval_affine p b x y
      rw [haff]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    have hp_in : p ∈ polyOpen (allLinesFinset n) p := fun L hL =>
      AllLine.sEval_pos_self (eval_ne_zero_of_mem_openRegions hp hL)
    have hsub : polyOpen (allLinesFinset n) p ⊆ openRegions n := by
      intro q hq
      have hqU := mem_unitSquareOpen_of_polyOpen
        (by intro L hL; exact Finset.mem_union_left _ hL) hp.1 hq
      refine ⟨hqU, ?_⟩
      rw [mem_drawing_iff_exists_line hqU]
      rintro ⟨L, hLD, h0⟩
      have hpos := hq L (Finset.mem_union_right _ hLD)
      have := (AllLine.sEval_eq_zero_iff p L q).mpr h0
      linarith
    exact hconv.isPreconnected.subset_connectedComponentIn hp_in hsub

theorem closure_polyOpen_eq_polyClosed {S : Finset AllLine} {p : Point}
    (hp : ∀ L ∈ S, 0 < L.sEval p p) :
    closure (polyOpen S p) = polyClosed S p := by
  apply Set.Subset.antisymm
  · have hcl : IsClosed (polyClosed S p) := by
      have heq : polyClosed S p = ⋂ L ∈ S, {q | 0 ≤ L.sEval p q} := by
        ext q; simp [polyClosed]
      rw [heq]
      exact isClosed_biInter fun L _ => isClosed_le continuous_const (L.continuous_sEval p)
    exact hcl.closure_subset_iff.mpr fun q hq L hL => le_of_lt (hq L hL)
  · intro q hq
    rw [Metric.mem_closure_iff]
    intro ε hε
    set t : ℝ := min (1 / 2) (ε / (2 * (dist q p + 1)))
    have ht_pos : 0 < t := by
      apply lt_min (by norm_num)
      have : 0 < dist q p + 1 := by linarith [dist_nonneg (x := q) (y := p)]
      positivity
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set r : Point := (1 - t) • q + t • p
    refine ⟨r, ?_, ?_⟩
    · intro L hL
      rw [L.sEval_affine p t q p]
      have h1 : 0 ≤ (1 - t) * L.sEval p q := mul_nonneg (by linarith) (hq L hL)
      have h2 : 0 < t * L.sEval p p := mul_pos ht_pos (hp L hL)
      linarith
    · have hdist : dist q r = t * dist q p := by
        have hr_sub : q - r = t • (q - p) := by
          ext <;> simp [r] <;> ring
        rw [dist_eq_norm, hr_sub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), dist_eq_norm]
      rw [hdist]
      have ht_le : t ≤ ε / (2 * (dist q p + 1)) := min_le_right _ _
      have hd0 : 0 ≤ dist q p := dist_nonneg
      have h1 : t * dist q p ≤ (ε / (2 * (dist q p + 1))) * dist q p :=
        mul_le_mul_of_nonneg_right ht_le hd0
      have h2 : (ε / (2 * (dist q p + 1))) * dist q p < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith

theorem polyClosed_eq_essential {n : ℕ} {S : Finset AllLine} {p : Point}
    (hS_valid : ∀ L ∈ S, L.valid n)
    (hp : ∀ L ∈ S, 0 < L.sEval p p) :
    polyClosed S p = polyClosed (essentialOf S p) p := by
  apply Set.Subset.antisymm
  · intro q hq L hL
    exact hq L (mem_essentialOf.mp hL).1
  · intro q hq
    by_contra hnot
    simp only [polyClosed, Set.mem_ofPred_eq, not_forall, not_le] at hnot
    rcases hnot with ⟨L₀, hL₀S, hL₀_neg⟩
    have hL₀p : 0 < L₀.sEval p p := hp L₀ hL₀S
    set δ : ℝ := (-L₀.sEval p q) / (2 * (L₀.sEval p p - L₀.sEval p q))
    have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
    have hδ_lt1 : δ < 1 := by
      dsimp [δ]
      rw [div_lt_one (by linarith)]
      linarith
    set q' : Point := (1 - δ) • q + δ • p
    have hL₀_q' : L₀.sEval p q' < 0 := by
      rw [L₀.sEval_affine p δ q p]
      have hden : L₀.sEval p p - L₀.sEval p q ≠ 0 := by linarith
      have h1 : δ * (L₀.sEval p p - L₀.sEval p q) = (-L₀.sEval p q) / 2 := by
        dsimp [δ]; field_simp [hden]
      linarith
    have hess_q' : ∀ L ∈ essentialOf S p, 0 < L.sEval p q' := by
      intro L hL
      rw [L.sEval_affine p δ q p]
      have h1 : 0 ≤ (1 - δ) * L.sEval p q := mul_nonneg (by linarith) (hq L hL)
      have h2 : 0 < δ * L.sEval p p := mul_pos hδ_pos (hp L (mem_essentialOf.mp hL).1)
      linarith
    have hopen : IsOpen (polyOpen S p) := by
      have heq : polyOpen S p = ⋂ L ∈ S, {x | 0 < L.sEval p x} := by ext x; simp [polyOpen]
      rw [heq]
      exact isOpen_biInter_finset fun L _ => isOpen_lt continuous_const (L.continuous_sEval p)
    rcases Metric.isOpen_iff.mp hopen p hp with ⟨ρ, hρ_pos, hball⟩
    set r : ℝ := min (ρ / 4) (if p.1 = q'.1 then ρ / 4 else |p.1 - q'.1| / 2)
    have hr_pos : 0 < r := by
      apply lt_min (by positivity)
      split_ifs with heq
      · positivity
      · have : 0 < |p.1 - q'.1| := abs_pos.mpr (sub_ne_zero.mpr heq)
        positivity
    have hpx_ne : p.1 + r ≠ q'.1 := by
      intro heq
      have hr_le : r ≤ if p.1 = q'.1 then ρ / 4 else |p.1 - q'.1| / 2 := min_le_right _ _
      split_ifs at hr_le with hpq
      · linarith
      · have h1 : r = q'.1 - p.1 := by linarith
        have h2 : |p.1 - q'.1| = r := by rw [abs_sub_comm, ← h1, abs_of_pos hr_pos]
        linarith
    let isBadU (u : ℝ) : Prop :=
      ∃ L₁ ∈ S, ∃ L₂ ∈ S, L₁ ≠ L₂ ∧
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧
          L₁.eval ((1 - t) • (p.1 + r, p.2 + u) + t • q') = 0 ∧
          L₂.eval ((1 - t) • (p.1 + r, p.2 + u) + t • q') = 0
    have hbad_finite : {u : ℝ | isBadU u}.Finite := by
      have hsub : {u : ℝ | isBadU u} ⊆
          ⋃ P ∈ (S ×ˢ S).filter (fun P => P.1 ≠ P.2),
            {u : ℝ | ∃ t : ℝ, 0 < t ∧ t < 1 ∧
              P.1.eval ((1 - t) • (p.1 + r, p.2 + u) + t • q') = 0 ∧
              P.2.eval ((1 - t) • (p.1 + r, p.2 + u) + t • q') = 0} := by
        intro u ⟨L₁, h1, L₂, h2, hne, t, ht0, ht1, he1, he2⟩
        simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_product, Set.mem_ofPred_eq]
        exact ⟨(L₁, L₂), ⟨⟨h1, h2⟩, hne⟩, t, ht0, ht1, he1, he2⟩
      refine Set.Finite.subset ?_ hsub
      refine Set.Finite.biUnion (Finset.finite_toSet _) fun P hP => ?_
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hP
      refine Set.Subsingleton.finite ?_
      intro u₁ ⟨t₁, ht10, ht11, h11, h12⟩ u₂ ⟨t₂, ht20, ht21, h21, h22⟩
      have hpt := eq_of_eval_zero_two (hS_valid P.1 hP.1.1) (hS_valid P.2 hP.1.2) hP.2
        h11 h12 h21 h22
      have hx := congrArg Prod.fst hpt
      have hy := congrArg Prod.snd hpt
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
      have ht_eq : t₁ = t₂ := by
        have : (t₁ - t₂) * (q'.1 - (p.1 + r)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hpx_ne.symm))
      rw [ht_eq] at hy
      have h1t : 1 - t₂ ≠ 0 := by linarith
      have : (1 - t₂) * (u₁ - u₂) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1t)
    have hgood : ∃ u ∈ Set.Ioo (0 : ℝ) r, ¬ isBadU u := by
      have hinf : (Set.Ioo (0 : ℝ) r).Infinite := Set.Ioo_infinite hr_pos
      have hne : (Set.Ioo (0 : ℝ) r \ {u | isBadU u}).Nonempty :=
        (hinf.sdiff hbad_finite).nonempty
      rcases hne with ⟨u, huI, hubad⟩
      exact ⟨u, huI, hubad⟩
    rcases hgood with ⟨u, ⟨hu0, hur⟩, hu_good⟩
    set p' : Point := (p.1 + r, p.2 + u)
    have hp'_mem : p' ∈ polyOpen S p := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      have hr_le : r ≤ ρ / 4 := min_le_left _ _
      simp only [p', Real.dist_eq]
      rw [max_lt_iff]
      constructor
      · have : p.1 + r - p.1 = r := by ring
        rw [this, abs_of_pos hr_pos]; linarith
      · have : p.2 + u - p.2 = u := by ring
        rw [this, abs_of_pos hu0]; linarith
    set Bad := S.filter (fun L => L.sEval p q' < 0)
    have hBad_ne : Bad.Nonempty := ⟨L₀, Finset.mem_filter.mpr ⟨hL₀S, hL₀_q'⟩⟩
    let tCross (L : AllLine) : ℝ := L.sEval p p' / (L.sEval p p' - L.sEval p q')
    rcases Finset.exists_min_image Bad tCross hBad_ne with ⟨Lstar, hLstar_Bad, hLstar_min⟩
    have hLstar_S : Lstar ∈ S := (Finset.mem_filter.mp hLstar_Bad).1
    have hLstar_q' : Lstar.sEval p q' < 0 := (Finset.mem_filter.mp hLstar_Bad).2
    have hLstar_p' : 0 < Lstar.sEval p p' := hp'_mem Lstar hLstar_S
    set tstar : ℝ := tCross Lstar
    have htstar0 : 0 < tstar := div_pos hLstar_p' (by linarith)
    have htstar1 : tstar < 1 := by
      dsimp [tstar, tCross]
      rw [div_lt_one (by linarith)]; linarith
    set w : Point := (1 - tstar) • p' + tstar • q'
    have hLstar_w : Lstar.sEval p w = 0 := by
      rw [Lstar.sEval_affine p tstar p' q']
      have hden : Lstar.sEval p p' - Lstar.sEval p q' ≠ 0 := by linarith
      dsimp [tstar, tCross]
      field_simp [hden]
      ring
    have hother_pos : ∀ L ∈ S, L ≠ Lstar → 0 < L.sEval p w := by
      intro L hLS hne
      have hLp' : 0 < L.sEval p p' := hp'_mem L hLS
      have hge : 0 ≤ L.sEval p w := by
        rw [L.sEval_affine p tstar p' q']
        by_cases hLq' : L.sEval p q' < 0
        · have hLBad : L ∈ Bad := Finset.mem_filter.mpr ⟨hLS, hLq'⟩
          have htle : tstar ≤ tCross L := hLstar_min L hLBad
          have hden : 0 < L.sEval p p' - L.sEval p q' := by linarith
          have hmul : tstar * (L.sEval p p' - L.sEval p q') ≤ L.sEval p p' :=
            (le_div_iff₀ hden).mp htle
          linarith
        · push Not at hLq'
          nlinarith
      rcases eq_or_lt_of_le hge with h0 | hpos
      · exfalso
        exact hu_good ⟨L, hLS, Lstar, hLstar_S, hne, tstar, htstar0, htstar1,
          (L.sEval_eq_zero_iff p w).mp h0.symm, (Lstar.sEval_eq_zero_iff p w).mp hLstar_w⟩
      · exact hpos
    have hw_closed : w ∈ polyClosed S p := by
      intro L hLS
      by_cases h : L = Lstar
      · subst h; linarith
      · exact le_of_lt (hother_pos L hLS h)
    set τ : Point := (-Lstar.sB p, Lstar.sA p)
    have hτ_ne : τ ≠ 0 := by
      intro h0
      have hA : Lstar.sA p = 0 := by simpa [τ] using congrArg Prod.snd h0
      have hB : Lstar.sB p = 0 := by
        have := congrArg Prod.fst h0; simp [τ] at this; exact this
      have := Lstar.sNormal_sq_pos p
      rw [hA, hB] at this; norm_num at this
    have hLstar_shift : ∀ ε : ℝ, Lstar.sEval p (w + ε • τ) = 0 := by
      intro ε
      have h1 : Lstar.sEval p (w + ε • τ) = Lstar.sEval p w + ε * (Lstar.sA p * τ.1 + Lstar.sB p * τ.2) := by
        simp only [AllLine.sEval_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [h1, hLstar_w]; dsimp [τ]; ring
    have hopen_other : IsOpen {x : Point | ∀ L ∈ S.erase Lstar, 0 < L.sEval p x} := by
      have heq : {x : Point | ∀ L ∈ S.erase Lstar, 0 < L.sEval p x} =
          ⋂ L ∈ S.erase Lstar, {x | 0 < L.sEval p x} := by ext x; simp
      rw [heq]
      exact isOpen_biInter_finset fun L _ => isOpen_lt continuous_const (L.continuous_sEval p)
    have hw_other : w ∈ {x : Point | ∀ L ∈ S.erase Lstar, 0 < L.sEval p x} := by
      intro L hL
      exact hother_pos L (Finset.mem_of_mem_erase hL) (Finset.ne_of_mem_erase hL)
    rcases Metric.isOpen_iff.mp hopen_other w hw_other with ⟨η, hη_pos, hball_w⟩
    set ε : ℝ := η / (2 * (‖τ‖ + 1))
    have hε_pos : 0 < ε := by
      have : 0 < ‖τ‖ + 1 := by linarith [norm_nonneg τ]
      positivity
    set w₂ : Point := w + ε • τ
    have hw₂_ne : w ≠ w₂ := by
      intro heq
      have h0 : ε • τ = 0 := by
        have hsub : w₂ - w = 0 := by rw [← heq]; simp
        dsimp [w₂] at hsub
        simpa using hsub
      rcases smul_eq_zero.mp h0 with hε0 | hτ0
      · linarith
      · exact hτ_ne hτ0
    have hw₂_closed : w₂ ∈ polyClosed S p := by
      intro L hLS
      by_cases h : L = Lstar
      · subst h; rw [hLstar_shift ε]
      · apply le_of_lt
        have hw₂_ball : w₂ ∈ Metric.ball w η := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : w₂ - w = ε • τ := by simp [w₂]
          rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
          have : ε * ‖τ‖ < η := by
            dsimp [ε]
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg τ])]
            nlinarith [norm_nonneg τ]
          exact this
        exact hball_w hw₂_ball L (Finset.mem_erase.mpr ⟨h, hLS⟩)
    have hLstar_ess : Lstar ∈ essentialOf S p := by
      refine mem_essentialOf.mpr ⟨hLstar_S, w, hw_closed, w₂, hw₂_closed, hw₂_ne,
        (Lstar.sEval_eq_zero_iff p w).mp hLstar_w,
        (Lstar.sEval_eq_zero_iff p w₂).mp (hLstar_shift ε)⟩
    have hpos_q' := hess_q' Lstar hLstar_ess
    linarith

lemma exists_indep_active_at_extreme {n : ℕ} {S : Finset AllLine} {p v : Point}
    (hS_valid : ∀ L ∈ S, L.valid n)
    (hp : ∀ L ∈ S, 0 < L.sEval p p)
    (hv : v ∈ (polyClosed S p).extremePoints ℝ) :
    let E := essentialOf S p
    let Av := E.filter (fun L => L.eval v = 0)
    ∃ L₁ ∈ Av, ∃ L₂ ∈ Av, L₁.sA p * L₂.sB p - L₁.sB p * L₂.sA p ≠ 0 := by
  intro E Av
  have hv_mem : v ∈ polyClosed S p := hv.1
  by_contra hall
  push Not at hall
  have hex_u : ∃ u : Point, u ≠ 0 ∧ ∀ L ∈ Av, L.sA p * u.1 + L.sB p * u.2 = 0 := by
    by_cases hAv : Av.Nonempty
    · rcases hAv with ⟨L₀, hL₀⟩
      refine ⟨(-L₀.sB p, L₀.sA p), ?_, ?_⟩
      · intro h0
        have hA : L₀.sA p = 0 := by simpa using congrArg Prod.snd h0
        have hB : L₀.sB p = 0 := by have := congrArg Prod.fst h0; simp at this; exact this
        have := L₀.sNormal_sq_pos p; rw [hA, hB] at this; norm_num at this
      · intro L hL
        have hdet := hall L₀ hL₀ L hL
        dsimp only; linarith
    · refine ⟨(1, 0), by simp, ?_⟩
      intro L hL; exact absurd ⟨L, hL⟩ hAv
  rcases hex_u with ⟨u, hu_ne, hu_orth⟩
  have hopen : IsOpen {x : Point | ∀ L ∈ E \ Av, 0 < L.sEval p x} := by
    have heq : {x : Point | ∀ L ∈ E \ Av, 0 < L.sEval p x} =
        ⋂ L ∈ E \ Av, {x | 0 < L.sEval p x} := by ext x; simp
    rw [heq]
    exact isOpen_biInter_finset fun L _ => isOpen_lt continuous_const (L.continuous_sEval p)
  have hv_in : v ∈ {x : Point | ∀ L ∈ E \ Av, 0 < L.sEval p x} := by
    intro L hL
    have hLE : L ∈ E := (Finset.mem_sdiff.mp hL).1
    have hLnot : L ∉ Av := (Finset.mem_sdiff.mp hL).2
    have hLS : L ∈ S := (mem_essentialOf.mp hLE).1
    have hge : 0 ≤ L.sEval p v := hv_mem L hLS
    have hne : L.eval v ≠ 0 := by
      intro h0; exact hLnot (Finset.mem_filter.mpr ⟨hLE, h0⟩)
    exact lt_of_le_of_ne hge (Ne.symm (mt (L.sEval_eq_zero_iff p v).mp hne))
  rcases Metric.isOpen_iff.mp hopen v hv_in with ⟨η, hη_pos, hball⟩
  set ε : ℝ := η / (2 * (‖u‖ + 1))
  have hε_pos : 0 < ε := by
    have : 0 < ‖u‖ + 1 := by linarith [norm_nonneg u]
    positivity
  have hmem_pm : ∀ s ∈ ({-1, 1} : Set ℝ), v + (s * ε) • u ∈ polyClosed S p := by
    intro s hs
    rw [polyClosed_eq_essential hS_valid hp]
    intro L hLE
    by_cases hAvL : L ∈ Av
    · have h0 : L.sEval p v = 0 := (L.sEval_eq_zero_iff p v).mpr (Finset.mem_filter.mp hAvL).2
      have heq : L.sEval p (v + (s * ε) • u) = L.sEval p v + (s * ε) * (L.sA p * u.1 + L.sB p * u.2) := by
        simp only [AllLine.sEval_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [heq, h0, hu_orth L hAvL]; norm_num
    · apply le_of_lt
      have hball_pt : v + (s * ε) • u ∈ Metric.ball v η := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : v + (s * ε) • u - v = (s * ε) • u := by simp
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
        have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        rw [hs1, one_mul]
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg u])]
        nlinarith [norm_nonneg u]
      exact hball hball_pt L (Finset.mem_sdiff.mpr ⟨hLE, hAvL⟩)
  have hplus : v + ε • u ∈ polyClosed S p := by
    simpa using hmem_pm 1 (by simp)
  have hminus : v + (-ε) • u ∈ polyClosed S p := by
    simpa using hmem_pm (-1) (by simp)
  have hv_open : v ∈ openSegment ℝ (v + (-ε) • u) (v + ε • u) := by
    rw [openSegment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    ext <;> simp <;> ring
  have heq := hv.2 hminus hplus hv_open
  have h0 : (-ε) • u = 0 := by
    have : v + (-ε) • u - v = 0 := by rw [heq]; simp
    simpa using this
  rcases smul_eq_zero.mp h0 with hε0 | hu0
  · linarith
  · exact hu_ne hu0

theorem encard_extremePoints_le_essential {n : ℕ} {S : Finset AllLine} {p : Point}
    (hS_valid : ∀ L ∈ S, L.valid n)
    (hp : ∀ L ∈ S, 0 < L.sEval p p) :
    ((polyClosed S p).extremePoints ℝ).encard ≤ (essentialOf S p).card := by
  set E := essentialOf S p
  have hmap : ∀ v ∈ (polyClosed S p).extremePoints ℝ,
      ∃ L ∈ E, L.eval v = 0 ∧
        ∀ q ∈ polyClosed S p, L.eval q = 0 →
          (-L.sB p) * (q.1 - v.1) + (L.sA p) * (q.2 - v.2) ≥ 0 := by
    intro v hv
    set Av := E.filter (fun L => L.eval v = 0)
    rcases exists_indep_active_at_extreme hS_valid hp hv with ⟨L₁, hL₁, L₂, hL₂, hdet12⟩
    have hAv_ne : Av.Nonempty := ⟨L₁, hL₁⟩
    let w : Point := (p.1 - v.1, p.2 - v.2)
    have hdot_pos : ∀ L ∈ Av, 0 < L.sA p * w.1 + L.sB p * w.2 := by
      intro L hL
      have hLS : L ∈ S := (mem_essentialOf.mp (Finset.mem_filter.mp hL).1).1
      have h0 : L.sEval p v = 0 := (L.sEval_eq_zero_iff p v).mpr (Finset.mem_filter.mp hL).2
      have hdiff : L.sA p * w.1 + L.sB p * w.2 = L.sEval p p - L.sEval p v := by
        simp [AllLine.sEval_eq, w]; ring
      rw [hdiff, h0, sub_zero]
      exact hp L hLS
    have hw_sq_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
      have h1 := hdot_pos L₁ hL₁
      by_contra hle
      push Not at hle
      have hw1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      have hw2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      rw [hw1, hw2] at h1; linarith
    let score (L : AllLine) : ℝ :=
      (L.sA p * w.2 - L.sB p * w.1) / (L.sA p * w.1 + L.sB p * w.2)
    rcases Finset.exists_max_image Av score hAv_ne with ⟨Lstar, hLstar_Av, hLstar_max⟩
    have hdet_nonneg : ∀ L ∈ Av, 0 ≤ Lstar.sA p * L.sB p - Lstar.sB p * L.sA p := by
      intro L hL
      have hsc : score L ≤ score Lstar := hLstar_max L hL
      have hα1 : 0 < Lstar.sA p * w.1 + Lstar.sB p * w.2 := hdot_pos Lstar hLstar_Av
      have hα2 : 0 < L.sA p * w.1 + L.sB p * w.2 := hdot_pos L hL
      have hcross : (L.sA p * w.2 - L.sB p * w.1) * (Lstar.sA p * w.1 + Lstar.sB p * w.2) ≤
          (Lstar.sA p * w.2 - Lstar.sB p * w.1) * (L.sA p * w.1 + L.sB p * w.2) := by
        exact (div_le_div_iff₀ hα2 hα1).mp hsc
      have hident : (Lstar.sA p * L.sB p - Lstar.sB p * L.sA p) * (w.1 ^ 2 + w.2 ^ 2) =
          (Lstar.sA p * w.2 - Lstar.sB p * w.1) * (L.sA p * w.1 + L.sB p * w.2) -
          (L.sA p * w.2 - L.sB p * w.1) * (Lstar.sA p * w.1 + Lstar.sB p * w.2) := by ring
      nlinarith
    have hex_pos : ∃ L' ∈ Av, 0 < Lstar.sA p * L'.sB p - Lstar.sB p * L'.sA p := by
      by_cases h1 : Lstar.sA p * L₁.sB p - Lstar.sB p * L₁.sA p ≠ 0
      · exact ⟨L₁, hL₁, lt_of_le_of_ne (hdet_nonneg L₁ hL₁) h1.symm⟩
      · push Not at h1
        have h2 : Lstar.sA p * L₂.sB p - Lstar.sB p * L₂.sA p ≠ 0 := by
          intro h2'
          apply hdet12
          have hsq := Lstar.sNormal_sq_pos p
          have hident : (Lstar.sA p ^ 2 + Lstar.sB p ^ 2) * (L₁.sA p * L₂.sB p - L₁.sB p * L₂.sA p) =
              (Lstar.sA p * L₁.sA p + Lstar.sB p * L₁.sB p) * (Lstar.sA p * L₂.sB p - Lstar.sB p * L₂.sA p) -
              (Lstar.sA p * L₂.sA p + Lstar.sB p * L₂.sB p) * (Lstar.sA p * L₁.sB p - Lstar.sB p * L₁.sA p) := by ring
          rw [h1, h2'] at hident
          nlinarith
        exact ⟨L₂, hL₂, lt_of_le_of_ne (hdet_nonneg L₂ hL₂) h2.symm⟩
    rcases hex_pos with ⟨L', hL'_Av, hdet_pos⟩
    refine ⟨Lstar, (Finset.mem_filter.mp hLstar_Av).1, (Finset.mem_filter.mp hLstar_Av).2, ?_⟩
    intro q hq hLq
    have hLstar_diff : Lstar.sA p * (q.1 - v.1) + Lstar.sB p * (q.2 - v.2) = 0 := by
      have h1 : Lstar.sEval p q = 0 := (Lstar.sEval_eq_zero_iff p q).mpr hLq
      have h2 : Lstar.sEval p v = 0 := (Lstar.sEval_eq_zero_iff p v).mpr (Finset.mem_filter.mp hLstar_Av).2
      simp only [AllLine.sEval_eq] at h1 h2; linarith
    have hL'_diff : 0 ≤ L'.sA p * (q.1 - v.1) + L'.sB p * (q.2 - v.2) := by
      have h1 : 0 ≤ L'.sEval p q := hq L' (mem_essentialOf.mp (Finset.mem_filter.mp hL'_Av).1).1
      have h2 : L'.sEval p v = 0 := (L'.sEval_eq_zero_iff p v).mpr (Finset.mem_filter.mp hL'_Av).2
      simp only [AllLine.sEval_eq] at h1 h2; linarith
    have hident : (Lstar.sA p ^ 2 + Lstar.sB p ^ 2) * (L'.sA p * (q.1 - v.1) + L'.sB p * (q.2 - v.2)) =
        (Lstar.sA p * L'.sA p + Lstar.sB p * L'.sB p) * (Lstar.sA p * (q.1 - v.1) + Lstar.sB p * (q.2 - v.2)) +
        (Lstar.sA p * L'.sB p - Lstar.sB p * L'.sA p) * ((-Lstar.sB p) * (q.1 - v.1) + Lstar.sA p * (q.2 - v.2)) := by
      ring
    have hsq := Lstar.sNormal_sq_pos p
    rw [hLstar_diff] at hident
    nlinarith
  classical
  let f : Point → AllLine := fun v =>
    if hv : v ∈ (polyClosed S p).extremePoints ℝ then (hmap v hv).choose else .x0
  have hf_mem : Set.MapsTo f ((polyClosed S p).extremePoints ℝ) (E : Set AllLine) := by
    intro v hv
    simp only [f, dif_pos hv, Finset.mem_coe]
    exact (hmap v hv).choose_spec.1
  have hf_inj : Set.InjOn f ((polyClosed S p).extremePoints ℝ) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hspec1 := (hmap v₁ hv₁).choose_spec
    have hspec2 := (hmap v₂ hv₂).choose_spec
    set L := f v₁
    have hL1 : L = (hmap v₁ hv₁).choose := by simp [L, f, dif_pos hv₁]
    have hL2 : L = (hmap v₂ hv₂).choose := by rw [heq]; simp [f, dif_pos hv₂]
    rw [← hL1] at hspec1
    rw [← hL2] at hspec2
    have h1 : 0 ≤ (-L.sB p) * (v₂.1 - v₁.1) + L.sA p * (v₂.2 - v₁.2) :=
      hspec1.2.2 v₂ hv₂.1 hspec2.2.1
    have h2 : 0 ≤ (-L.sB p) * (v₁.1 - v₂.1) + L.sA p * (v₁.2 - v₂.2) :=
      hspec2.2.2 v₁ hv₁.1 hspec1.2.1
    have hτ : (-L.sB p) * (v₁.1 - v₂.1) + L.sA p * (v₁.2 - v₂.2) = 0 := by linarith
    have hn : L.sA p * (v₁.1 - v₂.1) + L.sB p * (v₁.2 - v₂.2) = 0 := by
      have e1 : L.sEval p v₁ = 0 := (L.sEval_eq_zero_iff p v₁).mpr hspec1.2.1
      have e2 : L.sEval p v₂ = 0 := (L.sEval_eq_zero_iff p v₂).mpr hspec2.2.1
      simp only [AllLine.sEval_eq] at e1 e2; linarith
    have hsq := L.sNormal_sq_pos p
    have hx : (L.sA p ^ 2 + L.sB p ^ 2) * (v₁.1 - v₂.1) = 0 := by
      linear_combination L.sA p * hn - L.sB p * hτ
    have hy : (L.sA p ^ 2 + L.sB p ^ 2) * (v₁.2 - v₂.2) = 0 := by
      linear_combination L.sB p * hn + L.sA p * hτ
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (ne_of_gt hsq)))
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (ne_of_gt hsq)))
  calc ((polyClosed S p).extremePoints ℝ).encard
      ≤ (E : Set AllLine).encard := Set.encard_le_encard_of_injOn hf_mem hf_inj
    _ = E.card := Set.encard_coe_eq_coe_finsetCard E

end

end OEIS_A337641_Geom


namespace OEIS_A337641_Diamond

noncomputable section

theorem coverage_small_F3_and_F4
    (n P Z j : ℤ) (hn : 1 ≤ n)
    (hP1 : 1 ≤ P) (hP2 : P ≤ n)
    (hZ1 : 1 ≤ Z) (hZ2 : Z ≤ n)
    (hcop : Int.gcd P Z = 1)
    (hj1 : 1 ≤ j) (hj2 : j ≤ P + Z - 1) :
    (∃ a b : ℤ, -n ≤ a ∧ a ≤ 0 ∧ 1 ≤ b ∧ b ≤ n + 1 ∧ Z * a + P * b = j) ∧
    (∃ a b : ℤ, -n ≤ a ∧ a ≤ 0 ∧ 1 ≤ b ∧ b ≤ n + 1 ∧ Z * b + P * a = j) := by
  have hF3 : ∀ (P' Z' : ℤ), 1 ≤ P' → P' ≤ n → 1 ≤ Z' → Z' ≤ n → Int.gcd P' Z' = 1 →
      1 ≤ j → j ≤ P' + Z' - 1 →
      ∃ a b : ℤ, -n ≤ a ∧ a ≤ 0 ∧ 1 ≤ b ∧ b ≤ n + 1 ∧ Z' * a + P' * b = j := by
    intro P' Z' hP'1 hP'2 hZ'1 hZ'2 hcop' hj1' hj2'
    have hbez : (1 : ℤ) = P' * Int.gcdA P' Z' + Z' * Int.gcdB P' Z' := by
      have h := Int.gcd_eq_gcd_ab P' Z'; rw [hcop'] at h; simpa using h
    set b0 : ℤ := j * Int.gcdA P' Z'
    set r : ℤ := (b0 - 1) % Z'
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrZ : r < Z' := Int.emod_lt_of_pos _ (by omega)
    set b : ℤ := r + 1
    have hb1 : 1 ≤ b := by omega
    have hbZ : b ≤ Z' := by omega
    have hcong : Z' ∣ (j - P' * b) := by
      have h1 : Z' ∣ (b0 - b) := by
        have hdiv := Int.emod_add_mul_ediv (b0 - 1) Z'
        refine ⟨(b0 - 1) / Z', ?_⟩
        change b0 - (r + 1) = Z' * ((b0 - 1) / Z'); omega
      have h2 : j - P' * b0 = Z' * (j * Int.gcdB P' Z') := by
        have hmul := congrArg (fun x => j * x) hbez; linarith
      rcases h1 with ⟨k, hk⟩
      exact ⟨j * Int.gcdB P' Z' + P' * k, by nlinarith⟩
    rcases hcong with ⟨a, ha_eq⟩
    have hinc : Z' * a + P' * b = j := by linarith
    have ha0 : a ≤ 0 := by nlinarith
    have han : -n ≤ a := by nlinarith
    exact ⟨a, b, han, ha0, hb1, by omega, hinc⟩
  refine ⟨hF3 P Z hP1 hP2 hZ1 hZ2 hcop hj1 hj2, ?_⟩
  have hcop' : Int.gcd Z P = 1 := by rw [Int.gcd_comm]; exact hcop
  rcases hF3 Z P hZ1 hZ2 hP1 hP2 hcop' hj1 (by omega) with ⟨a, b, h1, h2, h3, h4, h5⟩
  exact ⟨a, b, h1, h2, h3, h4, by linarith⟩

theorem complete_coverage_F3_or_F4
    (n P Z j : ℤ) (hn : 1 ≤ n)
    (hP1 : 1 ≤ P) (hP2 : P ≤ 2 * n + 1)
    (hZ1 : 1 ≤ Z) (hZ2 : Z ≤ 2 * n + 1)
    (hcop : Int.gcd P Z = 1)
    (hj1 : 1 ≤ j) (hj2 : j ≤ P + Z - 1) :
    (∃ a b : ℤ, -n ≤ a ∧ a ≤ 0 ∧ 1 ≤ b ∧ b ≤ n + 1 ∧ Z * a + P * b = j) ∨
    (∃ a b : ℤ, -n ≤ a ∧ a ≤ 0 ∧ 1 ≤ b ∧ b ≤ n + 1 ∧ Z * b + P * a = j) := by
  have hbez : (1 : ℤ) = P * Int.gcdA P Z + Z * Int.gcdB P Z := by
    have h := Int.gcd_eq_gcd_ab P Z; rw [hcop] at h; simpa using h
  set b0 : ℤ := j * Int.gcdA P Z
  set r : ℤ := (b0 - 1) % Z
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrZ : r < Z := Int.emod_lt_of_pos _ (by omega)
  set b : ℤ := r + 1
  have hb1 : 1 ≤ b := by omega
  have hbZ : b ≤ Z := by omega
  have hcong : Z ∣ (j - P * b) := by
    have h1 : Z ∣ (b0 - b) := by
      have hdiv := Int.emod_add_mul_ediv (b0 - 1) Z
      refine ⟨(b0 - 1) / Z, ?_⟩
      change b0 - (r + 1) = Z * ((b0 - 1) / Z); omega
    have h2 : j - P * b0 = Z * (j * Int.gcdB P Z) := by
      have hmul := congrArg (fun x => j * x) hbez; linarith
    rcases h1 with ⟨k, hk⟩
    exact ⟨j * Int.gcdB P Z + P * k, by nlinarith⟩
  rcases hcong with ⟨a, ha_eq⟩
  have hinc : Z * a + P * b = j := by linarith
  have ha0 : a ≤ 0 := by nlinarith
  set a₄ : ℤ := b - Z
  set b₄ : ℤ := P + a
  have ha₄0 : a₄ ≤ 0 := by omega
  have hb₄1 : 1 ≤ b₄ := by nlinarith
  have hinc₄ : Z * b₄ + P * a₄ = j := by dsimp [a₄, b₄]; linarith
  by_cases hF3 : -n ≤ a ∧ b ≤ n + 1
  · exact Or.inl ⟨a, b, hF3.1, ha0, hb1, hF3.2, hinc⟩
  · by_cases hF4 : -n ≤ a₄ ∧ b₄ ≤ n + 1
    · exact Or.inr ⟨a₄, b₄, hF4.1, ha₄0, hb₄1, hF4.2, hinc₄⟩
    · exfalso
      have hF3' : a ≤ -n - 1 ∨ n + 2 ≤ b := by omega
      have hF4' : b ≤ Z - n - 1 ∨ n + 2 - P ≤ a := by dsimp [a₄, b₄] at hF4; omega
      rcases hF3' with ha_bad | hb_bad <;> rcases hF4' with hb4_bad | ha4_bad
      · have h1 : 1 ≤ P * (Z - n - 1) + Z * (-n - 1) := by nlinarith
        nlinarith
      · omega
      · omega
      · have h1 : P * (n + 2) + Z * (n + 2 - P) ≤ P + Z - 1 := by nlinarith
        nlinarith

private lemma sublemma_3_2_case1
    (n a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℤ) (_hn : 1 ≤ n)
    (_ha₁ : -n ≤ a₁) (_ha₁0 : a₁ ≤ 0) (_hb₁ : 1 ≤ b₁) (hb₁n : b₁ ≤ n + 1)
    (ha₂ : -n ≤ a₂) (ha₂0 : a₂ ≤ 0) (_hb₂ : 1 ≤ b₂) (hb₂n : b₂ ≤ n + 1)
    (_ha₃ : -n ≤ a₃) (_ha₃0 : a₃ ≤ 0) (_hb₃ : 1 ≤ b₃) (hb₃n : b₃ ≤ n + 1)
    (ha₄ : -n ≤ a₄) (ha₄0 : a₄ ≤ 0) (hb₄ : 1 ≤ b₄) (_hb₄n : b₄ ≤ n + 1)
    (hXB_or_ZB : n + 1 ≤ b₄ - a₂ ∨ n + 1 ≤ b₂ - a₄)
    (hXT_or_ZT : n + 1 ≤ b₃ - a₁ ∨ n + 1 ≤ b₁ - a₃)
    (hyB_pos : 0 < b₂ * b₄ - a₂ * a₄)
    (hx_lt : (b₄ - a₂) * (b₁ - a₃) < (b₃ - a₁) * (b₂ - a₄))
    (ha12 : a₂ ≤ a₁) (_hb12 : b₂ ≤ b₁)
    (hG4 : 1 ≤ b₁ - (b₂ - a₄) ∨ n + 2 ≤ a₁ + (b₄ - a₂))
    (hH4 : b₂ - (b₁ - a₃) ≤ -n - 1 ∨ a₂ + (b₃ - a₁) ≤ 0) : False := by
  have hXB_pos : 0 < b₄ - a₂ := by omega
  have hZB_pos : 0 < b₂ - a₄ := by omega
  have hXT_pos : 0 < b₃ - a₁ := by omega
  have hZT_pos : 0 < b₁ - a₃ := by omega
  rcases hG4 with g | g <;> rcases hH4 with h | h
  · have hZB_le : b₂ - a₄ ≤ n := by omega
    have hXB_ge : n + 1 ≤ b₄ - a₂ := by omega
    have h1 : (b₃ - a₁) * (b₂ - a₄) ≤ (n + 1 - a₂) * (b₂ - a₄) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (n + 1) * (b₂ - a₄) < (n + 1) * (b₄ - a₂) :=
      mul_lt_mul_of_pos_left (by omega) (by omega)
    have h3 : (-a₂) * (b₂ - a₄) < b₂ * (b₄ - a₂) := by
      have : b₂ * (b₄ - a₂) - (-a₂) * (b₂ - a₄) = b₂ * b₄ - a₂ * a₄ := by ring
      linarith
    have h4 : (n + 1 + b₂) * (b₄ - a₂) ≤ (b₁ - a₃) * (b₄ - a₂) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    linarith
  · have hZB_le : b₂ - a₄ ≤ n := by omega
    have hXB_ge : n + 1 ≤ b₄ - a₂ := by omega
    have hXT_le : b₃ - a₁ ≤ n := by omega
    have hZT_ge : n + 1 ≤ b₁ - a₃ := by omega
    have h1 : (b₃ - a₁) * (b₂ - a₄) ≤ n * (b₂ - a₄) :=
      mul_le_mul_of_nonneg_right hXT_le (by omega)
    have h2 : n * (b₂ - a₄) ≤ n * n :=
      mul_le_mul_of_nonneg_left hZB_le (by omega)
    have h3 : (n + 1) * (n + 1) ≤ (b₄ - a₂) * (b₁ - a₃) :=
      mul_le_mul hXB_ge hZT_ge (by omega) (by omega)
    have h4 : n * n < (n + 1) * (n + 1) := by nlinarith
    linarith
  · have h1 : b₃ - a₁ < b₄ - a₂ := by omega
    have h2 : b₂ - a₄ < b₁ - a₃ := by omega
    have h3 : (b₃ - a₁) * (b₂ - a₄) < (b₄ - a₂) * (b₂ - a₄) :=
      mul_lt_mul_of_pos_right h1 hZB_pos
    have h4 : (b₄ - a₂) * (b₂ - a₄) < (b₄ - a₂) * (b₁ - a₃) :=
      mul_lt_mul_of_pos_left h2 hXB_pos
    linarith
  · have hXT_le : b₃ - a₁ ≤ -a₂ := by omega
    have hZT_ge : n + 1 ≤ b₁ - a₃ := by omega
    have h1 : (b₃ - a₁) * (b₂ - a₄) ≤ (-a₂) * (b₂ - a₄) :=
      mul_le_mul_of_nonneg_right hXT_le (by omega)
    have h2 : (-a₂) * (b₂ - a₄) < b₂ * (b₄ - a₂) := by
      have : b₂ * (b₄ - a₂) - (-a₂) * (b₂ - a₄) = b₂ * b₄ - a₂ * a₄ := by ring
      linarith
    have h3 : b₂ * (b₄ - a₂) ≤ (b₁ - a₃) * (b₄ - a₂) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    linarith

private lemma sublemma_3_2_case2
    (n a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℤ) (_hn : 1 ≤ n)
    (_ha₁ : -n ≤ a₁) (_ha₁0 : a₁ ≤ 0) (_hb₁ : 1 ≤ b₁) (_hb₁n : b₁ ≤ n + 1)
    (ha₂ : -n ≤ a₂) (ha₂0 : a₂ ≤ 0) (_hb₂ : 1 ≤ b₂) (hb₂n : b₂ ≤ n + 1)
    (_ha₃ : -n ≤ a₃) (ha₃0 : a₃ ≤ 0) (_hb₃ : 1 ≤ b₃) (_hb₃n : b₃ ≤ n + 1)
    (_ha₄ : -n ≤ a₄) (ha₄0 : a₄ ≤ 0) (hb₄ : 1 ≤ b₄) (_hb₄n : b₄ ≤ n + 1)
    (hXT_or_ZT : n + 1 ≤ b₃ - a₁ ∨ n + 1 ≤ b₁ - a₃)
    (hyB_pos : 0 < b₂ * b₄ - a₂ * a₄)
    (hyT_lt1 : b₁ * b₃ - a₁ * a₃ < (b₃ - a₁) + (b₁ - a₃))
    (hx_lt : (b₄ - a₂) * (b₁ - a₃) < (b₃ - a₁) * (b₂ - a₄))
    (hL3_xT : 0 < (b₁ - a₃) * (a₁ - a₂) + (b₃ - a₁) * (b₁ - b₂))
    (hH4 : 1 ≤ b₂ - (b₁ - a₃) ∨ a₂ + (b₃ - a₁) ≤ 0) : False := by
  have hXB_pos : 0 < b₄ - a₂ := by omega
  have hZB_pos : 0 < b₂ - a₄ := by omega
  have hXT_pos : 0 < b₃ - a₁ := by omega
  have hZT_pos : 0 < b₁ - a₃ := by omega
  rcases hH4 with h2 | h3
  · have hZT_le : b₁ - a₃ ≤ n := by omega
    have hXT_ge : n + 1 ≤ b₃ - a₁ := by omega
    have h_diff_a : a₁ - a₂ ≤ b₃ - 1 := by omega
    have h_diff_b : 1 - a₃ ≤ b₂ - b₁ := by omega
    have h1 : (1 - a₃) * (b₃ - a₁) ≤ (b₂ - b₁) * (b₃ - a₁) :=
      mul_le_mul_of_nonneg_right h_diff_b (by omega)
    have h2' : (b₂ - b₁) * (b₃ - a₁) < (a₁ - a₂) * (b₁ - a₃) := by linarith
    have h3' : (a₁ - a₂) * (b₁ - a₃) ≤ (b₃ - 1) * (b₁ - a₃) :=
      mul_le_mul_of_nonneg_right h_diff_a (by omega)
    have h4 : (1 - a₃) * (b₃ - a₁) < (b₃ - 1) * (b₁ - a₃) := by linarith
    have hident : (b₃ - 1) * (b₁ - a₃) - (1 - a₃) * (b₃ - a₁) =
        (b₁ * b₃ - a₁ * a₃) - ((b₃ - a₁) + (b₁ - a₃)) := by ring
    linarith
  · have hXT_le : b₃ - a₁ ≤ -a₂ := by omega
    have hZT_ge : n + 1 ≤ b₁ - a₃ := by omega
    have h1 : (b₃ - a₁) * (b₂ - a₄) ≤ (-a₂) * (b₂ - a₄) :=
      mul_le_mul_of_nonneg_right hXT_le (by omega)
    have h2 : (-a₂) * (b₂ - a₄) < b₂ * (b₄ - a₂) := by
      have : b₂ * (b₄ - a₂) - (-a₂) * (b₂ - a₄) = b₂ * b₄ - a₂ * a₄ := by ring
      linarith
    have h3' : b₂ * (b₄ - a₂) ≤ (b₁ - a₃) * (b₄ - a₂) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    linarith

private lemma sublemma_3_2_case3
    (n a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℤ) (hn : 1 ≤ n)
    (ha₁ : -n ≤ a₁) (ha₁0 : a₁ ≤ 0) (hb₁ : 1 ≤ b₁) (hb₁n : b₁ ≤ n + 1)
    (ha₂ : -n ≤ a₂) (ha₂0 : a₂ ≤ 0) (hb₂ : 1 ≤ b₂) (hb₂n : b₂ ≤ n + 1)
    (ha₃ : -n ≤ a₃) (ha₃0 : a₃ ≤ 0) (hb₃ : 1 ≤ b₃) (hb₃n : b₃ ≤ n + 1)
    (ha₄ : -n ≤ a₄) (ha₄0 : a₄ ≤ 0) (hb₄ : 1 ≤ b₄) (hb₄n : b₄ ≤ n + 1)
    (hXB_or_ZB : n + 1 ≤ b₄ - a₂ ∨ n + 1 ≤ b₂ - a₄)
    (hyB_pos : 0 < b₂ * b₄ - a₂ * a₄)
    (hyT_lt1 : b₁ * b₃ - a₁ * a₃ < (b₃ - a₁) + (b₁ - a₃))
    (hx_lt : (b₄ - a₂) * (b₁ - a₃) < (b₃ - a₁) * (b₂ - a₄))
    (hL3_xB : 0 < (b₂ - a₄) * (a₁ - a₂) + (b₄ - a₂) * (b₁ - b₂))
    (hG4 : 1 ≤ b₁ - (b₂ - a₄) ∨ a₁ + (b₄ - a₂) ≤ 0) : False := by
  exact sublemma_3_2_case2 n (1 - b₂) (1 - a₂) (1 - b₁) (1 - a₁)
    (1 - b₄) (1 - a₄) (1 - b₃) (1 - a₃) hn
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by rcases hXB_or_ZB with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
    (by have : (1 - a₁) * (1 - a₃) - (1 - b₁) * (1 - b₃) =
          (b₃ - a₁) + (b₁ - a₃) - (b₁ * b₃ - a₁ * a₃) := by ring
        linarith)
    (by have : (1 - a₂) * (1 - a₄) - (1 - b₂) * (1 - b₄) -
          ((1 - a₄ - (1 - b₂)) + (1 - a₂ - (1 - b₄))) = -(b₂ * b₄ - a₂ * a₄) := by ring
        linarith)
    (by have : (1 - a₃ - (1 - b₁)) * (1 - a₂ - (1 - b₄)) -
          (1 - a₄ - (1 - b₂)) * (1 - a₁ - (1 - b₃)) =
          (b₄ - a₂) * (b₁ - a₃) - (b₃ - a₁) * (b₂ - a₄) := by ring
        linarith)
    (by have : (1 - a₂ - (1 - b₄)) * (1 - b₂ - (1 - b₁)) +
          (1 - a₄ - (1 - b₂)) * (1 - a₂ - (1 - a₁)) =
          (b₂ - a₄) * (a₁ - a₂) + (b₄ - a₂) * (b₁ - b₂) := by ring
        linarith)
    (by rcases hG4 with g | g; exact Or.inr (by omega); exact Or.inl (by omega))

theorem sublemma_3_2_G4_or_H4_valid
    (n a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℤ) (hn : 1 ≤ n)
    (ha₁ : -n ≤ a₁) (ha₁0 : a₁ ≤ 0) (hb₁ : 1 ≤ b₁) (hb₁n : b₁ ≤ n + 1)
    (ha₂ : -n ≤ a₂) (ha₂0 : a₂ ≤ 0) (hb₂ : 1 ≤ b₂) (hb₂n : b₂ ≤ n + 1)
    (ha₃ : -n ≤ a₃) (ha₃0 : a₃ ≤ 0) (hb₃ : 1 ≤ b₃) (hb₃n : b₃ ≤ n + 1)
    (ha₄ : -n ≤ a₄) (ha₄0 : a₄ ≤ 0) (hb₄ : 1 ≤ b₄) (hb₄n : b₄ ≤ n + 1)
    (hXB_or_ZB : n + 1 ≤ b₄ - a₂ ∨ n + 1 ≤ b₂ - a₄)
    (hXT_or_ZT : n + 1 ≤ b₃ - a₁ ∨ n + 1 ≤ b₁ - a₃)
    (hyB_pos : 0 < b₂ * b₄ - a₂ * a₄)
    (hyT_lt1 : b₁ * b₃ - a₁ * a₃ < (b₃ - a₁) + (b₁ - a₃))
    (hx_lt : (b₄ - a₂) * (b₁ - a₃) < (b₃ - a₁) * (b₂ - a₄))
    (hL3_gt_R3_at_xB : 0 < (b₂ - a₄) * (a₁ - a₂) + (b₄ - a₂) * (b₁ - b₂))
    (hL3_gt_R3_at_xT : 0 < (b₁ - a₃) * (a₁ - a₂) + (b₃ - a₁) * (b₁ - b₂)) :
    (-n ≤ b₁ - (b₂ - a₄) ∧ b₁ - (b₂ - a₄) ≤ 0 ∧
      1 ≤ a₁ + (b₄ - a₂) ∧ a₁ + (b₄ - a₂) ≤ n + 1) ∨
    (-n ≤ b₂ - (b₁ - a₃) ∧ b₂ - (b₁ - a₃) ≤ 0 ∧
      1 ≤ a₂ + (b₃ - a₁) ∧ a₂ + (b₃ - a₁) ≤ n + 1) := by
  by_contra h
  have hG4_bad : b₁ - (b₂ - a₄) ≤ -n - 1 ∨ 1 ≤ b₁ - (b₂ - a₄) ∨
      a₁ + (b₄ - a₂) ≤ 0 ∨ n + 2 ≤ a₁ + (b₄ - a₂) := by omega
  have hH4_bad : b₂ - (b₁ - a₃) ≤ -n - 1 ∨ 1 ≤ b₂ - (b₁ - a₃) ∨
      a₂ + (b₃ - a₁) ≤ 0 ∨ n + 2 ≤ a₂ + (b₃ - a₁) := by omega
  by_cases ha12 : a₂ ≤ a₁
  · by_cases hb12 : b₂ ≤ b₁
    · have hG4' : 1 ≤ b₁ - (b₂ - a₄) ∨ n + 2 ≤ a₁ + (b₄ - a₂) := by omega
      have hH4' : b₂ - (b₁ - a₃) ≤ -n - 1 ∨ a₂ + (b₃ - a₁) ≤ 0 := by omega
      exact sublemma_3_2_case1 n a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ hn
        ha₁ ha₁0 hb₁ hb₁n ha₂ ha₂0 hb₂ hb₂n ha₃ ha₃0 hb₃ hb₃n ha₄ ha₄0 hb₄ hb₄n
        hXB_or_ZB hXT_or_ZT hyB_pos hx_lt ha12 hb12 hG4' hH4'
    · have hH4' : 1 ≤ b₂ - (b₁ - a₃) ∨ a₂ + (b₃ - a₁) ≤ 0 := by omega
      exact sublemma_3_2_case2 n a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ hn
        ha₁ ha₁0 hb₁ hb₁n ha₂ ha₂0 hb₂ hb₂n ha₃ ha₃0 hb₃ hb₃n ha₄ ha₄0 hb₄ hb₄n
        hXT_or_ZT hyB_pos hyT_lt1 hx_lt hL3_gt_R3_at_xT hH4'
  · have hb12' : b₂ < b₁ := by
      by_contra hle
      have hXB_pos : 0 < b₄ - a₂ := by omega
      have hZB_pos : 0 < b₂ - a₄ := by omega
      have h1 : (b₂ - a₄) * (a₁ - a₂) < 0 := mul_neg_of_pos_of_neg hZB_pos (by omega)
      have h2 : (b₄ - a₂) * (b₁ - b₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      linarith
    have hG4' : 1 ≤ b₁ - (b₂ - a₄) ∨ a₁ + (b₄ - a₂) ≤ 0 := by omega
    exact sublemma_3_2_case3 n a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ hn
      ha₁ ha₁0 hb₁ hb₁n ha₂ ha₂0 hb₂ hb₂n ha₃ ha₃0 hb₃ hb₃n ha₄ ha₄0 hb₄ hb₄n
      hXB_or_ZB hyB_pos hyT_lt1 hx_lt hL3_gt_R3_at_xB hG4'

structure EmptyQuadV (n : ℕ) where
  hn : 1 ≤ (n : ℤ)
  a₁ : ℤ
  b₁ : ℤ
  a₂ : ℤ
  b₂ : ℤ
  a₃ : ℤ
  b₃ : ℤ
  a₄ : ℤ
  b₄ : ℤ
  ha₁ : -(n : ℤ) ≤ a₁ ∧ a₁ ≤ 0 ∧ 1 ≤ b₁ ∧ b₁ ≤ (n : ℤ) + 1 ∧ 2 ≤ b₁ - a₁
  ha₂ : -(n : ℤ) ≤ a₂ ∧ a₂ ≤ 0 ∧ 1 ≤ b₂ ∧ b₂ ≤ (n : ℤ) + 1 ∧ 2 ≤ b₂ - a₂
  ha₃ : -(n : ℤ) ≤ a₃ ∧ a₃ ≤ 0 ∧ 1 ≤ b₃ ∧ b₃ ≤ (n : ℤ) + 1 ∧ 2 ≤ b₃ - a₃
  ha₄ : -(n : ℤ) ≤ a₄ ∧ a₄ ≤ 0 ∧ 1 ≤ b₄ ∧ b₄ ≤ (n : ℤ) + 1 ∧ 2 ≤ b₄ - a₄
  
  hvL_y0 : (0 : ℤ) < b₁ * b₄ - a₁ * a₄
  hvL_y1 : b₁ * b₄ - a₁ * a₄ < (b₄ - a₁) + (b₁ - a₄)
  hvL_R3 : (0 : ℤ) < (b₁ - a₄) * (a₁ - a₂) + (b₄ - a₁) * (b₁ - b₂)
  hvL_R4 : (0 : ℤ) < (b₁ - a₄) * (b₃ - b₄) + (b₄ - a₁) * (a₃ - a₄)
  
  hvR_y0 : (0 : ℤ) < b₂ * b₃ - a₂ * a₃
  hvR_y1 : b₂ * b₃ - a₂ * a₃ < (b₃ - a₂) + (b₂ - a₃)
  hvR_L3 : (0 : ℤ) < (b₂ - a₃) * (a₁ - a₂) + (b₃ - a₂) * (b₁ - b₂)
  hvR_L4 : (0 : ℤ) < (b₂ - a₃) * (b₃ - b₄) + (b₃ - a₂) * (a₃ - a₄)
  
  hempty_F3 : ∀ a b : ℤ, -(n : ℤ) ≤ a → a ≤ 0 → 1 ≤ b → b ≤ (n : ℤ) + 1 →
    ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
      y < ((b₁ - a₁ : ℤ) : ℝ) * x + (a₁ : ℝ) →
      ((b₂ - a₂ : ℤ) : ℝ) * x + (a₂ : ℝ) < y →
      ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * x) < y →
      y < ((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * x) →
      y ≠ ((b - a : ℤ) : ℝ) * x + (a : ℝ)
  
  hempty_F4 : ∀ a b : ℤ, -(n : ℤ) ≤ a → a ≤ 0 → 1 ≤ b → b ≤ (n : ℤ) + 1 →
    ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
      y < ((b₁ - a₁ : ℤ) : ℝ) * x + (a₁ : ℝ) →
      ((b₂ - a₂ : ℤ) : ℝ) * x + (a₂ : ℝ) < y →
      ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * x) < y →
      y < ((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * x) →
      y ≠ ((b : ℝ) - ((b - a : ℤ) : ℝ) * x)

def EmptyQuadV.L3 {n : ℕ} (Q : EmptyQuadV n) (x : ℝ) : ℝ := ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * x + (Q.a₁ : ℝ)
def EmptyQuadV.R3 {n : ℕ} (Q : EmptyQuadV n) (x : ℝ) : ℝ := ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * x + (Q.a₂ : ℝ)
def EmptyQuadV.R4 {n : ℕ} (Q : EmptyQuadV n) (x : ℝ) : ℝ := (Q.b₃ : ℝ) - ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * x
def EmptyQuadV.L4 {n : ℕ} (Q : EmptyQuadV n) (x : ℝ) : ℝ := (Q.b₄ : ℝ) - ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * x

def EmptyQuadV.xB {n : ℕ} (Q : EmptyQuadV n) : ℝ :=
  ((Q.b₄ - Q.a₂ : ℤ) : ℝ) / (((Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄) : ℤ) : ℝ)
def EmptyQuadV.yB {n : ℕ} (Q : EmptyQuadV n) : ℝ :=
  ((Q.b₂ * Q.b₄ - Q.a₂ * Q.a₄ : ℤ) : ℝ) / (((Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄) : ℤ) : ℝ)
def EmptyQuadV.xT {n : ℕ} (Q : EmptyQuadV n) : ℝ :=
  ((Q.b₃ - Q.a₁ : ℤ) : ℝ) / (((Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) : ℤ) : ℝ)
def EmptyQuadV.yT {n : ℕ} (Q : EmptyQuadV n) : ℝ :=
  ((Q.b₁ * Q.b₃ - Q.a₁ * Q.a₃ : ℤ) : ℝ) / (((Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) : ℤ) : ℝ)
def EmptyQuadV.xL {n : ℕ} (Q : EmptyQuadV n) : ℝ :=
  ((Q.b₄ - Q.a₁ : ℤ) : ℝ) / (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ)
def EmptyQuadV.yL {n : ℕ} (Q : EmptyQuadV n) : ℝ :=
  ((Q.b₁ * Q.b₄ - Q.a₁ * Q.a₄ : ℤ) : ℝ) / (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ)
def EmptyQuadV.xR {n : ℕ} (Q : EmptyQuadV n) : ℝ :=
  ((Q.b₃ - Q.a₂ : ℤ) : ℝ) / (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ)
def EmptyQuadV.yR {n : ℕ} (Q : EmptyQuadV n) : ℝ :=
  ((Q.b₂ * Q.b₃ - Q.a₂ * Q.a₃ : ℤ) : ℝ) / (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ)

lemma EmptyQuadV.d_pos {n : ℕ} (Q : EmptyQuadV n) :
    (0 : ℝ) < ((Q.b₁ - Q.a₁ : ℤ) : ℝ) ∧
    (0 : ℝ) < ((Q.b₂ - Q.a₂ : ℤ) : ℝ) ∧
    (0 : ℝ) < ((Q.b₃ - Q.a₃ : ℤ) : ℝ) ∧
    (0 : ℝ) < ((Q.b₄ - Q.a₄ : ℤ) : ℝ) := by
  have h1 := Q.ha₁; have h2 := Q.ha₂; have h3 := Q.ha₃; have h4 := Q.ha₄
  exact ⟨by exact_mod_cast (show (0 : ℤ) < Q.b₁ - Q.a₁ by omega),
         by exact_mod_cast (show (0 : ℤ) < Q.b₂ - Q.a₂ by omega),
         by exact_mod_cast (show (0 : ℤ) < Q.b₃ - Q.a₃ by omega),
         by exact_mod_cast (show (0 : ℤ) < Q.b₄ - Q.a₄ by omega)⟩

lemma EmptyQuadV.den_pos {n : ℕ} (Q : EmptyQuadV n) :
    (0 : ℝ) < (((Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄) : ℤ) : ℝ) ∧
    (0 : ℝ) < (((Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) : ℤ) : ℝ) ∧
    (0 : ℝ) < (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ) ∧
    (0 : ℝ) < (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ) := by
  have ha1 := Q.ha₁; have ha2 := Q.ha₂; have ha3 := Q.ha₃; have ha4 := Q.ha₄
  have h1 : (0 : ℤ) < (Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄) := by omega
  have h2 : (0 : ℤ) < (Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) := by omega
  have h3 : (0 : ℤ) < (Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) := by omega
  have h4 : (0 : ℤ) < (Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) := by omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

lemma EmptyQuadV.vert_eqs {n : ℕ} (Q : EmptyQuadV n) :
    (Q.R3 Q.xB = Q.yB ∧ Q.L4 Q.xB = Q.yB) ∧
    (Q.L3 Q.xT = Q.yT ∧ Q.R4 Q.xT = Q.yT) ∧
    (Q.L3 Q.xL = Q.yL ∧ Q.L4 Q.xL = Q.yL) ∧
    (Q.R3 Q.xR = Q.yR ∧ Q.R4 Q.xR = Q.yR) := by
  have hd := Q.den_pos
  have h1 : (((Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.1
  have h2 : (((Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.2.1
  have h3 : (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.2.2.1
  have h4 : (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.2.2.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals simp only [EmptyQuadV.L3, EmptyQuadV.R3, EmptyQuadV.R4, EmptyQuadV.L4,
    EmptyQuadV.xB, EmptyQuadV.yB, EmptyQuadV.xT, EmptyQuadV.yT,
    EmptyQuadV.xL, EmptyQuadV.yL, EmptyQuadV.xR, EmptyQuadV.yR]
  all_goals push_cast at h1 h2 h3 h4 ⊢
  all_goals field_simp
  all_goals ring

lemma EmptyQuadV.x_bounds {n : ℕ} (Q : EmptyQuadV n) :
    (0 < Q.xB ∧ Q.xB < 1) ∧ (0 < Q.xT ∧ Q.xT < 1) ∧
    (0 < Q.xL ∧ Q.xL < 1) ∧ (0 < Q.xR ∧ Q.xR < 1) := by
  have ha1 := Q.ha₁; have ha2 := Q.ha₂; have ha3 := Q.ha₃; have ha4 := Q.ha₄
  have hd := Q.den_pos
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold EmptyQuadV.xB; exact div_pos (by exact_mod_cast (show (0 : ℤ) < Q.b₄ - Q.a₂ by omega)) hd.1
  · unfold EmptyQuadV.xB; rw [div_lt_one hd.1]; exact_mod_cast (show Q.b₄ - Q.a₂ < (Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄) by omega)
  · unfold EmptyQuadV.xT; exact div_pos (by exact_mod_cast (show (0 : ℤ) < Q.b₃ - Q.a₁ by omega)) hd.2.1
  · unfold EmptyQuadV.xT; rw [div_lt_one hd.2.1]; exact_mod_cast (show Q.b₃ - Q.a₁ < (Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) by omega)
  · unfold EmptyQuadV.xL; exact div_pos (by exact_mod_cast (show (0 : ℤ) < Q.b₄ - Q.a₁ by omega)) hd.2.2.1
  · unfold EmptyQuadV.xL; rw [div_lt_one hd.2.2.1]; exact_mod_cast (show Q.b₄ - Q.a₁ < (Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) by omega)
  · unfold EmptyQuadV.xR; exact div_pos (by exact_mod_cast (show (0 : ℤ) < Q.b₃ - Q.a₂ by omega)) hd.2.2.2
  · unfold EmptyQuadV.xR; rw [div_lt_one hd.2.2.2]; exact_mod_cast (show Q.b₃ - Q.a₂ < (Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) by omega)

lemma EmptyQuadV.vL_vR_strict {n : ℕ} (Q : EmptyQuadV n) :
    (0 < Q.yL ∧ Q.yL < 1 ∧ Q.R3 Q.xL < Q.yL ∧ Q.yL < Q.R4 Q.xL) ∧
    (0 < Q.yR ∧ Q.yR < 1 ∧ Q.L4 Q.xR < Q.yR ∧ Q.yR < Q.L3 Q.xR) := by
  have hd := Q.den_pos
  have hv := Q.vert_eqs
  have h1 : Q.R3 Q.xL < Q.L3 Q.xL := by
    unfold EmptyQuadV.R3 EmptyQuadV.L3 EmptyQuadV.xL
    have hnum : (0 : ℝ) < (((Q.b₁ - Q.a₄) * (Q.a₁ - Q.a₂) + (Q.b₄ - Q.a₁) * (Q.b₁ - Q.b₂) : ℤ) : ℝ) := by
      exact_mod_cast Q.hvL_R3
    have hne : (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.2.2.1
    have hdiff : ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * (((Q.b₄ - Q.a₁ : ℤ) : ℝ) / (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ)) + (Q.a₁ : ℝ) -
        (((Q.b₂ - Q.a₂ : ℤ) : ℝ) * (((Q.b₄ - Q.a₁ : ℤ) : ℝ) / (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ)) + (Q.a₂ : ℝ)) =
        (((Q.b₁ - Q.a₄) * (Q.a₁ - Q.a₂) + (Q.b₄ - Q.a₁) * (Q.b₁ - Q.b₂) : ℤ) : ℝ) / (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ) := by
      push_cast at hne ⊢; field_simp [hne]; ring
    have hpos : 0 < (((Q.b₁ - Q.a₄) * (Q.a₁ - Q.a₂) + (Q.b₄ - Q.a₁) * (Q.b₁ - Q.b₂) : ℤ) : ℝ) /
        (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ) := div_pos hnum hd.2.2.1
    linarith
  have h2 : Q.L4 Q.xL < Q.R4 Q.xL := by
    unfold EmptyQuadV.L4 EmptyQuadV.R4 EmptyQuadV.xL
    have hnum : (0 : ℝ) < (((Q.b₁ - Q.a₄) * (Q.b₃ - Q.b₄) + (Q.b₄ - Q.a₁) * (Q.a₃ - Q.a₄) : ℤ) : ℝ) := by
      exact_mod_cast Q.hvL_R4
    have hne : (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.2.2.1
    have hdiff : ((Q.b₃ : ℝ) - ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * (((Q.b₄ - Q.a₁ : ℤ) : ℝ) / (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ))) -
        ((Q.b₄ : ℝ) - ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * (((Q.b₄ - Q.a₁ : ℤ) : ℝ) / (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ))) =
        (((Q.b₁ - Q.a₄) * (Q.b₃ - Q.b₄) + (Q.b₄ - Q.a₁) * (Q.a₃ - Q.a₄) : ℤ) : ℝ) / (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ) := by
      push_cast at hne ⊢; field_simp [hne]; ring
    have hpos : 0 < (((Q.b₁ - Q.a₄) * (Q.b₃ - Q.b₄) + (Q.b₄ - Q.a₁) * (Q.a₃ - Q.a₄) : ℤ) : ℝ) /
        (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ) := div_pos hnum hd.2.2.1
    linarith
  have h3 : Q.R3 Q.xR < Q.L3 Q.xR := by
    unfold EmptyQuadV.R3 EmptyQuadV.L3 EmptyQuadV.xR
    have hnum : (0 : ℝ) < (((Q.b₂ - Q.a₃) * (Q.a₁ - Q.a₂) + (Q.b₃ - Q.a₂) * (Q.b₁ - Q.b₂) : ℤ) : ℝ) := by
      exact_mod_cast Q.hvR_L3
    have hne : (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.2.2.2
    have hdiff : ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * (((Q.b₃ - Q.a₂ : ℤ) : ℝ) / (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ)) + (Q.a₁ : ℝ) -
        (((Q.b₂ - Q.a₂ : ℤ) : ℝ) * (((Q.b₃ - Q.a₂ : ℤ) : ℝ) / (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ)) + (Q.a₂ : ℝ)) =
        (((Q.b₂ - Q.a₃) * (Q.a₁ - Q.a₂) + (Q.b₃ - Q.a₂) * (Q.b₁ - Q.b₂) : ℤ) : ℝ) / (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ) := by
      push_cast at hne ⊢; field_simp [hne]; ring
    have hpos : 0 < (((Q.b₂ - Q.a₃) * (Q.a₁ - Q.a₂) + (Q.b₃ - Q.a₂) * (Q.b₁ - Q.b₂) : ℤ) : ℝ) /
        (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ) := div_pos hnum hd.2.2.2
    linarith
  have h4 : Q.L4 Q.xR < Q.R4 Q.xR := by
    unfold EmptyQuadV.L4 EmptyQuadV.R4 EmptyQuadV.xR
    have hnum : (0 : ℝ) < (((Q.b₂ - Q.a₃) * (Q.b₃ - Q.b₄) + (Q.b₃ - Q.a₂) * (Q.a₃ - Q.a₄) : ℤ) : ℝ) := by
      exact_mod_cast Q.hvR_L4
    have hne : (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.2.2.2
    have hdiff : ((Q.b₃ : ℝ) - ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * (((Q.b₃ - Q.a₂ : ℤ) : ℝ) / (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ))) -
        ((Q.b₄ : ℝ) - ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * (((Q.b₃ - Q.a₂ : ℤ) : ℝ) / (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ))) =
        (((Q.b₂ - Q.a₃) * (Q.b₃ - Q.b₄) + (Q.b₃ - Q.a₂) * (Q.a₃ - Q.a₄) : ℤ) : ℝ) / (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ) := by
      push_cast at hne ⊢; field_simp [hne]; ring
    have hpos : 0 < (((Q.b₂ - Q.a₃) * (Q.b₃ - Q.b₄) + (Q.b₃ - Q.a₂) * (Q.a₃ - Q.a₄) : ℤ) : ℝ) /
        (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ) := div_pos hnum hd.2.2.2
    linarith
  refine ⟨⟨?_, ?_, by rw [← hv.2.2.1.1]; exact h1, by rw [← hv.2.2.1.2]; exact h2⟩,
          ⟨?_, ?_, by rw [← hv.2.2.2.2]; exact h4, by rw [← hv.2.2.2.1]; exact h3⟩⟩
  · unfold EmptyQuadV.yL; exact div_pos (by exact_mod_cast Q.hvL_y0) hd.2.2.1
  · unfold EmptyQuadV.yL; rw [div_lt_one hd.2.2.1]; exact_mod_cast Q.hvL_y1
  · unfold EmptyQuadV.yR; exact div_pos (by exact_mod_cast Q.hvR_y0) hd.2.2.2
  · unfold EmptyQuadV.yR; rw [div_lt_one hd.2.2.2]; exact_mod_cast Q.hvR_y1

lemma EmptyQuadV.x_order {n : ℕ} (Q : EmptyQuadV n) :
    Q.xL < Q.xB ∧ Q.xB < Q.xR ∧ Q.xL < Q.xT ∧ Q.xT < Q.xR := by
  have hv := Q.vert_eqs
  have hs := Q.vL_vR_strict
  rcases Q.d_pos with ⟨hd1, hd2, hd3, hd4⟩
  have hLB : Q.xL < Q.xB := by
    have hdiff : (Q.L4 Q.xL - Q.R3 Q.xL) - (Q.L4 Q.xB - Q.R3 Q.xB) =
        (((Q.b₂ - Q.a₂ : ℤ) : ℝ) + ((Q.b₄ - Q.a₄ : ℤ) : ℝ)) * (Q.xB - Q.xL) := by
      unfold EmptyQuadV.L4 EmptyQuadV.R3; ring
    rw [hv.1.1, hv.1.2, hv.2.2.1.2] at hdiff
    nlinarith [hs.1.2.2.1]
  have hBR : Q.xB < Q.xR := by
    have hdiff : (Q.L4 Q.xB - Q.R3 Q.xB) - (Q.L4 Q.xR - Q.R3 Q.xR) =
        (((Q.b₂ - Q.a₂ : ℤ) : ℝ) + ((Q.b₄ - Q.a₄ : ℤ) : ℝ)) * (Q.xR - Q.xB) := by
      unfold EmptyQuadV.L4 EmptyQuadV.R3; ring
    rw [hv.1.1, hv.1.2, hv.2.2.2.1] at hdiff
    nlinarith [hs.2.2.2.1]
  have hLT : Q.xL < Q.xT := by
    have hdiff : (Q.R4 Q.xL - Q.L3 Q.xL) - (Q.R4 Q.xT - Q.L3 Q.xT) =
        (((Q.b₁ - Q.a₁ : ℤ) : ℝ) + ((Q.b₃ - Q.a₃ : ℤ) : ℝ)) * (Q.xT - Q.xL) := by
      unfold EmptyQuadV.R4 EmptyQuadV.L3; ring
    rw [hv.2.1.1, hv.2.1.2, hv.2.2.1.1] at hdiff
    nlinarith [hs.1.2.2.2]
  have hTR : Q.xT < Q.xR := by
    have hdiff : (Q.R4 Q.xT - Q.L3 Q.xT) - (Q.R4 Q.xR - Q.L3 Q.xR) =
        (((Q.b₁ - Q.a₁ : ℤ) : ℝ) + ((Q.b₃ - Q.a₃ : ℤ) : ℝ)) * (Q.xR - Q.xT) := by
      unfold EmptyQuadV.R4 EmptyQuadV.L3; ring
    rw [hv.2.1.1, hv.2.1.2, hv.2.2.2.2] at hdiff
    nlinarith [hs.2.2.2.2]
  exact ⟨hLB, hBR, hLT, hTR⟩

lemma EmptyQuadV.yB_nonneg {n : ℕ} (Q : EmptyQuadV n) : 0 ≤ Q.b₂ * Q.b₄ - Q.a₂ * Q.a₄ := by
  have ha1 := Q.ha₁; have ha2 := Q.ha₂; have ha3 := Q.ha₃; have ha4 := Q.ha₄
  by_contra hneg
  push Not at hneg
  have ha₂_neg : Q.a₂ ≤ -1 := by nlinarith
  have ha₄_neg : Q.a₄ ≤ -1 := by nlinarith
  have hb_or : Q.b₄ ≤ (n : ℤ) ∨ Q.b₂ ≤ (n : ℤ) := by
    by_contra hboth
    have hb4 : Q.b₄ = (n : ℤ) + 1 := by omega
    have hb2 : Q.b₂ = (n : ℤ) + 1 := by omega
    have h1 : Q.a₂ * Q.a₄ ≤ (n : ℤ) * (n : ℤ) := by nlinarith
    nlinarith
  have hd := Q.den_pos
  have hv := Q.vert_eqs
  have hs := Q.vL_vR_strict
  have hxo := Q.x_order
  rcases Q.d_pos with ⟨hd1, hd2, hd3, hd4⟩
  have hyB_neg : Q.yB < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) hd.1
  rcases hb_or with hb4_le | hb2_le
  · set x₄ : ℝ := (Q.b₄ : ℝ) / ((Q.b₄ - Q.a₄ : ℤ) : ℝ)
    have hx4_0 : 0 < x₄ := div_pos (by exact_mod_cast ha4.2.2.1) hd4
    have hx4_1 : x₄ < 1 := by
      rw [div_lt_one hd4]; exact_mod_cast (show Q.b₄ < Q.b₄ - Q.a₄ by omega)
    have hL4_x4 : Q.L4 x₄ = 0 := by
      unfold EmptyQuadV.L4 x₄; field_simp [ne_of_gt hd4]; ring
    have hxL_lt : Q.xL < x₄ := by
      have h : Q.L4 Q.xL - Q.L4 x₄ = ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * (x₄ - Q.xL) := by unfold EmptyQuadV.L4; ring
      rw [hv.2.2.1.2, hL4_x4] at h; nlinarith only [h, hd4, hs.1.1]
    have hx4_lt_xB : x₄ < Q.xB := by
      have h : Q.L4 x₄ - Q.L4 Q.xB = ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * (Q.xB - x₄) := by unfold EmptyQuadV.L4; ring
      rw [hL4_x4, hv.1.2] at h; nlinarith only [h, hd4, hyB_neg]
    have hx4_lt_xR : x₄ < Q.xR := lt_trans hx4_lt_xB hxo.2.1
    have hR3_x4_neg : Q.R3 x₄ < 0 := by
      have h : Q.R3 Q.xB - Q.R3 x₄ = ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * (Q.xB - x₄) := by unfold EmptyQuadV.R3; ring
      rw [hv.1.1] at h; nlinarith only [h, hd2, hx4_lt_xB, hyB_neg]
    have hL3_x4_pos : 0 < Q.L3 x₄ := by
      have h : Q.L3 x₄ - Q.L3 Q.xL = ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * (x₄ - Q.xL) := by unfold EmptyQuadV.L3; ring
      rw [hv.2.2.1.1] at h; nlinarith only [h, hd1, hxL_lt, hs.1.1]
    have hR4_x4_pos : 0 < Q.R4 x₄ := by
      have h : Q.R4 x₄ - Q.R4 Q.xR = ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * (Q.xR - x₄) := by unfold EmptyQuadV.R4; ring
      rw [hv.2.2.2.2] at h; nlinarith only [h, hd3, hx4_lt_xR, hs.2.1]
    set M : ℝ := ((Q.b₄ - Q.a₄ : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ) + ((Q.b₃ - Q.a₃ : ℤ) : ℝ) + 1
    have hM : 0 < M := by positivity
    have h2M : 0 < 2 * M := by linarith
    set ε : ℝ := min ((1 - x₄) / 2) (min (1 / (2 * M)) (min ((-Q.R3 x₄) / (2 * M))
      (min (Q.L3 x₄ / (2 * M)) (Q.R4 x₄ / (2 * M)))))
    have hε : 0 < ε := by
      apply lt_min (by linarith)
      apply lt_min (by positivity)
      apply lt_min (div_pos (by linarith) h2M)
      apply lt_min (div_pos hL3_x4_pos h2M) (div_pos hR4_x4_pos h2M)
    set x' := x₄ + ε
    set y' := (((-Q.a₄) - (-Q.b₄) : ℤ) : ℝ) * x' + ((-Q.b₄ : ℤ) : ℝ)
    have hy'_eq : y' = ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * ε := by
      have hd4' : (Q.b₄ : ℝ) - (Q.a₄ : ℝ) ≠ 0 := by have := ne_of_gt hd4; push_cast at this; exact this
      dsimp [y', x', x₄]; push_cast; field_simp [hd4']; ring
    have hε1 : ε ≤ (1 - x₄) / 2 := min_le_left _ _
    have hεM1 : ε * M ≤ 1 / 2 := by
      have h : ε ≤ 1 / (2 * M) := le_trans (min_le_right _ _) (min_le_left _ _)
      have := (le_div_iff₀ h2M).mp h; linarith
    have hεM3 : ε * M ≤ (-Q.R3 x₄) / 2 := by
      have h : ε ≤ (-Q.R3 x₄) / (2 * M) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have := (le_div_iff₀ h2M).mp h; linarith
    have hεM4 : ε * M ≤ Q.L3 x₄ / 2 := by
      have h : ε ≤ Q.L3 x₄ / (2 * M) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have := (le_div_iff₀ h2M).mp h; linarith
    have hεM5 : ε * M ≤ Q.R4 x₄ / 2 := by
      have h : ε ≤ Q.R4 x₄ / (2 * M) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have := (le_div_iff₀ h2M).mp h; linarith
    have hd4ε : ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * ε ≤ ε * M := by
      have hle : ((Q.b₄ - Q.a₄ : ℤ) : ℝ) ≤ M := by dsimp [M]; linarith
      nlinarith only [hle, hε]
    have hd2ε : ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ε ≤ ε * M := by
      have hle : ((Q.b₂ - Q.a₂ : ℤ) : ℝ) ≤ M := by dsimp [M]; linarith
      nlinarith only [hle, hε]
    have hd34ε : (((Q.b₄ - Q.a₄ : ℤ) : ℝ) + ((Q.b₃ - Q.a₃ : ℤ) : ℝ)) * ε ≤ ε * M := by
      have hle : ((Q.b₄ - Q.a₄ : ℤ) : ℝ) + ((Q.b₃ - Q.a₃ : ℤ) : ℝ) ≤ M := by dsimp [M]; linarith
      nlinarith only [hle, hε]
    refine Q.hempty_F3 (-Q.b₄) (-Q.a₄) (by omega) (by omega) (by omega) (by omega) x' y'
      (by linarith) (by linarith) (by rw [hy'_eq]; positivity) ?_ ?_ ?_ ?_ ?_ rfl
    · rw [hy'_eq]; linarith
    · change y' < Q.L3 x'
      have hL3_inc : Q.L3 x' = Q.L3 x₄ + ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.L3; ring
      have hd1ε : 0 < ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * ε := mul_pos hd1 hε
      rw [hy'_eq, hL3_inc]; linarith
    · change Q.R3 x' < y'
      have hR3_inc : Q.R3 x' = Q.R3 x₄ + ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.R3; ring
      have hd4ε0 : 0 < ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * ε := mul_pos hd4 hε
      rw [hy'_eq, hR3_inc]; linarith
    · change Q.L4 x' < y'
      have hL4_dec : Q.L4 x' = Q.L4 x₄ - ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.L4; ring
      have hd4ε0 : 0 < ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * ε := mul_pos hd4 hε
      rw [hy'_eq, hL4_dec, hL4_x4]; linarith
    · change y' < Q.R4 x'
      have hR4_dec : Q.R4 x' = Q.R4 x₄ - ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.R4; ring
      rw [hy'_eq, hR4_dec]; linarith
  · set x₂ : ℝ := ((-Q.a₂ : ℤ) : ℝ) / ((Q.b₂ - Q.a₂ : ℤ) : ℝ)
    have hx2_0 : 0 < x₂ := div_pos (by exact_mod_cast (show (0 : ℤ) < -Q.a₂ by omega)) hd2
    have hx2_1 : x₂ < 1 := by
      rw [div_lt_one hd2]; exact_mod_cast (show -Q.a₂ < Q.b₂ - Q.a₂ by omega)
    have hR3_x2 : Q.R3 x₂ = 0 := by
      have hd2' : (Q.b₂ : ℝ) - (Q.a₂ : ℝ) ≠ 0 := by have := ne_of_gt hd2; push_cast at this; exact this
      unfold EmptyQuadV.R3 x₂; push_cast; field_simp [hd2']; ring
    have hx2_lt_xR : x₂ < Q.xR := by
      have h : Q.R3 Q.xR - Q.R3 x₂ = ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * (Q.xR - x₂) := by unfold EmptyQuadV.R3; ring
      rw [hv.2.2.2.1, hR3_x2] at h; nlinarith only [h, hd2, hs.2.1]
    have hxB_lt_x2 : Q.xB < x₂ := by
      have h : Q.R3 x₂ - Q.R3 Q.xB = ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * (x₂ - Q.xB) := by unfold EmptyQuadV.R3; ring
      rw [hR3_x2, hv.1.1] at h; nlinarith only [h, hd2, hyB_neg]
    have hxL_lt_x2 : Q.xL < x₂ := lt_trans hxo.1 hxB_lt_x2
    have hL4_x2_neg : Q.L4 x₂ < 0 := by
      have h : Q.L4 Q.xB - Q.L4 x₂ = ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * (x₂ - Q.xB) := by unfold EmptyQuadV.L4; ring
      rw [hv.1.2] at h; nlinarith only [h, hd4, hxB_lt_x2, hyB_neg]
    have hL3_x2_pos : 0 < Q.L3 x₂ := by
      have h : Q.L3 x₂ - Q.L3 Q.xL = ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * (x₂ - Q.xL) := by unfold EmptyQuadV.L3; ring
      rw [hv.2.2.1.1] at h; nlinarith only [h, hd1, hxL_lt_x2, hs.1.1]
    have hR4_x2_pos : 0 < Q.R4 x₂ := by
      have h : Q.R4 x₂ - Q.R4 Q.xR = ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * (Q.xR - x₂) := by unfold EmptyQuadV.R4; ring
      rw [hv.2.2.2.2] at h; nlinarith only [h, hd3, hx2_lt_xR, hs.2.1]
    set M : ℝ := ((Q.b₁ - Q.a₁ : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ) + ((Q.b₄ - Q.a₄ : ℤ) : ℝ) + 1
    have hM : 0 < M := by positivity
    have h2M : 0 < 2 * M := by linarith
    set ε : ℝ := min (x₂ / 2) (min (1 / (2 * M)) (min ((-Q.L4 x₂) / (2 * M))
      (min (Q.L3 x₂ / (2 * M)) (Q.R4 x₂ / (2 * M)))))
    have hε : 0 < ε := by
      apply lt_min (by linarith)
      apply lt_min (by positivity)
      apply lt_min (div_pos (by linarith) h2M)
      apply lt_min (div_pos hL3_x2_pos h2M) (div_pos hR4_x2_pos h2M)
    set x' := x₂ - ε
    set y' := ((-Q.a₂ : ℤ) : ℝ) - (((-Q.a₂) - (-Q.b₂) : ℤ) : ℝ) * x'
    have hy'_eq : y' = ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ε := by
      have hd2' : (Q.b₂ : ℝ) - (Q.a₂ : ℝ) ≠ 0 := by have := ne_of_gt hd2; push_cast at this; exact this
      dsimp [y', x', x₂]; push_cast; field_simp [hd2']; ring
    have hε1 : ε ≤ x₂ / 2 := min_le_left _ _
    have hεM1 : ε * M ≤ 1 / 2 := by
      have h : ε ≤ 1 / (2 * M) := le_trans (min_le_right _ _) (min_le_left _ _)
      have := (le_div_iff₀ h2M).mp h; linarith
    have hεM3 : ε * M ≤ (-Q.L4 x₂) / 2 := by
      have h : ε ≤ (-Q.L4 x₂) / (2 * M) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have := (le_div_iff₀ h2M).mp h; linarith
    have hεM4 : ε * M ≤ Q.L3 x₂ / 2 := by
      have h : ε ≤ Q.L3 x₂ / (2 * M) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have := (le_div_iff₀ h2M).mp h; linarith
    have hεM5 : ε * M ≤ Q.R4 x₂ / 2 := by
      have h : ε ≤ Q.R4 x₂ / (2 * M) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have := (le_div_iff₀ h2M).mp h; linarith
    have hd2ε : ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ε ≤ ε * M := by
      have hle : ((Q.b₂ - Q.a₂ : ℤ) : ℝ) ≤ M := by dsimp [M]; linarith
      nlinarith only [hle, hε]
    have hd12ε : (((Q.b₁ - Q.a₁ : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ)) * ε ≤ ε * M := by
      have hle : ((Q.b₁ - Q.a₁ : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ) ≤ M := by dsimp [M]; linarith
      nlinarith only [hle, hε]
    have hd4ε : ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * ε ≤ ε * M := by
      have hle : ((Q.b₄ - Q.a₄ : ℤ) : ℝ) ≤ M := by dsimp [M]; linarith
      nlinarith only [hle, hε]
    refine Q.hempty_F4 (-Q.b₂) (-Q.a₂) (by omega) (by omega) (by omega) (by omega) x' y'
      (by linarith) (by linarith) (by rw [hy'_eq]; positivity) ?_ ?_ ?_ ?_ ?_ rfl
    · rw [hy'_eq]; linarith
    · change y' < Q.L3 x'
      have hL3_dec : Q.L3 x' = Q.L3 x₂ - ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.L3; ring
      rw [hy'_eq, hL3_dec]; linarith
    · change Q.R3 x' < y'
      have hR3_dec : Q.R3 x' = Q.R3 x₂ - ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.R3; ring
      have hd2ε0 : 0 < ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ε := mul_pos hd2 hε
      rw [hy'_eq, hR3_dec, hR3_x2]; linarith
    · change Q.L4 x' < y'
      have hL4_inc : Q.L4 x' = Q.L4 x₂ + ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.L4; ring
      have hd2ε0 : 0 < ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ε := mul_pos hd2 hε
      rw [hy'_eq, hL4_inc]; linarith
    · change y' < Q.R4 x'
      have hR4_inc : Q.R4 x' = Q.R4 x₂ + ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.R4; ring
      have hd3ε0 : 0 < ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * ε := mul_pos hd3 hε
      rw [hy'_eq, hR4_inc]; linarith

def EmptyQuadV.rot180 {n : ℕ} (Q : EmptyQuadV n) : EmptyQuadV n where
  hn := Q.hn
  a₁ := 1 - Q.b₂; b₁ := 1 - Q.a₂
  a₂ := 1 - Q.b₁; b₂ := 1 - Q.a₁
  a₃ := 1 - Q.b₄; b₃ := 1 - Q.a₄
  a₄ := 1 - Q.b₃; b₄ := 1 - Q.a₃
  ha₁ := by have := Q.ha₂; omega
  ha₂ := by have := Q.ha₁; omega
  ha₃ := by have := Q.ha₄; omega
  ha₄ := by have := Q.ha₃; omega
  hvL_y0 := by
    have : (1 - Q.a₂) * (1 - Q.a₃) - (1 - Q.b₂) * (1 - Q.b₃) =
      (Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) - (Q.b₂ * Q.b₃ - Q.a₂ * Q.a₃) := by ring
    linarith [Q.hvR_y1]
  hvL_y1 := by
    have : (1 - Q.a₂) * (1 - Q.a₃) - (1 - Q.b₂) * (1 - Q.b₃) -
      ((1 - Q.a₃ - (1 - Q.b₂)) + (1 - Q.a₂ - (1 - Q.b₃))) = -(Q.b₂ * Q.b₃ - Q.a₂ * Q.a₃) := by ring
    linarith [Q.hvR_y0]
  hvL_R3 := by
    have : (1 - Q.a₂ - (1 - Q.b₃)) * (1 - Q.b₂ - (1 - Q.b₁)) +
      (1 - Q.a₃ - (1 - Q.b₂)) * (1 - Q.a₂ - (1 - Q.a₁)) =
      (Q.b₂ - Q.a₃) * (Q.a₁ - Q.a₂) + (Q.b₃ - Q.a₂) * (Q.b₁ - Q.b₂) := by ring
    linarith [Q.hvR_L3]
  hvL_R4 := by
    have : (1 - Q.a₂ - (1 - Q.b₃)) * (1 - Q.a₄ - (1 - Q.a₃)) +
      (1 - Q.a₃ - (1 - Q.b₂)) * (1 - Q.b₄ - (1 - Q.b₃)) =
      (Q.b₂ - Q.a₃) * (Q.b₃ - Q.b₄) + (Q.b₃ - Q.a₂) * (Q.a₃ - Q.a₄) := by ring
    linarith [Q.hvR_L4]
  hvR_y0 := by
    have : (1 - Q.a₁) * (1 - Q.a₄) - (1 - Q.b₁) * (1 - Q.b₄) =
      (Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) - (Q.b₁ * Q.b₄ - Q.a₁ * Q.a₄) := by ring
    linarith [Q.hvL_y1]
  hvR_y1 := by
    have : (1 - Q.a₁) * (1 - Q.a₄) - (1 - Q.b₁) * (1 - Q.b₄) -
      ((1 - Q.a₄ - (1 - Q.b₁)) + (1 - Q.a₁ - (1 - Q.b₄))) = -(Q.b₁ * Q.b₄ - Q.a₁ * Q.a₄) := by ring
    linarith [Q.hvL_y0]
  hvR_L3 := by
    have : (1 - Q.a₁ - (1 - Q.b₄)) * (1 - Q.b₂ - (1 - Q.b₁)) +
      (1 - Q.a₄ - (1 - Q.b₁)) * (1 - Q.a₂ - (1 - Q.a₁)) =
      (Q.b₁ - Q.a₄) * (Q.a₁ - Q.a₂) + (Q.b₄ - Q.a₁) * (Q.b₁ - Q.b₂) := by ring
    linarith [Q.hvL_R3]
  hvR_L4 := by
    have : (1 - Q.a₁ - (1 - Q.b₄)) * (1 - Q.a₄ - (1 - Q.a₃)) +
      (1 - Q.a₄ - (1 - Q.b₁)) * (1 - Q.b₄ - (1 - Q.b₃)) =
      (Q.b₁ - Q.a₄) * (Q.b₃ - Q.b₄) + (Q.b₄ - Q.a₁) * (Q.a₃ - Q.a₄) := by ring
    linarith [Q.hvL_R4]
  hempty_F3 := by
    intro a b ha1 ha2 hb1 hb2 x y hx0 hx1 hy0 hy1 h1 h2 h3 h4 heq
    apply Q.hempty_F3 (1 - b) (1 - a) (by omega) (by omega) (by omega) (by omega) (1 - x) (1 - y)
      (by linarith) (by linarith) (by linarith) (by linarith)
    all_goals push_cast at h1 h2 h3 h4 heq ⊢
    all_goals linarith
  hempty_F4 := by
    intro a b ha1 ha2 hb1 hb2 x y hx0 hx1 hy0 hy1 h1 h2 h3 h4 heq
    apply Q.hempty_F4 (1 - b) (1 - a) (by omega) (by omega) (by omega) (by omega) (1 - x) (1 - y)
      (by linarith) (by linarith) (by linarith) (by linarith)
    all_goals push_cast at h1 h2 h3 h4 heq ⊢
    all_goals linarith

def EmptyQuadV.reflectX {n : ℕ} (Q : EmptyQuadV n) : EmptyQuadV n where
  hn := Q.hn
  a₁ := Q.a₃; b₁ := Q.b₃
  a₂ := Q.a₄; b₂ := Q.b₄
  a₃ := Q.a₁; b₃ := Q.b₁
  a₄ := Q.a₂; b₄ := Q.b₂
  ha₁ := Q.ha₃
  ha₂ := Q.ha₄
  ha₃ := Q.ha₁
  ha₄ := Q.ha₂
  hvL_y0 := by linarith [Q.hvR_y0]
  hvL_y1 := by linarith [Q.hvR_y1]
  hvL_R3 := by linarith [Q.hvR_L4]
  hvL_R4 := by linarith [Q.hvR_L3]
  hvR_y0 := by linarith [Q.hvL_y0]
  hvR_y1 := by linarith [Q.hvL_y1]
  hvR_L3 := by linarith [Q.hvL_R4]
  hvR_L4 := by linarith [Q.hvL_R3]
  hempty_F3 := by
    intro a b ha1 ha2 hb1 hb2 x y hx0 hx1 hy0 hy1 h1 h2 h3 h4 heq
    apply Q.hempty_F4 a b ha1 ha2 hb1 hb2 (1 - x) y (by linarith) (by linarith) hy0 hy1
    all_goals push_cast at h1 h2 h3 h4 heq ⊢
    all_goals linarith
  hempty_F4 := by
    intro a b ha1 ha2 hb1 hb2 x y hx0 hx1 hy0 hy1 h1 h2 h3 h4 heq
    apply Q.hempty_F3 a b ha1 ha2 hb1 hb2 (1 - x) y (by linarith) (by linarith) hy0 hy1
    all_goals push_cast at h1 h2 h3 h4 heq ⊢
    all_goals linarith

lemma EmptyQuadV.yT_le_one {n : ℕ} (Q : EmptyQuadV n) :
    Q.b₁ * Q.b₃ - Q.a₁ * Q.a₃ ≤ (Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) := by
  have h := Q.rot180.yB_nonneg
  dsimp [EmptyQuadV.rot180] at h
  have : (1 - Q.a₁) * (1 - Q.a₃) - (1 - Q.b₁) * (1 - Q.b₃) =
      (Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) - (Q.b₁ * Q.b₃ - Q.a₁ * Q.a₃) := by ring
  linarith

private lemma EmptyQuadV.no_F4_crossing_L3 {n : ℕ} (Q : EmptyQuadV n)
    (a b : ℤ) (ha1 : -(n : ℤ) ≤ a) (ha2 : a ≤ 0) (hb1 : 1 ≤ b) (hb2 : b ≤ (n : ℤ) + 1)
    (x₀ y₀ : ℝ) (hx0 : 0 < x₀) (hx1 : x₀ < 1) (hy0 : 0 < y₀) (hy1 : y₀ < 1)
    (hL3 : y₀ = Q.L3 x₀) (hR3 : Q.R3 x₀ < y₀) (hL4 : Q.L4 x₀ < y₀) (hR4 : y₀ < Q.R4 x₀)
    (hF4 : y₀ = (b : ℝ) - ((b - a : ℤ) : ℝ) * x₀) : False := by
  rcases Q.d_pos with ⟨hd1, hd2, hd3, hd4⟩
  have hdF : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < b - a by omega)
  set M : ℝ := ((b - a : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ) + ((Q.b₃ - Q.a₃ : ℤ) : ℝ) + ((Q.b₄ - Q.a₄ : ℤ) : ℝ) + 1
  have hM : 0 < M := by positivity
  have h2M : 0 < 2 * M := by linarith
  set ε : ℝ := min ((1 - x₀) / 2) (min (y₀ / (2 * M)) (min ((y₀ - Q.R3 x₀) / (2 * M))
    (min ((y₀ - Q.L4 x₀) / (2 * M)) ((Q.R4 x₀ - y₀) / (2 * M)))))
  have hε : 0 < ε := by
    apply lt_min (by linarith)
    apply lt_min (div_pos hy0 h2M)
    apply lt_min (div_pos (by linarith) h2M)
    apply lt_min (div_pos (by linarith) h2M) (div_pos (by linarith) h2M)
  set x' := x₀ + ε
  set y' := (b : ℝ) - ((b - a : ℤ) : ℝ) * x'
  have hy'_eq : y' = y₀ - ((b - a : ℤ) : ℝ) * ε := by dsimp [y', x']; linarith
  have hε1 : ε ≤ (1 - x₀) / 2 := min_le_left _ _
  have hε2 : ε * M ≤ y₀ / 2 := by
    have h : ε ≤ y₀ / (2 * M) := le_trans (min_le_right _ _) (min_le_left _ _)
    have := (le_div_iff₀ h2M).mp h; linarith
  have hε3 : ε * M ≤ (y₀ - Q.R3 x₀) / 2 := by
    have h : ε ≤ (y₀ - Q.R3 x₀) / (2 * M) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have := (le_div_iff₀ h2M).mp h; linarith
  have hε4 : ε * M ≤ (y₀ - Q.L4 x₀) / 2 := by
    have h : ε ≤ (y₀ - Q.L4 x₀) / (2 * M) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have := (le_div_iff₀ h2M).mp h; linarith
  have hε5 : ε * M ≤ (Q.R4 x₀ - y₀) / 2 := by
    have h : ε ≤ (Q.R4 x₀ - y₀) / (2 * M) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have := (le_div_iff₀ h2M).mp h; linarith
  have hdFε : ((b - a : ℤ) : ℝ) * ε ≤ ε * M := by
    have hle : ((b - a : ℤ) : ℝ) ≤ M := by dsimp [M]; linarith
    nlinarith only [hle, hε]
  have hdF2ε : (((b - a : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ)) * ε ≤ ε * M := by
    have hle : ((b - a : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ) ≤ M := by dsimp [M]; linarith
    nlinarith only [hle, hε]
  have hd3ε : ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * ε ≤ ε * M := by
    have hle : ((Q.b₃ - Q.a₃ : ℤ) : ℝ) ≤ M := by dsimp [M]; linarith
    nlinarith only [hle, hε]
  have hdFε_pos : 0 < ((b - a : ℤ) : ℝ) * ε := mul_pos hdF hε
  have hd1ε_pos : 0 < ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * ε := mul_pos hd1 hε
  have hd4ε_pos : 0 < ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * ε := mul_pos hd4 hε
  refine Q.hempty_F4 a b ha1 ha2 hb1 hb2 x' y' (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ rfl
  · rw [hy'_eq]; linarith
  · rw [hy'_eq]; linarith
  · change y' < Q.L3 x'
    have hL3' : Q.L3 x' = Q.L3 x₀ + ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.L3; ring
    rw [hy'_eq, hL3', ← hL3]; linarith
  · change Q.R3 x' < y'
    have hR3' : Q.R3 x' = Q.R3 x₀ + ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.R3; ring
    rw [hy'_eq, hR3']; linarith
  · change Q.L4 x' < y'
    have hL4' : Q.L4 x' = Q.L4 x₀ - ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.L4; ring
    rw [hy'_eq, hL4']; linarith
  · change y' < Q.R4 x'
    have hR4' : Q.R4 x' = Q.R4 x₀ - ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.R4; ring
    rw [hy'_eq, hR4']; linarith

private lemma intersection_reduced (a b a' b' : ℤ) (hX : 0 < b' - a) (hZ : 0 < b - a') :
    let X := b' - a
    let Z := b - a'
    let g : ℤ := (Int.gcd X Z : ℤ)
    let P := X / g
    let Qz := Z / g
    0 < g ∧ g ∣ X ∧ g ∣ Z ∧ g ∣ (b * b' - a * a') ∧
    1 ≤ P ∧ 1 ≤ Qz ∧ Int.gcd P Qz = 1 ∧
    X = g * P ∧ Z = g * Qz ∧
    (b * b' - a * a') / g * g = b * b' - a * a' := by
  intro X Z g P Qz
  have hg_pos : 0 < g := by
    have hne : Int.gcd X Z ≠ 0 := by intro h0; have := (Int.gcd_eq_zero_iff.mp h0).1; omega
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hgX : g ∣ X := Int.gcd_dvd_left X Z
  have hgZ : g ∣ Z := Int.gcd_dvd_right X Z
  have hgY : g ∣ (b * b' - a * a') := by
    have hident : b * b' - a * a' = b * X + a * Z := by dsimp [X, Z]; ring
    rw [hident]
    exact dvd_add (dvd_mul_of_dvd_right hgX b) (dvd_mul_of_dvd_right hgZ a)
  have hXeq : X = g * P := (Int.mul_ediv_cancel' hgX).symm
  have hZeq : Z = g * Qz := (Int.mul_ediv_cancel' hgZ).symm
  have hP1 : 1 ≤ P := by nlinarith
  have hQ1 : 1 ≤ Qz := by nlinarith
  have hcop : Int.gcd P Qz = 1 := by
    have h1 := Int.gcd_mul_left g P Qz
    rw [← hXeq, ← hZeq] at h1
    have hgn : Int.natAbs g = Int.gcd X Z := Int.natAbs_natCast _
    rw [hgn] at h1
    have hne : Int.gcd X Z ≠ 0 := by intro h0; have := (Int.gcd_eq_zero_iff.mp h0).1; omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) (by linarith)
  have hYeq : (b * b' - a * a') / g * g = b * b' - a * a' := Int.ediv_mul_cancel hgY
  exact ⟨hg_pos, hgX, hgZ, hgY, hP1, hQ1, hcop, hXeq, hZeq, hYeq⟩

private lemma EmptyQuadV.not_xB_lt_xT_smallB {n : ℕ} (Q : EmptyQuadV n)
    (hlt : (Q.b₄ - Q.a₂) * (Q.b₁ - Q.a₃) < (Q.b₃ - Q.a₁) * (Q.b₂ - Q.a₄))
    (hsmallB : (Q.b₄ - Q.a₂) / (Int.gcd (Q.b₄ - Q.a₂) (Q.b₂ - Q.a₄) : ℤ) ≤ (n : ℤ) ∧
               (Q.b₂ - Q.a₄) / (Int.gcd (Q.b₄ - Q.a₂) (Q.b₂ - Q.a₄) : ℤ) ≤ (n : ℤ)) : False := by
  have ha1 := Q.ha₁; have ha2 := Q.ha₂; have ha3 := Q.ha₃; have ha4 := Q.ha₄
  have hd := Q.den_pos
  have hv := Q.vert_eqs
  have hxo := Q.x_order
  rcases Q.d_pos with ⟨hd1, _, hd3, hd4⟩
  have hxb_lt_xt : Q.xB < Q.xT := by
    unfold EmptyQuadV.xB EmptyQuadV.xT
    rw [div_lt_div_iff₀ hd.1 hd.2.1]
    have : (Q.b₄ - Q.a₂) * ((Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃)) <
        (Q.b₃ - Q.a₁) * ((Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄)) := by linarith
    exact_mod_cast this
  have hL3_gt_yB : Q.yB < Q.L3 Q.xB := by
    have : (Q.L3 Q.xB - Q.L4 Q.xB) - (Q.L3 Q.xL - Q.L4 Q.xL) =
        (((Q.b₁ - Q.a₁ : ℤ) : ℝ) + ((Q.b₄ - Q.a₄ : ℤ) : ℝ)) * (Q.xB - Q.xL) := by
      unfold EmptyQuadV.L3 EmptyQuadV.L4; ring
    rw [hv.1.2, hv.2.2.1.1, hv.2.2.1.2] at this; nlinarith [hxo.1]
  have hL3_lt_R4_at_xB : Q.L3 Q.xB < Q.R4 Q.xB := by
    have : (Q.R4 Q.xB - Q.L3 Q.xB) - (Q.R4 Q.xT - Q.L3 Q.xT) =
        (((Q.b₁ - Q.a₁ : ℤ) : ℝ) + ((Q.b₃ - Q.a₃ : ℤ) : ℝ)) * (Q.xT - Q.xB) := by
      unfold EmptyQuadV.R4 EmptyQuadV.L3; ring
    rw [hv.2.1.1, hv.2.1.2] at this; nlinarith
  have hL3_xB_lt_yT : Q.L3 Q.xB < Q.yT := by
    have : Q.L3 Q.xT - Q.L3 Q.xB = ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * (Q.xT - Q.xB) := by unfold EmptyQuadV.L3; ring
    rw [hv.2.1.1] at this; nlinarith
  have hyB_nn : 0 ≤ Q.yB := div_nonneg (by exact_mod_cast Q.yB_nonneg) (le_of_lt hd.1)
  have hyT_le1 : Q.yT ≤ 1 := by
    unfold EmptyQuadV.yT; rw [div_le_one hd.2.1]; exact_mod_cast Q.yT_le_one
  have hredB := intersection_reduced Q.a₂ Q.b₂ Q.a₄ Q.b₄ (by omega) (by omega)
  set gB : ℤ := (Int.gcd (Q.b₄ - Q.a₂) (Q.b₂ - Q.a₄) : ℤ)
  set p₁ : ℤ := (Q.b₄ - Q.a₂) / gB
  set z₁ : ℤ := (Q.b₂ - Q.a₄) / gB
  set k₁ : ℤ := (Q.b₂ * Q.b₄ - Q.a₂ * Q.a₄) / gB
  have hk1_nn : 0 ≤ k₁ := by
    have : 0 ≤ k₁ * gB := by rw [hredB.2.2.2.2.2.2.2.2.2]; exact Q.yB_nonneg
    nlinarith [hredB.1]
  have hden_eq : (Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄) = gB * (p₁ + z₁) := by
    linarith [hredB.2.2.2.2.2.2.2.1, hredB.2.2.2.2.2.2.2.2.1]
  have hg0 : (gB : ℝ) ≠ 0 := by exact_mod_cast (show gB ≠ 0 by linarith [hredB.1])
  have hxB_eq : Q.xB = (p₁ : ℝ) / ((p₁ + z₁ : ℤ) : ℝ) := by
    unfold EmptyQuadV.xB
    have h1 : (Q.b₄ - Q.a₂ : ℤ) = gB * p₁ := hredB.2.2.2.2.2.2.2.1
    rw [hden_eq, h1]; push_cast; field_simp [hg0]
  have hyB_eq : Q.yB = (k₁ : ℝ) / ((p₁ + z₁ : ℤ) : ℝ) := by
    unfold EmptyQuadV.yB
    have h1 : (Q.b₂ * Q.b₄ - Q.a₂ * Q.a₄ : ℤ) = k₁ * gB := hredB.2.2.2.2.2.2.2.2.2.symm
    rw [hden_eq, h1]; push_cast; field_simp [hg0]
  have hq1_pos : (0 : ℝ) < ((p₁ + z₁ : ℤ) : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < p₁ + z₁ by linarith [hredB.2.2.2.2.1, hredB.2.2.2.2.2.1])
  have hq1_ne : (p₁ : ℝ) + (z₁ : ℝ) ≠ 0 := by
    have h := ne_of_gt hq1_pos; push_cast at h; exact h
  have hL3_int : Q.L3 Q.xB = ((z₁ * Q.a₁ + p₁ * Q.b₁ : ℤ) : ℝ) / ((p₁ + z₁ : ℤ) : ℝ) := by
    unfold EmptyQuadV.L3; rw [hxB_eq]; push_cast; field_simp [hq1_ne]; ring
  have hk1_lt_L3 : k₁ < z₁ * Q.a₁ + p₁ * Q.b₁ := by
    have : (k₁ : ℝ) / ((p₁ + z₁ : ℤ) : ℝ) < ((z₁ * Q.a₁ + p₁ * Q.b₁ : ℤ) : ℝ) / ((p₁ + z₁ : ℤ) : ℝ) := by
      rw [← hyB_eq, ← hL3_int]; exact hL3_gt_yB
    exact_mod_cast (div_lt_div_iff_of_pos_right hq1_pos).mp this
  have hL3_lt_q1 : z₁ * Q.a₁ + p₁ * Q.b₁ < p₁ + z₁ := by
    have : ((z₁ * Q.a₁ + p₁ * Q.b₁ : ℤ) : ℝ) / ((p₁ + z₁ : ℤ) : ℝ) < 1 := by
      rw [← hL3_int]; linarith
    exact_mod_cast (div_lt_one hq1_pos).mp this
  rcases (coverage_small_F3_and_F4 n p₁ z₁ (k₁ + 1) Q.hn hredB.2.2.2.2.1 hsmallB.1
    hredB.2.2.2.2.2.1 hsmallB.2 hredB.2.2.2.2.2.2.1 (by omega) (by omega)).2 with
    ⟨a, b, ha1', ha2', hb1', hb2', hinc⟩
  set yw : ℝ := ((k₁ + 1 : ℤ) : ℝ) / ((p₁ + z₁ : ℤ) : ℝ)
  have hF4_at_w : yw = (b : ℝ) - ((b - a : ℤ) : ℝ) * Q.xB := by
    dsimp [yw]; rw [hxB_eq]
    have hinc' : ((z₁ : ℝ) * (b : ℝ) + (p₁ : ℝ) * (a : ℝ)) = ((k₁ + 1 : ℤ) : ℝ) := by exact_mod_cast hinc
    push_cast at hinc' ⊢; field_simp [hq1_ne]; linarith
  have hyw_gt_yB : Q.yB < yw := by
    rw [hyB_eq]; dsimp [yw]; rw [div_lt_div_iff_of_pos_right hq1_pos]; push_cast; linarith
  have hyw_le_L3 : yw ≤ Q.L3 Q.xB := by
    rw [hL3_int]; dsimp [yw]; rw [div_le_div_iff_of_pos_right hq1_pos]
    exact_mod_cast (show k₁ + 1 ≤ z₁ * Q.a₁ + p₁ * Q.b₁ by omega)
  have hyw_pos : 0 < yw := lt_of_le_of_lt hyB_nn hyw_gt_yB
  have hyw_lt1 : yw < 1 := lt_of_le_of_lt hyw_le_L3 (lt_of_lt_of_le hL3_xB_lt_yT hyT_le1)
  rcases eq_or_lt_of_le hyw_le_L3 with heq | hltw
  · exact Q.no_F4_crossing_L3 a b ha1' ha2' hb1' hb2' Q.xB yw Q.x_bounds.1.1 Q.x_bounds.1.2
      hyw_pos hyw_lt1 heq (by rw [hv.1.1]; exact hyw_gt_yB) (by rw [hv.1.2]; exact hyw_gt_yB)
      (by rw [heq]; exact hL3_lt_R4_at_xB) hF4_at_w
  · exact Q.hempty_F4 a b ha1' ha2' hb1' hb2' Q.xB yw Q.x_bounds.1.1 Q.x_bounds.1.2 hyw_pos hyw_lt1
      hltw (by change Q.R3 Q.xB < yw; rw [hv.1.1]; exact hyw_gt_yB)
      (by change Q.L4 Q.xB < yw; rw [hv.1.2]; exact hyw_gt_yB)
      (lt_trans hltw hL3_lt_R4_at_xB) hF4_at_w

private lemma EmptyQuadV.not_xB_lt_xT {n : ℕ} (Q : EmptyQuadV n)
    (hlt : (Q.b₄ - Q.a₂) * (Q.b₁ - Q.a₃) < (Q.b₃ - Q.a₁) * (Q.b₂ - Q.a₄)) : False := by
  have ha1 := Q.ha₁; have ha2 := Q.ha₂; have ha3 := Q.ha₃; have ha4 := Q.ha₄
  have hd := Q.den_pos
  have hv := Q.vert_eqs
  have hxo := Q.x_order
  rcases Q.d_pos with ⟨hd1, hd2, hd3, hd4⟩
  have hredB := intersection_reduced Q.a₂ Q.b₂ Q.a₄ Q.b₄ (by omega) (by omega)
  have hredT := intersection_reduced Q.a₁ Q.b₁ Q.a₃ Q.b₃ (by omega) (by omega)
  set gB : ℤ := (Int.gcd (Q.b₄ - Q.a₂) (Q.b₂ - Q.a₄) : ℤ)
  set p₁ : ℤ := (Q.b₄ - Q.a₂) / gB
  set z₁ : ℤ := (Q.b₂ - Q.a₄) / gB
  set gT : ℤ := (Int.gcd (Q.b₃ - Q.a₁) (Q.b₁ - Q.a₃) : ℤ)
  set p₂ : ℤ := (Q.b₃ - Q.a₁) / gT
  set z₂ : ℤ := (Q.b₁ - Q.a₃) / gT
  by_cases hsmallB : p₁ ≤ (n : ℤ) ∧ z₁ ≤ (n : ℤ)
  · exact Q.not_xB_lt_xT_smallB hlt hsmallB
  by_cases hsmallT : p₂ ≤ (n : ℤ) ∧ z₂ ≤ (n : ℤ)
  · apply Q.rot180.not_xB_lt_xT_smallB
    · dsimp [EmptyQuadV.rot180]
      have : (1 - Q.a₃ - (1 - Q.b₁)) * (1 - Q.a₂ - (1 - Q.b₄)) -
          (1 - Q.a₄ - (1 - Q.b₂)) * (1 - Q.a₁ - (1 - Q.b₃)) =
          (Q.b₄ - Q.a₂) * (Q.b₁ - Q.a₃) - (Q.b₃ - Q.a₁) * (Q.b₂ - Q.a₄) := by ring
      linarith
    · dsimp [EmptyQuadV.rot180]
      have h1 : 1 - Q.a₃ - (1 - Q.b₁) = Q.b₁ - Q.a₃ := by ring
      have h2 : 1 - Q.a₁ - (1 - Q.b₃) = Q.b₃ - Q.a₁ := by ring
      rw [h1, h2, Int.gcd_comm]
      exact ⟨hsmallT.2, hsmallT.1⟩
  have hyB_pos : 0 < Q.b₂ * Q.b₄ - Q.a₂ * Q.a₄ := by
    rcases eq_or_lt_of_le Q.yB_nonneg with h0 | hpos
    · exfalso
      have heq : Q.b₂ * Q.b₄ = Q.a₂ * Q.a₄ := by linarith
      have ha2_neg : Q.a₂ ≤ -1 := by nlinarith
      have ha4_neg : Q.a₄ ≤ -1 := by nlinarith
      have hmul1 : (Q.b₄ - Q.a₂) * Q.b₂ = (Q.b₂ - Q.a₄) * (-Q.a₂) := by linarith
      have hmul2 : (Q.b₄ - Q.a₂) * (-Q.a₄) = (Q.b₂ - Q.a₄) * Q.b₄ := by linarith
      have hred1 : p₁ * Q.b₂ = z₁ * (-Q.a₂) := by
        have : gB * (p₁ * Q.b₂) = gB * (z₁ * (-Q.a₂)) := by
          linear_combination hmul1 - Q.b₂ * hredB.2.2.2.2.2.2.2.1 + (-Q.a₂) * hredB.2.2.2.2.2.2.2.2.1
        exact mul_left_cancel₀ (by linarith [hredB.1]) this
      have hred2 : p₁ * (-Q.a₄) = z₁ * Q.b₄ := by
        have : gB * (p₁ * (-Q.a₄)) = gB * (z₁ * Q.b₄) := by
          linear_combination hmul2 - (-Q.a₄) * hredB.2.2.2.2.2.2.2.1 + Q.b₄ * hredB.2.2.2.2.2.2.2.2.1
        exact mul_left_cancel₀ (by linarith [hredB.1]) this
      have hcop' : IsCoprime p₁ z₁ := Int.isCoprime_iff_gcd_eq_one.mpr hredB.2.2.2.2.2.2.1
      have hp1_le : p₁ ≤ -Q.a₂ := Int.le_of_dvd (by omega) (hcop'.dvd_of_dvd_mul_left ⟨Q.b₂, by linarith⟩)
      have hz1_le : z₁ ≤ -Q.a₄ := Int.le_of_dvd (by omega) (hcop'.symm.dvd_of_dvd_mul_left ⟨Q.b₄, by linarith⟩)
      exact hsmallB ⟨by omega, by omega⟩
    · exact hpos
  have hyT_lt1 : Q.b₁ * Q.b₃ - Q.a₁ * Q.a₃ < (Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) := by
    rcases eq_or_lt_of_le Q.yT_le_one with h0 | hlt1
    · exfalso
      have heq : (1 - Q.a₁) * (1 - Q.a₃) = (1 - Q.b₁) * (1 - Q.b₃) := by
        have : (1 - Q.a₁) * (1 - Q.a₃) - (1 - Q.b₁) * (1 - Q.b₃) =
            (Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) - (Q.b₁ * Q.b₃ - Q.a₁ * Q.a₃) := by ring
        linarith
      have hb1_gt1 : 2 ≤ Q.b₁ := by nlinarith only [heq, ha1.2.1, ha3.2.1, ha3.2.2.1]
      have hb3_gt1 : 2 ≤ Q.b₃ := by nlinarith only [heq, ha1.2.1, ha3.2.1, ha1.2.2.1]
      have hmul1 : (Q.b₃ - Q.a₁) * (Q.b₁ - 1) = (Q.b₁ - Q.a₃) * (1 - Q.a₁) := by linear_combination h0
      have hmul2 : (Q.b₃ - Q.a₁) * (1 - Q.a₃) = (Q.b₁ - Q.a₃) * (Q.b₃ - 1) := by linear_combination -h0
      have hred1 : p₂ * (Q.b₁ - 1) = z₂ * (1 - Q.a₁) := by
        have h1 : gT * (p₂ * (Q.b₁ - 1)) = gT * (z₂ * (1 - Q.a₁)) := by
          linear_combination hmul1 - (Q.b₁ - 1) * hredT.2.2.2.2.2.2.2.1 + (1 - Q.a₁) * hredT.2.2.2.2.2.2.2.2.1
        exact mul_left_cancel₀ (by linarith only [hredT.1]) h1
      have hred2 : p₂ * (1 - Q.a₃) = z₂ * (Q.b₃ - 1) := by
        have h1 : gT * (p₂ * (1 - Q.a₃)) = gT * (z₂ * (Q.b₃ - 1)) := by
          linear_combination hmul2 - (1 - Q.a₃) * hredT.2.2.2.2.2.2.2.1 + (Q.b₃ - 1) * hredT.2.2.2.2.2.2.2.2.1
        exact mul_left_cancel₀ (by linarith only [hredT.1]) h1
      have hcop' : IsCoprime p₂ z₂ := Int.isCoprime_iff_gcd_eq_one.mpr hredT.2.2.2.2.2.2.1
      have hp2_le : p₂ ≤ Q.b₃ - 1 := Int.le_of_dvd (by omega) (hcop'.dvd_of_dvd_mul_left ⟨1 - Q.a₃, by linarith only [hred2]⟩)
      have hz2_le : z₂ ≤ Q.b₁ - 1 := Int.le_of_dvd (by omega) (hcop'.symm.dvd_of_dvd_mul_left ⟨1 - Q.a₁, by linarith only [hred1]⟩)
      exact hsmallT ⟨by omega, by omega⟩
    · exact hlt1
  have hXB_or_ZB : (n : ℤ) + 1 ≤ Q.b₄ - Q.a₂ ∨ (n : ℤ) + 1 ≤ Q.b₂ - Q.a₄ := by
    have hp_le : p₁ ≤ Q.b₄ - Q.a₂ := by nlinarith only [hredB.1, hredB.2.2.2.2.1, hredB.2.2.2.2.2.2.2.1]
    have hz_le : z₁ ≤ Q.b₂ - Q.a₄ := by nlinarith only [hredB.1, hredB.2.2.2.2.2.1, hredB.2.2.2.2.2.2.2.2.1]
    by_contra h; omega
  have hXT_or_ZT : (n : ℤ) + 1 ≤ Q.b₃ - Q.a₁ ∨ (n : ℤ) + 1 ≤ Q.b₁ - Q.a₃ := by
    have hp_le : p₂ ≤ Q.b₃ - Q.a₁ := by nlinarith only [hredT.1, hredT.2.2.2.2.1, hredT.2.2.2.2.2.2.2.1]
    have hz_le : z₂ ≤ Q.b₁ - Q.a₃ := by nlinarith only [hredT.1, hredT.2.2.2.2.2.1, hredT.2.2.2.2.2.2.2.2.1]
    by_contra h; omega
  have hxb_lt_xt : Q.xB < Q.xT := by
    unfold EmptyQuadV.xB EmptyQuadV.xT
    rw [div_lt_div_iff₀ hd.1 hd.2.1]
    have : (Q.b₄ - Q.a₂) * ((Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃)) <
        (Q.b₃ - Q.a₁) * ((Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄)) := by linarith
    exact_mod_cast this
  have hL3_gt_yB : Q.yB < Q.L3 Q.xB := by
    have : (Q.L3 Q.xB - Q.L4 Q.xB) - (Q.L3 Q.xL - Q.L4 Q.xL) =
        (((Q.b₁ - Q.a₁ : ℤ) : ℝ) + ((Q.b₄ - Q.a₄ : ℤ) : ℝ)) * (Q.xB - Q.xL) := by
      unfold EmptyQuadV.L3 EmptyQuadV.L4; ring
    rw [hv.1.2, hv.2.2.1.1, hv.2.2.1.2] at this; nlinarith [hxo.1]
  have hL3_at_xB : 0 < (Q.b₂ - Q.a₄) * (Q.a₁ - Q.a₂) + (Q.b₄ - Q.a₂) * (Q.b₁ - Q.b₂) := by
    have hdiff : Q.L3 Q.xB - Q.R3 Q.xB =
        (((Q.b₂ - Q.a₄) * (Q.a₁ - Q.a₂) + (Q.b₄ - Q.a₂) * (Q.b₁ - Q.b₂) : ℤ) : ℝ) /
          (((Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄) : ℤ) : ℝ) := by
      unfold EmptyQuadV.L3 EmptyQuadV.R3 EmptyQuadV.xB
      have hne := ne_of_gt hd.1
      push_cast at hne ⊢; field_simp [hne]; ring
    have hpos : 0 < Q.L3 Q.xB - Q.R3 Q.xB := by rw [hv.1.1]; linarith
    rw [hdiff, div_pos_iff_of_pos_right hd.1] at hpos
    exact_mod_cast hpos
  have hL3_at_xT : 0 < (Q.b₁ - Q.a₃) * (Q.a₁ - Q.a₂) + (Q.b₃ - Q.a₁) * (Q.b₁ - Q.b₂) := by
    have hR3_lt_yT : Q.R3 Q.xT < Q.yT := by
      have : (Q.R4 Q.xT - Q.R3 Q.xT) - (Q.R4 Q.xR - Q.R3 Q.xR) =
          (((Q.b₂ - Q.a₂ : ℤ) : ℝ) + ((Q.b₃ - Q.a₃ : ℤ) : ℝ)) * (Q.xR - Q.xT) := by
        unfold EmptyQuadV.R4 EmptyQuadV.R3; ring
      rw [hv.2.1.2, hv.2.2.2.1, hv.2.2.2.2] at this; nlinarith [hxo.2.2.2]
    have hdiff : Q.L3 Q.xT - Q.R3 Q.xT =
        (((Q.b₁ - Q.a₃) * (Q.a₁ - Q.a₂) + (Q.b₃ - Q.a₁) * (Q.b₁ - Q.b₂) : ℤ) : ℝ) /
          (((Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) : ℤ) : ℝ) := by
      unfold EmptyQuadV.L3 EmptyQuadV.R3 EmptyQuadV.xT
      have hne := ne_of_gt hd.2.1
      push_cast at hne ⊢; field_simp [hne]; ring
    have hpos : 0 < Q.L3 Q.xT - Q.R3 Q.xT := by rw [hv.2.1.1]; linarith
    rw [hdiff, div_pos_iff_of_pos_right hd.2.1] at hpos
    exact_mod_cast hpos
  have hkill_G4 : ∀ (Q' : EmptyQuadV n),
      (Q'.b₄ - Q'.a₂) * (Q'.b₁ - Q'.a₃) < (Q'.b₃ - Q'.a₁) * (Q'.b₂ - Q'.a₄) →
      -(n : ℤ) ≤ Q'.b₁ - (Q'.b₂ - Q'.a₄) → Q'.b₁ - (Q'.b₂ - Q'.a₄) ≤ 0 →
      1 ≤ Q'.a₁ + (Q'.b₄ - Q'.a₂) → Q'.a₁ + (Q'.b₄ - Q'.a₂) ≤ (n : ℤ) + 1 → False := by
    intro Q' hlt' h1 h2 h3 h4
    have hd' := Q'.den_pos; have hv' := Q'.vert_eqs; have hxo' := Q'.x_order
    rcases Q'.d_pos with ⟨hd1', _, hd3', hd4'⟩
    have hxb_lt' : Q'.xB < Q'.xT := by
      unfold EmptyQuadV.xB EmptyQuadV.xT; rw [div_lt_div_iff₀ hd'.1 hd'.2.1]
      have : (Q'.b₄ - Q'.a₂) * ((Q'.b₃ - Q'.a₁) + (Q'.b₁ - Q'.a₃)) <
          (Q'.b₃ - Q'.a₁) * ((Q'.b₄ - Q'.a₂) + (Q'.b₂ - Q'.a₄)) := by linarith
      exact_mod_cast this
    have hL3_gt' : Q'.yB < Q'.L3 Q'.xB := by
      have h : (Q'.L3 Q'.xB - Q'.L4 Q'.xB) - (Q'.L3 Q'.xL - Q'.L4 Q'.xL) =
          (((Q'.b₁ - Q'.a₁ : ℤ) : ℝ) + ((Q'.b₄ - Q'.a₄ : ℤ) : ℝ)) * (Q'.xB - Q'.xL) := by
        unfold EmptyQuadV.L3 EmptyQuadV.L4; ring
      rw [hv'.1.2, hv'.2.2.1.1, hv'.2.2.1.2] at h; nlinarith only [h, hd1', hd4', hxo'.1]
    have hL3_lt_R4' : Q'.L3 Q'.xB < Q'.R4 Q'.xB := by
      have h : (Q'.R4 Q'.xB - Q'.L3 Q'.xB) - (Q'.R4 Q'.xT - Q'.L3 Q'.xT) =
          (((Q'.b₁ - Q'.a₁ : ℤ) : ℝ) + ((Q'.b₃ - Q'.a₃ : ℤ) : ℝ)) * (Q'.xT - Q'.xB) := by
        unfold EmptyQuadV.R4 EmptyQuadV.L3; ring
      rw [hv'.2.1.1, hv'.2.1.2] at h; nlinarith only [h, hd1', hd3', hxb_lt']
    have hL3_lt_yT' : Q'.L3 Q'.xB < Q'.yT := by
      have h : Q'.L3 Q'.xT - Q'.L3 Q'.xB = ((Q'.b₁ - Q'.a₁ : ℤ) : ℝ) * (Q'.xT - Q'.xB) := by unfold EmptyQuadV.L3; ring
      rw [hv'.2.1.1] at h; nlinarith only [h, hd1', hxb_lt']
    have hyB_nn' : 0 ≤ Q'.yB := div_nonneg (by exact_mod_cast Q'.yB_nonneg) (le_of_lt hd'.1)
    have hyT_le1' : Q'.yT ≤ 1 := by unfold EmptyQuadV.yT; rw [div_le_one hd'.2.1]; exact_mod_cast Q'.yT_le_one
    set aG := Q'.b₁ - (Q'.b₂ - Q'.a₄)
    set bG := Q'.a₁ + (Q'.b₄ - Q'.a₂)
    have hG4_eq : Q'.L3 Q'.xB = (bG : ℝ) - ((bG - aG : ℤ) : ℝ) * Q'.xB := by
      unfold EmptyQuadV.L3 EmptyQuadV.xB
      have hne := ne_of_gt hd'.1
      dsimp [aG, bG]; push_cast at hne ⊢; field_simp [hne]; ring
    exact Q'.no_F4_crossing_L3 aG bG h1 h2 h3 h4
      Q'.xB (Q'.L3 Q'.xB) Q'.x_bounds.1.1 Q'.x_bounds.1.2 (lt_of_le_of_lt hyB_nn' hL3_gt')
      (lt_of_lt_of_le hL3_lt_yT' hyT_le1') rfl
      (by rw [hv'.1.1]; exact hL3_gt') (by rw [hv'.1.2]; exact hL3_gt') hL3_lt_R4' hG4_eq
  rcases sublemma_3_2_G4_or_H4_valid n Q.a₁ Q.b₁ Q.a₂ Q.b₂ Q.a₃ Q.b₃ Q.a₄ Q.b₄ Q.hn
    ha1.1 ha1.2.1 ha1.2.2.1 ha1.2.2.2.1
    ha2.1 ha2.2.1 ha2.2.2.1 ha2.2.2.2.1
    ha3.1 ha3.2.1 ha3.2.2.1 ha3.2.2.2.1
    ha4.1 ha4.2.1 ha4.2.2.1 ha4.2.2.2.1
    hXB_or_ZB hXT_or_ZT hyB_pos hyT_lt1 hlt hL3_at_xB hL3_at_xT with hG4 | hH4
  · exact hkill_G4 Q hlt hG4.1 hG4.2.1 hG4.2.2.1 hG4.2.2.2
  · apply hkill_G4 Q.rot180
    · dsimp [EmptyQuadV.rot180]
      have : (1 - Q.a₃ - (1 - Q.b₁)) * (1 - Q.a₂ - (1 - Q.b₄)) -
          (1 - Q.a₄ - (1 - Q.b₂)) * (1 - Q.a₁ - (1 - Q.b₃)) =
          (Q.b₄ - Q.a₂) * (Q.b₁ - Q.a₃) - (Q.b₃ - Q.a₁) * (Q.b₂ - Q.a₄) := by ring
      linarith
    all_goals dsimp [EmptyQuadV.rot180]; omega

theorem EmptyQuadV.xB_eq_xT {n : ℕ} (Q : EmptyQuadV n) :
    (Q.b₄ - Q.a₂) * (Q.b₁ - Q.a₃) = (Q.b₃ - Q.a₁) * (Q.b₂ - Q.a₄) := by
  rcases lt_trichotomy ((Q.b₄ - Q.a₂) * (Q.b₁ - Q.a₃)) ((Q.b₃ - Q.a₁) * (Q.b₂ - Q.a₄)) with hlt | heq | hgt
  · exact absurd hlt Q.not_xB_lt_xT
  · exact heq
  · exfalso
    apply Q.reflectX.not_xB_lt_xT
    dsimp [EmptyQuadV.reflectX]
    linarith

private lemma EmptyQuadV.max_L3_of_aligned {n : ℕ} (Q : EmptyQuadV n) (p z k : ℤ)
    (hp1 : 1 ≤ p) (hz1 : 1 ≤ z) (hk0 : 0 ≤ k) (hkq : k + 1 ≤ p + z)
    (hxB : Q.xB = (p : ℝ) / ((p + z : ℤ) : ℝ))
    (hxT : Q.xT = (p : ℝ) / ((p + z : ℤ) : ℝ))
    (hyB : Q.yB = (k : ℝ) / ((p + z : ℤ) : ℝ))
    (hyT : Q.yT = ((k + 1 : ℤ) : ℝ) / ((p + z : ℤ) : ℝ))
    (hinc : (Q.b₁ - Q.a₁) * p + Q.a₁ * (p + z) = k + 1) :
    Q.a₁ - p ≤ -(n : ℤ) - 1 ∨ (n : ℤ) + 2 ≤ Q.b₁ + z := by
  have ha1 := Q.ha₁
  by_contra hbad
  have ha_v : -(n : ℤ) ≤ Q.a₁ - p := by omega
  have ha_0 : Q.a₁ - p ≤ 0 := by omega
  have hb_1 : 1 ≤ Q.b₁ + z := by omega
  have hb_v : Q.b₁ + z ≤ (n : ℤ) + 1 := by omega
  set a' := Q.a₁ - p
  set b' := Q.b₁ + z
  have hq_pos : (0 : ℝ) < ((p + z : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < p + z by omega)
  have hline_at_xT : ((b' - a' : ℤ) : ℝ) * Q.xT + (a' : ℝ) = Q.yT := by
    rw [hxT, hyT]
    have hinc_r : (((Q.b₁ - Q.a₁ : ℤ) : ℝ) * (p : ℝ) + (Q.a₁ : ℝ) * ((p + z : ℤ) : ℝ)) = ((k + 1 : ℤ) : ℝ) := by
      exact_mod_cast hinc
    dsimp [a', b']; push_cast at hinc_r ⊢; field_simp [ne_of_gt hq_pos]; linarith
  have hv := Q.vert_eqs
  have hxb_xt : Q.xB = Q.xT := by rw [hxB, hxT]
  have hyB_lt_yT : Q.yB < Q.yT := by
    rw [hyB, hyT, div_lt_div_iff_of_pos_right hq_pos]; push_cast; linarith
  have hR3_lt : Q.R3 Q.xT < Q.yT := by rw [← hxb_xt, hv.1.1]; exact hyB_lt_yT
  have hL4_lt : Q.L4 Q.xT < Q.yT := by rw [← hxb_xt, hv.1.2]; exact hyB_lt_yT
  rcases Q.d_pos with ⟨hd1, hd2, hd3, hd4⟩
  have hdF : (0 : ℝ) < ((b' - a' : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < b' - a' by dsimp [a', b']; omega)
  have hslope_gt : ((Q.b₁ - Q.a₁ : ℤ) : ℝ) < ((b' - a' : ℤ) : ℝ) := by
    exact_mod_cast (show Q.b₁ - Q.a₁ < b' - a' by dsimp [a', b']; omega)
  have hyT_pos : 0 < Q.yT := by rw [hyT]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < k + 1 by omega)) hq_pos
  have hyT_le1 : Q.yT ≤ 1 := by rw [hyT, div_le_one hq_pos]; exact_mod_cast hkq
  set M : ℝ := ((b' - a' : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ) + ((Q.b₄ - Q.a₄ : ℤ) : ℝ) + 1
  have hM : 0 < M := by positivity
  have h2M : 0 < 2 * M := by linarith
  set ε : ℝ := min (Q.xT / 2) (min (Q.yT / (2 * M)) (min ((Q.yT - Q.R3 Q.xT) / (2 * M))
    ((Q.yT - Q.L4 Q.xT) / (2 * M))))
  have hε : 0 < ε := by
    apply lt_min (by linarith [Q.x_bounds.2.1.1])
    apply lt_min (div_pos hyT_pos h2M)
    apply lt_min (div_pos (by linarith) h2M) (div_pos (by linarith) h2M)
  set x' := Q.xT - ε
  set y' := ((b' - a' : ℤ) : ℝ) * x' + (a' : ℝ)
  have hy'_eq : y' = Q.yT - ((b' - a' : ℤ) : ℝ) * ε := by dsimp [y', x']; linarith
  have hε1 : ε ≤ Q.xT / 2 := min_le_left _ _
  have hε2 : ε * M ≤ Q.yT / 2 := by
    have h : ε ≤ Q.yT / (2 * M) := le_trans (min_le_right _ _) (min_le_left _ _)
    have := (le_div_iff₀ h2M).mp h; linarith
  have hε3 : ε * M ≤ (Q.yT - Q.R3 Q.xT) / 2 := by
    have h : ε ≤ (Q.yT - Q.R3 Q.xT) / (2 * M) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have := (le_div_iff₀ h2M).mp h; linarith
  have hε4 : ε * M ≤ (Q.yT - Q.L4 Q.xT) / 2 := by
    have h : ε ≤ (Q.yT - Q.L4 Q.xT) / (2 * M) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have := (le_div_iff₀ h2M).mp h; linarith
  have hdFε : ((b' - a' : ℤ) : ℝ) * ε ≤ ε * M := by
    have hle : ((b' - a' : ℤ) : ℝ) ≤ M := by dsimp [M]; linarith
    nlinarith only [hle, hε]
  have hdF4ε : (((b' - a' : ℤ) : ℝ) + ((Q.b₄ - Q.a₄ : ℤ) : ℝ)) * ε ≤ ε * M := by
    have hle : ((b' - a' : ℤ) : ℝ) + ((Q.b₄ - Q.a₄ : ℤ) : ℝ) ≤ M := by dsimp [M]; linarith
    nlinarith only [hle, hε]
  have hdFε_pos : 0 < ((b' - a' : ℤ) : ℝ) * ε := mul_pos hdF hε
  have hd2ε_pos : 0 < ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ε := mul_pos hd2 hε
  have hd3ε_pos : 0 < ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * ε := mul_pos hd3 hε
  refine Q.hempty_F3 a' b' ha_v ha_0 hb_1 hb_v x' y' (by linarith [Q.x_bounds.2.1.1])
    (by linarith [Q.x_bounds.2.1.2]) ?_ ?_ ?_ ?_ ?_ ?_ rfl
  · rw [hy'_eq]; linarith
  · rw [hy'_eq]; linarith
  · change y' < Q.L3 x'
    have hL3' : Q.L3 x' = Q.L3 Q.xT - ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.L3; ring
    have hdiff : ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * ε < ((b' - a' : ℤ) : ℝ) * ε := mul_lt_mul_of_pos_right hslope_gt hε
    rw [hy'_eq, hL3', hv.2.1.1]; linarith
  · change Q.R3 x' < y'
    have hR3' : Q.R3 x' = Q.R3 Q.xT - ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.R3; ring
    rw [hy'_eq, hR3']; linarith
  · change Q.L4 x' < y'
    have hL4' : Q.L4 x' = Q.L4 Q.xT + ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.L4; ring
    rw [hy'_eq, hL4']; linarith
  · change y' < Q.R4 x'
    have hR4' : Q.R4 x' = Q.R4 Q.xT + ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * ε := by unfold EmptyQuadV.R4; ring
    rw [hy'_eq, hR4', hv.2.1.2]; linarith

private lemma EmptyQuadV.rot180_xy {n : ℕ} (Q : EmptyQuadV n) :
    Q.rot180.xB = 1 - Q.xT ∧ Q.rot180.xT = 1 - Q.xB ∧
    Q.rot180.yB = 1 - Q.yT ∧ Q.rot180.yT = 1 - Q.yB := by
  have hd := Q.den_pos
  have h1 : (((Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.1
  have h2 : (((Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.2.1
  push_cast at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp only [EmptyQuadV.xB, EmptyQuadV.xT, EmptyQuadV.yB, EmptyQuadV.yT, EmptyQuadV.rot180]
  all_goals push_cast
  · have h2' : (1 : ℝ) - Q.a₃ - (1 - Q.b₁) + (1 - Q.a₁ - (1 - Q.b₃)) ≠ 0 := fun h0 => h2 (by linarith)
    field_simp [h2, h2']; ring
  · have h1' : (1 : ℝ) - Q.a₄ - (1 - Q.b₂) + (1 - Q.a₂ - (1 - Q.b₄)) ≠ 0 := fun h0 => h1 (by linarith)
    field_simp [h1, h1']; ring
  · have h2' : (1 : ℝ) - Q.a₃ - (1 - Q.b₁) + (1 - Q.a₁ - (1 - Q.b₃)) ≠ 0 := fun h0 => h2 (by linarith)
    field_simp [h2, h2']; ring
  · have h1' : (1 : ℝ) - Q.a₄ - (1 - Q.b₂) + (1 - Q.a₂ - (1 - Q.b₄)) ≠ 0 := fun h0 => h1 (by linarith)
    field_simp [h1, h1']; ring

private lemma EmptyQuadV.reflectX_xy {n : ℕ} (Q : EmptyQuadV n) :
    Q.reflectX.xB = 1 - Q.xB ∧ Q.reflectX.xT = 1 - Q.xT ∧
    Q.reflectX.yB = Q.yB ∧ Q.reflectX.yT = Q.yT := by
  have hd := Q.den_pos
  have h1 : (((Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.1
  have h2 : (((Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) : ℤ) : ℝ) ≠ 0 := ne_of_gt hd.2.1
  push_cast at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp only [EmptyQuadV.xB, EmptyQuadV.xT, EmptyQuadV.yB, EmptyQuadV.yT, EmptyQuadV.reflectX]
  all_goals push_cast
  · have h1' : (Q.b₂ : ℝ) - Q.a₄ + (Q.b₄ - Q.a₂) ≠ 0 := fun h0 => h1 (by linarith)
    field_simp [h1, h1']; ring
  · have h2' : (Q.b₁ : ℝ) - Q.a₃ + (Q.b₃ - Q.a₁) ≠ 0 := fun h0 => h2 (by linarith)
    field_simp [h2, h2']; ring
  · have h1' : (Q.b₂ : ℝ) - Q.a₄ + (Q.b₄ - Q.a₂) ≠ 0 := fun h0 => h1 (by linarith)
    field_simp [h1, h1']; ring
  · have h2' : (Q.b₁ : ℝ) - Q.a₃ + (Q.b₃ - Q.a₁) ≠ 0 := fun h0 => h2 (by linarith)
    field_simp [h2, h2']; ring

theorem EmptyQuadV.diamond_structure {n : ℕ} (Q : EmptyQuadV n) :
    ∃ p q k : ℤ,
      1 ≤ p ∧ p ≤ 2 * (n : ℤ) + 1 ∧
      1 ≤ q - p ∧ q - p ≤ 2 * (n : ℤ) + 1 ∧
      Int.gcd p q = 1 ∧
      0 ≤ k ∧ k ≤ q - 1 ∧
      (Q.b₁ - Q.a₁) * p + Q.a₁ * q = k + 1 ∧
      (Q.b₂ - Q.a₂) * p + Q.a₂ * q = k ∧
      (Q.b₄ - Q.a₄) * p + k = Q.b₄ * q ∧
      (Q.b₃ - Q.a₃) * p + (k + 1) = Q.b₃ * q ∧
      (Q.a₁ - p ≤ -(n : ℤ) - 1 ∨ (n : ℤ) + 2 ≤ Q.b₁ + (q - p)) ∧
      (Q.a₂ - p ≤ -(n : ℤ) - 1 ∨ (n : ℤ) + 2 ≤ Q.b₂ + (q - p)) ∧
      (Q.a₄ - (q - p) ≤ -(n : ℤ) - 1 ∨ (n : ℤ) + 2 ≤ Q.b₄ + p) ∧
      (Q.a₃ - (q - p) ≤ -(n : ℤ) - 1 ∨ (n : ℤ) + 2 ≤ Q.b₃ + p) := by
  have ha1 := Q.ha₁; have ha2 := Q.ha₂; have ha3 := Q.ha₃; have ha4 := Q.ha₄
  have hredB := intersection_reduced Q.a₂ Q.b₂ Q.a₄ Q.b₄ (by omega) (by omega)
  have hredT := intersection_reduced Q.a₁ Q.b₁ Q.a₃ Q.b₃ (by omega) (by omega)
  set gB : ℤ := (Int.gcd (Q.b₄ - Q.a₂) (Q.b₂ - Q.a₄) : ℤ)
  set p : ℤ := (Q.b₄ - Q.a₂) / gB
  set z : ℤ := (Q.b₂ - Q.a₄) / gB
  set k₁ : ℤ := (Q.b₂ * Q.b₄ - Q.a₂ * Q.a₄) / gB
  set gT : ℤ := (Int.gcd (Q.b₃ - Q.a₁) (Q.b₁ - Q.a₃) : ℤ)
  set p₂ : ℤ := (Q.b₃ - Q.a₁) / gT
  set z₂ : ℤ := (Q.b₁ - Q.a₃) / gT
  set k₂ : ℤ := (Q.b₁ * Q.b₃ - Q.a₁ * Q.a₃) / gT
  set q : ℤ := p + z
  have hpz_cross : p * z₂ = p₂ * z := by
    have hmul : gB * gT * (p * z₂) = gB * gT * (p₂ * z) := by
      have h1 := hredB.2.2.2.2.2.2.2.1
      have h2 := hredB.2.2.2.2.2.2.2.2.1
      have h3 := hredT.2.2.2.2.2.2.2.1
      have h4 := hredT.2.2.2.2.2.2.2.2.1
      have hxeq := Q.xB_eq_xT
      have : (gB * p) * (gT * z₂) = (gT * p₂) * (gB * z) := by rw [← h1, ← h2, ← h3, ← h4]; exact hxeq
      linarith
    exact mul_left_cancel₀ (by nlinarith [hredB.1, hredT.1]) hmul
  have hp_eq : p = p₂ := by
    have hc1 : IsCoprime p z := Int.isCoprime_iff_gcd_eq_one.mpr hredB.2.2.2.2.2.2.1
    have hc2 : IsCoprime p₂ z₂ := Int.isCoprime_iff_gcd_eq_one.mpr hredT.2.2.2.2.2.2.1
    have hle1 : p ≤ p₂ := Int.le_of_dvd (by linarith [hredT.2.2.2.2.1]) (hc1.dvd_of_dvd_mul_right ⟨z₂, by linarith⟩)
    have hle2 : p₂ ≤ p := Int.le_of_dvd (by linarith [hredB.2.2.2.2.1]) (hc2.dvd_of_dvd_mul_right ⟨z, by linarith⟩)
    omega
  have hz_eq : z = z₂ := by
    have : p * z₂ = p * z := by rw [← hp_eq] at hpz_cross; linarith
    exact (mul_left_cancel₀ (by linarith [hredB.2.2.2.2.1]) this).symm
  have hcop_pq : Int.gcd p q = 1 := by
    rcases Int.isCoprime_iff_gcd_eq_one.mpr hredB.2.2.2.2.2.2.1 with ⟨x, y, hxy⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp ⟨x - y, y, by dsimp [q]; linear_combination hxy⟩
  have hp_bd : p ≤ 2 * (n : ℤ) + 1 := by
    have : p ≤ Q.b₄ - Q.a₂ := by nlinarith only [hredB.1, hredB.2.2.2.2.1, hredB.2.2.2.2.2.2.2.1]
    omega
  have hz_bd : z ≤ 2 * (n : ℤ) + 1 := by
    have : z ≤ Q.b₂ - Q.a₄ := by nlinarith only [hredB.1, hredB.2.2.2.2.2.1, hredB.2.2.2.2.2.2.2.2.1]
    omega
  have hT_X : Q.b₃ - Q.a₁ = gT * p := by
    have h1 : Q.b₃ - Q.a₁ = gT * p₂ := hredT.2.2.2.2.2.2.2.1
    rw [← hp_eq] at h1; exact h1
  have hT_Z : Q.b₁ - Q.a₃ = gT * z := by
    have h2 : Q.b₁ - Q.a₃ = gT * z₂ := hredT.2.2.2.2.2.2.2.2.1
    rw [← hz_eq] at h2; exact h2
  have hinc_R3 : (Q.b₂ - Q.a₂) * p + Q.a₂ * q = k₁ := by
    have hmul : gB * ((Q.b₂ - Q.a₂) * p + Q.a₂ * q) = gB * k₁ := by
      have h1 : Q.b₄ - Q.a₂ = gB * p := hredB.2.2.2.2.2.2.2.1
      have h2 : Q.b₂ - Q.a₄ = gB * z := hredB.2.2.2.2.2.2.2.2.1
      have h3 : k₁ * gB = Q.b₂ * Q.b₄ - Q.a₂ * Q.a₄ := hredB.2.2.2.2.2.2.2.2.2
      dsimp [q]; linear_combination Q.b₂ * h1.symm + Q.a₂ * h2.symm - h3
    exact mul_left_cancel₀ (by linarith only [hredB.1]) hmul
  have hinc_L4 : (Q.b₄ - Q.a₄) * p + k₁ = Q.b₄ * q := by
    have hmul : gB * ((Q.b₄ - Q.a₄) * p + k₁) = gB * (Q.b₄ * q) := by
      have h1 : Q.b₄ - Q.a₂ = gB * p := hredB.2.2.2.2.2.2.2.1
      have h2 : Q.b₂ - Q.a₄ = gB * z := hredB.2.2.2.2.2.2.2.2.1
      have h3 : k₁ * gB = Q.b₂ * Q.b₄ - Q.a₂ * Q.a₄ := hredB.2.2.2.2.2.2.2.2.2
      dsimp [q]; linear_combination -Q.a₄ * h1.symm - Q.b₄ * h2.symm + h3
    exact mul_left_cancel₀ (by linarith only [hredB.1]) hmul
  have hinc_L3 : (Q.b₁ - Q.a₁) * p + Q.a₁ * q = k₂ := by
    have hmul : gT * ((Q.b₁ - Q.a₁) * p + Q.a₁ * q) = gT * k₂ := by
      have h3 : k₂ * gT = Q.b₁ * Q.b₃ - Q.a₁ * Q.a₃ := hredT.2.2.2.2.2.2.2.2.2
      dsimp [q]; linear_combination Q.b₁ * hT_X.symm + Q.a₁ * hT_Z.symm - h3
    exact mul_left_cancel₀ (by linarith only [hredT.1]) hmul
  have hinc_R4 : (Q.b₃ - Q.a₃) * p + k₂ = Q.b₃ * q := by
    have hmul : gT * ((Q.b₃ - Q.a₃) * p + k₂) = gT * (Q.b₃ * q) := by
      have h3 : k₂ * gT = Q.b₁ * Q.b₃ - Q.a₁ * Q.a₃ := hredT.2.2.2.2.2.2.2.2.2
      dsimp [q]; linear_combination -Q.a₃ * hT_X.symm - Q.b₃ * hT_Z.symm + h3
    exact mul_left_cancel₀ (by linarith only [hredT.1]) hmul
  have hk1_nn : 0 ≤ k₁ := by
    have h : 0 ≤ k₁ * gB := by rw [hredB.2.2.2.2.2.2.2.2.2]; exact Q.yB_nonneg
    nlinarith only [h, hredB.1]
  have hk2_leq : k₂ ≤ q := by
    have h1 := Q.yT_le_one
    have h3 : k₂ * gT = Q.b₁ * Q.b₃ - Q.a₁ * Q.a₃ := hredT.2.2.2.2.2.2.2.2.2
    have h2 : k₂ * gT ≤ q * gT := by dsimp [q]; linarith only [h1, hT_X, hT_Z, h3]
    nlinarith only [h2, hredT.1]
  have hv := Q.vert_eqs
  have hxo := Q.x_order
  have hgB0 : (gB : ℝ) ≠ 0 := by exact_mod_cast (show gB ≠ 0 by linarith only [hredB.1])
  have hgT0 : (gT : ℝ) ≠ 0 := by exact_mod_cast (show gT ≠ 0 by linarith only [hredT.1])
  have hdenB_eq : (Q.b₄ - Q.a₂) + (Q.b₂ - Q.a₄) = gB * q := by dsimp [q]; linarith only [hredB.2.2.2.2.2.2.2.1, hredB.2.2.2.2.2.2.2.2.1]
  have hdenT_eq : (Q.b₃ - Q.a₁) + (Q.b₁ - Q.a₃) = gT * q := by dsimp [q]; linarith only [hT_X, hT_Z]
  have hxB_eq : Q.xB = (p : ℝ) / (q : ℝ) := by
    unfold EmptyQuadV.xB
    have h1 : Q.b₄ - Q.a₂ = gB * p := hredB.2.2.2.2.2.2.2.1
    rw [hdenB_eq, h1]; push_cast; field_simp [hgB0]
  have hxT_eq : Q.xT = (p : ℝ) / (q : ℝ) := by
    unfold EmptyQuadV.xT
    rw [hdenT_eq, hT_X]; push_cast; field_simp [hgT0]
  have hyB_eq : Q.yB = (k₁ : ℝ) / (q : ℝ) := by
    unfold EmptyQuadV.yB
    have h1 : Q.b₂ * Q.b₄ - Q.a₂ * Q.a₄ = k₁ * gB := hredB.2.2.2.2.2.2.2.2.2.symm
    rw [hdenB_eq, h1]; push_cast; field_simp [hgB0]
  have hyT_eq : Q.yT = (k₂ : ℝ) / (q : ℝ) := by
    unfold EmptyQuadV.yT
    have h1 : Q.b₁ * Q.b₃ - Q.a₁ * Q.a₃ = k₂ * gT := hredT.2.2.2.2.2.2.2.2.2.symm
    rw [hdenT_eq, h1]; push_cast; field_simp [hgT0]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show (0 : ℤ) < q by linarith [hredB.2.2.2.2.1, hredB.2.2.2.2.2.1])
  have hk1_lt_k2 : k₁ < k₂ := by
    rcases Q.d_pos with ⟨hd1, _, _, hd4⟩
    have hyB_lt_yT : Q.yB < Q.yT := by
      have : (Q.L3 Q.xB - Q.L4 Q.xB) - (Q.L3 Q.xL - Q.L4 Q.xL) =
          (((Q.b₁ - Q.a₁ : ℤ) : ℝ) + ((Q.b₄ - Q.a₄ : ℤ) : ℝ)) * (Q.xB - Q.xL) := by
        unfold EmptyQuadV.L3 EmptyQuadV.L4; ring
      have hxb_xt : Q.xB = Q.xT := by rw [hxB_eq, hxT_eq]
      rw [hv.1.2, hv.2.2.1.1, hv.2.2.1.2, hxb_xt, hv.2.1.1] at this
      nlinarith [hxo.1]
    rw [hyB_eq, hyT_eq, div_lt_div_iff_of_pos_right hq_pos] at hyB_lt_yT
    exact_mod_cast hyB_lt_yT
  have hk2_eq : k₂ = k₁ + 1 := by
    by_contra hne
    have hge : k₁ + 2 ≤ k₂ := by omega
    have hcov := complete_coverage_F3_or_F4 n p z (k₁ + 1) Q.hn hredB.2.2.2.2.1 hp_bd
      hredB.2.2.2.2.2.1 hz_bd hredB.2.2.2.2.2.2.1 (by omega) (by omega)
    set x0 : ℝ := (p : ℝ) / (q : ℝ)
    set y0 : ℝ := ((k₁ + 1 : ℤ) : ℝ) / (q : ℝ)
    have hx0_0 : 0 < x0 := by rw [← hxB_eq]; exact Q.x_bounds.1.1
    have hx0_1 : x0 < 1 := by rw [← hxB_eq]; exact Q.x_bounds.1.2
    have hy0_0 : 0 < y0 := div_pos (by exact_mod_cast (show (0 : ℤ) < k₁ + 1 by omega)) hq_pos
    have hy0_1 : y0 < 1 := by
      dsimp [y0]; rw [div_lt_one hq_pos]; exact_mod_cast (show k₁ + 1 < q by omega)
    have hL3_gt : y0 < Q.L3 x0 := by
      rw [← hxT_eq, hv.2.1.1, hyT_eq]; dsimp [y0]; rw [div_lt_div_iff_of_pos_right hq_pos]
      exact_mod_cast (show k₁ + 1 < k₂ by omega)
    have hR4_gt : y0 < Q.R4 x0 := by
      rw [← hxT_eq, hv.2.1.2, hyT_eq]; dsimp [y0]; rw [div_lt_div_iff_of_pos_right hq_pos]
      exact_mod_cast (show k₁ + 1 < k₂ by omega)
    have hR3_lt : Q.R3 x0 < y0 := by
      rw [← hxB_eq, hv.1.1, hyB_eq]; dsimp [y0]; rw [div_lt_div_iff_of_pos_right hq_pos]
      exact_mod_cast (show k₁ < k₁ + 1 by omega)
    have hL4_lt : Q.L4 x0 < y0 := by
      rw [← hxB_eq, hv.1.2, hyB_eq]; dsimp [y0]; rw [div_lt_div_iff_of_pos_right hq_pos]
      exact_mod_cast (show k₁ < k₁ + 1 by omega)
    rcases hcov with ⟨a, b, ha1', ha2', hb1', hb2', hinc⟩ | ⟨a, b, ha1', ha2', hb1', hb2', hinc⟩
    · refine Q.hempty_F3 a b ha1' ha2' hb1' hb2' x0 y0 hx0_0 hx0_1 hy0_0 hy0_1 hL3_gt hR3_lt hL4_lt hR4_gt ?_
      dsimp [x0, y0]
      have hinc' : (z : ℝ) * (a : ℝ) + (p : ℝ) * (b : ℝ) = (k₁ : ℝ) + 1 := by exact_mod_cast hinc
      have hq' : (q : ℝ) = (p : ℝ) + (z : ℝ) := by exact_mod_cast (rfl : q = p + z)
      push_cast; field_simp [ne_of_gt hq_pos]; linear_combination -hinc' - (a : ℝ) * hq'
    · refine Q.hempty_F4 a b ha1' ha2' hb1' hb2' x0 y0 hx0_0 hx0_1 hy0_0 hy0_1 hL3_gt hR3_lt hL4_lt hR4_gt ?_
      dsimp [x0, y0]
      have hinc' : (z : ℝ) * (b : ℝ) + (p : ℝ) * (a : ℝ) = (k₁ : ℝ) + 1 := by exact_mod_cast hinc
      have hq' : (q : ℝ) = (p : ℝ) + (z : ℝ) := by exact_mod_cast (rfl : q = p + z)
      push_cast; field_simp [ne_of_gt hq_pos]; linear_combination -hinc' - (b : ℝ) * hq'
  have hq_ne : (p : ℝ) + (z : ℝ) ≠ 0 := by have h := ne_of_gt hq_pos; dsimp [q] at h; push_cast at h; exact h
  have hq_ne' : (z : ℝ) + (p : ℝ) ≠ 0 := fun h0 => hq_ne (by linarith)
  have hrot := Q.rot180_xy
  have href := Q.reflectX_xy
  have hrefr := Q.reflectX.rot180_xy
  have hmax_L3 : Q.a₁ - p ≤ -(n : ℤ) - 1 ∨ (n : ℤ) + 2 ≤ Q.b₁ + z :=
    Q.max_L3_of_aligned p z k₁ hredB.2.2.2.2.1 hredB.2.2.2.2.2.1 hk1_nn (by omega)
      hxB_eq hxT_eq hyB_eq (by rw [hyT_eq, hk2_eq]) (by rw [← hk2_eq]; exact hinc_L3)
  have hmax_R3 : Q.a₂ - p ≤ -(n : ℤ) - 1 ∨ (n : ℤ) + 2 ≤ Q.b₂ + z := by
    have h := Q.rot180.max_L3_of_aligned z p (q - k₁ - 1) hredB.2.2.2.2.2.1 hredB.2.2.2.2.1
      (by omega) (by dsimp [q]; omega)
      (by rw [hrot.1, hxT_eq]; dsimp [q]; push_cast; field_simp [hq_ne, hq_ne']; ring)
      (by rw [hrot.2.1, hxB_eq]; dsimp [q]; push_cast; field_simp [hq_ne, hq_ne']; ring)
      (by rw [hrot.2.2.1, hyT_eq, hk2_eq]; dsimp [q]; push_cast; field_simp [hq_ne, hq_ne']; ring)
      (by rw [hrot.2.2.2, hyB_eq]; dsimp [q]; push_cast; field_simp [hq_ne, hq_ne']; ring)
      (by dsimp [EmptyQuadV.rot180, q] at hinc_R3 ⊢; linarith)
    dsimp [EmptyQuadV.rot180] at h; omega
  have hmax_R4 : Q.a₃ - z ≤ -(n : ℤ) - 1 ∨ (n : ℤ) + 2 ≤ Q.b₃ + p := by
    have h := Q.reflectX.max_L3_of_aligned z p k₁ hredB.2.2.2.2.2.1 hredB.2.2.2.2.1
      hk1_nn (by dsimp [q] at hk2_leq; omega)
      (by rw [href.1, hxB_eq]; dsimp [q]; push_cast; field_simp [hq_ne, hq_ne']; ring)
      (by rw [href.2.1, hxT_eq]; dsimp [q]; push_cast; field_simp [hq_ne, hq_ne']; ring)
      (by rw [href.2.2.1, hyB_eq]; dsimp [q]; push_cast; ring)
      (by rw [href.2.2.2, hyT_eq, hk2_eq]; dsimp [q]; push_cast; ring)
      (by dsimp [EmptyQuadV.reflectX, q] at hinc_R4 ⊢; rw [hk2_eq] at hinc_R4; linarith)
    dsimp [EmptyQuadV.reflectX] at h; exact h
  have hmax_L4 : Q.a₄ - z ≤ -(n : ℤ) - 1 ∨ (n : ℤ) + 2 ≤ Q.b₄ + p := by
    have h := Q.reflectX.rot180.max_L3_of_aligned p z (q - k₁ - 1) hredB.2.2.2.2.1 hredB.2.2.2.2.2.1
      (by omega) (by dsimp [q]; omega)
      (by rw [hrefr.1, href.2.1, hxT_eq]; dsimp [q]; push_cast; field_simp [hq_ne, hq_ne']; ring)
      (by rw [hrefr.2.1, href.1, hxB_eq]; dsimp [q]; push_cast; field_simp [hq_ne, hq_ne']; ring)
      (by rw [hrefr.2.2.1, href.2.2.2, hyT_eq, hk2_eq]; dsimp [q]; push_cast; field_simp [hq_ne, hq_ne']; ring)
      (by rw [hrefr.2.2.2, href.2.2.1, hyB_eq]; dsimp [q]; push_cast; field_simp [hq_ne, hq_ne']; ring)
      (by dsimp [EmptyQuadV.reflectX, EmptyQuadV.rot180, q] at hinc_L4 ⊢; linarith)
    dsimp [EmptyQuadV.reflectX, EmptyQuadV.rot180] at h; omega
  have hqpz : q - p = z := by dsimp [q]; omega
  refine ⟨p, q, k₁, hredB.2.2.2.2.1, hp_bd, by rw [hqpz]; exact hredB.2.2.2.2.2.1, by rw [hqpz]; exact hz_bd,
    hcop_pq, hk1_nn, by omega,
    by rw [← hk2_eq]; exact hinc_L3, hinc_R3, hinc_L4, by rw [← hk2_eq]; exact hinc_R4,
    by rw [hqpz]; exact hmax_L3, by rw [hqpz]; exact hmax_R3,
    by rw [hqpz]; exact hmax_L4, by rw [hqpz]; exact hmax_R4⟩

end

end OEIS_A337641_Diamond

namespace OEIS_A337641_Extract

open OMA.S_oeis_a337641
open OEIS_A337641_Geom
open OEIS_A337641_Diamond

noncomputable section

theorem bezout_witness_F3_to_F4
    (n a₁ b₁ a₂ b₂ : ℤ) (hn : 1 ≤ n)
    (ha₁ : -n ≤ a₁) (ha₁0 : a₁ ≤ 0) (hb₁ : 1 ≤ b₁) (hb₁n : b₁ ≤ n + 1)
    (ha₂ : -n ≤ a₂) (ha₂0 : a₂ ≤ 0) (hb₂ : 1 ≤ b₂) (hb₂n : b₂ ≤ n + 1)
    (hlt_a : a₁ < a₂) (hgt_b : b₂ < b₁)
    (hy_pos : 0 < a₂ * b₁ - a₁ * b₂)
    (hy_lt1 : a₂ * b₁ - a₁ * b₂ < (a₂ - a₁) + (b₁ - b₂)) :
    ∃ a' b' : ℤ,
      -n ≤ a' ∧ a' ≤ 0 ∧ 1 ≤ b' ∧ b' ≤ n + 1 ∧
      (b₁ - b₂) * b' + (a₂ - a₁) * a' = a₂ * b₁ - a₁ * b₂ := by
  set r : ℤ := b₁ - b₂
  set s : ℤ := a₂ - a₁
  have hr : 0 < r := by omega
  have hs : 0 < s := by omega
  set g : ℤ := (Int.gcd r s : ℤ)
  have hg_pos : 0 < g := by
    have hne : Int.gcd r s ≠ 0 := by
      intro h0; have hr0 : r = 0 := (Int.gcd_eq_zero_iff.mp h0).1; omega
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
  rcases Int.gcd_dvd_left r s with ⟨r', hr'⟩
  rcases Int.gcd_dvd_right r s with ⟨s', hs'⟩
  have hr'_pos : 0 < r' := by nlinarith
  have hs'_pos : 0 < s' := by nlinarith
  have hr'_le : r' ≤ r := by nlinarith
  have hs'_le : s' ≤ s := by nlinarith
  set t₁ : ℤ := (1 - a₂ + s' - 1) / s'
  set t₂ : ℤ := (b₂ + r' - 1) / r'
  set t : ℤ := max t₁ t₂
  refine ⟨b₂ - t * r', a₂ + t * s', ?_, ?_, ?_, ?_, ?_⟩
  · have hbound1 : (t₁ - 1) * s' ≤ -a₂ := by
      have hdiv : t₁ * s' ≤ 1 - a₂ + s' - 1 := Int.ediv_mul_le _ (by omega); nlinarith
    have hbound2 : (t₂ - 1) * r' ≤ b₂ - 1 := by
      have hdiv : t₂ * r' ≤ b₂ + r' - 1 := Int.ediv_mul_le _ (by omega); nlinarith
    have hmul_rs : (-a₂) * r < s * b₂ := by nlinarith
    have hmul_r's' : (-a₂) * r' < s' * b₂ := by nlinarith
    have ht1_r : (t₁ - 1) * r' ≤ b₂ - 1 := by
      have h1 : (t₁ - 1) * s' * r' ≤ (-a₂) * r' := by nlinarith
      have h2 : (t₁ - 1) * r' * s' < b₂ * s' := by nlinarith
      have h3 : (t₁ - 1) * r' < b₂ := by nlinarith
      omega
    have ht_r : (t - 1) * r' ≤ b₂ - 1 := by
      rcases max_choice t₁ t₂ with h | h
      · have : t = t₁ := h; rw [this]; exact ht1_r
      · have : t = t₂ := h; rw [this]; exact hbound2
    have hexp : b₂ - t * r' = b₂ - (t - 1) * r' - r' := by ring
    have hr'_le' : r' ≤ b₁ - b₂ := hr'_le
    linarith only [hexp, ht_r, hr'_le', hb₁n, hb₂]
  · have ht2 : b₂ ≤ t₂ * r' := by
      have hmod := Int.emod_lt_of_pos (b₂ + r' - 1) hr'_pos
      have heq := Int.emod_add_mul_ediv (b₂ + r' - 1) r'; nlinarith
    have ht_ge : t₂ ≤ t := le_max_right _ _; nlinarith
  · have ht1 : 1 - a₂ ≤ t₁ * s' := by
      have hmod := Int.emod_lt_of_pos (1 - a₂ + s' - 1) hs'_pos
      have heq := Int.emod_add_mul_ediv (1 - a₂ + s' - 1) s'; nlinarith
    have ht_ge : t₁ ≤ t := le_max_left _ _; nlinarith
  · have hbound1 : (t₁ - 1) * s' ≤ -a₂ := by
      have hdiv : t₁ * s' ≤ 1 - a₂ + s' - 1 := Int.ediv_mul_le _ (by omega); nlinarith
    have hbound2 : (t₂ - 1) * r' ≤ b₂ - 1 := by
      have hdiv : t₂ * r' ≤ b₂ + r' - 1 := Int.ediv_mul_le _ (by omega); nlinarith
    have hmul_rs : (b₂ - 1) * s < (1 - a₂) * r := by nlinarith
    have hmul_r's' : (b₂ - 1) * s' < (1 - a₂) * r' := by nlinarith
    have ht2_s : (t₂ - 1) * s' ≤ -a₂ := by
      have h1 : (t₂ - 1) * r' * s' ≤ (b₂ - 1) * s' := by nlinarith
      have h2 : (t₂ - 1) * s' * r' < (1 - a₂) * r' := by nlinarith
      have h3 : (t₂ - 1) * s' < 1 - a₂ := by nlinarith
      omega
    have ht_s : (t - 1) * s' ≤ -a₂ := by
      rcases max_choice t₁ t₂ with h | h
      · have : t = t₁ := h; rw [this]; exact hbound1
      · have : t = t₂ := h; rw [this]; exact ht2_s
    have hexp : a₂ + t * s' = a₂ + (t - 1) * s' + s' := by ring
    have hs'_le' : s' ≤ a₂ - a₁ := hs'_le
    linarith only [hexp, ht_s, hs'_le', ha₁, ha₂0]
  · have hcross : (b₁ - b₂) * s' = (a₂ - a₁) * r' := by
      have h1 : (b₁ - b₂) = g * r' := hr'
      have h2 : (a₂ - a₁) = g * s' := hs'
      calc (b₁ - b₂) * s' = (g * r') * s' := by rw [h1]
        _ = (g * s') * r' := by ring
        _ = (a₂ - a₁) * r' := by rw [← h2]
    have hmain : ∀ T : ℤ, (b₁ - b₂) * (a₂ + T * s') + (a₂ - a₁) * (b₂ - T * r') = a₂ * b₁ - a₁ * b₂ :=
      fun T => by linear_combination T * hcross
    exact hmain t

open scoped Classical

private lemma sideCount_of_involution {n : ℕ} (f : Point → Point)
    (hinv : ∀ q, f (f q) = q)
    (hcont : Continuous f)
    (haff : ∀ (a b : ℝ) (x y : Point), a + b = 1 → f (a • x + b • y) = a • f x + b • f y)
    (hreg : ∀ q, f q ∈ openRegions n ↔ q ∈ openRegions n)
    {p : Point} (hp : p ∈ openRegions n) :
    sideCount n (f p) = sideCount n p := by
  have hinj : Function.Injective f := Function.LeftInverse.injective hinv
  have hcomp_sub : ∀ q ∈ openRegions n,
      f '' connectedComponentIn (openRegions n) q ⊆ connectedComponentIn (openRegions n) (f q) := by
    intro q hq
    have hpre : IsPreconnected (f '' connectedComponentIn (openRegions n) q) :=
      isPreconnected_connectedComponentIn.image f hcont.continuousOn
    have hfq : f q ∈ f '' connectedComponentIn (openRegions n) q := ⟨q, mem_connectedComponentIn hq, rfl⟩
    have hsub : f '' connectedComponentIn (openRegions n) q ⊆ openRegions n := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hreg x).mpr (connectedComponentIn_subset (openRegions n) q hx)
    exact hpre.subset_connectedComponentIn hfq hsub
  have hcomp_eq : f '' connectedComponentIn (openRegions n) p = connectedComponentIn (openRegions n) (f p) := by
    apply Set.Subset.antisymm (hcomp_sub p hp)
    intro y hy
    have h1 := hcomp_sub (f p) ((hreg p).mpr hp) ⟨y, hy, rfl⟩
    rw [hinv p] at h1
    exact ⟨f y, h1, hinv y⟩
  have hcl_sub : ∀ A : Set Point, f '' closure A ⊆ closure (f '' A) := by
    intro A
    have h1 : A ⊆ f ⁻¹' closure (f '' A) := fun x hx => subset_closure ⟨x, hx, rfl⟩
    have h2 : closure A ⊆ f ⁻¹' closure (f '' A) :=
      (isClosed_closure.preimage hcont).closure_subset_iff.mpr h1
    rintro _ ⟨x, hx, rfl⟩; exact h2 hx
  have hcl_eq : f '' closure (connectedComponentIn (openRegions n) p) =
      closure (connectedComponentIn (openRegions n) (f p)) := by
    rw [← hcomp_eq]
    apply Set.Subset.antisymm (hcl_sub _)
    intro y hy
    have h1 := hcl_sub (f '' connectedComponentIn (openRegions n) p) ⟨y, hy, rfl⟩
    have himg : f '' (f '' connectedComponentIn (openRegions n) p) = connectedComponentIn (openRegions n) p := by
      ext z; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hinv]
      · intro hz; exact ⟨f z, ⟨z, hz, rfl⟩, hinv z⟩
    rw [himg] at h1
    exact ⟨f y, h1, hinv y⟩
  have hext_eq : ∀ A : Set Point, f '' (A.extremePoints ℝ) = (f '' A).extremePoints ℝ := by
    intro A
    ext y; constructor
    · rintro ⟨x, ⟨hxA, hxext⟩, rfl⟩
      refine ⟨⟨x, hxA, rfl⟩, ?_⟩
      rintro _ ⟨u, huA, rfl⟩ _ ⟨v, hvA, rfl⟩ hopen
      rw [openSegment_eq_image] at hopen
      rcases hopen with ⟨t, ⟨ht0, ht1⟩, hteq⟩
      have hxopen : x ∈ openSegment ℝ u v := by
        rw [openSegment_eq_image]
        refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
        have h1 := congrArg f hteq
        rw [hinv x, haff (1 - t) t (f u) (f v) (by ring), hinv u, hinv v] at h1
        exact h1
      exact congrArg f (hxext huA hvA hxopen)
    · rintro ⟨⟨x, hxA, rfl⟩, hyext⟩
      refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
      intro u huA v hvA hopen
      rw [openSegment_eq_image] at hopen
      rcases hopen with ⟨t, ⟨ht0, ht1⟩, hteq⟩
      have hfopen : f x ∈ openSegment ℝ (f u) (f v) := by
        rw [openSegment_eq_image]
        refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
        dsimp only at hteq ⊢
        rw [← haff (1 - t) t u v (by ring), hteq]
      have hfu := hyext ⟨u, huA, rfl⟩ ⟨v, hvA, rfl⟩ hfopen
      exact hinj hfu
  unfold sideCount
  rw [← hcl_eq, ← hext_eq, hinj.encard_image]

private lemma openRegions_swap {n : ℕ} (q : Point) : (q.2, q.1) ∈ openRegions n ↔ q ∈ openRegions n := by
  have hcross : ∀ r : Point, (r.2, r.1) ∈ cross n ↔ r ∈ cross n := by
    intro r; simp [cross, or_comm]
  have hdraw : ∀ r : Point, (r.2, r.1) ∈ drawing n ↔ r ∈ drawing n := by
    have hdir : ∀ r : Point, r ∈ drawing n → (r.2, r.1) ∈ drawing n := by
      rintro r ⟨u, v, huv, hsub, hr⟩
      refine ⟨(u.2, u.1), (v.2, v.1), fun heq => huv (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)), ?_, ?_⟩
      · intro z hz
        rw [segment_eq_image] at hz; rcases hz with ⟨t, ht, rfl⟩
        have h1 := hsub (by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩)
        have h2 := (hcross _).mpr h1
        convert h2 using 1; ext <;> simp [fromLattice]
      · rw [segment_eq_image] at hr ⊢; rcases hr with ⟨t, ht, hqt⟩
        refine ⟨t, ht, ?_⟩
        ext <;> simp [fromLattice]
        · simpa [fromLattice] using congrArg Prod.snd hqt
        · simpa [fromLattice] using congrArg Prod.fst hqt
    intro r; exact ⟨fun h => by simpa using hdir (r.2, r.1) h, hdir r⟩
  simp only [openRegions, Set.mem_diff, Set.mem_ofPred_eq, hdraw]
  tauto

private lemma openRegions_rot180 {n : ℕ} (q : Point) : (1 - q.1, 1 - q.2) ∈ openRegions n ↔ q ∈ openRegions n := by
  have hcross : ∀ r : Point, (1 - r.1, 1 - r.2) ∈ cross n ↔ r ∈ cross n := by
    intro r
    constructor <;> (rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> [left; right] <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩)
  have hdraw : ∀ r : Point, (1 - r.1, 1 - r.2) ∈ drawing n ↔ r ∈ drawing n := by
    have hdir : ∀ r : Point, r ∈ drawing n → (1 - r.1, 1 - r.2) ∈ drawing n := by
      rintro r ⟨u, v, huv, hsub, hr⟩
      refine ⟨(1 - u.1, 1 - u.2), (1 - v.1, 1 - v.2), fun heq => huv (Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega)), ?_, ?_⟩
      · intro z hz
        rw [segment_eq_image] at hz; rcases hz with ⟨t, ht, rfl⟩
        have h1 := hsub (by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩)
        have h2 := (hcross _).mpr h1
        convert h2 using 1; ext <;> simp [fromLattice] <;> ring
      · rw [segment_eq_image] at hr ⊢; rcases hr with ⟨t, ht, hqt⟩
        refine ⟨t, ht, ?_⟩
        have hx := congrArg Prod.fst hqt; have hy := congrArg Prod.snd hqt
        ext <;> simp [fromLattice] at hx hy ⊢ <;> linarith
    intro r; exact ⟨fun h => by have := hdir (1 - r.1, 1 - r.2) h; simpa using this, hdir r⟩
  simp only [openRegions, Set.mem_diff, Set.mem_ofPred_eq, hdraw]
  constructor <;> (rintro ⟨⟨h1, h2, h3, h4⟩, hd⟩; exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, hd⟩)

theorem sideCount_swap {n : ℕ} {p : Point} (hp : p ∈ openRegions n) :
    sideCount n (p.2, p.1) = sideCount n p :=
  sideCount_of_involution (fun q => (q.2, q.1)) (fun _ => rfl) (by fun_prop)
    (fun a b x y _ => by ext <;> simp) openRegions_swap hp

theorem sideCount_rot180 {n : ℕ} {p : Point} (hp : p ∈ openRegions n) :
    sideCount n (1 - p.1, 1 - p.2) = sideCount n p :=
  sideCount_of_involution (fun q => (1 - q.1, 1 - q.2)) (fun q => by ext <;> simp) (by fun_prop)
    (fun a b x y hab => by ext <;> simp <;> linear_combination -hab) openRegions_rot180 hp

theorem wlog_in_TB {n : ℕ} (hTB : ∀ p ∈ openRegions n, p.2 < p.1 → p.1 + p.2 < 1 → sideCount n p ≤ 7)
    {p : Point} (hp : p ∈ openRegions n) : sideCount n p ≤ 7 := by
  have hd1_mem : AllLine.diag1 ∈ allLinesFinset n :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide)))))
  have hd2_mem : AllLine.diag2 ∈ allLinesFinset n :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide)))))
  have hd1 : p.1 - p.2 ≠ 0 := by
    have h := eval_ne_zero_of_mem_openRegions hp hd1_mem
    intro h0; apply h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
  have hd2 : p.1 + p.2 - 1 ≠ 0 := by
    have h := eval_ne_zero_of_mem_openRegions hp hd2_mem
    intro h0; apply h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
  rcases lt_or_gt_of_ne (sub_ne_zero.mp hd2) with hsum_lt | hsum_gt
  · rcases lt_or_gt_of_ne (sub_ne_zero.mp hd1) with hlt | hgt
    · rw [← sideCount_swap hp]
      exact hTB (p.2, p.1) ((openRegions_swap p).mpr hp) hlt (by linarith)
    · exact hTB p hp hgt hsum_lt
  · set p' : Point := (1 - p.1, 1 - p.2)
    have hp' : p' ∈ openRegions n := (openRegions_rot180 p).mpr hp
    rw [← sideCount_rot180 hp]
    rcases lt_or_gt_of_ne (sub_ne_zero.mp hd1) with hlt | hgt
    · exact hTB p' hp' (by dsimp [p']; linarith) (by dsimp [p']; linarith)
    · rw [← sideCount_swap hp']
      exact hTB (p'.2, p'.1) ((openRegions_swap p').mpr hp') (by dsimp [p']; linarith) (by dsimp [p']; linarith)

theorem sideCount_zero_le_seven {p : Point} (hp : p ∈ openRegions 0) : sideCount 0 p ≤ 7 := by
  have hp_pos : ∀ L ∈ allLinesFinset 0, 0 < L.sEval p p := fun L hL =>
    AllLine.sEval_pos_self (eval_ne_zero_of_mem_openRegions hp hL)
  have hvalid : ∀ L ∈ allLinesFinset 0, L.valid 0 := fun L hL => valid_of_mem_allLinesFinset hL
  unfold sideCount
  rw [connectedComponentIn_eq_polyOpen hp, closure_polyOpen_eq_polyClosed hp_pos]
  calc ((polyClosed (allLinesFinset 0) p).extremePoints ℝ).encard
      ≤ ((essentialOf (allLinesFinset 0) p).card : ℕ∞) := encard_extremePoints_le_essential hvalid hp_pos
    _ ≤ ((allLinesFinset 0).card : ℕ∞) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ 7 := by
        have hpp : paramPairs 0 = ∅ := by
          ext ⟨a, b⟩; simp only [mem_paramPairs, Finset.notMem_empty, iff_false]; omega
        have hall : allLinesFinset 0 = {.x0, .x1, .y0, .y1, .diag1, .diag2} := by
          ext L; simp [allLinesFinset, squareLines, drawingLines, hpp]; tauto
        rw [hall]
        have hcard : ({AllLine.x0, .x1, .y0, .y1, .diag1, .diag2} : Finset AllLine).card ≤ 6 := by decide
        exact_mod_cast (show ({AllLine.x0, .x1, .y0, .y1, .diag1, .diag2} : Finset AllLine).card ≤ 7 by omega)

theorem unique_F3_pos_abstract {n : ℕ} (hn : 1 ≤ (n : ℤ)) {K : Set Point}
    (hK_sq : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (hK_F4 : ∀ a' b' : ℤ, -(n : ℤ) ≤ a' → a' ≤ 0 → 1 ≤ b' → b' ≤ (n : ℤ) + 1 →
      (∀ q ∈ K, 0 ≤ ((b' - a' : ℤ) : ℝ) * q.1 + q.2 - (b' : ℝ)) ∨
      (∀ q ∈ K, ((b' - a' : ℤ) : ℝ) * q.1 + q.2 - (b' : ℝ) ≤ 0))
    {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : -(n : ℤ) ≤ a₁ ∧ a₁ ≤ 0 ∧ 1 ≤ b₁ ∧ b₁ ≤ (n : ℤ) + 1)
    (ha₂ : -(n : ℤ) ≤ a₂ ∧ a₂ ≤ 0 ∧ 1 ≤ b₂ ∧ b₂ ≤ (n : ℤ) + 1)
    (hK1 : ∀ q ∈ K, 0 ≤ ((b₁ - a₁ : ℤ) : ℝ) * q.1 - q.2 + (a₁ : ℝ))
    (hK2 : ∀ q ∈ K, 0 ≤ ((b₂ - a₂ : ℤ) : ℝ) * q.1 - q.2 + (a₂ : ℝ))
    (hess1 : ∃ q₁ ∈ K, ∃ q₁' ∈ K, q₁ ≠ q₁' ∧
      ((b₁ - a₁ : ℤ) : ℝ) * q₁.1 - q₁.2 + (a₁ : ℝ) = 0 ∧
      ((b₁ - a₁ : ℤ) : ℝ) * q₁'.1 - q₁'.2 + (a₁ : ℝ) = 0)
    (hess2 : ∃ q₂ ∈ K, ∃ q₂' ∈ K, q₂ ≠ q₂' ∧
      ((b₂ - a₂ : ℤ) : ℝ) * q₂.1 - q₂.2 + (a₂ : ℝ) = 0 ∧
      ((b₂ - a₂ : ℤ) : ℝ) * q₂'.1 - q₂'.2 + (a₂ : ℝ) = 0) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hstrict : ∀ (a₁ b₁ a₂ b₂ : ℤ),
      (-(n : ℤ) ≤ a₁ ∧ a₁ ≤ 0 ∧ 1 ≤ b₁ ∧ b₁ ≤ (n : ℤ) + 1) →
      (-(n : ℤ) ≤ a₂ ∧ a₂ ≤ 0 ∧ 1 ≤ b₂ ∧ b₂ ≤ (n : ℤ) + 1) →
      b₂ - a₂ < b₁ - a₁ →
      (∀ q ∈ K, 0 ≤ ((b₁ - a₁ : ℤ) : ℝ) * q.1 - q.2 + (a₁ : ℝ)) →
      (∀ q ∈ K, 0 ≤ ((b₂ - a₂ : ℤ) : ℝ) * q.1 - q.2 + (a₂ : ℝ)) →
      (∃ q₁ ∈ K, ∃ q₁' ∈ K, q₁ ≠ q₁' ∧
        ((b₁ - a₁ : ℤ) : ℝ) * q₁.1 - q₁.2 + (a₁ : ℝ) = 0 ∧
        ((b₁ - a₁ : ℤ) : ℝ) * q₁'.1 - q₁'.2 + (a₁ : ℝ) = 0) →
      (∃ q₂ ∈ K, ∃ q₂' ∈ K, q₂ ≠ q₂' ∧
        ((b₂ - a₂ : ℤ) : ℝ) * q₂.1 - q₂.2 + (a₂ : ℝ) = 0 ∧
        ((b₂ - a₂ : ℤ) : ℝ) * q₂'.1 - q₂'.2 + (a₂ : ℝ) = 0) → False := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hdlt hK1 hK2 ⟨q₁, hq1K, q₁', hq1'K, hq1ne, hq1e, hq1'e⟩ ⟨q₂, hq2K, q₂', hq2'K, hq2ne, hq2e, hq2'e⟩
    set D : ℤ := (b₁ - a₁) - (b₂ - a₂)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show (0 : ℤ) < D by omega)
    set vx : ℝ := ((a₂ - a₁ : ℤ) : ℝ) / (D : ℝ)
    set vy : ℝ := ((a₂ * b₁ - a₁ * b₂ : ℤ) : ℝ) / (D : ℝ)
    have hD_ne : (b₁ : ℝ) - (a₁ : ℝ) - ((b₂ : ℝ) - (a₂ : ℝ)) ≠ 0 := by
      have h := ne_of_gt hD_pos; dsimp [D] at h; push_cast at h; exact h
    have hv1 : ((b₁ - a₁ : ℤ) : ℝ) * vx - vy + (a₁ : ℝ) = 0 := by
      dsimp [vx, vy, D]; push_cast; field_simp [hD_ne]; ring
    have hv2 : ((b₂ - a₂ : ℤ) : ℝ) * vx - vy + (a₂ : ℝ) = 0 := by
      dsimp [vx, vy, D]; push_cast; field_simp [hD_ne]; ring
    have hpick : ∀ (r r' : Point), r ≠ r' → (r ≠ (vx, vy) ∨ r' ≠ (vx, vy)) := by
      intro r r' hne; by_cases h : r = (vx, vy)
      · right; intro h'; exact hne (h.trans h'.symm)
      · exact Or.inl h
    have hex1 : ∃ r₁ ∈ K, r₁ ≠ (vx, vy) ∧ ((b₁ - a₁ : ℤ) : ℝ) * r₁.1 - r₁.2 + (a₁ : ℝ) = 0 := by
      rcases hpick q₁ q₁' hq1ne with h | h
      · exact ⟨q₁, hq1K, h, hq1e⟩
      · exact ⟨q₁', hq1'K, h, hq1'e⟩
    have hex2 : ∃ r₂ ∈ K, r₂ ≠ (vx, vy) ∧ ((b₂ - a₂ : ℤ) : ℝ) * r₂.1 - r₂.2 + (a₂ : ℝ) = 0 := by
      rcases hpick q₂ q₂' hq2ne with h | h
      · exact ⟨q₂, hq2K, h, hq2e⟩
      · exact ⟨q₂', hq2'K, h, hq2'e⟩
    rcases hex1 with ⟨r₁, hr1K, hr1ne, hr1e⟩
    rcases hex2 with ⟨r₂, hr2K, hr2ne, hr2e⟩
    have hr1_L2_pos : 0 < ((b₂ - a₂ : ℤ) : ℝ) * r₁.1 - r₁.2 + (a₂ : ℝ) := by
      rcases eq_or_lt_of_le (hK2 r₁ hr1K) with h0 | hpos
      · exfalso; apply hr1ne
        have hdx : (D : ℝ) * (r₁.1 - vx) = 0 := by
          dsimp [D]; push_cast at hr1e h0 hv1 hv2 ⊢; linear_combination hr1e - h0.symm - hv1 + hv2
        have hx : r₁.1 = vx := sub_eq_zero.mp ((mul_eq_zero.mp hdx).resolve_left (ne_of_gt hD_pos))
        have hy : r₁.2 = vy := by rw [hx] at hr1e; linarith
        exact Prod.ext hx hy
      · exact hpos
    have hr2_L1_pos : 0 < ((b₁ - a₁ : ℤ) : ℝ) * r₂.1 - r₂.2 + (a₁ : ℝ) := by
      rcases eq_or_lt_of_le (hK1 r₂ hr2K) with h0 | hpos
      · exfalso; apply hr2ne
        have hdx : (D : ℝ) * (r₂.1 - vx) = 0 := by
          dsimp [D]; push_cast at h0 hr2e hv1 hv2 ⊢; linear_combination h0.symm - hr2e - hv1 + hv2
        have hx : r₂.1 = vx := sub_eq_zero.mp ((mul_eq_zero.mp hdx).resolve_left (ne_of_gt hD_pos))
        have hy : r₂.2 = vy := by rw [hx] at hr2e; linarith
        exact Prod.ext hx hy
      · exact hpos
    have hr1x_lt : r₁.1 < vx := by
      have h : (D : ℝ) * (vx - r₁.1) = ((b₂ - a₂ : ℤ) : ℝ) * r₁.1 - r₁.2 + (a₂ : ℝ) := by
        dsimp [D]; push_cast at hr1e hv1 hv2 ⊢; linear_combination -hr1e + hv1 - hv2
      nlinarith only [h, hD_pos, hr1_L2_pos]
    have hvx_lt_r2 : vx < r₂.1 := by
      have h : (D : ℝ) * (r₂.1 - vx) = ((b₁ - a₁ : ℤ) : ℝ) * r₂.1 - r₂.2 + (a₁ : ℝ) := by
        dsimp [D]; push_cast at hr2e hv1 hv2 ⊢; linear_combination -hr2e - hv1 + hv2
      nlinarith only [h, hD_pos, hr2_L1_pos]
    have hr1sq := hK_sq r₁ hr1K
    have hr2sq := hK_sq r₂ hr2K
    have hvx_0 : 0 < vx := lt_of_le_of_lt hr1sq.1 hr1x_lt
    have hvx_1 : vx < 1 := lt_of_lt_of_le hvx_lt_r2 hr2sq.2.1
    have hd1_pos : (0 : ℝ) < ((b₁ - a₁ : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < b₁ - a₁ by omega)
    have hd2_pos : (0 : ℝ) < ((b₂ - a₂ : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < b₂ - a₂ by omega)
    have hvy_0 : 0 < vy := by
      have : vy - r₁.2 = ((b₁ - a₁ : ℤ) : ℝ) * (vx - r₁.1) := by linarith
      nlinarith only [this, hd1_pos, hr1x_lt, hr1sq.2.2.1]
    have hvy_1 : vy < 1 := by
      have : r₂.2 - vy = ((b₂ - a₂ : ℤ) : ℝ) * (r₂.1 - vx) := by linarith
      nlinarith only [this, hd2_pos, hvx_lt_r2, hr2sq.2.2.2]
    have hlt_a : a₁ < a₂ := by
      have : (0 : ℝ) < ((a₂ - a₁ : ℤ) : ℝ) := (div_pos_iff_of_pos_right hD_pos).mp hvx_0
      have : (0 : ℤ) < a₂ - a₁ := by exact_mod_cast this
      omega
    have hgt_b : b₂ < b₁ := by
      have : ((a₂ - a₁ : ℤ) : ℝ) < (D : ℝ) := (div_lt_one hD_pos).mp hvx_1
      have : a₂ - a₁ < D := by exact_mod_cast this
      omega
    have hy_pos : 0 < a₂ * b₁ - a₁ * b₂ := by
      have : (0 : ℝ) < ((a₂ * b₁ - a₁ * b₂ : ℤ) : ℝ) := (div_pos_iff_of_pos_right hD_pos).mp hvy_0
      exact_mod_cast this
    have hy_lt1 : a₂ * b₁ - a₁ * b₂ < (a₂ - a₁) + (b₁ - b₂) := by
      have : ((a₂ * b₁ - a₁ * b₂ : ℤ) : ℝ) < (D : ℝ) := (div_lt_one hD_pos).mp hvy_1
      have : a₂ * b₁ - a₁ * b₂ < D := by exact_mod_cast this
      omega
    rcases bezout_witness_F3_to_F4 n a₁ b₁ a₂ b₂ hn ha₁.1 ha₁.2.1 ha₁.2.2.1 ha₁.2.2.2
      ha₂.1 ha₂.2.1 ha₂.2.2.1 ha₂.2.2.2 hlt_a hgt_b hy_pos hy_lt1 with
      ⟨a', b', ha'1, ha'2, hb'1, hb'2, hconc⟩
    have hGv : ((b' - a' : ℤ) : ℝ) * vx + vy - (b' : ℝ) = 0 := by
      dsimp [vx, vy, D]
      have hconc_r : ((b₁ - b₂ : ℤ) : ℝ) * (b' : ℝ) + ((a₂ - a₁ : ℤ) : ℝ) * (a' : ℝ) =
          ((a₂ * b₁ - a₁ * b₂ : ℤ) : ℝ) := by exact_mod_cast hconc
      push_cast at hconc_r ⊢; field_simp [hD_ne]; linarith
    have hd'_pos : (0 : ℝ) < ((b' - a' : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < b' - a' by omega)
    rcases hK_F4 a' b' ha'1 ha'2 hb'1 hb'2 with hGpos | hGneg
    · -- (d₂ + d') * L1(r₁) = (d₁ + d') * L2(r₁) + (d₁ - d₂) * G(r₁) > 0, contradiction!
      have hident : (((b₂ - a₂ : ℤ) : ℝ) + ((b' - a' : ℤ) : ℝ)) * (((b₁ - a₁ : ℤ) : ℝ) * r₁.1 - r₁.2 + (a₁ : ℝ)) =
          (((b₁ - a₁ : ℤ) : ℝ) + ((b' - a' : ℤ) : ℝ)) * (((b₂ - a₂ : ℤ) : ℝ) * r₁.1 - r₁.2 + (a₂ : ℝ)) +
          (((b₁ - a₁ : ℤ) : ℝ) - ((b₂ - a₂ : ℤ) : ℝ)) * (((b' - a' : ℤ) : ℝ) * r₁.1 + r₁.2 - (b' : ℝ)) := by
        linear_combination (((b₂ - a₂ : ℤ) : ℝ) + ((b' - a' : ℤ) : ℝ)) * hv1 -
          (((b₁ - a₁ : ℤ) : ℝ) + ((b' - a' : ℤ) : ℝ)) * hv2 -
          (((b₁ - a₁ : ℤ) : ℝ) - ((b₂ - a₂ : ℤ) : ℝ)) * hGv
      have h1 : 0 < (((b₁ - a₁ : ℤ) : ℝ) + ((b' - a' : ℤ) : ℝ)) * (((b₂ - a₂ : ℤ) : ℝ) * r₁.1 - r₁.2 + (a₂ : ℝ)) :=
        mul_pos (by linarith) hr1_L2_pos
      have h2 : 0 ≤ (((b₁ - a₁ : ℤ) : ℝ) - ((b₂ - a₂ : ℤ) : ℝ)) * (((b' - a' : ℤ) : ℝ) * r₁.1 + r₁.2 - (b' : ℝ)) :=
        mul_nonneg (by have : ((b₂ - a₂ : ℤ) : ℝ) < ((b₁ - a₁ : ℤ) : ℝ) := by exact_mod_cast hdlt
                       linarith) (hGpos r₁ hr1K)
      rw [hr1e, mul_zero] at hident; linarith
    · -- (d₁ + d') * L2(r₂) = (d₂ + d') * L1(r₂) + (d₁ - d₂) * (-G(r₂)) > 0, contradiction!
      have hident : (((b₁ - a₁ : ℤ) : ℝ) + ((b' - a' : ℤ) : ℝ)) * (((b₂ - a₂ : ℤ) : ℝ) * r₂.1 - r₂.2 + (a₂ : ℝ)) =
          (((b₂ - a₂ : ℤ) : ℝ) + ((b' - a' : ℤ) : ℝ)) * (((b₁ - a₁ : ℤ) : ℝ) * r₂.1 - r₂.2 + (a₁ : ℝ)) +
          (((b₁ - a₁ : ℤ) : ℝ) - ((b₂ - a₂ : ℤ) : ℝ)) * (-(((b' - a' : ℤ) : ℝ) * r₂.1 + r₂.2 - (b' : ℝ))) := by
        linear_combination (((b₁ - a₁ : ℤ) : ℝ) + ((b' - a' : ℤ) : ℝ)) * hv2 -
          (((b₂ - a₂ : ℤ) : ℝ) + ((b' - a' : ℤ) : ℝ)) * hv1 +
          (((b₁ - a₁ : ℤ) : ℝ) - ((b₂ - a₂ : ℤ) : ℝ)) * hGv
      have h1 : 0 < (((b₂ - a₂ : ℤ) : ℝ) + ((b' - a' : ℤ) : ℝ)) * (((b₁ - a₁ : ℤ) : ℝ) * r₂.1 - r₂.2 + (a₁ : ℝ)) :=
        mul_pos (by linarith) hr2_L1_pos
      have h2 : 0 ≤ (((b₁ - a₁ : ℤ) : ℝ) - ((b₂ - a₂ : ℤ) : ℝ)) * (-(((b' - a' : ℤ) : ℝ) * r₂.1 + r₂.2 - (b' : ℝ))) :=
        mul_nonneg (by have : ((b₂ - a₂ : ℤ) : ℝ) < ((b₁ - a₁ : ℤ) : ℝ) := by exact_mod_cast hdlt
                       linarith) (by linarith [hGneg r₂ hr2K])
      rw [hr2e, mul_zero] at hident; linarith
  rcases lt_trichotomy (b₁ - a₁) (b₂ - a₂) with hlt | heq | hgt
  · exact absurd (hstrict a₂ b₂ a₁ b₁ ha₂ ha₁ hlt hK2 hK1 hess2 hess1) id
  · -- Equal slope: a₁ = a₂ (otherwise one strictly dominates the other on K)
    by_contra hne
    have ha_ne : a₁ ≠ a₂ := fun h => hne ⟨h, by omega⟩
    rcases lt_or_gt_of_ne ha_ne with h1 | h2
    · rcases hess2 with ⟨q₂, hq2K, _, _, _, hq2e, _⟩
      have hge := hK1 q₂ hq2K
      have heq' : ((b₁ - a₁ : ℤ) : ℝ) = ((b₂ - a₂ : ℤ) : ℝ) := by exact_mod_cast heq
      have hlt' : (a₁ : ℝ) < (a₂ : ℝ) := by exact_mod_cast h1
      rw [heq'] at hge; linarith
    · rcases hess1 with ⟨q₁, hq1K, _, _, _, hq1e, _⟩
      have hge := hK2 q₁ hq1K
      have heq' : ((b₁ - a₁ : ℤ) : ℝ) = ((b₂ - a₂ : ℤ) : ℝ) := by exact_mod_cast heq
      have hlt' : (a₂ : ℝ) < (a₁ : ℝ) := by exact_mod_cast h2
      rw [← heq'] at hge; linarith
  · exact absurd (hstrict a₁ b₁ a₂ b₂ ha₁ ha₂ hgt hK1 hK2 hess1 hess2) id

theorem unique_F3_neg_abstract {n : ℕ} (hn : 1 ≤ (n : ℤ)) {K : Set Point}
    (hK_sq : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (hK_F4 : ∀ a' b' : ℤ, -(n : ℤ) ≤ a' → a' ≤ 0 → 1 ≤ b' → b' ≤ (n : ℤ) + 1 →
      (∀ q ∈ K, 0 ≤ ((b' - a' : ℤ) : ℝ) * q.1 + q.2 - (b' : ℝ)) ∨
      (∀ q ∈ K, ((b' - a' : ℤ) : ℝ) * q.1 + q.2 - (b' : ℝ) ≤ 0))
    {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : -(n : ℤ) ≤ a₁ ∧ a₁ ≤ 0 ∧ 1 ≤ b₁ ∧ b₁ ≤ (n : ℤ) + 1)
    (ha₂ : -(n : ℤ) ≤ a₂ ∧ a₂ ≤ 0 ∧ 1 ≤ b₂ ∧ b₂ ≤ (n : ℤ) + 1)
    (hK1 : ∀ q ∈ K, ((b₁ - a₁ : ℤ) : ℝ) * q.1 - q.2 + (a₁ : ℝ) ≤ 0)
    (hK2 : ∀ q ∈ K, ((b₂ - a₂ : ℤ) : ℝ) * q.1 - q.2 + (a₂ : ℝ) ≤ 0)
    (hess1 : ∃ q₁ ∈ K, ∃ q₁' ∈ K, q₁ ≠ q₁' ∧
      ((b₁ - a₁ : ℤ) : ℝ) * q₁.1 - q₁.2 + (a₁ : ℝ) = 0 ∧
      ((b₁ - a₁ : ℤ) : ℝ) * q₁'.1 - q₁'.2 + (a₁ : ℝ) = 0)
    (hess2 : ∃ q₂ ∈ K, ∃ q₂' ∈ K, q₂ ≠ q₂' ∧
      ((b₂ - a₂ : ℤ) : ℝ) * q₂.1 - q₂.2 + (a₂ : ℝ) = 0 ∧
      ((b₂ - a₂ : ℤ) : ℝ) * q₂'.1 - q₂'.2 + (a₂ : ℝ) = 0) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let K' : Set Point := (fun q => (1 - q.1, 1 - q.2)) '' K
  have h := unique_F3_pos_abstract (K := K') hn
    (by rintro _ ⟨q, hq, rfl⟩; have := hK_sq q hq; refine ⟨by linarith, by linarith, by linarith, by linarith⟩)
    (by intro a' b' h1 h2 h3 h4
        rcases hK_F4 (1 - b') (1 - a') (by omega) (by omega) (by omega) (by omega) with hpos | hneg
        · right; rintro _ ⟨q, hq, rfl⟩; have := hpos q hq; push_cast at this ⊢; linarith
        · left; rintro _ ⟨q, hq, rfl⟩; have := hneg q hq; push_cast at this ⊢; linarith)
    (a₁ := 1 - b₁) (b₁ := 1 - a₁) (a₂ := 1 - b₂) (b₂ := 1 - a₂)
    (by omega) (by omega)
    (by rintro _ ⟨q, hq, rfl⟩; have := hK1 q hq; push_cast at this ⊢; linarith)
    (by rintro _ ⟨q, hq, rfl⟩; have := hK2 q hq; push_cast at this ⊢; linarith)
    (by rcases hess1 with ⟨q₁, h1, q₁', h2, hne, e1, e2⟩
        refine ⟨(1 - q₁.1, 1 - q₁.2), ⟨q₁, h1, rfl⟩, (1 - q₁'.1, 1 - q₁'.2), ⟨q₁', h2, rfl⟩,
          fun heq => hne (Prod.ext (by have := congrArg Prod.fst heq; linarith) (by have := congrArg Prod.snd heq; linarith)),
          by push_cast at e1 ⊢; linarith, by push_cast at e2 ⊢; linarith⟩)
    (by rcases hess2 with ⟨q₂, h1, q₂', h2, hne, e1, e2⟩
        refine ⟨(1 - q₂.1, 1 - q₂.2), ⟨q₂, h1, rfl⟩, (1 - q₂'.1, 1 - q₂'.2), ⟨q₂', h2, rfl⟩,
          fun heq => hne (Prod.ext (by have := congrArg Prod.fst heq; linarith) (by have := congrArg Prod.snd heq; linarith)),
          by push_cast at e1 ⊢; linarith, by push_cast at e2 ⊢; linarith⟩)
  omega

theorem unique_F4_pos_abstract {n : ℕ} (hn : 1 ≤ (n : ℤ)) {K : Set Point}
    (hK_sq : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (hK_F3 : ∀ a' b' : ℤ, -(n : ℤ) ≤ a' → a' ≤ 0 → 1 ≤ b' → b' ≤ (n : ℤ) + 1 →
      (∀ q ∈ K, 0 ≤ ((b' - a' : ℤ) : ℝ) * q.1 - q.2 + (a' : ℝ)) ∨
      (∀ q ∈ K, ((b' - a' : ℤ) : ℝ) * q.1 - q.2 + (a' : ℝ) ≤ 0))
    {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : -(n : ℤ) ≤ a₁ ∧ a₁ ≤ 0 ∧ 1 ≤ b₁ ∧ b₁ ≤ (n : ℤ) + 1)
    (ha₂ : -(n : ℤ) ≤ a₂ ∧ a₂ ≤ 0 ∧ 1 ≤ b₂ ∧ b₂ ≤ (n : ℤ) + 1)
    (hK1 : ∀ q ∈ K, 0 ≤ ((b₁ - a₁ : ℤ) : ℝ) * q.1 + q.2 - (b₁ : ℝ))
    (hK2 : ∀ q ∈ K, 0 ≤ ((b₂ - a₂ : ℤ) : ℝ) * q.1 + q.2 - (b₂ : ℝ))
    (hess1 : ∃ q₁ ∈ K, ∃ q₁' ∈ K, q₁ ≠ q₁' ∧
      ((b₁ - a₁ : ℤ) : ℝ) * q₁.1 + q₁.2 - (b₁ : ℝ) = 0 ∧
      ((b₁ - a₁ : ℤ) : ℝ) * q₁'.1 + q₁'.2 - (b₁ : ℝ) = 0)
    (hess2 : ∃ q₂ ∈ K, ∃ q₂' ∈ K, q₂ ≠ q₂' ∧
      ((b₂ - a₂ : ℤ) : ℝ) * q₂.1 + q₂.2 - (b₂ : ℝ) = 0 ∧
      ((b₂ - a₂ : ℤ) : ℝ) * q₂'.1 + q₂'.2 - (b₂ : ℝ) = 0) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let K' : Set Point := (fun q => (1 - q.1, q.2)) '' K
  have h := unique_F3_neg_abstract (K := K') hn
    (by rintro _ ⟨q, hq, rfl⟩; have := hK_sq q hq; refine ⟨by linarith, by linarith, this.2.2.1, this.2.2.2⟩)
    (by intro a' b' h1 h2 h3 h4
        rcases hK_F3 a' b' h1 h2 h3 h4 with hpos | hneg
        · right; rintro _ ⟨q, hq, rfl⟩; have := hpos q hq; push_cast at this ⊢; linarith
        · left; rintro _ ⟨q, hq, rfl⟩; have := hneg q hq; push_cast at this ⊢; linarith)
    ha₁ ha₂
    (by rintro _ ⟨q, hq, rfl⟩; have := hK1 q hq; push_cast at this ⊢; linarith)
    (by rintro _ ⟨q, hq, rfl⟩; have := hK2 q hq; push_cast at this ⊢; linarith)
    (by rcases hess1 with ⟨q₁, h1, q₁', h2, hne, e1, e2⟩
        refine ⟨(1 - q₁.1, q₁.2), ⟨q₁, h1, rfl⟩, (1 - q₁'.1, q₁'.2), ⟨q₁', h2, rfl⟩,
          fun heq => hne (Prod.ext (by have := (Prod.mk.inj heq).1; linarith) (Prod.mk.inj heq).2),
          by push_cast at e1 ⊢; linarith, by push_cast at e2 ⊢; linarith⟩)
    (by rcases hess2 with ⟨q₂, h1, q₂', h2, hne, e1, e2⟩
        refine ⟨(1 - q₂.1, q₂.2), ⟨q₂, h1, rfl⟩, (1 - q₂'.1, q₂'.2), ⟨q₂', h2, rfl⟩,
          fun heq => hne (Prod.ext (by have := (Prod.mk.inj heq).1; linarith) (Prod.mk.inj heq).2),
          by push_cast at e1 ⊢; linarith, by push_cast at e2 ⊢; linarith⟩)
  exact h

theorem unique_F4_neg_abstract {n : ℕ} (hn : 1 ≤ (n : ℤ)) {K : Set Point}
    (hK_sq : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (hK_F3 : ∀ a' b' : ℤ, -(n : ℤ) ≤ a' → a' ≤ 0 → 1 ≤ b' → b' ≤ (n : ℤ) + 1 →
      (∀ q ∈ K, 0 ≤ ((b' - a' : ℤ) : ℝ) * q.1 - q.2 + (a' : ℝ)) ∨
      (∀ q ∈ K, ((b' - a' : ℤ) : ℝ) * q.1 - q.2 + (a' : ℝ) ≤ 0))
    {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : -(n : ℤ) ≤ a₁ ∧ a₁ ≤ 0 ∧ 1 ≤ b₁ ∧ b₁ ≤ (n : ℤ) + 1)
    (ha₂ : -(n : ℤ) ≤ a₂ ∧ a₂ ≤ 0 ∧ 1 ≤ b₂ ∧ b₂ ≤ (n : ℤ) + 1)
    (hK1 : ∀ q ∈ K, ((b₁ - a₁ : ℤ) : ℝ) * q.1 + q.2 - (b₁ : ℝ) ≤ 0)
    (hK2 : ∀ q ∈ K, ((b₂ - a₂ : ℤ) : ℝ) * q.1 + q.2 - (b₂ : ℝ) ≤ 0)
    (hess1 : ∃ q₁ ∈ K, ∃ q₁' ∈ K, q₁ ≠ q₁' ∧
      ((b₁ - a₁ : ℤ) : ℝ) * q₁.1 + q₁.2 - (b₁ : ℝ) = 0 ∧
      ((b₁ - a₁ : ℤ) : ℝ) * q₁'.1 + q₁'.2 - (b₁ : ℝ) = 0)
    (hess2 : ∃ q₂ ∈ K, ∃ q₂' ∈ K, q₂ ≠ q₂' ∧
      ((b₂ - a₂ : ℤ) : ℝ) * q₂.1 + q₂.2 - (b₂ : ℝ) = 0 ∧
      ((b₂ - a₂ : ℤ) : ℝ) * q₂'.1 + q₂'.2 - (b₂ : ℝ) = 0) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let K' : Set Point := (fun q => (1 - q.1, q.2)) '' K
  have h := unique_F3_pos_abstract (K := K') hn
    (by rintro _ ⟨q, hq, rfl⟩; have := hK_sq q hq; refine ⟨by linarith, by linarith, this.2.2.1, this.2.2.2⟩)
    (by intro a' b' h1 h2 h3 h4
        rcases hK_F3 a' b' h1 h2 h3 h4 with hpos | hneg
        · right; rintro _ ⟨q, hq, rfl⟩; have := hpos q hq; push_cast at this ⊢; linarith
        · left; rintro _ ⟨q, hq, rfl⟩; have := hneg q hq; push_cast at this ⊢; linarith)
    ha₁ ha₂
    (by rintro _ ⟨q, hq, rfl⟩; have := hK1 q hq; push_cast at this ⊢; linarith)
    (by rintro _ ⟨q, hq, rfl⟩; have := hK2 q hq; push_cast at this ⊢; linarith)
    (by rcases hess1 with ⟨q₁, h1, q₁', h2, hne, e1, e2⟩
        refine ⟨(1 - q₁.1, q₁.2), ⟨q₁, h1, rfl⟩, (1 - q₁'.1, q₁'.2), ⟨q₁', h2, rfl⟩,
          fun heq => hne (Prod.ext (by have := (Prod.mk.inj heq).1; linarith) (Prod.mk.inj heq).2),
          by push_cast at e1 ⊢; linarith, by push_cast at e2 ⊢; linarith⟩)
    (by rcases hess2 with ⟨q₂, h1, q₂', h2, hne, e1, e2⟩
        refine ⟨(1 - q₂.1, q₂.2), ⟨q₂, h1, rfl⟩, (1 - q₂'.1, q₂'.2), ⟨q₂', h2, rfl⟩,
          fun heq => hne (Prod.ext (by have := (Prod.mk.inj heq).1; linarith) (Prod.mk.inj heq).2),
          by push_cast at e1 ⊢; linarith, by push_cast at e2 ⊢; linarith⟩)
  exact h

end

end OEIS_A337641_Extract


namespace OEIS_A337641_Bridge

open OMA.S_oeis_a337641
open OEIS_A337641_Geom
open OEIS_A337641_Diamond
open OEIS_A337641_Extract
open scoped Classical

noncomputable section

theorem unique_F1_neg_abstract {n : ℕ} (hn : 1 ≤ (n : ℤ)) {K : Set Point}
    (hK_sq : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (hK_F2 : ∀ a' b' : ℤ, -(n : ℤ) ≤ a' → a' ≤ 0 → 1 ≤ b' → b' ≤ (n : ℤ) + 1 →
      (∀ q ∈ K, 0 ≤ q.1 + ((b' - a' : ℤ) : ℝ) * q.2 - (b' : ℝ)) ∨
      (∀ q ∈ K, q.1 + ((b' - a' : ℤ) : ℝ) * q.2 - (b' : ℝ) ≤ 0))
    {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : -(n : ℤ) ≤ a₁ ∧ a₁ ≤ 0 ∧ 1 ≤ b₁ ∧ b₁ ≤ (n : ℤ) + 1)
    (ha₂ : -(n : ℤ) ≤ a₂ ∧ a₂ ≤ 0 ∧ 1 ≤ b₂ ∧ b₂ ≤ (n : ℤ) + 1)
    (hK1 : ∀ q ∈ K, q.1 - ((b₁ - a₁ : ℤ) : ℝ) * q.2 - (a₁ : ℝ) ≤ 0)
    (hK2 : ∀ q ∈ K, q.1 - ((b₂ - a₂ : ℤ) : ℝ) * q.2 - (a₂ : ℝ) ≤ 0)
    (hess1 : ∃ q₁ ∈ K, ∃ q₁' ∈ K, q₁ ≠ q₁' ∧
      q₁.1 - ((b₁ - a₁ : ℤ) : ℝ) * q₁.2 - (a₁ : ℝ) = 0 ∧
      q₁'.1 - ((b₁ - a₁ : ℤ) : ℝ) * q₁'.2 - (a₁ : ℝ) = 0)
    (hess2 : ∃ q₂ ∈ K, ∃ q₂' ∈ K, q₂ ≠ q₂' ∧
      q₂.1 - ((b₂ - a₂ : ℤ) : ℝ) * q₂.2 - (a₂ : ℝ) = 0 ∧
      q₂'.1 - ((b₂ - a₂ : ℤ) : ℝ) * q₂'.2 - (a₂ : ℝ) = 0) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let K' : Set Point := (fun q => (q.2, q.1)) '' K
  exact unique_F3_pos_abstract (K := K') hn
    (by rintro _ ⟨q, hq, rfl⟩; have := hK_sq q hq; exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩)
    (by intro a' b' h1 h2 h3 h4
        rcases hK_F2 a' b' h1 h2 h3 h4 with hp | hm
        · left; rintro _ ⟨q, hq, rfl⟩; have := hp q hq; linarith
        · right; rintro _ ⟨q, hq, rfl⟩; have := hm q hq; linarith)
    ha₁ ha₂
    (by rintro _ ⟨q, hq, rfl⟩; have := hK1 q hq; linarith)
    (by rintro _ ⟨q, hq, rfl⟩; have := hK2 q hq; linarith)
    (by rcases hess1 with ⟨q₁, h1, q₁', h2, hne, e1, e2⟩
        exact ⟨(q₁.2, q₁.1), ⟨q₁, h1, rfl⟩, (q₁'.2, q₁'.1), ⟨q₁', h2, rfl⟩,
          fun heq => hne (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)), by linarith, by linarith⟩)
    (by rcases hess2 with ⟨q₂, h1, q₂', h2, hne, e1, e2⟩
        exact ⟨(q₂.2, q₂.1), ⟨q₂, h1, rfl⟩, (q₂'.2, q₂'.1), ⟨q₂', h2, rfl⟩,
          fun heq => hne (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)), by linarith, by linarith⟩)

theorem unique_F1_pos_abstract {n : ℕ} (hn : 1 ≤ (n : ℤ)) {K : Set Point}
    (hK_sq : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (hK_F2 : ∀ a' b' : ℤ, -(n : ℤ) ≤ a' → a' ≤ 0 → 1 ≤ b' → b' ≤ (n : ℤ) + 1 →
      (∀ q ∈ K, 0 ≤ q.1 + ((b' - a' : ℤ) : ℝ) * q.2 - (b' : ℝ)) ∨
      (∀ q ∈ K, q.1 + ((b' - a' : ℤ) : ℝ) * q.2 - (b' : ℝ) ≤ 0))
    {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : -(n : ℤ) ≤ a₁ ∧ a₁ ≤ 0 ∧ 1 ≤ b₁ ∧ b₁ ≤ (n : ℤ) + 1)
    (ha₂ : -(n : ℤ) ≤ a₂ ∧ a₂ ≤ 0 ∧ 1 ≤ b₂ ∧ b₂ ≤ (n : ℤ) + 1)
    (hK1 : ∀ q ∈ K, 0 ≤ q.1 - ((b₁ - a₁ : ℤ) : ℝ) * q.2 - (a₁ : ℝ))
    (hK2 : ∀ q ∈ K, 0 ≤ q.1 - ((b₂ - a₂ : ℤ) : ℝ) * q.2 - (a₂ : ℝ))
    (hess1 : ∃ q₁ ∈ K, ∃ q₁' ∈ K, q₁ ≠ q₁' ∧
      q₁.1 - ((b₁ - a₁ : ℤ) : ℝ) * q₁.2 - (a₁ : ℝ) = 0 ∧
      q₁'.1 - ((b₁ - a₁ : ℤ) : ℝ) * q₁'.2 - (a₁ : ℝ) = 0)
    (hess2 : ∃ q₂ ∈ K, ∃ q₂' ∈ K, q₂ ≠ q₂' ∧
      q₂.1 - ((b₂ - a₂ : ℤ) : ℝ) * q₂.2 - (a₂ : ℝ) = 0 ∧
      q₂'.1 - ((b₂ - a₂ : ℤ) : ℝ) * q₂'.2 - (a₂ : ℝ) = 0) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let K' : Set Point := (fun q => (q.2, q.1)) '' K
  exact unique_F3_neg_abstract (K := K') hn
    (by rintro _ ⟨q, hq, rfl⟩; have := hK_sq q hq; exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩)
    (by intro a' b' h1 h2 h3 h4
        rcases hK_F2 a' b' h1 h2 h3 h4 with hp | hm
        · left; rintro _ ⟨q, hq, rfl⟩; have := hp q hq; linarith
        · right; rintro _ ⟨q, hq, rfl⟩; have := hm q hq; linarith)
    ha₁ ha₂
    (by rintro _ ⟨q, hq, rfl⟩; have := hK1 q hq; linarith)
    (by rintro _ ⟨q, hq, rfl⟩; have := hK2 q hq; linarith)
    (by rcases hess1 with ⟨q₁, h1, q₁', h2, hne, e1, e2⟩
        exact ⟨(q₁.2, q₁.1), ⟨q₁, h1, rfl⟩, (q₁'.2, q₁'.1), ⟨q₁', h2, rfl⟩,
          fun heq => hne (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)), by linarith, by linarith⟩)
    (by rcases hess2 with ⟨q₂, h1, q₂', h2, hne, e1, e2⟩
        exact ⟨(q₂.2, q₂.1), ⟨q₂, h1, rfl⟩, (q₂'.2, q₂'.1), ⟨q₂', h2, rfl⟩,
          fun heq => hne (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)), by linarith, by linarith⟩)

theorem unique_F2_pos_abstract {n : ℕ} (hn : 1 ≤ (n : ℤ)) {K : Set Point}
    (hK_sq : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (hK_F1 : ∀ a' b' : ℤ, -(n : ℤ) ≤ a' → a' ≤ 0 → 1 ≤ b' → b' ≤ (n : ℤ) + 1 →
      (∀ q ∈ K, 0 ≤ q.1 - ((b' - a' : ℤ) : ℝ) * q.2 - (a' : ℝ)) ∨
      (∀ q ∈ K, q.1 - ((b' - a' : ℤ) : ℝ) * q.2 - (a' : ℝ) ≤ 0))
    {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : -(n : ℤ) ≤ a₁ ∧ a₁ ≤ 0 ∧ 1 ≤ b₁ ∧ b₁ ≤ (n : ℤ) + 1)
    (ha₂ : -(n : ℤ) ≤ a₂ ∧ a₂ ≤ 0 ∧ 1 ≤ b₂ ∧ b₂ ≤ (n : ℤ) + 1)
    (hK1 : ∀ q ∈ K, 0 ≤ q.1 + ((b₁ - a₁ : ℤ) : ℝ) * q.2 - (b₁ : ℝ))
    (hK2 : ∀ q ∈ K, 0 ≤ q.1 + ((b₂ - a₂ : ℤ) : ℝ) * q.2 - (b₂ : ℝ))
    (hess1 : ∃ q₁ ∈ K, ∃ q₁' ∈ K, q₁ ≠ q₁' ∧
      q₁.1 + ((b₁ - a₁ : ℤ) : ℝ) * q₁.2 - (b₁ : ℝ) = 0 ∧
      q₁'.1 + ((b₁ - a₁ : ℤ) : ℝ) * q₁'.2 - (b₁ : ℝ) = 0)
    (hess2 : ∃ q₂ ∈ K, ∃ q₂' ∈ K, q₂ ≠ q₂' ∧
      q₂.1 + ((b₂ - a₂ : ℤ) : ℝ) * q₂.2 - (b₂ : ℝ) = 0 ∧
      q₂'.1 + ((b₂ - a₂ : ℤ) : ℝ) * q₂'.2 - (b₂ : ℝ) = 0) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let K' : Set Point := (fun q => (q.2, q.1)) '' K
  exact unique_F4_pos_abstract (K := K') hn
    (by rintro _ ⟨q, hq, rfl⟩; have := hK_sq q hq; exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩)
    (by intro a' b' h1 h2 h3 h4
        rcases hK_F1 a' b' h1 h2 h3 h4 with hp | hm
        · right; rintro _ ⟨q, hq, rfl⟩; have := hp q hq; linarith
        · left; rintro _ ⟨q, hq, rfl⟩; have := hm q hq; linarith)
    ha₁ ha₂
    (by rintro _ ⟨q, hq, rfl⟩; have := hK1 q hq; linarith)
    (by rintro _ ⟨q, hq, rfl⟩; have := hK2 q hq; linarith)
    (by rcases hess1 with ⟨q₁, h1, q₁', h2, hne, e1, e2⟩
        exact ⟨(q₁.2, q₁.1), ⟨q₁, h1, rfl⟩, (q₁'.2, q₁'.1), ⟨q₁', h2, rfl⟩,
          fun heq => hne (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)), by linarith, by linarith⟩)
    (by rcases hess2 with ⟨q₂, h1, q₂', h2, hne, e1, e2⟩
        exact ⟨(q₂.2, q₂.1), ⟨q₂, h1, rfl⟩, (q₂'.2, q₂'.1), ⟨q₂', h2, rfl⟩,
          fun heq => hne (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)), by linarith, by linarith⟩)

theorem unique_F2_neg_abstract {n : ℕ} (hn : 1 ≤ (n : ℤ)) {K : Set Point}
    (hK_sq : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (hK_F1 : ∀ a' b' : ℤ, -(n : ℤ) ≤ a' → a' ≤ 0 → 1 ≤ b' → b' ≤ (n : ℤ) + 1 →
      (∀ q ∈ K, 0 ≤ q.1 - ((b' - a' : ℤ) : ℝ) * q.2 - (a' : ℝ)) ∨
      (∀ q ∈ K, q.1 - ((b' - a' : ℤ) : ℝ) * q.2 - (a' : ℝ) ≤ 0))
    {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : -(n : ℤ) ≤ a₁ ∧ a₁ ≤ 0 ∧ 1 ≤ b₁ ∧ b₁ ≤ (n : ℤ) + 1)
    (ha₂ : -(n : ℤ) ≤ a₂ ∧ a₂ ≤ 0 ∧ 1 ≤ b₂ ∧ b₂ ≤ (n : ℤ) + 1)
    (hK1 : ∀ q ∈ K, q.1 + ((b₁ - a₁ : ℤ) : ℝ) * q.2 - (b₁ : ℝ) ≤ 0)
    (hK2 : ∀ q ∈ K, q.1 + ((b₂ - a₂ : ℤ) : ℝ) * q.2 - (b₂ : ℝ) ≤ 0)
    (hess1 : ∃ q₁ ∈ K, ∃ q₁' ∈ K, q₁ ≠ q₁' ∧
      q₁.1 + ((b₁ - a₁ : ℤ) : ℝ) * q₁.2 - (b₁ : ℝ) = 0 ∧
      q₁'.1 + ((b₁ - a₁ : ℤ) : ℝ) * q₁'.2 - (b₁ : ℝ) = 0)
    (hess2 : ∃ q₂ ∈ K, ∃ q₂' ∈ K, q₂ ≠ q₂' ∧
      q₂.1 + ((b₂ - a₂ : ℤ) : ℝ) * q₂.2 - (b₂ : ℝ) = 0 ∧
      q₂'.1 + ((b₂ - a₂ : ℤ) : ℝ) * q₂'.2 - (b₂ : ℝ) = 0) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let K' : Set Point := (fun q => (q.2, q.1)) '' K
  exact unique_F4_neg_abstract (K := K') hn
    (by rintro _ ⟨q, hq, rfl⟩; have := hK_sq q hq; exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩)
    (by intro a' b' h1 h2 h3 h4
        rcases hK_F1 a' b' h1 h2 h3 h4 with hp | hm
        · right; rintro _ ⟨q, hq, rfl⟩; have := hp q hq; linarith
        · left; rintro _ ⟨q, hq, rfl⟩; have := hm q hq; linarith)
    ha₁ ha₂
    (by rintro _ ⟨q, hq, rfl⟩; have := hK1 q hq; linarith)
    (by rintro _ ⟨q, hq, rfl⟩; have := hK2 q hq; linarith)
    (by rcases hess1 with ⟨q₁, h1, q₁', h2, hne, e1, e2⟩
        exact ⟨(q₁.2, q₁.1), ⟨q₁, h1, rfl⟩, (q₁'.2, q₁'.1), ⟨q₁', h2, rfl⟩,
          fun heq => hne (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)), by linarith, by linarith⟩)
    (by rcases hess2 with ⟨q₂, h1, q₂', h2, hne, e1, e2⟩
        exact ⟨(q₂.2, q₂.1), ⟨q₂, h1, rfl⟩, (q₂'.2, q₂'.1), ⟨q₂', h2, rfl⟩,
          fun heq => hne (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)), by linarith, by linarith⟩)

def f34Finset (n : ℕ) : Finset AllLine :=
  squareLines ∪ {.diag1, .diag2} ∪
  (paramPairs n).image (fun ab => AllLine.f3 ab.1 ab.2) ∪
  (paramPairs n).image (fun ab => AllLine.f4 ab.1 ab.2)

def f12Finset (n : ℕ) : Finset AllLine :=
  squareLines ∪ {.diag1, .diag2} ∪
  (paramPairs n).image (fun ab => AllLine.f1 ab.1 ab.2) ∪
  (paramPairs n).image (fun ab => AllLine.f2 ab.1 ab.2)

lemma f34Finset_subset (n : ℕ) : f34Finset n ⊆ allLinesFinset n := by
  intro L hL
  simp only [f34Finset, allLinesFinset, drawingLines, Finset.mem_union] at hL ⊢
  rcases hL with ((h | h) | h) | h
  · left; exact h
  · right; left; left; left; left; exact h
  · right; left; right; exact h
  · right; right; exact h

lemma f12Finset_subset (n : ℕ) : f12Finset n ⊆ allLinesFinset n := by
  intro L hL
  simp only [f12Finset, allLinesFinset, drawingLines, Finset.mem_union] at hL ⊢
  rcases hL with ((h | h) | h) | h
  · left; exact h
  · right; left; left; left; left; exact h
  · right; left; left; left; right; exact h
  · right; left; left; right; exact h

lemma polyClosed_sq {S : Finset AllLine} {p q : Point}
    (hSq : squareLines ⊆ S) (hp : p ∈ unitSquareOpen) (hq : q ∈ polyClosed S p) :
    0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := by
  have hx0 := hq .x0 (hSq (by simp [squareLines]))
  have hx1 := hq .x1 (hSq (by simp [squareLines]))
  have hy0 := hq .y0 (hSq (by simp [squareLines]))
  have hy1 := hq .y1 (hSq (by simp [squareLines]))
  have h1 : 0 ≤ AllLine.x0.eval p := by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.1]
  have h2 : 0 ≤ AllLine.x1.eval p := by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.2.1]
  have h3 : 0 ≤ AllLine.y0.eval p := by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.2.2.1]
  have h4 : 0 ≤ AllLine.y1.eval p := by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.2.2.2]
  simp only [AllLine.sEval, AllLine.sgn] at hx0 hx1 hy0 hy1
  rw [if_pos h1] at hx0; rw [if_pos h2] at hx1; rw [if_pos h3] at hy0; rw [if_pos h4] at hy1
  simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hx0 hx1 hy0 hy1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma polyClosed_const_sign_F3 {n : ℕ} {S : Finset AllLine} {p : Point}
    (hdiag : AllLine.diag1 ∈ S)
    (hf3 : ∀ ab ∈ paramPairs n, AllLine.f3 ab.1 ab.2 ∈ S)
    (a b : ℤ) (ha1 : -(n : ℤ) ≤ a) (ha2 : a ≤ 0) (hb1 : 1 ≤ b) (hb2 : b ≤ (n : ℤ) + 1) :
    (∀ q ∈ polyClosed S p, 0 ≤ ((b - a : ℤ) : ℝ) * q.1 - q.2 + (a : ℝ)) ∨
    (∀ q ∈ polyClosed S p, ((b - a : ℤ) : ℝ) * q.1 - q.2 + (a : ℝ) ≤ 0) := by
  by_cases hd : b - a = 1
  · have ha0 : a = 0 := by omega
    have hb1' : b = 1 := by omega
    subst ha0; subst hb1'
    by_cases hp0 : 0 ≤ AllLine.diag1.eval p
    · left; intro q hq; have h := hq .diag1 hdiag
      simp only [AllLine.sEval, AllLine.sgn, if_pos hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      push_cast; linarith
    · right; intro q hq; have h := hq .diag1 hdiag
      simp only [AllLine.sEval, AllLine.sgn, if_neg hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      push_cast; linarith
  · have hmem : AllLine.f3 a b ∈ S := hf3 (a, b) (mem_paramPairs.mpr ⟨ha1, ha2, hb1, hb2, by omega⟩)
    by_cases hp0 : 0 ≤ (AllLine.f3 a b).eval p
    · left; intro q hq; have h := hq (.f3 a b) hmem
      simp only [AllLine.sEval, AllLine.sgn, if_pos hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      linarith
    · right; intro q hq; have h := hq (.f3 a b) hmem
      simp only [AllLine.sEval, AllLine.sgn, if_neg hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      linarith

lemma polyClosed_const_sign_F4 {n : ℕ} {S : Finset AllLine} {p : Point}
    (hdiag : AllLine.diag2 ∈ S)
    (hf4 : ∀ ab ∈ paramPairs n, AllLine.f4 ab.1 ab.2 ∈ S)
    (a b : ℤ) (ha1 : -(n : ℤ) ≤ a) (ha2 : a ≤ 0) (hb1 : 1 ≤ b) (hb2 : b ≤ (n : ℤ) + 1) :
    (∀ q ∈ polyClosed S p, 0 ≤ ((b - a : ℤ) : ℝ) * q.1 + q.2 - (b : ℝ)) ∨
    (∀ q ∈ polyClosed S p, ((b - a : ℤ) : ℝ) * q.1 + q.2 - (b : ℝ) ≤ 0) := by
  by_cases hd : b - a = 1
  · have ha0 : a = 0 := by omega
    have hb1' : b = 1 := by omega
    subst ha0; subst hb1'
    by_cases hp0 : 0 ≤ AllLine.diag2.eval p
    · left; intro q hq; have h := hq .diag2 hdiag
      simp only [AllLine.sEval, AllLine.sgn, if_pos hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      push_cast; linarith
    · right; intro q hq; have h := hq .diag2 hdiag
      simp only [AllLine.sEval, AllLine.sgn, if_neg hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      push_cast; linarith
  · have hmem : AllLine.f4 a b ∈ S := hf4 (a, b) (mem_paramPairs.mpr ⟨ha1, ha2, hb1, hb2, by omega⟩)
    by_cases hp0 : 0 ≤ (AllLine.f4 a b).eval p
    · left; intro q hq; have h := hq (.f4 a b) hmem
      simp only [AllLine.sEval, AllLine.sgn, if_pos hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      linarith
    · right; intro q hq; have h := hq (.f4 a b) hmem
      simp only [AllLine.sEval, AllLine.sgn, if_neg hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      linarith

lemma polyClosed_const_sign_F1 {n : ℕ} {S : Finset AllLine} {p : Point}
    (hdiag : AllLine.diag1 ∈ S)
    (hf1 : ∀ ab ∈ paramPairs n, AllLine.f1 ab.1 ab.2 ∈ S)
    (a b : ℤ) (ha1 : -(n : ℤ) ≤ a) (ha2 : a ≤ 0) (hb1 : 1 ≤ b) (hb2 : b ≤ (n : ℤ) + 1) :
    (∀ q ∈ polyClosed S p, 0 ≤ q.1 - ((b - a : ℤ) : ℝ) * q.2 - (a : ℝ)) ∨
    (∀ q ∈ polyClosed S p, q.1 - ((b - a : ℤ) : ℝ) * q.2 - (a : ℝ) ≤ 0) := by
  by_cases hd : b - a = 1
  · have ha0 : a = 0 := by omega
    have hb1' : b = 1 := by omega
    subst ha0; subst hb1'
    by_cases hp0 : 0 ≤ AllLine.diag1.eval p
    · left; intro q hq; have h := hq .diag1 hdiag
      simp only [AllLine.sEval, AllLine.sgn, if_pos hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      push_cast; linarith
    · right; intro q hq; have h := hq .diag1 hdiag
      simp only [AllLine.sEval, AllLine.sgn, if_neg hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      push_cast; linarith
  · have hmem : AllLine.f1 a b ∈ S := hf1 (a, b) (mem_paramPairs.mpr ⟨ha1, ha2, hb1, hb2, by omega⟩)
    by_cases hp0 : 0 ≤ (AllLine.f1 a b).eval p
    · left; intro q hq; have h := hq (.f1 a b) hmem
      simp only [AllLine.sEval, AllLine.sgn, if_pos hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      linarith
    · right; intro q hq; have h := hq (.f1 a b) hmem
      simp only [AllLine.sEval, AllLine.sgn, if_neg hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      linarith

lemma polyClosed_const_sign_F2 {n : ℕ} {S : Finset AllLine} {p : Point}
    (hdiag : AllLine.diag2 ∈ S)
    (hf2 : ∀ ab ∈ paramPairs n, AllLine.f2 ab.1 ab.2 ∈ S)
    (a b : ℤ) (ha1 : -(n : ℤ) ≤ a) (ha2 : a ≤ 0) (hb1 : 1 ≤ b) (hb2 : b ≤ (n : ℤ) + 1) :
    (∀ q ∈ polyClosed S p, 0 ≤ q.1 + ((b - a : ℤ) : ℝ) * q.2 - (b : ℝ)) ∨
    (∀ q ∈ polyClosed S p, q.1 + ((b - a : ℤ) : ℝ) * q.2 - (b : ℝ) ≤ 0) := by
  by_cases hd : b - a = 1
  · have ha0 : a = 0 := by omega
    have hb1' : b = 1 := by omega
    subst ha0; subst hb1'
    by_cases hp0 : 0 ≤ AllLine.diag2.eval p
    · left; intro q hq; have h := hq .diag2 hdiag
      simp only [AllLine.sEval, AllLine.sgn, if_pos hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      push_cast; linarith
    · right; intro q hq; have h := hq .diag2 hdiag
      simp only [AllLine.sEval, AllLine.sgn, if_neg hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      push_cast; linarith
  · have hmem : AllLine.f2 a b ∈ S := hf2 (a, b) (mem_paramPairs.mpr ⟨ha1, ha2, hb1, hb2, by omega⟩)
    by_cases hp0 : 0 ≤ (AllLine.f2 a b).eval p
    · left; intro q hq; have h := hq (.f2 a b) hmem
      simp only [AllLine.sEval, AllLine.sgn, if_pos hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      linarith
    · right; intro q hq; have h := hq (.f2 a b) hmem
      simp only [AllLine.sEval, AllLine.sgn, if_neg hp0] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      linarith

def slotOf (p : Point) (L : AllLine) : Fin 8 :=
  match L with
  | .y0 => 0
  | .diag1 => 1
  | .diag2 => 3
  | .f1 _ _ => if 0 ≤ L.eval p then 1 else 0
  | .f2 _ _ => if 0 ≤ L.eval p then 2 else 3
  | .f3 _ _ => if 0 ≤ L.eval p then 4 else 5
  | .f4 _ _ => if 0 ≤ L.eval p then 6 else 7
  | _ => 0

private lemma slotOf_injOn_essential {n : ℕ} (hn : 1 ≤ (n : ℤ)) {p : Point}
    (hp : p ∈ openRegions n) (hpTB1 : p.2 < p.1) (hpTB2 : p.1 + p.2 < 1) :
    let E := essentialOf (allLinesFinset n) p
    Set.InjOn (slotOf p) (E : Set AllLine) ∧
    (∀ L ∈ E,
      (slotOf p L = 0 → L = .y0 ∨ ∃ a b, L = .f1 a b ∧ ¬ 0 ≤ (AllLine.f1 a b).eval p) ∧
      (slotOf p L = 1 → L = .diag1 ∨ ∃ a b, L = .f1 a b ∧ 0 ≤ (AllLine.f1 a b).eval p) ∧
      (slotOf p L = 2 → ∃ a b, L = .f2 a b ∧ 0 ≤ (AllLine.f2 a b).eval p) ∧
      (slotOf p L = 3 → L = .diag2 ∨ ∃ a b, L = .f2 a b ∧ ¬ 0 ≤ (AllLine.f2 a b).eval p) ∧
      (slotOf p L = 4 → ∃ a b, L = .f3 a b ∧ 0 ≤ (AllLine.f3 a b).eval p) ∧
      (slotOf p L = 5 → ∃ a b, L = .f3 a b ∧ ¬ 0 ≤ (AllLine.f3 a b).eval p) ∧
      (slotOf p L = 6 → ∃ a b, L = .f4 a b ∧ 0 ≤ (AllLine.f4 a b).eval p) ∧
      (slotOf p L = 7 → ∃ a b, L = .f4 a b ∧ ¬ 0 ≤ (AllLine.f4 a b).eval p)) ∧
    (AllLine.y0 ∈ E → ∀ a b, AllLine.f2 a b ∈ E → 0 ≤ (AllLine.f2 a b).eval p → False) ∧
    (AllLine.diag1 ∈ E → ∀ a b, AllLine.f3 a b ∈ E → 0 ≤ (AllLine.f3 a b).eval p → False) ∧
    (AllLine.diag2 ∈ E → ∀ a b, AllLine.f4 a b ∈ E → ¬ 0 ≤ (AllLine.f4 a b).eval p → False) := by
  set S := allLinesFinset n
  set K := polyClosed S p
  set E := essentialOf S p
  have hSq : squareLines ⊆ S := fun L hL => Finset.mem_union_left _ hL
  have hK_sq : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 :=
    fun q hq => polyClosed_sq hSq hp.1 hq
  have hdiag1_S : AllLine.diag1 ∈ S :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide)))))
  have hdiag2_S : AllLine.diag2 ∈ S :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide)))))
  have hK_TB : ∀ q ∈ K, q.2 ≤ q.1 ∧ q.1 + q.2 ≤ 1 := by
    intro q hq
    have h1 := hq .diag1 hdiag1_S
    have h2 := hq .diag2 hdiag2_S
    have hp1 : 0 ≤ AllLine.diag1.eval p := by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
    have hp2 : ¬ 0 ≤ AllLine.diag2.eval p := by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
    simp only [AllLine.sEval, AllLine.sgn, if_pos hp1, if_neg hp2] at h1 h2; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hx0_not : AllLine.x0 ∉ E := by
    intro hmem
    rcases (mem_essentialOf.mp hmem).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
    have s1 := hK_sq q₁ h1; have s2 := hK_sq q₂ h2
    have t1 := hK_TB q₁ h1; have t2 := hK_TB q₂ h2
    exact hne (Prod.ext (by linarith) (by linarith))
  have hx1_not : AllLine.x1 ∉ E := by
    intro hmem
    rcases (mem_essentialOf.mp hmem).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
    have s1 := hK_sq q₁ h1; have s2 := hK_sq q₂ h2
    have t1 := hK_TB q₁ h1; have t2 := hK_TB q₂ h2
    exact hne (Prod.ext (by linarith) (by linarith))
  have hy1_not : AllLine.y1 ∉ E := by
    intro hmem
    rcases (mem_essentialOf.mp hmem).2 with ⟨q₁, h1, _, _, _, e1, _⟩
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1
    have t1 := hK_TB q₁ h1
    linarith
  have hK_F1 := polyClosed_const_sign_F1 (S := S) (p := p) hdiag1_S
    (fun ab hab => Finset.mem_union_right _ (by simp only [drawingLines, Finset.mem_union, Finset.mem_image]; left; left; left; right; exact ⟨ab, hab, rfl⟩))
  have hK_F2 := polyClosed_const_sign_F2 (S := S) (p := p) hdiag2_S
    (fun ab hab => Finset.mem_union_right _ (by simp only [drawingLines, Finset.mem_union, Finset.mem_image]; left; left; right; exact ⟨ab, hab, rfl⟩))
  have hK_F3 := polyClosed_const_sign_F3 (S := S) (p := p) hdiag1_S
    (fun ab hab => Finset.mem_union_right _ (by simp only [drawingLines, Finset.mem_union, Finset.mem_image]; left; right; exact ⟨ab, hab, rfl⟩))
  have hK_F4 := polyClosed_const_sign_F4 (S := S) (p := p) hdiag2_S
    (fun ab hab => Finset.mem_union_right _ (by simp only [drawingLines, Finset.mem_union, Finset.mem_image]; right; exact ⟨ab, hab, rfl⟩))
  have hsign_pos : ∀ L ∈ E, 0 ≤ L.eval p → ∀ q ∈ K, 0 ≤ L.eval q := by
    intro L hL hp0 q hq
    have h := hq L (mem_essentialOf.mp hL).1
    simp only [AllLine.sEval, AllLine.sgn, if_pos hp0] at h; linarith
  have hsign_neg : ∀ L ∈ E, ¬ 0 ≤ L.eval p → ∀ q ∈ K, L.eval q ≤ 0 := by
    intro L hL hp0 q hq
    have h := hq L (mem_essentialOf.mp hL).1
    simp only [AllLine.sEval, AllLine.sgn, if_neg hp0] at h; linarith
  have hy0_blocks_B1 : AllLine.y0 ∈ E → ∀ a b, AllLine.f1 a b ∈ E → ¬ 0 ≤ (AllLine.f1 a b).eval p → False := by
    intro hy0 a b hf1 hneg
    rcases (mem_essentialOf.mp hy0).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
    have eq1 : q₁.2 = 0 := by linarith
    have eq2 : q₂.2 = 0 := by linarith
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hf1).1
    have hle1 := hsign_neg _ hf1 hneg q₁ h1
    have hle2 := hsign_neg _ hf1 hneg q₂ h2
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC, eq1, eq2, mul_zero] at hle1 hle2
    have s1 := hK_sq q₁ h1; have s2 := hK_sq q₂ h2
    have ha0 : (a : ℝ) ≤ 0 := by exact_mod_cast hv.2.1
    have hq10 : q₁.1 = 0 := by linarith
    have hq20 : q₂.1 = 0 := by linarith
    exact hne (Prod.ext (by linarith) (by linarith))
  have hy0_blocks_B2 : AllLine.y0 ∈ E → ∀ a b, AllLine.f2 a b ∈ E → 0 ≤ (AllLine.f2 a b).eval p → False := by
    intro hy0 a b hf2 hpos
    rcases (mem_essentialOf.mp hy0).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
    have eq1 : q₁.2 = 0 := by linarith
    have eq2 : q₂.2 = 0 := by linarith
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hf2).1
    have hge1 := hsign_pos _ hf2 hpos q₁ h1
    have hge2 := hsign_pos _ hf2 hpos q₂ h2
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC, eq1, eq2, mul_zero] at hge1 hge2
    have s1 := hK_sq q₁ h1; have s2 := hK_sq q₂ h2
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hv.2.2.1
    have hq11 : q₁.1 = 1 := by linarith
    have hq21 : q₂.1 = 1 := by linarith
    exact hne (Prod.ext (by linarith) (by linarith))
  have hdiag1_blocks_T1 : AllLine.diag1 ∈ E → ∀ a b, AllLine.f1 a b ∈ E → 0 ≤ (AllLine.f1 a b).eval p → False := by
    intro hd1 a b hf1 hpos
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hf1).1
    have heq := unique_F1_pos_abstract (K := K) hn hK_sq hK_F2
      (a₁ := 0) (b₁ := 1) (a₂ := a) (b₂ := b) (by omega) ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
      (by intro q hq; have := hK_TB q hq; push_cast; linarith)
      (by intro q hq; have := hsign_pos _ hf1 hpos q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
      (by rcases (mem_essentialOf.mp hd1).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
          simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
          exact ⟨q₁, h1, q₂, h2, hne, by push_cast; linarith, by push_cast; linarith⟩)
      (by rcases (mem_essentialOf.mp hf1).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
          simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
          exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
    have hd := hv.2.2.2.2; omega
  have hdiag1_blocks_L3 : AllLine.diag1 ∈ E → ∀ a b, AllLine.f3 a b ∈ E → 0 ≤ (AllLine.f3 a b).eval p → False := by
    intro hd1 a b hf3 hpos
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hf3).1
    have heq := unique_F3_pos_abstract (K := K) hn hK_sq hK_F4
      (a₁ := 0) (b₁ := 1) (a₂ := a) (b₂ := b) (by omega) ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
      (by intro q hq; have := hK_TB q hq; push_cast; linarith)
      (by intro q hq; have := hsign_pos _ hf3 hpos q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
      (by rcases (mem_essentialOf.mp hd1).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
          simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
          exact ⟨q₁, h1, q₂, h2, hne, by push_cast; linarith, by push_cast; linarith⟩)
      (by rcases (mem_essentialOf.mp hf3).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
          simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
          exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
    have hd := hv.2.2.2.2; omega
  have hdiag2_blocks_T2 : AllLine.diag2 ∈ E → ∀ a b, AllLine.f2 a b ∈ E → ¬ 0 ≤ (AllLine.f2 a b).eval p → False := by
    intro hd2 a b hf2 hneg
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hf2).1
    have heq := unique_F2_neg_abstract (K := K) hn hK_sq hK_F1
      (a₁ := 0) (b₁ := 1) (a₂ := a) (b₂ := b) (by omega) ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
      (by intro q hq; have := hK_TB q hq; push_cast; linarith)
      (by intro q hq; have := hsign_neg _ hf2 hneg q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
      (by rcases (mem_essentialOf.mp hd2).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
          simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
          exact ⟨q₁, h1, q₂, h2, hne, by push_cast; linarith, by push_cast; linarith⟩)
      (by rcases (mem_essentialOf.mp hf2).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
          simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
          exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
    have hd := hv.2.2.2.2; omega
  have hdiag2_blocks_R4 : AllLine.diag2 ∈ E → ∀ a b, AllLine.f4 a b ∈ E → ¬ 0 ≤ (AllLine.f4 a b).eval p → False := by
    intro hd2 a b hf4 hneg
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hf4).1
    have heq := unique_F4_neg_abstract (K := K) hn hK_sq hK_F3
      (a₁ := 0) (b₁ := 1) (a₂ := a) (b₂ := b) (by omega) ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
      (by intro q hq; have := hK_TB q hq; push_cast; linarith)
      (by intro q hq; have := hsign_neg _ hf4 hneg q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
      (by rcases (mem_essentialOf.mp hd2).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
          simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
          exact ⟨q₁, h1, q₂, h2, hne, by push_cast; linarith, by push_cast; linarith⟩)
      (by rcases (mem_essentialOf.mp hf4).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
          simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
          exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
    have hd := hv.2.2.2.2; omega
  have hslot_class : ∀ L ∈ E,
      (slotOf p L = 0 → L = .y0 ∨ ∃ a b, L = .f1 a b ∧ ¬ 0 ≤ (AllLine.f1 a b).eval p) ∧
      (slotOf p L = 1 → L = .diag1 ∨ ∃ a b, L = .f1 a b ∧ 0 ≤ (AllLine.f1 a b).eval p) ∧
      (slotOf p L = 2 → ∃ a b, L = .f2 a b ∧ 0 ≤ (AllLine.f2 a b).eval p) ∧
      (slotOf p L = 3 → L = .diag2 ∨ ∃ a b, L = .f2 a b ∧ ¬ 0 ≤ (AllLine.f2 a b).eval p) ∧
      (slotOf p L = 4 → ∃ a b, L = .f3 a b ∧ 0 ≤ (AllLine.f3 a b).eval p) ∧
      (slotOf p L = 5 → ∃ a b, L = .f3 a b ∧ ¬ 0 ≤ (AllLine.f3 a b).eval p) ∧
      (slotOf p L = 6 → ∃ a b, L = .f4 a b ∧ 0 ≤ (AllLine.f4 a b).eval p) ∧
      (slotOf p L = 7 → ∃ a b, L = .f4 a b ∧ ¬ 0 ≤ (AllLine.f4 a b).eval p) := by
    intro L hLE
    cases L with
    | x0 => exact absurd hLE hx0_not
    | x1 => exact absurd hLE hx1_not
    | y1 => exact absurd hLE hy1_not
    | y0 => exact ⟨fun _ => Or.inl rfl, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
              fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    | diag1 => exact ⟨fun h => (by cases h), fun _ => Or.inl rfl, fun h => (by cases h), fun h => (by cases h),
              fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    | diag2 => exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun _ => Or.inl rfl,
              fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    | f1 a b =>
      by_cases hs : 0 ≤ (AllLine.f1 a b).eval p
      · have hval : slotOf p (.f1 a b) = 1 := by simp only [slotOf, if_pos hs]
        exact ⟨fun h => (by rw [hval] at h; cases h), fun _ => Or.inr ⟨a, b, rfl, hs⟩,
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h)⟩
      · have hval : slotOf p (.f1 a b) = 0 := by simp only [slotOf, if_neg hs]
        exact ⟨fun _ => Or.inr ⟨a, b, rfl, hs⟩, fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h)⟩
    | f2 a b =>
      by_cases hs : 0 ≤ (AllLine.f2 a b).eval p
      · have hval : slotOf p (.f2 a b) = 2 := by simp only [slotOf, if_pos hs]
        exact ⟨fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun _ => ⟨a, b, rfl, hs⟩, fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h)⟩
      · have hval : slotOf p (.f2 a b) = 3 := by simp only [slotOf, if_neg hs]
        exact ⟨fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun _ => Or.inr ⟨a, b, rfl, hs⟩,
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h)⟩
    | f3 a b =>
      by_cases hs : 0 ≤ (AllLine.f3 a b).eval p
      · have hval : slotOf p (.f3 a b) = 4 := by simp only [slotOf, if_pos hs]
        exact ⟨fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun _ => ⟨a, b, rfl, hs⟩, fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h)⟩
      · have hval : slotOf p (.f3 a b) = 5 := by simp only [slotOf, if_neg hs]
        exact ⟨fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun _ => ⟨a, b, rfl, hs⟩,
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h)⟩
    | f4 a b =>
      by_cases hs : 0 ≤ (AllLine.f4 a b).eval p
      · have hval : slotOf p (.f4 a b) = 6 := by simp only [slotOf, if_pos hs]
        exact ⟨fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun _ => ⟨a, b, rfl, hs⟩, fun h => (by rw [hval] at h; cases h)⟩
      · have hval : slotOf p (.f4 a b) = 7 := by simp only [slotOf, if_neg hs]
        exact ⟨fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun h => (by rw [hval] at h; cases h),
          fun h => (by rw [hval] at h; cases h), fun _ => ⟨a, b, rfl, hs⟩⟩
  have hinj : Set.InjOn (slotOf p) (E : Set AllLine) := by
    intro L₁ hL₁ L₂ hL₂ hslot
    have hL₁E : L₁ ∈ E := hL₁
    have hL₂E : L₂ ∈ E := hL₂
    have hc1 := hslot_class L₁ hL₁E
    have hc2 := hslot_class L₂ hL₂E
    generalize hs_eq : slotOf p L₁ = sv
    have hs1 : slotOf p L₁ = sv := hs_eq
    have hs2 : slotOf p L₂ = sv := hslot.symm.trans hs_eq
    fin_cases sv
    · rcases hc1.1 hs1 with rfl | ⟨a₁, b₁, rfl, hneg1⟩ <;> rcases hc2.1 hs2 with rfl | ⟨a₂, b₂, rfl, hneg2⟩
      · rfl
      · exact absurd (hy0_blocks_B1 hL₁E a₂ b₂ hL₂E hneg2) id
      · exact absurd (hy0_blocks_B1 hL₂E a₁ b₁ hL₁E hneg1) id
      · have hv1 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₁E).1
        have hv2 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₂E).1
        have heq := unique_F1_neg_abstract (K := K) hn hK_sq hK_F2
          ⟨hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1⟩
          (fun q hq => by have := hsign_neg _ hL₁E hneg1 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (fun q hq => by have := hsign_neg _ hL₂E hneg2 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (by rcases (mem_essentialOf.mp hL₁E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
          (by rcases (mem_essentialOf.mp hL₂E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        congr 1; exact heq.1; exact heq.2
    · rcases hc1.2.1 hs1 with rfl | ⟨a₁, b₁, rfl, hpos1⟩ <;> rcases hc2.2.1 hs2 with rfl | ⟨a₂, b₂, rfl, hpos2⟩
      · rfl
      · exact absurd (hdiag1_blocks_T1 hL₁E a₂ b₂ hL₂E hpos2) id
      · exact absurd (hdiag1_blocks_T1 hL₂E a₁ b₁ hL₁E hpos1) id
      · have hv1 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₁E).1
        have hv2 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₂E).1
        have heq := unique_F1_pos_abstract (K := K) hn hK_sq hK_F2
          ⟨hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1⟩
          (fun q hq => by have := hsign_pos _ hL₁E hpos1 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (fun q hq => by have := hsign_pos _ hL₂E hpos2 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (by rcases (mem_essentialOf.mp hL₁E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
          (by rcases (mem_essentialOf.mp hL₂E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        congr 1; exact heq.1; exact heq.2
    · rcases hc1.2.2.1 hs1 with ⟨a₁, b₁, rfl, hpos1⟩
      rcases hc2.2.2.1 hs2 with ⟨a₂, b₂, rfl, hpos2⟩
      have hv1 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₁E).1
      have hv2 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₂E).1
      have heq := unique_F2_pos_abstract (K := K) hn hK_sq hK_F1
        ⟨hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1⟩
        (fun q hq => by have := hsign_pos _ hL₁E hpos1 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (fun q hq => by have := hsign_pos _ hL₂E hpos2 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (by rcases (mem_essentialOf.mp hL₁E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        (by rcases (mem_essentialOf.mp hL₂E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
      congr 1; exact heq.1; exact heq.2
    · rcases hc1.2.2.2.1 hs1 with rfl | ⟨a₁, b₁, rfl, hneg1⟩ <;> rcases hc2.2.2.2.1 hs2 with rfl | ⟨a₂, b₂, rfl, hneg2⟩
      · rfl
      · exact absurd (hdiag2_blocks_T2 hL₁E a₂ b₂ hL₂E hneg2) id
      · exact absurd (hdiag2_blocks_T2 hL₂E a₁ b₁ hL₁E hneg1) id
      · have hv1 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₁E).1
        have hv2 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₂E).1
        have heq := unique_F2_neg_abstract (K := K) hn hK_sq hK_F1
          ⟨hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1⟩
          (fun q hq => by have := hsign_neg _ hL₁E hneg1 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (fun q hq => by have := hsign_neg _ hL₂E hneg2 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (by rcases (mem_essentialOf.mp hL₁E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
          (by rcases (mem_essentialOf.mp hL₂E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        congr 1; exact heq.1; exact heq.2
    · rcases hc1.2.2.2.2.1 hs1 with ⟨a₁, b₁, rfl, hpos1⟩
      rcases hc2.2.2.2.2.1 hs2 with ⟨a₂, b₂, rfl, hpos2⟩
      have hv1 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₁E).1
      have hv2 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₂E).1
      have heq := unique_F3_pos_abstract (K := K) hn hK_sq hK_F4
        ⟨hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1⟩
        (fun q hq => by have := hsign_pos _ hL₁E hpos1 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (fun q hq => by have := hsign_pos _ hL₂E hpos2 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (by rcases (mem_essentialOf.mp hL₁E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        (by rcases (mem_essentialOf.mp hL₂E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
      congr 1; exact heq.1; exact heq.2
    · rcases hc1.2.2.2.2.2.1 hs1 with ⟨a₁, b₁, rfl, hneg1⟩
      rcases hc2.2.2.2.2.2.1 hs2 with ⟨a₂, b₂, rfl, hneg2⟩
      have hv1 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₁E).1
      have hv2 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₂E).1
      have heq := unique_F3_neg_abstract (K := K) hn hK_sq hK_F4
        ⟨hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1⟩
        (fun q hq => by have := hsign_neg _ hL₁E hneg1 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (fun q hq => by have := hsign_neg _ hL₂E hneg2 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (by rcases (mem_essentialOf.mp hL₁E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        (by rcases (mem_essentialOf.mp hL₂E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
      congr 1; exact heq.1; exact heq.2
    · rcases hc1.2.2.2.2.2.2.1 hs1 with ⟨a₁, b₁, rfl, hpos1⟩
      rcases hc2.2.2.2.2.2.2.1 hs2 with ⟨a₂, b₂, rfl, hpos2⟩
      have hv1 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₁E).1
      have hv2 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₂E).1
      have heq := unique_F4_pos_abstract (K := K) hn hK_sq hK_F3
        ⟨hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1⟩
        (fun q hq => by have := hsign_pos _ hL₁E hpos1 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (fun q hq => by have := hsign_pos _ hL₂E hpos2 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (by rcases (mem_essentialOf.mp hL₁E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        (by rcases (mem_essentialOf.mp hL₂E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
      congr 1; exact heq.1; exact heq.2
    · rcases hc1.2.2.2.2.2.2.2 hs1 with ⟨a₁, b₁, rfl, hneg1⟩
      rcases hc2.2.2.2.2.2.2.2 hs2 with ⟨a₂, b₂, rfl, hneg2⟩
      have hv1 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₁E).1
      have hv2 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL₂E).1
      have heq := unique_F4_neg_abstract (K := K) hn hK_sq hK_F3
        ⟨hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1⟩
        (fun q hq => by have := hsign_neg _ hL₁E hneg1 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (fun q hq => by have := hsign_neg _ hL₂E hneg2 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (by rcases (mem_essentialOf.mp hL₁E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        (by rcases (mem_essentialOf.mp hL₂E).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
      congr 1; exact heq.1; exact heq.2
  exact ⟨hinj, hslot_class, hy0_blocks_B2, hdiag1_blocks_L3, hdiag2_blocks_R4⟩

theorem extract_eight_lines {n : ℕ} (hn : 1 ≤ (n : ℤ)) {p : Point}
    (hp : p ∈ openRegions n) (hpTB1 : p.2 < p.1) (hpTB2 : p.1 + p.2 < 1)
    (hcard8 : 8 ≤ (essentialOf (allLinesFinset n) p).card) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ a₈ b₈ : ℤ,
      let E := essentialOf (allLinesFinset n) p
      AllLine.f3 a₁ b₁ ∈ E ∧ 0 < (AllLine.f3 a₁ b₁).eval p ∧
      AllLine.f3 a₂ b₂ ∈ E ∧ (AllLine.f3 a₂ b₂).eval p < 0 ∧
      AllLine.f4 a₃ b₃ ∈ E ∧ (AllLine.f4 a₃ b₃).eval p < 0 ∧
      AllLine.f4 a₄ b₄ ∈ E ∧ 0 < (AllLine.f4 a₄ b₄).eval p ∧
      AllLine.f1 a₅ b₅ ∈ E ∧ (AllLine.f1 a₅ b₅).eval p < 0 ∧
      AllLine.f1 a₆ b₆ ∈ E ∧ 0 < (AllLine.f1 a₆ b₆).eval p ∧
      AllLine.f2 a₇ b₇ ∈ E ∧ (AllLine.f2 a₇ b₇).eval p < 0 ∧
      AllLine.f2 a₈ b₈ ∈ E ∧ 0 < (AllLine.f2 a₈ b₈).eval p ∧
      E = {.f3 a₁ b₁, .f3 a₂ b₂, .f4 a₃ b₃, .f4 a₄ b₄,
           .f1 a₅ b₅, .f1 a₆ b₆, .f2 a₇ b₇, .f2 a₈ b₈} := by
  set E := essentialOf (allLinesFinset n) p
  obtain ⟨hinj, hslot_class, hy0_blocks_B2, hdiag1_blocks_L3, hdiag2_blocks_R4⟩ :=
    slotOf_injOn_essential hn hp hpTB1 hpTB2
  have himg_card : (E.image (slotOf p)).card = E.card := Finset.card_image_of_injOn hinj
  have hle_univ : (E.image (slotOf p)).card ≤ 8 := by
    have := Finset.card_le_univ (E.image (slotOf p)); simpa using this
  have hcard_eq8 : (E.image (slotOf p)).card = 8 := by omega
  have himg_univ : E.image (slotOf p) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard_eq8)
  have hhit : ∀ i : Fin 8, ∃ L ∈ E, slotOf p L = i := by
    intro i
    have : i ∈ E.image (slotOf p) := by rw [himg_univ]; exact Finset.mem_univ i
    exact Finset.mem_image.mp this
  rcases hhit 4 with ⟨L_L3, hL3E, hL3s⟩
  rcases hhit 5 with ⟨L_R3, hR3E, hR3s⟩
  rcases hhit 7 with ⟨L_R4, hR4E, hR4s⟩
  rcases hhit 6 with ⟨L_L4, hL4E, hL4s⟩
  rcases hhit 0 with ⟨L_B1, hB1E, hB1s⟩
  rcases hhit 1 with ⟨L_T1, hT1E, hT1s⟩
  rcases hhit 3 with ⟨L_T2, hT2E, hT2s⟩
  rcases hhit 2 with ⟨L_B2, hB2E, hB2s⟩
  rcases (hslot_class L_B2 hB2E).2.2.1 hB2s with ⟨a₈, b₈, rfl, hB2_ge⟩
  rcases (hslot_class L_L3 hL3E).2.2.2.2.1 hL3s with ⟨a₁, b₁, rfl, hL3_ge⟩
  rcases (hslot_class L_R3 hR3E).2.2.2.2.2.1 hR3s with ⟨a₂, b₂, rfl, hR3_ng⟩
  rcases (hslot_class L_L4 hL4E).2.2.2.2.2.2.1 hL4s with ⟨a₄, b₄, rfl, hL4_ge⟩
  rcases (hslot_class L_R4 hR4E).2.2.2.2.2.2.2 hR4s with ⟨a₃, b₃, rfl, hR4_ng⟩
  have hB2_pos : 0 < (AllLine.f2 a₈ b₈).eval p :=
    lt_of_le_of_ne hB2_ge (eval_ne_zero_of_mem_openRegions hp (mem_essentialOf.mp hB2E).1).symm
  have hL3_pos : 0 < (AllLine.f3 a₁ b₁).eval p :=
    lt_of_le_of_ne hL3_ge (eval_ne_zero_of_mem_openRegions hp (mem_essentialOf.mp hL3E).1).symm
  have hR3_neg : (AllLine.f3 a₂ b₂).eval p < 0 := lt_of_not_ge hR3_ng
  have hL4_pos : 0 < (AllLine.f4 a₄ b₄).eval p :=
    lt_of_le_of_ne hL4_ge (eval_ne_zero_of_mem_openRegions hp (mem_essentialOf.mp hL4E).1).symm
  have hR4_neg : (AllLine.f4 a₃ b₃).eval p < 0 := lt_of_not_ge hR4_ng
  have hy0_not : AllLine.y0 ∉ E := fun hy0 => hy0_blocks_B2 hy0 a₈ b₈ hB2E hB2_ge
  have hd1_not : AllLine.diag1 ∉ E := fun hd1 => hdiag1_blocks_L3 hd1 a₁ b₁ hL3E hL3_ge
  have hd2_not : AllLine.diag2 ∉ E := fun hd2 => hdiag2_blocks_R4 hd2 a₃ b₃ hR4E hR4_ng
  rcases (hslot_class L_B1 hB1E).1 hB1s with rfl | ⟨a₅, b₅, rfl, hB1_ng⟩
  · exact absurd hB1E hy0_not
  rcases (hslot_class L_T1 hT1E).2.1 hT1s with rfl | ⟨a₆, b₆, rfl, hT1_ge⟩
  · exact absurd hT1E hd1_not
  rcases (hslot_class L_T2 hT2E).2.2.2.1 hT2s with rfl | ⟨a₇, b₇, rfl, hT2_ng⟩
  · exact absurd hT2E hd2_not
  have hB1_neg : (AllLine.f1 a₅ b₅).eval p < 0 := lt_of_not_ge hB1_ng
  have hT1_pos : 0 < (AllLine.f1 a₆ b₆).eval p :=
    lt_of_le_of_ne hT1_ge (eval_ne_zero_of_mem_openRegions hp (mem_essentialOf.mp hT1E).1).symm
  have hT2_neg : (AllLine.f2 a₇ b₇).eval p < 0 := lt_of_not_ge hT2_ng
  refine ⟨a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, a₅, b₅, a₆, b₆, a₇, b₇, a₈, b₈,
    hL3E, hL3_pos, hR3E, hR3_neg, hR4E, hR4_neg, hL4E, hL4_pos,
    hB1E, hB1_neg, hT1E, hT1_pos, hT2E, hT2_neg, hB2E, hB2_pos, ?_⟩
  ext L; constructor
  · intro hLE
    have h0 : slotOf p (.f1 a₅ b₅) = 0 := hB1s
    have h1 : slotOf p (.f1 a₆ b₆) = 1 := hT1s
    have h2 : slotOf p (.f2 a₈ b₈) = 2 := hB2s
    have h3 : slotOf p (.f2 a₇ b₇) = 3 := hT2s
    have h4 : slotOf p (.f3 a₁ b₁) = 4 := hL3s
    have h5 : slotOf p (.f3 a₂ b₂) = 5 := hR3s
    have h6 : slotOf p (.f4 a₄ b₄) = 6 := hL4s
    have h7 : slotOf p (.f4 a₃ b₃) = 7 := hR4s
    simp only [Finset.mem_insert, Finset.mem_singleton]
    generalize hsi : slotOf p L = sv
    fin_cases sv
    · right; right; right; right; left; exact hinj hLE hB1E (hsi.trans h0.symm)
    · right; right; right; right; right; left; exact hinj hLE hT1E (hsi.trans h1.symm)
    · right; right; right; right; right; right; right; exact hinj hLE hB2E (hsi.trans h2.symm)
    · right; right; right; right; right; right; left; exact hinj hLE hT2E (hsi.trans h3.symm)
    · left; exact hinj hLE hL3E (hsi.trans h4.symm)
    · right; left; exact hinj hLE hR3E (hsi.trans h5.symm)
    · right; right; right; left; exact hinj hLE hL4E (hsi.trans h6.symm)
    · right; right; left; exact hinj hLE hR4E (hsi.trans h7.symm)
  · intro hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end

end OEIS_A337641_Bridge


namespace OEIS_A337641_Final

open OMA.S_oeis_a337641
open OEIS_A337641_Geom
open OEIS_A337641_Diamond
open OEIS_A337641_Extract
open OEIS_A337641_Bridge
open scoped Classical

noncomputable section

lemma empty_QV_of_four {n : ℕ} (hn : 1 ≤ (n : ℤ)) {p : Point}
    (hp : p ∈ openRegions n) (hpTB1 : p.2 < p.1) (hpTB2 : p.1 + p.2 < 1)
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℤ}
    (hL3E : AllLine.f3 a₁ b₁ ∈ essentialOf (allLinesFinset n) p) (hL3p : 0 < (AllLine.f3 a₁ b₁).eval p)
    (hR3E : AllLine.f3 a₂ b₂ ∈ essentialOf (allLinesFinset n) p) (hR3p : (AllLine.f3 a₂ b₂).eval p < 0)
    (hR4E : AllLine.f4 a₃ b₃ ∈ essentialOf (allLinesFinset n) p) (hR4p : (AllLine.f4 a₃ b₃).eval p < 0)
    (hL4E : AllLine.f4 a₄ b₄ ∈ essentialOf (allLinesFinset n) p) (hL4p : 0 < (AllLine.f4 a₄ b₄).eval p) :
    (∀ a b : ℤ, -(n : ℤ) ≤ a → a ≤ 0 → 1 ≤ b → b ≤ (n : ℤ) + 1 →
      ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
        y < ((b₁ - a₁ : ℤ) : ℝ) * x + (a₁ : ℝ) →
        ((b₂ - a₂ : ℤ) : ℝ) * x + (a₂ : ℝ) < y →
        ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * x) < y →
        y < ((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * x) →
        y ≠ ((b - a : ℤ) : ℝ) * x + (a : ℝ)) ∧
    (∀ a b : ℤ, -(n : ℤ) ≤ a → a ≤ 0 → 1 ≤ b → b ≤ (n : ℤ) + 1 →
      ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
        y < ((b₁ - a₁ : ℤ) : ℝ) * x + (a₁ : ℝ) →
        ((b₂ - a₂ : ℤ) : ℝ) * x + (a₂ : ℝ) < y →
        ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * x) < y →
        y < ((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * x) →
        y ≠ ((b : ℝ) - ((b - a : ℤ) : ℝ) * x)) := by
  set SV := f34Finset n
  set KV := polyClosed SV p
  set EV := essentialOf SV p
  have hSV_sub : SV ⊆ allLinesFinset n := f34Finset_subset n
  have hSV_valid : ∀ L ∈ SV, L.valid n := fun L hL => valid_of_mem_allLinesFinset (hSV_sub hL)
  have hSV_pos : ∀ L ∈ SV, 0 < L.sEval p p := fun L hL =>
    AllLine.sEval_pos_self (eval_ne_zero_of_mem_openRegions hp (hSV_sub hL))
  have hK_sub_KV : polyClosed (allLinesFinset n) p ⊆ KV := fun q hq L hL => hq L (hSV_sub hL)
  have hSq_SV : squareLines ⊆ SV := fun L hL => by
    simp only [SV, f34Finset, Finset.mem_union]; left; left; left; exact hL
  have hKV_sq : ∀ q ∈ KV, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := fun q hq => polyClosed_sq hSq_SV hp.1 hq
  have hd1_SV : AllLine.diag1 ∈ SV := by simp [SV, f34Finset]
  have hd2_SV : AllLine.diag2 ∈ SV := by simp [SV, f34Finset]
  have hKV_F3 := polyClosed_const_sign_F3 (S := SV) (p := p) hd1_SV
    (fun ab hab => by simp only [SV, f34Finset, Finset.mem_union, Finset.mem_image]; left; right; exact ⟨ab, hab, rfl⟩)
  have hKV_F4 := polyClosed_const_sign_F4 (S := SV) (p := p) hd2_SV
    (fun ab hab => by simp only [SV, f34Finset, Finset.mem_union, Finset.mem_image]; right; exact ⟨ab, hab, rfl⟩)
  have hlift : ∀ L, L ∈ essentialOf (allLinesFinset n) p → L ∈ SV → L ∈ EV := by
    intro L hLE hLSV
    rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    exact mem_essentialOf.mpr ⟨hLSV, q₁, hK_sub_KV h1, q₂, hK_sub_KV h2, hne, e1, e2⟩
  have hL3_SV : AllLine.f3 a₁ b₁ ∈ SV := by
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL3E).1
    simp only [SV, f34Finset, Finset.mem_union, Finset.mem_image]; left; right
    exact ⟨(a₁, b₁), mem_paramPairs.mpr hv, rfl⟩
  have hR3_SV : AllLine.f3 a₂ b₂ ∈ SV := by
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hR3E).1
    simp only [SV, f34Finset, Finset.mem_union, Finset.mem_image]; left; right
    exact ⟨(a₂, b₂), mem_paramPairs.mpr hv, rfl⟩
  have hR4_SV : AllLine.f4 a₃ b₃ ∈ SV := by
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hR4E).1
    simp only [SV, f34Finset, Finset.mem_union, Finset.mem_image]; right
    exact ⟨(a₃, b₃), mem_paramPairs.mpr hv, rfl⟩
  have hL4_SV : AllLine.f4 a₄ b₄ ∈ SV := by
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL4E).1
    simp only [SV, f34Finset, Finset.mem_union, Finset.mem_image]; right
    exact ⟨(a₄, b₄), mem_paramPairs.mpr hv, rfl⟩
  have hL3_EV : AllLine.f3 a₁ b₁ ∈ EV := hlift _ hL3E hL3_SV
  have hR3_EV : AllLine.f3 a₂ b₂ ∈ EV := hlift _ hR3E hR3_SV
  have hR4_EV : AllLine.f4 a₃ b₃ ∈ EV := hlift _ hR4E hR4_SV
  have hL4_EV : AllLine.f4 a₄ b₄ ∈ EV := hlift _ hL4E hL4_SV
  have hsign_pos : ∀ L ∈ EV, 0 ≤ L.eval p → ∀ q ∈ KV, 0 ≤ L.eval q := by
    intro L hL hp0 q hq; have h := hq L (mem_essentialOf.mp hL).1
    simp only [AllLine.sEval, AllLine.sgn, if_pos hp0] at h; linarith
  have hsign_neg : ∀ L ∈ EV, ¬ 0 ≤ L.eval p → ∀ q ∈ KV, L.eval q ≤ 0 := by
    intro L hL hp0 q hq; have h := hq L (mem_essentialOf.mp hL).1
    simp only [AllLine.sEval, AllLine.sgn, if_neg hp0] at h; linarith
  have hEV_sub : ∀ L ∈ EV, L = .f3 a₁ b₁ ∨ L = .f3 a₂ b₂ ∨ L = .f4 a₃ b₃ ∨ L = .f4 a₄ b₄ ∨ L = .y0 ∨ L = .y1 := by
    intro L hLE
    have hLSV : L ∈ SV := (mem_essentialOf.mp hLE).1
    have hLv : L.valid n := hSV_valid L hLSV
    have hL_not_f12 : ∀ a b, L ≠ .f1 a b ∧ L ≠ .f2 a b := by
      intro a b
      simp only [SV, f34Finset, squareLines, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hLSV
      rcases hLSV with (((rfl | rfl | rfl | rfl) | (rfl | rfl)) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp
    cases L with
    | y0 => right; right; right; right; left; rfl
    | y1 => right; right; right; right; right; rfl
    | f1 a b => exact absurd rfl (hL_not_f12 a b).1
    | f2 a b => exact absurd rfl (hL_not_f12 a b).2
    | x0 =>
      exfalso
      rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
      have eq1 : q₁.1 = 0 := by linarith
      have eq2 : q₂.1 = 0 := by linarith
      have hge1 := hsign_pos _ hL3_EV (le_of_lt hL3p) q₁ h1
      have hge2 := hsign_pos _ hL3_EV (le_of_lt hL3p) q₂ h2
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC, eq1, eq2, mul_zero] at hge1 hge2
      have s1 := hKV_sq q₁ h1; have s2 := hKV_sq q₂ h2
      have ha₁0 : (a₁ : ℝ) ≤ 0 := by exact_mod_cast (hSV_valid _ hL3_SV).2.1
      exact hne (Prod.ext (by linarith) (by linarith))
    | x1 =>
      exfalso
      rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
      have hle1 := hsign_neg _ hR3_EV (not_le_of_gt hR3p) q₁ h1
      have hle2 := hsign_neg _ hR3_EV (not_le_of_gt hR3p) q₂ h2
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hle1 hle2
      have s1 := hKV_sq q₁ h1; have s2 := hKV_sq q₂ h2
      have hb₂1 : (1 : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast (hSV_valid _ hR3_SV).2.2.1
      have hq1x : q₁.1 = 1 := by linarith
      have hq2x : q₂.1 = 1 := by linarith
      rw [hq1x] at hle1; rw [hq2x] at hle2; push_cast at hle1 hle2
      exact hne (Prod.ext (by linarith) (by linarith))
    | diag1 =>
      exfalso
      have hv1 := hSV_valid _ hL3_SV
      have heq := unique_F3_pos_abstract (K := KV) hn hKV_sq hKV_F4
        (a₁ := 0) (b₁ := 1) (a₂ := a₁) (b₂ := b₁) (by omega) ⟨hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1⟩
        (by intro q hq; have := hsign_pos _ hLE (by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith) q hq
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; push_cast; linarith)
        (by intro q hq; have := hsign_pos _ hL3_EV (le_of_lt hL3p) q hq
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by push_cast; linarith, by push_cast; linarith⟩)
        (by rcases (mem_essentialOf.mp hL3_EV).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
      have hd := hv1.2.2.2.2; omega
    | diag2 =>
      exfalso
      have hv3 := hSV_valid _ hR4_SV
      have heq := unique_F4_neg_abstract (K := KV) hn hKV_sq hKV_F3
        (a₁ := 0) (b₁ := 1) (a₂ := a₃) (b₂ := b₃) (by omega) ⟨hv3.1, hv3.2.1, hv3.2.2.1, hv3.2.2.2.1⟩
        (by intro q hq; have := hsign_neg _ hLE (by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith) q hq
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; push_cast; linarith)
        (by intro q hq; have := hsign_neg _ hR4_EV (not_le_of_gt hR4p) q hq
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by push_cast; linarith, by push_cast; linarith⟩)
        (by rcases (mem_essentialOf.mp hR4_EV).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
      have hd := hv3.2.2.2.2; omega
    | f3 a b =>
      by_cases hp0 : 0 ≤ (AllLine.f3 a b).eval p
      · left
        have hv1 := hSV_valid _ hL3_SV
        have heq := unique_F3_pos_abstract (K := KV) hn hKV_sq hKV_F4
          ⟨hLv.1, hLv.2.1, hLv.2.2.1, hLv.2.2.2.1⟩ ⟨hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1⟩
          (fun q hq => by have := hsign_pos _ hLE hp0 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (fun q hq => by have := hsign_pos _ hL3_EV (le_of_lt hL3p) q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
          (by rcases (mem_essentialOf.mp hL3_EV).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        congr 1; exact heq.1; exact heq.2
      · right; left
        have hv2 := hSV_valid _ hR3_SV
        have heq := unique_F3_neg_abstract (K := KV) hn hKV_sq hKV_F4
          ⟨hLv.1, hLv.2.1, hLv.2.2.1, hLv.2.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1⟩
          (fun q hq => by have := hsign_neg _ hLE hp0 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (fun q hq => by have := hsign_neg _ hR3_EV (not_le_of_gt hR3p) q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
          (by rcases (mem_essentialOf.mp hR3_EV).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        congr 1; exact heq.1; exact heq.2
    | f4 a b =>
      by_cases hp0 : 0 ≤ (AllLine.f4 a b).eval p
      · right; right; right; left
        have hv4 := hSV_valid _ hL4_SV
        have heq := unique_F4_pos_abstract (K := KV) hn hKV_sq hKV_F3
          ⟨hLv.1, hLv.2.1, hLv.2.2.1, hLv.2.2.2.1⟩ ⟨hv4.1, hv4.2.1, hv4.2.2.1, hv4.2.2.2.1⟩
          (fun q hq => by have := hsign_pos _ hLE hp0 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (fun q hq => by have := hsign_pos _ hL4_EV (le_of_lt hL4p) q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
          (by rcases (mem_essentialOf.mp hL4_EV).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        congr 1; exact heq.1; exact heq.2
      · right; right; left
        have hv3 := hSV_valid _ hR4_SV
        have heq := unique_F4_neg_abstract (K := KV) hn hKV_sq hKV_F3
          ⟨hLv.1, hLv.2.1, hLv.2.2.1, hLv.2.2.2.1⟩ ⟨hv3.1, hv3.2.1, hv3.2.2.1, hv3.2.2.2.1⟩
          (fun q hq => by have := hsign_neg _ hLE hp0 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (fun q hq => by have := hsign_neg _ hR4_EV (not_le_of_gt hR4p) q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
          (by rcases (mem_essentialOf.mp hR4_EV).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        congr 1; exact heq.1; exact heq.2
  have hno_vanish : ∀ (L : AllLine), L ∈ SV → ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
      y < ((b₁ - a₁ : ℤ) : ℝ) * x + (a₁ : ℝ) →
      ((b₂ - a₂ : ℤ) : ℝ) * x + (a₂ : ℝ) < y →
      ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * x) < y →
      y < ((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * x) →
      L.eval (x, y) ≠ 0 := by
    intro L hLSV x y hx0 hx1 hy0 hy1 h1 h2 h3 h4 hev
    have hmem_open : (x, y) ∈ {q : Point | ∀ L' ∈ EV, 0 < L'.sEval p q} := by
      intro L' hL'E
      rcases hEV_sub L' hL'E with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hL3p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      · simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hR3p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      · simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hR4p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      · simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hL4p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      · have hy0p : 0 ≤ AllLine.y0.eval p := by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.1.2.2.1]
        simp only [AllLine.sEval, AllLine.sgn, if_pos hy0p]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      · have hy1p : 0 ≤ AllLine.y1.eval p := by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.1.2.2.2]
        simp only [AllLine.sEval, AllLine.sgn, if_pos hy1p]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
    have hopen : IsOpen {q : Point | ∀ L' ∈ EV, 0 < L'.sEval p q} := by
      have heq : {q : Point | ∀ L' ∈ EV, 0 < L'.sEval p q} = ⋂ L' ∈ EV, {q | 0 < L'.sEval p q} := by ext q; simp
      rw [heq]; exact isOpen_biInter_finset fun L' _ => isOpen_lt continuous_const (L'.continuous_sEval p)
    rcases Metric.isOpen_iff.mp hopen (x, y) hmem_open with ⟨ρ, hρ_pos, hball⟩
    set nvec : Point := (L.sA p, L.sB p)
    set ε : ℝ := ρ / (2 * (‖nvec‖ + 1))
    have hε_pos : 0 < ε := div_pos hρ_pos (by linarith [norm_nonneg nvec])
    set q' : Point := (x, y) + (-ε) • nvec
    have hq'_ball : q' ∈ Metric.ball (x, y) ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q' - (x, y) = (-ε) • nvec := by simp [q']
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos]
      dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg nvec])]; nlinarith [norm_nonneg nvec]
    have hq'_KV : q' ∈ KV := by
      dsimp only [KV]
      rw [polyClosed_eq_essential hSV_valid hSV_pos]
      intro L' hL'E; exact le_of_lt (hball hq'_ball L' hL'E)
    have hge := hq'_KV L hLSV
    have hL0 : L.sEval p (x, y) = 0 := (L.sEval_eq_zero_iff p (x, y)).mpr hev
    have hq'_eval : L.sEval p q' = L.sEval p (x, y) - ε * (L.sA p ^ 2 + L.sB p ^ 2) := by
      simp only [q', nvec, AllLine.sEval_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hsq := L.sNormal_sq_pos p
    nlinarith only [hge, hL0, hq'_eval, hsq, hε_pos]
  constructor
  · intro a b ha1 ha2 hb1 hb2 x y hx0 hx1 hy0 hy1 h1 h2 h3 h4 heq
    by_cases hd : b - a = 1
    · have ha0 : a = 0 := by omega
      have hb1' : b = 1 := by omega
      subst ha0; subst hb1'
      apply hno_vanish .diag1 hd1_SV x y hx0 hx1 hy0 hy1 h1 h2 h3 h4
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; push_cast at heq; linarith
    · apply hno_vanish (.f3 a b) (by simp only [SV, f34Finset, Finset.mem_union, Finset.mem_image]; left; right; exact ⟨(a, b), mem_paramPairs.mpr ⟨ha1, ha2, hb1, hb2, by omega⟩, rfl⟩)
        x y hx0 hx1 hy0 hy1 h1 h2 h3 h4
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
  · intro a b ha1 ha2 hb1 hb2 x y hx0 hx1 hy0 hy1 h1 h2 h3 h4 heq
    by_cases hd : b - a = 1
    · have ha0 : a = 0 := by omega
      have hb1' : b = 1 := by omega
      subst ha0; subst hb1'
      apply hno_vanish .diag2 hd2_SV x y hx0 hx1 hy0 hy1 h1 h2 h3 h4
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; push_cast at heq; linarith
    · apply hno_vanish (.f4 a b) (by simp only [SV, f34Finset, Finset.mem_union, Finset.mem_image]; right; exact ⟨(a, b), mem_paramPairs.mpr ⟨ha1, ha2, hb1, hb2, by omega⟩, rfl⟩)
        x y hx0 hx1 hy0 hy1 h1 h2 h3 h4
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith

lemma empty_QH_swap_of_four {n : ℕ} (hn : 1 ≤ (n : ℤ)) {p : Point}
    (hp : p ∈ openRegions n) (hpTB1 : p.2 < p.1) (hpTB2 : p.1 + p.2 < 1)
    {a₅ b₅ a₆ b₆ a₇ b₇ a₈ b₈ : ℤ}
    (hB1E : AllLine.f1 a₅ b₅ ∈ essentialOf (allLinesFinset n) p) (hB1p : (AllLine.f1 a₅ b₅).eval p < 0)
    (hT1E : AllLine.f1 a₆ b₆ ∈ essentialOf (allLinesFinset n) p) (hT1p : 0 < (AllLine.f1 a₆ b₆).eval p)
    (hT2E : AllLine.f2 a₇ b₇ ∈ essentialOf (allLinesFinset n) p) (hT2p : (AllLine.f2 a₇ b₇).eval p < 0)
    (hB2E : AllLine.f2 a₈ b₈ ∈ essentialOf (allLinesFinset n) p) (hB2p : 0 < (AllLine.f2 a₈ b₈).eval p) :
    (∀ a b : ℤ, -(n : ℤ) ≤ a → a ≤ 0 → 1 ≤ b → b ≤ (n : ℤ) + 1 →
      ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
        y < ((b₅ - a₅ : ℤ) : ℝ) * x + (a₅ : ℝ) →
        ((b₆ - a₆ : ℤ) : ℝ) * x + (a₆ : ℝ) < y →
        ((b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * x) < y →
        y < ((b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * x) →
        y ≠ ((b - a : ℤ) : ℝ) * x + (a : ℝ)) ∧
    (∀ a b : ℤ, -(n : ℤ) ≤ a → a ≤ 0 → 1 ≤ b → b ≤ (n : ℤ) + 1 →
      ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
        y < ((b₅ - a₅ : ℤ) : ℝ) * x + (a₅ : ℝ) →
        ((b₆ - a₆ : ℤ) : ℝ) * x + (a₆ : ℝ) < y →
        ((b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * x) < y →
        y < ((b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * x) →
        y ≠ ((b : ℝ) - ((b - a : ℤ) : ℝ) * x)) := by
  set SH := f12Finset n
  set KH := polyClosed SH p
  set EH := essentialOf SH p
  have hSH_sub : SH ⊆ allLinesFinset n := f12Finset_subset n
  have hSH_valid : ∀ L ∈ SH, L.valid n := fun L hL => valid_of_mem_allLinesFinset (hSH_sub hL)
  have hSH_pos : ∀ L ∈ SH, 0 < L.sEval p p := fun L hL =>
    AllLine.sEval_pos_self (eval_ne_zero_of_mem_openRegions hp (hSH_sub hL))
  have hK_sub_KH : polyClosed (allLinesFinset n) p ⊆ KH := fun q hq L hL => hq L (hSH_sub hL)
  have hSq_SH : squareLines ⊆ SH := fun L hL => by
    simp only [SH, f12Finset, Finset.mem_union]; left; left; left; exact hL
  have hKH_sq : ∀ q ∈ KH, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := fun q hq => polyClosed_sq hSq_SH hp.1 hq
  have hd1_SH : AllLine.diag1 ∈ SH := by simp [SH, f12Finset]
  have hd2_SH : AllLine.diag2 ∈ SH := by simp [SH, f12Finset]
  have hKH_F1 := polyClosed_const_sign_F1 (S := SH) (p := p) hd1_SH
    (fun ab hab => by simp only [SH, f12Finset, Finset.mem_union, Finset.mem_image]; left; right; exact ⟨ab, hab, rfl⟩)
  have hKH_F2 := polyClosed_const_sign_F2 (S := SH) (p := p) hd2_SH
    (fun ab hab => by simp only [SH, f12Finset, Finset.mem_union, Finset.mem_image]; right; exact ⟨ab, hab, rfl⟩)
  have hlift : ∀ L, L ∈ essentialOf (allLinesFinset n) p → L ∈ SH → L ∈ EH := by
    intro L hLE hLSH
    rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    exact mem_essentialOf.mpr ⟨hLSH, q₁, hK_sub_KH h1, q₂, hK_sub_KH h2, hne, e1, e2⟩
  have hB1_SH : AllLine.f1 a₅ b₅ ∈ SH := by
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hB1E).1
    simp only [SH, f12Finset, Finset.mem_union, Finset.mem_image]; left; right; exact ⟨(a₅, b₅), mem_paramPairs.mpr hv, rfl⟩
  have hT1_SH : AllLine.f1 a₆ b₆ ∈ SH := by
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hT1E).1
    simp only [SH, f12Finset, Finset.mem_union, Finset.mem_image]; left; right; exact ⟨(a₆, b₆), mem_paramPairs.mpr hv, rfl⟩
  have hT2_SH : AllLine.f2 a₇ b₇ ∈ SH := by
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hT2E).1
    simp only [SH, f12Finset, Finset.mem_union, Finset.mem_image]; right; exact ⟨(a₇, b₇), mem_paramPairs.mpr hv, rfl⟩
  have hB2_SH : AllLine.f2 a₈ b₈ ∈ SH := by
    have hv := valid_of_mem_allLinesFinset (mem_essentialOf.mp hB2E).1
    simp only [SH, f12Finset, Finset.mem_union, Finset.mem_image]; right; exact ⟨(a₈, b₈), mem_paramPairs.mpr hv, rfl⟩
  have hB1_EH : AllLine.f1 a₅ b₅ ∈ EH := hlift _ hB1E hB1_SH
  have hT1_EH : AllLine.f1 a₆ b₆ ∈ EH := hlift _ hT1E hT1_SH
  have hT2_EH : AllLine.f2 a₇ b₇ ∈ EH := hlift _ hT2E hT2_SH
  have hB2_EH : AllLine.f2 a₈ b₈ ∈ EH := hlift _ hB2E hB2_SH
  have hsign_pos : ∀ L ∈ EH, 0 ≤ L.eval p → ∀ q ∈ KH, 0 ≤ L.eval q := by
    intro L hL hp0 q hq; have h := hq L (mem_essentialOf.mp hL).1
    simp only [AllLine.sEval, AllLine.sgn, if_pos hp0] at h; linarith
  have hsign_neg : ∀ L ∈ EH, ¬ 0 ≤ L.eval p → ∀ q ∈ KH, L.eval q ≤ 0 := by
    intro L hL hp0 q hq; have h := hq L (mem_essentialOf.mp hL).1
    simp only [AllLine.sEval, AllLine.sgn, if_neg hp0] at h; linarith
  have hEH_sub : ∀ L ∈ EH, L = .f1 a₅ b₅ ∨ L = .f1 a₆ b₆ ∨ L = .f2 a₇ b₇ ∨ L = .f2 a₈ b₈ ∨ L = .x0 ∨ L = .x1 := by
    intro L hLE
    have hLSH : L ∈ SH := (mem_essentialOf.mp hLE).1
    have hLv : L.valid n := hSH_valid L hLSH
    have hL_not_f34 : ∀ a b, L ≠ .f3 a b ∧ L ≠ .f4 a b := by
      intro a b
      simp only [SH, f12Finset, squareLines, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hLSH
      rcases hLSH with (((rfl | rfl | rfl | rfl) | (rfl | rfl)) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp
    cases L with
    | x0 => right; right; right; right; left; rfl
    | x1 => right; right; right; right; right; rfl
    | f3 a b => exact absurd rfl (hL_not_f34 a b).1
    | f4 a b => exact absurd rfl (hL_not_f34 a b).2
    | y0 =>
      exfalso
      rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
      have eq1 : q₁.2 = 0 := by linarith
      have eq2 : q₂.2 = 0 := by linarith
      have hle1 := hsign_neg _ hB1_EH (not_le_of_gt hB1p) q₁ h1
      have hle2 := hsign_neg _ hB1_EH (not_le_of_gt hB1p) q₂ h2
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC, eq1, eq2, mul_zero] at hle1 hle2
      have s1 := hKH_sq q₁ h1; have s2 := hKH_sq q₂ h2
      have ha₅0 : (a₅ : ℝ) ≤ 0 := by exact_mod_cast (hSH_valid _ hB1_SH).2.1
      exact hne (Prod.ext (by linarith) (by linarith))
    | y1 =>
      exfalso
      rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
      have hge1 := hsign_pos _ hT1_EH (le_of_lt hT1p) q₁ h1
      have hge2 := hsign_pos _ hT1_EH (le_of_lt hT1p) q₂ h2
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hge1 hge2
      have s1 := hKH_sq q₁ h1; have s2 := hKH_sq q₂ h2
      have hb₆1 : (1 : ℝ) ≤ (b₆ : ℝ) := by exact_mod_cast (hSH_valid _ hT1_SH).2.2.1
      have hq1y : q₁.2 = 1 := by linarith
      have hq2y : q₂.2 = 1 := by linarith
      rw [hq1y] at hge1; rw [hq2y] at hge2; push_cast at hge1 hge2
      exact hne (Prod.ext (by linarith) (by linarith))
    | diag1 =>
      exfalso
      have hv6 := hSH_valid _ hT1_SH
      have heq := unique_F1_pos_abstract (K := KH) hn hKH_sq hKH_F2
        (a₁ := 0) (b₁ := 1) (a₂ := a₆) (b₂ := b₆) (by omega) ⟨hv6.1, hv6.2.1, hv6.2.2.1, hv6.2.2.2.1⟩
        (by intro q hq; have := hsign_pos _ hLE (by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith) q hq
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; push_cast; linarith)
        (by intro q hq; have := hsign_pos _ hT1_EH (le_of_lt hT1p) q hq
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by push_cast; linarith, by push_cast; linarith⟩)
        (by rcases (mem_essentialOf.mp hT1_EH).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
      have hd := hv6.2.2.2.2; omega
    | diag2 =>
      exfalso
      have hv7 := hSH_valid _ hT2_SH
      have heq := unique_F2_neg_abstract (K := KH) hn hKH_sq hKH_F1
        (a₁ := 0) (b₁ := 1) (a₂ := a₇) (b₂ := b₇) (by omega) ⟨hv7.1, hv7.2.1, hv7.2.2.1, hv7.2.2.2.1⟩
        (by intro q hq; have := hsign_neg _ hLE (by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith) q hq
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; push_cast; linarith)
        (by intro q hq; have := hsign_neg _ hT2_EH (not_le_of_gt hT2p) q hq
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
        (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by push_cast; linarith, by push_cast; linarith⟩)
        (by rcases (mem_essentialOf.mp hT2_EH).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
            simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
            exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
      have hd := hv7.2.2.2.2; omega
    | f1 a b =>
      by_cases hp0 : 0 ≤ (AllLine.f1 a b).eval p
      · right; left
        have hv6 := hSH_valid _ hT1_SH
        have heq := unique_F1_pos_abstract (K := KH) hn hKH_sq hKH_F2
          ⟨hLv.1, hLv.2.1, hLv.2.2.1, hLv.2.2.2.1⟩ ⟨hv6.1, hv6.2.1, hv6.2.2.1, hv6.2.2.2.1⟩
          (fun q hq => by have := hsign_pos _ hLE hp0 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (fun q hq => by have := hsign_pos _ hT1_EH (le_of_lt hT1p) q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
          (by rcases (mem_essentialOf.mp hT1_EH).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        congr 1; exact heq.1; exact heq.2
      · left
        have hv5 := hSH_valid _ hB1_SH
        have heq := unique_F1_neg_abstract (K := KH) hn hKH_sq hKH_F2
          ⟨hLv.1, hLv.2.1, hLv.2.2.1, hLv.2.2.2.1⟩ ⟨hv5.1, hv5.2.1, hv5.2.2.1, hv5.2.2.2.1⟩
          (fun q hq => by have := hsign_neg _ hLE hp0 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (fun q hq => by have := hsign_neg _ hB1_EH (not_le_of_gt hB1p) q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
          (by rcases (mem_essentialOf.mp hB1_EH).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        congr 1; exact heq.1; exact heq.2
    | f2 a b =>
      by_cases hp0 : 0 ≤ (AllLine.f2 a b).eval p
      · right; right; right; left
        have hv8 := hSH_valid _ hB2_SH
        have heq := unique_F2_pos_abstract (K := KH) hn hKH_sq hKH_F1
          ⟨hLv.1, hLv.2.1, hLv.2.2.1, hLv.2.2.2.1⟩ ⟨hv8.1, hv8.2.1, hv8.2.2.1, hv8.2.2.2.1⟩
          (fun q hq => by have := hsign_pos _ hLE hp0 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (fun q hq => by have := hsign_pos _ hB2_EH (le_of_lt hB2p) q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
          (by rcases (mem_essentialOf.mp hB2_EH).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        congr 1; exact heq.1; exact heq.2
      · right; right; left
        have hv7 := hSH_valid _ hT2_SH
        have heq := unique_F2_neg_abstract (K := KH) hn hKH_sq hKH_F1
          ⟨hLv.1, hLv.2.1, hLv.2.2.1, hLv.2.2.2.1⟩ ⟨hv7.1, hv7.2.1, hv7.2.2.1, hv7.2.2.2.1⟩
          (fun q hq => by have := hsign_neg _ hLE hp0 q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (fun q hq => by have := hsign_neg _ hT2_EH (not_le_of_gt hT2p) q hq; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at this; linarith)
          (by rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
          (by rcases (mem_essentialOf.mp hT2_EH).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
              simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at e1 e2
              exact ⟨q₁, h1, q₂, h2, hne, by linarith, by linarith⟩)
        congr 1; exact heq.1; exact heq.2
  have hno_vanish : ∀ (L : AllLine), L ∈ SH → ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
      y < ((b₅ - a₅ : ℤ) : ℝ) * x + (a₅ : ℝ) →
      ((b₆ - a₆ : ℤ) : ℝ) * x + (a₆ : ℝ) < y →
      ((b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * x) < y →
      y < ((b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * x) →
      L.eval (y, x) ≠ 0 := by
    intro L hLSH x y hx0 hx1 hy0 hy1 h1 h2 h3 h4 hev
    have hmem_open : (y, x) ∈ {q : Point | ∀ L' ∈ EH, 0 < L'.sEval p q} := by
      intro L' hL'E
      rcases hEH_sub L' hL'E with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hB1p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      · simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hT1p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      · simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hT2p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      · simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hB2p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      · have hx0p : 0 ≤ AllLine.x0.eval p := by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.1.1]
        simp only [AllLine.sEval, AllLine.sgn, if_pos hx0p]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      · have hx1p : 0 ≤ AllLine.x1.eval p := by simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith [hp.1.2.1]
        simp only [AllLine.sEval, AllLine.sgn, if_pos hx1p]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
    have hopen : IsOpen {q : Point | ∀ L' ∈ EH, 0 < L'.sEval p q} := by
      have heq : {q : Point | ∀ L' ∈ EH, 0 < L'.sEval p q} = ⋂ L' ∈ EH, {q | 0 < L'.sEval p q} := by ext q; simp
      rw [heq]; exact isOpen_biInter_finset fun L' _ => isOpen_lt continuous_const (L'.continuous_sEval p)
    rcases Metric.isOpen_iff.mp hopen (y, x) hmem_open with ⟨ρ, hρ_pos, hball⟩
    set nvec : Point := (L.sA p, L.sB p)
    set ε : ℝ := ρ / (2 * (‖nvec‖ + 1))
    have hε_pos : 0 < ε := div_pos hρ_pos (by linarith [norm_nonneg nvec])
    set q' : Point := (y, x) + (-ε) • nvec
    have hq'_ball : q' ∈ Metric.ball (y, x) ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q' - (y, x) = (-ε) • nvec := by simp [q']
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos]
      dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg nvec])]; nlinarith [norm_nonneg nvec]
    have hq'_KH : q' ∈ KH := by
      dsimp only [KH]
      rw [polyClosed_eq_essential hSH_valid hSH_pos]
      intro L' hL'E; exact le_of_lt (hball hq'_ball L' hL'E)
    have hge := hq'_KH L hLSH
    have hL0 : L.sEval p (y, x) = 0 := (L.sEval_eq_zero_iff p (y, x)).mpr hev
    have hq'_eval : L.sEval p q' = L.sEval p (y, x) - ε * (L.sA p ^ 2 + L.sB p ^ 2) := by
      simp only [q', nvec, AllLine.sEval_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hsq := L.sNormal_sq_pos p
    nlinarith only [hge, hL0, hq'_eval, hsq, hε_pos]
  constructor
  · intro a b ha1 ha2 hb1 hb2 x y hx0 hx1 hy0 hy1 h1 h2 h3 h4 heq
    by_cases hd : b - a = 1
    · have ha0 : a = 0 := by omega
      have hb1' : b = 1 := by omega
      subst ha0; subst hb1'
      apply hno_vanish .diag1 hd1_SH x y hx0 hx1 hy0 hy1 h1 h2 h3 h4
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; push_cast at heq; linarith
    · apply hno_vanish (.f1 a b) (by simp only [SH, f12Finset, Finset.mem_union, Finset.mem_image]; left; right; exact ⟨(a, b), mem_paramPairs.mpr ⟨ha1, ha2, hb1, hb2, by omega⟩, rfl⟩)
        x y hx0 hx1 hy0 hy1 h1 h2 h3 h4
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
  · intro a b ha1 ha2 hb1 hb2 x y hx0 hx1 hy0 hy1 h1 h2 h3 h4 heq
    by_cases hd : b - a = 1
    · have ha0 : a = 0 := by omega
      have hb1' : b = 1 := by omega
      subst ha0; subst hb1'
      apply hno_vanish .diag2 hd2_SH x y hx0 hx1 hy0 hy1 h1 h2 h3 h4
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; push_cast at heq; linarith
    · apply hno_vanish (.f2 a b) (by simp only [SH, f12Finset, Finset.mem_union, Finset.mem_image]; right; exact ⟨(a, b), mem_paramPairs.mpr ⟨ha1, ha2, hb1, hb2, by omega⟩, rfl⟩)
        x y hx0 hx1 hy0 hy1 h1 h2 h3 h4
      simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith

end

end OEIS_A337641_Final


namespace OEIS_A337641_Close

open OMA.S_oeis_a337641
open OEIS_A337641_Geom
open OEIS_A337641_Diamond
open OEIS_A337641_Extract
open OEIS_A337641_Bridge
open OEIS_A337641_Final
open scoped Classical

noncomputable section

private lemma quad_vL_R3_int {a₁ b₁ a₂ b₂ a₄ b₄ : ℤ}
    (hden : (0 : ℤ) < (b₄ - a₁) + (b₁ - a₄))
    (hr : ((b₂ - a₂ : ℤ) : ℝ) * (((b₄ - a₁ : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ)) + (a₂ : ℝ) <
          ((b₁ * b₄ - a₁ * a₄ : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ)) :
    (0 : ℤ) < (b₁ - a₄) * (a₁ - a₂) + (b₄ - a₁) * (b₁ - b₂) := by
  have hd : (0 : ℝ) < (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ) := by exact_mod_cast hden
  have hne := ne_of_gt hd
  have hdiff : ((b₁ * b₄ - a₁ * a₄ : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ) -
      (((b₂ - a₂ : ℤ) : ℝ) * (((b₄ - a₁ : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ)) + (a₂ : ℝ)) =
      (((b₁ - a₄) * (a₁ - a₂) + (b₄ - a₁) * (b₁ - b₂) : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ) := by
    push_cast at hne ⊢; field_simp [hne]; ring
  have hpos : (0 : ℝ) < (((b₁ - a₄) * (a₁ - a₂) + (b₄ - a₁) * (b₁ - b₂) : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ) := by
    linarith
  exact_mod_cast (div_pos_iff_of_pos_right hd).mp hpos

private lemma quad_vL_R4_int {a₁ b₁ a₃ b₃ a₄ b₄ : ℤ}
    (hden : (0 : ℤ) < (b₄ - a₁) + (b₁ - a₄))
    (hr : ((b₁ * b₄ - a₁ * a₄ : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ) <
          (b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * (((b₄ - a₁ : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ))) :
    (0 : ℤ) < (b₁ - a₄) * (b₃ - b₄) + (b₄ - a₁) * (a₃ - a₄) := by
  have hd : (0 : ℝ) < (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ) := by exact_mod_cast hden
  have hne := ne_of_gt hd
  have hdiff : ((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * (((b₄ - a₁ : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ))) -
      ((b₁ * b₄ - a₁ * a₄ : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ) =
      (((b₁ - a₄) * (b₃ - b₄) + (b₄ - a₁) * (a₃ - a₄) : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ) := by
    push_cast at hne ⊢; field_simp [hne]; ring
  have hpos : (0 : ℝ) < (((b₁ - a₄) * (b₃ - b₄) + (b₄ - a₁) * (a₃ - a₄) : ℤ) : ℝ) / (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ) := by
    linarith
  exact_mod_cast (div_pos_iff_of_pos_right hd).mp hpos

private lemma quad_vR_L3_int {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (hden : (0 : ℤ) < (b₃ - a₂) + (b₂ - a₃))
    (hr : ((b₂ * b₃ - a₂ * a₃ : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ) <
          ((b₁ - a₁ : ℤ) : ℝ) * (((b₃ - a₂ : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ)) + (a₁ : ℝ)) :
    (0 : ℤ) < (b₂ - a₃) * (a₁ - a₂) + (b₃ - a₂) * (b₁ - b₂) := by
  have hd : (0 : ℝ) < (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ) := by exact_mod_cast hden
  have hne := ne_of_gt hd
  have hdiff : (((b₁ - a₁ : ℤ) : ℝ) * (((b₃ - a₂ : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ)) + (a₁ : ℝ)) -
      ((b₂ * b₃ - a₂ * a₃ : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ) =
      (((b₂ - a₃) * (a₁ - a₂) + (b₃ - a₂) * (b₁ - b₂) : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ) := by
    push_cast at hne ⊢; field_simp [hne]; ring
  have hpos : (0 : ℝ) < (((b₂ - a₃) * (a₁ - a₂) + (b₃ - a₂) * (b₁ - b₂) : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ) := by
    linarith
  exact_mod_cast (div_pos_iff_of_pos_right hd).mp hpos

private lemma quad_vR_L4_int {a₂ b₂ a₃ b₃ a₄ b₄ : ℤ}
    (hden : (0 : ℤ) < (b₃ - a₂) + (b₂ - a₃))
    (hr : (b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * (((b₃ - a₂ : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ)) <
          ((b₂ * b₃ - a₂ * a₃ : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ)) :
    (0 : ℤ) < (b₂ - a₃) * (b₃ - b₄) + (b₃ - a₂) * (a₃ - a₄) := by
  have hd : (0 : ℝ) < (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ) := by exact_mod_cast hden
  have hne := ne_of_gt hd
  have hdiff : ((b₂ * b₃ - a₂ * a₃ : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ) -
      ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * (((b₃ - a₂ : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ))) =
      (((b₂ - a₃) * (b₃ - b₄) + (b₃ - a₂) * (a₃ - a₄) : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ) := by
    push_cast at hne ⊢; field_simp [hne]; ring
  have hpos : (0 : ℝ) < (((b₂ - a₃) * (b₃ - b₄) + (b₃ - a₂) * (a₃ - a₄) : ℤ) : ℝ) / (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ) := by
    linarith
  exact_mod_cast (div_pos_iff_of_pos_right hd).mp hpos

private lemma quad_y0_int {num den : ℤ} (hden : (0 : ℤ) < den)
    (hr : (0 : ℝ) < (num : ℝ) / (den : ℝ)) : (0 : ℤ) < num := by
  have hd : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  exact_mod_cast (div_pos_iff_of_pos_right hd).mp hr

private lemma quad_y1_int {num den : ℤ} (hden : (0 : ℤ) < den)
    (hr : (num : ℝ) / (den : ℝ) < 1) : num < den := by
  have hd : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  exact_mod_cast (div_lt_one hd).mp hr

private lemma pos_of_ge2_mul_ge2_add {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) : 0 < a * b + 1 := by nlinarith
private lemma pos_of_ge2_mul_ge2_sub {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) : 0 < a * b - 1 := by nlinarith

private lemma build_QV_part {n : ℕ} (hn : 1 ≤ (n : ℤ)) {p : Point}
    (hp : p ∈ openRegions n) (hpTB1 : p.2 < p.1) (hpTB2 : p.1 + p.2 < 1)
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ a₈ b₈ : ℤ}
    (hL3E : AllLine.f3 a₁ b₁ ∈ essentialOf (allLinesFinset n) p) (hL3p : 0 < (AllLine.f3 a₁ b₁).eval p)
    (hR3E : AllLine.f3 a₂ b₂ ∈ essentialOf (allLinesFinset n) p) (hR3p : (AllLine.f3 a₂ b₂).eval p < 0)
    (hR4E : AllLine.f4 a₃ b₃ ∈ essentialOf (allLinesFinset n) p) (hR4p : (AllLine.f4 a₃ b₃).eval p < 0)
    (hL4E : AllLine.f4 a₄ b₄ ∈ essentialOf (allLinesFinset n) p) (hL4p : 0 < (AllLine.f4 a₄ b₄).eval p)
    (hB1E : AllLine.f1 a₅ b₅ ∈ essentialOf (allLinesFinset n) p) (hB1p : (AllLine.f1 a₅ b₅).eval p < 0)
    (hT1E : AllLine.f1 a₆ b₆ ∈ essentialOf (allLinesFinset n) p) (hT1p : 0 < (AllLine.f1 a₆ b₆).eval p)
    (hT2E : AllLine.f2 a₇ b₇ ∈ essentialOf (allLinesFinset n) p) (hT2p : (AllLine.f2 a₇ b₇).eval p < 0)
    (hB2E : AllLine.f2 a₈ b₈ ∈ essentialOf (allLinesFinset n) p) (hB2p : 0 < (AllLine.f2 a₈ b₈).eval p) :
    ∃ QV : EmptyQuadV n,
      QV.a₁ = a₁ ∧ QV.b₁ = b₁ ∧ QV.a₂ = a₂ ∧ QV.b₂ = b₂ ∧
      QV.a₃ = a₃ ∧ QV.b₃ = b₃ ∧ QV.a₄ = a₄ ∧ QV.b₄ = b₄ ∧
      (QV.xL < ((b₅ - a₅ : ℤ) : ℝ) * QV.yL + (a₅ : ℝ) ∧
       ((b₆ - a₆ : ℤ) : ℝ) * QV.yL + (a₆ : ℝ) < QV.xL ∧
       (b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * QV.yL < QV.xL ∧
       QV.xL < (b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * QV.yL) ∧
      (QV.xR < ((b₅ - a₅ : ℤ) : ℝ) * QV.yR + (a₅ : ℝ) ∧
       ((b₆ - a₆ : ℤ) : ℝ) * QV.yR + (a₆ : ℝ) < QV.xR ∧
       (b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * QV.yR < QV.xR ∧
       QV.xR < (b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * QV.yR) := by
  set S := allLinesFinset n
  set K := polyClosed S p
  set E := essentialOf S p
  have hSq : squareLines ⊆ S := fun L hL => Finset.mem_union_left _ hL
  have hK_sq : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := fun q hq => polyClosed_sq hSq hp.1 hq
  have hv1 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL3E).1
  have hv2 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hR3E).1
  have hv3 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hR4E).1
  have hv4 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL4E).1
  have hv5 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hB1E).1
  have hv6 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hT1E).1
  have hv7 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hT2E).1
  have hv8 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hB2E).1
  have hK_L3 : ∀ q ∈ K, q.2 ≤ ((b₁ - a₁ : ℤ) : ℝ) * q.1 + (a₁ : ℝ) := fun q hq => by
    have h := hq (.f3 a₁ b₁) (mem_essentialOf.mp hL3E).1
    simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hL3p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_R3 : ∀ q ∈ K, ((b₂ - a₂ : ℤ) : ℝ) * q.1 + (a₂ : ℝ) ≤ q.2 := fun q hq => by
    have h := hq (.f3 a₂ b₂) (mem_essentialOf.mp hR3E).1
    simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hR3p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_R4 : ∀ q ∈ K, q.2 ≤ (b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * q.1 := fun q hq => by
    have h := hq (.f4 a₃ b₃) (mem_essentialOf.mp hR4E).1
    simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hR4p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_L4 : ∀ q ∈ K, (b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * q.1 ≤ q.2 := fun q hq => by
    have h := hq (.f4 a₄ b₄) (mem_essentialOf.mp hL4E).1
    simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hL4p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_B1 : ∀ q ∈ K, q.1 ≤ ((b₅ - a₅ : ℤ) : ℝ) * q.2 + (a₅ : ℝ) := fun q hq => by
    have h := hq (.f1 a₅ b₅) (mem_essentialOf.mp hB1E).1
    simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hB1p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_T1 : ∀ q ∈ K, ((b₆ - a₆ : ℤ) : ℝ) * q.2 + (a₆ : ℝ) ≤ q.1 := fun q hq => by
    have h := hq (.f1 a₆ b₆) (mem_essentialOf.mp hT1E).1
    simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hT1p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_T2 : ∀ q ∈ K, q.1 ≤ (b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * q.2 := fun q hq => by
    have h := hq (.f2 a₇ b₇) (mem_essentialOf.mp hT2E).1
    simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hT2p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_B2 : ∀ q ∈ K, (b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * q.2 ≤ q.1 := fun q hq => by
    have h := hq (.f2 a₈ b₈) (mem_essentialOf.mp hB2E).1
    simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hB2p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hd1 : (2 : ℝ) ≤ ((b₁ - a₁ : ℤ) : ℝ) := by exact_mod_cast hv1.2.2.2.2
  have hd2 : (2 : ℝ) ≤ ((b₂ - a₂ : ℤ) : ℝ) := by exact_mod_cast hv2.2.2.2.2
  have hd3 : (2 : ℝ) ≤ ((b₃ - a₃ : ℤ) : ℝ) := by exact_mod_cast hv3.2.2.2.2
  have hd4 : (2 : ℝ) ≤ ((b₄ - a₄ : ℤ) : ℝ) := by exact_mod_cast hv4.2.2.2.2
  have hd5 : (2 : ℝ) ≤ ((b₅ - a₅ : ℤ) : ℝ) := by exact_mod_cast hv5.2.2.2.2
  have hd6 : (2 : ℝ) ≤ ((b₆ - a₆ : ℤ) : ℝ) := by exact_mod_cast hv6.2.2.2.2
  have hd7 : (2 : ℝ) ≤ ((b₇ - a₇ : ℤ) : ℝ) := by exact_mod_cast hv7.2.2.2.2
  have hd8 : (2 : ℝ) ≤ ((b₈ - a₈ : ℤ) : ℝ) := by exact_mod_cast hv8.2.2.2.2
  have hpick_gt : ∀ (vx vy : ℝ) (L : AllLine), L ∈ E →
      (∀ q ∈ K, vx ≤ q.1) → (∀ q ∈ K, L.eval q = 0 → q.1 = vx → q = (vx, vy)) →
      ∃ q ∈ K, vx < q.1 ∧ L.eval q = 0 := by
    intro vx vy L hLE hge huniq
    rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    rcases eq_or_lt_of_le (hge q₁ h1) with hq1 | hq1
    · rcases eq_or_lt_of_le (hge q₂ h2) with hq2 | hq2
      · exfalso; exact hne ((huniq q₁ h1 e1 hq1.symm).trans (huniq q₂ h2 e2 hq2.symm).symm)
      · exact ⟨q₂, h2, hq2, e2⟩
    · exact ⟨q₁, h1, hq1, e1⟩
  have hpick_lt : ∀ (vx vy : ℝ) (L : AllLine), L ∈ E →
      (∀ q ∈ K, q.1 ≤ vx) → (∀ q ∈ K, L.eval q = 0 → q.1 = vx → q = (vx, vy)) →
      ∃ q ∈ K, q.1 < vx ∧ L.eval q = 0 := by
    intro vx vy L hLE hle huniq
    rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    rcases eq_or_lt_of_le (hle q₁ h1) with hq1 | hq1
    · rcases eq_or_lt_of_le (hle q₂ h2) with hq2 | hq2
      · exfalso; exact hne ((huniq q₁ h1 e1 hq1).trans (huniq q₂ h2 e2 hq2).symm)
      · exact ⟨q₂, h2, hq2, e2⟩
    · exact ⟨q₁, h1, hq1, e1⟩
  have hpick_ygt : ∀ (vx vy : ℝ) (L : AllLine), L ∈ E →
      (∀ q ∈ K, vy ≤ q.2) → (∀ q ∈ K, L.eval q = 0 → q.2 = vy → q = (vx, vy)) →
      ∃ q ∈ K, vy < q.2 ∧ L.eval q = 0 := by
    intro vx vy L hLE hge huniq
    rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    rcases eq_or_lt_of_le (hge q₁ h1) with hq1 | hq1
    · rcases eq_or_lt_of_le (hge q₂ h2) with hq2 | hq2
      · exfalso; exact hne ((huniq q₁ h1 e1 hq1.symm).trans (huniq q₂ h2 e2 hq2.symm).symm)
      · exact ⟨q₂, h2, hq2, e2⟩
    · exact ⟨q₁, h1, hq1, e1⟩
  have hpick_ylt : ∀ (vx vy : ℝ) (L : AllLine), L ∈ E →
      (∀ q ∈ K, q.2 ≤ vy) → (∀ q ∈ K, L.eval q = 0 → q.2 = vy → q = (vx, vy)) →
      ∃ q ∈ K, q.2 < vy ∧ L.eval q = 0 := by
    intro vx vy L hLE hle huniq
    rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    rcases eq_or_lt_of_le (hle q₁ h1) with hq1 | hq1
    · rcases eq_or_lt_of_le (hle q₂ h2) with hq2 | hq2
      · exfalso; exact hne ((huniq q₁ h1 e1 hq1).trans (huniq q₂ h2 e2 hq2).symm)
      · exact ⟨q₂, h2, hq2, e2⟩
    · exact ⟨q₁, h1, hq1, e1⟩
  set dL : ℝ := (((b₄ - a₁) + (b₁ - a₄) : ℤ) : ℝ)
  have hdL_z : (0 : ℤ) < (b₄ - a₁) + (b₁ - a₄) := by have := hv1.2.2.2.2; have := hv4.2.2.2.2; omega
  have hdL_pos : 0 < dL := by dsimp [dL]; exact_mod_cast hdL_z
  set xL : ℝ := ((b₄ - a₁ : ℤ) : ℝ) / dL
  set yL : ℝ := ((b₁ * b₄ - a₁ * a₄ : ℤ) : ℝ) / dL
  have hxL_eq : ((b₁ - a₁ : ℤ) : ℝ) * xL + (a₁ : ℝ) = yL ∧ (b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * xL = yL := by
    have hne := ne_of_gt hdL_pos; dsimp [xL, yL, dL] at hne ⊢; constructor <;> (push_cast at hne ⊢; field_simp [hne]; ring)
  have hK_ge_xL : ∀ q ∈ K, xL ≤ q.1 := fun q hq => by
    have h1 := hK_L3 q hq; have h2 := hK_L4 q hq
    have h3 : (((b₁ - a₁ : ℤ) : ℝ) + ((b₄ - a₄ : ℤ) : ℝ)) * (q.1 - xL) ≥ 0 := by
      have : (((b₁ - a₁ : ℤ) : ℝ) + ((b₄ - a₄ : ℤ) : ℝ)) * xL = (b₄ : ℝ) - (a₁ : ℝ) := by linarith [hxL_eq.1, hxL_eq.2]
      linarith
    nlinarith only [h3, hd1, hd4]
  rcases hpick_gt xL yL (.f3 a₁ b₁) hL3E hK_ge_xL (fun q _ he hx => by
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at he
    exact Prod.ext hx (by rw [hx] at he; linarith [hxL_eq.1])) with ⟨qL3, hqL3K, hqL3x, hqL3e⟩
  rcases hpick_gt xL yL (.f4 a₄ b₄) hL4E hK_ge_xL (fun q _ he hx => by
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at he
    exact Prod.ext hx (by rw [hx] at he; linarith [hxL_eq.2])) with ⟨qL4, hqL4K, hqL4x, hqL4e⟩
  simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hqL3e hqL4e
  have hvL_y0_r : 0 < yL := by
    have hs := hK_sq qL4 hqL4K
    have : yL - qL4.2 = ((b₄ - a₄ : ℤ) : ℝ) * (qL4.1 - xL) := by linarith [hxL_eq.2]
    nlinarith only [this, hd4, hqL4x, hs.2.2.1]
  have hvL_y1_r : yL < 1 := by
    have hs := hK_sq qL3 hqL3K
    have : qL3.2 - yL = ((b₁ - a₁ : ℤ) : ℝ) * (qL3.1 - xL) := by linarith [hxL_eq.1]
    nlinarith only [this, hd1, hqL3x, hs.2.2.2]
  have hvL_R3_r : ((b₂ - a₂ : ℤ) : ℝ) * xL + (a₂ : ℝ) < yL := by
    have hR := hK_R3 qL4 hqL4K
    have : (yL - (((b₂ - a₂ : ℤ) : ℝ) * xL + (a₂ : ℝ))) - (qL4.2 - (((b₂ - a₂ : ℤ) : ℝ) * qL4.1 + (a₂ : ℝ))) =
        (((b₂ - a₂ : ℤ) : ℝ) + ((b₄ - a₄ : ℤ) : ℝ)) * (qL4.1 - xL) := by linarith [hxL_eq.2]
    nlinarith only [this, hR, hd2, hd4, hqL4x]
  have hvL_R4_r : yL < (b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * xL := by
    have hR := hK_R4 qL3 hqL3K
    have : (((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * xL) - yL) - (((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * qL3.1) - qL3.2) =
        (((b₁ - a₁ : ℤ) : ℝ) + ((b₃ - a₃ : ℤ) : ℝ)) * (qL3.1 - xL) := by linarith [hxL_eq.1]
    nlinarith only [this, hR, hd1, hd3, hqL3x]
  have hvL_B1 : xL < ((b₅ - a₅ : ℤ) : ℝ) * yL + (a₅ : ℝ) := by
    have hB := hK_B1 qL4 hqL4K
    have : (((b₅ - a₅ : ℤ) : ℝ) * yL + (a₅ : ℝ) - xL) - (((b₅ - a₅ : ℤ) : ℝ) * qL4.2 + (a₅ : ℝ) - qL4.1) =
        (((b₅ - a₅ : ℤ) : ℝ) * ((b₄ - a₄ : ℤ) : ℝ) + 1) * (qL4.1 - xL) := by
      have hy : yL - qL4.2 = ((b₄ - a₄ : ℤ) : ℝ) * (qL4.1 - xL) := by linarith [hxL_eq.2]
      linear_combination ((b₅ - a₅ : ℤ) : ℝ) * hy
    have hmul : 0 < (((b₅ - a₅ : ℤ) : ℝ) * ((b₄ - a₄ : ℤ) : ℝ) + 1) * (qL4.1 - xL) := mul_pos (pos_of_ge2_mul_ge2_add hd5 hd4) (by linarith [hqL4x]); linarith only [this, hB, hmul]
  have hvL_B2 : (b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * yL < xL := by
    have hB := hK_B2 qL4 hqL4K
    have : (xL - ((b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * yL)) - (qL4.1 - ((b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * qL4.2)) =
        (((b₈ - a₈ : ℤ) : ℝ) * ((b₄ - a₄ : ℤ) : ℝ) - 1) * (qL4.1 - xL) := by
      have hy : yL - qL4.2 = ((b₄ - a₄ : ℤ) : ℝ) * (qL4.1 - xL) := by linarith [hxL_eq.2]
      linear_combination ((b₈ - a₈ : ℤ) : ℝ) * hy
    have hmul : 0 < (((b₈ - a₈ : ℤ) : ℝ) * ((b₄ - a₄ : ℤ) : ℝ) - 1) * (qL4.1 - xL) := mul_pos (pos_of_ge2_mul_ge2_sub hd8 hd4) (by linarith [hqL4x]); linarith only [this, hB, hmul]
  have hvL_T1 : ((b₆ - a₆ : ℤ) : ℝ) * yL + (a₆ : ℝ) < xL := by
    have hT := hK_T1 qL3 hqL3K
    have : (xL - (((b₆ - a₆ : ℤ) : ℝ) * yL + (a₆ : ℝ))) - (qL3.1 - (((b₆ - a₆ : ℤ) : ℝ) * qL3.2 + (a₆ : ℝ))) =
        (((b₆ - a₆ : ℤ) : ℝ) * ((b₁ - a₁ : ℤ) : ℝ) - 1) * (qL3.1 - xL) := by
      have hy : qL3.2 - yL = ((b₁ - a₁ : ℤ) : ℝ) * (qL3.1 - xL) := by linarith [hxL_eq.1]
      linear_combination ((b₆ - a₆ : ℤ) : ℝ) * hy
    have hmul : 0 < (((b₆ - a₆ : ℤ) : ℝ) * ((b₁ - a₁ : ℤ) : ℝ) - 1) * (qL3.1 - xL) := mul_pos (pos_of_ge2_mul_ge2_sub hd6 hd1) (by linarith [hqL3x]); linarith only [this, hT, hmul]
  have hvL_T2 : xL < (b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * yL := by
    have hT := hK_T2 qL3 hqL3K
    have : (((b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * yL) - xL) - (((b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * qL3.2) - qL3.1) =
        (((b₇ - a₇ : ℤ) : ℝ) * ((b₁ - a₁ : ℤ) : ℝ) + 1) * (qL3.1 - xL) := by
      have hy : qL3.2 - yL = ((b₁ - a₁ : ℤ) : ℝ) * (qL3.1 - xL) := by linarith [hxL_eq.1]
      linear_combination ((b₇ - a₇ : ℤ) : ℝ) * hy
    have hmul : 0 < (((b₇ - a₇ : ℤ) : ℝ) * ((b₁ - a₁ : ℤ) : ℝ) + 1) * (qL3.1 - xL) := mul_pos (pos_of_ge2_mul_ge2_add hd7 hd1) (by linarith [hqL3x]); linarith only [this, hT, hmul]
  set dR : ℝ := (((b₃ - a₂) + (b₂ - a₃) : ℤ) : ℝ)
  have hdR_z : (0 : ℤ) < (b₃ - a₂) + (b₂ - a₃) := by have := hv2.2.2.2.2; have := hv3.2.2.2.2; omega
  have hdR_pos : 0 < dR := by dsimp [dR]; exact_mod_cast hdR_z
  set xR : ℝ := ((b₃ - a₂ : ℤ) : ℝ) / dR
  set yR : ℝ := ((b₂ * b₃ - a₂ * a₃ : ℤ) : ℝ) / dR
  have hxR_eq : ((b₂ - a₂ : ℤ) : ℝ) * xR + (a₂ : ℝ) = yR ∧ (b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * xR = yR := by
    have hne := ne_of_gt hdR_pos; dsimp [xR, yR, dR] at hne ⊢; constructor <;> (push_cast at hne ⊢; field_simp [hne]; ring)
  have hK_le_xR : ∀ q ∈ K, q.1 ≤ xR := fun q hq => by
    have h1 := hK_R3 q hq; have h2 := hK_R4 q hq
    have h3 : (((b₂ - a₂ : ℤ) : ℝ) + ((b₃ - a₃ : ℤ) : ℝ)) * (xR - q.1) ≥ 0 := by
      have : (((b₂ - a₂ : ℤ) : ℝ) + ((b₃ - a₃ : ℤ) : ℝ)) * xR = (b₃ : ℝ) - (a₂ : ℝ) := by linarith [hxR_eq.1, hxR_eq.2]
      linarith
    nlinarith only [h3, hd2, hd3]
  rcases hpick_lt xR yR (.f3 a₂ b₂) hR3E hK_le_xR (fun q _ he hx => by
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at he
    exact Prod.ext hx (by rw [hx] at he; linarith [hxR_eq.1])) with ⟨qR3, hqR3K, hqR3x, hqR3e⟩
  rcases hpick_lt xR yR (.f4 a₃ b₃) hR4E hK_le_xR (fun q _ he hx => by
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at he
    exact Prod.ext hx (by rw [hx] at he; linarith [hxR_eq.2])) with ⟨qR4, hqR4K, hqR4x, hqR4e⟩
  simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hqR3e hqR4e
  have hvR_y0_r : 0 < yR := by
    have hs := hK_sq qR3 hqR3K
    have : yR - qR3.2 = ((b₂ - a₂ : ℤ) : ℝ) * (xR - qR3.1) := by linarith [hxR_eq.1]
    nlinarith only [this, hd2, hqR3x, hs.2.2.1]
  have hvR_y1_r : yR < 1 := by
    have hs := hK_sq qR4 hqR4K
    have : qR4.2 - yR = ((b₃ - a₃ : ℤ) : ℝ) * (xR - qR4.1) := by linarith [hxR_eq.2]
    nlinarith only [this, hd3, hqR4x, hs.2.2.2]
  have hvR_L3_r : yR < ((b₁ - a₁ : ℤ) : ℝ) * xR + (a₁ : ℝ) := by
    have hL := hK_L3 qR4 hqR4K
    have : ((((b₁ - a₁ : ℤ) : ℝ) * xR + (a₁ : ℝ)) - yR) - ((((b₁ - a₁ : ℤ) : ℝ) * qR4.1 + (a₁ : ℝ)) - qR4.2) =
        (((b₁ - a₁ : ℤ) : ℝ) + ((b₃ - a₃ : ℤ) : ℝ)) * (xR - qR4.1) := by linarith [hxR_eq.2]
    nlinarith only [this, hL, hd1, hd3, hqR4x]
  have hvR_L4_r : (b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * xR < yR := by
    have hL := hK_L4 qR3 hqR3K
    have : (yR - ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * xR)) - (qR3.2 - ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * qR3.1)) =
        (((b₂ - a₂ : ℤ) : ℝ) + ((b₄ - a₄ : ℤ) : ℝ)) * (xR - qR3.1) := by linarith [hxR_eq.1]
    nlinarith only [this, hL, hd2, hd4, hqR3x]
  have hvR_B1 : xR < ((b₅ - a₅ : ℤ) : ℝ) * yR + (a₅ : ℝ) := by
    have hB := hK_B1 qR3 hqR3K
    have : (((b₅ - a₅ : ℤ) : ℝ) * yR + (a₅ : ℝ) - xR) - (((b₅ - a₅ : ℤ) : ℝ) * qR3.2 + (a₅ : ℝ) - qR3.1) =
        (((b₅ - a₅ : ℤ) : ℝ) * ((b₂ - a₂ : ℤ) : ℝ) - 1) * (xR - qR3.1) := by
      have hy : yR - qR3.2 = ((b₂ - a₂ : ℤ) : ℝ) * (xR - qR3.1) := by linarith [hxR_eq.1]
      linear_combination ((b₅ - a₅ : ℤ) : ℝ) * hy
    have hmul : 0 < (((b₅ - a₅ : ℤ) : ℝ) * ((b₂ - a₂ : ℤ) : ℝ) - 1) * (xR - qR3.1) := mul_pos (pos_of_ge2_mul_ge2_sub hd5 hd2) (by linarith [hqR3x]); linarith only [this, hB, hmul]
  have hvR_B2 : (b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * yR < xR := by
    have hB := hK_B2 qR3 hqR3K
    have : (xR - ((b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * yR)) - (qR3.1 - ((b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * qR3.2)) =
        (((b₈ - a₈ : ℤ) : ℝ) * ((b₂ - a₂ : ℤ) : ℝ) + 1) * (xR - qR3.1) := by
      have hy : yR - qR3.2 = ((b₂ - a₂ : ℤ) : ℝ) * (xR - qR3.1) := by linarith [hxR_eq.1]
      linear_combination ((b₈ - a₈ : ℤ) : ℝ) * hy
    have hmul : 0 < (((b₈ - a₈ : ℤ) : ℝ) * ((b₂ - a₂ : ℤ) : ℝ) + 1) * (xR - qR3.1) := mul_pos (pos_of_ge2_mul_ge2_add hd8 hd2) (by linarith [hqR3x]); linarith only [this, hB, hmul]
  have hvR_T1 : ((b₆ - a₆ : ℤ) : ℝ) * yR + (a₆ : ℝ) < xR := by
    have hT := hK_T1 qR4 hqR4K
    have : (xR - (((b₆ - a₆ : ℤ) : ℝ) * yR + (a₆ : ℝ))) - (qR4.1 - (((b₆ - a₆ : ℤ) : ℝ) * qR4.2 + (a₆ : ℝ))) =
        (((b₆ - a₆ : ℤ) : ℝ) * ((b₃ - a₃ : ℤ) : ℝ) + 1) * (xR - qR4.1) := by
      have hy : qR4.2 - yR = ((b₃ - a₃ : ℤ) : ℝ) * (xR - qR4.1) := by linarith [hxR_eq.2]
      linear_combination ((b₆ - a₆ : ℤ) : ℝ) * hy
    have hmul : 0 < (((b₆ - a₆ : ℤ) : ℝ) * ((b₃ - a₃ : ℤ) : ℝ) + 1) * (xR - qR4.1) := mul_pos (pos_of_ge2_mul_ge2_add hd6 hd3) (by linarith [hqR4x]); linarith only [this, hT, hmul]
  have hvR_T2 : xR < (b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * yR := by
    have hT := hK_T2 qR4 hqR4K
    have : (((b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * yR) - xR) - (((b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * qR4.2) - qR4.1) =
        (((b₇ - a₇ : ℤ) : ℝ) * ((b₃ - a₃ : ℤ) : ℝ) - 1) * (xR - qR4.1) := by
      have hy : qR4.2 - yR = ((b₃ - a₃ : ℤ) : ℝ) * (xR - qR4.1) := by linarith [hxR_eq.2]
      linear_combination ((b₇ - a₇ : ℤ) : ℝ) * hy
    have hmul : 0 < (((b₇ - a₇ : ℤ) : ℝ) * ((b₃ - a₃ : ℤ) : ℝ) - 1) * (xR - qR4.1) := mul_pos (pos_of_ge2_mul_ge2_sub hd7 hd3) (by linarith [hqR4x]); linarith only [this, hT, hmul]
  obtain ⟨hQV_f3, hQV_f4⟩ := empty_QV_of_four hn hp hpTB1 hpTB2 hL3E hL3p hR3E hR3p hR4E hR4p hL4E hL4p
  refine ⟨⟨hn, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, hv1, hv2, hv3, hv4,
      quad_y0_int hdL_z hvL_y0_r, quad_y1_int hdL_z hvL_y1_r,
      quad_vL_R3_int hdL_z hvL_R3_r, quad_vL_R4_int hdL_z hvL_R4_r,
      quad_y0_int hdR_z hvR_y0_r, quad_y1_int hdR_z hvR_y1_r,
      quad_vR_L3_int hdR_z hvR_L3_r, quad_vR_L4_int hdR_z hvR_L4_r, hQV_f3, hQV_f4⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨hvL_B1, hvL_T1, hvL_B2, hvL_T2⟩, ⟨hvR_B1, hvR_T1, hvR_B2, hvR_T2⟩⟩

private lemma build_QH_part {n : ℕ} (hn : 1 ≤ (n : ℤ)) {p : Point}
    (hp : p ∈ openRegions n) (hpTB1 : p.2 < p.1) (hpTB2 : p.1 + p.2 < 1)
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ a₈ b₈ : ℤ}
    (hL3E : AllLine.f3 a₁ b₁ ∈ essentialOf (allLinesFinset n) p) (hL3p : 0 < (AllLine.f3 a₁ b₁).eval p)
    (hR3E : AllLine.f3 a₂ b₂ ∈ essentialOf (allLinesFinset n) p) (hR3p : (AllLine.f3 a₂ b₂).eval p < 0)
    (hR4E : AllLine.f4 a₃ b₃ ∈ essentialOf (allLinesFinset n) p) (hR4p : (AllLine.f4 a₃ b₃).eval p < 0)
    (hL4E : AllLine.f4 a₄ b₄ ∈ essentialOf (allLinesFinset n) p) (hL4p : 0 < (AllLine.f4 a₄ b₄).eval p)
    (hB1E : AllLine.f1 a₅ b₅ ∈ essentialOf (allLinesFinset n) p) (hB1p : (AllLine.f1 a₅ b₅).eval p < 0)
    (hT1E : AllLine.f1 a₆ b₆ ∈ essentialOf (allLinesFinset n) p) (hT1p : 0 < (AllLine.f1 a₆ b₆).eval p)
    (hT2E : AllLine.f2 a₇ b₇ ∈ essentialOf (allLinesFinset n) p) (hT2p : (AllLine.f2 a₇ b₇).eval p < 0)
    (hB2E : AllLine.f2 a₈ b₈ ∈ essentialOf (allLinesFinset n) p) (hB2p : 0 < (AllLine.f2 a₈ b₈).eval p) :
    ∃ QH : EmptyQuadV n,
      QH.a₁ = a₅ ∧ QH.b₁ = b₅ ∧ QH.a₂ = a₆ ∧ QH.b₂ = b₆ ∧
      QH.a₃ = a₇ ∧ QH.b₃ = b₇ ∧ QH.a₄ = a₈ ∧ QH.b₄ = b₈ ∧
      (QH.xL < ((b₁ - a₁ : ℤ) : ℝ) * QH.yL + (a₁ : ℝ) ∧
       ((b₂ - a₂ : ℤ) : ℝ) * QH.yL + (a₂ : ℝ) < QH.xL ∧
       (b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * QH.yL < QH.xL ∧
       QH.xL < (b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * QH.yL) ∧
      (QH.xR < ((b₁ - a₁ : ℤ) : ℝ) * QH.yR + (a₁ : ℝ) ∧
       ((b₂ - a₂ : ℤ) : ℝ) * QH.yR + (a₂ : ℝ) < QH.xR ∧
       (b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * QH.yR < QH.xR ∧
       QH.xR < (b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * QH.yR) := by
  set S := allLinesFinset n
  set K := polyClosed S p
  set E := essentialOf S p
  have hSq : squareLines ⊆ S := fun L hL => Finset.mem_union_left _ hL
  have hK_sq : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := fun q hq => polyClosed_sq hSq hp.1 hq
  have hv1 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL3E).1
  have hv2 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hR3E).1
  have hv3 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hR4E).1
  have hv4 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hL4E).1
  have hv5 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hB1E).1
  have hv6 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hT1E).1
  have hv7 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hT2E).1
  have hv8 := valid_of_mem_allLinesFinset (mem_essentialOf.mp hB2E).1
  have hK_L3 : ∀ q ∈ K, q.2 ≤ ((b₁ - a₁ : ℤ) : ℝ) * q.1 + (a₁ : ℝ) := fun q hq => by
    have h := hq (.f3 a₁ b₁) (mem_essentialOf.mp hL3E).1
    simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hL3p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_R3 : ∀ q ∈ K, ((b₂ - a₂ : ℤ) : ℝ) * q.1 + (a₂ : ℝ) ≤ q.2 := fun q hq => by
    have h := hq (.f3 a₂ b₂) (mem_essentialOf.mp hR3E).1
    simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hR3p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_R4 : ∀ q ∈ K, q.2 ≤ (b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * q.1 := fun q hq => by
    have h := hq (.f4 a₃ b₃) (mem_essentialOf.mp hR4E).1
    simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hR4p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_L4 : ∀ q ∈ K, (b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * q.1 ≤ q.2 := fun q hq => by
    have h := hq (.f4 a₄ b₄) (mem_essentialOf.mp hL4E).1
    simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hL4p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_B1 : ∀ q ∈ K, q.1 ≤ ((b₅ - a₅ : ℤ) : ℝ) * q.2 + (a₅ : ℝ) := fun q hq => by
    have h := hq (.f1 a₅ b₅) (mem_essentialOf.mp hB1E).1
    simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hB1p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_T1 : ∀ q ∈ K, ((b₆ - a₆ : ℤ) : ℝ) * q.2 + (a₆ : ℝ) ≤ q.1 := fun q hq => by
    have h := hq (.f1 a₆ b₆) (mem_essentialOf.mp hT1E).1
    simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hT1p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_T2 : ∀ q ∈ K, q.1 ≤ (b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * q.2 := fun q hq => by
    have h := hq (.f2 a₇ b₇) (mem_essentialOf.mp hT2E).1
    simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hT2p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hK_B2 : ∀ q ∈ K, (b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * q.2 ≤ q.1 := fun q hq => by
    have h := hq (.f2 a₈ b₈) (mem_essentialOf.mp hB2E).1
    simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hB2p)] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h; linarith
  have hd1 : (2 : ℝ) ≤ ((b₁ - a₁ : ℤ) : ℝ) := by exact_mod_cast hv1.2.2.2.2
  have hd2 : (2 : ℝ) ≤ ((b₂ - a₂ : ℤ) : ℝ) := by exact_mod_cast hv2.2.2.2.2
  have hd3 : (2 : ℝ) ≤ ((b₃ - a₃ : ℤ) : ℝ) := by exact_mod_cast hv3.2.2.2.2
  have hd4 : (2 : ℝ) ≤ ((b₄ - a₄ : ℤ) : ℝ) := by exact_mod_cast hv4.2.2.2.2
  have hd5 : (2 : ℝ) ≤ ((b₅ - a₅ : ℤ) : ℝ) := by exact_mod_cast hv5.2.2.2.2
  have hd6 : (2 : ℝ) ≤ ((b₆ - a₆ : ℤ) : ℝ) := by exact_mod_cast hv6.2.2.2.2
  have hd7 : (2 : ℝ) ≤ ((b₇ - a₇ : ℤ) : ℝ) := by exact_mod_cast hv7.2.2.2.2
  have hd8 : (2 : ℝ) ≤ ((b₈ - a₈ : ℤ) : ℝ) := by exact_mod_cast hv8.2.2.2.2
  have hpick_gt : ∀ (vx vy : ℝ) (L : AllLine), L ∈ E →
      (∀ q ∈ K, vx ≤ q.1) → (∀ q ∈ K, L.eval q = 0 → q.1 = vx → q = (vx, vy)) →
      ∃ q ∈ K, vx < q.1 ∧ L.eval q = 0 := by
    intro vx vy L hLE hge huniq
    rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    rcases eq_or_lt_of_le (hge q₁ h1) with hq1 | hq1
    · rcases eq_or_lt_of_le (hge q₂ h2) with hq2 | hq2
      · exfalso; exact hne ((huniq q₁ h1 e1 hq1.symm).trans (huniq q₂ h2 e2 hq2.symm).symm)
      · exact ⟨q₂, h2, hq2, e2⟩
    · exact ⟨q₁, h1, hq1, e1⟩
  have hpick_lt : ∀ (vx vy : ℝ) (L : AllLine), L ∈ E →
      (∀ q ∈ K, q.1 ≤ vx) → (∀ q ∈ K, L.eval q = 0 → q.1 = vx → q = (vx, vy)) →
      ∃ q ∈ K, q.1 < vx ∧ L.eval q = 0 := by
    intro vx vy L hLE hle huniq
    rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    rcases eq_or_lt_of_le (hle q₁ h1) with hq1 | hq1
    · rcases eq_or_lt_of_le (hle q₂ h2) with hq2 | hq2
      · exfalso; exact hne ((huniq q₁ h1 e1 hq1).trans (huniq q₂ h2 e2 hq2).symm)
      · exact ⟨q₂, h2, hq2, e2⟩
    · exact ⟨q₁, h1, hq1, e1⟩
  have hpick_ygt : ∀ (vx vy : ℝ) (L : AllLine), L ∈ E →
      (∀ q ∈ K, vy ≤ q.2) → (∀ q ∈ K, L.eval q = 0 → q.2 = vy → q = (vx, vy)) →
      ∃ q ∈ K, vy < q.2 ∧ L.eval q = 0 := by
    intro vx vy L hLE hge huniq
    rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    rcases eq_or_lt_of_le (hge q₁ h1) with hq1 | hq1
    · rcases eq_or_lt_of_le (hge q₂ h2) with hq2 | hq2
      · exfalso; exact hne ((huniq q₁ h1 e1 hq1.symm).trans (huniq q₂ h2 e2 hq2.symm).symm)
      · exact ⟨q₂, h2, hq2, e2⟩
    · exact ⟨q₁, h1, hq1, e1⟩
  have hpick_ylt : ∀ (vx vy : ℝ) (L : AllLine), L ∈ E →
      (∀ q ∈ K, q.2 ≤ vy) → (∀ q ∈ K, L.eval q = 0 → q.2 = vy → q = (vx, vy)) →
      ∃ q ∈ K, q.2 < vy ∧ L.eval q = 0 := by
    intro vx vy L hLE hle huniq
    rcases (mem_essentialOf.mp hLE).2 with ⟨q₁, h1, q₂, h2, hne, e1, e2⟩
    rcases eq_or_lt_of_le (hle q₁ h1) with hq1 | hq1
    · rcases eq_or_lt_of_le (hle q₂ h2) with hq2 | hq2
      · exfalso; exact hne ((huniq q₁ h1 e1 hq1).trans (huniq q₂ h2 e2 hq2).symm)
      · exact ⟨q₂, h2, hq2, e2⟩
    · exact ⟨q₁, h1, hq1, e1⟩
  set dB : ℝ := (((b₈ - a₅) + (b₅ - a₈) : ℤ) : ℝ)
  have hdB_z : (0 : ℤ) < (b₈ - a₅) + (b₅ - a₈) := by have := hv5.2.2.2.2; have := hv8.2.2.2.2; omega
  have hdB_pos : 0 < dB := by dsimp [dB]; exact_mod_cast hdB_z
  set yB : ℝ := ((b₈ - a₅ : ℤ) : ℝ) / dB
  set xB : ℝ := ((b₅ * b₈ - a₅ * a₈ : ℤ) : ℝ) / dB
  have hyB_eq : ((b₅ - a₅ : ℤ) : ℝ) * yB + (a₅ : ℝ) = xB ∧ (b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * yB = xB := by
    have hne := ne_of_gt hdB_pos; dsimp [xB, yB, dB] at hne ⊢; constructor <;> (push_cast at hne ⊢; field_simp [hne]; ring)
  have hK_ge_yB : ∀ q ∈ K, yB ≤ q.2 := fun q hq => by
    have h1 := hK_B1 q hq; have h2 := hK_B2 q hq
    have h3 : (((b₅ - a₅ : ℤ) : ℝ) + ((b₈ - a₈ : ℤ) : ℝ)) * (q.2 - yB) ≥ 0 := by
      have : (((b₅ - a₅ : ℤ) : ℝ) + ((b₈ - a₈ : ℤ) : ℝ)) * yB = (b₈ : ℝ) - (a₅ : ℝ) := by linarith [hyB_eq.1, hyB_eq.2]
      linarith
    nlinarith only [h3, hd5, hd8]
  rcases hpick_ygt xB yB (.f1 a₅ b₅) hB1E hK_ge_yB (fun q _ he hy => by
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at he
    exact Prod.ext (by rw [hy] at he; linarith [hyB_eq.1]) hy) with ⟨qB1, hqB1K, hqB1y, hqB1e⟩
  rcases hpick_ygt xB yB (.f2 a₈ b₈) hB2E hK_ge_yB (fun q _ he hy => by
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at he
    exact Prod.ext (by rw [hy] at he; linarith [hyB_eq.2]) hy) with ⟨qB2, hqB2K, hqB2y, hqB2e⟩
  simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hqB1e hqB2e
  have hvB_x0_r : 0 < xB := by
    have hs := hK_sq qB2 hqB2K
    have : xB - qB2.1 = ((b₈ - a₈ : ℤ) : ℝ) * (qB2.2 - yB) := by linarith [hyB_eq.2]
    nlinarith only [this, hd8, hqB2y, hs.1]
  have hvB_x1_r : xB < 1 := by
    have hs := hK_sq qB1 hqB1K
    have : qB1.1 - xB = ((b₅ - a₅ : ℤ) : ℝ) * (qB1.2 - yB) := by linarith [hyB_eq.1]
    nlinarith only [this, hd5, hqB1y, hs.2.1]
  have hvB_T1_r : ((b₆ - a₆ : ℤ) : ℝ) * yB + (a₆ : ℝ) < xB := by
    have hT := hK_T1 qB2 hqB2K
    have : (xB - (((b₆ - a₆ : ℤ) : ℝ) * yB + (a₆ : ℝ))) - (qB2.1 - (((b₆ - a₆ : ℤ) : ℝ) * qB2.2 + (a₆ : ℝ))) =
        (((b₆ - a₆ : ℤ) : ℝ) + ((b₈ - a₈ : ℤ) : ℝ)) * (qB2.2 - yB) := by linarith [hyB_eq.2]
    nlinarith only [this, hT, hd6, hd8, hqB2y]
  have hvB_T2_r : xB < (b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * yB := by
    have hT := hK_T2 qB1 hqB1K
    have : (((b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * yB) - xB) - (((b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * qB1.2) - qB1.1) =
        (((b₅ - a₅ : ℤ) : ℝ) + ((b₇ - a₇ : ℤ) : ℝ)) * (qB1.2 - yB) := by linarith [hyB_eq.1]
    nlinarith only [this, hT, hd5, hd7, hqB1y]
  have hvB_L3 : yB < ((b₁ - a₁ : ℤ) : ℝ) * xB + (a₁ : ℝ) := by
    have hL := hK_L3 qB2 hqB2K
    have : (((b₁ - a₁ : ℤ) : ℝ) * xB + (a₁ : ℝ) - yB) - (((b₁ - a₁ : ℤ) : ℝ) * qB2.1 + (a₁ : ℝ) - qB2.2) =
        (((b₁ - a₁ : ℤ) : ℝ) * ((b₈ - a₈ : ℤ) : ℝ) + 1) * (qB2.2 - yB) := by
      have hx : xB - qB2.1 = ((b₈ - a₈ : ℤ) : ℝ) * (qB2.2 - yB) := by linarith [hyB_eq.2]
      linear_combination ((b₁ - a₁ : ℤ) : ℝ) * hx
    have hmul : 0 < (((b₁ - a₁ : ℤ) : ℝ) * ((b₈ - a₈ : ℤ) : ℝ) + 1) * (qB2.2 - yB) := mul_pos (pos_of_ge2_mul_ge2_add hd1 hd8) (by linarith [hqB2y]); linarith only [this, hL, hmul]
  have hvB_L4 : (b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * xB < yB := by
    have hL := hK_L4 qB2 hqB2K
    have : (yB - ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * xB)) - (qB2.2 - ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * qB2.1)) =
        (((b₄ - a₄ : ℤ) : ℝ) * ((b₈ - a₈ : ℤ) : ℝ) - 1) * (qB2.2 - yB) := by
      have hx : xB - qB2.1 = ((b₈ - a₈ : ℤ) : ℝ) * (qB2.2 - yB) := by linarith [hyB_eq.2]
      linear_combination ((b₄ - a₄ : ℤ) : ℝ) * hx
    have hmul : 0 < (((b₄ - a₄ : ℤ) : ℝ) * ((b₈ - a₈ : ℤ) : ℝ) - 1) * (qB2.2 - yB) := mul_pos (pos_of_ge2_mul_ge2_sub hd4 hd8) (by linarith [hqB2y]); linarith only [this, hL, hmul]
  have hvB_R3 : ((b₂ - a₂ : ℤ) : ℝ) * xB + (a₂ : ℝ) < yB := by
    have hR := hK_R3 qB1 hqB1K
    have : (yB - (((b₂ - a₂ : ℤ) : ℝ) * xB + (a₂ : ℝ))) - (qB1.2 - (((b₂ - a₂ : ℤ) : ℝ) * qB1.1 + (a₂ : ℝ))) =
        (((b₂ - a₂ : ℤ) : ℝ) * ((b₅ - a₅ : ℤ) : ℝ) - 1) * (qB1.2 - yB) := by
      have hx : qB1.1 - xB = ((b₅ - a₅ : ℤ) : ℝ) * (qB1.2 - yB) := by linarith [hyB_eq.1]
      linear_combination ((b₂ - a₂ : ℤ) : ℝ) * hx
    have hmul : 0 < (((b₂ - a₂ : ℤ) : ℝ) * ((b₅ - a₅ : ℤ) : ℝ) - 1) * (qB1.2 - yB) := mul_pos (pos_of_ge2_mul_ge2_sub hd2 hd5) (by linarith [hqB1y]); linarith only [this, hR, hmul]
  have hvB_R4 : yB < (b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * xB := by
    have hR := hK_R4 qB1 hqB1K
    have : (((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * xB) - yB) - (((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * qB1.1) - qB1.2) =
        (((b₃ - a₃ : ℤ) : ℝ) * ((b₅ - a₅ : ℤ) : ℝ) + 1) * (qB1.2 - yB) := by
      have hx : qB1.1 - xB = ((b₅ - a₅ : ℤ) : ℝ) * (qB1.2 - yB) := by linarith [hyB_eq.1]
      linear_combination ((b₃ - a₃ : ℤ) : ℝ) * hx
    have hmul : 0 < (((b₃ - a₃ : ℤ) : ℝ) * ((b₅ - a₅ : ℤ) : ℝ) + 1) * (qB1.2 - yB) := mul_pos (pos_of_ge2_mul_ge2_add hd3 hd5) (by linarith [hqB1y]); linarith only [this, hR, hmul]
  set dT : ℝ := (((b₇ - a₆) + (b₆ - a₇) : ℤ) : ℝ)
  have hdT_z : (0 : ℤ) < (b₇ - a₆) + (b₆ - a₇) := by have := hv6.2.2.2.2; have := hv7.2.2.2.2; omega
  have hdT_pos : 0 < dT := by dsimp [dT]; exact_mod_cast hdT_z
  set yT : ℝ := ((b₇ - a₆ : ℤ) : ℝ) / dT
  set xT : ℝ := ((b₆ * b₇ - a₆ * a₇ : ℤ) : ℝ) / dT
  have hyT_eq : ((b₆ - a₆ : ℤ) : ℝ) * yT + (a₆ : ℝ) = xT ∧ (b₇ : ℝ) - ((b₇ - a₇ : ℤ) : ℝ) * yT = xT := by
    have hne := ne_of_gt hdT_pos; dsimp [xT, yT, dT] at hne ⊢; constructor <;> (push_cast at hne ⊢; field_simp [hne]; ring)
  have hK_le_yT : ∀ q ∈ K, q.2 ≤ yT := fun q hq => by
    have h1 := hK_T1 q hq; have h2 := hK_T2 q hq
    have h3 : (((b₆ - a₆ : ℤ) : ℝ) + ((b₇ - a₇ : ℤ) : ℝ)) * (yT - q.2) ≥ 0 := by
      have : (((b₆ - a₆ : ℤ) : ℝ) + ((b₇ - a₇ : ℤ) : ℝ)) * yT = (b₇ : ℝ) - (a₆ : ℝ) := by linarith [hyT_eq.1, hyT_eq.2]
      linarith
    nlinarith only [h3, hd6, hd7]
  rcases hpick_ylt xT yT (.f1 a₆ b₆) hT1E hK_le_yT (fun q _ he hy => by
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at he
    exact Prod.ext (by rw [hy] at he; linarith [hyT_eq.1]) hy) with ⟨qT1, hqT1K, hqT1y, hqT1e⟩
  rcases hpick_ylt xT yT (.f2 a₇ b₇) hT2E hK_le_yT (fun q _ he hy => by
    simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at he
    exact Prod.ext (by rw [hy] at he; linarith [hyT_eq.2]) hy) with ⟨qT2, hqT2K, hqT2y, hqT2e⟩
  simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at hqT1e hqT2e
  have hvT_x0_r : 0 < xT := by
    have hs := hK_sq qT1 hqT1K
    have : xT - qT1.1 = ((b₆ - a₆ : ℤ) : ℝ) * (yT - qT1.2) := by linarith [hyT_eq.1]
    nlinarith only [this, hd6, hqT1y, hs.1]
  have hvT_x1_r : xT < 1 := by
    have hs := hK_sq qT2 hqT2K
    have : qT2.1 - xT = ((b₇ - a₇ : ℤ) : ℝ) * (yT - qT2.2) := by linarith [hyT_eq.2]
    nlinarith only [this, hd7, hqT2y, hs.2.1]
  have hvT_B1_r : xT < ((b₅ - a₅ : ℤ) : ℝ) * yT + (a₅ : ℝ) := by
    have hB := hK_B1 qT2 hqT2K
    have : ((((b₅ - a₅ : ℤ) : ℝ) * yT + (a₅ : ℝ)) - xT) - ((((b₅ - a₅ : ℤ) : ℝ) * qT2.2 + (a₅ : ℝ)) - qT2.1) =
        (((b₅ - a₅ : ℤ) : ℝ) + ((b₇ - a₇ : ℤ) : ℝ)) * (yT - qT2.2) := by linarith [hyT_eq.2]
    nlinarith only [this, hB, hd5, hd7, hqT2y]
  have hvT_B2_r : (b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * yT < xT := by
    have hB := hK_B2 qT1 hqT1K
    have : (xT - ((b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * yT)) - (qT1.1 - ((b₈ : ℝ) - ((b₈ - a₈ : ℤ) : ℝ) * qT1.2)) =
        (((b₆ - a₆ : ℤ) : ℝ) + ((b₈ - a₈ : ℤ) : ℝ)) * (yT - qT1.2) := by linarith [hyT_eq.1]
    nlinarith only [this, hB, hd6, hd8, hqT1y]
  have hvT_L3 : yT < ((b₁ - a₁ : ℤ) : ℝ) * xT + (a₁ : ℝ) := by
    have hL := hK_L3 qT1 hqT1K
    have : (((b₁ - a₁ : ℤ) : ℝ) * xT + (a₁ : ℝ) - yT) - (((b₁ - a₁ : ℤ) : ℝ) * qT1.1 + (a₁ : ℝ) - qT1.2) =
        (((b₁ - a₁ : ℤ) : ℝ) * ((b₆ - a₆ : ℤ) : ℝ) - 1) * (yT - qT1.2) := by
      have hx : xT - qT1.1 = ((b₆ - a₆ : ℤ) : ℝ) * (yT - qT1.2) := by linarith [hyT_eq.1]
      linear_combination ((b₁ - a₁ : ℤ) : ℝ) * hx
    have hmul : 0 < (((b₁ - a₁ : ℤ) : ℝ) * ((b₆ - a₆ : ℤ) : ℝ) - 1) * (yT - qT1.2) := mul_pos (pos_of_ge2_mul_ge2_sub hd1 hd6) (by linarith [hqT1y]); linarith only [this, hL, hmul]
  have hvT_L4 : (b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * xT < yT := by
    have hL := hK_L4 qT1 hqT1K
    have : (yT - ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * xT)) - (qT1.2 - ((b₄ : ℝ) - ((b₄ - a₄ : ℤ) : ℝ) * qT1.1)) =
        (((b₄ - a₄ : ℤ) : ℝ) * ((b₆ - a₆ : ℤ) : ℝ) + 1) * (yT - qT1.2) := by
      have hx : xT - qT1.1 = ((b₆ - a₆ : ℤ) : ℝ) * (yT - qT1.2) := by linarith [hyT_eq.1]
      linear_combination ((b₄ - a₄ : ℤ) : ℝ) * hx
    have hmul : 0 < (((b₄ - a₄ : ℤ) : ℝ) * ((b₆ - a₆ : ℤ) : ℝ) + 1) * (yT - qT1.2) := mul_pos (pos_of_ge2_mul_ge2_add hd4 hd6) (by linarith [hqT1y]); linarith only [this, hL, hmul]
  have hvT_R3 : ((b₂ - a₂ : ℤ) : ℝ) * xT + (a₂ : ℝ) < yT := by
    have hR := hK_R3 qT2 hqT2K
    have : (yT - (((b₂ - a₂ : ℤ) : ℝ) * xT + (a₂ : ℝ))) - (qT2.2 - (((b₂ - a₂ : ℤ) : ℝ) * qT2.1 + (a₂ : ℝ))) =
        (((b₂ - a₂ : ℤ) : ℝ) * ((b₇ - a₇ : ℤ) : ℝ) + 1) * (yT - qT2.2) := by
      have hx : qT2.1 - xT = ((b₇ - a₇ : ℤ) : ℝ) * (yT - qT2.2) := by linarith [hyT_eq.2]
      linear_combination ((b₂ - a₂ : ℤ) : ℝ) * hx
    have hmul : 0 < (((b₂ - a₂ : ℤ) : ℝ) * ((b₇ - a₇ : ℤ) : ℝ) + 1) * (yT - qT2.2) := mul_pos (pos_of_ge2_mul_ge2_add hd2 hd7) (by linarith [hqT2y]); linarith only [this, hR, hmul]
  have hvT_R4 : yT < (b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * xT := by
    have hR := hK_R4 qT2 hqT2K
    have : (((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * xT) - yT) - (((b₃ : ℝ) - ((b₃ - a₃ : ℤ) : ℝ) * qT2.1) - qT2.2) =
        (((b₃ - a₃ : ℤ) : ℝ) * ((b₇ - a₇ : ℤ) : ℝ) - 1) * (yT - qT2.2) := by
      have hx : qT2.1 - xT = ((b₇ - a₇ : ℤ) : ℝ) * (yT - qT2.2) := by linarith [hyT_eq.2]
      linear_combination ((b₃ - a₃ : ℤ) : ℝ) * hx
    have hmul : 0 < (((b₃ - a₃ : ℤ) : ℝ) * ((b₇ - a₇ : ℤ) : ℝ) - 1) * (yT - qT2.2) := mul_pos (pos_of_ge2_mul_ge2_sub hd3 hd7) (by linarith [hqT2y]); linarith only [this, hR, hmul]
  obtain ⟨hQH_f3, hQH_f4⟩ := empty_QH_swap_of_four hn hp hpTB1 hpTB2 hB1E hB1p hT1E hT1p hT2E hT2p hB2E hB2p
  refine ⟨⟨hn, a₅, b₅, a₆, b₆, a₇, b₇, a₈, b₈, hv5, hv6, hv7, hv8,
      quad_y0_int hdB_z hvB_x0_r, quad_y1_int hdB_z hvB_x1_r,
      quad_vL_R3_int hdB_z hvB_T1_r, quad_vL_R4_int hdB_z hvB_T2_r,
      quad_y0_int hdT_z hvT_x0_r, quad_y1_int hdT_z hvT_x1_r,
      quad_vR_L3_int hdT_z hvT_B1_r, quad_vR_L4_int hdT_z hvT_B2_r, hQH_f3, hQH_f4⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨hvB_L3, hvB_R3, hvB_L4, hvB_R4⟩, ⟨hvT_L3, hvT_R3, hvT_L4, hvT_R4⟩⟩

theorem build_quads_and_crossings {n : ℕ} (hn : 1 ≤ (n : ℤ)) {p : Point}
    (hp : p ∈ openRegions n) (hpTB1 : p.2 < p.1) (hpTB2 : p.1 + p.2 < 1)
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ a₈ b₈ : ℤ}
    (hL3E : AllLine.f3 a₁ b₁ ∈ essentialOf (allLinesFinset n) p) (hL3p : 0 < (AllLine.f3 a₁ b₁).eval p)
    (hR3E : AllLine.f3 a₂ b₂ ∈ essentialOf (allLinesFinset n) p) (hR3p : (AllLine.f3 a₂ b₂).eval p < 0)
    (hR4E : AllLine.f4 a₃ b₃ ∈ essentialOf (allLinesFinset n) p) (hR4p : (AllLine.f4 a₃ b₃).eval p < 0)
    (hL4E : AllLine.f4 a₄ b₄ ∈ essentialOf (allLinesFinset n) p) (hL4p : 0 < (AllLine.f4 a₄ b₄).eval p)
    (hB1E : AllLine.f1 a₅ b₅ ∈ essentialOf (allLinesFinset n) p) (hB1p : (AllLine.f1 a₅ b₅).eval p < 0)
    (hT1E : AllLine.f1 a₆ b₆ ∈ essentialOf (allLinesFinset n) p) (hT1p : 0 < (AllLine.f1 a₆ b₆).eval p)
    (hT2E : AllLine.f2 a₇ b₇ ∈ essentialOf (allLinesFinset n) p) (hT2p : (AllLine.f2 a₇ b₇).eval p < 0)
    (hB2E : AllLine.f2 a₈ b₈ ∈ essentialOf (allLinesFinset n) p) (hB2p : 0 < (AllLine.f2 a₈ b₈).eval p) :
    ∃ (QV QH : EmptyQuadV n),
      QV.a₁ = a₁ ∧ QV.b₁ = b₁ ∧ QV.a₂ = a₂ ∧ QV.b₂ = b₂ ∧
      QV.a₃ = a₃ ∧ QV.b₃ = b₃ ∧ QV.a₄ = a₄ ∧ QV.b₄ = b₄ ∧
      QH.a₁ = a₅ ∧ QH.b₁ = b₅ ∧ QH.a₂ = a₆ ∧ QH.b₂ = b₆ ∧
      QH.a₃ = a₇ ∧ QH.b₃ = b₇ ∧ QH.a₄ = a₈ ∧ QH.b₄ = b₈ ∧
      (QV.xL < QH.L3 QV.yL ∧ QH.R3 QV.yL < QV.xL ∧ QH.L4 QV.yL < QV.xL ∧ QV.xL < QH.R4 QV.yL) ∧
      (QV.xR < QH.L3 QV.yR ∧ QH.R3 QV.yR < QV.xR ∧ QH.L4 QV.yR < QV.xR ∧ QV.xR < QH.R4 QV.yR) ∧
      (QH.xL < QV.L3 QH.yL ∧ QV.R3 QH.yL < QH.xL ∧ QV.L4 QH.yL < QH.xL ∧ QH.xL < QV.R4 QH.yL) ∧
      (QH.xR < QV.L3 QH.yR ∧ QV.R3 QH.yR < QH.xR ∧ QV.L4 QH.yR < QH.xR ∧ QH.xR < QV.R4 QH.yR) := by
  obtain ⟨QV, hV1a, hV1b, hV2a, hV2b, hV3a, hV3b, hV4a, hV4b, hvL, hvR⟩ :=
    build_QV_part hn hp hpTB1 hpTB2 hL3E hL3p hR3E hR3p hR4E hR4p hL4E hL4p hB1E hB1p hT1E hT1p hT2E hT2p hB2E hB2p
  obtain ⟨QH, hH1a, hH1b, hH2a, hH2b, hH3a, hH3b, hH4a, hH4b, hvB, hvT⟩ :=
    build_QH_part hn hp hpTB1 hpTB2 hL3E hL3p hR3E hR3p hR4E hR4p hL4E hL4p hB1E hB1p hT1E hT1p hT2E hT2p hB2E hB2p
  refine ⟨QV, QH, hV1a, hV1b, hV2a, hV2b, hV3a, hV3b, hV4a, hV4b,
    hH1a, hH1b, hH2a, hH2b, hH3a, hH3b, hH4a, hH4b, ?_, ?_, ?_, ?_⟩
  · simp only [EmptyQuadV.L3, EmptyQuadV.R3, EmptyQuadV.L4, EmptyQuadV.R4, hH1a, hH1b, hH2a, hH2b, hH3a, hH3b, hH4a, hH4b]; exact hvL
  · simp only [EmptyQuadV.L3, EmptyQuadV.R3, EmptyQuadV.L4, EmptyQuadV.R4, hH1a, hH1b, hH2a, hH2b, hH3a, hH3b, hH4a, hH4b]; exact hvR
  · simp only [EmptyQuadV.L3, EmptyQuadV.R3, EmptyQuadV.L4, EmptyQuadV.R4, hV1a, hV1b, hV2a, hV2b, hV3a, hV3b, hV4a, hV4b]; exact hvB
  · simp only [EmptyQuadV.L3, EmptyQuadV.R3, EmptyQuadV.L4, EmptyQuadV.R4, hV1a, hV1b, hV2a, hV2b, hV3a, hV3b, hV4a, hV4b]; exact hvT

end

end OEIS_A337641_Close


namespace OEIS_A337641_Lemma7

theorem bipartite_cycle_zero
    (D_L D_R D_B D_T c_L c_R c_B c_T : ℤ)
    (hDL : 0 < D_L) (hDR : 0 < D_R) (hDB : 0 < D_B) (hDT : 0 < D_T)
    (hL_pos : 0 < c_L → c_L * D_T < D_L) (hL_neg : c_L < 0 → (-c_L) * D_B < D_L)
    (hR_pos : 0 < c_R → c_R * D_T < D_R) (hR_neg : c_R < 0 → (-c_R) * D_B < D_R)
    (hB_pos : 0 < c_B → c_B * D_R < D_B) (hB_neg : c_B < 0 → (-c_B) * D_L < D_B)
    (hT_pos : 0 < c_T → c_T * D_R < D_T) (hT_neg : c_T < 0 → (-c_T) * D_L < D_T) :
    c_L = 0 ∨ c_R = 0 ∨ c_B = 0 ∨ c_T = 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨hcL, hcR, hcB, hcT⟩
  have hL : D_T < D_L ∨ D_B < D_L := by
    rcases lt_or_gt_of_ne hcL with hlt | hgt
    · exact Or.inr (by nlinarith [hL_neg hlt])
    · exact Or.inl (by nlinarith [hL_pos hgt])
  have hR : D_T < D_R ∨ D_B < D_R := by
    rcases lt_or_gt_of_ne hcR with hlt | hgt
    · exact Or.inr (by nlinarith [hR_neg hlt])
    · exact Or.inl (by nlinarith [hR_pos hgt])
  have hB : D_R < D_B ∨ D_L < D_B := by
    rcases lt_or_gt_of_ne hcB with hlt | hgt
    · exact Or.inr (by nlinarith [hB_neg hlt])
    · exact Or.inl (by nlinarith [hB_pos hgt])
  have hT : D_R < D_T ∨ D_L < D_T := by
    rcases lt_or_gt_of_ne hcT with hlt | hgt
    · exact Or.inr (by nlinarith [hT_neg hlt])
    · exact Or.inl (by nlinarith [hT_pos hgt])
  omega

theorem gcd_qs_eq_one_of_cB_zero
    (p q r s m d_B2 D_B : ℤ)
    (hq : 0 < q) (hs : 0 < s)
    (hcop_pq : Int.gcd p q = 1)
    (hcong_dB2 : s ∣ (r * d_B2 + m))
    (hcong_DB : s ∣ (r * D_B - 1))
    (hcB_zero : q * d_B2 = (p * s - m * q) * D_B) :
    Int.gcd q s = 1 := by
  set g : ℤ := (Int.gcd q s : ℤ)
  have hg_pos : 0 < g := by
    have hne : Int.gcd q s ≠ 0 := by
      intro h0; have := (Int.gcd_eq_zero_iff.mp h0).1; omega
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
  rcases Int.gcd_dvd_left q s with ⟨q', hq'⟩
  rcases Int.gcd_dvd_right q s with ⟨s', hs'⟩
  have hred : q' * d_B2 = (p * s' - m * q') * D_B := by
    have h1 : g * (q' * d_B2) = g * ((p * s' - m * q') * D_B) := by
      linear_combination hcB_zero - d_B2 * hq' + (p * D_B) * hs' - (m * D_B) * hq'
    exact mul_left_cancel₀ (by omega) h1
  rcases hcong_dB2 with ⟨k1, hk1⟩
  rcases hcong_DB with ⟨k2, hk2⟩
  have hdvd_ps' : s ∣ p * s' := by
    refine ⟨q' * k1 - (p * s' - m * q') * k2, ?_⟩
    linear_combination q' * hk1 - (p * s' - m * q') * hk2 - r * hred
  rcases hdvd_ps' with ⟨k3, hk3⟩
  have hgp : g ∣ p := by
    have hs'_ne : s' ≠ 0 := by nlinarith
    refine ⟨k3, ?_⟩
    have h1 : s' * p = s' * (g * k3) := by linear_combination hk3 + k3 * hs'
    exact mul_left_cancel₀ hs'_ne h1
  have hcop' : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hcop_pq
  rcases hcop' with ⟨x, y, hxy⟩
  have hg1 : g ∣ 1 := by
    rcases hgp with ⟨kp, hkp⟩
    refine ⟨x * kp + y * q', ?_⟩
    linear_combination -hxy + x * hkp + y * hq'
  have hg_eq1 : g = 1 := by
    have hle : g ≤ 1 := Int.le_of_dvd (by norm_num) hg1
    omega
  exact Int.ofNat.inj hg_eq1

theorem gcd_qs_eq_one_of_cT_zero
    (p q r s m d_T1 D_T : ℤ)
    (hq : 0 < q) (hs : 0 < s)
    (hcop_pq : Int.gcd p q = 1)
    (hcong_dT1 : s ∣ (r * d_T1 - m))
    (hcong_DT : s ∣ (r * D_T + 1))
    (hcT_zero : q * d_T1 = (p * s - m * q) * D_T) :
    Int.gcd q s = 1 := by
  set g : ℤ := (Int.gcd q s : ℤ)
  have hg_pos : 0 < g := by
    have hne : Int.gcd q s ≠ 0 := by
      intro h0; have := (Int.gcd_eq_zero_iff.mp h0).1; omega
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
  rcases Int.gcd_dvd_left q s with ⟨q', hq'⟩
  rcases Int.gcd_dvd_right q s with ⟨s', hs'⟩
  have hred : q' * d_T1 = (p * s' - m * q') * D_T := by
    have h1 : g * (q' * d_T1) = g * ((p * s' - m * q') * D_T) := by
      linear_combination hcT_zero - d_T1 * hq' + (p * D_T) * hs' - (m * D_T) * hq'
    exact mul_left_cancel₀ (by omega) h1
  rcases hcong_dT1 with ⟨k1, hk1⟩
  rcases hcong_DT with ⟨k2, hk2⟩
  have hdvd_ps' : s ∣ p * s' := by
    refine ⟨(p * s' - m * q') * k2 - q' * k1, ?_⟩
    linear_combination (p * s' - m * q') * hk2 - q' * hk1 + r * hred
  rcases hdvd_ps' with ⟨k3, hk3⟩
  have hgp : g ∣ p := by
    have hs'_ne : s' ≠ 0 := by nlinarith
    refine ⟨k3, ?_⟩
    have h1 : s' * p = s' * (g * k3) := by linear_combination hk3 + k3 * hs'
    exact mul_left_cancel₀ hs'_ne h1
  have hcop' : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hcop_pq
  rcases hcop' with ⟨x, y, hxy⟩
  have hg1 : g ∣ 1 := by
    rcases hgp with ⟨kp, hkp⟩
    refine ⟨x * kp + y * q', ?_⟩
    linear_combination -hxy + x * hkp + y * hq'
  have hg_eq1 : g = 1 := by
    have hle : g ≤ 1 := Int.le_of_dvd (by norm_num) hg1
    omega
  exact Int.ofNat.inj hg_eq1

theorem master_lemma_7_0
    (s β t_T u J_B J_T : ℤ)
    (hs : 3 ≤ s) (hβ1 : 1 ≤ β) (_hβ2 : β ≤ s - 1)
    (hcop : Int.gcd β s = 1)
    (htT : 1 ≤ t_T) (hu : 1 ≤ u)
    (hbez : β * t_T + 1 = u * s)
    (hJB : 1 ≤ J_B) (hJT : 1 ≤ J_T)
    (hdiff : -1 ≤ J_B - J_T ∧ J_B - J_T ≤ 1)
    (hM_pos : 1 ≤ (s - β) * J_B - β * J_T)
    (hM_lt : ((s - β) * J_B - β * J_T) * t_T < J_B + J_T) :
    J_T = J_B + 1 ∧ t_T = 2 ∧ s = 2 * β + 1 := by
  set M : ℤ := (s - β) * J_B - β * J_T
  set N : ℤ := (t_T - u) * J_B - u * J_T
  have htu : 0 ≤ t_T - u := by nlinarith
  have hident : M * t_T = s * N + (J_B + J_T) := by
    dsimp [M, N]
    have h1 : β * t_T = u * s - 1 := by linarith
    nlinarith
  have hN_neg : N ≤ -1 := by nlinarith
  have hJsum : s < J_B + J_T := by nlinarith
  have hs_ne_2β : s ≠ 2 * β := by
    intro h2
    have hcop' : IsCoprime β s := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    rcases hcop' with ⟨x, y, hxy⟩
    have hβ1' : β ∣ 1 := ⟨x + 2 * y, by rw [h2] at hxy; linear_combination hxy.symm⟩
    have hle : β ≤ 1 := Int.le_of_dvd (by norm_num) hβ1'
    omega
  have hcases : J_B = J_T ∨ J_B = J_T + 1 ∨ J_T = J_B + 1 := by omega
  rcases hcases with heq | hgt | hlt
  · have hs2β : 1 ≤ s - 2 * β := by nlinarith
    have ht2u : t_T - 2 * u ≤ -1 := by nlinarith
    have hrel : (s - 2 * β) * t_T = s * (t_T - 2 * u) + 2 := by nlinarith
    nlinarith
  · have ht2u : t_T - 2 * u ≤ -1 := by nlinarith
    have hrel : (s - 2 * β) * t_T = s * (t_T - 2 * u) + 2 := by nlinarith
    have hs2β_neg : s - 2 * β ≤ -1 := by
      by_contra hge
      have hpos : 1 ≤ s - 2 * β := by omega
      nlinarith
    nlinarith
  · have hs2β : 1 ≤ s - 2 * β := by nlinarith
    have hJ_lb : β + 1 ≤ (s - 2 * β) * J_B := by nlinarith
    set w : ℤ := t_T - 2 * u
    have hrel : (s - 2 * β) * t_T = w * s + 2 := by dsimp [w]; nlinarith
    have hw_nn : 0 ≤ w := by nlinarith
    have hw_zero : w = 0 := by
      by_contra hne
      have hw1 : 1 ≤ w := by omega
      have hN_rew : w * J_B ≤ u - 1 := by
        dsimp [N, w] at hN_neg ⊢
        rw [hlt] at hN_neg
        linarith
      have hws_pos : 0 ≤ w * s := by nlinarith
      have h1 : (β + 1) * (w * s) ≤ (s - 2 * β) * (w * s * J_B) := by
        have := mul_le_mul_of_nonneg_right hJ_lb hws_pos
        linarith
      have h2 : w * s * J_B ≤ s * (u - 1) := by
        have := mul_le_mul_of_nonneg_left hN_rew (show 0 ≤ s by omega)
        linarith
      have h3 : (s - 2 * β) * (w * s * J_B) ≤ (s - 2 * β) * (s * (u - 1)) :=
        mul_le_mul_of_nonneg_left h2 (by omega)
      have h4 : (β + 1) * (w * s) ≤ (s - 2 * β) * (s * (u - 1)) := le_trans h1 h3
      have h5 : (β + 1) * ((s - 2 * β) * t_T - 2) ≤ (s - 2 * β) * (β * t_T + 1 - s) := by
        have hsu : s * (u - 1) = β * t_T + 1 - s := by linarith
        have hws : w * s = (s - 2 * β) * t_T - 2 := by linarith
        rw [← hsu, ← hws]; exact h4
      have h6 : (s - 2 * β) * t_T + (s - 2 * β) * s ≤ s + 2 := by
        linear_combination h5
      have h7 : s ≤ (s - 2 * β) * s := by
        have := mul_le_mul_of_nonneg_right hs2β (show 0 ≤ s by omega); linarith
      have h8 : s + 2 ≤ (s - 2 * β) * t_T := by
        have := mul_le_mul_of_nonneg_right hw1 (show 0 ≤ s by omega); linarith
      omega
    have hprod2 : (s - 2 * β) * t_T = 2 := by rw [hw_zero] at hrel; linarith
    have htT_ne1 : t_T ≠ 1 := by
      intro ht1
      rw [ht1] at hbez
      have : β = s - 1 := by nlinarith
      omega
    have htT_le2 : t_T ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hs2β (show 0 ≤ t_T by omega); linarith
    have htT2 : t_T = 2 := by omega
    have hs2β1 : s - 2 * β = 1 := by rw [htT2] at hprod2; omega
    exact ⟨hlt, htT2, by omega⟩

theorem case_I3_impossible
    (q s β d_L3 d_L4 d_R3 d_R4 D_L D_R D_B D_T c_L c_R t_B t_T : ℤ)
    (hq : 3 ≤ q) (hs : 3 ≤ s) (hcop_qs : Int.gcd q s = 1)
    (hβ1 : 1 ≤ β) (_hβ2 : β ≤ s - 1) (hcop_βs : Int.gcd β s = 1)
    (hDL_def : D_L = d_L3 + d_L4) (hDR_def : D_R = d_R3 + d_R4)
    (hDL_diff : d_L4 - d_L3 ≤ q) (hDR_diff : d_R4 - d_R3 ≤ q)
    (hDLR_diff : -2 * q - 1 ≤ D_L - D_R ∧ D_L - D_R ≤ 2 * q + 1)
    (hDB_def : D_B = t_B * q) (hDT_def : D_T = t_T * q)
    (ht_pos : 1 ≤ t_B ∧ 1 ≤ t_T) (ht_sum : t_B + t_T = s)
    (hcL_pos : 1 ≤ c_L) (hcR_neg : c_R ≤ -1)
    (hcL_eq : q * c_L = s * d_L4 - β * D_L)
    (hcR_eq : q * c_R = s * d_R3 - β * D_R)
    (hL_div : s ∣ (D_L - c_L * D_T)) (hL_pos : 0 < D_L - c_L * D_T)
    (hR_div : s ∣ (D_R + c_R * D_B)) (hR_pos : 0 < D_R + c_R * D_B)
    (hsum_div : q ∣ (D_L + D_R)) : False := by
  have hq_div_tot : q ∣ (D_L - c_L * D_T) + (D_R + c_R * D_B) := by
    rcases hsum_div with ⟨J, hJ⟩
    refine ⟨J - c_L * t_T + c_R * t_B, ?_⟩
    rw [hDB_def, hDT_def]
    linarith
  have hs_div_tot : s ∣ (D_L - c_L * D_T) + (D_R + c_R * D_B) :=
    dvd_add hL_div hR_div
  have hqs_div : q * s ∣ (D_L - c_L * D_T) + (D_R + c_R * D_B) := by
    have hcop' : IsCoprime q s := Int.isCoprime_iff_gcd_eq_one.mpr hcop_qs
    exact hcop'.mul_dvd hq_div_tot hs_div_tot
  have htot_pos : 0 < (D_L - c_L * D_T) + (D_R + c_R * D_B) := by omega
  have htot_ge : q * s ≤ (D_L - c_L * D_T) + (D_R + c_R * D_B) :=
    Int.le_of_dvd htot_pos hqs_div
  have hcT : t_T ≤ c_L * t_T := by nlinarith
  have hcB : t_B ≤ (-c_R) * t_B := by nlinarith
  have hcsum : s * q ≤ c_L * D_T - c_R * D_B := by
    rw [hDB_def, hDT_def]
    have hsum1 : s ≤ c_L * t_T + (-c_R) * t_B := by linarith
    have hmul := mul_le_mul_of_nonneg_right hsum1 (show 0 ≤ q by omega)
    linarith
  have hDLR_ge : 2 * q * s ≤ D_L + D_R := by linarith
  have hDL_pos : 0 < D_L := by nlinarith
  have hDR_pos : 0 < D_R := by nlinarith
  have hs_ne_2β : s ≠ 2 * β := by
    intro h2
    have hcop' : IsCoprime β s := Int.isCoprime_iff_gcd_eq_one.mpr hcop_βs
    rcases hcop' with ⟨x, y, hxy⟩
    have hβ1' : β ∣ 1 := ⟨x + 2 * y, by rw [h2] at hxy; linear_combination hxy.symm⟩
    have hle : β ≤ 1 := Int.le_of_dvd (by norm_num) hβ1'
    omega
  have h2cL : 2 * q * c_L = s * (d_L4 - d_L3) + (s - 2 * β) * D_L := by
    linear_combination 2 * hcL_eq - s * hDL_def
  have h2cR : 2 * q * c_R = s * (d_R3 - d_R4) + (s - 2 * β) * D_R := by
    linear_combination 2 * hcR_eq - s * hDR_def
  rcases lt_or_gt_of_ne hs_ne_2β with hlt | hgt
  · have h1 : 1 ≤ 2 * β - s := by omega
    have h2 : D_L ≤ (2 * β - s) * D_L := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D_L by omega); linarith
    have h3 : 2 * q ≤ 2 * q * c_L := by
      have := mul_le_mul_of_nonneg_left hcL_pos (show 0 ≤ 2 * q by omega); linarith
    have h4 : s * (d_L4 - d_L3) ≤ s * q := mul_le_mul_of_nonneg_left hDL_diff (by omega)
    have h5 : D_L + 2 * q ≤ s * q := by linarith
    linarith
  · have h1 : 1 ≤ s - 2 * β := by omega
    have h2 : D_R ≤ (s - 2 * β) * D_R := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D_R by omega); linarith
    have h3 : 2 * q ≤ -(2 * q * c_R) := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ -c_R by omega) (show 0 ≤ 2 * q by omega); linarith
    have h4 : s * (d_R4 - d_R3) ≤ s * q := mul_le_mul_of_nonneg_left hDR_diff (by omega)
    have h5 : D_R + 2 * q ≤ s * q := by linarith
    linarith

private lemma dvd_of_cop_mul_dvd {a b c : ℤ} (h : Int.gcd a b = 1) (hd : b ∣ a * c) : b ∣ c :=
  (Int.isCoprime_iff_gcd_eq_one.mpr h).symm.dvd_of_dvd_mul_left hd

private lemma gcd_sub_left {p q : ℤ} (h : Int.gcd p q = 1) : Int.gcd (q - p) q = 1 := by
  rcases Int.isCoprime_iff_gcd_eq_one.mpr h with ⟨x, y, hxy⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp ⟨-x, x + y, by linear_combination hxy⟩

private lemma cop_alpha_q {p q s m : ℤ} (hpq : Int.gcd p q = 1) (hqs : Int.gcd q s = 1) :
    Int.gcd (p * s - m * q) q = 1 := by
  have h1 : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hpq
  have h2 : IsCoprime s q := (Int.isCoprime_iff_gcd_eq_one.mpr hqs).symm
  rcases h1.mul_left h2 with ⟨x, y, hxy⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp ⟨x, x * m + y, by linear_combination hxy⟩

private lemma max_slope_lower_bound {n p q y0 d : ℤ}
    (hn : 0 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ q - 1) (hy0 : 0 ≤ y0) (_hy1 : y0 ≤ q)
    (hcong : q ∣ p * d - y0)
    (hlo : q * n + y0 < p * (d + q) ∨ q * (n + 1) - y0 < (q - p) * (d + q)) :
    q * (n + 1) ≤ max p (q - p) * (d + q) := by
  have hq : 2 ≤ q := by omega
  rcases hlo with h1 | h2
  · rcases hcong with ⟨t, ht⟩
    have ht' : p * (d + q) - y0 = q * (t + p) := by linarith
    have hgt : n < t + p := by nlinarith
    have hge : n + 1 ≤ t + p := by omega
    have hpd : q * (n + 1) ≤ p * (d + q) := by nlinarith
    have hmp : p ≤ max p (q - p) := le_max_left _ _
    have hdq : 0 ≤ d + q := by nlinarith
    nlinarith
  · rcases hcong with ⟨t, ht⟩
    have ht' : (q - p) * (d + q) + y0 = q * (d + q - t - p) := by linarith
    have hgt : n + 1 < d + q - t - p := by nlinarith
    have hge : n + 2 ≤ d + q - t - p := by omega
    have hqd : q * (n + 1) ≤ (q - p) * (d + q) := by nlinarith
    have hmq : q - p ≤ max p (q - p) := le_max_right _ _
    have hdq : 0 ≤ d + q := by nlinarith
    nlinarith

def allRange (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (List.range (hi + 1 - lo)).all fun i => f (lo + i)

theorem allRange_spec {lo hi : Nat} {f : Nat → Bool} (h : allRange lo hi f = true)
    {x : Nat} (hlo : lo ≤ x) (hhi : x ≤ hi) : f x = true := by
  have hx : x - lo < hi + 1 - lo := by omega
  have h1 := (List.all_eq_true.mp h) (x - lo) (List.mem_range.mpr hx)
  rwa [Nat.add_sub_cancel' hlo] at h1

def maxSlopeNat (n p q y0 : Nat) : Nat :=
  let dmax := min ((q * n + y0) / p) ((q * (n + 1) - y0) / (q - p))
  match (List.range q).find? (fun off => decide (off ≤ dmax) && ((p * (dmax - off)) % q == y0 % q)) with
  | some off => dmax - off
  | none => 0

theorem eq_maxSlopeNat {n p q y0 d : Nat}
    (hp1 : 1 ≤ p) (hp2 : p < q) (_hy1 : y0 ≤ q)
    (hcop : Nat.gcd p q = 1)
    (hcong : (p * d) % q = y0 % q)
    (hup1 : p * d ≤ q * n + y0)
    (hup2 : (q - p) * d ≤ q * (n + 1) - y0)
    (hlo : q * n + y0 < p * (d + q) ∨ q * (n + 1) - y0 < (q - p) * (d + q)) :
    maxSlopeNat n p q y0 = d := by
  set dmax := min ((q * n + y0) / p) ((q * (n + 1) - y0) / (q - p))
  have hd_le1 : d ≤ (q * n + y0) / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hd_le2 : d ≤ (q * (n + 1) - y0) / (q - p) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hd_le : d ≤ dmax := le_min hd_le1 hd_le2
  have hdmax_lt : dmax < d + q := by
    rcases hlo with h1 | h2
    · have hlt1 : (q * n + y0) / p < d + q := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
      exact lt_of_le_of_lt (min_le_left _ _) hlt1
    · have hlt2 : (q * (n + 1) - y0) / (q - p) < d + q := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
      exact lt_of_le_of_lt (min_le_right _ _) hlt2
  set pred : Nat → Bool := fun off => decide (off ≤ dmax) && ((p * (dmax - off)) % q == y0 % q)
  have hpred_d : pred (dmax - d) = true := by
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨Nat.sub_le dmax d, ?_⟩
    rw [Nat.sub_sub_self hd_le]
    exact hcong
  have hmem : dmax - d ∈ List.range q := List.mem_range.mpr (by omega)
  have hsome : ∃ off, (List.range q).find? pred = some off := by
    cases hf : (List.range q).find? pred with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf (dmax - d) hmem
      simp [hpred_d] at this
    | some off => exact ⟨off, rfl⟩
  rcases hsome with ⟨off, hoff⟩
  have hoff_mem : off ∈ List.range q := List.mem_of_find?_eq_some hoff
  have hoff_lt : off < q := List.mem_range.mp hoff_mem
  have hoff_pred : pred off = true := List.find?_some hoff
  simp only [pred, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hoff_pred
  have huniq : dmax - off = d := by
    set e := dmax - off
    have he_mod : (p * e) % q = (p * d) % q := by rw [hoff_pred.2, hcong]
    have hdvd_diff : (q : ℤ) ∣ (p : ℤ) * ((e : ℤ) - (d : ℤ)) := by
      have h1 : (q : ℤ) ∣ ((p * e : Nat) : ℤ) - ((p * d : Nat) : ℤ) := by
        have hmodZ : ((p * e : Nat) : ℤ) % (q : ℤ) = ((p * d : Nat) : ℤ) % (q : ℤ) := by
          exact_mod_cast he_mod
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ)
      push_cast at h1
      convert h1 using 1; ring
    have hcopZ : Int.gcd (p : ℤ) (q : ℤ) = 1 := by
      change Nat.gcd p q = 1; exact hcop
    have hdvd_ed : (q : ℤ) ∣ (e : ℤ) - (d : ℤ) := dvd_of_cop_mul_dvd hcopZ hdvd_diff
    rcases hdvd_ed with ⟨k, hk⟩
    have hbd1 : (e : ℤ) - (d : ℤ) < (q : ℤ) := by omega
    have hbd2 : -(q : ℤ) < (e : ℤ) - (d : ℤ) := by omega
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  change (match (List.range q).find? pred with | some o => dmax - o | none => 0) = d
  rw [hoff]
  exact huniq

def validBBoxNat (n p q k r s m : Nat) : Bool :=
  let dL3 := maxSlopeNat n p q (k + 1)
  let dR3 := maxSlopeNat n p q k
  let dL4 := maxSlopeNat n (q - p) q k
  let dR4 := maxSlopeNat n (q - p) q (k + 1)
  let dB1 := maxSlopeNat n r s (m + 1)
  let dT1 := maxSlopeNat n r s m
  let dB2 := maxSlopeNat n (s - r) s m
  let dT2 := maxSlopeNat n (s - r) s (m + 1)
  if dL3 < 2 || dR3 < 2 || dL4 < 2 || dR4 < 2 ||
     dB1 < 2 || dT1 < 2 || dB2 < 2 || dT2 < 2 then false
  else
    let DL : Int := (dL3 + dL4 : Nat)
    let DR : Int := (dR3 + dR4 : Nat)
    let DB : Int := (dB1 + dB2 : Nat)
    let DT : Int := (dT1 + dT2 : Nat)
    let α : Int := (p * s : Nat) - (m * q : Nat)
    let β : Int := (r * q : Nat) - (k * s : Nat)
    let cL : Int := ((s : Int) * (dL4 : Int) - β * DL) / (q : Int)
    let cR : Int := ((s : Int) * (dR3 : Int) - β * DR) / (q : Int)
    let cB : Int := ((q : Int) * (dB2 : Int) - α * DB) / (s : Int)
    let cT : Int := ((q : Int) * (dT1 : Int) - α * DT) / (s : Int)
    (decide (cL ≤ 0) || decide (cL * DT < DL)) &&
    (decide (0 ≤ cL) || decide ((-cL) * DB < DL)) &&
    (decide (cR ≤ 0) || decide (cR * DT < DR)) &&
    (decide (0 ≤ cR) || decide ((-cR) * DB < DR)) &&
    (decide (cB ≤ 0) || decide (cB * DR < DB)) &&
    (decide (0 ≤ cB) || decide ((-cB) * DL < DB)) &&
    (decide (cT ≤ 0) || decide (cT * DR < DT)) &&
    (decide (0 ≤ cT) || decide ((-cT) * DL < DT))

def checkCT0 : Bool :=
  allRange 3 19 fun s =>
    if s % 2 == 0 then true
    else
      let qmax := if s == 3 then 33 else if s == 5 then 54 else 30
      let nmax := if s == 3 then 25 else if s == 5 then 41 else 48
      let β := (s - 1) / 2
      allRange 3 qmax fun q =>
        if Nat.gcd q s != 1 || decide (27 ≤ ((s : Int) - 6) * ((q : Int) - 4)) then true
        else
          allRange 1 (q - 1) fun p =>
            if Nat.gcd p q != 1 then true
            else
              let p0 := min p (q - p)
              let m := (p * s) / q
              let α := p * s - m * q
              if α == 0 || α ≥ q then true
              else
                let dT1 := 2 * α
                let dT2 := 2 * (q - α)
                allRange 1 (s - 1) fun r =>
                  if Nat.gcd r s != 1 then true
                  else
                    let r0 := min r (s - r)
                    if r0 * q ≥ p0 * s then true
                    else if r * q < β || (r * q - β) % s != 0 then true
                    else
                      let k := (r * q - β) / s
                      if k ≥ q then true
                      else
                        let MH := s - r0
                        let nlo := max ((MH * max dT1 dT2 + s - 1) / s - 1) 1
                        let nhi := min ((MH * (min dT1 dT2 + s)) / s - 1) nmax
                        allRange nlo nhi fun n => !validBBoxNat n p q k r s m

def checkCR0 : Bool :=
  allRange 3 22 fun q =>
    if q % 2 == 0 then true
    else
      let α := (q - 1) / 2
      allRange 5 22 fun s =>
        if Nat.gcd q s != 1 || decide (19 ≤ ((q : Int) - 4) * ((s : Int) - 4)) then true
        else
          allRange 1 (q - 1) fun p =>
            if Nat.gcd p q != 1 then true
            else if p * s < α || (p * s - α) % q != 0 then true
            else
              let p0 := min p (q - p)
              let MV := q - p0
              let m := (p * s - α) / q
              if m ≥ s then true
              else
                allRange 1 (s - 1) fun r =>
                  if Nat.gcd r s != 1 then true
                  else
                    let r0 := min r (s - r)
                    if r0 * q ≥ p0 * s then true
                    else
                      let k := (r * q) / s
                      let β := r * q - k * s
                      if β == 0 || β ≥ s then true
                      else
                        let dR3 := 2 * β
                        let dR4 := 2 * (s - β)
                        let nlo := max ((MV * max dR3 dR4 + q - 1) / q - 1) 1
                        let nhi := min ((MV * (min dR3 dR4 + q)) / q - 1) 43
                        allRange nlo nhi fun n => !validBBoxNat n p q k r s m

def checkCL0 : Bool :=
  allRange 3 32 fun q =>
    if q % 2 == 0 then true
    else
      let α := (q + 1) / 2
      let smax := if q == 3 then 5 else if q == 5 then 20 else 30
      allRange 4 smax fun s =>
        if Nat.gcd q s != 1 || decide (27 ≤ ((q : Int) - 6) * ((s : Int) - 4)) then true
        else
          allRange 1 (q - 1) fun p =>
            if Nat.gcd p q != 1 then true
            else if p * s < α || (p * s - α) % q != 0 then true
            else
              let p0 := min p (q - p)
              let MV := q - p0
              let m := (p * s - α) / q
              if m ≥ s then true
              else
                allRange 1 (s - 1) fun r =>
                  if Nat.gcd r s != 1 then true
                  else
                    let r0 := min r (s - r)
                    if r0 * q ≥ p0 * s then true
                    else
                      let k := (r * q) / s
                      let β := r * q - k * s
                      if β == 0 || β ≥ s then true
                      else
                        let dL3 := 2 * (s - β)
                        let dL4 := 2 * β
                        let nlo := max ((MV * max dL3 dL4 + q - 1) / q - 1) 1
                        let nhi := min ((MV * (min dL3 dL4 + q)) / q - 1) 61
                        allRange nlo nhi fun n => !validBBoxNat n p q k r s m

theorem cert_cT0 : checkCT0 = true := by decide
theorem cert_cR0 : checkCR0 = true := by decide
theorem cert_cL0 : checkCL0 = true := by decide

structure DiamondSystem where
  n : ℤ
  p : ℤ
  q : ℤ
  k : ℤ
  r : ℤ
  s : ℤ
  m : ℤ
  dL3 : ℤ
  dL4 : ℤ
  dR3 : ℤ
  dR4 : ℤ
  dB1 : ℤ
  dB2 : ℤ
  dT1 : ℤ
  dT2 : ℤ
  hn : 1 ≤ n
  hq : 3 ≤ q
  hp1 : 1 ≤ p
  hp2 : p ≤ q - 1
  hcop_pq : Int.gcd p q = 1
  hk0 : 0 ≤ k
  hk1 : k ≤ q - 1
  hs : 3 ≤ s
  hr1 : 1 ≤ r
  hr2 : r ≤ s - 1
  hcop_rs : Int.gcd r s = 1
  hm0 : 0 ≤ m
  hm1 : m ≤ s - 1
  hα1 : 1 ≤ p * s - m * q
  hα2 : p * s - m * q ≤ q - 1
  hβ1 : 1 ≤ r * q - k * s
  hβ2 : r * q - k * s ≤ s - 1
  hdL3_ge2 : 2 ≤ dL3
  hdL4_ge2 : 2 ≤ dL4
  hdR3_ge2 : 2 ≤ dR3
  hdR4_ge2 : 2 ≤ dR4
  hdB1_ge2 : 2 ≤ dB1
  hdB2_ge2 : 2 ≤ dB2
  hdT1_ge2 : 2 ≤ dT1
  hdT2_ge2 : 2 ≤ dT2
  hL3_up1 : p * dL3 ≤ q * n + (k + 1)
  hL3_up2 : (q - p) * dL3 ≤ q * (n + 1) - (k + 1)
  hL3_lo : q * n + (k + 1) < p * (dL3 + q) ∨ q * (n + 1) - (k + 1) < (q - p) * (dL3 + q)
  hR3_up1 : p * dR3 ≤ q * n + k
  hR3_up2 : (q - p) * dR3 ≤ q * (n + 1) - k
  hR3_lo : q * n + k < p * (dR3 + q) ∨ q * (n + 1) - k < (q - p) * (dR3 + q)
  hL4_up1 : (q - p) * dL4 ≤ q * n + k
  hL4_up2 : p * dL4 ≤ q * (n + 1) - k
  hL4_lo : q * n + k < (q - p) * (dL4 + q) ∨ q * (n + 1) - k < p * (dL4 + q)
  hR4_up1 : (q - p) * dR4 ≤ q * n + (k + 1)
  hR4_up2 : p * dR4 ≤ q * (n + 1) - (k + 1)
  hR4_lo : q * n + (k + 1) < (q - p) * (dR4 + q) ∨ q * (n + 1) - (k + 1) < p * (dR4 + q)
  hB1_up1 : r * dB1 ≤ s * n + (m + 1)
  hB1_up2 : (s - r) * dB1 ≤ s * (n + 1) - (m + 1)
  hB1_lo : s * n + (m + 1) < r * (dB1 + s) ∨ s * (n + 1) - (m + 1) < (s - r) * (dB1 + s)
  hT1_up1 : r * dT1 ≤ s * n + m
  hT1_up2 : (s - r) * dT1 ≤ s * (n + 1) - m
  hT1_lo : s * n + m < r * (dT1 + s) ∨ s * (n + 1) - m < (s - r) * (dT1 + s)
  hB2_up1 : (s - r) * dB2 ≤ s * n + m
  hB2_up2 : r * dB2 ≤ s * (n + 1) - m
  hB2_lo : s * n + m < (s - r) * (dB2 + s) ∨ s * (n + 1) - m < r * (dB2 + s)
  hT2_up1 : (s - r) * dT2 ≤ s * n + (m + 1)
  hT2_up2 : r * dT2 ≤ s * (n + 1) - (m + 1)
  hT2_lo : s * n + (m + 1) < (s - r) * (dT2 + s) ∨ s * (n + 1) - (m + 1) < r * (dT2 + s)
  hL3_cong : q ∣ p * dL3 - (k + 1)
  hL4_cong : q ∣ p * dL4 + k
  hR3_cong : q ∣ p * dR3 - k
  hR4_cong : q ∣ p * dR4 + (k + 1)
  hB1_cong : s ∣ r * dB1 - (m + 1)
  hB2_cong : s ∣ r * dB2 + m
  hT1_cong : s ∣ r * dT1 - m
  hT2_cong : s ∣ r * dT2 + (m + 1)
  hJB_hi : max p (q - p) * (dR3 + dL4) ≤ q * (2 * n + 1)
  hJT_hi : max p (q - p) * (dL3 + dR4) ≤ q * (2 * n + 1)
  hKL_hi : max r (s - r) * (dT1 + dB2) ≤ s * (2 * n + 1)
  hKR_hi : max r (s - r) * (dB1 + dT2) ≤ s * (2 * n + 1)
  hBBox_L_pos : 0 < (s * dL4 - (r * q - k * s) * (dL3 + dL4)) / q →
    ((s * dL4 - (r * q - k * s) * (dL3 + dL4)) / q) * (dT1 + dT2) < dL3 + dL4
  hBBox_L_neg : (s * dL4 - (r * q - k * s) * (dL3 + dL4)) / q < 0 →
    (-((s * dL4 - (r * q - k * s) * (dL3 + dL4)) / q)) * (dB1 + dB2) < dL3 + dL4
  hBBox_R_pos : 0 < (s * dR3 - (r * q - k * s) * (dR3 + dR4)) / q →
    ((s * dR3 - (r * q - k * s) * (dR3 + dR4)) / q) * (dT1 + dT2) < dR3 + dR4
  hBBox_R_neg : (s * dR3 - (r * q - k * s) * (dR3 + dR4)) / q < 0 →
    (-((s * dR3 - (r * q - k * s) * (dR3 + dR4)) / q)) * (dB1 + dB2) < dR3 + dR4
  hBBox_B_pos : 0 < (q * dB2 - (p * s - m * q) * (dB1 + dB2)) / s →
    ((q * dB2 - (p * s - m * q) * (dB1 + dB2)) / s) * (dR3 + dR4) < dB1 + dB2
  hBBox_B_neg : (q * dB2 - (p * s - m * q) * (dB1 + dB2)) / s < 0 →
    (-((q * dB2 - (p * s - m * q) * (dB1 + dB2)) / s)) * (dL3 + dL4) < dB1 + dB2
  hBBox_T_pos : 0 < (q * dT1 - (p * s - m * q) * (dT1 + dT2)) / s →
    ((q * dT1 - (p * s - m * q) * (dT1 + dT2)) / s) * (dR3 + dR4) < dT1 + dT2
  hBBox_T_neg : (q * dT1 - (p * s - m * q) * (dT1 + dT2)) / s < 0 →
    (-((q * dT1 - (p * s - m * q) * (dT1 + dT2)) / s)) * (dL3 + dL4) < dT1 + dT2

namespace DiamondSystem

def α (D : DiamondSystem) : ℤ := D.p * D.s - D.m * D.q
def β (D : DiamondSystem) : ℤ := D.r * D.q - D.k * D.s
def MV (D : DiamondSystem) : ℤ := max D.p (D.q - D.p)
def MH (D : DiamondSystem) : ℤ := max D.r (D.s - D.r)
def p0 (D : DiamondSystem) : ℤ := min D.p (D.q - D.p)
def r0 (D : DiamondSystem) : ℤ := min D.r (D.s - D.r)
def DL (D : DiamondSystem) : ℤ := D.dL3 + D.dL4
def DR (D : DiamondSystem) : ℤ := D.dR3 + D.dR4
def DB (D : DiamondSystem) : ℤ := D.dB1 + D.dB2
def DT (D : DiamondSystem) : ℤ := D.dT1 + D.dT2
def cL (D : DiamondSystem) : ℤ := (D.s * D.dL4 - D.β * D.DL) / D.q
def cR (D : DiamondSystem) : ℤ := (D.s * D.dR3 - D.β * D.DR) / D.q
def cB (D : DiamondSystem) : ℤ := (D.q * D.dB2 - D.α * D.DB) / D.s
def cT (D : DiamondSystem) : ℤ := (D.q * D.dT1 - D.α * D.DT) / D.s

lemma hq_pos (D : DiamondSystem) : 0 < D.q := by linarith [D.hq]
lemma hs_pos (D : DiamondSystem) : 0 < D.s := by linarith [D.hs]
lemma hMV_pos (D : DiamondSystem) : 1 ≤ D.MV := by dsimp [MV]; have := D.hp1; have := D.hp2; omega
lemma hMH_pos (D : DiamondSystem) : 1 ≤ D.MH := by dsimp [MH]; have := D.hr1; have := D.hr2; omega
lemma hp0_pos (D : DiamondSystem) : 1 ≤ D.p0 := by dsimp [p0]; have := D.hp1; have := D.hp2; omega
lemma hr0_pos (D : DiamondSystem) : 1 ≤ D.r0 := by dsimp [r0]; have := D.hr1; have := D.hr2; omega
lemma hMV_p0 (D : DiamondSystem) : D.MV + D.p0 = D.q := by dsimp [MV, p0]; omega
lemma hMH_r0 (D : DiamondSystem) : D.MH + D.r0 = D.s := by dsimp [MH, r0]; omega
lemma hDL_pos (D : DiamondSystem) : 0 < D.DL := by dsimp [DL]; linarith [D.hdL3_ge2, D.hdL4_ge2]
lemma hDR_pos (D : DiamondSystem) : 0 < D.DR := by dsimp [DR]; linarith [D.hdR3_ge2, D.hdR4_ge2]
lemma hDB_pos (D : DiamondSystem) : 0 < D.DB := by dsimp [DB]; linarith [D.hdB1_ge2, D.hdB2_ge2]
lemma hDT_pos (D : DiamondSystem) : 0 < D.DT := by dsimp [DT]; linarith [D.hdT1_ge2, D.hdT2_ge2]
lemma hBL_pos (D : DiamondSystem) (h : 0 < D.cL) : D.cL * D.DT < D.DL := D.hBBox_L_pos h
lemma hBL_neg (D : DiamondSystem) (h : D.cL < 0) : (-D.cL) * D.DB < D.DL := D.hBBox_L_neg h
lemma hBR_pos (D : DiamondSystem) (h : 0 < D.cR) : D.cR * D.DT < D.DR := D.hBBox_R_pos h
lemma hBR_neg (D : DiamondSystem) (h : D.cR < 0) : (-D.cR) * D.DB < D.DR := D.hBBox_R_neg h
lemma hBB_pos (D : DiamondSystem) (h : 0 < D.cB) : D.cB * D.DR < D.DB := D.hBBox_B_pos h
lemma hBB_neg (D : DiamondSystem) (h : D.cB < 0) : (-D.cB) * D.DL < D.DB := D.hBBox_B_neg h
lemma hBT_pos (D : DiamondSystem) (h : 0 < D.cT) : D.cT * D.DR < D.DT := D.hBBox_T_pos h
lemma hBT_neg (D : DiamondSystem) (h : D.cT < 0) : (-D.cT) * D.DL < D.DT := D.hBBox_T_neg h

lemma hDL_cong (D : DiamondSystem) : D.q ∣ D.p * D.DL - 1 := by
  rcases D.hL3_cong with ⟨a, ha⟩; rcases D.hL4_cong with ⟨b, hb⟩
  exact ⟨a + b, by dsimp [DL]; linarith⟩

lemma hDR_cong (D : DiamondSystem) : D.q ∣ D.p * D.DR + 1 := by
  rcases D.hR3_cong with ⟨a, ha⟩; rcases D.hR4_cong with ⟨b, hb⟩
  exact ⟨a + b, by dsimp [DR]; linarith⟩

lemma hDB_cong (D : DiamondSystem) : D.s ∣ D.r * D.DB - 1 := by
  rcases D.hB1_cong with ⟨a, ha⟩; rcases D.hB2_cong with ⟨b, hb⟩
  exact ⟨a + b, by dsimp [DB]; linarith⟩

lemma hDT_cong (D : DiamondSystem) : D.s ∣ D.r * D.DT + 1 := by
  rcases D.hT1_cong with ⟨a, ha⟩; rcases D.hT2_cong with ⟨b, hb⟩
  exact ⟨a + b, by dsimp [DT]; linarith⟩

lemma hJB_dvd (D : DiamondSystem) : D.q ∣ D.dR3 + D.dL4 := by
  rcases D.hR3_cong with ⟨a, ha⟩; rcases D.hL4_cong with ⟨b, hb⟩
  exact dvd_of_cop_mul_dvd D.hcop_pq ⟨a + b, by linarith⟩

lemma hJT_dvd (D : DiamondSystem) : D.q ∣ D.dL3 + D.dR4 := by
  rcases D.hL3_cong with ⟨a, ha⟩; rcases D.hR4_cong with ⟨b, hb⟩
  exact dvd_of_cop_mul_dvd D.hcop_pq ⟨a + b, by linarith⟩

lemma hKL_dvd (D : DiamondSystem) : D.s ∣ D.dT1 + D.dB2 := by
  rcases D.hT1_cong with ⟨a, ha⟩; rcases D.hB2_cong with ⟨b, hb⟩
  exact dvd_of_cop_mul_dvd D.hcop_rs ⟨a + b, by linarith⟩

lemma hKR_dvd (D : DiamondSystem) : D.s ∣ D.dB1 + D.dT2 := by
  rcases D.hB1_cong with ⟨a, ha⟩; rcases D.hT2_cong with ⟨b, hb⟩
  exact dvd_of_cop_mul_dvd D.hcop_rs ⟨a + b, by linarith⟩

lemma hcL_eq (D : DiamondSystem) : D.q * D.cL = D.s * D.dL4 - D.β * D.DL := by
  have hdvd : D.q ∣ D.s * D.dL4 - D.β * D.DL := by
    apply dvd_of_cop_mul_dvd D.hcop_pq
    rcases D.hL4_cong with ⟨a, ha⟩
    rcases D.hDL_cong with ⟨b, hb⟩
    refine ⟨D.s * a - D.β * b - D.r, ?_⟩
    have h1 : D.p * (D.s * D.dL4 - D.β * D.DL) - D.q * (D.s * a - D.β * b - D.r) =
      D.s * (D.p * D.dL4 + D.k - D.q * a) - D.β * (D.p * D.DL - 1 - D.q * b) := by
      dsimp [β]; ring
    have h2 : D.s * (D.p * D.dL4 + D.k - D.q * a) = 0 := by rw [ha]; ring
    have h3 : D.β * (D.p * D.DL - 1 - D.q * b) = 0 := by rw [hb]; ring
    linarith [h1, h2, h3]
  rcases hdvd with ⟨c, hc⟩
  have h1 : D.cL = c := by
    dsimp [cL]; rw [hc, Int.mul_ediv_cancel_left _ (by linarith [D.hq])]
  rw [h1, hc]

lemma hcR_eq (D : DiamondSystem) : D.q * D.cR = D.s * D.dR3 - D.β * D.DR := by
  have hdvd : D.q ∣ D.s * D.dR3 - D.β * D.DR := by
    apply dvd_of_cop_mul_dvd D.hcop_pq
    rcases D.hR3_cong with ⟨a, ha⟩
    rcases D.hDR_cong with ⟨b, hb⟩
    refine ⟨D.s * a - D.β * b + D.r, ?_⟩
    have h1 : D.p * (D.s * D.dR3 - D.β * D.DR) - D.q * (D.s * a - D.β * b + D.r) =
      D.s * (D.p * D.dR3 - D.k - D.q * a) - D.β * (D.p * D.DR + 1 - D.q * b) := by
      dsimp [β]; ring
    have h2 : D.s * (D.p * D.dR3 - D.k - D.q * a) = 0 := by rw [ha]; ring
    have h3 : D.β * (D.p * D.DR + 1 - D.q * b) = 0 := by rw [hb]; ring
    linarith [h1, h2, h3]
  rcases hdvd with ⟨c, hc⟩
  have h1 : D.cR = c := by
    dsimp [cR]; rw [hc, Int.mul_ediv_cancel_left _ (by linarith [D.hq])]
  rw [h1, hc]

lemma hcB_eq (D : DiamondSystem) : D.s * D.cB = D.q * D.dB2 - D.α * D.DB := by
  have hdvd : D.s ∣ D.q * D.dB2 - D.α * D.DB := by
    apply dvd_of_cop_mul_dvd D.hcop_rs
    rcases D.hB2_cong with ⟨a, ha⟩
    rcases D.hDB_cong with ⟨b, hb⟩
    refine ⟨D.q * a - D.α * b - D.p, ?_⟩
    have h1 : D.r * (D.q * D.dB2 - D.α * D.DB) - D.s * (D.q * a - D.α * b - D.p) =
      D.q * (D.r * D.dB2 + D.m - D.s * a) - D.α * (D.r * D.DB - 1 - D.s * b) := by
      dsimp [α]; ring
    have h2 : D.q * (D.r * D.dB2 + D.m - D.s * a) = 0 := by rw [ha]; ring
    have h3 : D.α * (D.r * D.DB - 1 - D.s * b) = 0 := by rw [hb]; ring
    linarith [h1, h2, h3]
  rcases hdvd with ⟨c, hc⟩
  have h1 : D.cB = c := by
    dsimp [cB]; rw [hc, Int.mul_ediv_cancel_left _ (by linarith [D.hs])]
  rw [h1, hc]

lemma hcT_eq (D : DiamondSystem) : D.s * D.cT = D.q * D.dT1 - D.α * D.DT := by
  have hdvd : D.s ∣ D.q * D.dT1 - D.α * D.DT := by
    apply dvd_of_cop_mul_dvd D.hcop_rs
    rcases D.hT1_cong with ⟨a, ha⟩
    rcases D.hDT_cong with ⟨b, hb⟩
    refine ⟨D.q * a - D.α * b + D.p, ?_⟩
    have h1 : D.r * (D.q * D.dT1 - D.α * D.DT) - D.s * (D.q * a - D.α * b + D.p) =
      D.q * (D.r * D.dT1 - D.m - D.s * a) - D.α * (D.r * D.DT + 1 - D.s * b) := by
      dsimp [α]; ring
    have h2 : D.q * (D.r * D.dT1 - D.m - D.s * a) = 0 := by rw [ha]; ring
    have h3 : D.α * (D.r * D.DT + 1 - D.s * b) = 0 := by rw [hb]; ring
    linarith [h1, h2, h3]
  rcases hdvd with ⟨c, hc⟩
  have h1 : D.cT = c := by
    dsimp [cT]; rw [hc, Int.mul_ediv_cancel_left _ (by linarith [D.hs])]
  rw [h1, hc]

lemma hL4_cong' (D : DiamondSystem) : D.q ∣ (D.q - D.p) * D.dL4 - D.k := by
  rcases D.hL4_cong with ⟨a, ha⟩; exact ⟨D.dL4 - a, by linarith⟩
lemma hR4_cong' (D : DiamondSystem) : D.q ∣ (D.q - D.p) * D.dR4 - (D.k + 1) := by
  rcases D.hR4_cong with ⟨a, ha⟩; exact ⟨D.dR4 - a, by linarith⟩
lemma hB2_cong' (D : DiamondSystem) : D.s ∣ (D.s - D.r) * D.dB2 - D.m := by
  rcases D.hB2_cong with ⟨a, ha⟩; exact ⟨D.dB2 - a, by linarith⟩
lemma hT2_cong' (D : DiamondSystem) : D.s ∣ (D.s - D.r) * D.dT2 - (D.m + 1) := by
  rcases D.hT2_cong with ⟨a, ha⟩; exact ⟨D.dT2 - a, by linarith⟩

lemma hL3_up (D : DiamondSystem) : D.MV * D.dL3 ≤ D.q * (D.n + 1) := by
  dsimp [MV]; rcases max_choice D.p (D.q - D.p) with h | h <;> rw [h] <;> linarith [D.hL3_up1, D.hL3_up2, D.hk0, D.hk1]
lemma hR3_up (D : DiamondSystem) : D.MV * D.dR3 ≤ D.q * (D.n + 1) := by
  dsimp [MV]; rcases max_choice D.p (D.q - D.p) with h | h <;> rw [h] <;> linarith [D.hR3_up1, D.hR3_up2, D.hk0, D.hk1]
lemma hL4_up (D : DiamondSystem) : D.MV * D.dL4 ≤ D.q * (D.n + 1) := by
  dsimp [MV]; rcases max_choice D.p (D.q - D.p) with h | h <;> rw [h] <;> linarith [D.hL4_up1, D.hL4_up2, D.hk0, D.hk1]
lemma hR4_up (D : DiamondSystem) : D.MV * D.dR4 ≤ D.q * (D.n + 1) := by
  dsimp [MV]; rcases max_choice D.p (D.q - D.p) with h | h <;> rw [h] <;> linarith [D.hR4_up1, D.hR4_up2, D.hk0, D.hk1]

lemma hB1_up (D : DiamondSystem) : D.MH * D.dB1 ≤ D.s * (D.n + 1) := by
  dsimp [MH]; rcases max_choice D.r (D.s - D.r) with h | h <;> rw [h] <;> linarith [D.hB1_up1, D.hB1_up2, D.hm0, D.hm1]
lemma hT1_up (D : DiamondSystem) : D.MH * D.dT1 ≤ D.s * (D.n + 1) := by
  dsimp [MH]; rcases max_choice D.r (D.s - D.r) with h | h <;> rw [h] <;> linarith [D.hT1_up1, D.hT1_up2, D.hm0, D.hm1]
lemma hB2_up (D : DiamondSystem) : D.MH * D.dB2 ≤ D.s * (D.n + 1) := by
  dsimp [MH]; rcases max_choice D.r (D.s - D.r) with h | h <;> rw [h] <;> linarith [D.hB2_up1, D.hB2_up2, D.hm0, D.hm1]
lemma hT2_up (D : DiamondSystem) : D.MH * D.dT2 ≤ D.s * (D.n + 1) := by
  dsimp [MH]; rcases max_choice D.r (D.s - D.r) with h | h <;> rw [h] <;> linarith [D.hT2_up1, D.hT2_up2, D.hm0, D.hm1]

lemma hL3_lb (D : DiamondSystem) : D.q * (D.n + 1) ≤ D.MV * (D.dL3 + D.q) :=
  max_slope_lower_bound (by linarith [D.hn]) D.hp1 D.hp2 (by linarith [D.hk0]) (by linarith [D.hk1]) D.hL3_cong D.hL3_lo
lemma hR3_lb (D : DiamondSystem) : D.q * (D.n + 1) ≤ D.MV * (D.dR3 + D.q) :=
  max_slope_lower_bound (by linarith [D.hn]) D.hp1 D.hp2 (by linarith [D.hk0]) (by linarith [D.hk1]) D.hR3_cong D.hR3_lo
lemma hL4_lb (D : DiamondSystem) : D.q * (D.n + 1) ≤ D.MV * (D.dL4 + D.q) := by
  have := max_slope_lower_bound (p := D.q - D.p) (by linarith [D.hn]) (by linarith [D.hp2]) (by linarith [D.hp1]) (by linarith [D.hk0]) (by linarith [D.hk1]) D.hL4_cong' (by rcases D.hL4_lo with h | h; left; linarith; right; linarith)
  dsimp [MV]; rw [max_comm]; rw [show D.q - (D.q - D.p) = D.p by ring] at this; exact this
lemma hR4_lb (D : DiamondSystem) : D.q * (D.n + 1) ≤ D.MV * (D.dR4 + D.q) := by
  have := max_slope_lower_bound (p := D.q - D.p) (by linarith [D.hn]) (by linarith [D.hp2]) (by linarith [D.hp1]) (by linarith [D.hk0]) (by linarith [D.hk1]) D.hR4_cong' (by rcases D.hR4_lo with h | h; left; linarith; right; linarith)
  dsimp [MV]; rw [max_comm]; rw [show D.q - (D.q - D.p) = D.p by ring] at this; exact this

lemma hB1_lb (D : DiamondSystem) : D.s * (D.n + 1) ≤ D.MH * (D.dB1 + D.s) :=
  max_slope_lower_bound (by linarith [D.hn]) D.hr1 D.hr2 (by linarith [D.hm0]) (by linarith [D.hm1]) D.hB1_cong D.hB1_lo
lemma hT1_lb (D : DiamondSystem) : D.s * (D.n + 1) ≤ D.MH * (D.dT1 + D.s) :=
  max_slope_lower_bound (by linarith [D.hn]) D.hr1 D.hr2 (by linarith [D.hm0]) (by linarith [D.hm1]) D.hT1_cong D.hT1_lo
lemma hB2_lb (D : DiamondSystem) : D.s * (D.n + 1) ≤ D.MH * (D.dB2 + D.s) := by
  have := max_slope_lower_bound (p := D.s - D.r) (by linarith [D.hn]) (by linarith [D.hr2]) (by linarith [D.hr1]) (by linarith [D.hm0]) (by linarith [D.hm1]) D.hB2_cong' (by rcases D.hB2_lo with h | h; left; linarith; right; linarith)
  dsimp [MH]; rw [max_comm]; rw [show D.s - (D.s - D.r) = D.r by ring] at this; exact this
lemma hT2_lb (D : DiamondSystem) : D.s * (D.n + 1) ≤ D.MH * (D.dT2 + D.s) := by
  have := max_slope_lower_bound (p := D.s - D.r) (by linarith [D.hn]) (by linarith [D.hr2]) (by linarith [D.hr1]) (by linarith [D.hm0]) (by linarith [D.hm1]) D.hT2_cong' (by rcases D.hT2_lo with h | h; left; linarith; right; linarith)
  dsimp [MH]; rw [max_comm]; rw [show D.s - (D.s - D.r) = D.r by ring] at this; exact this

lemma hdL_diff (D : DiamondSystem) : D.dL4 - D.dL3 ≤ D.q := by nlinarith [D.hL4_up, D.hL3_lb, D.hMV_pos]
lemma hdR_diff (D : DiamondSystem) : D.dR4 - D.dR3 ≤ D.q := by nlinarith [D.hR4_up, D.hR3_lb, D.hMV_pos]
lemma hdR_diff' (D : DiamondSystem) : D.dR3 - D.dR4 ≤ D.q := by nlinarith [D.hR3_up, D.hR4_lb, D.hMV_pos]
lemma hdT_diff (D : DiamondSystem) : D.dT2 - D.dT1 ≤ D.s := by nlinarith [D.hT2_up, D.hT1_lb, D.hMH_pos]

lemma hDLR_diff (D : DiamondSystem) : -2 * D.q ≤ D.DL - D.DR ∧ D.DL - D.DR ≤ 2 * D.q := by
  constructor <;> dsimp [DL, DR] <;> nlinarith [D.hL3_up, D.hL4_up, D.hR3_up, D.hR4_up, D.hL3_lb, D.hL4_lb, D.hR3_lb, D.hR4_lb, D.hMV_pos]
lemma hDBT_diff (D : DiamondSystem) : -2 * D.s ≤ D.DB - D.DT ∧ D.DB - D.DT ≤ 2 * D.s := by
  constructor <;> dsimp [DB, DT] <;> nlinarith [D.hB1_up, D.hB2_up, D.hT1_up, D.hT2_up, D.hB1_lb, D.hB2_lb, D.hT1_lb, D.hT2_lb, D.hMH_pos]

lemma hJ_extract (D : DiamondSystem) :
    ∃ J_B J_T : ℤ,
      D.dR3 + D.dL4 = J_B * D.q ∧
      D.dL3 + D.dR4 = J_T * D.q ∧
      1 ≤ J_B ∧ 1 ≤ J_T ∧
      -1 ≤ J_B - J_T ∧ J_B - J_T ≤ 1 ∧
      D.MV * J_B ≤ 2 * D.n + 1 ∧
      D.MV * J_T ≤ 2 * D.n + 1 ∧
      2 * D.n + 2 ≤ D.MV * (J_B + 2) ∧
      2 * D.n + 2 ≤ D.MV * (J_T + 2) ∧
      D.cL + D.cR = (D.s - D.β) * J_B - D.β * J_T ∧
      D.DL + D.DR = (J_B + J_T) * D.q := by
  rcases D.hJB_dvd with ⟨JB, hJB⟩
  rcases D.hJT_dvd with ⟨JT, hJT⟩
  have hJB' : D.dR3 + D.dL4 = JB * D.q := by linarith
  have hJT' : D.dL3 + D.dR4 = JT * D.q := by linarith
  have hJB1 : 1 ≤ JB := by nlinarith [D.hdR3_ge2, D.hdL4_ge2, D.hq]
  have hJT1 : 1 ≤ JT := by nlinarith [D.hdL3_ge2, D.hdR4_ge2, D.hq]
  have hJB_u : D.MV * JB ≤ 2 * D.n + 1 := by
    have h1 : D.q * (D.MV * JB) ≤ D.q * (2 * D.n + 1) := by
      calc D.q * (D.MV * JB) = D.MV * (JB * D.q) := by ring
        _ = D.MV * (D.dR3 + D.dL4) := by rw [← hJB']
        _ ≤ D.q * (2 * D.n + 1) := D.hJB_hi
    nlinarith [D.hq]
  have hJT_u : D.MV * JT ≤ 2 * D.n + 1 := by
    have h1 : D.q * (D.MV * JT) ≤ D.q * (2 * D.n + 1) := by
      calc D.q * (D.MV * JT) = D.MV * (JT * D.q) := by ring
        _ = D.MV * (D.dL3 + D.dR4) := by rw [← hJT']
        _ ≤ D.q * (2 * D.n + 1) := D.hJT_hi
    nlinarith [D.hq]
  have hJB_l : 2 * D.n + 2 ≤ D.MV * (JB + 2) := by
    have h1 : D.q * (2 * D.n + 2) ≤ D.q * (D.MV * (JB + 2)) := by
      calc D.q * (2 * D.n + 2) = D.q * (D.n + 1) + D.q * (D.n + 1) := by ring
        _ ≤ D.MV * (D.dR3 + D.q) + D.MV * (D.dL4 + D.q) := add_le_add D.hR3_lb D.hL4_lb
        _ = D.MV * ((D.dR3 + D.dL4) + 2 * D.q) := by ring
        _ = D.MV * (JB * D.q + 2 * D.q) := by rw [hJB']
        _ = D.q * (D.MV * (JB + 2)) := by ring
    nlinarith [D.hq]
  have hJT_l : 2 * D.n + 2 ≤ D.MV * (JT + 2) := by
    have h1 : D.q * (2 * D.n + 2) ≤ D.q * (D.MV * (JT + 2)) := by
      calc D.q * (2 * D.n + 2) = D.q * (D.n + 1) + D.q * (D.n + 1) := by ring
        _ ≤ D.MV * (D.dL3 + D.q) + D.MV * (D.dR4 + D.q) := add_le_add D.hL3_lb D.hR4_lb
        _ = D.MV * ((D.dL3 + D.dR4) + 2 * D.q) := by ring
        _ = D.MV * (JT * D.q + 2 * D.q) := by rw [hJT']
        _ = D.q * (D.MV * (JT + 2)) := by ring
    nlinarith [D.hq]
  have hdiff1 : -1 ≤ JB - JT := by nlinarith [D.hMV_pos]
  have hdiff2 : JB - JT ≤ 1 := by nlinarith [D.hMV_pos]
  have hcsum : D.cL + D.cR = (D.s - D.β) * JB - D.β * JT := by
    have hmul : D.q * (D.cL + D.cR) = D.q * ((D.s - D.β) * JB - D.β * JT) := by
      have hL := D.hcL_eq; have hR := D.hcR_eq; dsimp [DL, DR] at hL hR
      linear_combination hL + hR + D.s * hJB' - D.β * (hJB' + hJT')
    exact mul_left_cancel₀ (by linarith [D.hq]) hmul
  have hsum : D.DL + D.DR = (JB + JT) * D.q := by dsimp [DL, DR]; linarith
  exact ⟨JB, JT, hJB', hJT', hJB1, hJT1, hdiff1, hdiff2, hJB_u, hJT_u, hJB_l, hJT_l, hcsum, hsum⟩

lemma hK_extract (D : DiamondSystem) :
    ∃ K_L K_R : ℤ,
      D.dT1 + D.dB2 = K_L * D.s ∧
      D.dB1 + D.dT2 = K_R * D.s ∧
      1 ≤ K_L ∧ 1 ≤ K_R ∧
      -1 ≤ K_L - K_R ∧ K_L - K_R ≤ 1 ∧
      D.MH * K_L ≤ 2 * D.n + 1 ∧
      D.MH * K_R ≤ 2 * D.n + 1 ∧
      2 * D.n + 2 ≤ D.MH * (K_L + 2) ∧
      2 * D.n + 2 ≤ D.MH * (K_R + 2) ∧
      D.cB + D.cT = (D.q - D.α) * K_L - D.α * K_R ∧
      D.DB + D.DT = (K_L + K_R) * D.s := by
  rcases D.hKL_dvd with ⟨KL, hKL⟩
  rcases D.hKR_dvd with ⟨KR, hKR⟩
  have hKL' : D.dT1 + D.dB2 = KL * D.s := by linarith
  have hKR' : D.dB1 + D.dT2 = KR * D.s := by linarith
  have hKL1 : 1 ≤ KL := by nlinarith [D.hdT1_ge2, D.hdB2_ge2, D.hs]
  have hKR1 : 1 ≤ KR := by nlinarith [D.hdB1_ge2, D.hdT2_ge2, D.hs]
  have hKL_u : D.MH * KL ≤ 2 * D.n + 1 := by
    have h1 : D.s * (D.MH * KL) ≤ D.s * (2 * D.n + 1) := by
      calc D.s * (D.MH * KL) = D.MH * (KL * D.s) := by ring
        _ = D.MH * (D.dT1 + D.dB2) := by rw [← hKL']
        _ ≤ D.s * (2 * D.n + 1) := D.hKL_hi
    nlinarith [D.hs]
  have hKR_u : D.MH * KR ≤ 2 * D.n + 1 := by
    have h1 : D.s * (D.MH * KR) ≤ D.s * (2 * D.n + 1) := by
      calc D.s * (D.MH * KR) = D.MH * (KR * D.s) := by ring
        _ = D.MH * (D.dB1 + D.dT2) := by rw [← hKR']
        _ ≤ D.s * (2 * D.n + 1) := D.hKR_hi
    nlinarith [D.hs]
  have hKL_l : 2 * D.n + 2 ≤ D.MH * (KL + 2) := by
    have h1 : D.s * (2 * D.n + 2) ≤ D.s * (D.MH * (KL + 2)) := by
      calc D.s * (2 * D.n + 2) = D.s * (D.n + 1) + D.s * (D.n + 1) := by ring
        _ ≤ D.MH * (D.dT1 + D.s) + D.MH * (D.dB2 + D.s) := add_le_add D.hT1_lb D.hB2_lb
        _ = D.MH * ((D.dT1 + D.dB2) + 2 * D.s) := by ring
        _ = D.MH * (KL * D.s + 2 * D.s) := by rw [hKL']
        _ = D.s * (D.MH * (KL + 2)) := by ring
    nlinarith [D.hs]
  have hKR_l : 2 * D.n + 2 ≤ D.MH * (KR + 2) := by
    have h1 : D.s * (2 * D.n + 2) ≤ D.s * (D.MH * (KR + 2)) := by
      calc D.s * (2 * D.n + 2) = D.s * (D.n + 1) + D.s * (D.n + 1) := by ring
        _ ≤ D.MH * (D.dB1 + D.s) + D.MH * (D.dT2 + D.s) := add_le_add D.hB1_lb D.hT2_lb
        _ = D.MH * ((D.dB1 + D.dT2) + 2 * D.s) := by ring
        _ = D.MH * (KR * D.s + 2 * D.s) := by rw [hKR']
        _ = D.s * (D.MH * (KR + 2)) := by ring
    nlinarith [D.hs]
  have hdiff1 : -1 ≤ KL - KR := by nlinarith [D.hMH_pos]
  have hdiff2 : KL - KR ≤ 1 := by nlinarith [D.hMH_pos]
  have hcsum : D.cB + D.cT = (D.q - D.α) * KL - D.α * KR := by
    have hmul : D.s * (D.cB + D.cT) = D.s * ((D.q - D.α) * KL - D.α * KR) := by
      have hB := D.hcB_eq; have hT := D.hcT_eq; dsimp [DB, DT] at hB hT
      linear_combination hB + hT + D.q * hKL' - D.α * (hKL' + hKR')
    exact mul_left_cancel₀ (by linarith [D.hs]) hmul
  have hsum : D.DB + D.DT = (KL + KR) * D.s := by dsimp [DB, DT]; linarith
  exact ⟨KL, KR, hKL', hKR', hKL1, hKR1, hdiff1, hdiff2, hKL_u, hKR_u, hKL_l, hKR_l, hcsum, hsum⟩

lemma validBBoxNat_of_diamond (D : DiamondSystem) :
    validBBoxNat D.n.toNat D.p.toNat D.q.toNat D.k.toNat D.r.toNat D.s.toNat D.m.toNat = true := by
  have hpN : (D.p.toNat : ℤ) = D.p := Int.toNat_of_nonneg (by linarith [D.hp1])
  have hqN : (D.q.toNat : ℤ) = D.q := Int.toNat_of_nonneg (by linarith [D.hq])
  have hkN : (D.k.toNat : ℤ) = D.k := Int.toNat_of_nonneg D.hk0
  have hrN : (D.r.toNat : ℤ) = D.r := Int.toNat_of_nonneg (by linarith [D.hr1])
  have hsN : (D.s.toNat : ℤ) = D.s := Int.toNat_of_nonneg (by linarith [D.hs])
  have hmN : (D.m.toNat : ℤ) = D.m := Int.toNat_of_nonneg D.hm0
  have hbridge : ∀ {n' p' q' y0' d' : ℤ},
      1 ≤ n' → 1 ≤ p' → p' < q' → 0 ≤ y0' → y0' ≤ q' → 2 ≤ d' →
      Int.gcd p' q' = 1 →
      q' ∣ p' * d' - y0' →
      p' * d' ≤ q' * n' + y0' →
      (q' - p') * d' ≤ q' * (n' + 1) - y0' →
      (q' * n' + y0' < p' * (d' + q') ∨ q' * (n' + 1) - y0' < (q' - p') * (d' + q')) →
      maxSlopeNat n'.toNat p'.toNat q'.toNat y0'.toNat = d'.toNat := by
    intro n' p' q' y0' d' hn' hp1' hp2' hy0' hy1' hd2' hcop' hcong' hu1' hu2' hlo'
    have h1 : (n'.toNat : ℤ) = n' := Int.toNat_of_nonneg (by omega)
    have h2 : (p'.toNat : ℤ) = p' := Int.toNat_of_nonneg (by omega)
    have h3 : (q'.toNat : ℤ) = q' := Int.toNat_of_nonneg (by omega)
    have h4 : (y0'.toNat : ℤ) = y0' := Int.toNat_of_nonneg hy0'
    have h5 : (d'.toNat : ℤ) = d' := Int.toNat_of_nonneg (by omega)
    apply eq_maxSlopeNat (by omega) (by omega) (by omega)
    · have : Int.gcd (p'.toNat : ℤ) (q'.toNat : ℤ) = 1 := by rwa [h2, h3]
      exact this
    · rcases hcong' with ⟨t, ht⟩
      have heqZ : ((p'.toNat * d'.toNat : Nat) : ℤ) % (q'.toNat : ℤ) = (y0'.toNat : ℤ) % (q'.toNat : ℤ) := by
        push_cast; rw [h2, h3, h4, h5]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp ⟨t, ht⟩)
      exact_mod_cast heqZ
    · zify; rw [h1, h2, h3, h4, h5]; exact hu1'
    · zify [show p'.toNat ≤ q'.toNat by omega, show y0'.toNat ≤ q'.toNat * (n'.toNat + 1) by nlinarith]
      rw [h1, h2, h3, h4, h5]; exact hu2'
    · rcases hlo' with h | h
      · left; zify; rw [h1, h2, h3, h4, h5]; exact h
      · right; zify [show p'.toNat ≤ q'.toNat by omega, show y0'.toNat ≤ q'.toNat * (n'.toNat + 1) by nlinarith]
        rw [h1, h2, h3, h4, h5]; exact h
  have hL3_eq : maxSlopeNat D.n.toNat D.p.toNat D.q.toNat (D.k.toNat + 1) = D.dL3.toNat := by
    have : D.k.toNat + 1 = (D.k + 1).toNat := by omega
    rw [this]; exact hbridge D.hn D.hp1 (by linarith [D.hp2]) (by linarith [D.hk0]) (by linarith [D.hk1])
      D.hdL3_ge2 D.hcop_pq D.hL3_cong D.hL3_up1 D.hL3_up2 D.hL3_lo
  have hR3_eq : maxSlopeNat D.n.toNat D.p.toNat D.q.toNat D.k.toNat = D.dR3.toNat :=
    hbridge D.hn D.hp1 (by linarith [D.hp2]) D.hk0 (by linarith [D.hk1])
      D.hdR3_ge2 D.hcop_pq D.hR3_cong D.hR3_up1 D.hR3_up2 D.hR3_lo
  have hL4_eq : maxSlopeNat D.n.toNat (D.q.toNat - D.p.toNat) D.q.toNat D.k.toNat = D.dL4.toNat := by
    have : D.q.toNat - D.p.toNat = (D.q - D.p).toNat := by omega
    rw [this]; exact hbridge D.hn (by linarith [D.hp2]) (by linarith [D.hp1]) D.hk0 (by linarith [D.hk1])
      D.hdL4_ge2 (gcd_sub_left D.hcop_pq) D.hL4_cong' D.hL4_up1 (by convert D.hL4_up2 using 2; ring)
      (by convert D.hL4_lo using 2; ring)
  have hR4_eq : maxSlopeNat D.n.toNat (D.q.toNat - D.p.toNat) D.q.toNat (D.k.toNat + 1) = D.dR4.toNat := by
    have h1 : D.q.toNat - D.p.toNat = (D.q - D.p).toNat := by omega
    have h2 : D.k.toNat + 1 = (D.k + 1).toNat := by omega
    rw [h1, h2]; exact hbridge D.hn (by linarith [D.hp2]) (by linarith [D.hp1]) (by linarith [D.hk0]) (by linarith [D.hk1])
      D.hdR4_ge2 (gcd_sub_left D.hcop_pq) D.hR4_cong' D.hR4_up1 (by convert D.hR4_up2 using 2; ring)
      (by convert D.hR4_lo using 2; ring)
  have hB1_eq : maxSlopeNat D.n.toNat D.r.toNat D.s.toNat (D.m.toNat + 1) = D.dB1.toNat := by
    have : D.m.toNat + 1 = (D.m + 1).toNat := by omega
    rw [this]; exact hbridge D.hn D.hr1 (by linarith [D.hr2]) (by linarith [D.hm0]) (by linarith [D.hm1])
      D.hdB1_ge2 D.hcop_rs D.hB1_cong D.hB1_up1 D.hB1_up2 D.hB1_lo
  have hT1_eq : maxSlopeNat D.n.toNat D.r.toNat D.s.toNat D.m.toNat = D.dT1.toNat :=
    hbridge D.hn D.hr1 (by linarith [D.hr2]) D.hm0 (by linarith [D.hm1])
      D.hdT1_ge2 D.hcop_rs D.hT1_cong D.hT1_up1 D.hT1_up2 D.hT1_lo
  have hB2_eq : maxSlopeNat D.n.toNat (D.s.toNat - D.r.toNat) D.s.toNat D.m.toNat = D.dB2.toNat := by
    have : D.s.toNat - D.r.toNat = (D.s - D.r).toNat := by omega
    rw [this]; exact hbridge D.hn (by linarith [D.hr2]) (by linarith [D.hr1]) D.hm0 (by linarith [D.hm1])
      D.hdB2_ge2 (gcd_sub_left D.hcop_rs) D.hB2_cong' D.hB2_up1 (by convert D.hB2_up2 using 2; ring)
      (by convert D.hB2_lo using 2; ring)
  have hT2_eq : maxSlopeNat D.n.toNat (D.s.toNat - D.r.toNat) D.s.toNat (D.m.toNat + 1) = D.dT2.toNat := by
    have h1 : D.s.toNat - D.r.toNat = (D.s - D.r).toNat := by omega
    have h2 : D.m.toNat + 1 = (D.m + 1).toNat := by omega
    rw [h1, h2]; exact hbridge D.hn (by linarith [D.hr2]) (by linarith [D.hr1]) (by linarith [D.hm0]) (by linarith [D.hm1])
      D.hdT2_ge2 (gcd_sub_left D.hcop_rs) D.hT2_cong' D.hT2_up1 (by convert D.hT2_up2 using 2; ring)
      (by convert D.hT2_lo using 2; ring)
  unfold validBBoxNat
  simp only [hL3_eq, hR3_eq, hL4_eq, hR4_eq, hB1_eq, hT1_eq, hB2_eq, hT2_eq]
  have hnot_lt : ¬(D.dL3.toNat < 2) ∧ ¬(D.dR3.toNat < 2) ∧ ¬(D.dL4.toNat < 2) ∧ ¬(D.dR4.toNat < 2) ∧
      ¬(D.dB1.toNat < 2) ∧ ¬(D.dT1.toNat < 2) ∧ ¬(D.dB2.toNat < 2) ∧ ¬(D.dT2.toNat < 2) :=
    ⟨by have := D.hdL3_ge2; omega, by have := D.hdR3_ge2; omega,
     by have := D.hdL4_ge2; omega, by have := D.hdR4_ge2; omega,
     by have := D.hdB1_ge2; omega, by have := D.hdT1_ge2; omega,
     by have := D.hdB2_ge2; omega, by have := D.hdT2_ge2; omega⟩
  simp only [hnot_lt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hdL3N : (D.dL3.toNat : ℤ) = D.dL3 := Int.toNat_of_nonneg (by linarith [D.hdL3_ge2])
  have hdL4N : (D.dL4.toNat : ℤ) = D.dL4 := Int.toNat_of_nonneg (by linarith [D.hdL4_ge2])
  have hdR3N : (D.dR3.toNat : ℤ) = D.dR3 := Int.toNat_of_nonneg (by linarith [D.hdR3_ge2])
  have hdR4N : (D.dR4.toNat : ℤ) = D.dR4 := Int.toNat_of_nonneg (by linarith [D.hdR4_ge2])
  have hdB1N : (D.dB1.toNat : ℤ) = D.dB1 := Int.toNat_of_nonneg (by linarith [D.hdB1_ge2])
  have hdB2N : (D.dB2.toNat : ℤ) = D.dB2 := Int.toNat_of_nonneg (by linarith [D.hdB2_ge2])
  have hdT1N : (D.dT1.toNat : ℤ) = D.dT1 := Int.toNat_of_nonneg (by linarith [D.hdT1_ge2])
  have hdT2N : (D.dT2.toNat : ℤ) = D.dT2 := Int.toNat_of_nonneg (by linarith [D.hdT2_ge2])
  simp only [Nat.cast_add, Nat.cast_mul, hpN, hqN, hkN, hrN, hsN, hmN,
    hdL3N, hdL4N, hdR3N, hdR4N, hdB1N, hdB2N, hdT1N, hdT2N,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_cases h : D.cL ≤ 0
    · left; exact h
    · right; exact D.hBBox_L_pos (by dsimp [cL, β, DL] at *; omega)
  · by_cases h : 0 ≤ D.cL
    · left; exact h
    · right; exact D.hBBox_L_neg (by dsimp [cL, β, DL] at *; omega)
  · by_cases h : D.cR ≤ 0
    · left; exact h
    · right; exact D.hBBox_R_pos (by dsimp [cR, β, DR] at *; omega)
  · by_cases h : 0 ≤ D.cR
    · left; exact h
    · right; exact D.hBBox_R_neg (by dsimp [cR, β, DR] at *; omega)
  · by_cases h : D.cB ≤ 0
    · left; exact h
    · right; exact D.hBBox_B_pos (by dsimp [cB, α, DB] at *; omega)
  · by_cases h : 0 ≤ D.cB
    · left; exact h
    · right; exact D.hBBox_B_neg (by dsimp [cB, α, DB] at *; omega)
  · by_cases h : D.cT ≤ 0
    · left; exact h
    · right; exact D.hBBox_T_pos (by dsimp [cT, α, DT] at *; omega)
  · by_cases h : 0 ≤ D.cT
    · left; exact h
    · right; exact D.hBBox_T_neg (by dsimp [cT, α, DT] at *; omega)

def flipY (D : DiamondSystem) : DiamondSystem where
  n := D.n
  p := D.p
  q := D.q
  k := D.q - 1 - D.k
  r := D.s - D.r
  s := D.s
  m := D.m
  dL3 := D.dL4
  dL4 := D.dL3
  dR3 := D.dR4
  dR4 := D.dR3
  dB1 := D.dT2
  dB2 := D.dT1
  dT1 := D.dB2
  dT2 := D.dB1
  hn := D.hn
  hq := D.hq
  hp1 := D.hp1
  hp2 := D.hp2
  hcop_pq := D.hcop_pq
  hk0 := by linarith [D.hk1]
  hk1 := by linarith [D.hk0]
  hs := D.hs
  hr1 := by linarith [D.hr2]
  hr2 := by linarith [D.hr1]
  hcop_rs := gcd_sub_left D.hcop_rs
  hm0 := D.hm0
  hm1 := D.hm1
  hα1 := D.hα1
  hα2 := D.hα2
  hβ1 := by linarith [D.hβ2]
  hβ2 := by linarith [D.hβ1]
  hdL3_ge2 := D.hdL4_ge2
  hdL4_ge2 := D.hdL3_ge2
  hdR3_ge2 := D.hdR4_ge2
  hdR4_ge2 := D.hdR3_ge2
  hdB1_ge2 := D.hdT2_ge2
  hdB2_ge2 := D.hdT1_ge2
  hdT1_ge2 := D.hdB2_ge2
  hdT2_ge2 := D.hdB1_ge2
  hL3_up1 := by linarith [D.hL4_up2]
  hL3_up2 := by linarith [D.hL4_up1]
  hL3_lo := by rcases D.hL4_lo with h | h; right; linarith; left; linarith
  hR3_up1 := by linarith [D.hR4_up2]
  hR3_up2 := by linarith [D.hR4_up1]
  hR3_lo := by rcases D.hR4_lo with h | h; right; linarith; left; linarith
  hL4_up1 := by linarith [D.hL3_up2]
  hL4_up2 := by linarith [D.hL3_up1]
  hL4_lo := by rcases D.hL3_lo with h | h; right; linarith; left; linarith
  hR4_up1 := by linarith [D.hR3_up2]
  hR4_up2 := by linarith [D.hR3_up1]
  hR4_lo := by rcases D.hR3_lo with h | h; right; linarith; left; linarith
  hB1_up1 := by linarith [D.hT2_up1]
  hB1_up2 := by linarith [D.hT2_up2]
  hB1_lo := by convert D.hT2_lo using 2 ; ring
  hT1_up1 := by linarith [D.hB2_up1]
  hT1_up2 := by linarith [D.hB2_up2]
  hT1_lo := by convert D.hB2_lo using 2 ; ring
  hB2_up1 := by linarith [D.hT1_up1]
  hB2_up2 := by linarith [D.hT1_up2]
  hB2_lo := by convert D.hT1_lo using 2 ; ring
  hT2_up1 := by linarith [D.hB1_up1]
  hT2_up2 := by linarith [D.hB1_up2]
  hT2_lo := by convert D.hB1_lo using 2 ; ring
  hL3_cong := by rcases D.hL4_cong with ⟨a, ha⟩; exact ⟨a - 1, by linarith⟩
  hL4_cong := by rcases D.hL3_cong with ⟨a, ha⟩; exact ⟨a + 1, by linarith⟩
  hR3_cong := by rcases D.hR4_cong with ⟨a, ha⟩; exact ⟨a - 1, by linarith⟩
  hR4_cong := by rcases D.hR3_cong with ⟨a, ha⟩; exact ⟨a + 1, by linarith⟩
  hB1_cong := by rcases D.hT2_cong with ⟨a, ha⟩; exact ⟨D.dT2 - a, by linarith⟩
  hB2_cong := by rcases D.hT1_cong with ⟨a, ha⟩; exact ⟨D.dT1 - a, by linarith⟩
  hT1_cong := by rcases D.hB2_cong with ⟨a, ha⟩; exact ⟨D.dB2 - a, by linarith⟩
  hT2_cong := by rcases D.hB1_cong with ⟨a, ha⟩; exact ⟨D.dB1 - a, by linarith⟩
  hJB_hi := by convert D.hJT_hi using 2; ring
  hJT_hi := by convert D.hJB_hi using 2; ring
  hKL_hi := by have : max (D.s - D.r) (D.s - (D.s - D.r)) = max D.r (D.s - D.r) := by rw [max_comm]; congr 1; ring
               rw [this]; convert D.hKL_hi using 2; ring
  hKR_hi := by have : max (D.s - D.r) (D.s - (D.s - D.r)) = max D.r (D.s - D.r) := by rw [max_comm]; congr 1; ring
               rw [this]; convert D.hKR_hi using 2; ring
  hBBox_L_pos := fun h => by
    have hL := D.hcL_eq; dsimp [DL, β] at hL
    have h2 : D.s * D.dL3 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dL4 + D.dL3) = D.q * (-D.cL) := by linarith
    have heq : (D.s * D.dL3 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dL4 + D.dL3)) / D.q = -D.cL := by
      rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hq])]
    rw [heq] at h ⊢
    have hb := D.hBBox_L_neg (show D.cL < 0 by dsimp [cL, β, DL] at h ⊢; linarith)
    change (-D.cL) * D.DB < D.DL at hb; dsimp [DL, DB] at hb; linarith
  hBBox_L_neg := fun h => by
    have hL := D.hcL_eq; dsimp [DL, β] at hL
    have h2 : D.s * D.dL3 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dL4 + D.dL3) = D.q * (-D.cL) := by linarith
    have heq : (D.s * D.dL3 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dL4 + D.dL3)) / D.q = -D.cL := by
      rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hq])]
    rw [heq] at h ⊢
    have hb := D.hBBox_L_pos (show 0 < D.cL by dsimp [cL, β, DL] at h ⊢; linarith)
    change D.cL * D.DT < D.DL at hb; dsimp [DL, DT] at hb; linarith
  hBBox_R_pos := fun h => by
    have hR := D.hcR_eq; dsimp [DR, β] at hR
    have h2 : D.s * D.dR4 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dR4 + D.dR3) = D.q * (-D.cR) := by linarith
    have heq : (D.s * D.dR4 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dR4 + D.dR3)) / D.q = -D.cR := by
      rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hq])]
    rw [heq] at h ⊢
    have hb := D.hBBox_R_neg (show D.cR < 0 by dsimp [cR, β, DR] at h ⊢; linarith)
    change (-D.cR) * D.DB < D.DR at hb; dsimp [DR, DB] at hb; linarith
  hBBox_R_neg := fun h => by
    have hR := D.hcR_eq; dsimp [DR, β] at hR
    have h2 : D.s * D.dR4 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dR4 + D.dR3) = D.q * (-D.cR) := by linarith
    have heq : (D.s * D.dR4 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dR4 + D.dR3)) / D.q = -D.cR := by
      rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hq])]
    rw [heq] at h ⊢
    have hb := D.hBBox_R_pos (show 0 < D.cR by dsimp [cR, β, DR] at h ⊢; linarith)
    change D.cR * D.DT < D.DR at hb; dsimp [DR, DT] at hb; linarith
  hBBox_B_pos := fun h => by
    have ha : (D.q * D.dT1 - (D.p * D.s - D.m * D.q) * (D.dT2 + D.dT1)) / D.s =
      (D.q * D.dT1 - (D.p * D.s - D.m * D.q) * (D.dT1 + D.dT2)) / D.s := by rw [add_comm D.dT2 D.dT1]
    rw [ha] at h ⊢; rw [add_comm D.dR4 D.dR3, add_comm D.dT2 D.dT1]; exact D.hBBox_T_pos h
  hBBox_B_neg := fun h => by
    have ha : (D.q * D.dT1 - (D.p * D.s - D.m * D.q) * (D.dT2 + D.dT1)) / D.s =
      (D.q * D.dT1 - (D.p * D.s - D.m * D.q) * (D.dT1 + D.dT2)) / D.s := by rw [add_comm D.dT2 D.dT1]
    rw [ha] at h ⊢; rw [add_comm D.dL4 D.dL3, add_comm D.dT2 D.dT1]; exact D.hBBox_T_neg h
  hBBox_T_pos := fun h => by
    have ha : (D.q * D.dB2 - (D.p * D.s - D.m * D.q) * (D.dB2 + D.dB1)) / D.s =
      (D.q * D.dB2 - (D.p * D.s - D.m * D.q) * (D.dB1 + D.dB2)) / D.s := by rw [add_comm D.dB2 D.dB1]
    rw [ha] at h ⊢; rw [add_comm D.dR4 D.dR3, add_comm D.dB2 D.dB1]; exact D.hBBox_B_pos h
  hBBox_T_neg := fun h => by
    have ha : (D.q * D.dB2 - (D.p * D.s - D.m * D.q) * (D.dB2 + D.dB1)) / D.s =
      (D.q * D.dB2 - (D.p * D.s - D.m * D.q) * (D.dB1 + D.dB2)) / D.s := by rw [add_comm D.dB2 D.dB1]
    rw [ha] at h ⊢; rw [add_comm D.dL4 D.dL3, add_comm D.dB2 D.dB1]; exact D.hBBox_B_neg h

def flipX (D : DiamondSystem) : DiamondSystem where
  n := D.n
  p := D.q - D.p
  q := D.q
  k := D.k
  r := D.r
  s := D.s
  m := D.s - 1 - D.m
  dL3 := D.dR4
  dL4 := D.dR3
  dR3 := D.dL4
  dR4 := D.dL3
  dB1 := D.dB2
  dB2 := D.dB1
  dT1 := D.dT2
  dT2 := D.dT1
  hn := D.hn
  hq := D.hq
  hp1 := by linarith [D.hp2]
  hp2 := by linarith [D.hp1]
  hcop_pq := gcd_sub_left D.hcop_pq
  hk0 := D.hk0
  hk1 := D.hk1
  hs := D.hs
  hr1 := D.hr1
  hr2 := D.hr2
  hcop_rs := D.hcop_rs
  hm0 := by linarith [D.hm1]
  hm1 := by linarith [D.hm0]
  hα1 := by linarith [D.hα2]
  hα2 := by linarith [D.hα1]
  hβ1 := D.hβ1
  hβ2 := D.hβ2
  hdL3_ge2 := D.hdR4_ge2
  hdL4_ge2 := D.hdR3_ge2
  hdR3_ge2 := D.hdL4_ge2
  hdR4_ge2 := D.hdL3_ge2
  hdB1_ge2 := D.hdB2_ge2
  hdB2_ge2 := D.hdB1_ge2
  hdT1_ge2 := D.hdT2_ge2
  hdT2_ge2 := D.hdT1_ge2
  hL3_up1 := by linarith [D.hR4_up1]
  hL3_up2 := by linarith [D.hR4_up2]
  hL3_lo := by convert D.hR4_lo using 2 ; ring
  hR3_up1 := by linarith [D.hL4_up1]
  hR3_up2 := by linarith [D.hL4_up2]
  hR3_lo := by convert D.hL4_lo using 2 ; ring
  hL4_up1 := by linarith [D.hR3_up1]
  hL4_up2 := by linarith [D.hR3_up2]
  hL4_lo := by convert D.hR3_lo using 2 ; ring
  hR4_up1 := by linarith [D.hL3_up1]
  hR4_up2 := by linarith [D.hL3_up2]
  hR4_lo := by convert D.hL3_lo using 2 ; ring
  hB1_up1 := by linarith [D.hB2_up2]
  hB1_up2 := by linarith [D.hB2_up1]
  hB1_lo := by rcases D.hB2_lo with h | h; right; linarith; left; linarith
  hT1_up1 := by linarith [D.hT2_up2]
  hT1_up2 := by linarith [D.hT2_up1]
  hT1_lo := by rcases D.hT2_lo with h | h; right; linarith; left; linarith
  hB2_up1 := by linarith [D.hB1_up2]
  hB2_up2 := by linarith [D.hB1_up1]
  hB2_lo := by rcases D.hB1_lo with h | h; right; linarith; left; linarith
  hT2_up1 := by linarith [D.hT1_up2]
  hT2_up2 := by linarith [D.hT1_up1]
  hT2_lo := by rcases D.hT1_lo with h | h; right; linarith; left; linarith
  hL3_cong := by rcases D.hR4_cong with ⟨a, ha⟩; exact ⟨D.dR4 - a, by linarith⟩
  hL4_cong := by rcases D.hR3_cong with ⟨a, ha⟩; exact ⟨D.dR3 - a, by linarith⟩
  hR3_cong := by rcases D.hL4_cong with ⟨a, ha⟩; exact ⟨D.dL4 - a, by linarith⟩
  hR4_cong := by rcases D.hL3_cong with ⟨a, ha⟩; exact ⟨D.dL3 - a, by linarith⟩
  hB1_cong := by rcases D.hB2_cong with ⟨a, ha⟩; exact ⟨a - 1, by linarith⟩
  hB2_cong := by rcases D.hB1_cong with ⟨a, ha⟩; exact ⟨a + 1, by linarith⟩
  hT1_cong := by rcases D.hT2_cong with ⟨a, ha⟩; exact ⟨a - 1, by linarith⟩
  hT2_cong := by rcases D.hT1_cong with ⟨a, ha⟩; exact ⟨a + 1, by linarith⟩
  hJB_hi := by have : max (D.q - D.p) (D.q - (D.q - D.p)) = max D.p (D.q - D.p) := by rw [max_comm]; congr 1; ring
               rw [this]; convert D.hJB_hi using 2; ring
  hJT_hi := by have : max (D.q - D.p) (D.q - (D.q - D.p)) = max D.p (D.q - D.p) := by rw [max_comm]; congr 1; ring
               rw [this]; convert D.hJT_hi using 2; ring
  hKL_hi := by convert D.hKR_hi using 2; ring
  hKR_hi := by convert D.hKL_hi using 2; ring
  hBBox_L_pos := fun h => by
    have ha : (D.s * D.dR3 - (D.r * D.q - D.k * D.s) * (D.dR4 + D.dR3)) / D.q =
      (D.s * D.dR3 - (D.r * D.q - D.k * D.s) * (D.dR3 + D.dR4)) / D.q := by rw [add_comm D.dR4 D.dR3]
    rw [ha] at h ⊢; rw [add_comm D.dT2 D.dT1, add_comm D.dR4 D.dR3]; exact D.hBBox_R_pos h
  hBBox_L_neg := fun h => by
    have ha : (D.s * D.dR3 - (D.r * D.q - D.k * D.s) * (D.dR4 + D.dR3)) / D.q =
      (D.s * D.dR3 - (D.r * D.q - D.k * D.s) * (D.dR3 + D.dR4)) / D.q := by rw [add_comm D.dR4 D.dR3]
    rw [ha] at h ⊢; rw [add_comm D.dB2 D.dB1, add_comm D.dR4 D.dR3]; exact D.hBBox_R_neg h
  hBBox_R_pos := fun h => by
    have ha : (D.s * D.dL4 - (D.r * D.q - D.k * D.s) * (D.dL4 + D.dL3)) / D.q =
      (D.s * D.dL4 - (D.r * D.q - D.k * D.s) * (D.dL3 + D.dL4)) / D.q := by rw [add_comm D.dL4 D.dL3]
    rw [ha] at h ⊢; rw [add_comm D.dT2 D.dT1, add_comm D.dL4 D.dL3]; exact D.hBBox_L_pos h
  hBBox_R_neg := fun h => by
    have ha : (D.s * D.dL4 - (D.r * D.q - D.k * D.s) * (D.dL4 + D.dL3)) / D.q =
      (D.s * D.dL4 - (D.r * D.q - D.k * D.s) * (D.dL3 + D.dL4)) / D.q := by rw [add_comm D.dL4 D.dL3]
    rw [ha] at h ⊢; rw [add_comm D.dB2 D.dB1, add_comm D.dL4 D.dL3]; exact D.hBBox_L_neg h
  hBBox_B_pos := fun h => by
    have hB := D.hcB_eq; dsimp [DB, α] at hB
    have h2 : D.q * D.dB1 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dB2 + D.dB1) = D.s * (-D.cB) := by linarith
    have heq : (D.q * D.dB1 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dB2 + D.dB1)) / D.s = -D.cB := by
      rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hs])]
    rw [heq] at h ⊢
    have hb := D.hBBox_B_neg (show D.cB < 0 by dsimp [cB, α, DB] at h ⊢; linarith)
    change (-D.cB) * D.DL < D.DB at hb; dsimp [DB, DL] at hb; linarith
  hBBox_B_neg := fun h => by
    have hB := D.hcB_eq; dsimp [DB, α] at hB
    have h2 : D.q * D.dB1 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dB2 + D.dB1) = D.s * (-D.cB) := by linarith
    have heq : (D.q * D.dB1 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dB2 + D.dB1)) / D.s = -D.cB := by
      rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hs])]
    rw [heq] at h ⊢
    have hb := D.hBBox_B_pos (show 0 < D.cB by dsimp [cB, α, DB] at h ⊢; linarith)
    change D.cB * D.DR < D.DB at hb; dsimp [DB, DR] at hb; linarith
  hBBox_T_pos := fun h => by
    have hT := D.hcT_eq; dsimp [DT, α] at hT
    have h2 : D.q * D.dT2 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dT2 + D.dT1) = D.s * (-D.cT) := by linarith
    have heq : (D.q * D.dT2 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dT2 + D.dT1)) / D.s = -D.cT := by
      rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hs])]
    rw [heq] at h ⊢
    have hb := D.hBBox_T_neg (show D.cT < 0 by dsimp [cT, α, DT] at h ⊢; linarith)
    change (-D.cT) * D.DL < D.DT at hb; dsimp [DT, DL] at hb; linarith
  hBBox_T_neg := fun h => by
    have hT := D.hcT_eq; dsimp [DT, α] at hT
    have h2 : D.q * D.dT2 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dT2 + D.dT1) = D.s * (-D.cT) := by linarith
    have heq : (D.q * D.dT2 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dT2 + D.dT1)) / D.s = -D.cT := by
      rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hs])]
    rw [heq] at h ⊢
    have hb := D.hBBox_T_pos (show 0 < D.cT by dsimp [cT, α, DT] at h ⊢; linarith)
    change D.cT * D.DR < D.DT at hb; dsimp [DT, DR] at hb; linarith

def swapXY (D : DiamondSystem) : DiamondSystem where
  n := D.n
  p := D.r
  q := D.s
  k := D.m
  r := D.p
  s := D.q
  m := D.k
  dL3 := D.dB1
  dL4 := D.dB2
  dR3 := D.dT1
  dR4 := D.dT2
  dB1 := D.dL3
  dB2 := D.dL4
  dT1 := D.dR3
  dT2 := D.dR4
  hn := D.hn
  hq := D.hs
  hp1 := D.hr1
  hp2 := D.hr2
  hcop_pq := D.hcop_rs
  hk0 := D.hm0
  hk1 := D.hm1
  hs := D.hq
  hr1 := D.hp1
  hr2 := D.hp2
  hcop_rs := D.hcop_pq
  hm0 := D.hk0
  hm1 := D.hk1
  hα1 := D.hβ1; hα2 := D.hβ2; hβ1 := D.hα1; hβ2 := D.hα2
  hdL3_ge2 := D.hdB1_ge2
  hdL4_ge2 := D.hdB2_ge2
  hdR3_ge2 := D.hdT1_ge2
  hdR4_ge2 := D.hdT2_ge2
  hdB1_ge2 := D.hdL3_ge2
  hdB2_ge2 := D.hdL4_ge2
  hdT1_ge2 := D.hdR3_ge2
  hdT2_ge2 := D.hdR4_ge2
  hL3_up1 := D.hB1_up1
  hL3_up2 := D.hB1_up2
  hL3_lo := D.hB1_lo
  hR3_up1 := D.hT1_up1
  hR3_up2 := D.hT1_up2
  hR3_lo := D.hT1_lo
  hL4_up1 := D.hB2_up1
  hL4_up2 := D.hB2_up2
  hL4_lo := D.hB2_lo
  hR4_up1 := D.hT2_up1
  hR4_up2 := D.hT2_up2
  hR4_lo := D.hT2_lo
  hB1_up1 := D.hL3_up1
  hB1_up2 := D.hL3_up2
  hB1_lo := D.hL3_lo
  hT1_up1 := D.hR3_up1
  hT1_up2 := D.hR3_up2
  hT1_lo := D.hR3_lo
  hB2_up1 := D.hL4_up1
  hB2_up2 := D.hL4_up2
  hB2_lo := D.hL4_lo
  hT2_up1 := D.hR4_up1
  hT2_up2 := D.hR4_up2
  hT2_lo := D.hR4_lo
  hL3_cong := D.hB1_cong
  hL4_cong := D.hB2_cong
  hR3_cong := D.hT1_cong
  hR4_cong := D.hT2_cong
  hB1_cong := D.hL3_cong
  hB2_cong := D.hL4_cong
  hT1_cong := D.hR3_cong
  hT2_cong := D.hR4_cong
  hJB_hi := D.hKL_hi
  hJT_hi := D.hKR_hi
  hKL_hi := D.hJB_hi
  hKR_hi := D.hJT_hi
  hBBox_L_pos := D.hBBox_B_pos
  hBBox_L_neg := D.hBBox_B_neg
  hBBox_R_pos := D.hBBox_T_pos
  hBBox_R_neg := D.hBBox_T_neg
  hBBox_B_pos := D.hBBox_L_pos
  hBBox_B_neg := D.hBBox_L_neg
  hBBox_T_pos := D.hBBox_R_pos
  hBBox_T_neg := D.hBBox_R_neg

lemma flipY_c (D : DiamondSystem) :
    D.flipY.cL = -D.cL ∧ D.flipY.cR = -D.cR ∧ D.flipY.cB = D.cT ∧ D.flipY.cT = D.cB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := D.hcL_eq; dsimp [DL, β] at h1
    have h2 : D.s * D.dL3 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dL4 + D.dL3) = D.q * (-D.cL) := by linarith
    change (D.s * D.dL3 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dL4 + D.dL3)) / D.q = -D.cL
    rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hq])]
  · have h1 := D.hcR_eq; dsimp [DR, β] at h1
    have h2 : D.s * D.dR4 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dR4 + D.dR3) = D.q * (-D.cR) := by linarith
    change (D.s * D.dR4 - ((D.s - D.r) * D.q - (D.q - 1 - D.k) * D.s) * (D.dR4 + D.dR3)) / D.q = -D.cR
    rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hq])]
  · dsimp [flipY, cB, cT, α, DB, DT]; rw [add_comm]
  · dsimp [flipY, cB, cT, α, DB, DT]; rw [add_comm]

lemma flipX_c (D : DiamondSystem) :
    D.flipX.cL = D.cR ∧ D.flipX.cR = D.cL ∧ D.flipX.cB = -D.cB ∧ D.flipX.cT = -D.cT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [flipX, cL, cR, β, DL, DR]; rw [add_comm]
  · dsimp [flipX, cL, cR, β, DL, DR]; rw [add_comm]
  · have h1 := D.hcB_eq; dsimp [DB, α] at h1
    have h2 : D.q * D.dB1 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dB2 + D.dB1) = D.s * (-D.cB) := by linarith
    change (D.q * D.dB1 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dB2 + D.dB1)) / D.s = -D.cB
    rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hs])]
  · have h1 := D.hcT_eq; dsimp [DT, α] at h1
    have h2 : D.q * D.dT2 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dT2 + D.dT1) = D.s * (-D.cT) := by linarith
    change (D.q * D.dT2 - ((D.q - D.p) * D.s - (D.s - 1 - D.m) * D.q) * (D.dT2 + D.dT1)) / D.s = -D.cT
    rw [h2, Int.mul_ediv_cancel_left _ (by linarith [D.hs])]

lemma flipY_dom (D : DiamondSystem) (h : D.r0 * D.q < D.p0 * D.s) :
    D.flipY.r0 * D.flipY.q < D.flipY.p0 * D.flipY.s := by
  dsimp [flipY, r0, p0] at h ⊢
  rw [show D.s - (D.s - D.r) = D.r by ring, min_comm (D.s - D.r) D.r]
  exact h

lemma flipX_dom (D : DiamondSystem) (h : D.r0 * D.q < D.p0 * D.s) :
    D.flipX.r0 * D.flipX.q < D.flipX.p0 * D.flipX.s := by
  dsimp [flipX, r0, p0] at h ⊢
  rw [show D.q - (D.q - D.p) = D.p by ring, min_comm (D.q - D.p) D.p]
  exact h

lemma cT_zero_extract (D : DiamondSystem) (hcT : D.cT = 0) :
    Int.gcd D.q D.s = 1 ∧ Int.gcd D.α D.q = 1 ∧ Int.gcd D.β D.s = 1 ∧
    ∃ t_T u : ℤ,
      1 ≤ t_T ∧ 1 ≤ u ∧
      D.DT = t_T * D.q ∧
      D.dT1 = D.α * t_T ∧
      D.dT2 = (D.q - D.α) * t_T ∧
      D.β * t_T + 1 = u * D.s ∧
      D.s ∣ D.DL - D.cL * D.DT ∧
      D.s ∣ D.DR - D.cR * D.DT := by
  have heq : D.q * D.dT1 = D.α * D.DT := by
    have := D.hcT_eq; rw [hcT] at this; linarith
  have hqs : Int.gcd D.q D.s = 1 :=
    gcd_qs_eq_one_of_cT_zero D.p D.q D.r D.s D.m D.dT1 D.DT D.hq_pos D.hs_pos D.hcop_pq
      D.hT1_cong D.hDT_cong heq
  have hαq : Int.gcd D.α D.q = 1 := cop_alpha_q D.hcop_pq hqs
  have hβs : Int.gcd D.β D.s = 1 := cop_alpha_q D.hcop_rs (by rwa [Int.gcd_comm])
  have hqdvd : D.q ∣ D.DT := dvd_of_cop_mul_dvd hαq ⟨D.dT1, by linarith⟩
  rcases hqdvd with ⟨t_T, ht_T⟩
  have hDT_eq : D.DT = t_T * D.q := by linarith
  have htT_pos : 1 ≤ t_T := by nlinarith [D.hDT_pos, D.hq]
  have hdT1_eq : D.dT1 = D.α * t_T := by
    have : D.q * D.dT1 = D.q * (D.α * t_T) := by rw [hDT_eq] at heq; linarith
    exact mul_left_cancel₀ (by linarith [D.hq]) this
  have hdT2_eq : D.dT2 = (D.q - D.α) * t_T := by dsimp [DT] at hDT_eq; linarith
  have hbez_dvd : D.s ∣ D.β * t_T + 1 := by
    rcases D.hDT_cong with ⟨a, ha⟩
    refine ⟨a - D.k * t_T, ?_⟩
    have h1 : D.β * t_T + 1 = (D.r * D.DT + 1) - D.s * (D.k * t_T) := by
      rw [hDT_eq]; dsimp [β]; ring
    rw [h1, ha]; ring
  rcases hbez_dvd with ⟨u, hu⟩
  have hbez : D.β * t_T + 1 = u * D.s := by linarith
  have hu_pos : 1 ≤ u := by
    have h1 : 1 ≤ D.β := D.hβ1
    nlinarith [D.hs]
  have hL_div : D.s ∣ D.DL - D.cL * D.DT := by
    refine ⟨u * D.DL - t_T * D.dL4, ?_⟩
    have : D.q * (D.DL - D.cL * D.DT) = D.q * (D.s * (u * D.DL - t_T * D.dL4)) := by
      calc D.q * (D.DL - D.cL * D.DT)
          = D.q * D.DL - (D.q * D.cL) * (t_T * D.q) := by rw [hDT_eq]; ring
        _ = D.q * D.DL - (D.s * D.dL4 - D.β * D.DL) * (t_T * D.q) := by rw [D.hcL_eq]
        _ = D.q * D.DL * (D.β * t_T + 1) - D.q * D.s * t_T * D.dL4 := by ring
        _ = D.q * D.DL * (u * D.s) - D.q * D.s * t_T * D.dL4 := by rw [hbez]
        _ = D.q * (D.s * (u * D.DL - t_T * D.dL4)) := by ring
    exact mul_left_cancel₀ (by linarith [D.hq]) this
  have hR_div : D.s ∣ D.DR - D.cR * D.DT := by
    refine ⟨u * D.DR - t_T * D.dR3, ?_⟩
    have : D.q * (D.DR - D.cR * D.DT) = D.q * (D.s * (u * D.DR - t_T * D.dR3)) := by
      calc D.q * (D.DR - D.cR * D.DT)
          = D.q * D.DR - (D.q * D.cR) * (t_T * D.q) := by rw [hDT_eq]; ring
        _ = D.q * D.DR - (D.s * D.dR3 - D.β * D.DR) * (t_T * D.q) := by rw [D.hcR_eq]
        _ = D.q * D.DR * (D.β * t_T + 1) - D.q * D.s * t_T * D.dR3 := by ring
        _ = D.q * D.DR * (u * D.s) - D.q * D.s * t_T * D.dR3 := by rw [hbez]
        _ = D.q * (D.s * (u * D.DR - t_T * D.dR3)) := by ring
    exact mul_left_cancel₀ (by linarith [D.hq]) this
  exact ⟨hqs, hαq, hβs, t_T, u, htT_pos, hu_pos, hDT_eq, hdT1_eq, hdT2_eq, hbez, hL_div, hR_div⟩

lemma cB_zero_extract' (D : DiamondSystem) (hcB : D.cB = 0) :
    Int.gcd D.q D.s = 1 ∧ Int.gcd D.α D.q = 1 ∧ Int.gcd D.β D.s = 1 ∧
    ∃ t_B v : ℤ,
      1 ≤ t_B ∧ 0 ≤ v ∧
      D.DB = t_B * D.q ∧
      D.dB2 = D.α * t_B ∧
      D.dB1 = (D.q - D.α) * t_B ∧
      D.β * t_B - 1 = v * D.s ∧
      D.s ∣ D.DL + D.cL * D.DB ∧
      D.s ∣ D.DR + D.cR * D.DB := by
  have heq : D.q * D.dB2 = D.α * D.DB := by
    have := D.hcB_eq; rw [hcB] at this; linarith
  have hqs : Int.gcd D.q D.s = 1 :=
    gcd_qs_eq_one_of_cB_zero D.p D.q D.r D.s D.m D.dB2 D.DB D.hq_pos D.hs_pos D.hcop_pq
      D.hB2_cong D.hDB_cong heq
  have hαq : Int.gcd D.α D.q = 1 := cop_alpha_q D.hcop_pq hqs
  have hβs : Int.gcd D.β D.s = 1 := cop_alpha_q D.hcop_rs (by rwa [Int.gcd_comm])
  have hqdvd : D.q ∣ D.DB := dvd_of_cop_mul_dvd hαq ⟨D.dB2, by linarith⟩
  rcases hqdvd with ⟨t_B, ht_B⟩
  have hDB_eq : D.DB = t_B * D.q := by linarith
  have htB_pos : 1 ≤ t_B := by nlinarith [D.hDB_pos, D.hq]
  have hdB2_eq : D.dB2 = D.α * t_B := by
    have : D.q * D.dB2 = D.q * (D.α * t_B) := by rw [hDB_eq] at heq; linarith
    exact mul_left_cancel₀ (by linarith [D.hq]) this
  have hdB1_eq : D.dB1 = (D.q - D.α) * t_B := by dsimp [DB] at hDB_eq; linarith
  have hbez_dvd : D.s ∣ D.β * t_B - 1 := by
    rcases D.hDB_cong with ⟨a, ha⟩
    refine ⟨a - D.k * t_B, ?_⟩
    have h1 : D.β * t_B - 1 = (D.r * D.DB - 1) - D.s * (D.k * t_B) := by
      rw [hDB_eq]; dsimp [β]; ring
    rw [h1, ha]; ring
  rcases hbez_dvd with ⟨v, hv⟩
  have hbez : D.β * t_B - 1 = v * D.s := by linarith
  have hv_nn : 0 ≤ v := by
    have h1 : 1 ≤ D.β := D.hβ1
    nlinarith [D.hs]
  have hL_div : D.s ∣ D.DL + D.cL * D.DB := by
    refine ⟨t_B * D.dL4 - v * D.DL, ?_⟩
    have : D.q * (D.DL + D.cL * D.DB) = D.q * (D.s * (t_B * D.dL4 - v * D.DL)) := by
      calc D.q * (D.DL + D.cL * D.DB)
          = D.q * D.DL + (D.q * D.cL) * (t_B * D.q) := by rw [hDB_eq]; ring
        _ = D.q * D.DL + (D.s * D.dL4 - D.β * D.DL) * (t_B * D.q) := by rw [D.hcL_eq]
        _ = D.q * D.s * t_B * D.dL4 - D.q * D.DL * (D.β * t_B - 1) := by ring
        _ = D.q * D.s * t_B * D.dL4 - D.q * D.DL * (v * D.s) := by rw [hbez]
        _ = D.q * (D.s * (t_B * D.dL4 - v * D.DL)) := by ring
    exact mul_left_cancel₀ (by linarith [D.hq]) this
  have hR_div : D.s ∣ D.DR + D.cR * D.DB := by
    refine ⟨t_B * D.dR3 - v * D.DR, ?_⟩
    have : D.q * (D.DR + D.cR * D.DB) = D.q * (D.s * (t_B * D.dR3 - v * D.DR)) := by
      calc D.q * (D.DR + D.cR * D.DB)
          = D.q * D.DR + (D.q * D.cR) * (t_B * D.q) := by rw [hDB_eq]; ring
        _ = D.q * D.DR + (D.s * D.dR3 - D.β * D.DR) * (t_B * D.q) := by rw [D.hcR_eq]
        _ = D.q * D.s * t_B * D.dR3 - D.q * D.DR * (D.β * t_B - 1) := by ring
        _ = D.q * D.s * t_B * D.dR3 - D.q * D.DR * (v * D.s) := by rw [hbez]
        _ = D.q * (D.s * (t_B * D.dR3 - v * D.DR)) := by ring
    exact mul_left_cancel₀ (by linarith [D.hq]) this
  exact ⟨hqs, hαq, hβs, t_B, v, htB_pos, hv_nn, hDB_eq, hdB2_eq, hdB1_eq, hbez, hL_div, hR_div⟩

lemma cR_zero_extract (D : DiamondSystem) (hcR : D.cR = 0) :
    Int.gcd D.s D.q = 1 ∧ Int.gcd D.β D.s = 1 ∧ Int.gcd D.α D.q = 1 ∧
    ∃ u_R z : ℤ,
      1 ≤ u_R ∧ 1 ≤ z ∧
      D.DR = u_R * D.s ∧
      D.dR3 = D.β * u_R ∧
      D.dR4 = (D.s - D.β) * u_R ∧
      D.α * u_R + 1 = z * D.q ∧
      D.q ∣ D.DB - D.cB * D.DR ∧
      D.q ∣ D.DT - D.cT * D.DR :=
  D.swapXY.cT_zero_extract hcR

lemma cL_zero_extract (D : DiamondSystem) (hcL : D.cL = 0) :
    Int.gcd D.s D.q = 1 ∧ Int.gcd D.β D.s = 1 ∧ Int.gcd D.α D.q = 1 ∧
    ∃ u_L w : ℤ,
      1 ≤ u_L ∧ 0 ≤ w ∧
      D.DL = u_L * D.s ∧
      D.dL4 = D.β * u_L ∧
      D.dL3 = (D.s - D.β) * u_L ∧
      D.α * u_L - 1 = w * D.q ∧
      D.q ∣ D.DB + D.cB * D.DL ∧
      D.q ∣ D.DT + D.cT * D.DL :=
  D.swapXY.cB_zero_extract' hcL

lemma case_I_struct (D : DiamondSystem) (hcB : D.cB = 0) (hcT : D.cT = 0) :
    ∃ K t_B t_T u v : ℤ,
      1 ≤ K ∧ D.q = 2 * K + 1 ∧
      ((D.α = K ∧ D.q - D.α = K + 1) ∨ (D.α = K + 1 ∧ D.q - D.α = K)) ∧
      1 ≤ t_B ∧ 1 ≤ t_T ∧ t_B + t_T = D.s ∧
      D.DB = t_B * D.q ∧ D.DT = t_T * D.q ∧
      D.dB2 = D.α * t_B ∧ D.dB1 = (D.q - D.α) * t_B ∧
      D.dT1 = D.α * t_T ∧ D.dT2 = (D.q - D.α) * t_T ∧
      D.β * t_T + 1 = u * D.s ∧ D.β * t_B - 1 = v * D.s ∧
      1 ≤ u ∧ 0 ≤ v ∧
      Int.gcd D.q D.s = 1 ∧ Int.gcd D.α D.q = 1 ∧ Int.gcd D.β D.s = 1 ∧
      D.s ∣ D.DL - D.cL * D.DT ∧ D.s ∣ D.DR - D.cR * D.DT ∧
      D.s ∣ D.DL + D.cL * D.DB ∧ D.s ∣ D.DR + D.cR * D.DB := by
  rcases D.cT_zero_extract hcT with ⟨hqs, hαq, hβs, t_T, u, htT1, hu1, hDT, hdT1, hdT2, hbezT, hL_dT, hR_dT⟩
  rcases D.cB_zero_extract' hcB with ⟨_, _, _, t_B, v, htB1, hv0, hDB, hdB2, hdB1, hbezB, hL_dB, hR_dB⟩
  rcases D.hK_extract with ⟨KL, KR, hKL, hKR, hKL1, hKR1, hd1, hd2, _, _, _, _, hcsum, hKsum⟩
  have hsum_zero : (D.q - D.α) * KL = D.α * KR := by rw [hcB, hcT] at hcsum; linarith
  have hqKL : D.q * KL = D.α * (KL + KR) := by linarith
  have ht_sum_mul : (t_B + t_T) * D.q = (KL + KR) * D.s := by linarith
  have hsdvd : D.s ∣ t_B + t_T := dvd_of_cop_mul_dvd hqs ⟨KL + KR, by linarith⟩
  rcases hsdvd with ⟨w, hw⟩
  have hw1 : 1 ≤ w := by nlinarith [htB1, htT1, D.hs]
  have hKL_KR_eq : KL + KR = w * D.q := by
    have : D.s * (KL + KR) = D.s * (w * D.q) := by rw [hw] at ht_sum_mul; linarith
    exact mul_left_cancel₀ (by linarith [D.hs]) this
  have hKL_eq : KL = w * D.α := by
    have : D.q * KL = D.q * (w * D.α) := by rw [hKL_KR_eq] at hqKL; linarith
    exact mul_left_cancel₀ (by linarith [D.hq]) this
  have hKR_eq : KR = w * (D.q - D.α) := by linarith
  have hne : 2 * D.α - D.q ≠ 0 := by
    intro h0
    have h2 : D.q = 2 * D.α := by omega
    rcases Int.isCoprime_iff_gcd_eq_one.mpr hαq with ⟨x, y, hxy⟩
    have : D.α ∣ 1 := ⟨x + 2 * y, by rw [h2] at hxy; linear_combination hxy.symm⟩
    have := Int.le_of_dvd (by norm_num) this
    linarith [D.hq, D.hα1]
  have hw_eq1 : w = 1 := by
    have hdiff : -1 ≤ w * (2 * D.α - D.q) ∧ w * (2 * D.α - D.q) ≤ 1 := by
      rw [hKL_eq, hKR_eq] at hd1 hd2; constructor <;> linarith
    have habs : 1 ≤ w * (2 * D.α - D.q) ∨ w * (2 * D.α - D.q) ≤ -1 := by rcases lt_or_gt_of_ne hne with h | h; right; nlinarith only [h, hw1]; left; nlinarith only [h, hw1]
    by_contra hne1; have hw2 : 2 ≤ w := by omega
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [h, hw2, hdiff.1, hdiff.2]
  rw [hw_eq1] at hKL_eq hKR_eq hw
  have hα_diff : 2 * D.α - D.q = 1 ∨ 2 * D.α - D.q = -1 := by
    have h1 := hd1; have h2 := hd2; rw [hKL_eq, hKR_eq] at h1 h2; omega
  rcases hα_diff with hpos | hneg
  · refine ⟨D.q - D.α, t_B, t_T, u, v, by omega, by omega, Or.inr ⟨by omega, by omega⟩,
      htB1, htT1, by linarith, hDB, hDT, hdB2, hdB1, hdT1, hdT2, hbezT, hbezB, hu1, hv0,
      hqs, hαq, hβs, hL_dT, hR_dT, hL_dB, hR_dB⟩
  · refine ⟨D.α, t_B, t_T, u, v, by omega, by omega, Or.inl ⟨by omega, by omega⟩,
      htB1, htT1, by linarith, hDB, hDT, hdB2, hdB1, hdT1, hdT2, hbezT, hbezB, hu1, hv0,
      hqs, hαq, hβs, hL_dT, hR_dT, hL_dB, hR_dB⟩

private lemma case_I_tT2_kill (D : DiamondSystem)
    (hqs : Int.gcd D.q D.s = 1)
    (hs_odd : D.s % 2 = 1)
    (K : ℤ) (hK1 : 1 ≤ K) (hqK : D.q = 2 * K + 1)
    (hαK : (D.α = K ∧ D.q - D.α = K + 1) ∨ (D.α = K + 1 ∧ D.q - D.α = K))
    (t_B : ℤ) (htB : t_B = D.s - 2)
    (hdB2 : D.dB2 = D.α * t_B) (hdB1 : D.dB1 = (D.q - D.α) * t_B)
    (hdT1 : D.dT1 = D.α * 2) (hdT2 : D.dT2 = (D.q - D.α) * 2)
    (hJ_lb_3 : D.s = 3 → 3 * D.MV ≤ 2 * D.n + 1)
    (hJ_case_53 : D.s = 5 → D.q = 3 → ∃ JB JT : ℤ,
      D.dR3 + D.dL4 = JB * D.q ∧ D.dL3 + D.dR4 = JT * D.q ∧
      JB = 3 ∧ JT = 4) : False := by
  have hBmax : D.MH * ((K + 1) * (D.s - 2)) ≤ D.s * (D.n + 1) := by
    rw [htB] at hdB1 hdB2
    rcases hαK with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [h2] at hdB1; rw [← hdB1]; exact D.hB1_up
    · rw [h1] at hdB2; rw [← hdB2]; exact D.hB2_up
  have hTmin : D.s * (D.n + 1) ≤ D.MH * (2 * K + D.s) := by
    rcases hαK with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [h1] at hdT1; have := D.hT1_lb; rw [hdT1] at this; linarith
    · rw [h2] at hdT2; have := D.hT2_lb; rw [hdT2] at this; linarith
  have hKs : K * (D.s - 4) ≤ 2 := by
    have : (K + 1) * (D.s - 2) ≤ 2 * K + D.s := by nlinarith [D.hMH_pos]
    linarith
  have hs_le5 : D.s ≤ 5 := by
    by_contra h; push Not at h
    have h1 : 3 ≤ D.s - 4 := by omega
    have := mul_le_mul hK1 h1 (by omega) (by omega); linarith
  have hs_eq : D.s = 3 ∨ D.s = 5 := by have := D.hs; omega
  rcases hs_eq with hs3 | hs5
  · have hMH2 : D.MH = 2 := by dsimp [MH]; have := D.hr1; have := D.hr2; omega
    have hTmin' : 3 * (D.n + 1) ≤ 2 * (2 * K + 3) := by rw [hs3, hMH2] at hTmin; exact hTmin
    have hMV_lb : D.q ≤ 2 * D.MV - 1 := by have := D.hp0_pos; have := D.hMV_p0; dsimp [MV, p0] at *; omega
    have h3MV := hJ_lb_3 hs3
    have hMV2 : 2 ≤ D.MV := by have := D.hq; omega
    have h1 : 2 * (2 * K + 3) = 2 * D.q + 4 := by linarith
    have h2 : 3 * D.q ≤ 6 * D.MV - 3 := by linarith
    have h3 : 6 * D.MV ≤ 4 * D.n + 2 := by linarith
    linarith
  · have hK_eq1 : K = 1 := by
      have : K ≤ 2 := by rw [hs5] at hKs; linarith
      rcases (show K = 1 ∨ K = 2 by omega) with h | h
      · exact h
      · exfalso; have hq5 : D.q = 5 := by omega
        rw [hq5, hs5] at hqs; norm_num at hqs
    have hq3 : D.q = 3 := by omega
    have hMV2 : D.MV = 2 := by dsimp [MV]; have := D.hp1; have := D.hp2; omega
    rcases hJ_case_53 hs5 hq3 with ⟨JB, JT, hJB_eq, hJT_eq, hJB3, hJT4⟩
    have hn_ge4 : 4 ≤ D.n := by
      have h1 : D.q * (D.MV * JT) ≤ D.q * (2 * D.n + 1) := by
        calc D.q * (D.MV * JT) = D.MV * (JT * D.q) := by ring
          _ = D.MV * (D.dL3 + D.dR4) := by rw [← hJT_eq]
          _ ≤ D.q * (2 * D.n + 1) := D.hJT_hi
      have h2 : D.MV * JT ≤ 2 * D.n + 1 := by nlinarith only [h1, D.hq]
      rw [hMV2, hJT4] at h2; omega
    have hn_le4 : D.n ≤ 4 := by
      have hMH4 : D.MH ≤ 4 := by dsimp [MH]; have := D.hr1; have := D.hr2; omega
      rw [hs5, hK_eq1] at hTmin; nlinarith only [hTmin, hMH4]
    have hn4 : D.n = 4 := by omega
    have hdL4_5 : 5 ≤ D.dL4 := by have := D.hL4_lb; rw [hMV2, hq3, hn4] at this; omega
    have hdR3_5 : 5 ≤ D.dR3 := by have := D.hR3_lb; rw [hMV2, hq3, hn4] at this; omega
    rw [hJB3, hq3] at hJB_eq
    omega

set_option maxHeartbeats 1600000 in
theorem case_I_impossible (D : DiamondSystem) (hcB : D.cB = 0) (hcT : D.cT = 0) : False := by
  rcases D.case_I_struct hcB hcT with
    ⟨K, t_B, t_T, u, v, hK1, hqK, hαK, htB1, htT1, ht_sum, hDB, hDT, hdB2, hdB1, hdT1, hdT2,
     hbezT, hbezB, hu1, hv0, hqs, hαq, hβs, hL_dT, hR_dT, hL_dB, hR_dB⟩
  rcases D.hJ_extract with
    ⟨JB, JT, hJB_eq, hJT_eq, hJB1, hJT1, hd1, hd2, hJB_u, hJT_u, _, _, hcsum, hJsum⟩
  by_cases hLR0 : D.cL = 0 ∧ D.cR = 0
  · -- Case I.1: cL = cR = 0 ⇒ K*(s-4) ≤ 2 and J*(q-4) ≤ 2 ⇒ {q, s} = {3, 5}
    rcases hLR0 with ⟨hcL, hcR⟩
    rcases D.swapXY.case_I_struct hcL hcR with
      ⟨J, u_L, u_R, w, z, hJ1, hsJ, hβJ, huL1, huR1, hu_sum, _, _,
       hdL4, hdL3, hdR3, hdR4, hbezR, hbezL, _, _, _, _, _, _, _, _, _⟩
    change D.s = 2 * J + 1 at hsJ
    change (D.β = J ∧ D.s - D.β = J + 1) ∨ (D.β = J + 1 ∧ D.s - D.β = J) at hβJ
    have ht_pair : (t_T = 2 ∧ t_B = D.s - 2) ∨ (t_B = 2 ∧ t_T = D.s - 2) := by
      rcases hβJ with ⟨hβ1, _⟩ | ⟨hβ1, _⟩
      · left
        have hdvd : D.s ∣ t_T - 2 := dvd_of_cop_mul_dvd hβs ⟨u - 1, by rw [hβ1] at hbezT ⊢; linarith [hbezT, hsJ]⟩
        rcases hdvd with ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith only [hk, htT1, htB1, ht_sum, D.hs]
        rw [hk0, mul_zero] at hk; exact ⟨by omega, by omega⟩
      · right
        have hdvd : D.s ∣ t_B - 2 := dvd_of_cop_mul_dvd hβs ⟨v - 1, by rw [hβ1] at hbezB ⊢; linarith [hbezB, hsJ]⟩
        rcases hdvd with ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith only [hk, htT1, htB1, ht_sum, D.hs]
        rw [hk0, mul_zero] at hk; exact ⟨by omega, by omega⟩
    have hu_sum' : u_L + u_R = D.q := hu_sum
    have hu_pair : (u_R = 2 ∧ u_L = D.q - 2) ∨ (u_L = 2 ∧ u_R = D.q - 2) := by
      rcases hαK with ⟨hα1, _⟩ | ⟨hα1, _⟩
      · left
        have hdvd : D.q ∣ u_R - 2 := dvd_of_cop_mul_dvd hαq ⟨w - 1, by change D.α * u_R + 1 = w * D.q at hbezR; rw [hα1] at hbezR ⊢; linarith [hbezR, hqK]⟩
        rcases hdvd with ⟨k, hk⟩
        have hlt : u_R - 2 < D.q := by omega
        have hgt : -D.q < u_R - 2 := by omega
        have hk0 : k = 0 := by nlinarith only [hk, hlt, hgt, D.hq]
        rw [hk0, mul_zero] at hk; exact ⟨by omega, by omega⟩
      · right
        have hdvd : D.q ∣ u_L - 2 := dvd_of_cop_mul_dvd hαq ⟨z - 1, by change D.α * u_L - 1 = z * D.q at hbezL; rw [hα1] at hbezL ⊢; linarith [hbezL, hqK]⟩
        rcases hdvd with ⟨k, hk⟩
        have hlt : u_L - 2 < D.q := by omega
        have hgt : -D.q < u_L - 2 := by omega
        have hk0 : k = 0 := by nlinarith only [hk, hlt, hgt, D.hq]
        rw [hk0, mul_zero] at hk; exact ⟨by omega, by omega⟩
    have hKs : K * (D.s - 4) ≤ 2 := by
      rcases ht_pair with ⟨htT2, htB2⟩ | ⟨htB2, htT2⟩
      · have hBmax : D.MH * ((K + 1) * (D.s - 2)) ≤ D.s * (D.n + 1) := by
          rw [htB2] at hdB1 hdB2
          rcases hαK with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [h2] at hdB1; rw [← hdB1]; exact D.hB1_up
          · rw [h1] at hdB2; rw [← hdB2]; exact D.hB2_up
        have hTmin : D.s * (D.n + 1) ≤ D.MH * (2 * K + D.s) := by
          rw [htT2] at hdT1 hdT2
          rcases hαK with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [h1] at hdT1; have := D.hT1_lb; rw [hdT1] at this; linarith
          · rw [h2] at hdT2; have := D.hT2_lb; rw [hdT2] at this; linarith
        have : (K + 1) * (D.s - 2) ≤ 2 * K + D.s := by nlinarith [D.hMH_pos]
        linarith
      · have hTmax : D.MH * ((K + 1) * (D.s - 2)) ≤ D.s * (D.n + 1) := by
          rw [htT2] at hdT1 hdT2
          rcases hαK with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [h2] at hdT2; rw [← hdT2]; exact D.hT2_up
          · rw [h1] at hdT1; rw [← hdT1]; exact D.hT1_up
        have hBmin : D.s * (D.n + 1) ≤ D.MH * (2 * K + D.s) := by
          rw [htB2] at hdB1 hdB2
          rcases hαK with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [h1] at hdB2; have := D.hB2_lb; rw [hdB2] at this; linarith
          · rw [h2] at hdB1; have := D.hB1_lb; rw [hdB1] at this; linarith
        have : (K + 1) * (D.s - 2) ≤ 2 * K + D.s := by nlinarith [D.hMH_pos]
        linarith
    change D.dL4 = D.β * u_L at hdL4
    change D.dL3 = (D.s - D.β) * u_L at hdL3
    change D.dR3 = D.β * u_R at hdR3
    change D.dR4 = (D.s - D.β) * u_R at hdR4
    have hJq : J * (D.q - 4) ≤ 2 := by
      rcases hu_pair with ⟨huR2, huL2⟩ | ⟨huL2, huR2⟩
      · have hLmax : D.MV * ((J + 1) * (D.q - 2)) ≤ D.q * (D.n + 1) := by
          rw [huL2] at hdL3 hdL4
          rcases hβJ with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [h2] at hdL3; rw [← hdL3]; exact D.hL3_up
          · rw [h1] at hdL4; rw [← hdL4]; exact D.hL4_up
        have hRmin : D.q * (D.n + 1) ≤ D.MV * (2 * J + D.q) := by
          rw [huR2] at hdR3 hdR4
          rcases hβJ with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [h1] at hdR3; have := D.hR3_lb; rw [hdR3] at this; linarith
          · rw [h2] at hdR4; have := D.hR4_lb; rw [hdR4] at this; linarith
        have hMVp := D.hMV_pos
        have : (J + 1) * (D.q - 2) ≤ 2 * J + D.q := by nlinarith only [hLmax, hRmin, hMVp]
        linarith
      · have hRmax : D.MV * ((J + 1) * (D.q - 2)) ≤ D.q * (D.n + 1) := by
          rw [huR2] at hdR3 hdR4
          rcases hβJ with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [h2] at hdR4; rw [← hdR4]; exact D.hR4_up
          · rw [h1] at hdR3; rw [← hdR3]; exact D.hR3_up
        have hLmin : D.q * (D.n + 1) ≤ D.MV * (2 * J + D.q) := by
          rw [huL2] at hdL3 hdL4
          rcases hβJ with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [h1] at hdL4; have := D.hL4_lb; rw [hdL4] at this; linarith
          · rw [h2] at hdL3; have := D.hL3_lb; rw [hdL3] at this; linarith
        have hMVp := D.hMV_pos
        have : (J + 1) * (D.q - 2) ≤ 2 * J + D.q := by nlinarith only [hRmax, hLmin, hMVp]
        linarith
    have hq_le5 : D.q ≤ 5 := by
      by_contra h; push Not at h
      have h1 : 3 ≤ D.q - 4 := by omega
      have := mul_le_mul hJ1 h1 (by omega) (by omega); linarith
    have hs_le5 : D.s ≤ 5 := by
      by_contra h; push Not at h
      have h1 : 3 ≤ D.s - 4 := by omega
      have := mul_le_mul hK1 h1 (by omega) (by omega); linarith
    have hqs35 : (D.q = 3 ∧ D.s = 5) ∨ (D.q = 5 ∧ D.s = 3) := by
      have hq35 : D.q = 3 ∨ D.q = 5 := by omega
      have hs35 : D.s = 3 ∨ D.s = 5 := by omega
      rcases hq35 with hq | hq <;> rcases hs35 with hs | hs
      · exfalso; rw [hq, hs] at hqs; norm_num at hqs
      · exact Or.inl ⟨hq, hs⟩
      · exact Or.inr ⟨hq, hs⟩
      · exfalso; rw [hq, hs] at hqs; norm_num at hqs
    rcases hqs35 with ⟨hq3, hs5⟩ | ⟨hq5, hs3⟩
    · have hMV2 : D.MV = 2 := by dsimp [MV]; have := D.hp1; have := D.hp2; rw [hq3] at *; omega
      have hMH3 : 3 ≤ D.MH := by dsimp [MH]; have := D.hr1; have := D.hr2; rw [hs5] at *; omega
      have hn_le2 : D.n ≤ 2 := by
        have hmin2 : ∃ d, (d = D.dL3 ∨ d = D.dL4 ∨ d = D.dR3 ∨ d = D.dR4) ∧ d = 2 := by
          rcases hu_pair with ⟨_, huL2⟩ | ⟨_, huR2⟩
          · have huL1 : u_L = 1 := by omega
            rw [huL1] at hdL3 hdL4
            rcases hβJ with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨D.dL4, Or.inr (Or.inl rfl), by omega⟩
            · exact ⟨D.dL3, Or.inl rfl, by omega⟩
          · have huR1 : u_R = 1 := by omega
            rw [huR1] at hdR3 hdR4
            rcases hβJ with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨D.dR3, Or.inr (Or.inr (Or.inl rfl)), by omega⟩
            · exact ⟨D.dR4, Or.inr (Or.inr (Or.inr rfl)), by omega⟩
        rcases hmin2 with ⟨d, hd, hd2⟩
        rcases hd with rfl | rfl | rfl | rfl
        · have := D.hL3_lb; rw [hMV2, hq3, hd2] at this; omega
        · have := D.hL4_lb; rw [hMV2, hq3, hd2] at this; omega
        · have := D.hR3_lb; rw [hMV2, hq3, hd2] at this; omega
        · have := D.hR4_lb; rw [hMV2, hq3, hd2] at this; omega
      have hn_ge3 : 3 ≤ D.n := by
        have hmax6 : ∃ d, (d = D.dB1 ∨ d = D.dB2 ∨ d = D.dT1 ∨ d = D.dT2) ∧ d = 6 := by
          rcases ht_pair with ⟨_, htB2⟩ | ⟨_, htT2⟩
          · have htB3 : t_B = 3 := by omega
            rw [htB3] at hdB1 hdB2
            rcases hαK with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact ⟨D.dB1, Or.inl rfl, by omega⟩
            · exact ⟨D.dB2, Or.inr (Or.inl rfl), by omega⟩
          · have htT3 : t_T = 3 := by omega
            rw [htT3] at hdT1 hdT2
            rcases hαK with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact ⟨D.dT2, Or.inr (Or.inr (Or.inr rfl)), by omega⟩
            · exact ⟨D.dT1, Or.inr (Or.inr (Or.inl rfl)), by omega⟩
        rcases hmax6 with ⟨d, hd, hd6⟩
        rcases hd with rfl | rfl | rfl | rfl
        · have := D.hB1_up; rw [hs5, hd6] at this; nlinarith only [this, hMH3]
        · have := D.hB2_up; rw [hs5, hd6] at this; nlinarith only [this, hMH3]
        · have := D.hT1_up; rw [hs5, hd6] at this; nlinarith only [this, hMH3]
        · have := D.hT2_up; rw [hs5, hd6] at this; nlinarith only [this, hMH3]
      omega
    · have hMH2 : D.MH = 2 := by dsimp [MH]; have := D.hr1; have := D.hr2; rw [hs3] at *; omega
      have hMV3 : 3 ≤ D.MV := by dsimp [MV]; have := D.hp1; have := D.hp2; rw [hq5] at *; omega
      have hn_le2 : D.n ≤ 2 := by
        have hmin2 : ∃ d, (d = D.dB1 ∨ d = D.dB2 ∨ d = D.dT1 ∨ d = D.dT2) ∧ d = 2 := by
          rcases ht_pair with ⟨_, htB2⟩ | ⟨_, htT2⟩
          · have htB1' : t_B = 1 := by omega
            rw [htB1'] at hdB1 hdB2
            rcases hαK with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨D.dB2, Or.inr (Or.inl rfl), by omega⟩
            · exact ⟨D.dB1, Or.inl rfl, by omega⟩
          · have htT1' : t_T = 1 := by linarith only [htT2, hs3]
            rw [htT1'] at hdT1 hdT2
            have hK2 : K = 2 := by linarith only [hqK, hq5]
            rcases hαK with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨D.dT1, Or.inr (Or.inr (Or.inl rfl)), by linarith only [hdT1, h1, hK2]⟩
            · exact ⟨D.dT2, Or.inr (Or.inr (Or.inr rfl)), by linarith only [hdT2, h2, hK2]⟩
        rcases hmin2 with ⟨d, hd, hd2⟩
        rcases hd with rfl | rfl | rfl | rfl
        · have := D.hB1_lb; rw [hMH2, hs3, hd2] at this; linarith
        · have := D.hB2_lb; rw [hMH2, hs3, hd2] at this; linarith
        · have := D.hT1_lb; rw [hMH2, hs3, hd2] at this; linarith
        · have := D.hT2_lb; rw [hMH2, hs3, hd2] at this; linarith
      have hn_ge3 : 3 ≤ D.n := by
        have hmax6 : ∃ d, (d = D.dL3 ∨ d = D.dL4 ∨ d = D.dR3 ∨ d = D.dR4) ∧ d = 6 := by
          rcases hu_pair with ⟨_, huL2⟩ | ⟨_, huR2⟩
          · have huL3 : u_L = 3 := by linarith [huL2, hq5]
            rw [huL3] at hdL3 hdL4
            have hJ1' : J = 1 := by linarith [hsJ, hs3]
            rcases hβJ with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact ⟨D.dL3, Or.inl rfl, by linarith [hdL3, h2, hJ1']⟩
            · exact ⟨D.dL4, Or.inr (Or.inl rfl), by linarith [hdL4, h1, hJ1']⟩
          · have huR3 : u_R = 3 := by linarith [huR2, hq5]
            rw [huR3] at hdR3 hdR4
            have hJ1' : J = 1 := by linarith [hsJ, hs3]
            rcases hβJ with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact ⟨D.dR4, Or.inr (Or.inr (Or.inr rfl)), by linarith [hdR4, h2, hJ1']⟩
            · exact ⟨D.dR3, Or.inr (Or.inr (Or.inl rfl)), by linarith [hdR3, h1, hJ1']⟩
        rcases hmax6 with ⟨d, hd, hd6⟩
        rcases hd with rfl | rfl | rfl | rfl
        · have := D.hL3_up; rw [hq5, hd6] at this; linarith [this, hMV3]
        · have := D.hL4_up; rw [hq5, hd6] at this; linarith [this, hMV3]
        · have := D.hR3_up; rw [hq5, hd6] at this; linarith [this, hMV3]
        · have := D.hR4_up; rw [hq5, hd6] at this; linarith [this, hMV3]
      linarith [hn_le2, hn_ge3]
  · have hsigns : (0 ≤ D.cL ∧ 0 ≤ D.cR) ∨ (D.cL ≤ 0 ∧ D.cR ≤ 0) ∨
        (1 ≤ D.cL ∧ D.cR ≤ -1) ∨ (D.cL ≤ -1 ∧ 1 ≤ D.cR) := by omega
    rcases hsigns with ⟨hL0, hR0⟩ | ⟨hL0, hR0⟩ | ⟨hL1, hR1⟩ | ⟨hL1, hR1⟩
    · -- Case I.2: cL ≥ 0, cR ≥ 0, cL + cR ≥ 1
      have hM1 : 1 ≤ D.cL + D.cR := by omega
      have hsum_lt : (D.cL + D.cR) * D.DT < D.DL + D.DR := by
        have h1 : D.cL * D.DT ≤ D.DL := by
          by_cases h : D.cL = 0
          · rw [h]; linarith [D.hDL_pos]
          · linarith [D.hBL_pos (by omega)]
        have h2 : D.cR * D.DT ≤ D.DR := by
          by_cases h : D.cR = 0
          · rw [h]; linarith [D.hDR_pos]
          · linarith [D.hBR_pos (by omega)]
        by_cases h : 0 < D.cL
        · linarith [D.hBL_pos h]
        · linarith [D.hBR_pos (by omega)]
      have hM_lt : ((D.s - D.β) * JB - D.β * JT) * t_T < JB + JT := by
        rw [← hcsum]; nlinarith [D.hq]
      rcases master_lemma_7_0 D.s D.β t_T u JB JT D.hs D.hβ1 D.hβ2 hβs htT1 hu1 hbezT hJB1 hJT1
        ⟨hd1, hd2⟩ (by rwa [← hcsum]) hM_lt with ⟨hJT_eq', htT2, hs_eq⟩
      rw [htT2] at ht_sum hDT hdT1 hdT2
      refine case_I_tT2_kill D hqs (by omega) K hK1 hqK hαK t_B (by linarith) hdB2 hdB1 hdT1 hdT2 ?_ ?_
      · intro hs3
        have hβ1' : D.β = 1 := by omega
        have hJ_ge2 : 2 ≤ JB := by rw [hs3, hβ1', hJT_eq'] at hcsum; linarith
        nlinarith [D.hMV_pos]
      · intro hs5 hq3
        have hβ2' : D.β = 2 := by omega
        have hJ_ge3 : 3 ≤ JB := by rw [hs5, hβ2', hJT_eq'] at hcsum; linarith
        have hMV2 : D.MV = 2 := by dsimp [MV]; have := D.hp1; have := D.hp2; rw [hq3] at *; omega
        have hK1' : K = 1 := by omega
        have hn_le4 : D.n ≤ 4 := by
          have hMH4 : D.MH ≤ 4 := by dsimp [MH]; have := D.hr1; have := D.hr2; rw [hs5] at *; omega
          have hTmin : D.s * (D.n + 1) ≤ D.MH * (2 * K + D.s) := by
            rcases hαK with ⟨h1, _⟩ | ⟨_, h2⟩
            · rw [h1] at hdT1; have := D.hT1_lb; rw [hdT1] at this; linarith
            · rw [h2] at hdT2; have := D.hT2_lb; rw [hdT2] at this; linarith
          rw [hs5, hK1'] at hTmin; nlinarith
        have hJT_le4 : JT ≤ 4 := by nlinarith
        exact ⟨JB, JT, hJB_eq, hJT_eq, by omega, by omega⟩
    · -- Case I.2 dual via flipY
      have hc := D.flipY_c
      have hcB' : D.flipY.cB = 0 := by linarith
      have hcT' : D.flipY.cT = 0 := by linarith
      have hM1 : 1 ≤ D.flipY.cL + D.flipY.cR := by omega
      rcases D.flipY.case_I_struct hcB' hcT' with
        ⟨K', t_B', t_T', u', _, hK1', hqK', hαK', _, htT1', ht_sum', _, hDT',
         hdB2', hdB1', hdT1', hdT2', hbezT', _, hu1', _, hqs', _, hβs', _, _, _, _⟩
      rcases D.flipY.hJ_extract with
        ⟨JB', JT', hJB_eq', hJT_eq', hJB1', hJT1', hd1', hd2', _, hJT_u', _, _, hcsum', hJsum'⟩
      have hsum_lt : (D.flipY.cL + D.flipY.cR) * D.flipY.DT < D.flipY.DL + D.flipY.DR := by
        have h1 : D.flipY.cL * D.flipY.DT ≤ D.flipY.DL := by
          by_cases h : D.flipY.cL = 0
          · rw [h]; linarith [D.flipY.hDL_pos]
          · linarith [D.flipY.hBL_pos (by omega)]
        have h2 : D.flipY.cR * D.flipY.DT ≤ D.flipY.DR := by
          by_cases h : D.flipY.cR = 0
          · rw [h]; linarith [D.flipY.hDR_pos]
          · linarith [D.flipY.hBR_pos (by omega)]
        by_cases h : 0 < D.flipY.cL
        · linarith [D.flipY.hBL_pos h]
        · linarith [D.flipY.hBR_pos (by omega)]
      have hM_lt : ((D.flipY.s - D.flipY.β) * JB' - D.flipY.β * JT') * t_T' < JB' + JT' := by
        rw [← hcsum']
        have h1 : (D.flipY.cL + D.flipY.cR) * t_T' * D.flipY.q < (JB' + JT') * D.flipY.q := by
          rw [mul_assoc, ← hDT', ← hJsum']; exact hsum_lt
        nlinarith only [h1, D.flipY.hq]
      rcases master_lemma_7_0 D.flipY.s D.flipY.β t_T' u' JB' JT' D.flipY.hs D.flipY.hβ1 D.flipY.hβ2
        hβs' htT1' hu1' hbezT' hJB1' hJT1' ⟨hd1', hd2'⟩ (by rwa [← hcsum']) hM_lt with
        ⟨hJT_eq'', htT2', hs_eq'⟩
      rw [htT2'] at ht_sum' hDT' hdT1' hdT2'
      refine case_I_tT2_kill D.flipY hqs' (by omega) K' hK1' hqK' hαK' t_B' (by linarith only [ht_sum', htT2'])
        hdB2' hdB1' hdT1' hdT2' ?_ ?_
      · intro hs3
        have hβ1' : D.flipY.β = 1 := by omega
        have hJ_ge2 : 2 ≤ JB' := by rw [hs3, hβ1', hJT_eq''] at hcsum'; linarith only [hM1, hcsum']
        nlinarith only [hJT_u', hJ_ge2, hJT_eq'', D.flipY.hMV_pos]
      · intro hs5 hq3
        have hβ2' : D.flipY.β = 2 := by omega
        have hJ_ge3 : 3 ≤ JB' := by rw [hs5, hβ2', hJT_eq''] at hcsum'; linarith only [hM1, hcsum']
        have hMV2 : D.flipY.MV = 2 := by dsimp [MV]; have := D.flipY.hp1; have := D.flipY.hp2; rw [hq3] at *; omega
        have hK1'' : K' = 1 := by omega
        have hn_le4 : D.flipY.n ≤ 4 := by
          have hMH4 : D.flipY.MH ≤ 4 := by dsimp [MH]; have := D.flipY.hr1; have := D.flipY.hr2; rw [hs5] at *; omega
          have hTmin : D.flipY.s * (D.flipY.n + 1) ≤ D.flipY.MH * (2 * K' + D.flipY.s) := by
            rcases hαK' with ⟨h1, _⟩ | ⟨_, h2⟩
            · rw [h1] at hdT1'; have := D.flipY.hT1_lb; rw [hdT1'] at this; linarith only [this]
            · rw [h2] at hdT2'; have := D.flipY.hT2_lb; rw [hdT2'] at this; linarith only [this]
          rw [hs5, hK1''] at hTmin; nlinarith only [hTmin, hMH4]
        have hJT_le4 : JT' ≤ 4 := by nlinarith only [hJT_u', hn_le4, hMV2]
        exact ⟨JB', JT', hJB_eq', hJT_eq', by omega, by omega⟩
    · -- Case I.3: cL ≥ 1, cR ≤ -1
      have hDLR_d := D.hDLR_diff
      exact case_I3_impossible D.q D.s D.β D.dL3 D.dL4 D.dR3 D.dR4 D.DL D.DR D.DB D.DT D.cL D.cR t_B t_T
        D.hq D.hs hqs D.hβ1 D.hβ2 hβs rfl rfl D.hdL_diff D.hdR_diff
        ⟨by linarith, by linarith⟩ hDB hDT ⟨htB1, htT1⟩ ht_sum hL1 hR1 D.hcL_eq D.hcR_eq
        hL_dT (by linarith [D.hBL_pos (by omega)])
        hR_dB (by linarith [D.hBR_neg (by omega)])
        ⟨JB + JT, by linarith⟩
    · -- Case I.3 dual via flipX
      have hc := D.flipX_c
      rcases D.flipX.case_I_struct (by linarith) (by linarith) with
        ⟨_, t_B', t_T', _, _, _, _, _, htB1', htT1', ht_sum', hDB', hDT', _, _, _, _, _, _, _, _,
         hqs', _, hβs', hL_dT', _, _, hR_dB'⟩
      rcases D.flipX.hJ_extract with ⟨JB', JT', _, _, _, _, _, _, _, _, _, _, _, hJsum'⟩
      have hDLR_d := D.flipX.hDLR_diff
      exact case_I3_impossible D.flipX.q D.flipX.s D.flipX.β
        D.flipX.dL3 D.flipX.dL4 D.flipX.dR3 D.flipX.dR4 D.flipX.DL D.flipX.DR D.flipX.DB D.flipX.DT
        D.flipX.cL D.flipX.cR t_B' t_T'
        D.flipX.hq D.flipX.hs hqs' D.flipX.hβ1 D.flipX.hβ2 hβs' rfl rfl
        D.flipX.hdL_diff D.flipX.hdR_diff ⟨by linarith, by linarith⟩ hDB' hDT' ⟨htB1', htT1'⟩ ht_sum'
        (by linarith) (by linarith) D.flipX.hcL_eq D.flipX.hcR_eq
        hL_dT' (by linarith [D.flipX.hBL_pos (by linarith)])
        hR_dB' (by linarith [D.flipX.hBR_neg (by linarith)])
        ⟨JB' + JT', by linarith⟩

set_option maxHeartbeats 800000 in
private lemma apply_cert_cT0 (D : DiamondSystem)
    (hdom : D.r0 * D.q < D.p0 * D.s)
    (_hqs : Int.gcd D.q D.s = 1)
    (hs_odd : D.s = 2 * D.β + 1)
    (hdT1 : D.dT1 = 2 * D.α) (hdT2 : D.dT2 = 2 * (D.q - D.α))
    (hhyper : (D.s - 6) * (D.q - 4) < 27)
    (hs_le19 : D.s ≤ 19)
    (hq_bd : D.q ≤ (if D.s = 3 then 33 else if D.s = 5 then 54 else 30))
    (hn_bd : D.n ≤ (if D.s = 3 then 25 else if D.s = 5 then 41 else 48)) : False := by
  have hs3 : 3 ≤ D.s := D.hs
  have hq3 : 3 ≤ D.q := D.hq
  have hp1 : 1 ≤ D.p := D.hp1
  have hp2 : D.p ≤ D.q - 1 := D.hp2
  have hr1 : 1 ≤ D.r := D.hr1
  have hr2 : D.r ≤ D.s - 1 := D.hr2
  have hm0 : 0 ≤ D.m := D.hm0
  have hm1 : D.m ≤ D.s - 1 := D.hm1
  have hk0 : 0 ≤ D.k := D.hk0
  have hk1 : D.k ≤ D.q - 1 := D.hk1
  have hα1 : 1 ≤ D.α := D.hα1
  have hα2 : D.α ≤ D.q - 1 := D.hα2
  have hβ1 : 1 ≤ D.β := D.hβ1
  have hβ2 : D.β ≤ D.s - 1 := D.hβ2
  have hn1 : 1 ≤ D.n := D.hn
  have hMV1 : 1 ≤ D.MV := D.hMV_pos
  have hMH1 : 1 ≤ D.MH := D.hMH_pos
  have hst : (D.s.toNat : ℤ) = D.s := Int.toNat_of_nonneg (by omega)
  have hqt : (D.q.toNat : ℤ) = D.q := Int.toNat_of_nonneg (by omega)
  have hpt : (D.p.toNat : ℤ) = D.p := Int.toNat_of_nonneg (by omega)
  have hrt : (D.r.toNat : ℤ) = D.r := Int.toNat_of_nonneg (by omega)
  have hmt : (D.m.toNat : ℤ) = D.m := Int.toNat_of_nonneg (by omega)
  have hkt : (D.k.toNat : ℤ) = D.k := Int.toNat_of_nonneg (by omega)
  have hαt : (D.α.toNat : ℤ) = D.α := Int.toNat_of_nonneg (by omega)
  have hβt : (D.β.toNat : ℤ) = D.β := Int.toNat_of_nonneg (by omega)
  have hnt : (D.n.toNat : ℤ) = D.n := Int.toNat_of_nonneg (by omega)
  have hMHt : (D.MH.toNat : ℤ) = D.MH := Int.toNat_of_nonneg (by omega)
  have h1 := allRange_spec cert_cT0 (x := D.s.toNat) (by omega) (by omega)
  have hs_mod : (D.s.toNat % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  simp only [hs_mod, Bool.false_eq_true, ↓reduceIte] at h1
  have hq_bdN : D.q.toNat ≤ (if D.s.toNat == 3 then 33 else if D.s.toNat == 5 then 54 else 30) := by
    by_cases h3 : D.s = 3
    · simp only [h3, ↓reduceIte] at hq_bd; have : D.s.toNat = 3 := by omega
      rw [this]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · by_cases h5 : D.s = 5
      · simp only [h5, ↓reduceIte] at hq_bd; have : D.s.toNat = 5 := by omega
        rw [this]; simp only [show ((5 : Nat) == 3) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [h3, h5, ↓reduceIte] at hq_bd
        have h3' : (D.s.toNat == 3) = false := by rw [beq_eq_false_iff_ne]; omega
        have h5' : (D.s.toNat == 5) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [h3', h5', Bool.false_eq_true, ↓reduceIte]; omega
  have h2 := allRange_spec h1 (x := D.q.toNat) (by omega) hq_bdN
  have hgcd_ok : Nat.gcd D.q.toNat D.s.toNat = 1 := by
    change Int.gcd (D.q.toNat : ℤ) (D.s.toNat : ℤ) = 1; rw [hqt, hst]; exact _hqs
  have hnot_ge : ¬(27 ≤ ((D.s.toNat : ℤ) - 6) * ((D.q.toNat : ℤ) - 4)) := by
    rw [hst, hqt]; omega
  simp only [hgcd_ok, bne_self_eq_false, Bool.false_or, decide_eq_true_eq, hnot_ge, ↓reduceIte] at h2
  have h3 := allRange_spec h2 (x := D.p.toNat) (by omega) (by omega)
  have hgcd_pq : Nat.gcd D.p.toNat D.q.toNat = 1 := by
    change Int.gcd (D.p.toNat : ℤ) (D.q.toNat : ℤ) = 1; rw [hpt, hqt]; exact D.hcop_pq
  have hdiv_ps : D.p.toNat * D.s.toNat = D.q.toNat * D.m.toNat + D.α.toNat := by
    zify; rw [hpt, hst, hqt, hmt, hαt]; dsimp [α]; ring
  have hm_eq : (D.p.toNat * D.s.toNat) / D.q.toNat = D.m.toNat := by
    rw [hdiv_ps, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hα_eq : D.p.toNat * D.s.toNat - D.m.toNat * D.q.toNat = D.α.toNat := by
    have : D.p.toNat * D.s.toNat = D.m.toNat * D.q.toNat + D.α.toNat := by linarith
    omega
  have hα_ok : (D.α.toNat == 0 || decide (D.α.toNat ≥ D.q.toNat)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  simp only [hgcd_pq, bne_self_eq_false, hm_eq, hα_eq, hα_ok, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := allRange_spec h3 (x := D.r.toNat) (by omega) (by omega)
  have hgcd_rs : Nat.gcd D.r.toNat D.s.toNat = 1 := by
    change Int.gcd (D.r.toNat : ℤ) (D.s.toNat : ℤ) = 1; rw [hrt, hst]; exact D.hcop_rs
  have hdomN : ¬(min D.r.toNat (D.s.toNat - D.r.toNat) * D.q.toNat ≥
      min D.p.toNat (D.q.toNat - D.p.toNat) * D.s.toNat) := by
    intro hge
    have : min D.r (D.s - D.r) * D.q ≥ min D.p (D.q - D.p) * D.s := by
      zify [show D.r.toNat ≤ D.s.toNat by omega, show D.p.toNat ≤ D.q.toNat by omega] at hge
      rw [hrt, hst, hqt, hpt] at hge; exact hge
    dsimp [r0, p0] at hdom; linarith
  have hβ_eqN : (D.s.toNat - 1) / 2 = D.β.toNat := by omega
  have hrq_eq : D.r.toNat * D.q.toNat = D.k.toNat * D.s.toNat + D.β.toNat := by
    have hZ : (D.r.toNat : ℤ) * D.q.toNat = D.k.toNat * D.s.toNat + D.β.toNat := by
      rw [hrt, hqt, hkt, hβt, hst]; dsimp [β]; ring
    exact_mod_cast hZ
  have hrq_ge : ¬(D.r.toNat * D.q.toNat < D.β.toNat) := by omega
  have hmod_ok : (D.r.toNat * D.q.toNat - D.β.toNat) % D.s.toNat = 0 := by
    have : D.r.toNat * D.q.toNat - D.β.toNat = D.k.toNat * D.s.toNat := by omega
    rw [this, Nat.mul_mod_left]
  have hk_eqN : (D.r.toNat * D.q.toNat - D.β.toNat) / D.s.toNat = D.k.toNat := by
    have : D.r.toNat * D.q.toNat - D.β.toNat = D.s.toNat * D.k.toNat := by
      have h1 : D.r.toNat * D.q.toNat - D.β.toNat = D.k.toNat * D.s.toNat := by omega
      rw [h1, Nat.mul_comm]
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hk_lt : ¬(D.k.toNat ≥ D.q.toNat) := by omega
  simp only [hgcd_rs, bne_self_eq_false, hβ_eqN, decide_false, hdomN, hrq_ge, hmod_ok,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, hk_eqN, hk_lt] at h4
  have hMH_eq : D.s.toNat - min D.r.toNat (D.s.toNat - D.r.toNat) = D.MH.toNat := by
    zify [show D.r.toNat ≤ D.s.toNat by omega, show min D.r.toNat (D.s.toNat - D.r.toNat) ≤ D.s.toNat by omega]
    rw [hrt, hst, hMHt]; dsimp [MH]; omega
  have hn_lo : max ((D.MH.toNat * max (2 * D.α.toNat) (2 * (D.q.toNat - D.α.toNat)) + D.s.toNat - 1) / D.s.toNat - 1) 1 ≤ D.n.toNat := by
    have hmax_up : D.MH * max (2 * D.α) (2 * (D.q - D.α)) ≤ D.s * (D.n + 1) := by
      rcases max_choice (2 * D.α) (2 * (D.q - D.α)) with h | h <;> rw [h]
      · rw [← hdT1]; exact D.hT1_up
      · rw [← hdT2]; exact D.hT2_up
    have h1' : D.MH.toNat * max (2 * D.α.toNat) (2 * (D.q.toNat - D.α.toNat)) ≤ D.s.toNat * (D.n.toNat + 1) := by
      zify [show D.α.toNat ≤ D.q.toNat by omega]; rw [hMHt, hαt, hqt, hst, hnt]; exact hmax_up
    have hdiv_lt : (D.MH.toNat * max (2 * D.α.toNat) (2 * (D.q.toNat - D.α.toNat)) + D.s.toNat - 1) / D.s.toNat < D.n.toNat + 2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
        have hmul : (D.n.toNat + 2) * D.s.toNat = D.s.toNat * (D.n.toNat + 1) + D.s.toNat := by ring
        omega)
    omega
  have hn_bdN : D.n.toNat ≤ (if D.s.toNat == 3 then 25 else if D.s.toNat == 5 then 41 else 48) := by
    by_cases h3 : D.s = 3
    · simp only [h3, ↓reduceIte] at hn_bd; have : D.s.toNat = 3 := by omega
      rw [this]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · by_cases h5 : D.s = 5
      · simp only [h5, ↓reduceIte] at hn_bd; have : D.s.toNat = 5 := by omega
        rw [this]; simp only [show ((5 : Nat) == 3) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [h3, h5, ↓reduceIte] at hn_bd
        have h3' : (D.s.toNat == 3) = false := by rw [beq_eq_false_iff_ne]; omega
        have h5' : (D.s.toNat == 5) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [h3', h5', Bool.false_eq_true, ↓reduceIte]; omega
  have hn_hi : D.n.toNat ≤ min ((D.MH.toNat * (min (2 * D.α.toNat) (2 * (D.q.toNat - D.α.toNat)) + D.s.toNat)) / D.s.toNat - 1)
      (if D.s.toNat == 3 then 25 else if D.s.toNat == 5 then 41 else 48) := by
    have hmin_lb : D.s * (D.n + 1) ≤ D.MH * (min (2 * D.α) (2 * (D.q - D.α)) + D.s) := by
      rcases min_choice (2 * D.α) (2 * (D.q - D.α)) with h | h <;> rw [h]
      · rw [← hdT1]; exact D.hT1_lb
      · rw [← hdT2]; exact D.hT2_lb
    have h1' : D.s.toNat * (D.n.toNat + 1) ≤ D.MH.toNat * (min (2 * D.α.toNat) (2 * (D.q.toNat - D.α.toNat)) + D.s.toNat) := by
      zify [show D.α.toNat ≤ D.q.toNat by omega]; rw [hMHt, hαt, hqt, hst, hnt]; exact hmin_lb
    have hdiv_ge : D.n.toNat + 1 ≤ (D.MH.toNat * (min (2 * D.α.toNat) (2 * (D.q.toNat - D.α.toNat)) + D.s.toNat)) / D.s.toNat :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [h1'])
    exact le_min (by omega) hn_bdN
  rw [hMH_eq] at h4
  have h5 := allRange_spec h4 (x := D.n.toNat) hn_lo hn_hi
  rw [D.validBBoxNat_of_diamond] at h5
  simp at h5

set_option maxHeartbeats 800000 in
private lemma apply_cert_cR0 (D : DiamondSystem)
    (hdom : D.r0 * D.q < D.p0 * D.s)
    (_hqs : Int.gcd D.q D.s = 1)
    (hq_odd : D.q = 2 * D.α + 1)
    (hdR3 : D.dR3 = 2 * D.β) (hdR4 : D.dR4 = 2 * (D.s - D.β))
    (hhyper : (D.q - 4) * (D.s - 4) < 19)
    (hq_le22 : D.q ≤ 22) (hs_ge5 : 5 ≤ D.s) (hs_le22 : D.s ≤ 22) (hn_le43 : D.n ≤ 43) : False := by
  have hs3 : 3 ≤ D.s := D.hs
  have hq3 : 3 ≤ D.q := D.hq
  have hp1 : 1 ≤ D.p := D.hp1
  have hp2 : D.p ≤ D.q - 1 := D.hp2
  have hr1 : 1 ≤ D.r := D.hr1
  have hr2 : D.r ≤ D.s - 1 := D.hr2
  have hm0 : 0 ≤ D.m := D.hm0
  have hm1 : D.m ≤ D.s - 1 := D.hm1
  have hk0 : 0 ≤ D.k := D.hk0
  have hk1 : D.k ≤ D.q - 1 := D.hk1
  have hα1 : 1 ≤ D.α := D.hα1
  have hα2 : D.α ≤ D.q - 1 := D.hα2
  have hβ1 : 1 ≤ D.β := D.hβ1
  have hβ2 : D.β ≤ D.s - 1 := D.hβ2
  have hn1 : 1 ≤ D.n := D.hn
  have hMV1 : 1 ≤ D.MV := D.hMV_pos
  have hst : (D.s.toNat : ℤ) = D.s := Int.toNat_of_nonneg (by omega)
  have hqt : (D.q.toNat : ℤ) = D.q := Int.toNat_of_nonneg (by omega)
  have hpt : (D.p.toNat : ℤ) = D.p := Int.toNat_of_nonneg (by omega)
  have hrt : (D.r.toNat : ℤ) = D.r := Int.toNat_of_nonneg (by omega)
  have hmt : (D.m.toNat : ℤ) = D.m := Int.toNat_of_nonneg (by omega)
  have hkt : (D.k.toNat : ℤ) = D.k := Int.toNat_of_nonneg (by omega)
  have hαt : (D.α.toNat : ℤ) = D.α := Int.toNat_of_nonneg (by omega)
  have hβt : (D.β.toNat : ℤ) = D.β := Int.toNat_of_nonneg (by omega)
  have hnt : (D.n.toNat : ℤ) = D.n := Int.toNat_of_nonneg (by omega)
  have hMVt : (D.MV.toNat : ℤ) = D.MV := Int.toNat_of_nonneg (by omega)
  have h1 := allRange_spec cert_cR0 (x := D.q.toNat) (by omega) (by omega)
  have hq_mod : (D.q.toNat % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  simp only [hq_mod, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := allRange_spec h1 (x := D.s.toNat) (by omega) (by omega)
  have hgcd_ok : Nat.gcd D.q.toNat D.s.toNat = 1 := by
    change Int.gcd (D.q.toNat : ℤ) (D.s.toNat : ℤ) = 1; rw [hqt, hst]; exact _hqs
  have hnot_ge : ¬(19 ≤ ((D.q.toNat : ℤ) - 4) * ((D.s.toNat : ℤ) - 4)) := by rw [hqt, hst]; omega
  simp only [hgcd_ok, bne_self_eq_false, Bool.false_or, decide_eq_true_eq, hnot_ge, ↓reduceIte] at h2
  have h3 := allRange_spec h2 (x := D.p.toNat) (by omega) (by omega)
  have hgcd_pq : Nat.gcd D.p.toNat D.q.toNat = 1 := by
    change Int.gcd (D.p.toNat : ℤ) (D.q.toNat : ℤ) = 1; rw [hpt, hqt]; exact D.hcop_pq
  have hα_eqN : (D.q.toNat - 1) / 2 = D.α.toNat := by omega
  have hps_eq : D.p.toNat * D.s.toNat = D.m.toNat * D.q.toNat + D.α.toNat := by
    zify; rw [hpt, hst, hmt, hqt, hαt]; dsimp [α]; ring
  have hps_ge : ¬(D.p.toNat * D.s.toNat < D.α.toNat) := by omega
  have hmod_ok : (D.p.toNat * D.s.toNat - D.α.toNat) % D.q.toNat = 0 := by
    have : D.p.toNat * D.s.toNat - D.α.toNat = D.m.toNat * D.q.toNat := by omega
    rw [this, Nat.mul_mod_left]
  have hm_eqN : (D.p.toNat * D.s.toNat - D.α.toNat) / D.q.toNat = D.m.toNat := by
    have : D.p.toNat * D.s.toNat - D.α.toNat = D.q.toNat * D.m.toNat := by
      have h1 : D.p.toNat * D.s.toNat - D.α.toNat = D.m.toNat * D.q.toNat := by omega
      rw [h1, Nat.mul_comm]
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hm_lt : ¬(D.m.toNat ≥ D.s.toNat) := by omega
  simp only [hgcd_pq, bne_self_eq_false, hα_eqN, decide_false, hps_ge, hmod_ok,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, hm_eqN, hm_lt] at h3
  have h4 := allRange_spec h3 (x := D.r.toNat) (by omega) (by omega)
  have hgcd_rs : Nat.gcd D.r.toNat D.s.toNat = 1 := by
    change Int.gcd (D.r.toNat : ℤ) (D.s.toNat : ℤ) = 1; rw [hrt, hst]; exact D.hcop_rs
  have hdomN : ¬(min D.r.toNat (D.s.toNat - D.r.toNat) * D.q.toNat ≥
      min D.p.toNat (D.q.toNat - D.p.toNat) * D.s.toNat) := by
    intro hge
    have : min D.r (D.s - D.r) * D.q ≥ min D.p (D.q - D.p) * D.s := by
      zify [show D.r.toNat ≤ D.s.toNat by omega, show D.p.toNat ≤ D.q.toNat by omega] at hge
      rw [hrt, hst, hqt, hpt] at hge; exact hge
    dsimp [r0, p0] at hdom; linarith
  have hrq_eq : D.r.toNat * D.q.toNat = D.s.toNat * D.k.toNat + D.β.toNat := by
    zify; rw [hrt, hqt, hst, hkt, hβt]; dsimp [β]; ring
  have hk_eqN : (D.r.toNat * D.q.toNat) / D.s.toNat = D.k.toNat := by
    rw [hrq_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hβ_eqN : D.r.toNat * D.q.toNat - D.k.toNat * D.s.toNat = D.β.toNat := by
    have : D.r.toNat * D.q.toNat = D.k.toNat * D.s.toNat + D.β.toNat := by linarith
    omega
  have hβ_ok : (D.β.toNat == 0 || decide (D.β.toNat ≥ D.s.toNat)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  simp only [hgcd_rs, bne_self_eq_false, hdomN, hk_eqN, hβ_eqN, hβ_ok, Bool.false_eq_true, ↓reduceIte] at h4
  have hMV_eq : D.q.toNat - min D.p.toNat (D.q.toNat - D.p.toNat) = D.MV.toNat := by
    zify [show D.p.toNat ≤ D.q.toNat by omega, show min D.p.toNat (D.q.toNat - D.p.toNat) ≤ D.q.toNat by omega]
    rw [hpt, hqt, hMVt]; dsimp [MV]; omega
  have hn_lo : max ((D.MV.toNat * max (2 * D.β.toNat) (2 * (D.s.toNat - D.β.toNat)) + D.q.toNat - 1) / D.q.toNat - 1) 1 ≤ D.n.toNat := by
    have hmax_up : D.MV * max (2 * D.β) (2 * (D.s - D.β)) ≤ D.q * (D.n + 1) := by
      rcases max_choice (2 * D.β) (2 * (D.s - D.β)) with h | h <;> rw [h]
      · rw [← hdR3]; exact D.hR3_up
      · rw [← hdR4]; exact D.hR4_up
    have h1' : D.MV.toNat * max (2 * D.β.toNat) (2 * (D.s.toNat - D.β.toNat)) ≤ D.q.toNat * (D.n.toNat + 1) := by
      zify [show D.β.toNat ≤ D.s.toNat by omega]; rw [hMVt, hβt, hst, hqt, hnt]; exact hmax_up
    have hdiv_lt : (D.MV.toNat * max (2 * D.β.toNat) (2 * (D.s.toNat - D.β.toNat)) + D.q.toNat - 1) / D.q.toNat < D.n.toNat + 2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
        have hmul : (D.n.toNat + 2) * D.q.toNat = D.q.toNat * (D.n.toNat + 1) + D.q.toNat := by ring
        omega)
    omega
  have hn_hi : D.n.toNat ≤ min ((D.MV.toNat * (min (2 * D.β.toNat) (2 * (D.s.toNat - D.β.toNat)) + D.q.toNat)) / D.q.toNat - 1) 43 := by
    have hmin_lb : D.q * (D.n + 1) ≤ D.MV * (min (2 * D.β) (2 * (D.s - D.β)) + D.q) := by
      rcases min_choice (2 * D.β) (2 * (D.s - D.β)) with h | h <;> rw [h]
      · rw [← hdR3]; exact D.hR3_lb
      · rw [← hdR4]; exact D.hR4_lb
    have h1' : D.q.toNat * (D.n.toNat + 1) ≤ D.MV.toNat * (min (2 * D.β.toNat) (2 * (D.s.toNat - D.β.toNat)) + D.q.toNat) := by
      zify [show D.β.toNat ≤ D.s.toNat by omega]; rw [hMVt, hβt, hst, hqt, hnt]; exact hmin_lb
    have hdiv_ge : D.n.toNat + 1 ≤ (D.MV.toNat * (min (2 * D.β.toNat) (2 * (D.s.toNat - D.β.toNat)) + D.q.toNat)) / D.q.toNat :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [h1'])
    exact le_min (by omega) (by omega)
  rw [hMV_eq] at h4
  have h5 := allRange_spec h4 (x := D.n.toNat) hn_lo hn_hi
  rw [D.validBBoxNat_of_diamond] at h5
  simp at h5

set_option maxHeartbeats 800000 in
private lemma apply_cert_cL0 (D : DiamondSystem)
    (hdom : D.r0 * D.q < D.p0 * D.s)
    (_hqs : Int.gcd D.q D.s = 1)
    (hq_odd : D.q = 2 * D.α - 1)
    (hdL3 : D.dL3 = 2 * (D.s - D.β)) (hdL4 : D.dL4 = 2 * D.β)
    (hhyper : (D.q - 6) * (D.s - 4) < 27)
    (hq_le32 : D.q ≤ 32) (hs_ge4 : 4 ≤ D.s)
    (hs_bd : D.s ≤ (if D.q = 3 then 5 else if D.q = 5 then 20 else 30))
    (hn_le61 : D.n ≤ 61) : False := by
  have hs3 : 3 ≤ D.s := D.hs
  have hq3 : 3 ≤ D.q := D.hq
  have hp1 : 1 ≤ D.p := D.hp1
  have hp2 : D.p ≤ D.q - 1 := D.hp2
  have hr1 : 1 ≤ D.r := D.hr1
  have hr2 : D.r ≤ D.s - 1 := D.hr2
  have hm0 : 0 ≤ D.m := D.hm0
  have hm1 : D.m ≤ D.s - 1 := D.hm1
  have hk0 : 0 ≤ D.k := D.hk0
  have hk1 : D.k ≤ D.q - 1 := D.hk1
  have hα1 : 1 ≤ D.α := D.hα1
  have hα2 : D.α ≤ D.q - 1 := D.hα2
  have hβ1 : 1 ≤ D.β := D.hβ1
  have hβ2 : D.β ≤ D.s - 1 := D.hβ2
  have hn1 : 1 ≤ D.n := D.hn
  have hMV1 : 1 ≤ D.MV := D.hMV_pos
  have hst : (D.s.toNat : ℤ) = D.s := Int.toNat_of_nonneg (by omega)
  have hqt : (D.q.toNat : ℤ) = D.q := Int.toNat_of_nonneg (by omega)
  have hpt : (D.p.toNat : ℤ) = D.p := Int.toNat_of_nonneg (by omega)
  have hrt : (D.r.toNat : ℤ) = D.r := Int.toNat_of_nonneg (by omega)
  have hmt : (D.m.toNat : ℤ) = D.m := Int.toNat_of_nonneg (by omega)
  have hkt : (D.k.toNat : ℤ) = D.k := Int.toNat_of_nonneg (by omega)
  have hαt : (D.α.toNat : ℤ) = D.α := Int.toNat_of_nonneg (by omega)
  have hβt : (D.β.toNat : ℤ) = D.β := Int.toNat_of_nonneg (by omega)
  have hnt : (D.n.toNat : ℤ) = D.n := Int.toNat_of_nonneg (by omega)
  have hMVt : (D.MV.toNat : ℤ) = D.MV := Int.toNat_of_nonneg (by omega)
  have h1 := allRange_spec cert_cL0 (x := D.q.toNat) (by omega) (by omega)
  have hq_mod : (D.q.toNat % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  simp only [hq_mod, Bool.false_eq_true, ↓reduceIte] at h1
  have hs_bdN : D.s.toNat ≤ (if D.q.toNat == 3 then 5 else if D.q.toNat == 5 then 20 else 30) := by
    by_cases h3 : D.q = 3
    · simp only [h3, ↓reduceIte] at hs_bd; have : D.q.toNat = 3 := by omega
      rw [this]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · by_cases h5 : D.q = 5
      · simp only [h5, ↓reduceIte] at hs_bd; have : D.q.toNat = 5 := by omega
        rw [this]; simp only [show ((5 : Nat) == 3) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [h3, h5, ↓reduceIte] at hs_bd
        have h3' : (D.q.toNat == 3) = false := by rw [beq_eq_false_iff_ne]; omega
        have h5' : (D.q.toNat == 5) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [h3', h5', Bool.false_eq_true, ↓reduceIte]; omega
  have h2 := allRange_spec h1 (x := D.s.toNat) (by omega) hs_bdN
  have hgcd_ok : Nat.gcd D.q.toNat D.s.toNat = 1 := by
    change Int.gcd (D.q.toNat : ℤ) (D.s.toNat : ℤ) = 1; rw [hqt, hst]; exact _hqs
  have hnot_ge : ¬(27 ≤ ((D.q.toNat : ℤ) - 6) * ((D.s.toNat : ℤ) - 4)) := by rw [hqt, hst]; omega
  simp only [hgcd_ok, bne_self_eq_false, Bool.false_or, decide_eq_true_eq, hnot_ge, ↓reduceIte] at h2
  have h3 := allRange_spec h2 (x := D.p.toNat) (by omega) (by omega)
  have hgcd_pq : Nat.gcd D.p.toNat D.q.toNat = 1 := by
    change Int.gcd (D.p.toNat : ℤ) (D.q.toNat : ℤ) = 1; rw [hpt, hqt]; exact D.hcop_pq
  have hα_eqN : (D.q.toNat + 1) / 2 = D.α.toNat := by omega
  have hps_eq : D.p.toNat * D.s.toNat = D.m.toNat * D.q.toNat + D.α.toNat := by
    zify; rw [hpt, hst, hmt, hqt, hαt]; dsimp [α]; ring
  have hps_ge : ¬(D.p.toNat * D.s.toNat < D.α.toNat) := by omega
  have hmod_ok : (D.p.toNat * D.s.toNat - D.α.toNat) % D.q.toNat = 0 := by
    have : D.p.toNat * D.s.toNat - D.α.toNat = D.m.toNat * D.q.toNat := by omega
    rw [this, Nat.mul_mod_left]
  have hm_eqN : (D.p.toNat * D.s.toNat - D.α.toNat) / D.q.toNat = D.m.toNat := by
    have : D.p.toNat * D.s.toNat - D.α.toNat = D.q.toNat * D.m.toNat := by
      have h1 : D.p.toNat * D.s.toNat - D.α.toNat = D.m.toNat * D.q.toNat := by omega
      rw [h1, Nat.mul_comm]
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hm_lt : ¬(D.m.toNat ≥ D.s.toNat) := by omega
  simp only [hgcd_pq, bne_self_eq_false, hα_eqN, decide_false, hps_ge, hmod_ok,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, hm_eqN, hm_lt] at h3
  have h4 := allRange_spec h3 (x := D.r.toNat) (by omega) (by omega)
  have hgcd_rs : Nat.gcd D.r.toNat D.s.toNat = 1 := by
    change Int.gcd (D.r.toNat : ℤ) (D.s.toNat : ℤ) = 1; rw [hrt, hst]; exact D.hcop_rs
  have hdomN : ¬(min D.r.toNat (D.s.toNat - D.r.toNat) * D.q.toNat ≥
      min D.p.toNat (D.q.toNat - D.p.toNat) * D.s.toNat) := by
    intro hge
    have : min D.r (D.s - D.r) * D.q ≥ min D.p (D.q - D.p) * D.s := by
      zify [show D.r.toNat ≤ D.s.toNat by omega, show D.p.toNat ≤ D.q.toNat by omega] at hge
      rw [hrt, hst, hqt, hpt] at hge; exact hge
    dsimp [r0, p0] at hdom; linarith
  have hrq_eq : D.r.toNat * D.q.toNat = D.s.toNat * D.k.toNat + D.β.toNat := by
    zify; rw [hrt, hqt, hst, hkt, hβt]; dsimp [β]; ring
  have hk_eqN : (D.r.toNat * D.q.toNat) / D.s.toNat = D.k.toNat := by
    rw [hrq_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hβ_eqN : D.r.toNat * D.q.toNat - D.k.toNat * D.s.toNat = D.β.toNat := by
    have : D.r.toNat * D.q.toNat = D.k.toNat * D.s.toNat + D.β.toNat := by linarith
    omega
  have hβ_ok : (D.β.toNat == 0 || decide (D.β.toNat ≥ D.s.toNat)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  simp only [hgcd_rs, bne_self_eq_false, hdomN, hk_eqN, hβ_eqN, hβ_ok, Bool.false_eq_true, ↓reduceIte] at h4
  have hMV_eq : D.q.toNat - min D.p.toNat (D.q.toNat - D.p.toNat) = D.MV.toNat := by
    zify [show D.p.toNat ≤ D.q.toNat by omega, show min D.p.toNat (D.q.toNat - D.p.toNat) ≤ D.q.toNat by omega]
    rw [hpt, hqt, hMVt]; dsimp [MV]; omega
  have hn_lo : max ((D.MV.toNat * max (2 * (D.s.toNat - D.β.toNat)) (2 * D.β.toNat) + D.q.toNat - 1) / D.q.toNat - 1) 1 ≤ D.n.toNat := by
    have hmax_up : D.MV * max (2 * (D.s - D.β)) (2 * D.β) ≤ D.q * (D.n + 1) := by
      rcases max_choice (2 * (D.s - D.β)) (2 * D.β) with h | h <;> rw [h]
      · rw [← hdL3]; exact D.hL3_up
      · rw [← hdL4]; exact D.hL4_up
    have h1' : D.MV.toNat * max (2 * (D.s.toNat - D.β.toNat)) (2 * D.β.toNat) ≤ D.q.toNat * (D.n.toNat + 1) := by
      zify [show D.β.toNat ≤ D.s.toNat by omega]; rw [hMVt, hβt, hst, hqt, hnt]; exact hmax_up
    have hdiv_lt : (D.MV.toNat * max (2 * (D.s.toNat - D.β.toNat)) (2 * D.β.toNat) + D.q.toNat - 1) / D.q.toNat < D.n.toNat + 2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
        have hmul : (D.n.toNat + 2) * D.q.toNat = D.q.toNat * (D.n.toNat + 1) + D.q.toNat := by ring
        omega)
    omega
  have hn_hi : D.n.toNat ≤ min ((D.MV.toNat * (min (2 * (D.s.toNat - D.β.toNat)) (2 * D.β.toNat) + D.q.toNat)) / D.q.toNat - 1) 61 := by
    have hmin_lb : D.q * (D.n + 1) ≤ D.MV * (min (2 * (D.s - D.β)) (2 * D.β) + D.q) := by
      rcases min_choice (2 * (D.s - D.β)) (2 * D.β) with h | h <;> rw [h]
      · rw [← hdL3]; exact D.hL3_lb
      · rw [← hdL4]; exact D.hL4_lb
    have h1' : D.q.toNat * (D.n.toNat + 1) ≤ D.MV.toNat * (min (2 * (D.s.toNat - D.β.toNat)) (2 * D.β.toNat) + D.q.toNat) := by
      zify [show D.β.toNat ≤ D.s.toNat by omega]; rw [hMVt, hβt, hst, hqt, hnt]; exact hmin_lb
    have hdiv_ge : D.n.toNat + 1 ≤ (D.MV.toNat * (min (2 * (D.s.toNat - D.β.toNat)) (2 * D.β.toNat) + D.q.toNat)) / D.q.toNat :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [h1'])
    exact le_min (by omega) (by omega)
  rw [hMV_eq] at h4
  have h5 := allRange_spec h4 (x := D.n.toNat) hn_lo hn_hi
  rw [D.validBBoxNat_of_diamond] at h5
  simp at h5

private lemma case_III_AB_finish (D : DiamondSystem)
    (hdom : D.r0 * D.q < D.p0 * D.s)
    (hqs : Int.gcd D.q D.s = 1)
    (_hcT : D.cT = 0)
    (hs_odd : D.s = 2 * D.β + 1)
    (hDT : D.DT = 2 * D.q)
    (hdT1 : D.dT1 = 2 * D.α) (hdT2 : D.dT2 = 2 * (D.q - D.α))
    (hhyper : (D.s - 6) * (D.q - 4) < 27)
    (hJ_ge5 : ∃ JB JT : ℤ,
      D.dR3 + D.dL4 = JB * D.q ∧ D.dL3 + D.dR4 = JT * D.q ∧
      3 ≤ JT ∧ D.MV * JT ≤ 2 * D.n + 1)
    (hDB_gt : (D.s - 2) * D.q < 2 * D.DB)
    (hDR_lt_DB : D.DR < D.DB) : False := by
  have hDB_le : D.DB ≤ 2 * D.q + 2 * D.s := by linarith [D.hDBT_diff.2]
  have hDT_lb : 2 * D.s * (D.n + 1) ≤ D.MH * (2 * D.q + 2 * D.s) := by
    have hadd := add_le_add D.hT1_lb D.hT2_lb
    have hrew : D.MH * (D.dT1 + D.s) + D.MH * (D.dT2 + D.s) = D.MH * (D.DT + 2 * D.s) := by
      dsimp [DT]; ring
    rw [hrew, hDT] at hadd; linarith
  have hn_lt_qs : D.n < D.q + D.s - 1 := by
    have hMH_lt : D.MH ≤ D.s - 1 := by linarith [D.hMH_r0, D.hr0_pos]
    have h1 : D.s * (D.n + 1) < D.s * (D.q + D.s) := by nlinarith only [hDT_lb, hMH_lt, D.hq, D.hs]
    nlinarith only [h1, D.hs]
  rcases D.hK_extract with ⟨KL, KR, _, _, hKL1, hKR1, _, _, _, _, _, _, hKcsum, hKsum⟩
  have hq3_s15 : D.q = 3 → D.s ≤ 15 := by
    intro hq3
    by_contra hs16; push Not at hs16
    have hKLKR : KL + KR = 2 := by
      have : (KL + KR) * D.s ≤ 2 * D.s + 12 := by linarith [hKsum, hDB_le, hDT, hq3]
      nlinarith only [this, hKL1, hKR1, hs16]
    have hDB_eq : D.DB = 2 * D.s - 6 := by rw [hKLKR, hDT, hq3] at hKsum; linarith
    have h6MH : 5 * D.s - 1 ≤ 6 * D.MH := by
      have h3r : 6 * D.r = (2 * D.k + 1) * D.s - 1 := by
        have hβd : D.β = D.r * D.q - D.k * D.s := rfl
        rw [hq3] at hβd; linarith [hs_odd, hβd]
      have hk012 : D.k = 0 ∨ D.k = 1 ∨ D.k = 2 := by
        have := D.hk0; have := D.hk1; rw [hq3] at *; omega
      rcases hk012 with hk | hk | hk
      · have h1 : 6 * D.r = D.s - 1 := by rw [hk] at h3r; linarith
        have : D.MH = D.s - D.r := by dsimp [MH]; have := D.hr1; have := D.hr2; omega
        linarith
      · have h1 : 6 * D.r = 3 * D.s - 1 := by rw [hk] at h3r; linarith
        omega
      · have h1 : 6 * (D.s - D.r) = D.s + 1 := by rw [hk] at h3r; linarith
        have : D.MH = D.r := by dsimp [MH]; have := D.hr1; have := D.hr2; omega
        linarith
    have hMV2 : D.MV = 2 := by dsimp [MV]; have := D.hp1; have := D.hp2; rw [hq3] at *; omega
    have hDB_up : D.MH * (2 * D.s - 6) ≤ 2 * D.s * (D.n + 1) := by
      have hadd := add_le_add D.hB1_up D.hB2_up
      have hrew : D.MH * D.dB1 + D.MH * D.dB2 = D.MH * D.DB := by dsimp [DB]; ring
      rw [hrew, hDB_eq] at hadd; linarith
    have hDR_lb : 6 * (D.n + 1) ≤ 2 * (D.DR + 6) := by
      have h1 := D.hR3_lb; have h2 := D.hR4_lb
      rw [hq3, hMV2] at h1 h2; dsimp [DR]; linarith
    have hcomb1 : 6 * (D.n + 1) < 4 * D.s := by linarith [hDR_lb, hDR_lt_DB, hDB_eq]
    nlinarith only [h6MH, hDB_up, hcomb1, hs16]
  have hq4_s15 : D.q = 4 → D.s ≤ 15 := by
    intro hq4
    by_contra hs16; push Not at hs16
    have hs17 : 17 ≤ D.s := by omega
    have hKLKR : KL + KR = 2 := by
      have hle : (KL + KR) * D.s ≤ 2 * D.s + 16 := by linarith [hKsum, hDB_le, hDT, hq4]
      by_contra hne; have h3 : 3 ≤ KL + KR := by omega
      nlinarith only [hle, h3, hs17]
    have hDB_eq : D.DB = 2 * D.s - 8 := by rw [hKLKR, hDT, hq4] at hKsum; linarith
    nlinarith only [hq4, hDB_gt, hDB_eq, hs17]
  have hq5_s19 : D.q = 5 → D.s ≤ 19 := by
    intro hq5
    by_contra hs20; push Not at hs20
    have hs21 : 21 ≤ D.s := by omega
    have hKLKR : KL + KR = 2 := by
      have hle : (KL + KR) * D.s ≤ 2 * D.s + 20 := by linarith [hKsum, hDB_le, hDT, hq5]
      by_contra hne; have h3 : 3 ≤ KL + KR := by omega
      nlinarith only [hle, h3, hs21]
    have hDB_eq : D.DB = 2 * D.s - 10 := by rw [hKLKR, hDT, hq5] at hKsum; linarith
    nlinarith only [hq5, hDB_gt, hDB_eq, hs21]
  have hs_le19 : D.s ≤ 19 := by
    by_cases hq3 : D.q = 3; · linarith [hq3_s15 hq3]
    by_cases hq4 : D.q = 4; · linarith [hq4_s15 hq4]
    by_cases hq5 : D.q = 5; · linarith [hq5_s19 hq5]
    have hq6 : 6 ≤ D.q := by have := D.hq; omega
    nlinarith only [hhyper, hq6]
  rcases hJ_ge5 with ⟨_, _, _, _, hJT3, hMVJT⟩
  have h3MV : 3 * D.MV ≤ 2 * D.n + 1 := by nlinarith only [hJT3, hMVJT, D.hMV_pos]
  have hq_MV : D.q ≤ 2 * D.MV - 1 := by
    have hle : D.q ≤ 2 * D.MV := by dsimp [MV]; omega
    by_contra hgt
    have heq : D.q = 2 * D.MV := by omega
    have h2p : D.q = 2 * D.p := by dsimp [MV] at heq; omega
    have hcop := D.hcop_pq; rw [h2p] at hcop
    have h1 : Int.gcd D.p (2 * D.p) = D.p.natAbs := by
      rw [show (2 : ℤ) * D.p = D.p * 2 by ring]; simp
    rw [h1] at hcop; have := D.hp1; have := D.hq; omega
  have hs5_q15 : D.s = 5 → D.q ≤ 15 := by
    intro hs5
    have hT_diff1 : 2 * D.α ≤ 2 * (D.q - D.α) + 5 := by
      have h1 := D.hT1_up; have h2 := D.hT2_lb; rw [hdT1, hs5] at h1; rw [hdT2, hs5] at h2
      nlinarith only [h1, h2, D.hMH_pos]
    have hT_diff2 : 2 * (D.q - D.α) ≤ 2 * D.α + 5 := by
      have h1 := D.hT2_up; have h2 := D.hT1_lb; rw [hdT2, hs5] at h1; rw [hdT1, hs5] at h2
      nlinarith only [h1, h2, D.hMH_pos]
    have hα_mid : -2 ≤ 2 * D.α - D.q ∧ 2 * D.α - D.q ≤ 2 := by constructor <;> omega
    have hα_def : D.α = 5 * D.p - D.m * D.q := by dsimp [α]; rw [hs5]; ring
    have h10p : -2 ≤ 10 * D.p - (2 * D.m + 1) * D.q ∧ 10 * D.p - (2 * D.m + 1) * D.q ≤ 2 := by
      constructor <;> linarith [hα_mid.1, hα_mid.2, hα_def]
    have hMH4 : D.MH ≤ 4 := by dsimp [MH]; have := D.hr1; have := D.hr2; rw [hs5] at *; omega
    have h5n : 5 * D.n ≤ 4 * D.q + 15 := by
      rw [hs5] at hDT_lb; nlinarith only [hDT_lb, hMH4, D.hq]
    have h15p0 : 7 * D.q - 35 ≤ 15 * D.p0 := by
      have := D.hMV_p0; linarith [h3MV, h5n]
    have hm04 : D.m = 0 ∨ D.m = 1 ∨ D.m = 2 ∨ D.m = 3 ∨ D.m = 4 := by
      have := D.hm0; have := D.hm1; rw [hs5] at *; omega
    rcases hm04 with hm | hm | hm | hm | hm
    · exfalso; rw [hm] at h10p; have hp0_le : D.p0 ≤ D.p := min_le_left _ _
      have hdom' : D.q < 5 * D.p0 := by rw [hs5] at hdom; nlinarith only [hdom, D.hr0_pos, D.hq]
      linarith [h10p.2, hp0_le, hdom', D.hq]
    · rw [hm] at h10p; have hp0_le : D.p0 ≤ D.p := min_le_left _ _; linarith
    · exfalso; rw [hm] at h10p
      have h2p : 2 * D.p = D.q := by omega
      have hcop := D.hcop_pq; rw [← h2p] at hcop
      have : D.p = 1 := by
        have h1 : Int.gcd D.p (2 * D.p) = D.p.natAbs := by
          rw [show (2 : ℤ) * D.p = D.p * 2 by ring]; simp
        rw [h1] at hcop; have := D.hp1; omega
      have := D.hq; omega
    · rw [hm] at h10p; have hp0_le : D.p0 ≤ D.q - D.p := min_le_right _ _; linarith
    · exfalso; rw [hm] at h10p; have hp0_le : D.p0 ≤ D.q - D.p := min_le_right _ _
      have hdom' : D.q < 5 * D.p0 := by rw [hs5] at hdom; nlinarith only [hdom, D.hr0_pos, D.hq]
      linarith [h10p.1, hp0_le, hdom', D.hq]
  have hs3_q33 : D.s = 3 → D.q ≤ 33 := by
    intro hs3
    have hMH2 : D.MH = 2 := by dsimp [MH]; have := D.hr1; have := D.hr2; rw [hs3] at *; omega
    have hDB_lb : 3 * (D.n + 1) ≤ D.DB + 6 := by
      have h1 := D.hB1_lb; have h2 := D.hB2_lb; rw [hs3, hMH2] at h1 h2; dsimp [DB]; linarith
    rw [hs3] at hDB_le; linarith [h3MV, hq_MV, hDB_lb, hDB_le]
  have hq_bd : D.q ≤ (if D.s = 3 then 33 else if D.s = 5 then 54 else 30) := by
    split_ifs with hs3 hs5
    · exact hs3_q33 hs3
    · linarith [hs5_q15 hs5]
    · have hs7 : 7 ≤ D.s := by have := D.hs; omega
      nlinarith only [hhyper, hs7]
  have hn_bd : D.n ≤ (if D.s = 3 then 25 else if D.s = 5 then 41 else 48) := by
    split_ifs with hs3 hs5
    · have hMH2 : D.MH = 2 := by dsimp [MH]; have := D.hr1; have := D.hr2; rw [hs3] at *; omega
      have hDB_lb : 3 * (D.n + 1) ≤ D.DB + 6 := by
        have h1 := D.hB1_lb; have h2 := D.hB2_lb; rw [hs3, hMH2] at h1 h2; dsimp [DB]; linarith
      rw [hs3] at hDB_le; linarith [hs3_q33 hs3, hDB_lb, hDB_le]
    · have hMH4 : D.MH ≤ 4 := by dsimp [MH]; have := D.hr1; have := D.hr2; rw [hs5] at *; omega
      have hDT_lb' : 10 * (D.n + 1) ≤ 4 * (2 * D.q + 10) := by
        rw [hs5] at hDT_lb; nlinarith only [hDT_lb, hMH4, D.hq]
      linarith [hs5_q15 hs5, hDT_lb']
    · have hs7 : 7 ≤ D.s := by have := D.hs; omega
      have hq30 : D.q ≤ 30 := by nlinarith only [hhyper, hs7]
      omega
  exact apply_cert_cT0 D hdom hqs hs_odd hdT1 hdT2 hhyper hs_le19 hq_bd hn_bd

set_option maxHeartbeats 800000 in
theorem case_III_impossible (D : DiamondSystem)
    (hdom : D.r0 * D.q < D.p0 * D.s)
    (hcT : D.cT = 0) (hcB : 1 ≤ D.cB)
    (hLR_ne : D.cL ≠ 0 ∨ D.cR ≠ 0) : False := by
  rcases D.cT_zero_extract hcT with ⟨hqs, hαq, hβs, t_T, u, htT1, hu1, hDT, hdT1, hdT2, hbezT, _, _⟩
  rcases D.hJ_extract with ⟨JB, JT, hJB_eq, hJT_eq, hJB1, hJT1, hd1, hd2, _, hJT_u, _, _, hJcsum, hJsum⟩
  rcases D.hK_extract with ⟨KL, KR, _, _, hKL1, hKR1, hdK1, hdK2, hKL_u, hKR_u, _, _, hKcsum, hKsum⟩
  have hcR_nn : 0 ≤ D.cR := by
    by_contra hneg; push Not at hneg
    have : D.DB < D.DR := by nlinarith [D.hBR_neg hneg, D.hDB_pos]
    have : D.DR < D.DB := by nlinarith [D.hBB_pos (by omega), D.hDR_pos]
    omega
  by_cases hcL_nn : 0 ≤ D.cL
  · -- Case III.A: cL ≥ 0, cR ≥ 0, cL + cR ≥ 1
    have hM1 : 1 ≤ D.cL + D.cR := by omega
    have hsum_lt : (D.cL + D.cR) * D.DT < D.DL + D.DR := by
      have h1 : D.cL * D.DT ≤ D.DL := by
        by_cases h : D.cL = 0
        · rw [h]; linarith [D.hDL_pos]
        · linarith [D.hBL_pos (by omega)]
      have h2 : D.cR * D.DT ≤ D.DR := by
        by_cases h : D.cR = 0
        · rw [h]; linarith [D.hDR_pos]
        · linarith [D.hBR_pos (by omega)]
      by_cases h : 0 < D.cL
      · linarith [D.hBL_pos h]
      · linarith [D.hBR_pos (by omega)]
    have hM_lt : ((D.s - D.β) * JB - D.β * JT) * t_T < JB + JT := by
      rw [← hJcsum]; nlinarith [D.hq]
    rcases master_lemma_7_0 D.s D.β t_T u JB JT D.hs D.hβ1 D.hβ2 hβs htT1 hu1 hbezT hJB1 hJT1
      ⟨hd1, hd2⟩ (by rwa [← hJcsum]) hM_lt with ⟨hJT_eq', htT2, hs_eq⟩
    rw [htT2] at hDT hdT1 hdT2
    have hJ_ge : D.β + 1 ≤ JB := by rw [hs_eq, hJT_eq'] at hJcsum; linarith
    have h2DR : D.s * D.q ≤ 2 * D.DR := by
      have : (D.s + 2) * D.q ≤ D.DL + D.DR := by nlinarith only [hJsum, hJ_ge, hJT_eq', hs_eq, D.hq]
      linarith [D.hDLR_diff.2]
    have hDR_lt_DB : D.DR < D.DB := by nlinarith [D.hBB_pos (by omega), D.hDR_pos]
    have hDB_le : D.DB ≤ 2 * D.q + 2 * D.s := by linarith [D.hDBT_diff.2]
    have hhyper : (D.s - 6) * (D.q - 4) < 27 := by nlinarith
    exact case_III_AB_finish D hdom hqs hcT hs_eq hDT (by linarith [hdT1]) (by linarith [hdT2]) hhyper
      ⟨JB, JT, hJB_eq, hJT_eq, by have hβ1 : 1 ≤ D.β := D.hβ1; linarith [hβ1, hJ_ge, hJT_eq'], hJT_u⟩
      (by nlinarith only [h2DR, hDR_lt_DB, D.hq]) hDR_lt_DB
  · push Not at hcL_nn
    by_cases hcR_pos : 1 ≤ D.cR
    · -- Case III.B: cL ≤ -1, cR ≥ 1, cT = 0, cB ≥ 1
      have hchain1 : D.DT < D.DR := by nlinarith [D.hBR_pos (by omega), D.hDT_pos]
      have hchain2 : D.DR < D.DB := by nlinarith [D.hBB_pos (by omega), D.hDR_pos]
      have hchain3 : D.DB < D.DL := by
        have hBL := D.hBL_neg hcL_nn; nlinarith only [hBL, hcL_nn, D.hDB_pos]
      have hβ_lt : D.β ≤ D.s - 2 := by
        by_contra hge
        have hβs1 : D.β = D.s - 1 := by push Not at hge; have hβ2 : D.β ≤ D.s - 1 := D.hβ2; linarith [hβ2, hge]
        have h1 : D.q * D.cR = (D.dR3 - D.dR4) - (D.s - 2) * D.dR4 := by
          have := D.hcR_eq; rw [hβs1] at this; dsimp [DR] at this; linarith
        nlinarith only [h1, D.hdR_diff', D.hdR4_ge2, D.hs, D.hq, hcR_pos]
      have hcB_eq1 : D.cB = 1 := by
        by_contra hne; have hcB2 : 2 ≤ D.cB := by omega
        have hBB := D.hBB_pos (by omega)
        have h2DR_DB : 2 * D.DR < D.DB := by nlinarith only [hBB, hcB2, D.hDR_pos]
        have htT1' : t_T = 1 := by
          have h1 : D.DT < 2 * D.q := by linarith only [h2DR_DB, hchain1, hchain3, D.hDLR_diff.2]
          nlinarith only [h1, hDT, D.hq, htT1]
        rw [htT1'] at hbezT; nlinarith only [hbezT, D.hs, hβ_lt, hu1]
      have hcL_eq_m1 : D.cL = -1 := by
        by_contra hne; have hcL2 : 2 ≤ -D.cL := by omega
        have hBL := D.hBL_neg hcL_nn
        have h2DB_DL : 2 * D.DB < D.DL := by nlinarith only [hBL, hcL2, D.hDB_pos]
        have htT1' : t_T = 1 := by
          have h1 : D.DT < 2 * D.q := by linarith only [h2DB_DL, hchain2, hchain1, D.hDLR_diff.2]
          nlinarith only [h1, hDT, D.hq, htT1]
        rw [htT1'] at hbezT; nlinarith only [hbezT, D.hs, hβ_lt, hu1]
      set M' : ℤ := D.cL + D.cR
      have hM'_nn : 0 ≤ M' := by omega
      have h2Mt : 2 * (M' + 1) * t_T < JB + JT := by
        have h1 : D.cR * D.DT < D.DR := D.hBR_pos (by omega)
        have h2 : D.cR = M' + 1 := by omega
        rw [h2] at h1
        have h3 : 2 * (M' + 1) * t_T * D.q < (JB + JT) * D.q := by
          have : 2 * D.DR < D.DL + D.DR := by linarith only [hchain2, hchain3]
          rw [hJsum] at this
          calc 2 * (M' + 1) * t_T * D.q = 2 * ((M' + 1) * D.DT) := by rw [hDT]; ring
            _ < 2 * D.DR := by linarith only [h1]
            _ < (JB + JT) * D.q := this
        nlinarith only [h3, D.hq]
      by_cases hM'_zero : M' = 0
      · have hsum0 : D.s * JB = D.β * (JB + JT) := by
          have : (D.s - D.β) * JB - D.β * JT = 0 := by linarith only [hJcsum, hM'_zero]
          linarith only [this]
        have hsdvd : D.s ∣ JB + JT := dvd_of_cop_mul_dvd hβs ⟨JB, by linarith only [hsum0]⟩
        rcases hsdvd with ⟨w, hw⟩
        have hw1 : 1 ≤ w := by nlinarith only [hw, hJB1, hJT1, D.hs]
        have hJB_eq_w : JB = w * D.β := by
          have : D.s * JB = D.s * (w * D.β) := by rw [hsum0, hw]; ring
          exact mul_left_cancel₀ (by linarith only [D.hs]) this
        have hJT_eq_w : JT = w * (D.s - D.β) := by linarith only [hw, hJB_eq_w]
        have hne_s2β : D.s ≠ 2 * D.β := by
          intro h2
          rcases Int.isCoprime_iff_gcd_eq_one.mpr hβs with ⟨x, y, hxy⟩
          have : D.β ∣ 1 := ⟨x + 2 * y, by rw [h2] at hxy; linear_combination hxy.symm⟩
          have := Int.le_of_dvd (by norm_num) this
          linarith only [this, h2, D.hs, D.hβ1]
        have hw_eq1 : w = 1 := by
          have hbd : -1 ≤ w * (2 * D.β - D.s) ∧ w * (2 * D.β - D.s) ≤ 1 := by
            constructor <;> linarith only [hJB_eq_w, hJT_eq_w, hd1, hd2]
          by_contra hne
          have hw2 : 2 ≤ w := by omega
          have habs : 2 * D.β - D.s ≥ 1 ∨ 2 * D.β - D.s ≤ -1 := by omega
          rcases habs with h | h <;> nlinarith only [hbd.1, hbd.2, hw2, h]
        rw [hw_eq1] at hJB_eq_w hJT_eq_w hw
        have hs_2β : D.s = 2 * D.β + 1 ∨ D.s = 2 * D.β - 1 := by omega
        have htT_lt : 2 * t_T < D.s := by rw [hM'_zero, hw] at h2Mt; linarith only [h2Mt]
        rcases hs_2β with hs_plus | hs_minus
        · have hdvd_t : D.s ∣ t_T - 2 := dvd_of_cop_mul_dvd hβs ⟨u - 1, by linarith only [hbezT, hs_plus]⟩
          rcases hdvd_t with ⟨kt, hkt⟩
          have htT2 : t_T = 2 := by
            have hkt0 : kt = 0 := by
              by_cases h1 : 1 ≤ kt
              · nlinarith only [hkt, htT_lt, D.hs, h1]
              · by_cases h2 : kt ≤ -1
                · nlinarith only [hkt, htT1, D.hs, h2]
                · omega
            rw [hkt0, mul_zero] at hkt; linarith only [hkt]
          rw [htT2] at hDT hdT1 hdT2
          have hDR_lb : (D.s - 2) * D.q ≤ 2 * D.DR := by
            have hsum : D.DL + D.DR = D.s * D.q := by rw [hJsum, hw, mul_one]
            nlinarith only [hsum, D.hDLR_diff.2, D.hq]
          have hDB_le : D.DB ≤ 2 * D.q + 2 * D.s := by linarith only [D.hDBT_diff.2, hDT]
          have hhyper : (D.s - 6) * (D.q - 4) < 27 := by nlinarith only [hDR_lb, hchain2, hDB_le, D.hq, D.hs]
          exact case_III_AB_finish D hdom hqs hcT hs_plus hDT (by linarith only [hdT1]) (by linarith only [hdT2]) hhyper
            ⟨JB, JT, hJB_eq, hJT_eq, by omega, hJT_u⟩ (by nlinarith only [hDR_lb, hchain2]) hchain2
        · have hdvd_t : D.s ∣ t_T - (D.s - 2) := dvd_of_cop_mul_dvd hβs ⟨u - D.β + 1, by linarith only [hbezT, hs_minus]⟩
          rcases hdvd_t with ⟨kt, hkt⟩
          have : t_T = D.s - 2 := by
            have hkt0 : kt = 0 := by
              by_cases h1 : 1 ≤ kt
              · nlinarith only [hkt, htT_lt, D.hs, h1]
              · by_cases h2 : kt ≤ -1
                · nlinarith only [hkt, htT1, D.hs, h2]
                · omega
            rw [hkt0, mul_zero] at hkt; linarith only [hkt]
          omega
      · have hM_lt : ((D.s - D.β) * JB - D.β * JT) * t_T < JB + JT := by
          rw [← hJcsum]; nlinarith only [h2Mt, hM'_nn, htT1]
        rcases master_lemma_7_0 D.s D.β t_T u JB JT D.hs D.hβ1 D.hβ2 hβs htT1 hu1 hbezT hJB1 hJT1
          ⟨hd1, hd2⟩ (by rw [← hJcsum]; omega) hM_lt with ⟨hJT_eq', htT2, hs_eq⟩
        rw [htT2] at hDT hdT1 hdT2
        have hM'_pos : 1 ≤ M' := by omega
        have hJ_ge : D.β + 1 ≤ JB := by rw [hs_eq, hJT_eq'] at hJcsum; change M' = _ at hJcsum; linarith only [hJcsum, hM'_pos]
        have hDR_lb : (D.s - 2) * D.q ≤ 2 * D.DR := by
          have hsum : (D.s + 2) * D.q ≤ D.DL + D.DR := by nlinarith only [hJsum, hJ_ge, hJT_eq', hs_eq, D.hq]
          nlinarith only [hsum, D.hDLR_diff.2, D.hq]
        have hDB_le : D.DB ≤ 2 * D.q + 2 * D.s := by linarith only [D.hDBT_diff.2, hDT]
        have hhyper : (D.s - 6) * (D.q - 4) < 27 := by nlinarith only [hDR_lb, hchain2, hDB_le, D.hq, D.hs]
        exact case_III_AB_finish D hdom hqs hcT hs_eq hDT (by linarith only [hdT1]) (by linarith only [hdT2]) hhyper
          ⟨JB, JT, hJB_eq, hJT_eq, by have hβ1 : 1 ≤ D.β := D.hβ1; linarith only [hβ1, hJ_ge, hJT_eq'], hJT_u⟩
          (by nlinarith only [hDR_lb, hchain2]) hchain2
    · -- Case III.C: cT = 0, cR = 0, cB ≥ 1, cL ≤ -1
      have hcR0 : D.cR = 0 := by omega
      rcases D.cR_zero_extract hcR0 with ⟨_, _, _, u_R, z, huR1, hz1, hDR_eq, hdR3_eq, hdR4_eq, hbezR, _, _⟩
      change D.DR = u_R * D.s at hDR_eq
      change D.dR3 = D.β * u_R at hdR3_eq
      change D.dR4 = (D.s - D.β) * u_R at hdR4_eq
      change D.α * u_R + 1 = z * D.q at hbezR
      have hM_lt : ((D.q - D.α) * KL - D.α * KR) * u_R < KL + KR := by
        rw [← hKcsum, hcT, add_zero]
        have h1 : D.cB * D.DR < D.DB := D.hBB_pos (by omega)
        have h2 : D.DB < D.DB + D.DT := by linarith only [D.hDT_pos]
        have h3 : D.cB * u_R * D.s < (KL + KR) * D.s := calc
          D.cB * u_R * D.s = D.cB * D.DR := by rw [hDR_eq]; ring
          _ < D.DB := h1
          _ < D.DB + D.DT := h2
          _ = (KL + KR) * D.s := hKsum
        nlinarith only [h3, D.hs]
      rcases master_lemma_7_0 D.q D.α u_R z KL KR D.hq D.hα1 D.hα2 hαq huR1 hz1 hbezR hKL1 hKR1
        ⟨hdK1, hdK2⟩ (by rw [← hKcsum, hcT, add_zero]; exact hcB) hM_lt with ⟨hKR_eq', huR2, hq_eq⟩
      rw [huR2] at hDR_eq hdR3_eq hdR4_eq
      have hK_ge : D.α + 1 ≤ KL := by rw [hq_eq, hKR_eq', hcT, add_zero] at hKcsum; linarith only [hKcsum, hcB]
      have hDB_ge : D.q * D.s ≤ 2 * D.DB := by
        have hsum : (D.q + 2) * D.s ≤ D.DB + D.DT := by nlinarith only [hKsum, hK_ge, hKR_eq', hq_eq, D.hs]
        nlinarith only [hsum, D.hDBT_diff.1, D.hs]
      have hDB_lt_DL : D.DB < D.DL := by
        have hBL := D.hBL_neg hcL_nn
        nlinarith only [hBL, hcL_nn, D.hDB_pos]
      have hDL_le : D.DL ≤ 2 * D.s + 2 * D.q := by linarith only [D.hDLR_diff.2, hDR_eq]
      have hhyper : (D.q - 4) * (D.s - 4) < 19 := by nlinarith only [hDB_ge, hDB_lt_DL, hDL_le, D.hq, D.hs]
      have hs_ne3 : D.s ≠ 3 := by
        intro hs3
        have hr01 : D.r0 = 1 := by have := D.hr0_pos; dsimp [r0] at *; omega
        have hp_bd : D.q < 3 * D.p ∧ 3 * D.p < 2 * D.q := by
          have := hdom; rw [hs3, hr01] at this; dsimp [p0] at this; constructor <;> omega
        have hm1' : D.m = 1 := by
          have hα1' := D.hα1; have hα2' := D.hα2
          rw [hs3] at hα1' hα2'
          nlinarith only [hp_bd.1, hp_bd.2, hα1', hα2', D.hq]
        have : 3 * D.q = 6 * D.p + 1 := by dsimp [α] at hq_eq; rw [hs3, hm1'] at hq_eq; linarith only [hq_eq]
        omega
      have hs_ne4 : D.s ≠ 4 := by
        intro hs4
        have hr01 : D.r0 = 1 := by
          have h2 := D.hcop_rs; rw [hs4] at h2
          have : D.r = 1 ∨ D.r = 3 := by
            have : D.r = 1 ∨ D.r = 2 ∨ D.r = 3 := by have := D.hr1; have := D.hr2; rw [hs4] at *; omega
            rcases this with h | h | h; exact Or.inl h; exfalso; rw [h] at h2; norm_num at h2; exact Or.inr h
          rcases this with h | h <;> (dsimp [r0]; omega)
        have hMH3 : D.MH = 3 := by linarith only [D.hMH_r0, hr01, hs4]
        have hm12 : D.m = 1 ∨ D.m = 2 := by
          have hdom' := hdom; rw [hs4, hr01] at hdom'; dsimp [p0] at hdom'
          have hp_l : D.q < 4 * D.p := by
            have := min_le_left D.p (D.q - D.p); nlinarith only [hdom', this]
          have hp_u : 4 * D.p < 3 * D.q := by
            have := min_le_right D.p (D.q - D.p); nlinarith only [hdom', this]
          have hα1' := D.hα1; have hα2' := D.hα2
          rw [hs4] at hα1' hα2'
          have hm1 : 1 ≤ D.m := by nlinarith only [hp_l, hα2', D.hq]
          have hm2 : D.m ≤ 2 := by nlinarith only [hp_u, hα1', D.hq]
          omega
        have h8MV : 8 * D.MV ≤ 5 * D.q + 1 := by
          rcases hm12 with hm | hm
          · have hqp : 3 * D.q = 8 * D.p + 1 := by dsimp [α] at hq_eq; rw [hs4, hm] at hq_eq; linarith only [hq_eq]
            dsimp [MV]; rw [max_def]; split_ifs <;> linarith only [hqp, D.hq]
          · have hqp : 5 * D.q = 8 * D.p + 1 := by dsimp [α] at hq_eq; rw [hs4, hm] at hq_eq; linarith only [hq_eq]
            dsimp [MV]; rw [max_def]; split_ifs <;> linarith only [hqp, D.hq]
        have h3q : 3 * D.q ≤ 4 * D.n - 7 := by nlinarith only [hKR_u, hK_ge, hKR_eq', hq_eq, hMH3, D.hq]
        have hDR_lb : 8 * D.q * (D.n + 1) ≤ (5 * D.q + 1) * (D.q + 4) := by
          have hadd := add_le_add D.hR3_lb D.hR4_lb
          have hrew : D.MV * (D.dR3 + D.q) + D.MV * (D.dR4 + D.q) = D.MV * (D.DR + 2 * D.q) := by
            dsimp [DR]; ring
          rw [hrew, hDR_eq, hs4] at hadd
          have h2 : 2 * D.q * (D.n + 1) ≤ D.MV * (8 + 2 * D.q) := by linarith only [hadd]
          nlinarith only [h2, h8MV, D.hq]
        nlinarith only [h3q, hDR_lb, D.hq, D.hn]
      have hs5 : 5 ≤ D.s := by have := D.hs; omega
      have hq22 : D.q ≤ 22 := by
        by_cases hq3 : D.q = 3; · omega
        have hq5 : 5 ≤ D.q := by have := D.hq; omega
        nlinarith only [hhyper, hq5, hs5]
      have hs22 : D.s ≤ 22 := by
        by_cases hq3 : D.q = 3
        · have hMV2 : D.MV = 2 := by dsimp [MV]; have := D.hp1; have := D.hp2; rw [hq3] at *; rw [max_def]; split_ifs <;> omega
          have hDR_lb : 6 * (D.n + 1) ≤ 2 * (2 * D.s + 6) := by
            have hadd := add_le_add D.hR3_lb D.hR4_lb
            have hrew : D.MV * (D.dR3 + D.q) + D.MV * (D.dR4 + D.q) = D.MV * (D.DR + 2 * D.q) := by
              dsimp [DR]; ring
            rw [hrew, hDR_eq, hq3, hMV2] at hadd; linarith only [hadd]
          have hMH_lb : 2 * D.s < 3 * D.MH := by
            have hp0_1 : D.p0 = 1 := by dsimp [p0]; have := D.hp1; have := D.hp2; rw [hq3] at *; rw [min_def]; split_ifs <;> omega
            have : 3 * D.r0 < D.s := by rw [hq3, hp0_1] at hdom; linarith only [hdom]
            linarith only [this, D.hMH_r0]
          have h5MH : 5 * D.MH ≤ 4 * D.n + 2 := by
            nlinarith only [hKL_u, hKR_u, hK_ge, hKR_eq', hq_eq, hq3, D.hMH_pos]
          have hs8 : D.s ≤ 8 := by linarith only [hMH_lb, h5MH, hDR_lb]
          have : D.s = 5 ∨ D.s = 6 ∨ D.s = 7 ∨ D.s = 8 := by omega
          rcases this with hs | hs | hs | hs <;> (rw [hs] at hMH_lb hDR_lb; omega)
        · have hq5 : 5 ≤ D.q := by have := D.hq; omega
          nlinarith only [hhyper, hq5, hs5]
      have hn43 : D.n ≤ 43 := by
        have hDR_lb : 2 * D.q * (D.n + 1) ≤ D.MV * (2 * D.s + 2 * D.q) := by
          have hadd := add_le_add D.hR3_lb D.hR4_lb
          have hrew : D.MV * (D.dR3 + D.q) + D.MV * (D.dR4 + D.q) = D.MV * (D.DR + 2 * D.q) := by
            dsimp [DR]; ring
          rw [hrew, hDR_eq] at hadd; linarith only [hadd]
        have : D.MV < D.q := by linarith only [D.hMV_p0, D.hp0_pos]
        nlinarith only [hDR_lb, this, hq22, hs22, D.hq, D.hs]
      exact apply_cert_cR0 D hdom hqs hq_eq (by rw [hdR3_eq]; ring) (by rw [hdR4_eq]; ring) hhyper hq22 hs5 hs22 hn43

set_option maxHeartbeats 1600000 in
theorem case_IV_impossible (D : DiamondSystem)
    (hdom : D.r0 * D.q < D.p0 * D.s)
    (hcL : D.cL = 0) (hcR : 1 ≤ D.cR)
    (_hcB_ne : D.cB ≠ 0) (hcT_ne : D.cT ≠ 0) : False := by
  rcases D.cL_zero_extract hcL with ⟨hqs', hβs, hαq, u_L, w, huL1, hw0, hDL_eq, hdL4_eq, hdL3_eq, hbezL, _, _⟩
  have hqs : Int.gcd D.q D.s = 1 := by rwa [Int.gcd_comm]
  change D.DL = u_L * D.s at hDL_eq
  change D.dL4 = D.β * u_L at hdL4_eq
  change D.dL3 = (D.s - D.β) * u_L at hdL3_eq
  change D.α * u_L - 1 = w * D.q at hbezL
  have hα'1 : 1 ≤ D.q - D.α := by have h := D.hα2; dsimp [α] at h ⊢; omega
  have hα'2 : D.q - D.α ≤ D.q - 1 := by have h := D.hα1; dsimp [α] at h ⊢; omega
  have hα'q : Int.gcd (D.q - D.α) D.q = 1 := gcd_sub_left hαq
  have hbezL' : (D.q - D.α) * u_L + 1 = (u_L - w) * D.q := by linarith
  have hw'1 : 1 ≤ u_L - w := by nlinarith [hα'1, huL1, D.hq]
  rcases D.hJ_extract with ⟨JB, JT, _, _, hJB1, hJT1, _, _, _, _, _, _, hJcsum, hJsum⟩
  rcases D.hK_extract with ⟨KL, KR, _, _, hKL1, hKR1, hdK1, hdK2, hKL_u, hKR_u, _, _, hKcsum, hKsum⟩
  have hcT_neg : D.cT ≤ -1 := by
    by_contra hnn; push Not at hnn
    have hT1 : 1 ≤ D.cT := by omega
    have h1 : D.DR < D.DT := by nlinarith only [D.hBT_pos (by omega), hT1, D.hDR_pos]
    have h2 : D.DT < D.DR := by nlinarith only [D.hBR_pos (by omega), hcR, D.hDT_pos]
    omega
  have hs_ne3_of : D.q = 2 * D.α - 1 → D.s ≠ 3 := by
    intro hq_odd hs3
    have hr01 : D.r0 = 1 := by have := D.hr0_pos; dsimp [r0] at *; omega
    have hp_bd : D.q < 3 * D.p ∧ 3 * D.p < 2 * D.q := by
      have := hdom; rw [hs3, hr01] at this; dsimp [p0] at this; constructor <;> omega
    have hm1' : D.m = 1 := by dsimp [α] at *; nlinarith [D.hα1, D.hα2]
    have : 3 * D.q = 6 * D.p - 1 := by dsimp [α] at hq_odd; rw [hs3, hm1'] at hq_odd; linarith
    omega
  by_cases hsum_neg : D.cB + D.cT ≤ -1
  · -- Case IV.A: cL = 0, cR ≥ 1, cB + cT ≤ -1
    have hM1 : 1 ≤ -(D.cB + D.cT) := by omega
    have hsum_lt : (-(D.cB + D.cT)) * D.DL < D.DB + D.DT := by
      by_cases hcB_neg : D.cB ≤ -1
      · linarith only [D.hBB_neg (by omega), D.hBT_neg (by omega)]
      · have hBT := D.hBT_neg (by omega)
        nlinarith only [hBT, hcB_neg, D.hDL_pos, D.hDB_pos]
    have hM_lt : ((D.q - (D.q - D.α)) * KR - (D.q - D.α) * KL) * u_L < KR + KL := by
      have : (D.q - (D.q - D.α)) * KR - (D.q - D.α) * KL = -(D.cB + D.cT) := by linarith
      rw [this]; nlinarith [D.hs]
    rcases master_lemma_7_0 D.q (D.q - D.α) u_L (u_L - w) KR KL D.hq hα'1 hα'2 hα'q huL1 hw'1 hbezL'
      hKR1 hKL1 ⟨by omega, by omega⟩ (by linarith) hM_lt with ⟨hKL_eq', huL2, hq_eq⟩
    rw [huL2] at hDL_eq hdL3_eq hdL4_eq
    have hq_odd : D.q = 2 * D.α - 1 := by linarith [hq_eq]
    have hK_ge : D.q - D.α + 1 ≤ KR := by
      set α' := D.q - D.α
      have h1 : (D.q - α') * KR - α' * KL = -(D.cB + D.cT) := by linarith
      have hq_α' : D.q - α' = α' + 1 := by linarith [hq_eq]
      rw [hq_α', hKL_eq'] at h1
      have h2 : KR - α' = -(D.cB + D.cT) := by linarith [h1]
      linarith [h2, hM1]
    have hDT_ge : D.q * D.s ≤ 2 * D.DT := by
      have : (D.q + 2) * D.s ≤ D.DB + D.DT := by nlinarith only [hKsum, hK_ge, hKL_eq', hq_eq, D.hs]
      linarith [D.hDBT_diff.2]
    have hDT_lt_DR : D.DT < D.DR := by nlinarith [D.hBR_pos (by omega), D.hDT_pos]
    have hDR_le : D.DR ≤ 2 * D.s + 2 * D.q := by linarith [D.hDLR_diff.1]
    have hhyper19 : (D.q - 4) * (D.s - 4) < 19 := by nlinarith only [hDT_ge, hDT_lt_DR, hDR_le, D.hq, D.hs]
    have hhyper27 : (D.q - 6) * (D.s - 4) < 27 := by nlinarith only [hhyper19, D.hq, D.hs]
    have hDL_lb : 2 * D.q * (D.n + 1) ≤ D.MV * (2 * D.s + 2 * D.q) := by
      have hadd := add_le_add D.hL3_lb D.hL4_lb
      have hrew : D.MV * (D.dL3 + D.q) + D.MV * (D.dL4 + D.q) = D.MV * (D.DL + 2 * D.q) := by
        dsimp [DL]; ring
      rw [hrew, hDL_eq] at hadd; linarith
    have hs_ne3 := hs_ne3_of hq_odd
    have hs_ne4 : D.s ≠ 4 := by
      intro hs4
      have hr01 : D.r0 = 1 := by
        have h2 := D.hcop_rs; rw [hs4] at h2
        have : D.r = 1 ∨ D.r = 3 := by
          have : D.r = 1 ∨ D.r = 2 ∨ D.r = 3 := by have := D.hr1; have := D.hr2; rw [hs4] at *; omega
          rcases this with h | h | h; exact Or.inl h; exfalso; rw [h] at h2; norm_num at h2; exact Or.inr h
        rcases this with h | h <;> (dsimp [r0]; omega)
      have hMH3 : D.MH = 3 := by linarith [D.hMH_r0]
      by_cases hq3 : D.q = 3
      · have hMV2 : D.MV = 2 := by dsimp [MV]; have := D.hp1; have := D.hp2; rw [hq3] at *; omega
        have hn3 : D.n ≤ 3 := by rw [hq3, hs4, hMV2] at hDL_lb; omega
        have hKL3 : 3 ≤ KL := by omega
        nlinarith only [hKL_u, hMH3, hKL3, hn3]
      · have hq5 : 5 ≤ D.q := by omega
        have hm12 : D.m = 1 ∨ D.m = 2 := by
          have hdom' := hdom; rw [hs4, hr01] at hdom'; dsimp [p0] at hdom'
          have hp_l : D.q < 4 * D.p := by
            have := min_le_left D.p (D.q - D.p); nlinarith only [hdom', this]
          have hp_u : 4 * D.p < 3 * D.q := by
            have := min_le_right D.p (D.q - D.p); nlinarith only [hdom', this]
          have hα1' := D.hα1; have hα2' := D.hα2
          rw [hs4] at hα1' hα2'
          have hm1 : 1 ≤ D.m := by nlinarith only [hp_l, hα2', D.hq]
          have hm2 : D.m ≤ 2 := by nlinarith only [hp_u, hα1', D.hq]
          omega
        have h8MV : 8 * D.MV ≤ 5 * D.q + 1 := by
          rcases hm12 with hm | hm
          · have hqp : 3 * D.q = 8 * D.p - 1 := by dsimp [α] at hq_odd; rw [hs4, hm] at hq_odd; linarith only [hq_odd]
            dsimp [MV]; rw [max_def]; split_ifs <;> linarith only [hqp, D.hq]
          · have hqp : 5 * D.q = 8 * D.p - 1 := by dsimp [α] at hq_odd; rw [hs4, hm] at hq_odd; linarith only [hq_odd]
            dsimp [MV]; rw [max_def]; split_ifs <;> linarith only [hqp, D.hq]
        have h3q : 3 * D.q ≤ 4 * D.n - 7 := by
          nlinarith only [hKL_u, hK_ge, hKL_eq', hq_eq, hMH3, hq5]
        have hDL_lb' : 8 * D.q * (D.n + 1) ≤ (5 * D.q + 1) * (D.q + 4) := by
          have hadd := add_le_add D.hL3_lb D.hL4_lb
          have hrew : D.MV * (D.dL3 + D.q) + D.MV * (D.dL4 + D.q) = D.MV * (D.DL + 2 * D.q) := by
            dsimp [DL]; ring
          rw [hrew, hDL_eq, hs4] at hadd
          have h2 : 2 * D.q * (D.n + 1) ≤ D.MV * (8 + 2 * D.q) := by linarith only [hadd]
          nlinarith only [h2, h8MV, hq5]
        nlinarith only [h3q, hDL_lb', hq5, D.hn]
    have hs5 : 5 ≤ D.s := by have := D.hs; omega
    have hq3_s5 : D.q = 3 → D.s ≤ 5 := by
      intro hq3
      have hMV2 : D.MV = 2 := by dsimp [MV]; have := D.hp1; have := D.hp2; rw [hq3] at *; rw [max_def]; split_ifs <;> omega
      have hMH_lb : 2 * D.s < 3 * D.MH := by
        have hp0_1 : D.p0 = 1 := by dsimp [p0]; have := D.hp1; have := D.hp2; rw [hq3] at *; rw [min_def]; split_ifs <;> omega
        have : 3 * D.r0 < D.s := by rw [hq3, hp0_1] at hdom; linarith only [hdom]
        linarith only [this, D.hMH_r0]
      have h5MH : 5 * D.MH ≤ 4 * D.n + 2 := by
        nlinarith only [hKL_u, hKR_u, hq3, hK_ge, hKL_eq', hq_eq, D.hMH_pos]
      have hDL' : 6 * (D.n + 1) ≤ 2 * (2 * D.s + 6) := by rw [hq3, hMV2] at hDL_lb; exact hDL_lb
      have hs8 : D.s ≤ 8 := by linarith only [hMH_lb, h5MH, hDL']
      have : D.s = 5 ∨ D.s = 6 ∨ D.s = 7 ∨ D.s = 8 := by omega
      rcases this with hs | hs | hs | hs <;> (rw [hs] at hMH_lb hDL'; omega)
    have hq_le32 : D.q ≤ 32 := by nlinarith only [hhyper27, hs5, D.hq]
    have hs_bd : D.s ≤ (if D.q = 3 then 5 else if D.q = 5 then 20 else 30) := by
      split_ifs with hq3 hq5
      · exact hq3_s5 hq3
      · exfalso
        have hKL4 : 4 ≤ KL := by linarith only [hq5, hK_ge, hKL_eq', hq_eq]
        have h4MH : 4 * D.MH ≤ 2 * D.n + 1 := by nlinarith only [hKL_u, hKL4, D.hMH_pos]
        have hp0_12 : D.p0 = 1 ∨ D.p0 = 2 := by
          have h1 := D.hp0_pos; have h3 := min_le_left D.p (D.q - D.p); have h4 := min_le_right D.p (D.q - D.p)
          change D.p0 ≤ D.p at h3; change D.p0 ≤ D.q - D.p at h4; omega
        rcases hp0_12 with hp1 | hp2
        · have hMV4 : D.MV = 4 := by linarith only [D.hMV_p0, hq5, hp1]
          have hMH_lb : 4 * D.s < 5 * D.MH := by
            have h1 : 5 * D.r0 < D.s := by rw [hq5, hp1] at hdom; linarith only [hdom]
            linarith only [h1, D.hMH_r0]
          have hDL' : 10 * (D.n + 1) ≤ 8 * D.s + 40 := by rw [hq5, hMV4] at hDL_lb; linarith only [hDL_lb]
          linarith only [hMH_lb, h4MH, hDL', hs5]
        · have hMV3 : D.MV = 3 := by linarith only [D.hMV_p0, hq5, hp2]
          have hMH_lb : 3 * D.s < 5 * D.MH := by
            have h1 : 5 * D.r0 < 2 * D.s := by rw [hq5, hp2] at hdom; linarith only [hdom]
            linarith only [h1, D.hMH_r0]
          have hDL' : 10 * (D.n + 1) ≤ 6 * D.s + 30 := by rw [hq5, hMV3] at hDL_lb; linarith only [hDL_lb]
          linarith only [hMH_lb, h4MH, hDL', hs5]
      · have hq7 : 7 ≤ D.q := by omega
        nlinarith only [hhyper27, hq7, hs5]
    have hn_le61 : D.n ≤ 61 := by
      have : D.MV < D.q := by linarith only [D.hMV_p0, D.hp0_pos]
      have hn_lt : D.n < D.q + D.s - 1 := by nlinarith only [this, hDL_lb, D.hq, D.hs]
      by_cases hq3 : D.q = 3
      · have := hq3_s5 hq3; omega
      · have hq5 : 5 ≤ D.q := by omega
        have : D.q ≤ 22 ∧ D.s ≤ 22 := by constructor <;> nlinarith only [hhyper19, hq5, hs5]
        omega
    exact apply_cert_cL0 D hdom hqs hq_odd (by rw [hdL3_eq]; ring) (by rw [hdL4_eq]; ring) hhyper27 hq_le32 (by omega) hs_bd hn_le61
  · -- Case IV.B: cL = 0, cR ≥ 1, cB ≥ 1, cT ≤ -1
    have hcB_pos : 1 ≤ D.cB := by omega
    have hchain1 : D.DL < D.DT := by nlinarith only [D.hBT_neg (by omega), hcT_neg, D.hDL_pos]
    have hchain2 : D.DT < D.DR := by nlinarith only [D.hBR_pos hcR, hcR, D.hDT_pos]
    have hchain3 : D.DR < D.DB := by nlinarith only [D.hBB_pos hcB_pos, hcB_pos, D.hDR_pos]
    have hα_ge2 : 2 ≤ D.α := by
      by_contra hlt; have hα1' : D.α = 1 := by have := D.hα1; omega
      have h1 : D.s * D.cT = (D.q - 2) * D.dT1 - (D.dT2 - D.dT1) := by
        have := D.hcT_eq; rw [hα1'] at this; dsimp [DT] at this; linarith only [this]
      nlinarith only [h1, hcT_neg, D.hdT_diff, D.hdT1_ge2, D.hq, D.hs]
    have huL_ge2 : 2 ≤ u_L := by
      by_contra hlt; have : u_L = 1 := by omega
      rw [this, mul_one] at hbezL
      have hα2' : D.α ≤ D.q - 1 := D.hα2
      by_cases hw_pos : 1 ≤ w <;> nlinarith only [hbezL, D.hq, hα2', hα_ge2, hw0, hw_pos]
    have hcR_eq1 : D.cR = 1 := by
      by_contra hne; have hcR2 : 2 ≤ D.cR := by omega
      have h2DT_DR : 2 * D.DT < D.DR := by nlinarith only [D.hBR_pos hcR, hcR2, D.hDT_pos]
      have huL1' : u_L = 1 := by nlinarith only [h2DT_DR, hchain3, D.hDBT_diff.2, hDL_eq, hchain1, D.hs, huL1]
      omega
    have hcB_eq1 : D.cB = 1 := by
      by_contra hne; have hcB2 : 2 ≤ D.cB := by omega
      have h1 : D.cB * D.DR < D.DB := D.hBB_pos hcB_pos
      have h2 : D.DB - D.DT ≤ 2 * D.s := D.hDBT_diff.2
      nlinarith only [h1, h2, hcB2, hchain1, hchain2, hDL_eq, huL_ge2, D.hs, D.hDR_pos]
    have hcT_eq_m1 : D.cT = -1 := by omega
    have hsum0 : D.q * KL = D.α * (KL + KR) := by
      have : (D.q - D.α) * KL - D.α * KR = 0 := by linarith only [hKcsum, hcB_eq1, hcT_eq_m1]
      linarith only [this]
    have hqdvd : D.q ∣ KL + KR := dvd_of_cop_mul_dvd hαq ⟨KL, by linarith only [hsum0]⟩
    rcases hqdvd with ⟨v, hv⟩
    have hv1 : 1 ≤ v := by nlinarith only [hv, hKL1, hKR1, D.hq]
    have hKL_eq_v : KL = v * D.α := by
      have : D.q * KL = D.q * (v * D.α) := by rw [hsum0, hv]; ring
      exact mul_left_cancel₀ (by linarith only [D.hq]) this
    have hKR_eq_v : KR = v * (D.q - D.α) := by rw [hKL_eq_v] at hv; linarith only [hv]
    have hne_q2α : D.q ≠ 2 * D.α := by
      intro h2
      rcases Int.isCoprime_iff_gcd_eq_one.mpr hαq with ⟨x, y, hxy⟩
      have : D.α ∣ 1 := ⟨x + 2 * y, by rw [h2] at hxy; linear_combination hxy.symm⟩
      have := Int.le_of_dvd (by norm_num) this
      linarith only [this, h2, D.hq, D.hα1]
    have hv_eq1 : v = 1 := by
      have hbd : -1 ≤ v * (2 * D.α - D.q) ∧ v * (2 * D.α - D.q) ≤ 1 := by
        have heq : v * (2 * D.α - D.q) = KL - KR := by rw [hKL_eq_v, hKR_eq_v]; ring
        rw [heq]; exact ⟨hdK1, hdK2⟩
      by_contra hne
      have hv2 : 2 ≤ v := by omega
      have habs : 2 * D.α - D.q ≥ 1 ∨ 2 * D.α - D.q ≤ -1 := by omega
      rcases habs with h | h <;> nlinarith only [hbd.1, hbd.2, hv2, h]
    rw [hv_eq1] at hKL_eq_v hKR_eq_v hv
    have hq_2α : D.q = 2 * D.α - 1 ∨ D.q = 2 * D.α + 1 := by omega
    have huL_lt : 2 * u_L < D.q := by
      have : 2 * D.DL < D.DB + D.DT := by linarith only [hchain1, hchain2, hchain3]
      nlinarith only [this, hDL_eq, hKsum, hv, D.hs]
    have hq_odd : D.q = 2 * D.α - 1 := by
      rcases hq_2α with h | h
      · exact h
      · exfalso
        have hdvd_u : D.q ∣ u_L - (D.q - 2) := dvd_of_cop_mul_dvd hαq ⟨w - D.α + 1, by linear_combination hbezL - h⟩
        rcases hdvd_u with ⟨ku, hku⟩
        have : u_L = D.q - 2 := by
          have hku0 : ku = 0 := by
            by_cases h1 : 1 ≤ ku
            · nlinarith only [hku, huL_lt, D.hq, h1]
            · by_cases h2 : ku ≤ -1
              · nlinarith only [hku, huL1, D.hq, h2]
              · omega
          rw [hku0, mul_zero] at hku; linarith only [hku]
        omega
    have hdvd_u : D.q ∣ u_L - 2 := dvd_of_cop_mul_dvd hαq ⟨w - 1, by linear_combination hbezL + hq_odd⟩
    rcases hdvd_u with ⟨ku, hku⟩
    have huL2 : u_L = 2 := by
      have hku0 : ku = 0 := by
        by_cases h1 : 1 ≤ ku
        · nlinarith only [hku, huL_lt, D.hq, h1]
        · by_cases h2 : ku ≤ -1
          · nlinarith only [hku, huL1, D.hq, h2]
          · omega
      rw [hku0, mul_zero] at hku; linarith only [hku]
    rw [huL2] at hDL_eq hdL3_eq hdL4_eq
    have hDT_lb : (D.q - 2) * D.s ≤ 2 * D.DT := by
      have hsum : D.DB + D.DT = D.q * D.s := by rw [hKsum, hv, mul_one]
      nlinarith only [hsum, D.hDBT_diff.2, D.hs]
    have hDT_le : D.DT ≤ 2 * D.s + 2 * D.q := by linarith only [hchain2, D.hDLR_diff.1, hDL_eq]
    have hhyper : (D.q - 6) * (D.s - 4) < 27 := by nlinarith only [hDT_lb, hDT_le, D.hq, D.hs]
    have hDL_lb : 2 * D.q * (D.n + 1) ≤ D.MV * (2 * D.s + 2 * D.q) := by
      have hadd := add_le_add D.hL3_lb D.hL4_lb
      have hrew : D.MV * (D.dL3 + D.q) + D.MV * (D.dL4 + D.q) = D.MV * (D.DL + 2 * D.q) := by
        dsimp [DL]; ring
      rw [hrew, hDL_eq] at hadd; linarith only [hadd]
    have hs_ne3 := hs_ne3_of hq_odd
    have hs4 : 4 ≤ D.s := by have := D.hs; omega
    have hq_ne3 : D.q ≠ 3 := by intro hq3; rw [huL2, hq3] at huL_lt; omega
    have hq5 : 5 ≤ D.q := by have := D.hq; omega
    have hq5_s20 : D.q = 5 → D.s ≤ 20 := by
      intro hq5'
      by_contra hs21; push Not at hs21
      have hα3 : D.α = 3 := by omega
      have hDB_lb : 3 * D.s - 10 ≤ D.DB := by
        rw [hv, mul_one, hq5'] at hKsum; linarith only [hKsum, hDT_le, hq5']
      have hDB_up : D.MH * (3 * D.s - 10) ≤ 2 * D.s * (D.n + 1) := by
        have h1 : D.MH * D.DB ≤ 2 * D.s * (D.n + 1) := by dsimp [DB]; linarith only [D.hB1_up, D.hB2_up]
        nlinarith only [h1, hDB_lb, D.hMH_pos]
      have hp0_12 : D.p0 = 1 ∨ D.p0 = 2 := by
        have h1 := D.hp0_pos; have h3 := min_le_left D.p (D.q - D.p); have h4 := min_le_right D.p (D.q - D.p)
        change D.p0 ≤ D.p at h3; change D.p0 ≤ D.q - D.p at h4; omega
      rcases hp0_12 with hp1 | hp2
      · have hMV4 : D.MV = 4 := by linarith only [D.hMV_p0, hq5', hp1]
        have hMH_lb : 4 * D.s < 5 * D.MH := by
          have h1 : 5 * D.r0 < D.s := by rw [hq5', hp1] at hdom; linarith only [hdom]
          linarith only [h1, D.hMH_r0]
        have hDL' : 5 * D.n ≤ 4 * D.s + 15 := by rw [hq5', hMV4] at hDL_lb; linarith only [hDL_lb]
        nlinarith only [hDB_up, hMH_lb, hDL', hs21]
      · have hMV3 : D.MV = 3 := by linarith only [D.hMV_p0, hq5', hp2]
        have hMH_lb : 3 * D.s < 5 * D.MH := by
          have h1 : 5 * D.r0 < 2 * D.s := by rw [hq5', hp2] at hdom; linarith only [hdom]
          linarith only [h1, D.hMH_r0]
        have hDL' : 5 * D.n ≤ 3 * D.s + 10 := by rw [hq5', hMV3] at hDL_lb; linarith only [hDL_lb]
        nlinarith only [hDB_up, hMH_lb, hDL', hs21]
    have hs4_q16 : D.s = 4 → D.q ≤ 16 := by
      intro hs4'
      have hβ13 : D.β = 1 ∨ D.β = 3 := by
        have hcop' := hβs; rw [hs4'] at hcop'
        have : D.β = 1 ∨ D.β = 2 ∨ D.β = 3 := by
          have hβ1 : 1 ≤ D.β := D.hβ1; have hβ2 : D.β ≤ D.s - 1 := D.hβ2; rw [hs4'] at *; omega
        rcases this with h | h | h; exact Or.inl h; exfalso; rw [h] at hcop'; norm_num at hcop'; exact Or.inr h
      rcases hβ13 with hβ1 | hβ3
      · have h3J : 3 * JB - JT = 1 := by rw [hcL, hcR_eq1, hs4', hβ1] at hJcsum; linarith only [hJcsum]
        have hDR_eq : D.DR = 3 * D.q - 8 := by
          have hJB1' : JB = 1 := by omega
          have hJT2' : JT = 2 := by omega
          rw [hJB1', hJT2'] at hJsum; linarith only [hJsum, hDL_eq, hs4']
        linarith only [D.hDLR_diff.1, hDL_eq, hDR_eq, hs4']
      · exfalso; rw [hcL, hcR_eq1, hs4', hβ3] at hJcsum; omega
    have hq_le32 : D.q ≤ 32 := by
      by_cases hs4' : D.s = 4; · linarith only [hs4_q16 hs4']
      have hs5 : 5 ≤ D.s := by omega
      nlinarith only [hhyper, hs5, D.hq]
    have hs_bd : D.s ≤ (if D.q = 3 then 5 else if D.q = 5 then 20 else 30) := by
      split_ifs with hq3 hq5'
      · omega
      · exact hq5_s20 hq5'
      · have hq7 : 7 ≤ D.q := by omega
        nlinarith only [hhyper, hq7, D.hs]
    have hn_le61 : D.n ≤ 61 := by
      have : D.MV < D.q := by linarith only [D.hMV_p0, D.hp0_pos]
      have hn_lt : D.n < D.q + D.s - 1 := by nlinarith only [this, hDL_lb, D.hq, D.hs]
      by_cases hq5' : D.q = 5
      · have := hq5_s20 hq5'; omega
      · have hq7 : 7 ≤ D.q := by omega
        have hs30 : D.s ≤ 30 := by nlinarith only [hhyper, hq7, D.hs]
        omega
    exact apply_cert_cL0 D hdom hqs hq_odd (by rw [hdL3_eq]; ring) (by rw [hdL4_eq]; ring) hhyper hq_le32 hs4 hs_bd hn_le61

theorem diamond_system_impossible (D : DiamondSystem) (hdom : D.r0 * D.q < D.p0 * D.s) : False := by
  have hc := bipartite_cycle_zero D.DL D.DR D.DB D.DT D.cL D.cR D.cB D.cT
    D.hDL_pos D.hDR_pos D.hDB_pos D.hDT_pos
    D.hBBox_L_pos D.hBBox_L_neg D.hBBox_R_pos D.hBBox_R_neg
    D.hBBox_B_pos D.hBBox_B_neg D.hBBox_T_pos D.hBBox_T_neg
  by_cases hBT0 : D.cB = 0 ∧ D.cT = 0
  · exact case_I_impossible D hBT0.1 hBT0.2
  by_cases hLR0 : D.cL = 0 ∧ D.cR = 0
  · exact case_I_impossible D.swapXY hLR0.1 hLR0.2
  by_cases hcT0 : D.cT = 0
  · have hcB_ne : D.cB ≠ 0 := fun h => hBT0 ⟨h, hcT0⟩
    by_cases hcB_pos : 1 ≤ D.cB
    · exact case_III_impossible D hdom hcT0 hcB_pos (by tauto)
    · rcases D.flipX_c with ⟨hL', hR', hB', hT'⟩
      exact case_III_impossible D.flipX (D.flipX_dom hdom) (by omega) (by omega) (by rw [hL', hR']; tauto)
  by_cases hcB0 : D.cB = 0
  · rcases D.flipY_c with ⟨hL', hR', hB', hT'⟩
    by_cases hcB'_pos : 1 ≤ D.flipY.cB
    · exact case_III_impossible D.flipY (D.flipY_dom hdom) (by omega) hcB'_pos (by omega)
    · rcases D.flipY.flipX_c with ⟨hL'', hR'', hB'', hT''⟩
      exact case_III_impossible D.flipY.flipX (D.flipY.flipX_dom (D.flipY_dom hdom))
        (by omega) (by omega) (by omega)
  by_cases hcL0 : D.cL = 0
  · have hcR_ne : D.cR ≠ 0 := fun h => hLR0 ⟨hcL0, h⟩
    by_cases hcR_pos : 1 ≤ D.cR
    · exact case_IV_impossible D hdom hcL0 hcR_pos hcB0 hcT0
    · rcases D.flipY_c with ⟨hL', hR', hB', hT'⟩
      exact case_IV_impossible D.flipY (D.flipY_dom hdom) (by omega) (by omega) (by omega) (by omega)
  · have hcR0 : D.cR = 0 := by omega
    rcases D.flipX_c with ⟨hL', hR', hB', hT'⟩
    by_cases hcR'_pos : 1 ≤ D.flipX.cR
    · exact case_IV_impossible D.flipX (D.flipX_dom hdom) (by omega) hcR'_pos (by omega) (by omega)
    · rcases D.flipX.flipY_c with ⟨hL'', hR'', hB'', hT''⟩
      exact case_IV_impossible D.flipX.flipY (D.flipX.flipY_dom (D.flipX_dom hdom))
        (by omega) (by omega) (by omega) (by omega)

end DiamondSystem

end OEIS_A337641_Lemma7


namespace OEIS_A337641_FinalClose

open OMA.S_oeis_a337641
open OEIS_A337641_Geom
open OEIS_A337641_Diamond
open OEIS_A337641_Extract
open OEIS_A337641_Bridge
open OEIS_A337641_Final
open OEIS_A337641_Close
open OEIS_A337641_Lemma7
open scoped Classical

noncomputable section

lemma EmptyQuadV.vL_vR_formulas {n : ℕ} (Q : EmptyQuadV n) {p q k : ℤ}
    (hq : 1 ≤ q)
    (h1 : (Q.b₁ - Q.a₁) * p + Q.a₁ * q = k + 1)
    (h2 : (Q.b₂ - Q.a₂) * p + Q.a₂ * q = k)
    (h4 : (Q.b₄ - Q.a₄) * p + k = Q.b₄ * q)
    (h3 : (Q.b₃ - Q.a₃) * p + (k + 1) = Q.b₃ * q) :
    let dL3 := Q.b₁ - Q.a₁
    let dL4 := Q.b₄ - Q.a₄
    let dR3 := Q.b₂ - Q.a₂
    let dR4 := Q.b₃ - Q.a₃
    Q.xL = ((p * (dL3 + dL4) - 1 : ℤ) : ℝ) / ((q * (dL3 + dL4) : ℤ) : ℝ) ∧
    Q.yL = ((k * (dL3 + dL4) + dL4 : ℤ) : ℝ) / ((q * (dL3 + dL4) : ℤ) : ℝ) ∧
    Q.xR = ((p * (dR3 + dR4) + 1 : ℤ) : ℝ) / ((q * (dR3 + dR4) : ℤ) : ℝ) ∧
    Q.yR = ((k * (dR3 + dR4) + dR3 : ℤ) : ℝ) / ((q * (dR3 + dR4) : ℤ) : ℝ) ∧
    q * (Q.b₁ * Q.b₄ - Q.a₁ * Q.a₄) = k * (dL3 + dL4) + dL4 ∧
    q * (Q.b₂ * Q.b₃ - Q.a₂ * Q.a₃) = k * (dR3 + dR4) + dR3 := by
  intro dL3 dL4 dR3 dR4
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hd := Q.den_pos
  have hdenL : ((dL3 + dL4 : ℤ) : ℝ) ≠ 0 := by
    have h := ne_of_gt hd.2.2.1
    have heq : (Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) = dL3 + dL4 := by dsimp [dL3, dL4]; ring
    rw [heq] at h; exact h
  have hdenR : ((dR3 + dR4 : ℤ) : ℝ) ≠ 0 := by
    have h := ne_of_gt hd.2.2.2
    have heq : (Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) = dR3 + dR4 := by dsimp [dR3, dR4]; ring
    rw [heq] at h; exact h
  have hxL_int : q * (Q.b₄ - Q.a₁) = p * (dL3 + dL4) - 1 := by
    dsimp [dL3, dL4]; linear_combination -h1 - h4
  have hyL_int : q * (Q.b₁ * Q.b₄ - Q.a₁ * Q.a₄) = k * (dL3 + dL4) + dL4 := by
    dsimp [dL3, dL4]
    have hid : Q.b₁ * Q.b₄ - Q.a₁ * Q.a₄ = (Q.b₁ - Q.a₁) * Q.b₄ + (Q.b₄ - Q.a₄) * Q.a₁ := by ring
    rw [hid]
    linear_combination (Q.b₄ - Q.a₄) * h1 - (Q.b₁ - Q.a₁) * h4
  have hxR_int : q * (Q.b₃ - Q.a₂) = p * (dR3 + dR4) + 1 := by
    dsimp [dR3, dR4]; linear_combination -h2 - h3
  have hyR_int : q * (Q.b₂ * Q.b₃ - Q.a₂ * Q.a₃) = k * (dR3 + dR4) + dR3 := by
    dsimp [dR3, dR4]
    have hid : Q.b₂ * Q.b₃ - Q.a₂ * Q.a₃ = (Q.b₂ - Q.a₂) * Q.b₃ + (Q.b₃ - Q.a₃) * Q.a₂ := by ring
    rw [hid]
    linear_combination (Q.b₃ - Q.a₃) * h2 - (Q.b₂ - Q.a₂) * h3
  have hxL_r : (q : ℝ) * ((Q.b₄ - Q.a₁ : ℤ) : ℝ) = ((p * (dL3 + dL4) - 1 : ℤ) : ℝ) := by exact_mod_cast hxL_int
  have hyL_r : (q : ℝ) * ((Q.b₁ * Q.b₄ - Q.a₁ * Q.a₄ : ℤ) : ℝ) = ((k * (dL3 + dL4) + dL4 : ℤ) : ℝ) := by exact_mod_cast hyL_int
  have hxR_r : (q : ℝ) * ((Q.b₃ - Q.a₂ : ℤ) : ℝ) = ((p * (dR3 + dR4) + 1 : ℤ) : ℝ) := by exact_mod_cast hxR_int
  have hyR_r : (q : ℝ) * ((Q.b₂ * Q.b₃ - Q.a₂ * Q.a₃ : ℤ) : ℝ) = ((k * (dR3 + dR4) + dR3 : ℤ) : ℝ) := by exact_mod_cast hyR_int
  refine ⟨?_, ?_, ?_, ?_, hyL_int, hyR_int⟩
  · unfold EmptyQuadV.xL
    have heq : (Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) = dL3 + dL4 := by dsimp [dL3, dL4]; ring
    rw [heq, Int.cast_mul, ← hxL_r, mul_div_mul_left _ _ hq_ne]
  · unfold EmptyQuadV.yL
    have heq : (Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) = dL3 + dL4 := by dsimp [dL3, dL4]; ring
    rw [heq, Int.cast_mul, ← hyL_r, mul_div_mul_left _ _ hq_ne]
  · unfold EmptyQuadV.xR
    have heq : (Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) = dR3 + dR4 := by dsimp [dR3, dR4]; ring
    rw [heq, Int.cast_mul, ← hxR_r, mul_div_mul_left _ _ hq_ne]
  · unfold EmptyQuadV.yR
    have heq : (Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) = dR3 + dR4 := by dsimp [dR3, dR4]; ring
    rw [heq, Int.cast_mul, ← hyR_r, mul_div_mul_left _ _ hq_ne]

lemma EmptyQuadV.strict_interior_box {n : ℕ} (Q : EmptyQuadV n) {p q k : ℤ}
    (hq : 1 ≤ q)
    (h1 : (Q.b₁ - Q.a₁) * p + Q.a₁ * q = k + 1)
    (h2 : (Q.b₂ - Q.a₂) * p + Q.a₂ * q = k)
    (h4 : (Q.b₄ - Q.a₄) * p + k = Q.b₄ * q)
    (h3 : (Q.b₃ - Q.a₃) * p + (k + 1) = Q.b₃ * q)
    {x y : ℝ}
    (hL3 : y < Q.L3 x) (hR3 : Q.R3 x < y) (hL4 : Q.L4 x < y) (hR4 : y < Q.R4 x) :
    Q.xL < x ∧ x < Q.xR ∧ (k : ℝ) / (q : ℝ) < y ∧ y < ((k + 1 : ℤ) : ℝ) / (q : ℝ) := by
  have hdp := Q.d_pos
  have hd := Q.den_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show (0 : ℤ) < q by omega)
  simp only [EmptyQuadV.L3, EmptyQuadV.R3, EmptyQuadV.L4, EmptyQuadV.R4] at hL3 hR3 hL4 hR4
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- xL < x from L4 x < L3 x
    unfold EmptyQuadV.xL
    rw [div_lt_iff₀ hd.2.2.1]
    have : (((Q.b₄ - Q.a₁) + (Q.b₁ - Q.a₄) : ℤ) : ℝ) = ((Q.b₁ - Q.a₁ : ℤ) : ℝ) + ((Q.b₄ - Q.a₄ : ℤ) : ℝ) := by
      push_cast; ring
    rw [this]; push_cast at hL3 hL4 ⊢; linarith
  · -- x < xR from R3 x < R4 x
    unfold EmptyQuadV.xR
    rw [lt_div_iff₀ hd.2.2.2]
    have : (((Q.b₃ - Q.a₂) + (Q.b₂ - Q.a₃) : ℤ) : ℝ) = ((Q.b₂ - Q.a₂ : ℤ) : ℝ) + ((Q.b₃ - Q.a₃ : ℤ) : ℝ) := by
      push_cast; ring
    rw [this]; push_cast at hR3 hR4 ⊢; linarith
  · -- k / q < y from dL4 * (R3 x < y) + dR3 * (L4 x < y)
    rw [div_lt_iff₀ hq_pos]
    have hcomb : ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * (((Q.b₂ - Q.a₂ : ℤ) : ℝ) * x + (Q.a₂ : ℝ)) +
        ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ((Q.b₄ : ℝ) - ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * x) <
        (((Q.b₄ - Q.a₄ : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ)) * y := by
      nlinarith only [hR3, hL4, hdp.2.1, hdp.2.2.2]
    have hid_z : (Q.b₄ - Q.a₄) * (Q.a₂ * q) + (Q.b₂ - Q.a₂) * (Q.b₄ * q) =
        ((Q.b₄ - Q.a₄) + (Q.b₂ - Q.a₂)) * k := by
      linear_combination (Q.b₄ - Q.a₄) * h2 - (Q.b₂ - Q.a₂) * h4
    have hid_r : ((Q.b₄ - Q.a₄ : ℤ) : ℝ) * ((Q.a₂ : ℝ) * (q : ℝ)) +
        ((Q.b₂ - Q.a₂ : ℤ) : ℝ) * ((Q.b₄ : ℝ) * (q : ℝ)) =
        (((Q.b₄ - Q.a₄ : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ)) * (k : ℝ) := by
      exact_mod_cast hid_z
    have hsum_pos : (0 : ℝ) < ((Q.b₄ - Q.a₄ : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ) := by linarith [hdp.2.1, hdp.2.2.2]
    have hmul : (((Q.b₄ - Q.a₄ : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ)) * (k : ℝ) <
        (((Q.b₄ - Q.a₄ : ℤ) : ℝ) + ((Q.b₂ - Q.a₂ : ℤ) : ℝ)) * (y * (q : ℝ)) := by
      nlinarith only [hcomb, hid_r, hq_pos]
    nlinarith only [hmul, hsum_pos]
  · -- y < (k + 1) / q from dR4 * (y < L3 x) + dL3 * (y < R4 x)
    rw [lt_div_iff₀ hq_pos]
    have hcomb : (((Q.b₃ - Q.a₃ : ℤ) : ℝ) + ((Q.b₁ - Q.a₁ : ℤ) : ℝ)) * y <
        ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * (((Q.b₁ - Q.a₁ : ℤ) : ℝ) * x + (Q.a₁ : ℝ)) +
        ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * ((Q.b₃ : ℝ) - ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * x) := by
      nlinarith only [hL3, hR4, hdp.1, hdp.2.2.1]
    have hid_z : (Q.b₃ - Q.a₃) * (Q.a₁ * q) + (Q.b₁ - Q.a₁) * (Q.b₃ * q) =
        ((Q.b₃ - Q.a₃) + (Q.b₁ - Q.a₁)) * (k + 1) := by
      linear_combination (Q.b₃ - Q.a₃) * h1 - (Q.b₁ - Q.a₁) * h3
    have hid_r : ((Q.b₃ - Q.a₃ : ℤ) : ℝ) * ((Q.a₁ : ℝ) * (q : ℝ)) +
        ((Q.b₁ - Q.a₁ : ℤ) : ℝ) * ((Q.b₃ : ℝ) * (q : ℝ)) =
        (((Q.b₃ - Q.a₃ : ℤ) : ℝ) + ((Q.b₁ - Q.a₁ : ℤ) : ℝ)) * ((k + 1 : ℤ) : ℝ) := by
      exact_mod_cast hid_z
    have hsum_pos : (0 : ℝ) < ((Q.b₃ - Q.a₃ : ℤ) : ℝ) + ((Q.b₁ - Q.a₁ : ℤ) : ℝ) := by linarith [hdp.1, hdp.2.2.1]
    have hmul : (((Q.b₃ - Q.a₃ : ℤ) : ℝ) + ((Q.b₁ - Q.a₁ : ℤ) : ℝ)) * (y * (q : ℝ)) <
        (((Q.b₃ - Q.a₃ : ℤ) : ℝ) + ((Q.b₁ - Q.a₁ : ℤ) : ℝ)) * ((k + 1 : ℤ) : ℝ) := by
      nlinarith only [hcomb, hid_r, hq_pos]
    nlinarith only [hmul, hsum_pos]

lemma bbox_pos_of_real {s D1 D2 u : ℤ} (hs : 0 < s) (hD1 : 0 < D1) (hD2 : 0 < D2)
    (hreal : ((u : ℝ) / ((s * D1 : ℤ) : ℝ)) < (1 : ℝ) / ((s * D2 : ℤ) : ℝ))
    (hu : 0 < u) : u * D2 < D1 := by
  have hsD1 : (0 : ℝ) < ((s * D1 : ℤ) : ℝ) := by exact_mod_cast (show 0 < s * D1 by nlinarith)
  have hsD2 : (0 : ℝ) < ((s * D2 : ℤ) : ℝ) := by exact_mod_cast (show 0 < s * D2 by nlinarith)
  rw [div_lt_div_iff₀ hsD1 hsD2] at hreal
  have hz : u * (s * D2) < 1 * (s * D1) := by exact_mod_cast hreal
  nlinarith

lemma bbox_neg_of_real {s D1 D2 u : ℤ} (hs : 0 < s) (hD1 : 0 < D1) (hD2 : 0 < D2)
    (hreal : -((1 : ℝ) / ((s * D2 : ℤ) : ℝ)) < ((u : ℝ) / ((s * D1 : ℤ) : ℝ)))
    (hu : u < 0) : (-u) * D2 < D1 := by
  have hsD1 : (0 : ℝ) < ((s * D1 : ℤ) : ℝ) := by exact_mod_cast (show 0 < s * D1 by nlinarith)
  have hsD2 : (0 : ℝ) < ((s * D2 : ℤ) : ℝ) := by exact_mod_cast (show 0 < s * D2 by nlinarith)
  have hreal' : ((-u : ℤ) : ℝ) / ((s * D1 : ℤ) : ℝ) < (1 : ℝ) / ((s * D2 : ℤ) : ℝ) := by
    rw [Int.cast_neg, neg_div]; linarith
  rw [div_lt_div_iff₀ hsD1 hsD2] at hreal'
  have hz : (-u) * (s * D2) < 1 * (s * D1) := by exact_mod_cast hreal'
  nlinarith

set_option maxHeartbeats 800000 in

theorem eight_essential_gives_diamond {n : ℕ} (hn : 1 ≤ (n : ℤ)) {p0 : Point}
    (hp0 : p0 ∈ openRegions n) (hpTB1 : p0.2 < p0.1) (hpTB2 : p0.1 + p0.2 < 1)
    (hcard : 8 ≤ (essentialOf (allLinesFinset n) p0).card) :
    ∃ D : DiamondSystem, D.r0 * D.q < D.p0 * D.s := by
  rcases extract_eight_lines hn hp0 hpTB1 hpTB2 hcard with
    ⟨a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, a₅, b₅, a₆, b₆, a₇, b₇, a₈, b₈,
     hL3E, hL3p, hR3E, hR3p, hR4E, hR4p, hL4E, hL4p,
     hB1E, hB1p, hT1E, hT1p, hT2E, hT2p, hB2E, hB2p, hE_eq⟩
  rcases build_quads_and_crossings hn hp0 hpTB1 hpTB2
    hL3E hL3p hR3E hR3p hR4E hR4p hL4E hL4p hB1E hB1p hT1E hT1p hT2E hT2p hB2E hB2p with
    ⟨QV, QH, hQV1a, hQV1b, hQV2a, hQV2b, hQV3a, hQV3b, hQV4a, hQV4b,
     hQH1a, hQH1b, hQH2a, hQH2b, hQH3a, hQH3b, hQH4a, hQH4b,
     hvL_QH, hvR_QH, hvB_QV, hvT_QV⟩
  rcases QV.diamond_structure with
    ⟨p, q, k, hp1, hp_bd, hqp1, hqp_bd, hcop_pq, hk0, hk1,
     hV1, hV2, hV4, hV3, hVmax1, hVmax2, hVmax4, hVmax3⟩
  rcases QH.diamond_structure with
    ⟨r, s, m, hr1, hr_bd, hsr1, hsr_bd, hcop_rs, hm0, hm1,
     hH1, hH2, hH4, hH3, hHmax1, hHmax2, hHmax4, hHmax3⟩
  have hq2 : 2 ≤ q := by omega
  have hs2 : 2 ≤ s := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show (0 : ℤ) < q by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show (0 : ℤ) < s by omega)
  have hVf := EmptyQuadV.vL_vR_formulas QV (by omega) hV1 hV2 hV4 hV3
  have hHf := EmptyQuadV.vL_vR_formulas QH (by omega) hH1 hH2 hH4 hH3
  have hvL_box := EmptyQuadV.strict_interior_box QH (by omega) hH1 hH2 hH4 hH3 hvL_QH.1 hvL_QH.2.1 hvL_QH.2.2.1 hvL_QH.2.2.2
  have hvR_box := EmptyQuadV.strict_interior_box QH (by omega) hH1 hH2 hH4 hH3 hvR_QH.1 hvR_QH.2.1 hvR_QH.2.2.1 hvR_QH.2.2.2
  have hvB_box := EmptyQuadV.strict_interior_box QV (by omega) hV1 hV2 hV4 hV3 hvB_QV.1 hvB_QV.2.1 hvB_QV.2.2.1 hvB_QV.2.2.2
  have hvT_box := EmptyQuadV.strict_interior_box QV (by omega) hV1 hV2 hV4 hV3 hvT_QV.1 hvT_QV.2.1 hvT_QV.2.2.1 hvT_QV.2.2.2
  set dL3 : ℤ := QV.b₁ - QV.a₁
  set dR3 : ℤ := QV.b₂ - QV.a₂
  set dR4 : ℤ := QV.b₃ - QV.a₃
  set dL4 : ℤ := QV.b₄ - QV.a₄
  set dB1 : ℤ := QH.b₁ - QH.a₁
  set dT1 : ℤ := QH.b₂ - QH.a₂
  set dT2 : ℤ := QH.b₃ - QH.a₃
  set dB2 : ℤ := QH.b₄ - QH.a₄
  have hdL3_2 : 2 ≤ dL3 := QV.ha₁.2.2.2.2
  have hdR3_2 : 2 ≤ dR3 := QV.ha₂.2.2.2.2
  have hdR4_2 : 2 ≤ dR4 := QV.ha₃.2.2.2.2
  have hdL4_2 : 2 ≤ dL4 := QV.ha₄.2.2.2.2
  have hdB1_2 : 2 ≤ dB1 := QH.ha₁.2.2.2.2
  have hdT1_2 : 2 ≤ dT1 := QH.ha₂.2.2.2.2
  have hdT2_2 : 2 ≤ dT2 := QH.ha₃.2.2.2.2
  have hdB2_2 : 2 ≤ dB2 := QH.ha₄.2.2.2.2
  have hxL_lt_pq : QV.xL < (p : ℝ) / (q : ℝ) := by
    rw [hVf.1, div_lt_div_iff₀ (by exact_mod_cast (mul_pos (by omega : 0 < q) (by omega : 0 < dL3 + dL4))) hq_pos]
    push_cast; nlinarith only [hq_pos]
  have hpq_lt_xR : (p : ℝ) / (q : ℝ) < QV.xR := by
    rw [hVf.2.2.1, div_lt_div_iff₀ hq_pos (by exact_mod_cast (mul_pos (by omega : 0 < q) (by omega : 0 < dR3 + dR4)))]
    push_cast; nlinarith only [hq_pos]
  have hyB_lt_rs : QH.xL < (r : ℝ) / (s : ℝ) := by
    rw [hHf.1, div_lt_div_iff₀ (by exact_mod_cast (mul_pos (by omega : 0 < s) (by omega : 0 < dB1 + dB2))) hs_pos]
    push_cast; nlinarith only [hs_pos]
  have hrs_lt_yT : (r : ℝ) / (s : ℝ) < QH.xR := by
    rw [hHf.2.2.1, div_lt_div_iff₀ hs_pos (by exact_mod_cast (mul_pos (by omega : 0 < s) (by omega : 0 < dT1 + dT2)))]
    push_cast; nlinarith only [hs_pos]
  have hms_lt_pq : (m : ℝ) / (s : ℝ) < (p : ℝ) / (q : ℝ) := lt_trans hvL_box.2.2.1 hxL_lt_pq
  have hpq_lt_m1s : (p : ℝ) / (q : ℝ) < ((m + 1 : ℤ) : ℝ) / (s : ℝ) := lt_trans hpq_lt_xR hvR_box.2.2.2
  have hkq_lt_rs : (k : ℝ) / (q : ℝ) < (r : ℝ) / (s : ℝ) := lt_trans hvB_box.2.2.1 hyB_lt_rs
  have hrs_lt_k1q : (r : ℝ) / (s : ℝ) < ((k + 1 : ℤ) : ℝ) / (q : ℝ) := lt_trans hrs_lt_yT hvT_box.2.2.2
  have hα1 : 1 ≤ p * s - m * q := by
    rw [div_lt_div_iff₀ hs_pos hq_pos] at hms_lt_pq
    have : m * q < p * s := by exact_mod_cast hms_lt_pq
    omega
  have hα2 : p * s - m * q ≤ q - 1 := by
    rw [div_lt_div_iff₀ hq_pos hs_pos] at hpq_lt_m1s
    have : p * s < (m + 1) * q := by exact_mod_cast hpq_lt_m1s
    linarith
  have hβ1 : 1 ≤ r * q - k * s := by
    rw [div_lt_div_iff₀ hq_pos hs_pos] at hkq_lt_rs
    have : k * s < r * q := by exact_mod_cast hkq_lt_rs
    linarith
  have hβ2 : r * q - k * s ≤ s - 1 := by
    rw [div_lt_div_iff₀ hs_pos hq_pos] at hrs_lt_k1q
    have : r * q < (k + 1) * s := by exact_mod_cast hrs_lt_k1q
    linarith
  have hcenter_TB : (r : ℝ) / (s : ℝ) < (p : ℝ) / (q : ℝ) ∧ (p : ℝ) / (q : ℝ) + (r : ℝ) / (s : ℝ) < 1 := by
    set c : Point := ((p : ℝ) / (q : ℝ), (r : ℝ) / (s : ℝ))
    have hc_L3 : 0 < (AllLine.f3 a₁ b₁).sEval p0 c := by
      simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hL3p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
      rw [← hQV1a, ← hQV1b]
      have h1r : ((dL3 : ℝ) * (p : ℝ) + (QV.a₁ : ℝ) * (q : ℝ)) = ((k + 1 : ℤ) : ℝ) := by exact_mod_cast hV1
      have hsub : ((QV.b₁ - QV.a₁ : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ)) + (QV.a₁ : ℝ) = ((k + 1 : ℤ) : ℝ) / (q : ℝ) := by
        dsimp [dL3] at h1r; field_simp [ne_of_gt hq_pos]; push_cast at h1r ⊢; linarith
      dsimp [c]; linarith
    have hc_R3 : 0 < (AllLine.f3 a₂ b₂).sEval p0 c := by
      simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hR3p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
      rw [← hQV2a, ← hQV2b]
      have h2r : ((dR3 : ℝ) * (p : ℝ) + (QV.a₂ : ℝ) * (q : ℝ)) = (k : ℝ) := by exact_mod_cast hV2
      have hsub : ((QV.b₂ - QV.a₂ : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ)) + (QV.a₂ : ℝ) = (k : ℝ) / (q : ℝ) := by
        dsimp [dR3] at h2r; field_simp [ne_of_gt hq_pos]; push_cast at h2r ⊢; linarith
      dsimp [c]; linarith
    have hc_R4 : 0 < (AllLine.f4 a₃ b₃).sEval p0 c := by
      simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hR4p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
      rw [← hQV3a, ← hQV3b]
      have h3r : ((dR4 : ℝ) * (p : ℝ) + ((k + 1 : ℤ) : ℝ)) = (QV.b₃ : ℝ) * (q : ℝ) := by exact_mod_cast hV3
      have hsub : (QV.b₃ : ℝ) - ((QV.b₃ - QV.a₃ : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ)) = ((k + 1 : ℤ) : ℝ) / (q : ℝ) := by
        dsimp [dR4] at h3r; field_simp [ne_of_gt hq_pos]; push_cast at h3r ⊢; linarith
      dsimp [c]; linarith
    have hc_L4 : 0 < (AllLine.f4 a₄ b₄).sEval p0 c := by
      simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hL4p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
      rw [← hQV4a, ← hQV4b]
      have h4r : ((dL4 : ℝ) * (p : ℝ) + (k : ℝ)) = (QV.b₄ : ℝ) * (q : ℝ) := by exact_mod_cast hV4
      have hsub : (QV.b₄ : ℝ) - ((QV.b₄ - QV.a₄ : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ)) = (k : ℝ) / (q : ℝ) := by
        dsimp [dL4] at h4r; field_simp [ne_of_gt hq_pos]; push_cast at h4r ⊢; linarith
      dsimp [c]; linarith
    have hc_B1 : 0 < (AllLine.f1 a₅ b₅).sEval p0 c := by
      simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hB1p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
      rw [← hQH1a, ← hQH1b]
      have h1r : ((dB1 : ℝ) * (r : ℝ) + (QH.a₁ : ℝ) * (s : ℝ)) = ((m + 1 : ℤ) : ℝ) := by exact_mod_cast hH1
      have hsub : ((QH.b₁ - QH.a₁ : ℤ) : ℝ) * ((r : ℝ) / (s : ℝ)) + (QH.a₁ : ℝ) = ((m + 1 : ℤ) : ℝ) / (s : ℝ) := by
        dsimp [dB1] at h1r; field_simp [ne_of_gt hs_pos]; push_cast at h1r ⊢; linarith
      dsimp [c]; linarith
    have hc_T1 : 0 < (AllLine.f1 a₆ b₆).sEval p0 c := by
      simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hT1p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
      rw [← hQH2a, ← hQH2b]
      have h2r : ((dT1 : ℝ) * (r : ℝ) + (QH.a₂ : ℝ) * (s : ℝ)) = (m : ℝ) := by exact_mod_cast hH2
      have hsub : ((QH.b₂ - QH.a₂ : ℤ) : ℝ) * ((r : ℝ) / (s : ℝ)) + (QH.a₂ : ℝ) = (m : ℝ) / (s : ℝ) := by
        dsimp [dT1] at h2r; field_simp [ne_of_gt hs_pos]; push_cast at h2r ⊢; linarith
      dsimp [c]; linarith
    have hc_T2 : 0 < (AllLine.f2 a₇ b₇).sEval p0 c := by
      simp only [AllLine.sEval, AllLine.sgn, if_neg (not_le_of_gt hT2p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
      rw [← hQH3a, ← hQH3b]
      have h3r : ((dT2 : ℝ) * (r : ℝ) + ((m + 1 : ℤ) : ℝ)) = (QH.b₃ : ℝ) * (s : ℝ) := by exact_mod_cast hH3
      have hsub : (QH.b₃ : ℝ) - ((QH.b₃ - QH.a₃ : ℤ) : ℝ) * ((r : ℝ) / (s : ℝ)) = ((m + 1 : ℤ) : ℝ) / (s : ℝ) := by
        dsimp [dT2] at h3r; field_simp [ne_of_gt hs_pos]; push_cast at h3r ⊢; linarith
      dsimp [c]; linarith
    have hc_B2 : 0 < (AllLine.f2 a₈ b₈).sEval p0 c := by
      simp only [AllLine.sEval, AllLine.sgn, if_pos (le_of_lt hB2p)]; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
      rw [← hQH4a, ← hQH4b]
      have h4r : ((dB2 : ℝ) * (r : ℝ) + (m : ℝ)) = (QH.b₄ : ℝ) * (s : ℝ) := by exact_mod_cast hH4
      have hsub : (QH.b₄ : ℝ) - ((QH.b₄ - QH.a₄ : ℤ) : ℝ) * ((r : ℝ) / (s : ℝ)) = (m : ℝ) / (s : ℝ) := by
        dsimp [dB2] at h4r; field_simp [ne_of_gt hs_pos]; push_cast at h4r ⊢; linarith
      dsimp [c]; linarith
    have hc_allE : ∀ L ∈ essentialOf (allLinesFinset n) p0, 0 < L.sEval p0 c := by
      intro L hL; rw [hE_eq] at hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hK_eq : polyClosed (allLinesFinset n) p0 = polyClosed (essentialOf (allLinesFinset n) p0) p0 :=
      polyClosed_eq_essential (fun _ hL => valid_of_mem_allLinesFinset hL)
        (fun _ hL => AllLine.sEval_pos_self (eval_ne_zero_of_mem_openRegions hp0 hL))
    have hopen_E : IsOpen (polyOpen (essentialOf (allLinesFinset n) p0) p0) := by
      have heq : polyOpen (essentialOf (allLinesFinset n) p0) p0 =
          ⋂ L ∈ essentialOf (allLinesFinset n) p0, {q : Point | 0 < L.sEval p0 q} := by
        ext q; simp [polyOpen]
      rw [heq]; exact isOpen_biInter_finset (fun L _ => isOpen_lt continuous_const (L.continuous_sEval p0))
    have hc_mem_open : c ∈ polyOpen (essentialOf (allLinesFinset n) p0) p0 := hc_allE
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_E c hc_mem_open
    have hK_diag1 : ∀ x ∈ polyClosed (allLinesFinset n) p0, x.2 ≤ x.1 := by
      intro x hx
      have hd1 : AllLine.diag1 ∈ allLinesFinset n :=
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide)))))
      have h := hx .diag1 hd1
      have hp_pos : 0 ≤ AllLine.diag1.eval p0 := by
        simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      simp only [AllLine.sEval, AllLine.sgn, if_pos hp_pos] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      linarith
    have hK_diag2 : ∀ x ∈ polyClosed (allLinesFinset n) p0, x.1 + x.2 ≤ 1 := by
      intro x hx
      have hd2 : AllLine.diag2 ∈ allLinesFinset n :=
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide)))))
      have h := hx .diag2 hd2
      have hp_neg : ¬ 0 ≤ AllLine.diag2.eval p0 := by
        simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]; linarith
      simp only [AllLine.sEval, AllLine.sgn, if_neg hp_neg] at h; simp only [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] at h
      linarith
    have hc1_mem : (c.1, c.2 + δ / 2) ∈ polyClosed (allLinesFinset n) p0 := by
      rw [hK_eq]
      have hmem : (c.1, c.2 + δ / 2) ∈ polyOpen (essentialOf (allLinesFinset n) p0) p0 := by
        apply hball; rw [Metric.mem_ball, Prod.dist_eq]
        simp only [dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
        exact max_lt hδ_pos (half_lt_self hδ_pos)
      exact fun L hL => le_of_lt (hmem L hL)
    have hc2_mem : (c.1 + δ / 2, c.2) ∈ polyClosed (allLinesFinset n) p0 := by
      rw [hK_eq]
      have hmem : (c.1 + δ / 2, c.2) ∈ polyOpen (essentialOf (allLinesFinset n) p0) p0 := by
        apply hball; rw [Metric.mem_ball, Prod.dist_eq]
        simp only [dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
        exact max_lt (half_lt_self hδ_pos) hδ_pos
      exact fun L hL => le_of_lt (hmem L hL)
    have h1 := hK_diag1 _ hc1_mem
    have h2 := hK_diag2 _ hc2_mem
    dsimp [c] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hrq_lt_ps : r * q < p * s := by
    have h := hcenter_TB.1; rw [div_lt_div_iff₀ hs_pos hq_pos] at h; exact_mod_cast h
  have hrq_lt_qps : r * q < (q - p) * s := by
    have h : (r : ℝ) / (s : ℝ) < ((q - p : ℤ) : ℝ) / (q : ℝ) := by
      push_cast; rw [sub_div, div_self (ne_of_gt hq_pos)]; linarith [hcenter_TB.2]
    rw [div_lt_div_iff₀ hs_pos hq_pos] at h; exact_mod_cast h
  have h2r_lt_s : 2 * r < s := by nlinarith only [hrq_lt_ps, hrq_lt_qps, hq2]
  have hs3 : 3 ≤ s := by omega
  have hq3 : 3 ≤ q := by
    by_contra hq_lt
    have hq_eq : q = 2 := by omega
    have hp_eq : p = 1 := by omega
    have hk_eq : k = 0 := by
      by_contra hkne
      have hk1' : k = 1 := by omega
      subst hq_eq; subst hk1'; omega
    subst hq_eq; subst hp_eq; subst hk_eq
    have ha1_bd := QV.ha₁; have ha4_bd := QV.ha₄
    have ha1_eq : QV.a₁ = -(n : ℤ) := by omega
    have hb1_eq : QV.b₁ = (n : ℤ) + 1 := by omega
    have hb4_eq : QV.b₄ = (n : ℤ) := by omega
    have ha4_eq : QV.a₄ = -(n : ℤ) := by omega
    have hvL_eq : QV.xL = ((2 - 0 : ℤ) : ℝ) * QV.yL + (0 : ℝ) := by
      unfold EmptyQuadV.xL EmptyQuadV.yL
      rw [ha1_eq, hb1_eq, ha4_eq, hb4_eq]
      have hden_ne : ((((n : ℤ) - -(n : ℤ)) + (((n : ℤ) + 1) - -(n : ℤ)) : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast (show (n : ℤ) - -(n : ℤ) + (((n : ℤ) + 1) - -(n : ℤ)) ≠ 0 by omega)
      push_cast at hden_ne ⊢; field_simp [hden_ne]; ring
    have hvL_x := QV.x_bounds.2.2.1
    have hvL_y := QV.vL_vR_strict.1
    simp only [EmptyQuadV.L3, EmptyQuadV.R3, EmptyQuadV.L4, EmptyQuadV.R4] at hvL_QH
    exact QH.hempty_F3 0 2 (by omega) (by omega) (by omega) (by omega)
      QV.yL QV.xL hvL_y.1 hvL_y.2.1 hvL_x.1 hvL_x.2
      hvL_QH.1 hvL_QH.2.1 hvL_QH.2.2.1 hvL_QH.2.2.2 (by simpa using hvL_eq)
  have hq_nz : q ≠ 0 := by omega
  have hs_nz : s ≠ 0 := by omega
  set uL : ℤ := s * (QV.b₁ * QV.b₄ - QV.a₁ * QV.a₄) - r * (dL3 + dL4)
  have huL_eq : s * dL4 - (r * q - k * s) * (dL3 + dL4) = q * uL := by
    dsimp [uL]; linear_combination -s * hVf.2.2.2.2.1
  have huL_div : (s * dL4 - (r * q - k * s) * (dL3 + dL4)) / q = uL := by
    rw [huL_eq, Int.mul_ediv_cancel_left _ hq_nz]
  set uR : ℤ := s * (QV.b₂ * QV.b₃ - QV.a₂ * QV.a₃) - r * (dR3 + dR4)
  have huR_eq : s * dR3 - (r * q - k * s) * (dR3 + dR4) = q * uR := by
    dsimp [uR]; linear_combination -s * hVf.2.2.2.2.2
  have huR_div : (s * dR3 - (r * q - k * s) * (dR3 + dR4)) / q = uR := by
    rw [huR_eq, Int.mul_ediv_cancel_left _ hq_nz]
  set uB : ℤ := q * (QH.b₁ * QH.b₄ - QH.a₁ * QH.a₄) - p * (dB1 + dB2)
  have huB_eq : q * dB2 - (p * s - m * q) * (dB1 + dB2) = s * uB := by
    dsimp [uB]; linear_combination -q * hHf.2.2.2.2.1
  have huB_div : (q * dB2 - (p * s - m * q) * (dB1 + dB2)) / s = uB := by
    rw [huB_eq, Int.mul_ediv_cancel_left _ hs_nz]
  set uT : ℤ := q * (QH.b₂ * QH.b₃ - QH.a₂ * QH.a₃) - p * (dT1 + dT2)
  have huT_eq : q * dT1 - (p * s - m * q) * (dT1 + dT2) = s * uT := by
    dsimp [uT]; linear_combination -q * hHf.2.2.2.2.2
  have huT_div : (q * dT1 - (p * s - m * q) * (dT1 + dT2)) / s = uT := by
    rw [huT_eq, Int.mul_ediv_cancel_left _ hs_nz]
  have hyL_sub : QV.yL - (r : ℝ) / (s : ℝ) = (uL : ℝ) / ((s * (dL3 + dL4) : ℤ) : ℝ) := by
    rw [hVf.2.1]
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hD_ne : ((dL3 + dL4 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show dL3 + dL4 ≠ 0 by omega)
    have huL_r : (q : ℝ) * (uL : ℝ) = (s : ℝ) * (dL4 : ℝ) - ((r : ℝ) * (q : ℝ) - (k : ℝ) * (s : ℝ)) * ((dL3 : ℝ) + (dL4 : ℝ)) := by
      exact_mod_cast huL_eq.symm
    push_cast at hD_ne ⊢; field_simp [hq_ne, hs_ne, hD_ne]; linear_combination -huL_r
  have hyR_sub : QV.yR - (r : ℝ) / (s : ℝ) = (uR : ℝ) / ((s * (dR3 + dR4) : ℤ) : ℝ) := by
    rw [hVf.2.2.2.1]
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hD_ne : ((dR3 + dR4 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show dR3 + dR4 ≠ 0 by omega)
    have huR_r : (q : ℝ) * (uR : ℝ) = (s : ℝ) * (dR3 : ℝ) - ((r : ℝ) * (q : ℝ) - (k : ℝ) * (s : ℝ)) * ((dR3 : ℝ) + (dR4 : ℝ)) := by
      exact_mod_cast huR_eq.symm
    push_cast at hD_ne ⊢; field_simp [hq_ne, hs_ne, hD_ne]; linear_combination -huR_r
  have hxB_sub : QH.yL - (p : ℝ) / (q : ℝ) = (uB : ℝ) / ((q * (dB1 + dB2) : ℤ) : ℝ) := by
    rw [hHf.2.1]
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hD_ne : ((dB1 + dB2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show dB1 + dB2 ≠ 0 by omega)
    have huB_r : (s : ℝ) * (uB : ℝ) = (q : ℝ) * (dB2 : ℝ) - ((p : ℝ) * (s : ℝ) - (m : ℝ) * (q : ℝ)) * ((dB1 : ℝ) + (dB2 : ℝ)) := by
      exact_mod_cast huB_eq.symm
    push_cast at hD_ne ⊢; field_simp [hq_ne, hs_ne, hD_ne]; linear_combination -huB_r
  have hxT_sub : QH.yR - (p : ℝ) / (q : ℝ) = (uT : ℝ) / ((q * (dT1 + dT2) : ℤ) : ℝ) := by
    rw [hHf.2.2.2.1]
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hD_ne : ((dT1 + dT2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show dT1 + dT2 ≠ 0 by omega)
    have huT_r : (s : ℝ) * (uT : ℝ) = (q : ℝ) * (dT1 : ℝ) - ((p : ℝ) * (s : ℝ) - (m : ℝ) * (q : ℝ)) * ((dT1 : ℝ) + (dT2 : ℝ)) := by
      exact_mod_cast huT_eq.symm
    push_cast at hD_ne ⊢; field_simp [hq_ne, hs_ne, hD_ne]; linear_combination -huT_r
  have hQH_xR_sub : QH.xR - (r : ℝ) / (s : ℝ) = (1 : ℝ) / ((s * (dT1 + dT2) : ℤ) : ℝ) := by
    rw [hHf.2.2.1]
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hD_ne : ((dT1 + dT2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show dT1 + dT2 ≠ 0 by omega)
    push_cast at hD_ne ⊢; field_simp [hs_ne, hD_ne]; ring
  have hQH_xL_sub : QH.xL - (r : ℝ) / (s : ℝ) = -((1 : ℝ) / ((s * (dB1 + dB2) : ℤ) : ℝ)) := by
    rw [hHf.1]
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hD_ne : ((dB1 + dB2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show dB1 + dB2 ≠ 0 by omega)
    push_cast at hD_ne ⊢; field_simp [hs_ne, hD_ne]; ring
  have hQV_xR_sub : QV.xR - (p : ℝ) / (q : ℝ) = (1 : ℝ) / ((q * (dR3 + dR4) : ℤ) : ℝ) := by
    rw [hVf.2.2.1]
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hD_ne : ((dR3 + dR4 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show dR3 + dR4 ≠ 0 by omega)
    push_cast at hD_ne ⊢; field_simp [hq_ne, hD_ne]; ring
  have hQV_xL_sub : QV.xL - (p : ℝ) / (q : ℝ) = -((1 : ℝ) / ((q * (dL3 + dL4) : ℤ) : ℝ)) := by
    rw [hVf.1]
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hD_ne : ((dL3 + dL4 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show dL3 + dL4 ≠ 0 by omega)
    push_cast at hD_ne ⊢; field_simp [hq_ne, hD_ne]; ring
  have haV1 := QV.ha₁; have haV2 := QV.ha₂; have haV3 := QV.ha₃; have haV4 := QV.ha₄
  have haH1 := QH.ha₁; have haH2 := QH.ha₂; have haH3 := QH.ha₃; have haH4 := QH.ha₄
  let hD : DiamondSystem := {
    n := (n : ℤ), p := p, q := q, k := k, r := r, s := s, m := m,
    dL3 := dL3, dL4 := dL4, dR3 := dR3, dR4 := dR4,
    dB1 := dB1, dB2 := dB2, dT1 := dT1, dT2 := dT2,
    hn := hn, hq := hq3, hp1 := hp1, hp2 := by omega, hcop_pq := hcop_pq, hk0 := hk0, hk1 := hk1,
    hs := hs3, hr1 := hr1, hr2 := by omega, hcop_rs := hcop_rs, hm0 := hm0, hm1 := hm1,
    hα1 := hα1, hα2 := hα2, hβ1 := hβ1, hβ2 := hβ2,
    hdL3_ge2 := hdL3_2, hdL4_ge2 := hdL4_2, hdR3_ge2 := hdR3_2, hdR4_ge2 := hdR4_2,
    hdB1_ge2 := hdB1_2, hdB2_ge2 := hdB2_2, hdT1_ge2 := hdT1_2, hdT2_ge2 := hdT2_2,
    hL3_up1 := by nlinarith only [hV1, haV1.1, hq3],
    hL3_up2 := by
      have : (q - p) * dL3 = QV.b₁ * q - (k + 1) := by dsimp [dL3]; linear_combination -hV1
      nlinarith only [this, haV1.2.2.2, hq3],
    hL3_lo := by
      rcases hVmax1 with h | h
      · left; nlinarith only [h, hV1, hq3]
      · right
        have : (q - p) * dL3 = QV.b₁ * q - (k + 1) := by dsimp [dL3]; linear_combination -hV1
        nlinarith only [h, this, hq3],
    hR3_up1 := by nlinarith only [hV2, haV2.1, hq3],
    hR3_up2 := by
      have : (q - p) * dR3 = QV.b₂ * q - k := by dsimp [dR3]; linear_combination -hV2
      nlinarith only [this, haV2.2.2.2, hq3],
    hR3_lo := by
      rcases hVmax2 with h | h
      · left; nlinarith only [h, hV2, hq3]
      · right
        have : (q - p) * dR3 = QV.b₂ * q - k := by dsimp [dR3]; linear_combination -hV2
        nlinarith only [h, this, hq3],
    hL4_up1 := by
      have : (q - p) * dL4 = k - QV.a₄ * q := by dsimp [dL4]; linear_combination -hV4
      nlinarith only [this, haV4.1, hq3],
    hL4_up2 := by nlinarith only [hV4, haV4.2.2.2, hq3],
    hL4_lo := by
      rcases hVmax4 with h | h
      · left
        have : (q - p) * dL4 = k - QV.a₄ * q := by dsimp [dL4]; linear_combination -hV4
        nlinarith only [h, this, hq3]
      · right; nlinarith only [h, hV4, hq3],
    hR4_up1 := by
      have : (q - p) * dR4 = (k + 1) - QV.a₃ * q := by dsimp [dR4]; linear_combination -hV3
      nlinarith only [this, haV3.1, hq3],
    hR4_up2 := by nlinarith only [hV3, haV3.2.2.2, hq3],
    hR4_lo := by
      rcases hVmax3 with h | h
      · left
        have : (q - p) * dR4 = (k + 1) - QV.a₃ * q := by dsimp [dR4]; linear_combination -hV3
        nlinarith only [h, this, hq3]
      · right; nlinarith only [h, hV3, hq3],
    hB1_up1 := by nlinarith only [hH1, haH1.1, hs3],
    hB1_up2 := by
      have : (s - r) * dB1 = QH.b₁ * s - (m + 1) := by dsimp [dB1]; linear_combination -hH1
      nlinarith only [this, haH1.2.2.2, hs3],
    hB1_lo := by
      rcases hHmax1 with h | h
      · left; nlinarith only [h, hH1, hs3]
      · right
        have : (s - r) * dB1 = QH.b₁ * s - (m + 1) := by dsimp [dB1]; linear_combination -hH1
        nlinarith only [h, this, hs3],
    hT1_up1 := by nlinarith only [hH2, haH2.1, hs3],
    hT1_up2 := by
      have : (s - r) * dT1 = QH.b₂ * s - m := by dsimp [dT1]; linear_combination -hH2
      nlinarith only [this, haH2.2.2.2, hs3],
    hT1_lo := by
      rcases hHmax2 with h | h
      · left; nlinarith only [h, hH2, hs3]
      · right
        have : (s - r) * dT1 = QH.b₂ * s - m := by dsimp [dT1]; linear_combination -hH2
        nlinarith only [h, this, hs3],
    hB2_up1 := by
      have : (s - r) * dB2 = m - QH.a₄ * s := by dsimp [dB2]; linear_combination -hH4
      nlinarith only [this, haH4.1, hs3],
    hB2_up2 := by nlinarith only [hH4, haH4.2.2.2, hs3],
    hB2_lo := by
      rcases hHmax4 with h | h
      · left
        have : (s - r) * dB2 = m - QH.a₄ * s := by dsimp [dB2]; linear_combination -hH4
        nlinarith only [h, this, hs3]
      · right; nlinarith only [h, hH4, hs3],
    hT2_up1 := by
      have : (s - r) * dT2 = (m + 1) - QH.a₃ * s := by dsimp [dT2]; linear_combination -hH3
      nlinarith only [this, haH3.1, hs3],
    hT2_up2 := by nlinarith only [hH3, haH3.2.2.2, hs3],
    hT2_lo := by
      rcases hHmax3 with h | h
      · left
        have : (s - r) * dT2 = (m + 1) - QH.a₃ * s := by dsimp [dT2]; linear_combination -hH3
        nlinarith only [h, this, hs3]
      · right; nlinarith only [h, hH3, hs3],
    hL3_cong := ⟨-QV.a₁, by linarith [hV1]⟩,
    hL4_cong := ⟨QV.b₄, by linarith [hV4]⟩,
    hR3_cong := ⟨-QV.a₂, by linarith [hV2]⟩,
    hR4_cong := ⟨QV.b₃, by linarith [hV3]⟩,
    hB1_cong := ⟨-QH.a₁, by linarith [hH1]⟩,
    hB2_cong := ⟨QH.b₄, by linarith [hH4]⟩,
    hT1_cong := ⟨-QH.a₂, by linarith [hH2]⟩,
    hT2_cong := ⟨QH.b₃, by linarith [hH3]⟩,
    hJB_hi := by
      have h1 : p * (dR3 + dL4) ≤ q * (2 * (n : ℤ) + 1) := by
        nlinarith only [hV2, hV4, haV2.1, haV4.2.2.2, hq3]
      have h2 : (q - p) * (dR3 + dL4) ≤ q * (2 * (n : ℤ) + 1) := by
        have hR : (q - p) * dR3 = QV.b₂ * q - k := by dsimp [dR3]; linear_combination -hV2
        have hL : (q - p) * dL4 = k - QV.a₄ * q := by dsimp [dL4]; linear_combination -hV4
        nlinarith only [hR, hL, haV2.2.2.2, haV4.1, hq3]
      rcases le_total p (q - p) with h | h
      · rw [max_eq_right h]; exact h2
      · rw [max_eq_left h]; exact h1,
    hJT_hi := by
      have h1 : p * (dL3 + dR4) ≤ q * (2 * (n : ℤ) + 1) := by
        nlinarith only [hV1, hV3, haV1.1, haV3.2.2.2, hq3]
      have h2 : (q - p) * (dL3 + dR4) ≤ q * (2 * (n : ℤ) + 1) := by
        have hL : (q - p) * dL3 = QV.b₁ * q - (k + 1) := by dsimp [dL3]; linear_combination -hV1
        have hR : (q - p) * dR4 = (k + 1) - QV.a₃ * q := by dsimp [dR4]; linear_combination -hV3
        nlinarith only [hL, hR, haV1.2.2.2, haV3.1, hq3]
      rcases le_total p (q - p) with h | h
      · rw [max_eq_right h]; exact h2
      · rw [max_eq_left h]; exact h1,
    hKL_hi := by
      have h1 : r * (dT1 + dB2) ≤ s * (2 * (n : ℤ) + 1) := by
        nlinarith only [hH2, hH4, haH2.1, haH4.2.2.2, hs3]
      have h2 : (s - r) * (dT1 + dB2) ≤ s * (2 * (n : ℤ) + 1) := by
        have hT : (s - r) * dT1 = QH.b₂ * s - m := by dsimp [dT1]; linear_combination -hH2
        have hB : (s - r) * dB2 = m - QH.a₄ * s := by dsimp [dB2]; linear_combination -hH4
        nlinarith only [hT, hB, haH2.2.2.2, haH4.1, hs3]
      rcases le_total r (s - r) with h | h
      · rw [max_eq_right h]; exact h2
      · rw [max_eq_left h]; exact h1,
    hKR_hi := by
      have h1 : r * (dB1 + dT2) ≤ s * (2 * (n : ℤ) + 1) := by
        nlinarith only [hH1, hH3, haH1.1, haH3.2.2.2, hs3]
      have h2 : (s - r) * (dB1 + dT2) ≤ s * (2 * (n : ℤ) + 1) := by
        have hB : (s - r) * dB1 = QH.b₁ * s - (m + 1) := by dsimp [dB1]; linear_combination -hH1
        have hT : (s - r) * dT2 = (m + 1) - QH.a₃ * s := by dsimp [dT2]; linear_combination -hH3
        nlinarith only [hB, hT, haH1.2.2.2, haH3.1, hs3]
      rcases le_total r (s - r) with h | h
      · rw [max_eq_right h]; exact h2
      · rw [max_eq_left h]; exact h1,
    hBBox_L_pos := by
      rw [huL_div]; intro hu
      exact bbox_pos_of_real (s := s) (by omega) (by omega) (by omega)
        (by rw [← hyL_sub, ← hQH_xR_sub]; linarith [hvL_box.2.1]) hu,
    hBBox_L_neg := by
      rw [huL_div]; intro hu
      exact bbox_neg_of_real (s := s) (by omega) (by omega) (by omega)
        (by rw [← hyL_sub, ← hQH_xL_sub]; linarith [hvL_box.1]) hu,
    hBBox_R_pos := by
      rw [huR_div]; intro hu
      exact bbox_pos_of_real (s := s) (by omega) (by omega) (by omega)
        (by rw [← hyR_sub, ← hQH_xR_sub]; linarith [hvR_box.2.1]) hu,
    hBBox_R_neg := by
      rw [huR_div]; intro hu
      exact bbox_neg_of_real (s := s) (by omega) (by omega) (by omega)
        (by rw [← hyR_sub, ← hQH_xL_sub]; linarith [hvR_box.1]) hu,
    hBBox_B_pos := by
      rw [huB_div]; intro hu
      exact bbox_pos_of_real (s := q) (by omega) (by omega) (by omega)
        (by rw [← hxB_sub, ← hQV_xR_sub]; linarith [hvB_box.2.1]) hu,
    hBBox_B_neg := by
      rw [huB_div]; intro hu
      exact bbox_neg_of_real (s := q) (by omega) (by omega) (by omega)
        (by rw [← hxB_sub, ← hQV_xL_sub]; linarith [hvB_box.1]) hu,
    hBBox_T_pos := by
      rw [huT_div]; intro hu
      exact bbox_pos_of_real (s := q) (by omega) (by omega) (by omega)
        (by rw [← hxT_sub, ← hQV_xR_sub]; linarith [hvT_box.2.1]) hu,
    hBBox_T_neg := by
      rw [huT_div]; intro hu
      exact bbox_neg_of_real (s := q) (by omega) (by omega) (by omega)
        (by rw [← hxT_sub, ← hQV_xL_sub]; linarith [hvT_box.1]) hu,
  }
  refine ⟨hD, ?_⟩
  change min r (s - r) * q < min p (q - p) * s
  rw [min_eq_left (by omega : r ≤ s - r)]
  rcases le_total p (q - p) with h | h
  · rw [min_eq_left h]; exact hrq_lt_ps
  · rw [min_eq_right h]; exact hrq_lt_qps

theorem main_from_lemma7
    (hlemma7 : ∀ D : DiamondSystem, D.r0 * D.q < D.p0 * D.s → False) :
    ∀ n : ℕ, ∀ p ∈ openRegions n, sideCount n p ≤ 7 := by
  intro n p hp
  cases n with
  | zero => exact sideCount_zero_le_seven hp
  | succ m =>
    apply wlog_in_TB _ hp
    intro q hq hqTB1 hqTB2
    by_contra hgt
    push Not at hgt
    have hge8 : (8 : ℕ∞) ≤ sideCount (m + 1) q := by
      have h71 : (7 : ℕ∞) + 1 ≤ sideCount (m + 1) q := Order.add_one_le_of_lt hgt
      have h8 : (7 : ℕ∞) + 1 = 8 := by norm_num
      rwa [h8] at h71
    have hp_pos : ∀ L ∈ allLinesFinset (m + 1), 0 < L.sEval q q := fun L hL =>
      AllLine.sEval_pos_self (eval_ne_zero_of_mem_openRegions hq hL)
    have hvalid : ∀ L ∈ allLinesFinset (m + 1), L.valid (m + 1) := fun L hL =>
      valid_of_mem_allLinesFinset hL
    have hcc : connectedComponentIn (openRegions (m + 1)) q = polyOpen (allLinesFinset (m + 1)) q :=
      connectedComponentIn_eq_polyOpen hq
    have hcl : closure (connectedComponentIn (openRegions (m + 1)) q) = polyClosed (allLinesFinset (m + 1)) q := by
      rw [hcc]; exact closure_polyOpen_eq_polyClosed hp_pos
    have hle_ess : sideCount (m + 1) q ≤ (essentialOf (allLinesFinset (m + 1)) q).card := by
      unfold sideCount; rw [hcl]
      exact encard_extremePoints_le_essential hvalid hp_pos
    have hcard8 : 8 ≤ (essentialOf (allLinesFinset (m + 1)) q).card := by
      have h : (8 : ℕ∞) ≤ ((essentialOf (allLinesFinset (m + 1)) q).card : ℕ∞) := le_trans hge8 hle_ess
      exact_mod_cast h
    obtain ⟨D, hdom⟩ := eight_essential_gives_diamond (by omega) hq hqTB1 hqTB2 hcard8
    exact hlemma7 D hdom

end

end OEIS_A337641_FinalClose


namespace PEM_A337641
open OMA.S_oeis_a337641
open OEIS_A337641_Geom
noncomputable section

/-- `q` is extreme in `polyClosed S p` when two independent lines of `S` vanish at `q`. -/
lemma extreme_of_two {S : Finset AllLine} {p v : Point} {L₁ L₂ : AllLine}
    (hv : v ∈ polyClosed S p) (h₁ : L₁ ∈ S) (h₂ : L₂ ∈ S)
    (e₁ : L₁.eval v = 0) (e₂ : L₂.eval v = 0)
    (hdet : L₁.coeffA * L₂.coeffB - L₁.coeffB * L₂.coeffA ≠ 0) :
    v ∈ (polyClosed S p).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨hv, fun x hx y hy hseg => ?_⟩
  obtain ⟨s, t, hs, ht, hst, hsum⟩ := hseg
  have hs' : s = 1 - t := by linarith
  have key : ∀ L ∈ S, L.eval v = 0 → L.eval x = 0 ∧ L.eval y = 0 := by
    intro L hL h0
    have h1 : L.sEval p v = 0 := (L.sEval_eq_zero_iff p v).mpr h0
    rw [← hsum, hs', AllLine.sEval_affine, ← hs'] at h1
    have hx' := hx L hL
    have hy' := hy L hL
    have a1 := mul_nonneg hs.le hx'
    have a2 := mul_nonneg ht.le hy'
    have b1 : s * L.sEval p x = 0 := by linarith
    have b2 : t * L.sEval p y = 0 := by linarith
    exact ⟨(L.sEval_eq_zero_iff p x).mp ((mul_eq_zero.mp b1).resolve_left hs.ne'),
      (L.sEval_eq_zero_iff p y).mp ((mul_eq_zero.mp b2).resolve_left ht.ne')⟩
  have solve : ∀ z : Point, L₁.eval z = 0 → L₂.eval z = 0 → z = v := by
    intro z z1 z2
    unfold AllLine.eval at z1 z2 e₁ e₂
    have hx0 : (L₁.coeffA * L₂.coeffB - L₁.coeffB * L₂.coeffA) * (z.1 - v.1) = 0 := by
      linear_combination L₂.coeffB * z1 - L₂.coeffB * e₁ - L₁.coeffB * z2 + L₁.coeffB * e₂
    have hy0 : (L₁.coeffA * L₂.coeffB - L₁.coeffB * L₂.coeffA) * (z.2 - v.2) = 0 := by
      linear_combination L₁.coeffA * z2 - L₁.coeffA * e₂ - L₂.coeffA * z1 + L₂.coeffA * e₁
    have u := (mul_eq_zero.mp hx0).resolve_left hdet
    have w := (mul_eq_zero.mp hy0).resolve_left hdet
    exact Prod.ext (by linarith) (by linarith)
  exact ⟨solve x (key L₁ h₁ e₁).1 (key L₂ h₂ e₂).1, solve y (key L₁ h₁ e₁).2 (key L₂ h₂ e₂).2⟩

lemma not_three_on_line (L : AllLine) (u v w : Point)
    (hdet : (v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1) ≠ 0)
    (hu : L.eval u = 0) (hv : L.eval v = 0) (hw : L.eval w = 0) : False := by
  unfold AllLine.eval at hu hv hw
  rcases L.normal_ne_zero with h | h
  · have : L.coeffA * ((v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1)) = 0 := by
      linear_combination (w.2 - u.2) * hv - (w.2 - u.2) * hu - (v.2 - u.2) * hw + (v.2 - u.2) * hu
    exact hdet ((mul_eq_zero.mp this).resolve_left h)
  · have : L.coeffB * ((v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1)) = 0 := by
      linear_combination (v.1 - u.1) * hw - (v.1 - u.1) * hu - (w.1 - u.1) * hv + (w.1 - u.1) * hu
    exact hdet ((mul_eq_zero.mp this).resolve_left h)

lemma eval_div (L : AllLine) (x y d : ℝ) (hd : d ≠ 0) :
    L.eval (x / d, y / d) = (L.coeffA * x + L.coeffB * y + L.coeffC * d) / d := by
  unfold AllLine.eval
  field_simp

def SameSide (V : Fin 7 → Point) (L : AllLine) : Prop :=
  (∀ i, 0 ≤ L.eval (V i)) ∨ (∀ i, L.eval (V i) ≤ 0)

/-- Seven corners, pairwise distinct, each on two independent lines, with every line leaving
all of them on one side: they bound a region of the central square with exactly 7 sides. -/
theorem heptagon_of_corners (n : ℕ) (V : Fin 7 → Point) (L M : Fin 7 → AllLine)
    (hside : ∀ l ∈ allLinesFinset n, SameSide V l)
    (hbox : ∀ i, V i ∈ unitSquareOpen)
    (hL : ∀ i, L i ∈ allLinesFinset n) (hM : ∀ i, M i ∈ allLinesFinset n)
    (eL : ∀ i, (L i).eval (V i) = 0) (eM : ∀ i, (M i).eval (V i) = 0)
    (hdet : ∀ i, (L i).coeffA * (M i).coeffB - (L i).coeffB * (M i).coeffA ≠ 0)
    (hinj : Function.Injective V)
    (htri : ((V 1).1 - (V 0).1) * ((V 2).2 - (V 0).2)
      - ((V 1).2 - (V 0).2) * ((V 2).1 - (V 0).1) ≠ 0) :
    ∃ p ∈ openRegions n, sideCount n p = 7 := by
  set p : Point := ((∑ i, (V i).1) / 7, (∑ i, (V i).2) / 7) with hp_def
  have hav : ∀ l : AllLine, l.eval p = (∑ i, l.eval (V i)) / 7 := by
    intro l
    simp only [hp_def, AllLine.eval, Fin.sum_univ_seven]
    ring
  have hpU : p ∈ unitSquareOpen := by
    have h := hbox
    simp only [unitSquareOpen, Set.mem_setOf_eq] at h ⊢
    simp only [hp_def, Fin.sum_univ_seven]
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h1.1, h1.2.1, h1.2.2.1,
      h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, h4.1, h4.2.1,
      h4.2.2.1, h4.2.2.2, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2]
  have hne : ∀ l ∈ allLinesFinset n, l.eval p ≠ 0 := by
    intro l hl h0
    rw [hav] at h0
    have hs : ∑ i, l.eval (V i) = 0 := by linarith
    have hz : ∀ i, l.eval (V i) = 0 := by
      intro i
      rcases hside l hl with h | h
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hs i (Finset.mem_univ _)
      · have hs' : ∑ i, -l.eval (V i) = 0 := by rw [Finset.sum_neg_distrib, hs, neg_zero]
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => neg_nonneg.mpr (h j))).mp hs' i
          (Finset.mem_univ _)
        linarith
    exact not_three_on_line l _ _ _ htri (hz 0) (hz 1) (hz 2)
  have hpos : ∀ l ∈ allLinesFinset n, 0 < l.sEval p p := fun l hl =>
    AllLine.sEval_pos_self (hne l hl)
  have hpR : p ∈ openRegions n := by
    refine ⟨hpU, fun hd => ?_⟩
    obtain ⟨l, hl, h0⟩ := (mem_drawing_iff_exists_line hpU).mp hd
    exact hne l (Finset.mem_union_right _ hl) h0
  have hVc : ∀ i, V i ∈ polyClosed (allLinesFinset n) p := by
    intro i l hl
    unfold AllLine.sEval AllLine.sgn
    have hpne := hne l hl
    rcases hside l hl with h | h
    · have : 0 ≤ l.eval p := by
        rw [hav]; exact div_nonneg (Finset.sum_nonneg (fun j _ => h j)) (by norm_num)
      rw [if_pos this, one_mul]; exact h i
    · have : l.eval p ≤ 0 := by
        rw [hav]
        have := Finset.sum_nonpos (s := Finset.univ) (fun j _ => h j)
        linarith
      have hlt : ¬ 0 ≤ l.eval p := fun c => hpne (le_antisymm this c)
      rw [if_neg hlt]; linarith [h i]
  refine ⟨p, hpR, le_antisymm (OEIS_A337641_FinalClose.main_from_lemma7
    OEIS_A337641_Lemma7.DiamondSystem.diamond_system_impossible n p hpR) ?_⟩
  unfold sideCount
  rw [connectedComponentIn_eq_polyOpen hpR, closure_polyOpen_eq_polyClosed hpos]
  have hsub : Set.range V ⊆ (polyClosed (allLinesFinset n) p).extremePoints ℝ := by
    rintro _ ⟨i, rfl⟩
    exact extreme_of_two (hVc i) (hL i) (hM i) (eL i) (eM i) (hdet i)
  have h7 : (Set.range V).encard = 7 := by
    rw [← Set.image_univ, hinj.injOn.encard_image]
    simp [Set.encard_univ]
  exact h7 ▸ Set.encard_le_encard hsub
lemma D0_0 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 10 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D0_1 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 90*k - 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D0_2 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 30*k - 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D0_3 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 150*k^2 - 95*k + 11 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D0_4 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 150*k^2 - 105*k + 14 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D0_5 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 30*k - 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D0_6 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 60*k - 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
def V0 (k : ℝ) : Fin 7 → Point :=
  ![((6) / (10), (1) / (10)),
    ((54*k) / (90*k - 1), (9*k) / (90*k - 1)),
    ((18*k - 1) / (30*k - 2), (3*k) / (30*k - 2)),
    ((90*k^2 - 56*k + 6) / (150*k^2 - 95*k + 11), (15*k^2 - 8*k + 1) / (150*k^2 - 95*k + 11)),
    ((90*k^2 - 64*k + 9) / (150*k^2 - 105*k + 14), (15*k^2 - 9*k + 1) / (150*k^2 - 105*k + 14)),
    ((18*k - 2) / (30*k - 3), (3*k) / (30*k - 3)),
    ((36*k - 1) / (60*k - 1), (6*k) / (60*k - 1))]
lemma f1_pos_0_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 - d - 10 * a)
    (hz : True) :
    0 ≤ 1 * (6) + -(d) * (1) + -(a) * (10) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-10*a - d + 5) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (6) + -(d) * (1) + -(a) * (10)) = (1) * (-10*a - d + 5) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (6) + -(d) * (1) + -(a) * (10)) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_neg_0_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ 0)
    (hz : True) :
    1 * (6) + -(d) * (1) + -(a) * (10) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (10*a + d - 6) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (6) + -(d) * (1) + -(a) * (10))) = (1) * (10*a + d - 6) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (6) + -(d) * (1) + -(a) * (10))) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_pos_0_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 - d - 10 * a)
    (hz : True) :
    0 ≤ 1 * (54*k) + -(d) * (9*k) + -(a) * (90*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - d + 5) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (54*k) + -(d) * (9*k) + -(a) * (90*k - 1)) = (1) * (a + (9 * k + 0)) + (9*k) * (-10*a - d + 5) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (54*k) + -(d) * (9*k) + -(a) * (90*k - 1)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_neg_0_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ 0)
    (hz : True) :
    1 * (54*k) + -(d) * (9*k) + -(a) * (90*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (54*k) + -(d) * (9*k) + -(a) * (90*k - 1))) = (1) * (-a) + (9*k) * (10*a + d - 6) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (54*k) + -(d) * (9*k) + -(a) * (90*k - 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_pos_0_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 - d - 10 * a)
    (hz : True) :
    0 ≤ 1 * (18*k - 1) + -(d) * (3*k) + -(a) * (30*k - 2) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ ((9 * k + 0) + 1 - a - d) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 27*k - 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - d + 5) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 9*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (1 * (18*k - 1) + -(d) * (3*k) + -(a) * (30*k - 2)) = (2) * ((9 * k + 0) + 1 - a - d) + (27*k - 2) * (-10*a - d + 5) + (9*k - 1) := by ring
  have h0 : (0:ℝ) ≤ (9) * (1 * (18*k - 1) + -(d) * (3*k) + -(a) * (30*k - 2)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_neg_0_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ 0)
    (hz : True) :
    1 * (18*k - 1) + -(d) * (3*k) + -(a) * (30*k - 2) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 3*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (18*k - 1) + -(d) * (3*k) + -(a) * (30*k - 2))) = (2) * (-a) + (3*k) * (10*a + d - 6) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (18*k - 1) + -(d) * (3*k) + -(a) * (30*k - 2))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_pos_0_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 - d - 10 * a)
    (hz : (0:ℝ) ≤ -a - k ∨ (0:ℝ) ≤ a + k - 1) :
    0 ≤ 1 * (90*k^2 - 56*k + 6) + -(d) * (15*k^2 - 8*k + 1) + -(a) * (150*k^2 - 95*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 8*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 0) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 135*k^2 - 87*k + 10 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 60*k^2 - 47*k + 5 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (1 * (90*k^2 - 56*k + 6) + -(d) * (15*k^2 - 8*k + 1) + -(a) * (150*k^2 - 95*k + 11)) = (15*k^2 - 8*k + 1) * ((9 * k + 0) + 1 - a - d) + (135*k^2 - 87*k + 10) * (-a - k) + (60*k^2 - 47*k + 5) := by ring
    have h0 : (0:ℝ) ≤ (1) * (1 * (90*k^2 - 56*k + 6) + -(d) * (15*k^2 - 8*k + 1) + -(a) * (150*k^2 - 95*k + 11)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 8*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - d + 5) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 15*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (1 * (90*k^2 - 56*k + 6) + -(d) * (15*k^2 - 8*k + 1) + -(a) * (150*k^2 - 95*k + 11)) = (15*k^2 - 8*k + 1) * (-10*a - d + 5) + (15*k - 1) * (a + k - 1) + (0) := by ring
    have h0 : (0:ℝ) ≤ (1) * (1 * (90*k^2 - 56*k + 6) + -(d) * (15*k^2 - 8*k + 1) + -(a) * (150*k^2 - 95*k + 11)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f1_neg_0_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ 0)
    (hz : True) :
    1 * (90*k^2 - 56*k + 6) + -(d) * (15*k^2 - 8*k + 1) + -(a) * (150*k^2 - 95*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 15*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 15*k^2 - 8*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 8*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (90*k^2 - 56*k + 6) + -(d) * (15*k^2 - 8*k + 1) + -(a) * (150*k^2 - 95*k + 11))) = (15*k - 1) * (-a) + (15*k^2 - 8*k + 1) * (10*a + d - 6) + (8*k) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (90*k^2 - 56*k + 6) + -(d) * (15*k^2 - 8*k + 1) + -(a) * (150*k^2 - 95*k + 11))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_pos_0_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 - d - 10 * a)
    (hz : (0:ℝ) ≤ -a - k ∨ (0:ℝ) ≤ a + k - 1) :
    0 ≤ 1 * (90*k^2 - 64*k + 9) + -(d) * (15*k^2 - 9*k + 1) + -(a) * (150*k^2 - 105*k + 14) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 9*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 0) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 135*k^2 - 96*k + 13 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 60*k^2 - 51*k + 8 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (1 * (90*k^2 - 64*k + 9) + -(d) * (15*k^2 - 9*k + 1) + -(a) * (150*k^2 - 105*k + 14)) = (15*k^2 - 9*k + 1) * ((9 * k + 0) + 1 - a - d) + (135*k^2 - 96*k + 13) * (-a - k) + (60*k^2 - 51*k + 8) := by ring
    have h0 : (0:ℝ) ≤ (1) * (1 * (90*k^2 - 64*k + 9) + -(d) * (15*k^2 - 9*k + 1) + -(a) * (150*k^2 - 105*k + 14)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 9*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - d + 5) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 15*k - 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (1 * (90*k^2 - 64*k + 9) + -(d) * (15*k^2 - 9*k + 1) + -(a) * (150*k^2 - 105*k + 14)) = (15*k^2 - 9*k + 1) * (-10*a - d + 5) + (15*k - 4) * (a + k - 1) + (0) := by ring
    have h0 : (0:ℝ) ≤ (1) * (1 * (90*k^2 - 64*k + 9) + -(d) * (15*k^2 - 9*k + 1) + -(a) * (150*k^2 - 105*k + 14)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f1_neg_0_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ 0)
    (hz : True) :
    1 * (90*k^2 - 64*k + 9) + -(d) * (15*k^2 - 9*k + 1) + -(a) * (150*k^2 - 105*k + 14) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 15*k - 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 15*k^2 - 9*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 10*k - 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (90*k^2 - 64*k + 9) + -(d) * (15*k^2 - 9*k + 1) + -(a) * (150*k^2 - 105*k + 14))) = (15*k - 4) * (-a) + (15*k^2 - 9*k + 1) * (10*a + d - 6) + (10*k - 3) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (90*k^2 - 64*k + 9) + -(d) * (15*k^2 - 9*k + 1) + -(a) * (150*k^2 - 105*k + 14))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_pos_0_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 - d - 10 * a)
    (hz : (0:ℝ) ≤ -a - k ∨ (0:ℝ) ≤ a + k - 1) :
    0 ≤ 1 * (18*k - 2) + -(d) * (3*k) + -(a) * (30*k - 3) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 3*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 0) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 27*k - 3 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 12*k - 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (1 * (18*k - 2) + -(d) * (3*k) + -(a) * (30*k - 3)) = (3*k) * ((9 * k + 0) + 1 - a - d) + (27*k - 3) * (-a - k) + (12*k - 2) := by ring
    have h0 : (0:ℝ) ≤ (1) * (1 * (18*k - 2) + -(d) * (3*k) + -(a) * (30*k - 3)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 3*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - d + 5) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 3 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (1 * (18*k - 2) + -(d) * (3*k) + -(a) * (30*k - 3)) = (3*k) * (-10*a - d + 5) + (3) * (a + k - 1) + (1) := by ring
    have h0 : (0:ℝ) ≤ (1) * (1 * (18*k - 2) + -(d) * (3*k) + -(a) * (30*k - 3)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f1_neg_0_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ 0)
    (hz : True) :
    1 * (18*k - 2) + -(d) * (3*k) + -(a) * (30*k - 3) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 3*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (18*k - 2) + -(d) * (3*k) + -(a) * (30*k - 3))) = (3) * (-a) + (3*k) * (10*a + d - 6) + (2) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (18*k - 2) + -(d) * (3*k) + -(a) * (30*k - 3))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_pos_0_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 - d - 10 * a)
    (hz : True) :
    0 ≤ 1 * (36*k - 1) + -(d) * (6*k) + -(a) * (60*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ ((9 * k + 0) + 1 - a - d) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 54*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - d + 5) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 45*k - 5 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (1 * (36*k - 1) + -(d) * (6*k) + -(a) * (60*k - 1)) = (1) * ((9 * k + 0) + 1 - a - d) + (54*k - 1) * (-10*a - d + 5) + (45*k - 5) := by ring
  have h0 : (0:ℝ) ≤ (9) * (1 * (36*k - 1) + -(d) * (6*k) + -(a) * (60*k - 1)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_neg_0_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ 0)
    (hz : True) :
    1 * (36*k - 1) + -(d) * (6*k) + -(a) * (60*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 6*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (36*k - 1) + -(d) * (6*k) + -(a) * (60*k - 1))) = (1) * (-a) + (6*k) * (10*a + d - 6) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (36*k - 1) + -(d) * (6*k) + -(a) * (60*k - 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_pos_0_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (6) + (d) * (1) + -(b) * (10) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-10*a - 9*d + 6) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (6) + (d) * (1) + -(a + d) * (10)) = (1) * (-10*a - 9*d + 6) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (6) + (d) * (1) + -(a + d) * (10)) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_0_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ -1)
    (hz : True) :
    1 * (6) + (d) * (1) + -(b) * (10) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (10*a + 9*d - 7) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (6) + (d) * (1) + -(a + d) * (10))) = (1) * (10*a + 9*d - 7) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (6) + (d) * (1) + -(a + d) * (10))) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_pos_0_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (54*k) + (d) * (9*k) + -(b) * (90*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 81*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 9*d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (1 * (54*k) + (d) * (9*k) + -(a + d) * (90*k - 1)) = (1) * (-a) + (81*k - 1) * (-10*a - 9*d + 6) + (6) := by ring
  have h0 : (0:ℝ) ≤ (9) * (1 * (54*k) + (d) * (9*k) + -(a + d) * (90*k - 1)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_0_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ -1)
    (hz : True) :
    1 * (54*k) + (d) * (9*k) + -(b) * (90*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 81*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 9*d - 7) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 72*k - 7 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (-(1 * (54*k) + (d) * (9*k) + -(a + d) * (90*k - 1))) = (1) * (a + (9 * k + 0)) + (81*k - 1) * (10*a + 9*d - 7) + (72*k - 7) := by ring
  have h0 : (0:ℝ) ≤ (9) * (-(1 * (54*k) + (d) * (9*k) + -(a + d) * (90*k - 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_pos_0_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (18*k - 1) + (d) * (3*k) + -(b) * (30*k - 2) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 27*k - 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 9*d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (1 * (18*k - 1) + (d) * (3*k) + -(a + d) * (30*k - 2)) = (2) * (-a) + (27*k - 2) * (-10*a - 9*d + 6) + (3) := by ring
  have h0 : (0:ℝ) ≤ (9) * (1 * (18*k - 1) + (d) * (3*k) + -(a + d) * (30*k - 2)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_0_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ -1)
    (hz : True) :
    1 * (18*k - 1) + (d) * (3*k) + -(b) * (30*k - 2) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 27*k - 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 9*d - 7) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 9*k - 5 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (-(1 * (18*k - 1) + (d) * (3*k) + -(a + d) * (30*k - 2))) = (2) * (a + (9 * k + 0)) + (27*k - 2) * (10*a + 9*d - 7) + (9*k - 5) := by ring
  have h0 : (0:ℝ) ≤ (9) * (-(1 * (18*k - 1) + (d) * (3*k) + -(a + d) * (30*k - 2))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_pos_0_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (90*k^2 - 56*k + 6) + (d) * (15*k^2 - 8*k + 1) + -(b) * (150*k^2 - 95*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 15*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 135*k^2 - 87*k + 10 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 9*d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 18*k - 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (1 * (90*k^2 - 56*k + 6) + (d) * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11)) = (15*k - 1) * (-a) + (135*k^2 - 87*k + 10) * (-10*a - 9*d + 6) + (18*k - 6) := by ring
  have h0 : (0:ℝ) ≤ (9) * (1 * (90*k^2 - 56*k + 6) + (d) * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_0_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ -1)
    (hz : (0:ℝ) ≤ -a - d + k ∨ (0:ℝ) ≤ a + d - k - 1) :
    1 * (90*k^2 - 56*k + 6) + (d) * (15*k^2 - 8*k + 1) + -(b) * (150*k^2 - 95*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 8*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + 9*d - 7) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 15*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - d + k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-(1 * (90*k^2 - 56*k + 6) + (d) * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11))) = (15*k^2 - 8*k + 1) * (10*a + 9*d - 7) + (15*k - 1) * (-a - d + k) + (k + 1) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-(1 * (90*k^2 - 56*k + 6) + (d) * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 8*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 135*k^2 - 87*k + 10 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + d - k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 30*k^2 - 30*k + 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-(1 * (90*k^2 - 56*k + 6) + (d) * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11))) = (15*k^2 - 8*k + 1) * (a + (9 * k + 0)) + (135*k^2 - 87*k + 10) * (a + d - k - 1) + (30*k^2 - 30*k + 4) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-(1 * (90*k^2 - 56*k + 6) + (d) * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f2_pos_0_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (90*k^2 - 64*k + 9) + (d) * (15*k^2 - 9*k + 1) + -(b) * (150*k^2 - 105*k + 14) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 15*k - 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 135*k^2 - 96*k + 13 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 9*d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (1 * (90*k^2 - 64*k + 9) + (d) * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14)) = (15*k - 4) * (-a) + (135*k^2 - 96*k + 13) * (-10*a - 9*d + 6) + (3) := by ring
  have h0 : (0:ℝ) ≤ (9) * (1 * (90*k^2 - 64*k + 9) + (d) * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_0_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ -1)
    (hz : (0:ℝ) ≤ -a - d + k ∨ (0:ℝ) ≤ a + d - k - 1) :
    1 * (90*k^2 - 64*k + 9) + (d) * (15*k^2 - 9*k + 1) + -(b) * (150*k^2 - 105*k + 14) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 9*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + 9*d - 7) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 15*k - 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - d + k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 5*k - 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-(1 * (90*k^2 - 64*k + 9) + (d) * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14))) = (15*k^2 - 9*k + 1) * (10*a + 9*d - 7) + (15*k - 4) * (-a - d + k) + (5*k - 2) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-(1 * (90*k^2 - 64*k + 9) + (d) * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 9*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 135*k^2 - 96*k + 13 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + d - k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 30*k^2 - 28*k + 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-(1 * (90*k^2 - 64*k + 9) + (d) * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14))) = (15*k^2 - 9*k + 1) * (a + (9 * k + 0)) + (135*k^2 - 96*k + 13) * (a + d - k - 1) + (30*k^2 - 28*k + 4) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-(1 * (90*k^2 - 64*k + 9) + (d) * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f2_pos_0_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (18*k - 2) + (d) * (3*k) + -(b) * (30*k - 3) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 9*d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (3) * (1 * (18*k - 2) + (d) * (3*k) + -(a + d) * (30*k - 3)) = (1) * (-a) + (9*k - 1) * (-10*a - 9*d + 6) + (0) := by ring
  have h0 : (0:ℝ) ≤ (3) * (1 * (18*k - 2) + (d) * (3*k) + -(a + d) * (30*k - 3)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_0_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ -1)
    (hz : (0:ℝ) ≤ -a - d + k ∨ (0:ℝ) ≤ a + d - k - 1) :
    1 * (18*k - 2) + (d) * (3*k) + -(b) * (30*k - 3) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 3*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + 9*d - 7) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 3 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - d + k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-(1 * (18*k - 2) + (d) * (3*k) + -(a + d) * (30*k - 3))) = (3*k) * (10*a + 9*d - 7) + (3) * (-a - d + k) + (2) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-(1 * (18*k - 2) + (d) * (3*k) + -(a + d) * (30*k - 3))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 3*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 27*k - 3 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + d - k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 6*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-(1 * (18*k - 2) + (d) * (3*k) + -(a + d) * (30*k - 3))) = (3*k) * (a + (9 * k + 0)) + (27*k - 3) * (a + d - k - 1) + (6*k - 1) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-(1 * (18*k - 2) + (d) * (3*k) + -(a + d) * (30*k - 3))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f2_pos_0_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (36*k - 1) + (d) * (6*k) + -(b) * (60*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + d - 1) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 6*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 9*d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (36*k - 1) + (d) * (6*k) + -(a + d) * (60*k - 1)) = (1) * (a + d - 1) + (6*k) * (-10*a - 9*d + 6) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (36*k - 1) + (d) * (6*k) + -(a + d) * (60*k - 1)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_0_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ -1)
    (hz : True) :
    1 * (36*k - 1) + (d) * (6*k) + -(b) * (60*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 54*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 9*d - 7) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 45*k + 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (-(1 * (36*k - 1) + (d) * (6*k) + -(a + d) * (60*k - 1))) = (1) * (a + (9 * k + 0)) + (54*k - 1) * (10*a + 9*d - 7) + (45*k + 2) := by ring
  have h0 : (0:ℝ) ≤ (9) * (-(1 * (36*k - 1) + (d) * (6*k) + -(a + d) * (60*k - 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_0_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : True) :
    0 ≤ (d) * (6) + -1 * (1) + (a) * (10) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * ((d) * (6) + -1 * (1) + (a) * (10)) = (1) * (10*a + 6*d - 2) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * ((d) * (6) + -1 * (1) + (a) * (10)) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_neg_0_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (6) + -1 * (1) + (a) * (10) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-((d) * (6) + -1 * (1) + (a) * (10))) = (1) * (-10*a - 6*d) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-((d) * (6) + -1 * (1) + (a) * (10))) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_0_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : True) :
    0 ≤ (d) * (54*k) + -1 * (9*k) + (a) * (90*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 9*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * ((d) * (54*k) + -1 * (9*k) + (a) * (90*k - 1)) = (1) * (-a) + (9*k) * (10*a + 6*d - 2) + (9*k) := by ring
  have h0 : (0:ℝ) ≤ (1) * ((d) * (54*k) + -1 * (9*k) + (a) * (90*k - 1)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_neg_0_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (54*k) + -1 * (9*k) + (a) * (90*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-((d) * (54*k) + -1 * (9*k) + (a) * (90*k - 1))) = (1) * (a + (9 * k + 0)) + (9*k) * (-10*a - 6*d) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-((d) * (54*k) + -1 * (9*k) + (a) * (90*k - 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_0_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : True) :
    0 ≤ (d) * (18*k - 1) + -1 * (3*k) + (a) * (30*k - 2) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 18*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 18*k - 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * ((d) * (18*k - 1) + -1 * (3*k) + (a) * (30*k - 2)) = (2) * (-a) + (18*k - 1) * (10*a + 6*d - 2) + (18*k - 2) := by ring
  have h0 : (0:ℝ) ≤ (6) * ((d) * (18*k - 1) + -1 * (3*k) + (a) * (30*k - 2)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_neg_0_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (18*k - 1) + -1 * (3*k) + (a) * (30*k - 2) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 18*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * (-((d) * (18*k - 1) + -1 * (3*k) + (a) * (30*k - 2))) = (2) * (a + (9 * k + 0)) + (18*k - 1) * (-10*a - 6*d) + (0) := by ring
  have h0 : (0:ℝ) ≤ (6) * (-((d) * (18*k - 1) + -1 * (3*k) + (a) * (30*k - 2))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_0_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : True) :
    0 ≤ (d) * (90*k^2 - 56*k + 6) + -1 * (15*k^2 - 8*k + 1) + (a) * (150*k^2 - 95*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 5*k - 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 45*k^2 - 28*k + 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 45*k^2 - 32*k + 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (3) * ((d) * (90*k^2 - 56*k + 6) + -1 * (15*k^2 - 8*k + 1) + (a) * (150*k^2 - 95*k + 11)) = (5*k - 3) * (-a) + (45*k^2 - 28*k + 3) * (10*a + 6*d - 2) + (45*k^2 - 32*k + 3) := by ring
  have h0 : (0:ℝ) ≤ (3) * ((d) * (90*k^2 - 56*k + 6) + -1 * (15*k^2 - 8*k + 1) + (a) * (150*k^2 - 95*k + 11)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_neg_0_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (90*k^2 - 56*k + 6) + -1 * (15*k^2 - 8*k + 1) + (a) * (150*k^2 - 95*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 5*k - 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 45*k^2 - 28*k + 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 3*k + 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (3) * (-((d) * (90*k^2 - 56*k + 6) + -1 * (15*k^2 - 8*k + 1) + (a) * (150*k^2 - 95*k + 11))) = (5*k - 3) * (a + (9 * k + 0)) + (45*k^2 - 28*k + 3) * (-10*a - 6*d) + (3*k + 3) := by ring
  have h0 : (0:ℝ) ≤ (3) * (-((d) * (90*k^2 - 56*k + 6) + -1 * (15*k^2 - 8*k + 1) + (a) * (150*k^2 - 95*k + 11))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_0_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : (0:ℝ) ≤ -2*a - d - 3*k ∨ (0:ℝ) ≤ 2*a + d + 3*k - 1) :
    0 ≤ (d) * (90*k^2 - 64*k + 9) + -1 * (15*k^2 - 9*k + 1) + (a) * (150*k^2 - 105*k + 14) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (-2*a - d - 3*k) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * (-1) = (2) * (a + (9 * k + 0)) + (1) * (10*a + 6*d - 2) + (6) * (-2*a - d - 3*k) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (2) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 30*k^2 - 23*k + 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 10*k - 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (2*a + d + 3*k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * ((d) * (90*k^2 - 64*k + 9) + -1 * (15*k^2 - 9*k + 1) + (a) * (150*k^2 - 105*k + 14)) = (30*k^2 - 23*k + 4) * (10*a + 6*d - 2) + (10*k - 6) * (2*a + d + 3*k - 1) + (0) := by ring
    have h0 : (0:ℝ) ≤ (2) * ((d) * (90*k^2 - 64*k + 9) + -1 * (15*k^2 - 9*k + 1) + (a) * (150*k^2 - 105*k + 14)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f3_neg_0_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (90*k^2 - 64*k + 9) + -1 * (15*k^2 - 9*k + 1) + (a) * (150*k^2 - 105*k + 14) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 10*k - 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 90*k^2 - 64*k + 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 90*k^2 - 54*k + 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * (-((d) * (90*k^2 - 64*k + 9) + -1 * (15*k^2 - 9*k + 1) + (a) * (150*k^2 - 105*k + 14))) = (10*k - 6) * (-a) + (90*k^2 - 64*k + 9) * (-10*a - 6*d) + (90*k^2 - 54*k + 6) := by ring
  have h0 : (0:ℝ) ≤ (6) * (-((d) * (90*k^2 - 64*k + 9) + -1 * (15*k^2 - 9*k + 1) + (a) * (150*k^2 - 105*k + 14))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_0_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : (0:ℝ) ≤ -2*a - d - 3*k ∨ (0:ℝ) ≤ 2*a + d + 3*k - 1) :
    0 ≤ (d) * (18*k - 2) + -1 * (3*k) + (a) * (30*k - 3) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (-2*a - d - 3*k) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * (-1) = (2) * (a + (9 * k + 0)) + (1) * (10*a + 6*d - 2) + (6) * (-2*a - d - 3*k) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (2) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 6*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (2*a + d + 3*k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * ((d) * (18*k - 2) + -1 * (3*k) + (a) * (30*k - 3)) = (6*k - 1) * (10*a + 6*d - 2) + (2) * (2*a + d + 3*k - 1) + (0) := by ring
    have h0 : (0:ℝ) ≤ (2) * ((d) * (18*k - 2) + -1 * (3*k) + (a) * (30*k - 3)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f3_neg_0_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (18*k - 2) + -1 * (3*k) + (a) * (30*k - 3) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 9*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (3) * (-((d) * (18*k - 2) + -1 * (3*k) + (a) * (30*k - 3))) = (1) * (-a) + (9*k - 1) * (-10*a - 6*d) + (9*k) := by ring
  have h0 : (0:ℝ) ≤ (3) * (-((d) * (18*k - 2) + -1 * (3*k) + (a) * (30*k - 3))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_0_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : (0:ℝ) ≤ -a - d + 6*k ∨ (0:ℝ) ≤ a + d - 6*k - 1) :
    0 ≤ (d) * (36*k - 1) + -1 * (6*k) + (a) * (60*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 6*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - d + 6*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * ((d) * (36*k - 1) + -1 * (6*k) + (a) * (60*k - 1)) = (6*k) * (10*a + 6*d - 2) + (1) * (-a - d + 6*k) + (0) := by ring
    have h0 : (0:ℝ) ≤ (1) * ((d) * (36*k - 1) + -1 * (6*k) + (a) * (60*k - 1)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 24*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (a + (9 * k + 0)) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 36*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + d - 6*k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 24*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * ((d) * (36*k - 1) + -1 * (6*k) + (a) * (60*k - 1)) = (24*k) * (a + (9 * k + 0)) + (36*k - 1) * (a + d - 6*k - 1) + (24*k - 1) := by ring
    have h0 : (0:ℝ) ≤ (1) * ((d) * (36*k - 1) + -1 * (6*k) + (a) * (60*k - 1)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f3_neg_0_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (36*k - 1) + -1 * (6*k) + (a) * (60*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 36*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 36*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * (-((d) * (36*k - 1) + -1 * (6*k) + (a) * (60*k - 1))) = (4) * (-a) + (36*k - 1) * (-10*a - 6*d) + (36*k) := by ring
  have h0 : (0:ℝ) ≤ (6) * (-((d) * (36*k - 1) + -1 * (6*k) + (a) * (60*k - 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_pos_0_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : True) :
    0 ≤ (d) * (6) + 1 * (1) + -(b) * (10) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * ((d) * (6) + 1 * (1) + -(a + d) * (10)) = (1) * (-10*a - 4*d) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * ((d) * (6) + 1 * (1) + -(a + d) * (10)) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_neg_0_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : True) :
    (d) * (6) + 1 * (1) + -(b) * (10) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-((d) * (6) + 1 * (1) + -(a + d) * (10))) = (1) * (10*a + 4*d - 2) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-((d) * (6) + 1 * (1) + -(a + d) * (10))) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_pos_0_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : True) :
    0 ≤ (d) * (54*k) + 1 * (9*k) + -(b) * (90*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 36*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 36*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (4) * ((d) * (54*k) + 1 * (9*k) + -(a + d) * (90*k - 1)) = (6) * (-a) + (36*k - 1) * (-10*a - 4*d) + (36*k) := by ring
  have h0 : (0:ℝ) ≤ (4) * ((d) * (54*k) + 1 * (9*k) + -(a + d) * (90*k - 1)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_neg_0_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : (0:ℝ) ≤ -2*a - d + 3*k ∨ (0:ℝ) ≤ 2*a + d - 3*k - 1) :
    (d) * (54*k) + 1 * (9*k) + -(b) * (90*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 18*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-2*a - d + 3*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * (-((d) * (54*k) + 1 * (9*k) + -(a + d) * (90*k - 1))) = (18*k + 1) * (10*a + 4*d - 2) + (6) * (-2*a - d + 3*k) + (2) := by ring
    have h0 : (0:ℝ) ≤ (2) * (-((d) * (54*k) + 1 * (9*k) + -(a + d) * (90*k - 1))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 18*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 0) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 54*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (2*a + d - 3*k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 18*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-((d) * (54*k) + 1 * (9*k) + -(a + d) * (90*k - 1))) = (18*k + 1) * ((9 * k + 0) + 1 - a - d) + (54*k) * (2*a + d - 3*k - 1) + (18*k - 1) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-((d) * (54*k) + 1 * (9*k) + -(a + d) * (90*k - 1))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f4_pos_0_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : True) :
    0 ≤ (d) * (18*k - 1) + 1 * (3*k) + -(b) * (30*k - 2) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 12*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 12*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (4) * ((d) * (18*k - 1) + 1 * (3*k) + -(a + d) * (30*k - 2)) = (2) * (-a) + (12*k - 1) * (-10*a - 4*d) + (12*k) := by ring
  have h0 : (0:ℝ) ≤ (4) * ((d) * (18*k - 1) + 1 * (3*k) + -(a + d) * (30*k - 2)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_neg_0_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : (0:ℝ) ≤ -2*a - d + 3*k ∨ (0:ℝ) ≤ 2*a + d - 3*k - 1) :
    (d) * (18*k - 1) + 1 * (3*k) + -(b) * (30*k - 2) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 3*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-2*a - d + 3*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-((d) * (18*k - 1) + 1 * (3*k) + -(a + d) * (30*k - 2))) = (3*k) * (10*a + 4*d - 2) + (1) * (-2*a - d + 3*k) + (0) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-((d) * (18*k - 1) + 1 * (3*k) + -(a + d) * (30*k - 2))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 6*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 0) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 18*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (2*a + d - 3*k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 6*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-((d) * (18*k - 1) + 1 * (3*k) + -(a + d) * (30*k - 2))) = (6*k) * ((9 * k + 0) + 1 - a - d) + (18*k - 1) * (2*a + d - 3*k - 1) + (6*k - 1) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-((d) * (18*k - 1) + 1 * (3*k) + -(a + d) * (30*k - 2))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f4_pos_0_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : True) :
    0 ≤ (d) * (90*k^2 - 56*k + 6) + 1 * (15*k^2 - 8*k + 1) + -(b) * (150*k^2 - 95*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 10*k - 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 60*k^2 - 39*k + 5 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 60*k^2 - 32*k + 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (4) * ((d) * (90*k^2 - 56*k + 6) + 1 * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11)) = (10*k - 6) * (-a) + (60*k^2 - 39*k + 5) * (-10*a - 4*d) + (60*k^2 - 32*k + 4) := by ring
  have h0 : (0:ℝ) ≤ (4) * ((d) * (90*k^2 - 56*k + 6) + 1 * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_neg_0_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : (0:ℝ) ≤ -2*a - d + 3*k ∨ (0:ℝ) ≤ 2*a + d - 3*k - 1) :
    (d) * (90*k^2 - 56*k + 6) + 1 * (15*k^2 - 8*k + 1) + -(b) * (150*k^2 - 95*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 30*k^2 - 17*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 10*k - 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-2*a - d + 3*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * (-((d) * (90*k^2 - 56*k + 6) + 1 * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11))) = (30*k^2 - 17*k + 1) * (10*a + 4*d - 2) + (10*k - 6) * (-2*a - d + 3*k) + (0) := by ring
    have h0 : (0:ℝ) ≤ (2) * (-((d) * (90*k^2 - 56*k + 6) + 1 * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 30*k^2 - 17*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 0) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 90*k^2 - 56*k + 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (2*a + d - 3*k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 30*k^2 - 22*k + 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-((d) * (90*k^2 - 56*k + 6) + 1 * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11))) = (30*k^2 - 17*k + 1) * ((9 * k + 0) + 1 - a - d) + (90*k^2 - 56*k + 6) * (2*a + d - 3*k - 1) + (30*k^2 - 22*k + 4) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-((d) * (90*k^2 - 56*k + 6) + 1 * (15*k^2 - 8*k + 1) + -(a + d) * (150*k^2 - 95*k + 11))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f4_pos_0_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : (0:ℝ) ≤ -a - 6*k - 1 ∨ (0:ℝ) ≤ a + 6*k) :
    0 ≤ (d) * (90*k^2 - 64*k + 9) + 1 * (15*k^2 - 9*k + 1) + -(b) * (150*k^2 - 105*k + 14) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 60*k^2 - 41*k + 5 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 0) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 90*k^2 - 64*k + 9 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - 6*k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 30*k^2 - 23*k + 5 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * ((d) * (90*k^2 - 64*k + 9) + 1 * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14)) = (60*k^2 - 41*k + 5) * ((9 * k + 0) + 1 - a - d) + (90*k^2 - 64*k + 9) * (-a - 6*k - 1) + (30*k^2 - 23*k + 5) := by ring
    have h0 : (0:ℝ) ≤ (1) * ((d) * (90*k^2 - 64*k + 9) + 1 * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 60*k^2 - 41*k + 5 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 10*k - 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + 6*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (4) * ((d) * (90*k^2 - 64*k + 9) + 1 * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14)) = (60*k^2 - 41*k + 5) * (-10*a - 4*d) + (10*k - 6) * (a + 6*k) + (4) := by ring
    have h0 : (0:ℝ) ≤ (4) * ((d) * (90*k^2 - 64*k + 9) + 1 * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f4_neg_0_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : True) :
    (d) * (90*k^2 - 64*k + 9) + 1 * (15*k^2 - 9*k + 1) + -(b) * (150*k^2 - 105*k + 14) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 10*k - 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 60*k^2 - 41*k + 5 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 60*k^2 - 46*k + 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (4) * (-((d) * (90*k^2 - 64*k + 9) + 1 * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14))) = (10*k - 6) * (-a) + (60*k^2 - 41*k + 5) * (10*a + 4*d - 2) + (60*k^2 - 46*k + 6) := by ring
  have h0 : (0:ℝ) ≤ (4) * (-((d) * (90*k^2 - 64*k + 9) + 1 * (15*k^2 - 9*k + 1) + -(a + d) * (150*k^2 - 105*k + 14))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_pos_0_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : (0:ℝ) ≤ -a - 6*k - 1 ∨ (0:ℝ) ≤ a + 6*k) :
    0 ≤ (d) * (18*k - 2) + 1 * (3*k) + -(b) * (30*k - 3) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 12*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 0) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 18*k - 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - 6*k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 6*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * ((d) * (18*k - 2) + 1 * (3*k) + -(a + d) * (30*k - 3)) = (12*k - 1) * ((9 * k + 0) + 1 - a - d) + (18*k - 2) * (-a - 6*k - 1) + (6*k - 1) := by ring
    have h0 : (0:ℝ) ≤ (1) * ((d) * (18*k - 2) + 1 * (3*k) + -(a + d) * (30*k - 3)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 12*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + 6*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (4) * ((d) * (18*k - 2) + 1 * (3*k) + -(a + d) * (30*k - 3)) = (12*k - 1) * (-10*a - 4*d) + (2) * (a + 6*k) + (0) := by ring
    have h0 : (0:ℝ) ≤ (4) * ((d) * (18*k - 2) + 1 * (3*k) + -(a + d) * (30*k - 3)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f4_neg_0_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : True) :
    (d) * (18*k - 2) + 1 * (3*k) + -(b) * (30*k - 3) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 12*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 12*k - 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (4) * (-((d) * (18*k - 2) + 1 * (3*k) + -(a + d) * (30*k - 3))) = (2) * (-a) + (12*k - 1) * (10*a + 4*d - 2) + (12*k - 2) := by ring
  have h0 : (0:ℝ) ≤ (4) * (-((d) * (18*k - 2) + 1 * (3*k) + -(a + d) * (30*k - 3))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_pos_0_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : (0:ℝ) ≤ -a - 6*k - 1 ∨ (0:ℝ) ≤ a + 6*k) :
    0 ≤ (d) * (36*k - 1) + 1 * (6*k) + -(b) * (60*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 24*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 0) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 36*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - 6*k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 12*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * ((d) * (36*k - 1) + 1 * (6*k) + -(a + d) * (60*k - 1)) = (24*k) * ((9 * k + 0) + 1 - a - d) + (36*k - 1) * (-a - 6*k - 1) + (12*k - 1) := by ring
    have h0 : (0:ℝ) ≤ (1) * ((d) * (36*k - 1) + 1 * (6*k) + -(a + d) * (60*k - 1)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 6*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + 6*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * ((d) * (36*k - 1) + 1 * (6*k) + -(a + d) * (60*k - 1)) = (6*k) * (-10*a - 4*d) + (1) * (a + 6*k) + (0) := by ring
    have h0 : (0:ℝ) ≤ (1) * ((d) * (36*k - 1) + 1 * (6*k) + -(a + d) * (60*k - 1)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f4_neg_0_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 0) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 0 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : True) :
    (d) * (36*k - 1) + 1 * (6*k) + -(b) * (60*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 6*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 6*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-((d) * (36*k - 1) + 1 * (6*k) + -(a + d) * (60*k - 1))) = (1) * (-a) + (6*k) * (10*a + 4*d - 2) + (6*k) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-((d) * (36*k - 1) + 1 * (6*k) + -(a + d) * (60*k - 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma tri0 (k : ℝ) (hk : 1 ≤ k) : ∀ i, 0 < (V0 k i).2 ∧ (V0 k i).2 < (V0 k i).1 ∧ (V0 k i).1 + (V0 k i).2 < 1 ∧ (V0 k i).1 < 1 := by
  intro i
  fin_cases i
  · have hD := D0_0 _ hk
    simp only [V0]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (6) / (10) + (1) / (10) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D0_1 _ hk
    simp only [V0]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (54*k) / (90*k - 1) + (9*k) / (90*k - 1) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D0_2 _ hk
    simp only [V0]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (18*k - 1) / (30*k - 2) + (3*k) / (30*k - 2) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D0_3 _ hk
    simp only [V0]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (90*k^2 - 56*k + 6) / (150*k^2 - 95*k + 11) + (15*k^2 - 8*k + 1) / (150*k^2 - 95*k + 11) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D0_4 _ hk
    simp only [V0]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (90*k^2 - 64*k + 9) / (150*k^2 - 105*k + 14) + (15*k^2 - 9*k + 1) / (150*k^2 - 105*k + 14) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D0_5 _ hk
    simp only [V0]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (18*k - 2) / (30*k - 3) + (3*k) / (30*k - 3) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D0_6 _ hk
    simp only [V0]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (36*k - 1) / (60*k - 1) + (6*k) / (60*k - 1) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma side0 (k : ℕ) (hk : 1 ≤ k) : ∀ l ∈ allLinesFinset (9 * k + 0), SameSide (V0 k) l := by
  intro l hl
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hv := valid_of_mem_allLinesFinset hl
  unfold SameSide
  cases l with
  | x0 =>
    left
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri0 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | x1 =>
    left
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri0 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | y0 =>
    left
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri0 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | y1 =>
    left
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri0 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | diag1 =>
    left
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri0 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | diag2 =>
    right
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri0 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | f1 a b =>
    obtain ⟨ha, ha0, hb, hbn, h2⟩ := hv
    push_cast at ha hbn
    have c : (1 ≤ 6 - (b - a) - 10 * a) ∨ ¬ (1 ≤ 6 - (b - a) - 10 * a) := em _
    rcases c with c | c
    · left
      have cz : 1 ≤ 6 - (b - a) - 10 * a := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f1_pos_0_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f1 a b) ((6) / (10), (1) / (10))
        rw [eval_div _ _ _ _ (D0_0 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_0_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f1 a b) ((54*k) / (90*k - 1), (9*k) / (90*k - 1))
        rw [eval_div _ _ _ _ (D0_1 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_0_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f1 a b) ((18*k - 1) / (30*k - 2), (3*k) / (30*k - 2))
        rw [eval_div _ _ _ _ (D0_2 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_0_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - (k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + (k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f1 a b) ((90*k^2 - 56*k + 6) / (150*k^2 - 95*k + 11), (15*k^2 - 8*k + 1) / (150*k^2 - 95*k + 11))
        rw [eval_div _ _ _ _ (D0_3 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_0_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - (k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + (k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f1 a b) ((90*k^2 - 64*k + 9) / (150*k^2 - 105*k + 14), (15*k^2 - 9*k + 1) / (150*k^2 - 105*k + 14))
        rw [eval_div _ _ _ _ (D0_4 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_0_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - (k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + (k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f1 a b) ((18*k - 2) / (30*k - 3), (3*k) / (30*k - 3))
        rw [eval_div _ _ _ _ (D0_5 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_0_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f1 a b) ((36*k - 1) / (60*k - 1), (6*k) / (60*k - 1))
        rw [eval_div _ _ _ _ (D0_6 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · right
      have cz : 6 - (b - a) - 10 * a ≤ 0 := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f1_neg_0_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f1 a b) ((6) / (10), (1) / (10)) ≤ 0
        rw [eval_div _ _ _ _ (D0_0 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_0_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f1 a b) ((54*k) / (90*k - 1), (9*k) / (90*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D0_1 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_0_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f1 a b) ((18*k - 1) / (30*k - 2), (3*k) / (30*k - 2)) ≤ 0
        rw [eval_div _ _ _ _ (D0_2 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_0_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f1 a b) ((90*k^2 - 56*k + 6) / (150*k^2 - 95*k + 11), (15*k^2 - 8*k + 1) / (150*k^2 - 95*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D0_3 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_0_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f1 a b) ((90*k^2 - 64*k + 9) / (150*k^2 - 105*k + 14), (15*k^2 - 9*k + 1) / (150*k^2 - 105*k + 14)) ≤ 0
        rw [eval_div _ _ _ _ (D0_4 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_0_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f1 a b) ((18*k - 2) / (30*k - 3), (3*k) / (30*k - 3)) ≤ 0
        rw [eval_div _ _ _ _ (D0_5 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_0_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f1 a b) ((36*k - 1) / (60*k - 1), (6*k) / (60*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D0_6 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
  | f2 a b =>
    obtain ⟨ha, ha0, hb, hbn, h2⟩ := hv
    push_cast at ha hbn
    have c : (0 ≤ 6 + (b - a) - 10 * b) ∨ ¬ (0 ≤ 6 + (b - a) - 10 * b) := em _
    rcases c with c | c
    · left
      have cz : 0 ≤ 6 + (b - a) - 10 * b := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f2_pos_0_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((6) / (10), (1) / (10))
        rw [eval_div _ _ _ _ (D0_0 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_0_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((54*k) / (90*k - 1), (9*k) / (90*k - 1))
        rw [eval_div _ _ _ _ (D0_1 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_0_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((18*k - 1) / (30*k - 2), (3*k) / (30*k - 2))
        rw [eval_div _ _ _ _ (D0_2 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_0_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((90*k^2 - 56*k + 6) / (150*k^2 - 95*k + 11), (15*k^2 - 8*k + 1) / (150*k^2 - 95*k + 11))
        rw [eval_div _ _ _ _ (D0_3 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_0_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((90*k^2 - 64*k + 9) / (150*k^2 - 105*k + 14), (15*k^2 - 9*k + 1) / (150*k^2 - 105*k + 14))
        rw [eval_div _ _ _ _ (D0_4 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_0_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((18*k - 2) / (30*k - 3), (3*k) / (30*k - 3))
        rw [eval_div _ _ _ _ (D0_5 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_0_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((36*k - 1) / (60*k - 1), (6*k) / (60*k - 1))
        rw [eval_div _ _ _ _ (D0_6 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · right
      have cz : 6 + (b - a) - 10 * b ≤ -1 := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f2_neg_0_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f2 a b) ((6) / (10), (1) / (10)) ≤ 0
        rw [eval_div _ _ _ _ (D0_0 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_0_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f2 a b) ((54*k) / (90*k - 1), (9*k) / (90*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D0_1 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_0_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f2 a b) ((18*k - 1) / (30*k - 2), (3*k) / (30*k - 2)) ≤ 0
        rw [eval_div _ _ _ _ (D0_2 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_0_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-b + (k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ b - (k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change AllLine.eval (.f2 a b) ((90*k^2 - 56*k + 6) / (150*k^2 - 95*k + 11), (15*k^2 - 8*k + 1) / (150*k^2 - 95*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D0_3 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_0_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-b + (k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ b - (k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change AllLine.eval (.f2 a b) ((90*k^2 - 64*k + 9) / (150*k^2 - 105*k + 14), (15*k^2 - 9*k + 1) / (150*k^2 - 105*k + 14)) ≤ 0
        rw [eval_div _ _ _ _ (D0_4 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_0_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-b + (k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ b - (k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change AllLine.eval (.f2 a b) ((18*k - 2) / (30*k - 3), (3*k) / (30*k - 3)) ≤ 0
        rw [eval_div _ _ _ _ (D0_5 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_0_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f2 a b) ((36*k - 1) / (60*k - 1), (6*k) / (60*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D0_6 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
  | f3 a b =>
    obtain ⟨ha, ha0, hb, hbn, h2⟩ := hv
    push_cast at ha hbn
    have c : (1 ≤ 6 * (b - a) - 1 + 10 * a) ∨ ¬ (1 ≤ 6 * (b - a) - 1 + 10 * a) := em _
    rcases c with c | c
    · left
      have cz : 1 ≤ 6 * (b - a) - 1 + 10 * a := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f3_pos_0_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f3 a b) ((6) / (10), (1) / (10))
        rw [eval_div _ _ _ _ (D0_0 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_0_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f3 a b) ((54*k) / (90*k - 1), (9*k) / (90*k - 1))
        rw [eval_div _ _ _ _ (D0_1 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_0_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f3 a b) ((18*k - 1) / (30*k - 2), (3*k) / (30*k - 2))
        rw [eval_div _ _ _ _ (D0_2 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_0_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f3 a b) ((90*k^2 - 56*k + 6) / (150*k^2 - 95*k + 11), (15*k^2 - 8*k + 1) / (150*k^2 - 95*k + 11))
        rw [eval_div _ _ _ _ (D0_3 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_0_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - b - 3*(k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + b + 3*(k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f3 a b) ((90*k^2 - 64*k + 9) / (150*k^2 - 105*k + 14), (15*k^2 - 9*k + 1) / (150*k^2 - 105*k + 14))
        rw [eval_div _ _ _ _ (D0_4 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_0_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - b - 3*(k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + b + 3*(k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f3 a b) ((18*k - 2) / (30*k - 3), (3*k) / (30*k - 3))
        rw [eval_div _ _ _ _ (D0_5 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_0_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-b + 6*(k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ b - 6*(k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f3 a b) ((36*k - 1) / (60*k - 1), (6*k) / (60*k - 1))
        rw [eval_div _ _ _ _ (D0_6 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · right
      have cz : 6 * (b - a) - 1 + 10 * a ≤ -1 := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f3_neg_0_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((6) / (10), (1) / (10)) ≤ 0
        rw [eval_div _ _ _ _ (D0_0 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_0_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((54*k) / (90*k - 1), (9*k) / (90*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D0_1 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_0_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((18*k - 1) / (30*k - 2), (3*k) / (30*k - 2)) ≤ 0
        rw [eval_div _ _ _ _ (D0_2 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_0_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((90*k^2 - 56*k + 6) / (150*k^2 - 95*k + 11), (15*k^2 - 8*k + 1) / (150*k^2 - 95*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D0_3 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_0_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((90*k^2 - 64*k + 9) / (150*k^2 - 105*k + 14), (15*k^2 - 9*k + 1) / (150*k^2 - 105*k + 14)) ≤ 0
        rw [eval_div _ _ _ _ (D0_4 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_0_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((18*k - 2) / (30*k - 3), (3*k) / (30*k - 3)) ≤ 0
        rw [eval_div _ _ _ _ (D0_5 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_0_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((36*k - 1) / (60*k - 1), (6*k) / (60*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D0_6 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
  | f4 a b =>
    obtain ⟨ha, ha0, hb, hbn, h2⟩ := hv
    push_cast at ha hbn
    have c : (1 ≤ 6 * (b - a) + 1 - 10 * b) ∨ ¬ (1 ≤ 6 * (b - a) + 1 - 10 * b) := em _
    rcases c with c | c
    · left
      have cz : 1 ≤ 6 * (b - a) + 1 - 10 * b := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f4_pos_0_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f4 a b) ((6) / (10), (1) / (10))
        rw [eval_div _ _ _ _ (D0_0 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_0_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f4 a b) ((54*k) / (90*k - 1), (9*k) / (90*k - 1))
        rw [eval_div _ _ _ _ (D0_1 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_0_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f4 a b) ((18*k - 1) / (30*k - 2), (3*k) / (30*k - 2))
        rw [eval_div _ _ _ _ (D0_2 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_0_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f4 a b) ((90*k^2 - 56*k + 6) / (150*k^2 - 95*k + 11), (15*k^2 - 8*k + 1) / (150*k^2 - 95*k + 11))
        rw [eval_div _ _ _ _ (D0_3 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_0_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - 6*(k:ℤ) - 1) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + 6*(k:ℤ) := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f4 a b) ((90*k^2 - 64*k + 9) / (150*k^2 - 105*k + 14), (15*k^2 - 9*k + 1) / (150*k^2 - 105*k + 14))
        rw [eval_div _ _ _ _ (D0_4 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_0_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - 6*(k:ℤ) - 1) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + 6*(k:ℤ) := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f4 a b) ((18*k - 2) / (30*k - 3), (3*k) / (30*k - 3))
        rw [eval_div _ _ _ _ (D0_5 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_0_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - 6*(k:ℤ) - 1) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + 6*(k:ℤ) := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f4 a b) ((36*k - 1) / (60*k - 1), (6*k) / (60*k - 1))
        rw [eval_div _ _ _ _ (D0_6 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D0_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · right
      have cz : 6 * (b - a) + 1 - 10 * b ≤ -1 := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f4_neg_0_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f4 a b) ((6) / (10), (1) / (10)) ≤ 0
        rw [eval_div _ _ _ _ (D0_0 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_0_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - b + 3*(k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + b - 3*(k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change AllLine.eval (.f4 a b) ((54*k) / (90*k - 1), (9*k) / (90*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D0_1 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_0_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - b + 3*(k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + b - 3*(k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change AllLine.eval (.f4 a b) ((18*k - 1) / (30*k - 2), (3*k) / (30*k - 2)) ≤ 0
        rw [eval_div _ _ _ _ (D0_2 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_0_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - b + 3*(k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + b - 3*(k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change AllLine.eval (.f4 a b) ((90*k^2 - 56*k + 6) / (150*k^2 - 95*k + 11), (15*k^2 - 8*k + 1) / (150*k^2 - 95*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D0_3 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_0_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f4 a b) ((90*k^2 - 64*k + 9) / (150*k^2 - 105*k + 14), (15*k^2 - 9*k + 1) / (150*k^2 - 105*k + 14)) ≤ 0
        rw [eval_div _ _ _ _ (D0_4 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_0_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f4 a b) ((18*k - 2) / (30*k - 3), (3*k) / (30*k - 3)) ≤ 0
        rw [eval_div _ _ _ _ (D0_5 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_0_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f4 a b) ((36*k - 1) / (60*k - 1), (6*k) / (60*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D0_6 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D0_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
theorem heptagon0 (k : ℕ) (hk : 1 ≤ k) : ∃ p ∈ openRegions (9 * k + 0), sideCount (9 * k + 0) p = 7 := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have mem : ∀ l : AllLine, (l = .x0 ∨ l ∈ drawingLines (9 * k + 0)) → l ∈ allLinesFinset (9 * k + 0) := by
    rintro l (rfl | h)
    · simp [allLinesFinset, squareLines]
    · exact Finset.mem_union_right _ h
  refine heptagon_of_corners (9 * k + 0) (V0 k) ![.f2 (-3) 1, .f1 0 6, .f3 (-9*(k:ℤ)) (6*(k:ℤ)), .f4 (1 - 6*(k:ℤ)) (9*(k:ℤ) - 1), .f1 (1 - (k:ℤ)) (9*(k:ℤ) - 4), .f3 (2 - 9*(k:ℤ)) (6*(k:ℤ) - 1), .f4 (-6*(k:ℤ)) (9*(k:ℤ))] ![.f1 0 6, .f3 (-9*(k:ℤ)) (6*(k:ℤ)), .f4 (1 - 6*(k:ℤ)) (9*(k:ℤ) - 1), .f1 (1 - (k:ℤ)) (9*(k:ℤ) - 4), .f3 (2 - 9*(k:ℤ)) (6*(k:ℤ) - 1), .f4 (-6*(k:ℤ)) (9*(k:ℤ)), .f2 (-3) 1]
    (side0 k hk) ?box ?hL ?hM ?eL ?eM ?det ?inj ?tri
  case hL =>
    intro i
    apply mem; right
    fin_cases i <;> simp [drawingLines, mem_paramPairs] <;> omega
  case hM =>
    intro i
    apply mem; right
    fin_cases i <;> simp [drawingLines, mem_paramPairs] <;> omega
  case box =>
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri0 (k:ℝ) hkR i
    exact ⟨by linarith, h4, h1, by linarith⟩
  case eL =>
    intro i
    fin_cases i
    · change AllLine.eval (.f2 (-3) 1) ((6) / (10), (1) / (10)) = 0
      rw [eval_div _ _ _ _ (D0_0 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f1 0 6) ((54*(k:ℝ)) / (90*(k:ℝ) - 1), (9*(k:ℝ)) / (90*(k:ℝ) - 1)) = 0
      rw [eval_div _ _ _ _ (D0_1 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f3 (-9*(k:ℤ)) (6*(k:ℤ))) ((18*(k:ℝ) - 1) / (30*(k:ℝ) - 2), (3*(k:ℝ)) / (30*(k:ℝ) - 2)) = 0
      rw [eval_div _ _ _ _ (D0_2 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f4 (1 - 6*(k:ℤ)) (9*(k:ℤ) - 1)) ((90*(k:ℝ)^2 - 56*(k:ℝ) + 6) / (150*(k:ℝ)^2 - 95*(k:ℝ) + 11), (15*(k:ℝ)^2 - 8*(k:ℝ) + 1) / (150*(k:ℝ)^2 - 95*(k:ℝ) + 11)) = 0
      rw [eval_div _ _ _ _ (D0_3 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f1 (1 - (k:ℤ)) (9*(k:ℤ) - 4)) ((90*(k:ℝ)^2 - 64*(k:ℝ) + 9) / (150*(k:ℝ)^2 - 105*(k:ℝ) + 14), (15*(k:ℝ)^2 - 9*(k:ℝ) + 1) / (150*(k:ℝ)^2 - 105*(k:ℝ) + 14)) = 0
      rw [eval_div _ _ _ _ (D0_4 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f3 (2 - 9*(k:ℤ)) (6*(k:ℤ) - 1)) ((18*(k:ℝ) - 2) / (30*(k:ℝ) - 3), (3*(k:ℝ)) / (30*(k:ℝ) - 3)) = 0
      rw [eval_div _ _ _ _ (D0_5 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f4 (-6*(k:ℤ)) (9*(k:ℤ))) ((36*(k:ℝ) - 1) / (60*(k:ℝ) - 1), (6*(k:ℝ)) / (60*(k:ℝ) - 1)) = 0
      rw [eval_div _ _ _ _ (D0_6 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
  case eM =>
    intro i
    fin_cases i
    · change AllLine.eval (.f1 0 6) ((6) / (10), (1) / (10)) = 0
      rw [eval_div _ _ _ _ (D0_0 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f3 (-9*(k:ℤ)) (6*(k:ℤ))) ((54*(k:ℝ)) / (90*(k:ℝ) - 1), (9*(k:ℝ)) / (90*(k:ℝ) - 1)) = 0
      rw [eval_div _ _ _ _ (D0_1 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f4 (1 - 6*(k:ℤ)) (9*(k:ℤ) - 1)) ((18*(k:ℝ) - 1) / (30*(k:ℝ) - 2), (3*(k:ℝ)) / (30*(k:ℝ) - 2)) = 0
      rw [eval_div _ _ _ _ (D0_2 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f1 (1 - (k:ℤ)) (9*(k:ℤ) - 4)) ((90*(k:ℝ)^2 - 56*(k:ℝ) + 6) / (150*(k:ℝ)^2 - 95*(k:ℝ) + 11), (15*(k:ℝ)^2 - 8*(k:ℝ) + 1) / (150*(k:ℝ)^2 - 95*(k:ℝ) + 11)) = 0
      rw [eval_div _ _ _ _ (D0_3 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f3 (2 - 9*(k:ℤ)) (6*(k:ℤ) - 1)) ((90*(k:ℝ)^2 - 64*(k:ℝ) + 9) / (150*(k:ℝ)^2 - 105*(k:ℝ) + 14), (15*(k:ℝ)^2 - 9*(k:ℝ) + 1) / (150*(k:ℝ)^2 - 105*(k:ℝ) + 14)) = 0
      rw [eval_div _ _ _ _ (D0_4 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f4 (-6*(k:ℤ)) (9*(k:ℤ))) ((18*(k:ℝ) - 2) / (30*(k:ℝ) - 3), (3*(k:ℝ)) / (30*(k:ℝ) - 3)) = 0
      rw [eval_div _ _ _ _ (D0_5 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f2 (-3) 1) ((36*(k:ℝ) - 1) / (60*(k:ℝ) - 1), (6*(k:ℝ)) / (60*(k:ℝ) - 1)) = 0
      rw [eval_div _ _ _ _ (D0_6 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
  case det =>
    intro i
    have q := mul_nonneg (sub_nonneg.mpr hkR) (sub_nonneg.mpr hkR)
    fin_cases i <;> simp [AllLine.coeffA, AllLine.coeffB] <;> intro h <;> nlinarith
  case inj =>
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso)
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_0 _ hkR).ne' (D0_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_0 _ hkR).ne' (D0_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_0 _ hkR).ne' (D0_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_0 _ hkR).ne' (D0_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_0 _ hkR).ne' (D0_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_0 _ hkR).ne' (D0_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_1 _ hkR).ne' (D0_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_1 _ hkR).ne' (D0_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.snd h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_1 _ hkR).ne' (D0_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_1 _ hkR).ne' (D0_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_1 _ hkR).ne' (D0_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_1 _ hkR).ne' (D0_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_2 _ hkR).ne' (D0_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_2 _ hkR).ne' (D0_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_2 _ hkR).ne' (D0_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_2 _ hkR).ne' (D0_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_2 _ hkR).ne' (D0_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_2 _ hkR).ne' (D0_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_3 _ hkR).ne' (D0_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.snd h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_3 _ hkR).ne' (D0_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_3 _ hkR).ne' (D0_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_3 _ hkR).ne' (D0_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_3 _ hkR).ne' (D0_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_3 _ hkR).ne' (D0_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_4 _ hkR).ne' (D0_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_4 _ hkR).ne' (D0_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_4 _ hkR).ne' (D0_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_4 _ hkR).ne' (D0_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_4 _ hkR).ne' (D0_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.snd h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_4 _ hkR).ne' (D0_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_5 _ hkR).ne' (D0_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_5 _ hkR).ne' (D0_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_5 _ hkR).ne' (D0_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_5 _ hkR).ne' (D0_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_5 _ hkR).ne' (D0_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_5 _ hkR).ne' (D0_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_6 _ hkR).ne' (D0_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_6 _ hkR).ne' (D0_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_6 _ hkR).ne' (D0_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_6 _ hkR).ne' (D0_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.snd h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_6 _ hkR).ne' (D0_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V0] at h'
      rw [div_eq_div_iff (D0_6 _ hkR).ne' (D0_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
  case tri =>
    change (((54*(k:ℝ)) : ℝ) / ((90*(k:ℝ) - 1) : ℝ) - ((6) : ℝ) / ((10) : ℝ)) * (((3*(k:ℝ)) : ℝ) / ((30*(k:ℝ) - 2) : ℝ) - ((1) : ℝ) / ((10) : ℝ)) - (((9*(k:ℝ)) : ℝ) / ((90*(k:ℝ) - 1) : ℝ) - ((1) : ℝ) / ((10) : ℝ)) * (((18*(k:ℝ) - 1) : ℝ) / ((30*(k:ℝ) - 2) : ℝ) - ((6) : ℝ) / ((10) : ℝ)) ≠ 0
    have a0 := (D0_0 (k:ℝ) hkR).ne'
    have a1 := (D0_1 (k:ℝ) hkR).ne'
    have a2 := (D0_2 (k:ℝ) hkR).ne'
    have hN : ((10) : ℝ) > 0 := by
      have t := sub_nonneg.mpr hkR
      nlinarith [t]
    have e : (((54*(k:ℝ)) : ℝ) / ((90*(k:ℝ) - 1) : ℝ) - ((6) : ℝ) / ((10) : ℝ)) * (((3*(k:ℝ)) : ℝ) / ((30*(k:ℝ) - 2) : ℝ) - ((1) : ℝ) / ((10) : ℝ)) - (((9*(k:ℝ)) : ℝ) / ((90*(k:ℝ) - 1) : ℝ) - ((1) : ℝ) / ((10) : ℝ)) * (((18*(k:ℝ) - 1) : ℝ) / ((30*(k:ℝ) - 2) : ℝ) - ((6) : ℝ) / ((10) : ℝ)) = ((10) : ℝ) / (((10) : ℝ) * ((10) : ℝ) * ((90*(k:ℝ) - 1) : ℝ) * ((30*(k:ℝ) - 2) : ℝ)) := by
      rw [div_sub_div _ _ a1 a0, div_sub_div _ _ a2 a0, div_sub_div _ _ a1 a0, div_sub_div _ _ a2 a0,
        div_mul_div_comm, div_mul_div_comm,
        div_sub_div _ _ (mul_ne_zero (mul_ne_zero a1 a0) (mul_ne_zero a2 a0)) (mul_ne_zero (mul_ne_zero a1 a0) (mul_ne_zero a2 a0)),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero a1 a0) (mul_ne_zero a2 a0)) (mul_ne_zero (mul_ne_zero a1 a0) (mul_ne_zero a2 a0)))
          (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 a0) a1) a2)]
      ring
    rw [e]
    exact div_ne_zero hN.ne' (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 a0) a1) a2)
lemma D1_0 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 150*k^2 - 45*k - 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D1_1 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 30*k + 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D1_2 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 60*k + 11 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D1_3 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 10 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D1_4 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 90*k + 11 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D1_5 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 30*k + 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma D1_6 (k : ℝ) (hk : 1 ≤ k) : (0:ℝ) < 150*k^2 - 45*k + 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
def V1 (k : ℝ) : Fin 7 → Point :=
  ![((90*k^2 - 26*k - 1) / (150*k^2 - 45*k - 1), (15*k^2 - 6*k) / (150*k^2 - 45*k - 1)),
    ((18*k + 2) / (30*k + 3), (3*k) / (30*k + 3)),
    ((36*k + 7) / (60*k + 11), (6*k + 1) / (60*k + 11)),
    ((6) / (10), (1) / (10)),
    ((54*k + 6) / (90*k + 11), (9*k + 1) / (90*k + 11)),
    ((18*k + 1) / (30*k + 2), (3*k) / (30*k + 2)),
    ((90*k^2 - 28*k + 1) / (150*k^2 - 45*k + 1), (15*k^2 - 6*k) / (150*k^2 - 45*k + 1))]
lemma f1_pos_1_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 - d - 10 * a)
    (hz : True) :
    0 ≤ 1 * (90*k^2 - 26*k - 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 15*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 15*k^2 - 6*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 10*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (90*k^2 - 26*k - 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k - 1)) = (15*k - 1) * (-a) + (15*k^2 - 6*k) * (-10*a - d + 6) + (10*k - 1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (90*k^2 - 26*k - 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k - 1)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_neg_1_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ -1)
    (hz : (0:ℝ) ≤ -a - k ∨ (0:ℝ) ≤ a + k - 1) :
    1 * (90*k^2 - 26*k - 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 5 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 1) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (10*a + d - 7) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 9 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (-a - k) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (5) * (-1) = (1) * ((9 * k + 1) + 1 - a - d) + (1) * (10*a + d - 7) + (9) * (-a - k) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (5) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 6*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + d - 7) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 15*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-(1 * (90*k^2 - 26*k - 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k - 1))) = (15*k^2 - 6*k) * (10*a + d - 7) + (15*k - 1) * (a + k - 1) + (0) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-(1 * (90*k^2 - 26*k - 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k - 1))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f1_pos_1_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 - d - 10 * a)
    (hz : True) :
    0 ≤ 1 * (18*k + 2) + -(d) * (3*k) + -(a) * (30*k + 3) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 3*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (18*k + 2) + -(d) * (3*k) + -(a) * (30*k + 3)) = (3) * (-a) + (3*k) * (-10*a - d + 6) + (2) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (18*k + 2) + -(d) * (3*k) + -(a) * (30*k + 3)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_neg_1_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ -1)
    (hz : (0:ℝ) ≤ -a - k ∨ (0:ℝ) ≤ a + k - 1) :
    1 * (18*k + 2) + -(d) * (3*k) + -(a) * (30*k + 3) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 5 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 1) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (10*a + d - 7) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 9 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (-a - k) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (5) * (-1) = (1) * ((9 * k + 1) + 1 - a - d) + (1) * (10*a + d - 7) + (9) * (-a - k) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (5) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 3*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + d - 7) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 3 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-(1 * (18*k + 2) + -(d) * (3*k) + -(a) * (30*k + 3))) = (3*k) * (10*a + d - 7) + (3) * (a + k - 1) + (1) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-(1 * (18*k + 2) + -(d) * (3*k) + -(a) * (30*k + 3))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f1_pos_1_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 - d - 10 * a)
    (hz : True) :
    0 ≤ 1 * (36*k + 7) + -(d) * (6*k + 1) + -(a) * (60*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 6*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (36*k + 7) + -(d) * (6*k + 1) + -(a) * (60*k + 11)) = (1) * (-a) + (6*k + 1) * (-10*a - d + 6) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (36*k + 7) + -(d) * (6*k + 1) + -(a) * (60*k + 11)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_neg_1_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ -1)
    (hz : True) :
    1 * (36*k + 7) + -(d) * (6*k + 1) + -(a) * (60*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ ((9 * k + 1) + 1 - a - d) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 54*k + 10 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + d - 7) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 45*k + 5 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (-(1 * (36*k + 7) + -(d) * (6*k + 1) + -(a) * (60*k + 11))) = (1) * ((9 * k + 1) + 1 - a - d) + (54*k + 10) * (10*a + d - 7) + (45*k + 5) := by ring
  have h0 : (0:ℝ) ≤ (9) * (-(1 * (36*k + 7) + -(d) * (6*k + 1) + -(a) * (60*k + 11))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_pos_1_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 - d - 10 * a)
    (hz : True) :
    0 ≤ 1 * (6) + -(d) * (1) + -(a) * (10) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-10*a - d + 6) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (6) + -(d) * (1) + -(a) * (10)) = (1) * (-10*a - d + 6) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (6) + -(d) * (1) + -(a) * (10)) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_neg_1_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ -1)
    (hz : True) :
    1 * (6) + -(d) * (1) + -(a) * (10) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (10*a + d - 7) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (6) + -(d) * (1) + -(a) * (10))) = (1) * (10*a + d - 7) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (6) + -(d) * (1) + -(a) * (10))) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_pos_1_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 - d - 10 * a)
    (hz : True) :
    0 ≤ 1 * (54*k + 6) + -(d) * (9*k + 1) + -(a) * (90*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (54*k + 6) + -(d) * (9*k + 1) + -(a) * (90*k + 11)) = (1) * (-a) + (9*k + 1) * (-10*a - d + 6) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (54*k + 6) + -(d) * (9*k + 1) + -(a) * (90*k + 11)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_neg_1_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ -1)
    (hz : True) :
    1 * (54*k + 6) + -(d) * (9*k + 1) + -(a) * (90*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + d - 7) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (54*k + 6) + -(d) * (9*k + 1) + -(a) * (90*k + 11))) = (1) * (a + (9 * k + 1)) + (9*k + 1) * (10*a + d - 7) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (54*k + 6) + -(d) * (9*k + 1) + -(a) * (90*k + 11))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_pos_1_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 - d - 10 * a)
    (hz : True) :
    0 ≤ 1 * (18*k + 1) + -(d) * (3*k) + -(a) * (30*k + 2) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 3*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (18*k + 1) + -(d) * (3*k) + -(a) * (30*k + 2)) = (2) * (-a) + (3*k) * (-10*a - d + 6) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (18*k + 1) + -(d) * (3*k) + -(a) * (30*k + 2)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_neg_1_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ -1)
    (hz : True) :
    1 * (18*k + 1) + -(d) * (3*k) + -(a) * (30*k + 2) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ ((9 * k + 1) + 1 - a - d) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 27*k + 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + d - 7) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 9*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (-(1 * (18*k + 1) + -(d) * (3*k) + -(a) * (30*k + 2))) = (2) * ((9 * k + 1) + 1 - a - d) + (27*k + 2) * (10*a + d - 7) + (9*k + 1) := by ring
  have h0 : (0:ℝ) ≤ (9) * (-(1 * (18*k + 1) + -(d) * (3*k) + -(a) * (30*k + 2))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_pos_1_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 0 ≤ 6 - d - 10 * a)
    (hz : True) :
    0 ≤ 1 * (90*k^2 - 28*k + 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k + 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 15*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 15*k^2 - 6*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - d + 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 8*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (90*k^2 - 28*k + 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k + 1)) = (15*k + 1) * (-a) + (15*k^2 - 6*k) * (-10*a - d + 6) + (8*k + 1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (90*k^2 - 28*k + 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k + 1)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f1_neg_1_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 - d - 10 * a ≤ -1)
    (hz : (0:ℝ) ≤ -a - k ∨ (0:ℝ) ≤ a + k - 1) :
    1 * (90*k^2 - 28*k + 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k + 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 5 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 1) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (10*a + d - 7) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 9 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (-a - k) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (5) * (-1) = (1) * ((9 * k + 1) + 1 - a - d) + (1) * (10*a + d - 7) + (9) * (-a - k) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (5) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 6*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (10*a + d - 7) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 15*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (a + k - 1) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (-(1 * (90*k^2 - 28*k + 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k + 1))) = (15*k^2 - 6*k) * (10*a + d - 7) + (15*k + 1) * (a + k - 1) + (0) := by ring
    have h0 : (0:ℝ) ≤ (1) * (-(1 * (90*k^2 - 28*k + 1) + -(d) * (15*k^2 - 6*k) + -(a) * (150*k^2 - 45*k + 1))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
lemma f2_pos_1_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 + d - 10 * b)
    (hz : (0:ℝ) ≤ -a - d + k ∨ (0:ℝ) ≤ a + d - k - 1) :
    0 ≤ 1 * (90*k^2 - 26*k - 1) + (d) * (15*k^2 - 6*k) + -(b) * (150*k^2 - 45*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 6*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - 9*d + 5) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 15*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - d + k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 5*k - 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (1 * (90*k^2 - 26*k - 1) + (d) * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k - 1)) = (15*k^2 - 6*k) * (-10*a - 9*d + 5) + (15*k - 1) * (-a - d + k) + (5*k - 1) := by ring
    have h0 : (0:ℝ) ≤ (1) * (1 * (90*k^2 - 26*k - 1) + (d) * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k - 1)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 3 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-10*a - 9*d + 5) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 9 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (a + d - k - 1) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (3) * (-1) = (1) * (a + (9 * k + 1)) + (1) * (-10*a - 9*d + 5) + (9) * (a + d - k - 1) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (3) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
lemma f2_neg_1_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ 0)
    (hz : True) :
    1 * (90*k^2 - 26*k - 1) + (d) * (15*k^2 - 6*k) + -(b) * (150*k^2 - 45*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 15*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 135*k^2 - 39*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 9*d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (-(1 * (90*k^2 - 26*k - 1) + (d) * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k - 1))) = (15*k - 1) * (-a) + (135*k^2 - 39*k - 1) * (10*a + 9*d - 6) + (3) := by ring
  have h0 : (0:ℝ) ≤ (9) * (-(1 * (90*k^2 - 26*k - 1) + (d) * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k - 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_pos_1_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (18*k + 2) + (d) * (3*k) + -(b) * (30*k + 3) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 9*d + 5) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (3) * (1 * (18*k + 2) + (d) * (3*k) + -(a + d) * (30*k + 3)) = (1) * (a + (9 * k + 1)) + (9*k + 1) * (-10*a - 9*d + 5) + (0) := by ring
  have h0 : (0:ℝ) ≤ (3) * (1 * (18*k + 2) + (d) * (3*k) + -(a + d) * (30*k + 3)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_1_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ 0)
    (hz : True) :
    1 * (18*k + 2) + (d) * (3*k) + -(b) * (30*k + 3) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 9*d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (3) * (-(1 * (18*k + 2) + (d) * (3*k) + -(a + d) * (30*k + 3))) = (1) * (-a) + (9*k + 1) * (10*a + 9*d - 6) + (0) := by ring
  have h0 : (0:ℝ) ≤ (3) * (-(1 * (18*k + 2) + (d) * (3*k) + -(a + d) * (30*k + 3))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_pos_1_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (36*k + 7) + (d) * (6*k + 1) + -(b) * (60*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 54*k + 10 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 9*d + 5) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 45*k + 12 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (1 * (36*k + 7) + (d) * (6*k + 1) + -(a + d) * (60*k + 11)) = (1) * (a + (9 * k + 1)) + (54*k + 10) * (-10*a - 9*d + 5) + (45*k + 12) := by ring
  have h0 : (0:ℝ) ≤ (9) * (1 * (36*k + 7) + (d) * (6*k + 1) + -(a + d) * (60*k + 11)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_1_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ 0)
    (hz : True) :
    1 * (36*k + 7) + (d) * (6*k + 1) + -(b) * (60*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + d - 1) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 6*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 9*d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (36*k + 7) + (d) * (6*k + 1) + -(a + d) * (60*k + 11))) = (1) * (a + d - 1) + (6*k + 1) * (10*a + 9*d - 6) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (36*k + 7) + (d) * (6*k + 1) + -(a + d) * (60*k + 11))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_pos_1_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (6) + (d) * (1) + -(b) * (10) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-10*a - 9*d + 5) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (1 * (6) + (d) * (1) + -(a + d) * (10)) = (1) * (-10*a - 9*d + 5) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (1 * (6) + (d) * (1) + -(a + d) * (10)) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_1_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ 0)
    (hz : True) :
    1 * (6) + (d) * (1) + -(b) * (10) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (10*a + 9*d - 6) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-(1 * (6) + (d) * (1) + -(a + d) * (10))) = (1) * (10*a + 9*d - 6) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-(1 * (6) + (d) * (1) + -(a + d) * (10))) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_pos_1_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (54*k + 6) + (d) * (9*k + 1) + -(b) * (90*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 81*k + 10 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 9*d + 5) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 72*k + 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (1 * (54*k + 6) + (d) * (9*k + 1) + -(a + d) * (90*k + 11)) = (1) * (a + (9 * k + 1)) + (81*k + 10) * (-10*a - 9*d + 5) + (72*k + 3) := by ring
  have h0 : (0:ℝ) ≤ (9) * (1 * (54*k + 6) + (d) * (9*k + 1) + -(a + d) * (90*k + 11)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_1_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ 0)
    (hz : True) :
    1 * (54*k + 6) + (d) * (9*k + 1) + -(b) * (90*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 81*k + 10 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 9*d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (-(1 * (54*k + 6) + (d) * (9*k + 1) + -(a + d) * (90*k + 11))) = (1) * (-a) + (81*k + 10) * (10*a + 9*d - 6) + (6) := by ring
  have h0 : (0:ℝ) ≤ (9) * (-(1 * (54*k + 6) + (d) * (9*k + 1) + -(a + d) * (90*k + 11))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_pos_1_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 + d - 10 * b)
    (hz : True) :
    0 ≤ 1 * (18*k + 1) + (d) * (3*k) + -(b) * (30*k + 2) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 27*k + 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 9*d + 5) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 9*k - 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (1 * (18*k + 1) + (d) * (3*k) + -(a + d) * (30*k + 2)) = (2) * (a + (9 * k + 1)) + (27*k + 2) * (-10*a - 9*d + 5) + (9*k - 3) := by ring
  have h0 : (0:ℝ) ≤ (9) * (1 * (18*k + 1) + (d) * (3*k) + -(a + d) * (30*k + 2)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_neg_1_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ 0)
    (hz : True) :
    1 * (18*k + 1) + (d) * (3*k) + -(b) * (30*k + 2) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 27*k + 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 9*d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (-(1 * (18*k + 1) + (d) * (3*k) + -(a + d) * (30*k + 2))) = (2) * (-a) + (27*k + 2) * (10*a + 9*d - 6) + (3) := by ring
  have h0 : (0:ℝ) ≤ (9) * (-(1 * (18*k + 1) + (d) * (3*k) + -(a + d) * (30*k + 2))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f2_pos_1_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 + d - 10 * b)
    (hz : (0:ℝ) ≤ -a - d + k ∨ (0:ℝ) ≤ a + d - k - 1) :
    0 ≤ 1 * (90*k^2 - 28*k + 1) + (d) * (15*k^2 - 6*k) + -(b) * (150*k^2 - 45*k + 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 15*k^2 - 6*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - 9*d + 5) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 15*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - d + k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * (1 * (90*k^2 - 28*k + 1) + (d) * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k + 1)) = (15*k^2 - 6*k) * (-10*a - 9*d + 5) + (15*k + 1) * (-a - d + k) + (k + 1) := by ring
    have h0 : (0:ℝ) ≤ (1) * (1 * (90*k^2 - 28*k + 1) + (d) * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k + 1)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 3 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-10*a - 9*d + 5) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 9 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (a + d - k - 1) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (3) * (-1) = (1) * (a + (9 * k + 1)) + (1) * (-10*a - 9*d + 5) + (9) * (a + d - k - 1) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (3) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
lemma f2_neg_1_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 + d - 10 * b ≤ 0)
    (hz : True) :
    1 * (90*k^2 - 28*k + 1) + (d) * (15*k^2 - 6*k) + -(b) * (150*k^2 - 45*k + 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 9 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 15*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 135*k^2 - 39*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 9*d - 6) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 18*k - 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (9) * (-(1 * (90*k^2 - 28*k + 1) + (d) * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k + 1))) = (15*k + 1) * (-a) + (135*k^2 - 39*k + 1) * (10*a + 9*d - 6) + (18*k - 3) := by ring
  have h0 : (0:ℝ) ≤ (9) * (-(1 * (90*k^2 - 28*k + 1) + (d) * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k + 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_1_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : True) :
    0 ≤ (d) * (90*k^2 - 26*k - 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 10*k - 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 90*k^2 - 26*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 90*k^2 - 16*k - 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * ((d) * (90*k^2 - 26*k - 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k - 1)) = (10*k - 4) * (-a) + (90*k^2 - 26*k - 1) * (10*a + 6*d - 2) + (90*k^2 - 16*k - 2) := by ring
  have h0 : (0:ℝ) ≤ (6) * ((d) * (90*k^2 - 26*k - 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k - 1)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_neg_1_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : (0:ℝ) ≤ -a - d + 6*k ∨ (0:ℝ) ≤ a + d - 6*k - 1) :
    (d) * (90*k^2 - 26*k - 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 60*k^2 - 19*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 10*k - 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - d + 6*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (4) * (-((d) * (90*k^2 - 26*k - 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k - 1))) = (60*k^2 - 19*k) * (-10*a - 6*d) + (10*k - 4) * (-a - d + 6*k) + (0) := by ring
    have h0 : (0:ℝ) ≤ (4) * (-((d) * (90*k^2 - 26*k - 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k - 1))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (a + d - 6*k - 1) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * (-1) = (4) * (a + (9 * k + 1)) + (1) * (-10*a - 6*d) + (6) * (a + d - 6*k - 1) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (2) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
lemma f3_pos_1_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : True) :
    0 ≤ (d) * (18*k + 2) + -1 * (3*k) + (a) * (30*k + 3) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 9*k + 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (3) * ((d) * (18*k + 2) + -1 * (3*k) + (a) * (30*k + 3)) = (1) * (-a) + (9*k + 1) * (10*a + 6*d - 2) + (9*k + 2) := by ring
  have h0 : (0:ℝ) ≤ (3) * ((d) * (18*k + 2) + -1 * (3*k) + (a) * (30*k + 3)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_neg_1_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : (0:ℝ) ≤ -a - d + 6*k ∨ (0:ℝ) ≤ a + d - 6*k - 1) :
    (d) * (18*k + 2) + -1 * (3*k) + (a) * (30*k + 3) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 12*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-a - d + 6*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (4) * (-((d) * (18*k + 2) + -1 * (3*k) + (a) * (30*k + 3))) = (12*k + 1) * (-10*a - 6*d) + (2) * (-a - d + 6*k) + (0) := by ring
    have h0 : (0:ℝ) ≤ (4) * (-((d) * (18*k + 2) + -1 * (3*k) + (a) * (30*k + 3))) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (a + d - 6*k - 1) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * (-1) = (4) * (a + (9 * k + 1)) + (1) * (-10*a - 6*d) + (6) * (a + d - 6*k - 1) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (2) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
lemma f3_pos_1_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : True) :
    0 ≤ (d) * (36*k + 7) + -1 * (6*k + 1) + (a) * (60*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 36*k + 7 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 36*k + 8 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * ((d) * (36*k + 7) + -1 * (6*k + 1) + (a) * (60*k + 11)) = (4) * (-a) + (36*k + 7) * (10*a + 6*d - 2) + (36*k + 8) := by ring
  have h0 : (0:ℝ) ≤ (6) * ((d) * (36*k + 7) + -1 * (6*k + 1) + (a) * (60*k + 11)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_neg_1_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (36*k + 7) + -1 * (6*k + 1) + (a) * (60*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 36*k + 7 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * (-((d) * (36*k + 7) + -1 * (6*k + 1) + (a) * (60*k + 11))) = (4) * (a + (9 * k + 1)) + (36*k + 7) * (-10*a - 6*d) + (2) := by ring
  have h0 : (0:ℝ) ≤ (6) * (-((d) * (36*k + 7) + -1 * (6*k + 1) + (a) * (60*k + 11))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_1_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : True) :
    0 ≤ (d) * (6) + -1 * (1) + (a) * (10) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * ((d) * (6) + -1 * (1) + (a) * (10)) = (1) * (10*a + 6*d - 2) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * ((d) * (6) + -1 * (1) + (a) * (10)) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_neg_1_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (6) + -1 * (1) + (a) * (10) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-((d) * (6) + -1 * (1) + (a) * (10))) = (1) * (-10*a - 6*d) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-((d) * (6) + -1 * (1) + (a) * (10))) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_1_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : True) :
    0 ≤ (d) * (54*k + 6) + -1 * (9*k + 1) + (a) * (90*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * ((d) * (54*k + 6) + -1 * (9*k + 1) + (a) * (90*k + 11)) = (1) * (a + (9 * k + 1)) + (9*k + 1) * (10*a + 6*d - 2) + (0) := by ring
  have h0 : (0:ℝ) ≤ (1) * ((d) * (54*k + 6) + -1 * (9*k + 1) + (a) * (90*k + 11)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_neg_1_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (54*k + 6) + -1 * (9*k + 1) + (a) * (90*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 9*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-((d) * (54*k + 6) + -1 * (9*k + 1) + (a) * (90*k + 11))) = (1) * (-a) + (9*k + 1) * (-10*a - 6*d) + (9*k + 1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-((d) * (54*k + 6) + -1 * (9*k + 1) + (a) * (90*k + 11))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_1_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : True) :
    0 ≤ (d) * (18*k + 1) + -1 * (3*k) + (a) * (30*k + 2) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 18*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * ((d) * (18*k + 1) + -1 * (3*k) + (a) * (30*k + 2)) = (2) * (a + (9 * k + 1)) + (18*k + 1) * (10*a + 6*d - 2) + (0) := by ring
  have h0 : (0:ℝ) ≤ (6) * ((d) * (18*k + 1) + -1 * (3*k) + (a) * (30*k + 2)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_neg_1_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (18*k + 1) + -1 * (3*k) + (a) * (30*k + 2) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 18*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 18*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * (-((d) * (18*k + 1) + -1 * (3*k) + (a) * (30*k + 2))) = (2) * (-a) + (18*k + 1) * (-10*a - 6*d) + (18*k) := by ring
  have h0 : (0:ℝ) ≤ (6) * (-((d) * (18*k + 1) + -1 * (3*k) + (a) * (30*k + 2))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_pos_1_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d - 1 + 10 * a)
    (hz : True) :
    0 ≤ (d) * (90*k^2 - 28*k + 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k + 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 10*k - 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (a + (9 * k + 1)) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 90*k^2 - 28*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 6*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 6*k + 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * ((d) * (90*k^2 - 28*k + 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k + 1)) = (10*k - 4) * (a + (9 * k + 1)) + (90*k^2 - 28*k + 1) * (10*a + 6*d - 2) + (6*k + 6) := by ring
  have h0 : (0:ℝ) ≤ (6) * ((d) * (90*k^2 - 28*k + 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k + 1)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f3_neg_1_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d - 1 + 10 * a ≤ -1)
    (hz : True) :
    (d) * (90*k^2 - 28*k + 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k + 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 10*k - 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 90*k^2 - 28*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 6*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 90*k^2 - 36*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * (-((d) * (90*k^2 - 28*k + 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k + 1))) = (10*k - 4) * (-a) + (90*k^2 - 28*k + 1) * (-10*a - 6*d) + (90*k^2 - 36*k) := by ring
  have h0 : (0:ℝ) ≤ (6) * (-((d) * (90*k^2 - 28*k + 1) + -1 * (15*k^2 - 6*k) + (a) * (150*k^2 - 45*k + 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_pos_1_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : True) :
    0 ≤ (d) * (90*k^2 - 26*k - 1) + 1 * (15*k^2 - 6*k) + -(b) * (150*k^2 - 45*k - 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 10*k - 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 60*k^2 - 19*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 60*k^2 - 24*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (4) * ((d) * (90*k^2 - 26*k - 1) + 1 * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k - 1)) = (10*k - 4) * (-a) + (60*k^2 - 19*k) * (-10*a - 4*d) + (60*k^2 - 24*k) := by ring
  have h0 : (0:ℝ) ≤ (4) * ((d) * (90*k^2 - 26*k - 1) + 1 * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k - 1)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_neg_1_0 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : True) :
    (d) * (90*k^2 - 26*k - 1) + 1 * (15*k^2 - 6*k) + -(b) * (150*k^2 - 45*k - 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 10*k - 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ ((9 * k + 1) + 1 - a - d) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 90*k^2 - 26*k - 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * (-((d) * (90*k^2 - 26*k - 1) + 1 * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k - 1))) = (10*k - 4) * ((9 * k + 1) + 1 - a - d) + (90*k^2 - 26*k - 1) * (10*a + 4*d - 2) + (6) := by ring
  have h0 : (0:ℝ) ≤ (6) * (-((d) * (90*k^2 - 26*k - 1) + 1 * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k - 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_pos_1_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : True) :
    0 ≤ (d) * (18*k + 2) + 1 * (3*k) + -(b) * (30*k + 3) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 12*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 12*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (4) * ((d) * (18*k + 2) + 1 * (3*k) + -(a + d) * (30*k + 3)) = (2) * (-a) + (12*k + 1) * (-10*a - 4*d) + (12*k) := by ring
  have h0 : (0:ℝ) ≤ (4) * ((d) * (18*k + 2) + 1 * (3*k) + -(a + d) * (30*k + 3)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_neg_1_1 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : True) :
    (d) * (18*k + 2) + 1 * (3*k) + -(b) * (30*k + 3) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 3 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ ((9 * k + 1) + 1 - a - d) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 9*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (3) * (-((d) * (18*k + 2) + 1 * (3*k) + -(a + d) * (30*k + 3))) = (1) * ((9 * k + 1) + 1 - a - d) + (9*k + 1) * (10*a + 4*d - 2) + (0) := by ring
  have h0 : (0:ℝ) ≤ (3) * (-((d) * (18*k + 2) + 1 * (3*k) + -(a + d) * (30*k + 3))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_pos_1_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : True) :
    0 ≤ (d) * (36*k + 7) + 1 * (6*k + 1) + -(b) * (60*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 6*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 6*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * ((d) * (36*k + 7) + 1 * (6*k + 1) + -(a + d) * (60*k + 11)) = (1) * (-a) + (6*k + 1) * (-10*a - 4*d) + (6*k + 1) := by ring
  have h0 : (0:ℝ) ≤ (1) * ((d) * (36*k + 7) + 1 * (6*k + 1) + -(a + d) * (60*k + 11)) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_neg_1_2 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : True) :
    (d) * (36*k + 7) + 1 * (6*k + 1) + -(b) * (60*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ ((9 * k + 1) + 1 - a - d) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 36*k + 7 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 0 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (6) * (-((d) * (36*k + 7) + 1 * (6*k + 1) + -(a + d) * (60*k + 11))) = (4) * ((9 * k + 1) + 1 - a - d) + (36*k + 7) * (10*a + 4*d - 2) + (0) := by ring
  have h0 : (0:ℝ) ≤ (6) * (-((d) * (36*k + 7) + 1 * (6*k + 1) + -(a + d) * (60*k + 11))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_pos_1_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : True) :
    0 ≤ (d) * (6) + 1 * (1) + -(b) * (10) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * ((d) * (6) + 1 * (1) + -(a + d) * (10)) = (1) * (-10*a - 4*d) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * ((d) * (6) + 1 * (1) + -(a + d) * (10)) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_neg_1_3 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : True) :
    (d) * (6) + 1 * (1) + -(b) * (10) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
  have p0 := mul_nonneg n0 c0
  have n9 : (0:ℝ) ≤ 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (1) * (-((d) * (6) + 1 * (1) + -(a + d) * (10))) = (1) * (10*a + 4*d - 2) + (1) := by ring
  have h0 : (0:ℝ) ≤ (1) * (-((d) * (6) + 1 * (1) + -(a + d) * (10))) := by
    rw [key]; linarith [p0]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_pos_1_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : (0:ℝ) ≤ -2*a - d + 3*k ∨ (0:ℝ) ≤ 2*a + d - 3*k - 1) :
    0 ≤ (d) * (54*k + 6) + 1 * (9*k + 1) + -(b) * (90*k + 11) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 18*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-2*a - d + 3*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * ((d) * (54*k + 6) + 1 * (9*k + 1) + -(a + d) * (90*k + 11)) = (18*k + 1) * (-10*a - 4*d) + (6) * (-2*a - d + 3*k) + (2) := by ring
    have h0 : (0:ℝ) ≤ (2) * ((d) * (54*k + 6) + 1 * (9*k + 1) + -(a + d) * (90*k + 11)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 1) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (2*a + d - 3*k - 1) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * (-1) = (2) * ((9 * k + 1) + 1 - a - d) + (1) * (-10*a - 4*d) + (6) * (2*a + d - 3*k - 1) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (2) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
lemma f4_neg_1_4 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : True) :
    (d) * (54*k + 6) + 1 * (9*k + 1) + -(b) * (90*k + 11) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 36*k + 5 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 36*k + 6 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (4) * (-((d) * (54*k + 6) + 1 * (9*k + 1) + -(a + d) * (90*k + 11))) = (6) * (-a) + (36*k + 5) * (10*a + 4*d - 2) + (36*k + 6) := by ring
  have h0 : (0:ℝ) ≤ (4) * (-((d) * (54*k + 6) + 1 * (9*k + 1) + -(a + d) * (90*k + 11))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_pos_1_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : (0:ℝ) ≤ -2*a - d + 3*k ∨ (0:ℝ) ≤ 2*a + d - 3*k - 1) :
    0 ≤ (d) * (18*k + 1) + 1 * (3*k) + -(b) * (30*k + 2) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 3*k := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-2*a - d + 3*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (1) * ((d) * (18*k + 1) + 1 * (3*k) + -(a + d) * (30*k + 2)) = (3*k) * (-10*a - 4*d) + (1) * (-2*a - d + 3*k) + (0) := by ring
    have h0 : (0:ℝ) ≤ (1) * ((d) * (18*k + 1) + 1 * (3*k) + -(a + d) * (30*k + 2)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 1) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (2*a + d - 3*k - 1) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * (-1) = (2) * ((9 * k + 1) + 1 - a - d) + (1) * (-10*a - 4*d) + (6) * (2*a + d - 3*k - 1) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (2) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
lemma f4_neg_1_5 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : True) :
    (d) * (18*k + 1) + 1 * (3*k) + -(b) * (30*k + 2) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 12*k + 1 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 12*k + 2 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (4) * (-((d) * (18*k + 1) + 1 * (3*k) + -(a + d) * (30*k + 2))) = (2) * (-a) + (12*k + 1) * (10*a + 4*d - 2) + (12*k + 2) := by ring
  have h0 : (0:ℝ) ≤ (4) * (-((d) * (18*k + 1) + 1 * (3*k) + -(a + d) * (30*k + 2))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma f4_pos_1_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 1 ≤ 6 * d + 1 - 10 * b)
    (hz : (0:ℝ) ≤ -2*a - d + 3*k ∨ (0:ℝ) ≤ 2*a + d - 3*k - 1) :
    0 ≤ (d) * (90*k^2 - 28*k + 1) + 1 * (15*k^2 - 6*k) + -(b) * (150*k^2 - 45*k + 1) := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  rcases hz with hz | hz
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 30*k^2 - 11*k + 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 10*k - 4 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-2*a - d + 3*k) := by linarith
    have p1 := mul_nonneg n1 c1
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * ((d) * (90*k^2 - 28*k + 1) + 1 * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k + 1)) = (30*k^2 - 11*k + 1) * (-10*a - 4*d) + (10*k - 4) * (-2*a - d + 3*k) + (0) := by ring
    have h0 : (0:ℝ) ≤ (2) * ((d) * (90*k^2 - 28*k + 1) + 1 * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k + 1)) := by
      rw [key]; linarith [p0, p1]
    have := (mul_nonneg_iff_of_pos_left hden).mp h0
    linarith
  · have hden : (0:ℝ) < 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have n0 : (0:ℝ) ≤ 2 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c0 : (0:ℝ) ≤ ((9 * k + 1) + 1 - a - d) := by linarith
    have p0 := mul_nonneg n0 c0
    have n1 : (0:ℝ) ≤ 1 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c1 : (0:ℝ) ≤ (-10*a - 4*d) := by linarith
    have p1 := mul_nonneg n1 c1
    have n2 : (0:ℝ) ≤ 6 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have c2 : (0:ℝ) ≤ (2*a + d - 3*k - 1) := by linarith
    have p2 := mul_nonneg n2 c2
    have n9 : (0:ℝ) ≤ 0 := by
      nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
    have key : (2) * (-1) = (2) * ((9 * k + 1) + 1 - a - d) + (1) * (-10*a - 4*d) + (6) * (2*a + d - 3*k - 1) + (0) := by ring
    exfalso
    have : (0:ℝ) ≤ (2) * (-1) := by rw [key]; linarith [p0, p1, p2]
    linarith
lemma f4_neg_1_6 (k a b d : ℝ) (hk : 1 ≤ k) (hd : d = b - a) (ha : -(9 * k + 1) ≤ a) (ha0 : a ≤ 0)
    (hb : 1 ≤ b) (hbn : b ≤ 9 * k + 1 + 1) (h2 : 2 ≤ d) (hm : 6 * d + 1 - 10 * b ≤ -1)
    (hz : True) :
    (d) * (90*k^2 - 28*k + 1) + 1 * (15*k^2 - 6*k) + -(b) * (150*k^2 - 45*k + 1) ≤ 0 := by
  have k0 := sub_nonneg.mpr hk
  have hb' : b = a + d := by linarith
  subst hb'
  have hden : (0:ℝ) < 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have n0 : (0:ℝ) ≤ 10*k - 4 := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c0 : (0:ℝ) ≤ (-a) := by linarith
  have p0 := mul_nonneg n0 c0
  have n1 : (0:ℝ) ≤ 60*k^2 - 17*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have c1 : (0:ℝ) ≤ (10*a + 4*d - 2) := by linarith
  have p1 := mul_nonneg n1 c1
  have n9 : (0:ℝ) ≤ 60*k^2 - 10*k := by
    nlinarith [k0, mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0, mul_nonneg (mul_nonneg k0 k0) (mul_nonneg k0 k0)]
  have key : (4) * (-((d) * (90*k^2 - 28*k + 1) + 1 * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k + 1))) = (10*k - 4) * (-a) + (60*k^2 - 17*k) * (10*a + 4*d - 2) + (60*k^2 - 10*k) := by ring
  have h0 : (0:ℝ) ≤ (4) * (-((d) * (90*k^2 - 28*k + 1) + 1 * (15*k^2 - 6*k) + -(a + d) * (150*k^2 - 45*k + 1))) := by
    rw [key]; linarith [p0, p1]
  have := (mul_nonneg_iff_of_pos_left hden).mp h0
  linarith
lemma tri1 (k : ℝ) (hk : 1 ≤ k) : ∀ i, 0 < (V1 k i).2 ∧ (V1 k i).2 < (V1 k i).1 ∧ (V1 k i).1 + (V1 k i).2 < 1 ∧ (V1 k i).1 < 1 := by
  intro i
  fin_cases i
  · have hD := D1_0 _ hk
    simp only [V1]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (90*k^2 - 26*k - 1) / (150*k^2 - 45*k - 1) + (15*k^2 - 6*k) / (150*k^2 - 45*k - 1) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D1_1 _ hk
    simp only [V1]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (18*k + 2) / (30*k + 3) + (3*k) / (30*k + 3) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D1_2 _ hk
    simp only [V1]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (36*k + 7) / (60*k + 11) + (6*k + 1) / (60*k + 11) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D1_3 _ hk
    simp only [V1]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (6) / (10) + (1) / (10) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D1_4 _ hk
    simp only [V1]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (54*k + 6) / (90*k + 11) + (9*k + 1) / (90*k + 11) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D1_5 _ hk
    simp only [V1]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (18*k + 1) / (30*k + 2) + (3*k) / (30*k + 2) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
  · have hD := D1_6 _ hk
    simp only [V1]
    refine ⟨div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]) hD, (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]),
      ?_, (div_lt_one hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)])⟩
    show (90*k^2 - 28*k + 1) / (150*k^2 - 45*k + 1) + (15*k^2 - 6*k) / (150*k^2 - 45*k + 1) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)]
lemma side1 (k : ℕ) (hk : 1 ≤ k) : ∀ l ∈ allLinesFinset (9 * k + 1), SameSide (V1 k) l := by
  intro l hl
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hv := valid_of_mem_allLinesFinset hl
  unfold SameSide
  cases l with
  | x0 =>
    left
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri1 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | x1 =>
    left
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri1 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | y0 =>
    left
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri1 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | y1 =>
    left
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri1 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | diag1 =>
    left
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri1 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | diag2 =>
    right
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri1 (k:ℝ) hkR i
    simp [AllLine.eval, AllLine.coeffA, AllLine.coeffB, AllLine.coeffC]
    linarith
  | f1 a b =>
    obtain ⟨ha, ha0, hb, hbn, h2⟩ := hv
    push_cast at ha hbn
    have c : (0 ≤ 6 - (b - a) - 10 * a) ∨ ¬ (0 ≤ 6 - (b - a) - 10 * a) := em _
    rcases c with c | c
    · left
      have cz : 0 ≤ 6 - (b - a) - 10 * a := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f1_pos_1_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f1 a b) ((90*k^2 - 26*k - 1) / (150*k^2 - 45*k - 1), (15*k^2 - 6*k) / (150*k^2 - 45*k - 1))
        rw [eval_div _ _ _ _ (D1_0 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_1_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f1 a b) ((18*k + 2) / (30*k + 3), (3*k) / (30*k + 3))
        rw [eval_div _ _ _ _ (D1_1 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_1_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f1 a b) ((36*k + 7) / (60*k + 11), (6*k + 1) / (60*k + 11))
        rw [eval_div _ _ _ _ (D1_2 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_1_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f1 a b) ((6) / (10), (1) / (10))
        rw [eval_div _ _ _ _ (D1_3 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_1_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f1 a b) ((54*k + 6) / (90*k + 11), (9*k + 1) / (90*k + 11))
        rw [eval_div _ _ _ _ (D1_4 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_1_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f1 a b) ((18*k + 1) / (30*k + 2), (3*k) / (30*k + 2))
        rw [eval_div _ _ _ _ (D1_5 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_pos_1_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f1 a b) ((90*k^2 - 28*k + 1) / (150*k^2 - 45*k + 1), (15*k^2 - 6*k) / (150*k^2 - 45*k + 1))
        rw [eval_div _ _ _ _ (D1_6 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · right
      have cz : 6 - (b - a) - 10 * a ≤ -1 := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f1_neg_1_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - (k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + (k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change AllLine.eval (.f1 a b) ((90*k^2 - 26*k - 1) / (150*k^2 - 45*k - 1), (15*k^2 - 6*k) / (150*k^2 - 45*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D1_0 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_1_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - (k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + (k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change AllLine.eval (.f1 a b) ((18*k + 2) / (30*k + 3), (3*k) / (30*k + 3)) ≤ 0
        rw [eval_div _ _ _ _ (D1_1 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_1_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f1 a b) ((36*k + 7) / (60*k + 11), (6*k + 1) / (60*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D1_2 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_1_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f1 a b) ((6) / (10), (1) / (10)) ≤ 0
        rw [eval_div _ _ _ _ (D1_3 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_1_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f1 a b) ((54*k + 6) / (90*k + 11), (9*k + 1) / (90*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D1_4 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_1_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f1 a b) ((18*k + 1) / (30*k + 2), (3*k) / (30*k + 2)) ≤ 0
        rw [eval_div _ _ _ _ (D1_5 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f1_neg_1_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - (k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + (k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change AllLine.eval (.f1 a b) ((90*k^2 - 28*k + 1) / (150*k^2 - 45*k + 1), (15*k^2 - 6*k) / (150*k^2 - 45*k + 1)) ≤ 0
        rw [eval_div _ _ _ _ (D1_6 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
  | f2 a b =>
    obtain ⟨ha, ha0, hb, hbn, h2⟩ := hv
    push_cast at ha hbn
    have c : (1 ≤ 6 + (b - a) - 10 * b) ∨ ¬ (1 ≤ 6 + (b - a) - 10 * b) := em _
    rcases c with c | c
    · left
      have cz : 1 ≤ 6 + (b - a) - 10 * b := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f2_pos_1_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-b + (k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ b - (k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f2 a b) ((90*k^2 - 26*k - 1) / (150*k^2 - 45*k - 1), (15*k^2 - 6*k) / (150*k^2 - 45*k - 1))
        rw [eval_div _ _ _ _ (D1_0 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_1_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((18*k + 2) / (30*k + 3), (3*k) / (30*k + 3))
        rw [eval_div _ _ _ _ (D1_1 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_1_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((36*k + 7) / (60*k + 11), (6*k + 1) / (60*k + 11))
        rw [eval_div _ _ _ _ (D1_2 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_1_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((6) / (10), (1) / (10))
        rw [eval_div _ _ _ _ (D1_3 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_1_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((54*k + 6) / (90*k + 11), (9*k + 1) / (90*k + 11))
        rw [eval_div _ _ _ _ (D1_4 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_1_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f2 a b) ((18*k + 1) / (30*k + 2), (3*k) / (30*k + 2))
        rw [eval_div _ _ _ _ (D1_5 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_pos_1_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-b + (k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ b - (k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f2 a b) ((90*k^2 - 28*k + 1) / (150*k^2 - 45*k + 1), (15*k^2 - 6*k) / (150*k^2 - 45*k + 1))
        rw [eval_div _ _ _ _ (D1_6 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · right
      have cz : 6 + (b - a) - 10 * b ≤ 0 := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f2_neg_1_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f2 a b) ((90*k^2 - 26*k - 1) / (150*k^2 - 45*k - 1), (15*k^2 - 6*k) / (150*k^2 - 45*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D1_0 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_1_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f2 a b) ((18*k + 2) / (30*k + 3), (3*k) / (30*k + 3)) ≤ 0
        rw [eval_div _ _ _ _ (D1_1 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_1_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f2 a b) ((36*k + 7) / (60*k + 11), (6*k + 1) / (60*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D1_2 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_1_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f2 a b) ((6) / (10), (1) / (10)) ≤ 0
        rw [eval_div _ _ _ _ (D1_3 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_1_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f2 a b) ((54*k + 6) / (90*k + 11), (9*k + 1) / (90*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D1_4 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_1_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f2 a b) ((18*k + 1) / (30*k + 2), (3*k) / (30*k + 2)) ≤ 0
        rw [eval_div _ _ _ _ (D1_5 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f2_neg_1_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f2 a b) ((90*k^2 - 28*k + 1) / (150*k^2 - 45*k + 1), (15*k^2 - 6*k) / (150*k^2 - 45*k + 1)) ≤ 0
        rw [eval_div _ _ _ _ (D1_6 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
  | f3 a b =>
    obtain ⟨ha, ha0, hb, hbn, h2⟩ := hv
    push_cast at ha hbn
    have c : (1 ≤ 6 * (b - a) - 1 + 10 * a) ∨ ¬ (1 ≤ 6 * (b - a) - 1 + 10 * a) := em _
    rcases c with c | c
    · left
      have cz : 1 ≤ 6 * (b - a) - 1 + 10 * a := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f3_pos_1_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f3 a b) ((90*k^2 - 26*k - 1) / (150*k^2 - 45*k - 1), (15*k^2 - 6*k) / (150*k^2 - 45*k - 1))
        rw [eval_div _ _ _ _ (D1_0 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_1_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f3 a b) ((18*k + 2) / (30*k + 3), (3*k) / (30*k + 3))
        rw [eval_div _ _ _ _ (D1_1 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_1_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f3 a b) ((36*k + 7) / (60*k + 11), (6*k + 1) / (60*k + 11))
        rw [eval_div _ _ _ _ (D1_2 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_1_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f3 a b) ((6) / (10), (1) / (10))
        rw [eval_div _ _ _ _ (D1_3 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_1_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f3 a b) ((54*k + 6) / (90*k + 11), (9*k + 1) / (90*k + 11))
        rw [eval_div _ _ _ _ (D1_4 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_1_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f3 a b) ((18*k + 1) / (30*k + 2), (3*k) / (30*k + 2))
        rw [eval_div _ _ _ _ (D1_5 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_pos_1_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f3 a b) ((90*k^2 - 28*k + 1) / (150*k^2 - 45*k + 1), (15*k^2 - 6*k) / (150*k^2 - 45*k + 1))
        rw [eval_div _ _ _ _ (D1_6 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · right
      have cz : 6 * (b - a) - 1 + 10 * a ≤ -1 := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f3_neg_1_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-b + 6*(k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ b - 6*(k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change AllLine.eval (.f3 a b) ((90*k^2 - 26*k - 1) / (150*k^2 - 45*k - 1), (15*k^2 - 6*k) / (150*k^2 - 45*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D1_0 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_1_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-b + 6*(k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ b - 6*(k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change AllLine.eval (.f3 a b) ((18*k + 2) / (30*k + 3), (3*k) / (30*k + 3)) ≤ 0
        rw [eval_div _ _ _ _ (D1_1 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_1_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((36*k + 7) / (60*k + 11), (6*k + 1) / (60*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D1_2 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_1_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((6) / (10), (1) / (10)) ≤ 0
        rw [eval_div _ _ _ _ (D1_3 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_1_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((54*k + 6) / (90*k + 11), (9*k + 1) / (90*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D1_4 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_1_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((18*k + 1) / (30*k + 2), (3*k) / (30*k + 2)) ≤ 0
        rw [eval_div _ _ _ _ (D1_5 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f3_neg_1_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f3 a b) ((90*k^2 - 28*k + 1) / (150*k^2 - 45*k + 1), (15*k^2 - 6*k) / (150*k^2 - 45*k + 1)) ≤ 0
        rw [eval_div _ _ _ _ (D1_6 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
  | f4 a b =>
    obtain ⟨ha, ha0, hb, hbn, h2⟩ := hv
    push_cast at ha hbn
    have c : (1 ≤ 6 * (b - a) + 1 - 10 * b) ∨ ¬ (1 ≤ 6 * (b - a) + 1 - 10 * b) := em _
    rcases c with c | c
    · left
      have cz : 1 ≤ 6 * (b - a) + 1 - 10 * b := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f4_pos_1_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f4 a b) ((90*k^2 - 26*k - 1) / (150*k^2 - 45*k - 1), (15*k^2 - 6*k) / (150*k^2 - 45*k - 1))
        rw [eval_div _ _ _ _ (D1_0 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_1_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f4 a b) ((18*k + 2) / (30*k + 3), (3*k) / (30*k + 3))
        rw [eval_div _ _ _ _ (D1_1 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_1_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f4 a b) ((36*k + 7) / (60*k + 11), (6*k + 1) / (60*k + 11))
        rw [eval_div _ _ _ _ (D1_2 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_1_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change 0 ≤ AllLine.eval (.f4 a b) ((6) / (10), (1) / (10))
        rw [eval_div _ _ _ _ (D1_3 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_1_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - b + 3*(k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + b - 3*(k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f4 a b) ((54*k + 6) / (90*k + 11), (9*k + 1) / (90*k + 11))
        rw [eval_div _ _ _ _ (D1_4 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_1_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - b + 3*(k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + b - 3*(k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f4 a b) ((18*k + 1) / (30*k + 2), (3*k) / (30*k + 2))
        rw [eval_div _ _ _ _ (D1_5 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_pos_1_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR (by
            rcases le_or_gt 0 (-a - b + 3*(k:ℤ)) with q | q
            · left; have := (Int.cast_le (R := ℝ)).mpr q; push_cast at this; linarith
            · right; have q2 : 0 ≤ a + b - 3*(k:ℤ) - 1 := by omega
              have := (Int.cast_le (R := ℝ)).mpr q2; push_cast at this; linarith)
        change 0 ≤ AllLine.eval (.f4 a b) ((90*k^2 - 28*k + 1) / (150*k^2 - 45*k + 1), (15*k^2 - 6*k) / (150*k^2 - 45*k + 1))
        rw [eval_div _ _ _ _ (D1_6 (k:ℝ) hkR).ne']
        refine div_nonneg (le_of_le_of_eq h ?_) (D1_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · right
      have cz : 6 * (b - a) + 1 - 10 * b ≤ -1 := by omega
      have cR := (Int.cast_le (R := ℝ)).mpr cz
      have haR := (Int.cast_le (R := ℝ)).mpr ha
      have ha0R := (Int.cast_le (R := ℝ)).mpr ha0
      have hbR := (Int.cast_le (R := ℝ)).mpr hb
      have hbnR := (Int.cast_le (R := ℝ)).mpr hbn
      have h2R := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at cR haR ha0R hbR hbnR h2R
      intro i
      fin_cases i
      · have h := f4_neg_1_0 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f4 a b) ((90*k^2 - 26*k - 1) / (150*k^2 - 45*k - 1), (15*k^2 - 6*k) / (150*k^2 - 45*k - 1)) ≤ 0
        rw [eval_div _ _ _ _ (D1_0 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_0 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_1_1 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f4 a b) ((18*k + 2) / (30*k + 3), (3*k) / (30*k + 3)) ≤ 0
        rw [eval_div _ _ _ _ (D1_1 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_1 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_1_2 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f4 a b) ((36*k + 7) / (60*k + 11), (6*k + 1) / (60*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D1_2 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_2 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_1_3 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f4 a b) ((6) / (10), (1) / (10)) ≤ 0
        rw [eval_div _ _ _ _ (D1_3 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_3 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_1_4 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f4 a b) ((54*k + 6) / (90*k + 11), (9*k + 1) / (90*k + 11)) ≤ 0
        rw [eval_div _ _ _ _ (D1_4 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_4 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_1_5 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f4 a b) ((18*k + 1) / (30*k + 2), (3*k) / (30*k + 2)) ≤ 0
        rw [eval_div _ _ _ _ (D1_5 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_5 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
      · have h := f4_neg_1_6 (k:ℝ) a b ((b:ℝ) - a) hkR rfl (by simpa using haR) ha0R hbR (by simpa using hbnR) h2R cR trivial
        change AllLine.eval (.f4 a b) ((90*k^2 - 28*k + 1) / (150*k^2 - 45*k + 1), (15*k^2 - 6*k) / (150*k^2 - 45*k + 1)) ≤ 0
        rw [eval_div _ _ _ _ (D1_6 (k:ℝ) hkR).ne']
        refine div_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ h) (D1_6 (k:ℝ) hkR).le
        simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
theorem heptagon1 (k : ℕ) (hk : 1 ≤ k) : ∃ p ∈ openRegions (9 * k + 1), sideCount (9 * k + 1) p = 7 := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have mem : ∀ l : AllLine, (l = .x0 ∨ l ∈ drawingLines (9 * k + 1)) → l ∈ allLinesFinset (9 * k + 1) := by
    rintro l (rfl | h)
    · simp [allLinesFinset, squareLines]
    · exact Finset.mem_union_right _ h
  refine heptagon_of_corners (9 * k + 1) (V1 k) ![.f1 (1 - (k:ℤ)) (9*(k:ℤ) - 2), .f3 (-9*(k:ℤ)) (6*(k:ℤ)), .f4 (-6*(k:ℤ) - 1) (9*(k:ℤ) + 2), .f2 (-3) 1, .f1 0 6, .f3 (-9*(k:ℤ) - 1) (6*(k:ℤ) + 1), .f4 (-6*(k:ℤ)) (9*(k:ℤ))] ![.f3 (-9*(k:ℤ)) (6*(k:ℤ)), .f4 (-6*(k:ℤ) - 1) (9*(k:ℤ) + 2), .f2 (-3) 1, .f1 0 6, .f3 (-9*(k:ℤ) - 1) (6*(k:ℤ) + 1), .f4 (-6*(k:ℤ)) (9*(k:ℤ)), .f1 (1 - (k:ℤ)) (9*(k:ℤ) - 2)]
    (side1 k hk) ?box ?hL ?hM ?eL ?eM ?det ?inj ?tri
  case hL =>
    intro i
    apply mem; right
    fin_cases i <;> simp [drawingLines, mem_paramPairs] <;> omega
  case hM =>
    intro i
    apply mem; right
    fin_cases i <;> simp [drawingLines, mem_paramPairs] <;> omega
  case box =>
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := tri1 (k:ℝ) hkR i
    exact ⟨by linarith, h4, h1, by linarith⟩
  case eL =>
    intro i
    fin_cases i
    · change AllLine.eval (.f1 (1 - (k:ℤ)) (9*(k:ℤ) - 2)) ((90*(k:ℝ)^2 - 26*(k:ℝ) - 1) / (150*(k:ℝ)^2 - 45*(k:ℝ) - 1), (15*(k:ℝ)^2 - 6*(k:ℝ)) / (150*(k:ℝ)^2 - 45*(k:ℝ) - 1)) = 0
      rw [eval_div _ _ _ _ (D1_0 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f3 (-9*(k:ℤ)) (6*(k:ℤ))) ((18*(k:ℝ) + 2) / (30*(k:ℝ) + 3), (3*(k:ℝ)) / (30*(k:ℝ) + 3)) = 0
      rw [eval_div _ _ _ _ (D1_1 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f4 (-6*(k:ℤ) - 1) (9*(k:ℤ) + 2)) ((36*(k:ℝ) + 7) / (60*(k:ℝ) + 11), (6*(k:ℝ) + 1) / (60*(k:ℝ) + 11)) = 0
      rw [eval_div _ _ _ _ (D1_2 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f2 (-3) 1) ((6) / (10), (1) / (10)) = 0
      rw [eval_div _ _ _ _ (D1_3 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f1 0 6) ((54*(k:ℝ) + 6) / (90*(k:ℝ) + 11), (9*(k:ℝ) + 1) / (90*(k:ℝ) + 11)) = 0
      rw [eval_div _ _ _ _ (D1_4 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f3 (-9*(k:ℤ) - 1) (6*(k:ℤ) + 1)) ((18*(k:ℝ) + 1) / (30*(k:ℝ) + 2), (3*(k:ℝ)) / (30*(k:ℝ) + 2)) = 0
      rw [eval_div _ _ _ _ (D1_5 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f4 (-6*(k:ℤ)) (9*(k:ℤ))) ((90*(k:ℝ)^2 - 28*(k:ℝ) + 1) / (150*(k:ℝ)^2 - 45*(k:ℝ) + 1), (15*(k:ℝ)^2 - 6*(k:ℝ)) / (150*(k:ℝ)^2 - 45*(k:ℝ) + 1)) = 0
      rw [eval_div _ _ _ _ (D1_6 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
  case eM =>
    intro i
    fin_cases i
    · change AllLine.eval (.f3 (-9*(k:ℤ)) (6*(k:ℤ))) ((90*(k:ℝ)^2 - 26*(k:ℝ) - 1) / (150*(k:ℝ)^2 - 45*(k:ℝ) - 1), (15*(k:ℝ)^2 - 6*(k:ℝ)) / (150*(k:ℝ)^2 - 45*(k:ℝ) - 1)) = 0
      rw [eval_div _ _ _ _ (D1_0 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f4 (-6*(k:ℤ) - 1) (9*(k:ℤ) + 2)) ((18*(k:ℝ) + 2) / (30*(k:ℝ) + 3), (3*(k:ℝ)) / (30*(k:ℝ) + 3)) = 0
      rw [eval_div _ _ _ _ (D1_1 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f2 (-3) 1) ((36*(k:ℝ) + 7) / (60*(k:ℝ) + 11), (6*(k:ℝ) + 1) / (60*(k:ℝ) + 11)) = 0
      rw [eval_div _ _ _ _ (D1_2 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f1 0 6) ((6) / (10), (1) / (10)) = 0
      rw [eval_div _ _ _ _ (D1_3 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f3 (-9*(k:ℤ) - 1) (6*(k:ℤ) + 1)) ((54*(k:ℝ) + 6) / (90*(k:ℝ) + 11), (9*(k:ℝ) + 1) / (90*(k:ℝ) + 11)) = 0
      rw [eval_div _ _ _ _ (D1_4 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f4 (-6*(k:ℤ)) (9*(k:ℤ))) ((18*(k:ℝ) + 1) / (30*(k:ℝ) + 2), (3*(k:ℝ)) / (30*(k:ℝ) + 2)) = 0
      rw [eval_div _ _ _ _ (D1_5 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
    · change AllLine.eval (.f1 (1 - (k:ℤ)) (9*(k:ℤ) - 2)) ((90*(k:ℝ)^2 - 28*(k:ℝ) + 1) / (150*(k:ℝ)^2 - 45*(k:ℝ) + 1), (15*(k:ℝ)^2 - 6*(k:ℝ)) / (150*(k:ℝ)^2 - 45*(k:ℝ) + 1)) = 0
      rw [eval_div _ _ _ _ (D1_6 (k:ℝ) hkR).ne', div_eq_zero_iff]
      left
      simp [AllLine.coeffA, AllLine.coeffB, AllLine.coeffC] <;> ring
  case det =>
    intro i
    have q := mul_nonneg (sub_nonneg.mpr hkR) (sub_nonneg.mpr hkR)
    fin_cases i <;> simp [AllLine.coeffA, AllLine.coeffB] <;> intro h <;> nlinarith
  case inj =>
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso)
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_0 _ hkR).ne' (D1_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_0 _ hkR).ne' (D1_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_0 _ hkR).ne' (D1_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_0 _ hkR).ne' (D1_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_0 _ hkR).ne' (D1_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_0 _ hkR).ne' (D1_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_1 _ hkR).ne' (D1_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_1 _ hkR).ne' (D1_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_1 _ hkR).ne' (D1_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_1 _ hkR).ne' (D1_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_1 _ hkR).ne' (D1_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_1 _ hkR).ne' (D1_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_2 _ hkR).ne' (D1_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_2 _ hkR).ne' (D1_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_2 _ hkR).ne' (D1_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_2 _ hkR).ne' (D1_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_2 _ hkR).ne' (D1_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_2 _ hkR).ne' (D1_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_3 _ hkR).ne' (D1_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_3 _ hkR).ne' (D1_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_3 _ hkR).ne' (D1_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_3 _ hkR).ne' (D1_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_3 _ hkR).ne' (D1_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_3 _ hkR).ne' (D1_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_4 _ hkR).ne' (D1_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_4 _ hkR).ne' (D1_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_4 _ hkR).ne' (D1_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_4 _ hkR).ne' (D1_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_4 _ hkR).ne' (D1_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.snd h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_4 _ hkR).ne' (D1_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_5 _ hkR).ne' (D1_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_5 _ hkR).ne' (D1_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_5 _ hkR).ne' (D1_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_5 _ hkR).ne' (D1_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_5 _ hkR).ne' (D1_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_5 _ hkR).ne' (D1_6 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_6 _ hkR).ne' (D1_0 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_6 _ hkR).ne' (D1_1 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_6 _ hkR).ne' (D1_2 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_6 _ hkR).ne' (D1_3 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.snd h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_6 _ hkR).ne' (D1_4 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
    · have h' := congrArg Prod.fst h
      simp [V1] at h'
      rw [div_eq_div_iff (D1_6 _ hkR).ne' (D1_5 _ hkR).ne'] at h'
      have t := sub_nonneg.mpr hkR
      nlinarith [mul_nonneg t t, mul_nonneg (mul_nonneg t t) t, mul_nonneg (mul_nonneg t t) (mul_nonneg t t)]
  case tri =>
    change (((18*(k:ℝ) + 2) : ℝ) / ((30*(k:ℝ) + 3) : ℝ) - ((90*(k:ℝ)^2 - 26*(k:ℝ) - 1) : ℝ) / ((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ)) * (((6*(k:ℝ) + 1) : ℝ) / ((60*(k:ℝ) + 11) : ℝ) - ((15*(k:ℝ)^2 - 6*(k:ℝ)) : ℝ) / ((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ)) - (((3*(k:ℝ)) : ℝ) / ((30*(k:ℝ) + 3) : ℝ) - ((15*(k:ℝ)^2 - 6*(k:ℝ)) : ℝ) / ((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ)) * (((36*(k:ℝ) + 7) : ℝ) / ((60*(k:ℝ) + 11) : ℝ) - ((90*(k:ℝ)^2 - 26*(k:ℝ) - 1) : ℝ) / ((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ)) ≠ 0
    have a0 := (D1_0 (k:ℝ) hkR).ne'
    have a1 := (D1_1 (k:ℝ) hkR).ne'
    have a2 := (D1_2 (k:ℝ) hkR).ne'
    have hN : ((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ) > 0 := by
      have t := sub_nonneg.mpr hkR
      nlinarith [t, pow_nonneg t 2]
    have e : (((18*(k:ℝ) + 2) : ℝ) / ((30*(k:ℝ) + 3) : ℝ) - ((90*(k:ℝ)^2 - 26*(k:ℝ) - 1) : ℝ) / ((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ)) * (((6*(k:ℝ) + 1) : ℝ) / ((60*(k:ℝ) + 11) : ℝ) - ((15*(k:ℝ)^2 - 6*(k:ℝ)) : ℝ) / ((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ)) - (((3*(k:ℝ)) : ℝ) / ((30*(k:ℝ) + 3) : ℝ) - ((15*(k:ℝ)^2 - 6*(k:ℝ)) : ℝ) / ((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ)) * (((36*(k:ℝ) + 7) : ℝ) / ((60*(k:ℝ) + 11) : ℝ) - ((90*(k:ℝ)^2 - 26*(k:ℝ) - 1) : ℝ) / ((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ)) = ((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ) / (((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ) * ((150*(k:ℝ)^2 - 45*(k:ℝ) - 1) : ℝ) * ((30*(k:ℝ) + 3) : ℝ) * ((60*(k:ℝ) + 11) : ℝ)) := by
      rw [div_sub_div _ _ a1 a0, div_sub_div _ _ a2 a0, div_sub_div _ _ a1 a0, div_sub_div _ _ a2 a0,
        div_mul_div_comm, div_mul_div_comm,
        div_sub_div _ _ (mul_ne_zero (mul_ne_zero a1 a0) (mul_ne_zero a2 a0)) (mul_ne_zero (mul_ne_zero a1 a0) (mul_ne_zero a2 a0)),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero a1 a0) (mul_ne_zero a2 a0)) (mul_ne_zero (mul_ne_zero a1 a0) (mul_ne_zero a2 a0)))
          (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 a0) a1) a2)]
      ring
    rw [e]
    exact div_ne_zero hN.ne' (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 a0) a1) a2)
/-- A region with exactly 7 sides exists whenever `n ≡ 0` or `1 (mod 9)`, `n ≥ 9`. -/
theorem heptagon_exists (n : ℕ) (hn : 9 ≤ n) (h : n % 9 = 0 ∨ n % 9 = 1) :
    ∃ p ∈ openRegions n, sideCount n p = 7 := by
  rcases h with h | h
  · have e : n = 9 * (n / 9) + 0 := by omega
    rw [e]; exact heptagon0 _ (by omega)
  · have e : n = 9 * (n / 9) + 1 := by omega
    rw [e]; exact heptagon1 _ (by omega)

/-- Blomberg's conjecture in full: 7 is an upper bound, attained for infinitely many arm lengths. -/
theorem blomberg_max_seven :
    (∀ n : ℕ, ∀ p ∈ openRegions n, sideCount n p ≤ 7) ∧
      {n : ℕ | ∃ p ∈ openRegions n, sideCount n p = 7}.Infinite := by
  refine ⟨OEIS_A337641_FinalClose.main_from_lemma7
    OEIS_A337641_Lemma7.DiamondSystem.diamond_system_impossible, ?_⟩
  refine Set.infinite_of_forall_exists_gt fun a => ⟨9 * (a + 1), ?_, by omega⟩
  exact heptagon_exists _ (by omega) (Or.inl (by omega))

end
end PEM_A337641


theorem OMA.solution : type_of% @OMA.S_oeis_a337641.main :=
  ⟨PEM_A337641.blomberg_max_seven.1, 9, PEM_A337641.heptagon_exists 9 le_rfl (Or.inl rfl)⟩
