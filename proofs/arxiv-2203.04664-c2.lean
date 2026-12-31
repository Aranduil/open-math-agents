import OMAStatements.S_arxiv_2203_04664_c2
-- Credit: @pankajarm
-- The mathematics is by Hiroyuki Miyata and Reiya Nosaka, Complete combinatorial
-- characterization of greedy-drawable trees, arXiv:2203.04664v2 (2023),
-- Lemmas 3.1, 3.3 and 3.4, Propositions 3.2, 4.1 and 5.2, Theorem 5.1,
-- Tables 5 through 13, and by Martin Nöllenburg and Roman Prutkin, Euclidean
-- Greedy Drawings of Trees, arXiv:1306.5224 (2017), Lemmas 2.3, 2.4, 2.14–2.18,
-- 3.1–3.6 and 4.5–4.10, Theorems 4.3 and 4.4. The cut criterion and ray
-- divergence are due to Angelini et al. as cited there.
-- The former edition addresses only the cut criterion. @unbowedgod posted
-- the statement #137705 and proof #137709 on 2026-11-30. The parent proof
-- submissions include @yongukpark #185602, @xor2k #185626, @AndrewG179
-- #185476 on 2026-12-02, @mjkang-estrella #190636 and @tnr00071 #192913 on
-- 2026-12-04, @rongou #198193 on 2026-12-05, @kaceymon #205476 merged on
-- 2026-12-06, and @mrmario2202 #225980 on 2026-12-08. The scope issue
-- #197438 was raised by @CydeWeys on 2026-12-05 and confirmed by @mradon1337
-- on 2026-12-05 and @jswiergo on 2026-12-06.
-- The degree-five certificates use the published cases, with rational
-- separating inequalities for the excluded orders. The proof constructs
-- the support configurations and the rooted drawings from the paper's rules.
-- Only the Lean proof is claimed here.

namespace OMA.S_arxiv_2203_04664_c2

open SimpleGraph



-- L02_linear copied in full above the new certificate lemmas.

-- L15_rotation
def Wheel (w b g : Fin 5 → ℝ) : Prop :=
  (∀ i, 0 < b i ∧ 0 < g i ∧ 2 * b i + g i < 180 ∧
    b i + 2 * g i < 180 ∧ b i + g (i + 1) < w i) ∧
  (∑ i, (b i + g i)) = 540 ∧
  (∏ i, Real.sin (b i * Real.pi / 180)) = ∏ i, Real.sin (g i * Real.pi / 180)

structure Dual where
  a : Fin 5 → ℤ
  b : Fin 5 → ℤ
  c : Fin 5 → ℤ
  k : ℤ
  e : ℤ

def Dual.valid (d : Dual) : Prop :=
  ∀ i, 0 ≤ d.a i ∧ 0 ≤ d.b i ∧ 0 ≤ d.c i

def Dual.left (d : Dual) (i : Fin 5) : ℤ :=
  2 * d.a i + d.b i + d.c i + d.k

def Dual.right (d : Dual) (i : Fin 5) : ℤ :=
  d.a i + 2 * d.b i + d.c (i - 1) + d.k + (if i = 4 then d.e else 0)

def Dual.cost (d : Dual) (w : Fin 5 → ℤ) (lo hi : ℤ) : ℤ :=
  (∑ i, (5760 * (d.a i + d.b i) + w i * d.c i)) +
    17280 * d.k + 32 * (if 0 ≤ d.e then hi else lo) * d.e

lemma dualIdentity (d : Dual) (b g : Fin 5 → ℝ) :
    (∑ i, ((d.left i : ℝ) * b i + (d.right i : ℝ) * g i)) =
      (∑ i, ((d.a i : ℝ) * (2 * b i + g i) + (d.b i : ℝ) * (b i + 2 * g i) +
        (d.c i : ℝ) * (b i + g (i + 1)))) +
      (d.k : ℝ) * (∑ i, (b i + g i)) + (d.e : ℝ) * g 4 := by
  simp only [Dual.left, Dual.right, Fin.sum_univ_five]
  rw [show (0 : Fin 5) - 1 = 4 by decide, show (4 : Fin 5) + 1 = 0 by decide,
      show (1 : Fin 5) - 1 = 0 by decide, show (2 : Fin 5) - 1 = 1 by decide,
      show (3 : Fin 5) - 1 = 2 by decide, show (4 : Fin 5) - 1 = 3 by decide,
      show (0 : Fin 5) + 1 = 1 by decide, show (1 : Fin 5) + 1 = 2 by decide,
      show (2 : Fin 5) + 1 = 3 by decide, show (3 : Fin 5) + 1 = 4 by decide]
  simp
  ring

theorem linearBound (d : Dual) (hd : d.valid) (w : Fin 5 → ℤ) (lo hi : ℤ)
    (b g : Fin 5 → ℝ) (h : Wheel (fun i => (w i : ℝ) / 32) b g)
    (hl : (lo : ℝ) ≤ g 4) (hu : g 4 ≤ (hi : ℝ)) :
    32 * (∑ i, ((d.left i : ℝ) * b i + (d.right i : ℝ) * g i)) ≤ (d.cost w lo hi : ℝ) := by
  rw [dualIdentity, h.2.1]
  unfold Dual.cost
  push_cast
  rw [mul_add, mul_add, Finset.mul_sum]
  apply add_le_add
  · apply add_le_add
    swap
    · exact le_of_eq (by ring)
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨ha, hb, hc⟩ := hd i
    obtain ⟨_, _, ha', hb', hc'⟩ := h.1 i
    have ha0 : 0 ≤ (d.a i : ℝ) := by exact_mod_cast ha
    have hb0 : 0 ≤ (d.b i : ℝ) := by exact_mod_cast hb
    have hc0 : 0 ≤ (d.c i : ℝ) := by exact_mod_cast hc
    linarith [mul_le_mul_of_nonneg_left ha'.le ha0,
      mul_le_mul_of_nonneg_left hb'.le hb0, mul_le_mul_of_nonneg_left hc'.le hc0]
  · rw [mul_comm (d.e : ℝ), mul_assoc 32 _ (d.e : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    split
    · exact mul_le_mul_of_nonneg_right hu (by exact_mod_cast ‹0 ≤ d.e›)
    · exact mul_le_mul_of_nonpos_right hl (by exact_mod_cast le_of_not_ge ‹¬ 0 ≤ d.e›)

-- A certificate with a positive coefficient of the fourth local inequality
-- also gives strict separation at the boundary of the feasible region.
def Reject (d : Dual) (u : ℤ) (w : Fin 5 → ℤ) : Prop :=
  d.valid ∧ d.k = 0 ∧ d.e = 0 ∧ 0 < d.a 4 ∧
  (∀ i, u ≤ d.left i ∧ u ≤ d.right i) ∧ d.cost w 0 90 ≤ 17280 * u

lemma rejectWheel (d : Dual) (u : ℤ) (w : Fin 5 → ℤ) (hd : Reject d u w)
    (b g : Fin 5 → ℝ) (h : Wheel (fun i => (w i : ℝ) / 32) b g) : False := by
  obtain ⟨hv, hk, he, hp, hc, hb⟩ := hd
  have hh := dualIdentity d b g
  simp only [hk, he, Int.cast_zero, zero_mul, add_zero] at hh
  have hs : (u : ℝ) * 540 ≤ (∑ i, ((d.left i : ℝ) * b i + (d.right i : ℝ) * g i)) := by
    rw [← h.2.1, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast (hc i).1) (h.1 i).1.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (hc i).2) (h.1 i).2.1.le)
  have hsum : 32 * (∑ i, ((d.a i : ℝ) * (2 * b i + g i) +
        (d.b i : ℝ) * (b i + 2 * g i) + (d.c i : ℝ) * (b i + g (i + 1)))) <
      ∑ i, (5760 * ((d.a i : ℝ) + d.b i) + (w i : ℝ) * d.c i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      obtain ⟨ha, hb', hc'⟩ := hv i
      obtain ⟨_, _, ha₁, hb₁, hc₁⟩ := h.1 i
      have ha0 : 0 ≤ (d.a i : ℝ) := by exact_mod_cast ha
      have hb0 : 0 ≤ (d.b i : ℝ) := by exact_mod_cast hb'
      have hc0 : 0 ≤ (d.c i : ℝ) := by exact_mod_cast hc'
      linarith [mul_le_mul_of_nonneg_left ha₁.le ha0,
        mul_le_mul_of_nonneg_left hb₁.le hb0, mul_le_mul_of_nonneg_left hc₁.le hc0]
    · refine ⟨4, Finset.mem_univ _, ?_⟩
      obtain ⟨_, hb', hc'⟩ := hv 4
      obtain ⟨_, _, ha₁, hb₁, hc₁⟩ := h.1 4
      have ha0 : 0 < (d.a 4 : ℝ) := by exact_mod_cast hp
      have hb0 : 0 ≤ (d.b 4 : ℝ) := by exact_mod_cast hb'
      have hc0 : 0 ≤ (d.c 4 : ℝ) := by exact_mod_cast hc'
      linarith [mul_lt_mul_of_pos_left ha₁ ha0,
        mul_le_mul_of_nonneg_left hb₁.le hb0, mul_le_mul_of_nonneg_left hc₁.le hc0]
  rw [← hh] at hsum
  have hb' : (d.cost w 0 90 : ℝ) ≤ 17280 * (u : ℝ) := by exact_mod_cast hb
  simp [Dual.cost, hk, he] at hb'
  linarith

def OneBound (d : Dual) (i : Fin 5) (side : Bool) (k : ℤ) : Prop :=
  d.valid ∧ ∀ j, (if side && j == i then k else 0) ≤ d.left j ∧
    (if !side && j == i then k else 0) ≤ d.right j

lemma boundCoordinate (d : Dual) (i : Fin 5) (side : Bool) (k : ℤ)
    (hd : OneBound d i side k) (w : Fin 5 → ℤ) (lo hi : ℤ)
    (b g : Fin 5 → ℝ) (h : Wheel (fun i => (w i : ℝ) / 32) b g)
    (hl : (lo : ℝ) ≤ g 4) (hu : g 4 ≤ (hi : ℝ)) :
    32 * (k : ℝ) * (if side then b i else g i) ≤ (d.cost w lo hi : ℝ) := by
  have hr := linearBound d hd.1 w lo hi b g h hl hu
  rw [mul_assoc]
  apply le_trans _ hr
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hx : (k : ℝ) * (if side then b i else g i) =
      ∑ j, (((if side && j == i then k else 0 : ℤ) : ℝ) * b j +
        ((if !side && j == i then k else 0 : ℤ) : ℝ) * g j) := by
    cases side <;> simp
  rw [hx]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨h1, h2⟩ := hd.2 j
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (h.1 j).1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (h.1 j).2.1.le)

def linearTests : List (Dual × ℤ) := [
  (⟨![0, 0, 0, 2, 4], ![4, 2, 1, 0, 0], ![4, 6, 7, 4, 0], 0, 0⟩, 8),
  (⟨![0, 0, 1, 2, 4], ![4, 2, 0, 0, 0], ![4, 7, 6, 4, 0], 0, 0⟩, 8),
  (⟨![0, 0, 0, 0, 8], ![8, 4, 2, 1, 0], ![8, 12, 14, 15, 0], 0, 0⟩, 16),
  (⟨![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0], ![2, 2, 2, 2, 0], 0, 0⟩, 2),
  (⟨![0, 0, 0, 1, 2], ![2, 1, 0, 0, 0], ![2, 4, 4, 2, 0], 0, 0⟩, 4),
  (⟨![0, 0, 0, 0, 2], ![2, 1, 0, 0, 0], ![2, 4, 4, 4, 0], 0, 0⟩, 4),
  (⟨![0, 0, 0, 0, 4], ![4, 2, 1, 0, 0], ![4, 6, 8, 8, 0], 0, 0⟩, 8),
  (⟨![0, 0, 1, 3, 6], ![6, 3, 1, 0, 0], ![6, 9, 9, 6, 0], 0, 0⟩, 12),
  (⟨![0, 0, 0, 1, 4], ![4, 2, 1, 0, 0], ![4, 6, 7, 6, 0], 0, 0⟩, 8)]


instance (d : Dual) : Decidable d.valid := by unfold Dual.valid; infer_instance
instance (d : Dual) (u : ℤ) (w : Fin 5 → ℤ) : Decidable (Reject d u w) := by
  unfold Reject
  infer_instance

def linearTest (w : Fin 5 → ℤ) : Bool :=
  linearTests.any fun p => decide (Reject p.1 p.2 w)

lemma noLinearWheel (w : Fin 5 → ℤ) (h : linearTest w = true)
    (b g : Fin 5 → ℝ) (hw : Wheel (fun i => (w i : ℝ) / 32) b g) : False := by
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
  exact rejectWheel p.1 p.2 w (of_decide_eq_true hp) b g hw

lemma boundaryCase : linearTest ![1920, 3840, 3840, 1920, 5760] = true := by decide +kernel


-- L01_sine and L03_dual (including L02_linear) copied for standalone checking.
def lower (x : ℚ) : ℚ :=
  let t := x * 3141592 / 180000000
  t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040

def upper (x : ℚ) : ℚ :=
  if 89999 / 1000 < x then 1 else
  let t := x * 3141593 / 180000000
  t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880

lemma sinSeriesBounds (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t ∧
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  let f := fun i : ℕ => t ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)
  have anti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    dsimp [f]
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have hf : 0 < (Nat.factorial (2 * i + 1) : ℝ) := by positivity
    apply (div_le_div_iff₀ (by positivity) hf).mpr
    have ht2 : t * t ≤ 4 := by nlinarith
    have hi : (4 : ℝ) ≤ (2 * (i : ℝ) + 1 + 1 + 1) * (2 * (i : ℝ) + 1 + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    calc
      _ = t ^ (2 * i + 1) * (Nat.factorial (2 * i + 1) : ℝ) * (t * t) := by ring
      _ ≤ t ^ (2 * i + 1) * (Nat.factorial (2 * i + 1) : ℝ) *
          ((2 * (i : ℝ) + 1 + 1 + 1) * (2 * (i : ℝ) + 1 + 1)) :=
        mul_le_mul_of_nonneg_left (ht2.trans hi) (by positivity)
      _ = _ := by ring
  have h := (Real.hasSum_sin t).tendsto_sum_nat
  simp only [mul_div_assoc] at h
  have lo := Antitone.alternating_series_le_tendsto h anti 2
  have hi := Antitone.tendsto_le_alternating_series h anti 2
  norm_num [f, Finset.sum_range_succ, Nat.factorial] at lo hi
  constructor <;> linarith

theorem sineBound (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 90) :
    (lower x : ℝ) ≤ Real.sin (x * Real.pi / 180) ∧
    Real.sin (x * Real.pi / 180) ≤ (upper x : ℝ) := by
  have h0 : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have h90 : (x : ℝ) ≤ 90 := by exact_mod_cast hx'
  let a := (x : ℝ) * 3141592 / 180000000
  let b := (x : ℝ) * 3141593 / 180000000
  let t := (x : ℝ) * Real.pi / 180
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a ≤ t := by
    dsimp [a, t]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_d6.le h0]
  have htb : t ≤ b := by
    dsimp [b, t]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_d6.le h0]
  have ht : t ≤ Real.pi / 2 := by
    dsimp [t]
    nlinarith [mul_le_mul_of_nonneg_right h90 Real.pi_pos.le]
  have hb' : b ≤ 2 := by dsimp [b]; linarith
  have ha' : a ≤ 2 := (hab.trans htb).trans hb'
  constructor
  · have h := (sinSeriesBounds a ha ha').1
    have ha0 : -(Real.pi / 2) ≤ a := by linarith [Real.pi_pos]
    have hh := Real.sin_le_sin_of_le_of_le_pi_div_two ha0 ht hab
    unfold lower
    push_cast
    exact h.trans hh
  · have h := (sinSeriesBounds b hb hb').2
    unfold upper
    split
    · simpa using Real.sin_le_one t
    next hx'' =>
      have hxu := (Rat.cast_le (K := ℝ)).mpr (le_of_not_gt hx'')
      push_cast at hxu

      have hh : Real.sin t ≤ Real.sin b := by
        have ht0 : 0 ≤ t := ha.trans hab
        have hb0 : b ≤ Real.pi / 2 := by
          dsimp [b]
          linarith [Real.pi_gt_d6]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb0 htb
      push_cast
      exact hh.trans h

structure Entry where
  d : Dual
  k : ℤ

structure Box where
  w : Fin 5 → ℤ
  lo : ℤ
  hi : ℤ
  ub : Fin 5 → ℕ
  ug : Fin 5 → ℕ
  lb : Fin 5 → ℕ
  lg : Fin 5 → ℕ
  deriving Inhabited

def dualTable : Array Entry := #[
  ⟨⟨![2, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![2, 2, 2, 2, 0], -2, 0⟩, 4⟩,
  ⟨⟨![2, 6, 0, 0, 3], ![2, 0, 0, 0, 0], ![0, 6, 6, 6, 0], -6, 0⟩, 12⟩,
  ⟨⟨![2, 2, 6, 0, 3], ![2, 2, 0, 0, 0], ![0, 0, 6, 6, 0], -6, 0⟩, 12⟩,
  ⟨⟨![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], 0, 0⟩, 1⟩,
  ⟨⟨![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], 0, 0⟩, 2⟩,
  ⟨⟨![0, 0, 0, 0, 4], ![8, 4, 2, 1, 0], ![0, 4, 6, 7, 0], -8, 0⟩, 8⟩,
  ⟨⟨![0, 0, 0, 0, 2], ![2, 4, 2, 1, 0], ![2, 0, 2, 3, 0], -4, 0⟩, 6⟩,
  ⟨⟨![0, 0, 0, 0, 2], ![2, 1, 4, 2, 0], ![2, 3, 0, 2, 0], -4, 0⟩, 7⟩,
  ⟨⟨![0, 0, 0, 0, 4], ![4, 2, 1, 4, 0], ![4, 6, 7, 4, 0], -8, 0⟩, 7⟩,
  ⟨⟨![0, 0, 0, 0, 8], ![8, 4, 2, 1, 0], ![8, 12, 14, 15, 0], -16, 0⟩, 7⟩,
  ⟨⟨![0, 0, 0, 0, 4], ![4, 4, 2, 1, 0], ![0, 4, 6, 7, 0], -8, 0⟩, -4⟩,
  ⟨⟨![0, 0, 0, 0, 2], ![2, 1, 2, 1, 0], ![2, 0, 2, 3, 0], -4, 0⟩, -3⟩,
  ⟨⟨![0, 0, 0, 0, 4], ![4, 2, 1, 4, 0], ![4, 6, 0, 4, 0], -8, 0⟩, -7⟩,
  ⟨⟨![0, 0, 0, 0, 8], ![8, 4, 2, 1, 0], ![8, 12, 14, 8, 0], -16, 0⟩, -7⟩,
  ⟨⟨![0, 0, 0, 0, 1], ![8, 4, 2, 1, 0], ![8, 12, 14, 15, 0], -16, 0⟩, -14⟩,
  ⟨⟨![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![2, 2, 2, 2, 0], -2, 0⟩, -2⟩,
  ⟨⟨![2, 0, 0, 0, 3], ![2, 0, 0, 0, 0], ![0, 6, 6, 6, 0], -6, 0⟩, -6⟩,
  ⟨⟨![2, 2, 0, 0, 3], ![2, 2, 0, 0, 0], ![0, 0, 6, 6, 0], -6, 0⟩, -6⟩,
  ⟨⟨![2, 2, 2, 0, 3], ![2, 2, 2, 0, 0], ![0, 0, 0, 6, 0], -6, 0⟩, -6⟩,
  ⟨⟨![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], 0, 0⟩, -1⟩,
  ⟨⟨![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0], ![2, 2, 2, 2, 0], -2, 0⟩, 1⟩,
  ⟨⟨![0, 1, 0, 0, 1], ![1, 0, 0, 0, 0], ![1, 2, 2, 2, 0], -2, 0⟩, 2⟩,
  ⟨⟨![0, 1, 2, 0, 1], ![1, 0, 0, 0, 0], ![1, 0, 2, 2, 0], -2, 0⟩, 4⟩,
  ⟨⟨![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0], ![1, 2, 2, 2, 0], -2, 0⟩, -1⟩,
  ⟨⟨![0, 1, 0, 0, 1], ![1, 0, 0, 0, 0], ![1, 0, 2, 2, 0], -2, 0⟩, -2⟩,
  ⟨⟨![0, 1, 3, 0, 3], ![3, 1, 0, 0, 0], ![3, 3, 0, 6, 0], -6, 0⟩, -6⟩,
  ⟨⟨![0, 0, 0, 0, 4], ![4, 2, 1, 8, 0], ![4, 6, 7, 0, 0], -8, 4⟩, 15⟩,
  ⟨⟨![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], 0, 1⟩, 1⟩,
  ⟨⟨![0, 0, 0, 0, 8], ![8, 4, 2, 1, 0], ![8, 12, 14, 0, 0], -16, 8⟩, -15⟩,
  ⟨⟨![0, 0, 0, 0, 0], ![8, 4, 2, 1, 0], ![8, 12, 14, 15, 0], -16, 1⟩, -16⟩,
  ⟨⟨![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0], ![2, 2, 2, 2, 0], -2, -1⟩, 1⟩,
  ⟨⟨![0, 1, 0, 0, 1], ![1, 0, 0, 0, 0], ![1, 2, 2, 2, 0], -2, -1⟩, 2⟩,
  ⟨⟨![0, 1, 2, 0, 1], ![1, 0, 0, 0, 0], ![1, 0, 2, 2, 0], -2, -1⟩, 4⟩,
  ⟨⟨![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], 0, -1⟩, 1⟩,
  ⟨⟨![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], 0, -1⟩, 2⟩,
  ⟨⟨![0, 0, 0, 0, 4], ![8, 4, 2, 1, 0], ![0, 4, 6, 7, 0], -8, -3⟩, 8⟩,
  ⟨⟨![0, 0, 0, 0, 2], ![2, 4, 2, 1, 0], ![2, 0, 2, 3, 0], -4, -1⟩, 6⟩,
  ⟨⟨![0, 0, 0, 0, 4], ![4, 4, 2, 1, 0], ![0, 4, 6, 7, 0], -8, -3⟩, -4⟩,
  ⟨⟨![0, 0, 0, 0, 2], ![2, 1, 2, 1, 0], ![2, 0, 2, 3, 0], -4, -1⟩, -3⟩,
  ⟨⟨![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![2, 2, 2, 2, 0], -2, -1⟩, -2⟩,
  ⟨⟨![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0], ![1, 2, 2, 2, 0], -2, -1⟩, -1⟩,
  ⟨⟨![0, 1, 0, 0, 1], ![1, 0, 0, 0, 0], ![1, 0, 2, 2, 0], -2, -1⟩, -2⟩,
  ⟨⟨![0, 1, 3, 0, 3], ![3, 1, 0, 0, 0], ![3, 3, 0, 6, 0], -6, -3⟩, -6⟩,
  ⟨⟨![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], 0, -1⟩, -1⟩,
  ⟨⟨![0, 0, 0, 0, 2], ![2, 1, 0, 0, 0], ![2, 4, 4, 4, 0], -4, -2⟩, 1⟩,
  ⟨⟨![0, 0, 0, 0, 4], ![4, 2, 1, 0, 0], ![4, 6, 8, 8, 0], -8, -4⟩, 1⟩,
  ⟨⟨![0, 0, 0, 0, 2], ![2, 1, 0, 0, 0], ![2, 3, 4, 4, 0], -4, -2⟩, -1⟩,
  ⟨⟨![0, 0, 0, 0, 4], ![4, 2, 1, 0, 0], ![4, 6, 7, 8, 0], -8, -4⟩, -1⟩,
  ⟨⟨![0, 0, 1, 0, 2], ![2, 1, 0, 0, 0], ![2, 3, 4, 4, 0], -4, -2⟩, 2⟩,
  ⟨⟨![0, 0, 1, 0, 2], ![2, 1, 0, 0, 0], ![2, 3, 2, 4, 0], -4, -2⟩, -2⟩,
  ⟨⟨![0, 0, 0, 0, 2], ![2, 1, 0, 0, 0], ![2, 4, 4, 4, 0], -4, 0⟩, 1⟩,
  ⟨⟨![0, 0, 1, 0, 2], ![2, 1, 0, 0, 0], ![2, 3, 4, 4, 0], -4, 0⟩, 2⟩,
  ⟨⟨![0, 0, 0, 0, 2], ![2, 1, 0, 0, 0], ![2, 3, 4, 4, 0], -4, 0⟩, -1⟩,
  ⟨⟨![0, 0, 1, 0, 2], ![2, 1, 0, 0, 0], ![2, 3, 2, 4, 0], -4, 0⟩, -2⟩,
  ⟨⟨![0, 0, 1, 2, 4], ![4, 1, 0, 0, 0], ![6, 7, 6, 4, 0], -8, 0⟩, 2⟩,
  ⟨⟨![0, 0, 1, 2, 4], ![4, 2, 0, 0, 0], ![4, 7, 6, 4, 0], -8, 0⟩, 1⟩,
  ⟨⟨![0, 0, 1, 1, 2], ![2, 1, 0, 0, 0], ![2, 3, 3, 2, 0], -4, 0⟩, 1⟩,
  ⟨⟨![0, 0, 1, 2, 2], ![2, 1, 0, 0, 0], ![2, 3, 2, 2, 0], -4, 0⟩, 2⟩,
  ⟨⟨![0, 0, 1, 2, 4], ![2, 1, 0, 0, 0], ![2, 3, 2, 0, 0], -4, 0⟩, 4⟩,
  ⟨⟨![0, 0, 0, 1, 2], ![4, 2, 1, 0, 0], ![0, 2, 3, 2, 0], -4, 0⟩, 4⟩,
  ⟨⟨![0, 0, 0, 1, 2], ![2, 2, 1, 0, 0], ![2, 2, 3, 2, 0], -4, 0⟩, 2⟩,
  ⟨⟨![0, 0, 0, 1, 2], ![2, 1, 1, 0, 0], ![2, 3, 3, 2, 0], -4, 0⟩, 1⟩,
  ⟨⟨![0, 0, 0, 2, 4], ![4, 2, 1, 0, 0], ![4, 6, 7, 4, 0], -8, 0⟩, 1⟩,
  ⟨⟨![0, 0, 0, 1, 4], ![4, 2, 1, 0, 0], ![4, 6, 7, 6, 0], -8, 0⟩, 2⟩,
  ⟨⟨![0, 0, 0, 1, 2], ![2, 2, 1, 0, 0], ![0, 2, 3, 2, 0], -4, 0⟩, -2⟩,
  ⟨⟨![0, 0, 0, 1, 2], ![2, 1, 1, 0, 0], ![2, 2, 3, 2, 0], -4, 0⟩, -1⟩,
  ⟨⟨![0, 0, 0, 2, 4], ![4, 2, 1, 0, 0], ![4, 6, 6, 4, 0], -8, 0⟩, -1⟩,
  ⟨⟨![0, 0, 0, 1, 4], ![4, 2, 1, 0, 0], ![4, 6, 7, 4, 0], -8, 0⟩, -2⟩,
  ⟨⟨![0, 0, 0, 1, 2], ![4, 2, 1, 0, 0], ![4, 6, 7, 6, 0], -8, 0⟩, -4⟩,
  ⟨⟨![0, 0, 1, 2, 4], ![2, 1, 0, 0, 0], ![6, 7, 6, 4, 0], -8, 0⟩, -4⟩,
  ⟨⟨![0, 0, 1, 2, 4], ![4, 1, 0, 0, 0], ![4, 7, 6, 4, 0], -8, 0⟩, -2⟩,
  ⟨⟨![0, 0, 1, 2, 4], ![4, 2, 0, 0, 0], ![4, 6, 6, 4, 0], -8, 0⟩, -1⟩,
  ⟨⟨![0, 0, 1, 1, 2], ![2, 1, 0, 0, 0], ![2, 3, 2, 2, 0], -4, 0⟩, -1⟩,
  ⟨⟨![0, 0, 1, 2, 2], ![2, 1, 0, 0, 0], ![2, 3, 2, 0, 0], -4, 0⟩, -2⟩]

def boxTests : List Box := [
  ⟨![3840, 3840, 3840, 1020, 5760], 0, 90, ![0, 1, 2, 3, 4], ![5, 6, 7, 8, 9], ![10, 11, 12, 13, 14], ![15, 16, 17, 18, 19]⟩,
  ⟨![3360, 3840, 3840, 1200, 5760], 0, 90, ![20, 21, 22, 3, 4], ![5, 6, 7, 8, 9], ![10, 11, 12, 13, 14], ![15, 23, 24, 25, 19]⟩,
  ⟨![3120, 3840, 3840, 1470, 5760], 0, 7, ![20, 21, 22, 3, 4], ![5, 6, 7, 26, 27], ![10, 11, 12, 28, 29], ![15, 23, 24, 25, 19]⟩,
  ⟨![3120, 3840, 3840, 1470, 5760], 7, 11, ![30, 31, 32, 33, 34], ![35, 36, 7, 26, 27], ![37, 38, 12, 28, 29], ![39, 40, 41, 42, 43]⟩,
  ⟨![3120, 3840, 3840, 1470, 5760], 11, 90, ![30, 44, 45, 33, 34], ![35, 36, 7, 8, 9], ![37, 38, 12, 13, 14], ![39, 40, 46, 47, 43]⟩,
  ⟨![3000, 3840, 3840, 1500, 5760], 0, 5, ![20, 21, 22, 3, 4], ![5, 6, 7, 26, 27], ![10, 11, 12, 28, 29], ![15, 23, 24, 25, 19]⟩,
  ⟨![3000, 3840, 3840, 1500, 5760], 5, 90, ![30, 31, 32, 33, 34], ![35, 36, 7, 8, 9], ![37, 38, 12, 13, 14], ![39, 40, 41, 42, 43]⟩,
  ⟨![2940, 3840, 3840, 1560, 5760], 0, 7, ![20, 21, 22, 3, 4], ![5, 6, 7, 26, 27], ![10, 11, 12, 28, 29], ![15, 23, 24, 25, 19]⟩,
  ⟨![2940, 3840, 3840, 1560, 5760], 7, 10, ![30, 31, 32, 33, 34], ![35, 36, 7, 26, 27], ![37, 38, 12, 28, 29], ![39, 40, 41, 42, 43]⟩,
  ⟨![2940, 3840, 3840, 1560, 5760], 10, 90, ![30, 44, 45, 33, 34], ![35, 36, 7, 8, 9], ![37, 38, 12, 13, 14], ![39, 40, 46, 47, 43]⟩,
  ⟨![3360, 3360, 3840, 1680, 5760], 0, 90, ![20, 21, 22, 3, 4], ![5, 6, 7, 8, 9], ![10, 11, 12, 13, 14], ![15, 23, 24, 25, 19]⟩,
  ⟨![3360, 3840, 3360, 1680, 5760], 0, 90, ![20, 21, 22, 3, 4], ![5, 6, 7, 8, 9], ![10, 11, 12, 13, 14], ![15, 23, 24, 25, 19]⟩,
  ⟨![2940, 3360, 3840, 1920, 5760], 0, 7, ![20, 21, 22, 3, 4], ![5, 6, 7, 26, 27], ![10, 11, 12, 28, 29], ![15, 23, 24, 25, 19]⟩,
  ⟨![2940, 3360, 3840, 1920, 5760], 7, 90, ![30, 44, 48, 33, 34], ![35, 36, 7, 8, 9], ![37, 38, 12, 13, 14], ![39, 40, 46, 49, 43]⟩,
  ⟨![2940, 3840, 3360, 1920, 5760], 0, 90, ![20, 21, 22, 3, 4], ![5, 6, 7, 8, 9], ![10, 11, 12, 13, 14], ![15, 23, 24, 25, 19]⟩,
  ⟨![3360, 2940, 3840, 1920, 5760], 0, 90, ![20, 50, 51, 3, 4], ![5, 6, 7, 8, 9], ![10, 11, 12, 13, 14], ![15, 23, 52, 53, 19]⟩,
  ⟨![3120, 3120, 3840, 1920, 5760], 0, 90, ![20, 50, 51, 3, 4], ![5, 6, 7, 8, 9], ![10, 11, 12, 13, 14], ![15, 23, 52, 53, 19]⟩,
  ⟨![2940, 3000, 3360, 2910, 5760], 0, 90, ![54, 55, 56, 57, 58], ![59, 60, 61, 62, 63], ![64, 65, 66, 67, 68], ![69, 70, 71, 72, 73]⟩,
  ⟨![2940, 3360, 3000, 2910, 5760], 0, 90, ![54, 55, 56, 57, 58], ![59, 60, 61, 62, 63], ![64, 65, 66, 67, 68], ![69, 70, 71, 72, 73]⟩,
  ⟨![3120, 3120, 3120, 2895, 5760], 0, 90, ![54, 55, 56, 57, 58], ![59, 60, 61, 62, 63], ![64, 65, 66, 67, 68], ![69, 70, 71, 72, 73]⟩]

def entryAt (j : ℕ) : Entry :=
  dualTable.getD j ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, 0⟩, 0⟩

def Box.endpoint (q : Box) (j : ℕ) : ℚ :=
  let e := entryAt j
  (e.d.cost q.w q.lo q.hi : ℚ) / (32 * (e.k : ℚ))

def Box.coord (q : Box) (i : Fin 5) (s : Bool) (j : ℕ) (u : Bool) : Prop :=
  let e := entryAt j
  OneBound e.d i s e.k ∧ (if u then 0 < e.k else e.k < 0) ∧
    0 ≤ q.endpoint j ∧ q.endpoint j ≤ 90

def Box.checked (q : Box) : Prop :=
  (∀ i, q.coord i true (q.ub i) true ∧ q.coord i false (q.ug i) true ∧
    q.coord i true (q.lb i) false ∧ q.coord i false (q.lg i) false) ∧
  ((∏ i, upper (q.endpoint (q.ug i))) < ∏ i, lower (q.endpoint (q.lb i)) ∨
   (∏ i, upper (q.endpoint (q.ub i))) < ∏ i, lower (q.endpoint (q.lg i)))

instance (d : Dual) (i : Fin 5) (s : Bool) (k : ℤ) : Decidable (OneBound d i s k) := by
  unfold OneBound
  infer_instance

instance (q : Box) (i : Fin 5) (s : Bool) (j : ℕ) (u : Bool) :
    Decidable (q.coord i s j u) := by
  unfold Box.coord
  infer_instance

instance (q : Box) : Decidable q.checked := by
  unfold Box.checked
  infer_instance

lemma coordBound (q : Box) (i : Fin 5) (s : Bool) (j : ℕ) (u : Bool)
    (hc : q.coord i s j u) (b g : Fin 5 → ℝ)
    (h : Wheel (fun t => (q.w t : ℝ) / 32) b g)
    (hl : (q.lo : ℝ) ≤ g 4) (hu : g 4 ≤ (q.hi : ℝ)) :
    if u then (if s then b i else g i) ≤ (q.endpoint j : ℝ)
    else (q.endpoint j : ℝ) ≤ (if s then b i else g i) := by
  let e := entryAt j
  have hm := boundCoordinate e.d i s e.k hc.1 q.w q.lo q.hi b g h hl hu
  unfold Box.endpoint
  push_cast
  cases u
  · have he : (e.k : ℝ) < 0 := by exact_mod_cast hc.2.1
    exact (div_le_iff_of_neg (by linarith : 32 * (e.k : ℝ) < 0)).mpr
      (by rw [mul_comm]; exact hm)
  · have he : 0 < (e.k : ℝ) := by exact_mod_cast hc.2.1
    exact (le_div_iff₀ (by linarith : 0 < 32 * (e.k : ℝ))).mpr
      (by rw [mul_comm]; exact hm)

lemma betweenSines (x y : ℚ) (z : ℝ)
    (hx : 0 ≤ x) (hy : y ≤ 90) (hl : (x : ℝ) ≤ z) (hu : z ≤ (y : ℝ)) :
    (lower x : ℝ) ≤ Real.sin (z * Real.pi / 180) ∧
    Real.sin (z * Real.pi / 180) ≤ (upper y : ℝ) := by
  have hx0 : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have hy0 : (y : ℝ) ≤ 90 := by exact_mod_cast hy
  have hxy : x ≤ y := by exact_mod_cast hl.trans hu
  have hp := Real.pi_pos
  have hm : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 90 →
      Real.sin (a * Real.pi / 180) ≤ Real.sin (b * Real.pi / 180) := by
    intro a b ha hab hb
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith
    · nlinarith
    · nlinarith
  exact ⟨(sineBound x hx (hxy.trans hy)).1.trans (hm _ _ hx0 hl (hu.trans hy0)),
    (hm _ _ (hx0.trans hl) hu hy0).trans (sineBound y (hx.trans hxy) hy).2⟩

lemma productBounds (x y : Fin 5 → ℚ) (z : Fin 5 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, y i ≤ 90)
    (hl : ∀ i, (x i : ℝ) ≤ z i) (hu : ∀ i, z i ≤ (y i : ℝ)) :
    ((∏ i, lower (x i) : ℚ) : ℝ) ≤ ∏ i, Real.sin (z i * Real.pi / 180) ∧
    (∏ i, Real.sin (z i * Real.pi / 180)) ≤ ((∏ i, upper (y i) : ℚ) : ℝ) := by
  have hb := fun i => betweenSines (x i) (y i) (z i) (hx i) (hy i) (hl i) (hu i)
  push_cast
  constructor
  · apply Finset.prod_le_prod _ (fun i _ => (hb i).1)
    intro i _
    have h0 : 0 ≤ (x i : ℝ) := by exact_mod_cast hx i
    have h1 : (x i : ℝ) ≤ 90 := (hl i).trans ((hu i).trans (by exact_mod_cast hy i))
    unfold lower
    push_cast
    let t := (x i : ℝ) * 3141592 / 180000000
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht' : t ≤ 2 := by dsimp [t]; linarith
    change 0 ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040
    have h2 : t ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 ht,
      mul_le_mul_of_nonneg_left h2 (pow_nonneg ht 5)]
  · apply Finset.prod_le_prod _ (fun i _ => (hb i).2)
    intro i _
    have h0 : 0 ≤ (x i : ℝ) := by exact_mod_cast hx i
    have h1 : (y i : ℝ) ≤ 90 := by exact_mod_cast hy i
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by have hz := h0.trans (hl i); positivity)
      (by nlinarith [Real.pi_pos, (hu i).trans h1])

lemma noBoxWheel (q : Box) (hc : q.checked) (b g : Fin 5 → ℝ)
    (h : Wheel (fun t => (q.w t : ℝ) / 32) b g)
    (hl : (q.lo : ℝ) ≤ g 4) (hu : g 4 ≤ (q.hi : ℝ)) : False := by
  let bounds := fun i => hc.1 i
  have hb := productBounds (fun i => q.endpoint (q.lb i)) (fun i => q.endpoint (q.ub i)) b
    (fun i => ((bounds i).2.2.1).2.2.1) (fun i => ((bounds i).1).2.2.2)
    (fun i => coordBound q i true _ false (hc.1 i).2.2.1 b g h hl hu)
    (fun i => coordBound q i true _ true (hc.1 i).1 b g h hl hu)
  have hg := productBounds (fun i => q.endpoint (q.lg i)) (fun i => q.endpoint (q.ug i)) g
    (fun i => ((bounds i).2.2.2).2.2.1) (fun i => ((bounds i).2.1).2.2.2)
    (fun i => coordBound q i false _ false (hc.1 i).2.2.2 b g h hl hu)
    (fun i => coordBound q i false _ true (hc.1 i).2.1 b g h hl hu)
  rcases hc.2 with c | c
  · exact ((Rat.cast_lt (K := ℝ)).mpr c).not_ge (hb.1.trans (h.2.2.le.trans hg.2))
  · exact ((Rat.cast_lt (K := ℝ)).mpr c).not_ge (hg.1.trans (h.2.2.ge.trans hb.2))

-- L04_boxes including L01_sine and L02_linear above. Reject from L03_dual is generalized to allow excess coefficients.
def flipSpokes : Fin 5 ≃ Fin 5 where
  toFun i := 4 - i
  invFun i := 4 - i
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

lemma reflectWheel (w b g : Fin 5 → ℝ) (h : Wheel w b g) :
    Wheel (fun i => w (3 - i)) (fun i => g (4 - i)) (fun i => b (4 - i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have ht : 4 - (i + 1) = 3 - i := by fin_cases i <;> decide
    have ht' : 3 - i + 1 = 4 - i := by fin_cases i <;> decide
    dsimp only
    rw [ht]
    obtain ⟨hb, hg, h1, h2, _⟩ := h.1 (4 - i)
    obtain ⟨_, _, _, _, h3⟩ := h.1 (3 - i)
    rw [ht'] at h3
    exact ⟨hg, hb, by linarith, by linarith, by linarith⟩
  · rw [← h.2.1]
    exact Fintype.sum_equiv flipSpokes _ _ (fun i => add_comm _ _)
  · exact (Fintype.prod_equiv flipSpokes _ _ (fun _ => rfl)).trans
      (h.2.2.symm.trans (Fintype.prod_equiv flipSpokes _ _ (fun _ => rfl)).symm)

def withPath (s : List ℤ) : Fin 5 → ℤ :=
  ![s[0]?.getD 0, s[1]?.getD 0, s[2]?.getD 0, s[3]?.getD 0, 5760]

def badRows : List (List ℤ) := [
  [3840, 3840, 3840, 1020],
  [3840, 3840, 3360, 1200],
  [3840, 3840, 3120, 1470],
  [3840, 3840, 3000, 1500],
  [3840, 3840, 2940, 1560],
  [3840, 3840, 1920, 1920],
  [3840, 3360, 3360, 1680],
  [3840, 3360, 2940, 1920],
  [3840, 3120, 3120, 1920],
  [3360, 3360, 3360, 1920],
  [3360, 3000, 2940, 2910],
  [3360, 2940, 2940, 2940],
  [3120, 3120, 3000, 3000],
  [3120, 3120, 3120, 2895]]

def covers : List (ℕ × ℕ × ℕ) :=
  [(0,0,0), (1,1,1), (2,3,4), (5,5,6), (7,8,9), (10,10,10), (11,11,11),
   (12,12,13), (14,14,14), (15,15,15), (16,16,16), (17,17,17), (18,18,18), (19,19,19)]

def coversOrder (w : Fin 5 → ℤ) (t : ℕ × ℕ × ℕ) : Prop :=
  let a := boxTests[t.1]!
  let b := boxTests[t.2.1]!
  let c := boxTests[t.2.2]!
  (∀ i, w i = a.w i ∧ w i = b.w i ∧ w i = c.w i) ∧
  a.lo = 0 ∧ b.lo ≤ a.hi ∧ c.lo ≤ b.hi ∧ c.hi = 90

instance (w : Fin 5 → ℤ) (t : ℕ × ℕ × ℕ) : Decidable (coversOrder w t) := by
  unfold coversOrder
  infer_instance

def ruledOut (w : Fin 5 → ℤ) : Bool :=
  (covers.any fun t => decide (coversOrder w t)) || linearTest w

lemma coverWheel (w : Fin 5 → ℤ) (t : ℕ × ℕ × ℕ) (h : coversOrder w t)
    (ha : boxTests[t.1]!.checked) (hb : boxTests[t.2.1]!.checked) (hc : boxTests[t.2.2]!.checked)
    (b g : Fin 5 → ℝ) (hw : Wheel (fun i => (w i : ℝ) / 32) b g) : False := by
  obtain ⟨eq, l, m, n, u⟩ := h
  obtain ⟨hb4, hg4, _, hsum, _⟩ := hw.1 4
  have lo : 0 ≤ g 4 := hg4.le
  have hi : g 4 ≤ 90 := by linarith
  by_cases h1 : g 4 ≤ (boxTests[t.1]!.hi : ℝ)
  · exact noBoxWheel _ ha b g (by simpa only [fun i => (eq i).1] using hw)
      (by rw [l]; exact_mod_cast lo) h1
  have m' : (boxTests[t.2.1]!.lo : ℝ) ≤ (boxTests[t.1]!.hi : ℝ) := by exact_mod_cast m
  by_cases h2 : g 4 ≤ (boxTests[t.2.1]!.hi : ℝ)
  · exact noBoxWheel _ hb b g (by simpa only [fun i => (eq i).2.1] using hw)
      (m'.trans (le_of_not_ge h1)) h2
  have n' : (boxTests[t.2.2]!.lo : ℝ) ≤ (boxTests[t.2.1]!.hi : ℝ) := by exact_mod_cast n
  exact noBoxWheel _ hc b g (by simpa only [fun i => (eq i).2.2] using hw)
    (n'.trans (le_of_not_ge h2)) (by rw [u]; exact_mod_cast hi)

def auditOrder (s : List ℤ) : Bool :=
  ruledOut (withPath s) || ruledOut (withPath s.reverse)

set_option maxHeartbeats 3000000 in
lemma verifyBoxes : boxTests.all (fun q => decide q.checked) = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma verifyOrders : badRows.all (fun r => r.permutations'.all auditOrder) = true := by
  decide +kernel

lemma noOrderWheel (w : Fin 5 → ℤ) (ht : ruledOut w = true)
    (b g : Fin 5 → ℝ) (hw : Wheel (fun i => (w i : ℝ) / 32) b g) : False := by
  rcases Bool.or_eq_true_iff.mp ht with h | h
  · obtain ⟨t, hm, he⟩ := List.any_eq_true.mp h
    have check (i : ℕ) (hi : i < boxTests.length) : boxTests[i]!.checked := by
      rw [getElem!_pos boxTests i hi]
      exact of_decide_eq_true (List.all_eq_true.mp verifyBoxes _ (List.getElem_mem hi))
    have hi : t.1 < boxTests.length ∧ t.2.1 < boxTests.length ∧ t.2.2 < boxTests.length := by
      exact (show ∀ t ∈ covers, t.1 < boxTests.length ∧ t.2.1 < boxTests.length ∧ t.2.2 < boxTests.length by decide +kernel) t hm
    exact coverWheel w t (of_decide_eq_true he) (check t.1 hi.1)
      (check t.2.1 hi.2.1) (check t.2.2 hi.2.2) b g hw
  · exact noLinearWheel w h b g hw

theorem exclusion (s r : List ℤ) (hr : r ∈ badRows) (hs : s.Perm r)
    (b g : Fin 5 → ℝ) (hw : Wheel (fun i => (withPath s i : ℝ) / 32) b g) : False := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp verifyOrders r hr) s
    (List.mem_permutations'.mpr hs)
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact noOrderWheel _ h b g hw
  · have hlen : s.length = 4 := hs.length_eq.trans (by
      exact (show ∀ r ∈ badRows, r.length = 4 by decide +kernel) r hr)
    have hflip : ∀ i, withPath s (3 - i) = withPath s.reverse i := by
      rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, _ | ⟨a, xs⟩⟩⟩⟩⟩ <;> simp at hlen
      intro i
      fin_cases i <;> rfl
    have hw' := reflectWheel _ _ _ hw
    simp only [hflip] at hw'
    exact noOrderWheel _ h _ _ hw'


-- L08_frontier with L07_grades and L05_orders above.
def Shape.valid : Shape → Prop
  | .a => True
  | .b k => 0 < k
  | .c _ n => 0 < n
  | .d k l _ | .e k l _ => 0 < k ∧ k ≤ l

lemma growValid {s : List Shape} {z : Shape} (h : Grow s z)
    (hv : ∀ x ∈ s, x.valid) : z.valid := by
  cases h <;> simp [Shape.valid] at hv ⊢ <;> omega

lemma dyadicAnti {m n : ℕ} {a : ℚ} (ha : 0 ≤ a) (h : m ≤ n) :
    a / 2 ^ n ≤ a / 2 ^ m :=
  div_le_div_of_nonneg_left ha (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma bWeight {k : ℕ} (hk : 0 < k) :
    96 < weight (.b k) ∧ weight (.b k) ≤ 128 := by
  unfold weight
  have h := dyadicAnti (a := 64) (by norm_num) (show 1 ≤ k from hk)
  constructor
  · have : 0 < (64 : ℚ) / 2 ^ k := by positivity
    linarith
  · norm_num at h
    linarith

lemma bAnti {i j : ℕ} (h : i ≤ j) :
    weight (.b j) ≤ weight (.b i) := by
  simp only [weight]
  exact add_le_add_right (dyadicAnti (by norm_num) h) _

lemma bStrict {i j : ℕ} (h : i < j) :
    weight (.b j) < weight (.b i) := by
  simp only [weight]
  have hp : (2 : ℚ) ^ i < 2 ^ j := pow_lt_pow_right₀ (by norm_num) h
  exact add_lt_add_right (div_lt_div_of_pos_left (by norm_num) (by positivity) hp) _

lemma bIndex {i j : ℕ} : weight (.b j) ≤ weight (.b i) ↔ i ≤ j :=
  ⟨fun h => le_of_not_gt fun e => (bStrict e).not_ge h, bAnti⟩

lemma lowShape (s : Shape) (hv : s.valid) (ha : s ≠ .a)
    (hb : ∀ k, s ≠ .b k) :
    0 < weight s ∧ weight s ≤ 64 ∧
    (weight s ≤ 34 ∨ 36 ≤ weight s) ∧
    (weight s ≤ 40 ∨ 48 ≤ weight s) ∧
    (weight s ≤ 49 ∨ 50 ≤ weight s) ∧
    (weight s ≤ 50 ∨ 52 ≤ weight s) ∧
    (weight s ≤ 52 ∨ 56 ≤ weight s) ∧
    (weight s ≤ 56 ∨ 64 ≤ weight s) := by
  cases s with
  | a => exact (ha rfl).elim
  | b k => exact (hb k rfl).elim
  | c k n =>
    have hp : 0 < weight (.c k n) := by
      simp only [weight]
      split <;> positivity
    have hm : (if k = 0 then 128 else 96 + 64 / 2 ^ k : ℚ) ≤ 128 := by
      split
      · exact le_rfl
      · exact (bWeight (by omega : 0 < k)).2
    have hn : 0 < n := hv
    rcases Nat.eq_or_lt_of_le hn with he | he
    · subst n
      simp only [weight, pow_one]
      by_cases hk : k = 0
      · simp [hk]; norm_num
      rw [if_neg hk]
      by_cases hk' : k ≤ 4
      · have hk0 : 0 < k := by omega
        interval_cases k <;> norm_num
      · have hu := bAnti (show 5 ≤ k by omega)
        have hl := (bWeight (show 0 < k by omega)).1
        simp only [weight] at hu hl
        norm_num at hu
        constructor
        · positivity
        exact ⟨by linarith, Or.inr (by linarith), Or.inr (by linarith),
          Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith)⟩
    · have hu : weight (.c k n) ≤ 32 := by
        rw [weight]
        calc
          _ ≤ 128 / 2 ^ n := div_le_div_of_nonneg_right hm (by positivity)
          _ ≤ 128 / (2 : ℚ) ^ 2 := dyadicAnti (by norm_num) he
          _ = 32 := by norm_num
      exact ⟨hp, by linarith, Or.inl (by linarith), Or.inl (by linarith),
        Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith)⟩
  | d k l n =>
    obtain ⟨hk,hkl⟩ := hv
    have hp : 0 < weight (.d k l n) := by unfold weight; positivity
    have hu := dyadicAnti (a := 64) (by norm_num) hk
    have hu' := dyadicAnti (a := 64) (by norm_num) (show 1 ≤ l by omega)
    norm_num at hu hu'
    have hsum : 64 / (2 : ℚ) ^ k + 64 / 2 ^ l ≤ 64 := by linarith
    have h1 : weight (.d k l n) ≤ 32 ∨
        weight (.d k l n) = 64 ∨ weight (.d k l n) = 48 ∨ weight (.d k l n) = 40 ∨
        weight (.d k l n) = 36 ∨ 32 < weight (.d k l n) ∧ weight (.d k l n) ≤ 34 := by
      rw [weight]
      by_cases hn : n = 0
      · subst n
        simp only [pow_zero, div_one]
        by_cases h : k = 1
        · subst k
          by_cases hl : l ≤ 4
          · interval_cases l <;> norm_num
          have h2 := dyadicAnti (a := 64) (by norm_num) (show 5 ≤ l by omega)
          norm_num at h2
          have h3 : 0 < (64 : ℚ) / 2 ^ l := by positivity
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))))
        · have h2 := dyadicAnti (a := 64) (by norm_num) (show 2 ≤ k by omega)
          have h3 := dyadicAnti (a := 64) (by norm_num) (show 2 ≤ l by omega)
          norm_num at h2 h3
          exact Or.inl (by linarith)
      · have h2 := dyadicAnti (a := 64 / 2 ^ k + 64 / 2 ^ l) (by positivity) (show 1 ≤ n by omega)
        norm_num at h2
        exact Or.inl (by linarith)
    rcases h1 with h|h|h|h|h|h
    · exact ⟨hp, by linarith, Or.inl (by linarith), Or.inl (by linarith),
        Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith)⟩
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
    · exact ⟨hp, by linarith, Or.inl h.2, Or.inl (by linarith),
        Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith)⟩
  | e k l n =>
    obtain ⟨hk,hkl⟩ := hv
    have hp : 0 < weight (.e k l n) := by unfold weight; positivity
    have hu := dyadicAnti (a := 48) (by norm_num) hk
    have hu' := dyadicAnti (a := 32) (by norm_num) (show 1 ≤ l by omega)
    norm_num at hu hu'
    have h0 : weight (.e k l n) ≤ 34 ∨ weight (.e k l n) = 40 := by
      rw [weight]
      by_cases hn : n = 0
      · subst n
        simp only [pow_zero, div_one]
        by_cases hl : l = 1
        · have : k = 1 := by omega
          subst k l
          norm_num
        have h2 := dyadicAnti (a := 32) (by norm_num) (show 2 ≤ l by omega)
        norm_num at h2
        exact Or.inl (by linarith)
      · have h2 := dyadicAnti (a := 48 / 2 ^ k + 32 / 2 ^ l) (by positivity) (show 1 ≤ n by omega)
        norm_num at h2
        exact Or.inl (by linarith)
    rcases h0 with h|h
    · exact ⟨hp, by linarith, Or.inl h, Or.inl (by linarith),
        Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith)⟩
    · rw [h]; norm_num

-- L07_grades copied above.
def Dominated (x y z t : ℚ) : Prop :=
  (x ≤ 128 ∧ y ≤ 128 ∧ z ≤ 128 ∧ t ≤ 34) ∨
  (x ≤ 128 ∧ y ≤ 128 ∧ z ≤ 112 ∧ t ≤ 40) ∨
  (x ≤ 128 ∧ y ≤ 128 ∧ z ≤ 104 ∧ t ≤ 49) ∨
  (x ≤ 128 ∧ y ≤ 128 ∧ z ≤ 100 ∧ t ≤ 50) ∨
  (x ≤ 128 ∧ y ≤ 128 ∧ z ≤ 98 ∧ t ≤ 52) ∨
  (x ≤ 128 ∧ y ≤ 128 ∧ z ≤ 64 ∧ t ≤ 64) ∨
  (x ≤ 128 ∧ y ≤ 112 ∧ z ≤ 112 ∧ t ≤ 56) ∨
  (x ≤ 128 ∧ y ≤ 112 ∧ z ≤ 98 ∧ t ≤ 64) ∨
  (x ≤ 128 ∧ y ≤ 104 ∧ z ≤ 104 ∧ t ≤ 64) ∨
  (x ≤ 112 ∧ y ≤ 112 ∧ z ≤ 112 ∧ t ≤ 64) ∨
  (x ≤ 112 ∧ y ≤ 100 ∧ z ≤ 98 ∧ t ≤ 97) ∨
  (x ≤ 112 ∧ y ≤ 98 ∧ z ≤ 98 ∧ t ≤ 98) ∨
  (x ≤ 104 ∧ y ≤ 104 ∧ z ≤ 100 ∧ t ≤ 100) ∨
  (x ≤ 104 ∧ y ≤ 104 ∧ z ≤ 104 ∧ t ≤ 193 / 2)

lemma fourB (i j k l : ℕ) (hi : 0 < i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    row i j k (.b l) ∨ Dominated (weight (.b i)) (weight (.b j)) (weight (.b k)) (weight (.b l)) := by
  have h := (bWeight (show 0 < l by omega)).1
  have bound (n : ℕ) (q : ℚ) (hq : weight (.b n) = q) (m : ℕ) (hm : n ≤ m) :
      weight (.b m) ≤ q := (bAnti hm).trans_eq hq
  have cap (n : ℕ) (q : ℚ) (hq : weight (.b n) = q) (m : ℕ) (hm : m ≤ n) :
      q ≤ weight (.b m) := hq.symm.trans_le (bAnti hm)
  by_cases h1 : i = 1
  · have hi1 : i ≤ 1 := by omega
    left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi1,h⟩)))))))
  by_cases h2 : i = 2
  · have hi2 : i ≤ 2 := by omega
    by_cases h3 : j ≤ 3
    · left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi2,h3,h⟩))))))))
    by_cases h4 : j ≤ 4 ∧ k ≤ 4
    · left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi2,h4.1,h4.2,h⟩)))))))))
    by_cases h5 : j ≤ 4 ∧ k ≤ 5 ∧ l ≤ 5
    · have h' := cap 5 98 (by norm_num [weight]) l h5.2.2
      left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi2,h5.1,h5.2.1,h'⟩))))))))))
    right
    have hi' := bound 2 112 (by norm_num [weight]) i (by omega)
    have hj' := bound 4 100 (by norm_num [weight]) j (by omega)
    have hk' := bound 5 98 (by norm_num [weight]) k (by omega)
    by_cases h6 : 6 ≤ l
    · have hl' := bound 6 97 (by norm_num [weight]) l h6
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi',hj',hk',hl'⟩)))))))))))
    · have hj'' := bound 5 98 (by norm_num [weight]) j (by omega)
      have hl' := bound 5 98 (by norm_num [weight]) l (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi',hj'',hk',hl'⟩))))))))))))
  by_cases h3 : k ≤ 3 ∧ l ≤ 6
  · have h' := cap 6 97 (by norm_num [weight]) l h3.2
    have hi' : i ≤ 3 := by omega
    have hj' : j ≤ 3 := by omega
    left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hi',hj',h3.1,h'⟩))))))))))
  right
  have hi' := bound 3 104 (by norm_num [weight]) i (by omega)
  have hj' := bound 3 104 (by norm_num [weight]) j (by omega)
  by_cases h4 : 4 ≤ k
  · have hk' := bound 4 100 (by norm_num [weight]) k h4
    have hl' := bound 4 100 (by norm_num [weight]) l (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi',hj',hk',hl'⟩)))))))))))))
  · have hk' := bound 3 104 (by norm_num [weight]) k (by omega)
    have hl' := bound 7 (193/2) (by norm_num [weight]) l (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hi',hj',hk',hl'⟩)))))))))))))

lemma threeB (i j k : ℕ) (z : Shape) (hi : 0 < i) (hij : i ≤ j) (hjk : j ≤ k)
    (hv : z.valid) (ha : z ≠ .a) (hb : ∀ n, z ≠ .b n) :
    row i j k z ∨ Dominated (weight (.b i)) (weight (.b j)) (weight (.b k)) (weight z) := by
  obtain ⟨_, hz, h₁, h₂, h₃, h₄, h₅, h₆⟩ := lowShape z hv ha hb
  have bound (n : ℕ) (q : ℚ) (hq : weight (.b n) = q) (m : ℕ) (hm : n ≤ m) :
      weight (.b m) ≤ q := (bAnti hm).trans_eq hq
  have hi' := (bWeight hi).2
  have hj' := (bWeight (show 0 < j by omega)).2
  have hk' := (bWeight (show 0 < k by omega)).2
  by_cases h : 2 ≤ i
  · have hi2 := bound 2 112 (by norm_num [weight]) i h
    have hj2 := bound 2 112 (by norm_num [weight]) j (by omega)
    have hk2 := bound 2 112 (by norm_num [weight]) k (by omega)
    right; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi2,hj2,hk2,hz⟩))))))))))
  have hi1 : i ≤ 1 := by omega
  by_cases h : 3 ≤ j
  · have hj3 := bound 3 104 (by norm_num [weight]) j h
    have hk3 := bound 3 104 (by norm_num [weight]) k (by omega)
    right; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi',hj3,hk3,hz⟩)))))))))
  have hj2 : j ≤ 2 := by omega
  by_cases h : 2 ≤ j
  · have hj'₂ := bound 2 112 (by norm_num [weight]) j h
    have hk'₂ := bound 2 112 (by norm_num [weight]) k (by omega)
    by_cases hk : 5 ≤ k
    · have hk₅ := bound 5 98 (by norm_num [weight]) k hk
      right; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi',hj'₂,hk₅,hz⟩))))))))
    have hk₄ : k ≤ 4 := by omega
    rcases h₆ with hlow|hhigh
    · right; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi',hj'₂,hk'₂,hlow⟩)))))))
    · left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi1,hj2,hk₄,hhigh⟩))))))

  have hj1 : j ≤ 1 := by omega
  by_cases hk : k ≤ 1
  · rcases h₁ with hlow|hhigh
    · right; exact Or.inl (⟨hi',hj',hk',hlow⟩)
    · left; exact Or.inl (⟨hi1,hj1,hk,hhigh⟩)
  by_cases hk₂ : k ≤ 2
  · have hp := bound 2 112 (by norm_num [weight]) k (by omega)
    rcases h₂ with hlow|hhigh
    · right; exact Or.inr (Or.inl (⟨hi',hj',hp,hlow⟩))
    · left; exact Or.inr (Or.inl (⟨hi1,hj1,hk₂,hhigh⟩))
  by_cases hk₃ : k ≤ 3
  · have hp := bound 3 104 (by norm_num [weight]) k (by omega)
    rcases h₃ with hlow|hhigh
    · right; exact Or.inr (Or.inr (Or.inl (⟨hi',hj',hp,hlow⟩)))
    · left; exact Or.inr (Or.inr (Or.inl (⟨hi1,hj1,hk₃,hhigh⟩)))
  by_cases hk₄ : k ≤ 4
  · have hp := bound 4 100 (by norm_num [weight]) k (by omega)
    rcases h₄ with hlow|hhigh
    · right; exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hi',hj',hp,hlow⟩))))
    · left; exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hi1,hj1,hk₄,hhigh⟩))))
  have hp := bound 5 98 (by norm_num [weight]) k (by omega)
  rcases h₅ with hlow|hhigh
  · right; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi',hj',hp,hlow⟩)))))
  · left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hi1,hj1,hhigh⟩)))))


lemma widen {w u b g : Fin 5 → ℝ} (h : Wheel w b g) (hu : ∀ i, w i ≤ u i) :
    Wheel u b g := by
  refine ⟨?_, h.2⟩
  intro i
  obtain ⟨hb,hg,h₁,h₂,h₃⟩ := h.1 i
  exact ⟨hb,hg,h₁,h₂,h₃.trans_le (hu i)⟩

noncomputable def withGrades (s : List ℚ) : Fin 5 → ℝ :=
  ![((s[0]?.getD 0 : ℚ) : ℝ) * 15 / 16, ((s[1]?.getD 0 : ℚ) : ℝ) * 15 / 16,
    ((s[2]?.getD 0 : ℚ) : ℝ) * 15 / 16, ((s[3]?.getD 0 : ℚ) : ℝ) * 15 / 16, 180]

def Within (x : ℚ) (n : ℤ) : Prop := x * 30 ≤ (n : ℚ)

lemma compareOrder (s r : List ℚ) (hr : s.Perm r)
    (x : List ℤ) (h : List.Forall₂ Within r x) :
    ∃ u, u.Perm x ∧ List.Forall₂ Within s u := by
  obtain ⟨u, hu, hup⟩ := List.perm_comp_forall₂ hr h
  exact ⟨u, hup, hu⟩

lemma gradeBad (x y z t : ℚ) (h : Dominated x y z t) :
    ∃ r ∈ badRows, List.Forall₂ Within [x,y,z,t] r := by
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · refine ⟨[3840, 3840, 3840, 1020], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3840, 3840, 3360, 1200], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3840, 3840, 3120, 1470], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3840, 3840, 3000, 1500], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3840, 3840, 2940, 1560], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3840, 3840, 1920, 1920], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3840, 3360, 3360, 1680], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3840, 3360, 2940, 1920], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3840, 3120, 3120, 1920], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3360, 3360, 3360, 1920], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3360, 3000, 2940, 2910], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3360, 2940, 2940, 2940], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3120, 3120, 3000, 3000], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))
  · refine ⟨[3120, 3120, 3120, 2895], by simp [badRows], ?_⟩
    obtain ⟨hx,hy,hz,ht⟩ := h
    exact .cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith)
      (.cons (by norm_num [Within]; linarith) (.cons (by norm_num [Within]; linarith) .nil)))


lemma gradeComparison (s r : List ℚ) (hr : s.Perm r) (x y z t : ℚ)
    (h : Dominated x y z t) (he : r = [x,y,z,t]) (b g : Fin 5 → ℝ)
    (hw : Wheel (withGrades s) b g) : False := by
  subst r
  obtain ⟨u, hu, h₀⟩ := gradeBad x y z t h
  obtain ⟨v, hv, h₁⟩ := compareOrder s _ hr u h₀
  apply exclusion v u hu hv b g
  apply widen hw
  have hs : s.length = 4 := hr.length_eq
  have ht : v.length = 4 := h₁.length_eq.symm.trans hs
  rcases s with _ | ⟨a, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨k, xs⟩⟩⟩⟩⟩ <;> simp at hs
  rcases v with _ | ⟨r, _ | ⟨m, _ | ⟨n, _ | ⟨o, _ | ⟨k, xs⟩⟩⟩⟩⟩ <;> simp at ht
  simp [Within] at h₁
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h₁
  have b₁ := (Rat.cast_le (K := ℝ)).mpr h₁
  have b₂ := (Rat.cast_le (K := ℝ)).mpr h₂
  have b₃ := (Rat.cast_le (K := ℝ)).mpr h₃
  have b₄ := (Rat.cast_le (K := ℝ)).mpr h₄
  push_cast at b₁ b₂ b₃ b₄
  intro i
  fin_cases i <;> norm_num [withGrades, withPath] <;> linarith


-- L09_comparison and L10_rows, with common definitions included once.
def mix (x y z t : ℝ) := (1 - t) ^ 2 * x + 2 * t * (1 - t) * y + t ^ 2 * z

lemma mixLT (x y z c t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hx : x ≤ c) (hy : y < c) (hz : z ≤ c) :
    mix x y z t < c := by
  have h : 0 < 2 * t * (1 - t) := by positivity
  unfold mix
  linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (1-t)),
    mul_lt_mul_of_pos_left hy h, mul_le_mul_of_nonneg_left hz (sq_nonneg t)]

def Weak (w b g : Fin 5 → ℝ) : Prop :=
  (∀ i, 0 ≤ b i ∧ 0 ≤ g i ∧ 2 * b i + g i ≤ 180 ∧
    b i + 2 * g i ≤ 180 ∧ b i + g (i + 1) ≤ w i) ∧
  (∑ i, (b i + g i)) = 540

def Strict (w b g : Fin 5 → ℝ) : Prop :=
  (∀ i, 0 < b i ∧ 0 < g i ∧ 2 * b i + g i < 180 ∧
    b i + 2 * g i < 180 ∧ b i + g (i + 1) < w i) ∧
  (∑ i, (b i + g i)) = 540

noncomputable def omegaValue (b g : Fin 5 → ℝ) : ℝ :=
  (∏ i, Real.sin (b i * Real.pi / 180)) - ∏ i, Real.sin (g i * Real.pi / 180)

lemma positiveRow (w x y a b p q : Fin 5 → ℝ)
    (hx : Weak w x y) (ha : Strict w a b) (hp : Weak w p q)
    (h₁ : omegaValue x y < 0) (h₂ : 0 < omegaValue p q) :
    ∃ f g, Wheel w f g := by
  let f := fun t i => mix (x i) (a i) (p i) t
  let g := fun t i => mix (y i) (b i) (q i) t
  let F := fun t => omegaValue (f t) (g t)
  have hF : Continuous F := by unfold F omegaValue f g mix; fun_prop
  have hz : F 0 < 0 := by simpa [F, f, g, mix] using h₁
  have ho : 0 < F 1 := by simpa [F, f, g, mix] using h₂
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hF.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F 0) (F 1) from ⟨hz.le, ho.le⟩)
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hz.ne he)
  have ht₁ : t < 1 := lt_of_le_of_ne ht.2 (by rintro rfl; exact ho.ne he.symm)
  refine ⟨f t, g t, ?_, ?_, sub_eq_zero.mp he⟩
  · intro i
    obtain ⟨x₁,x₂,x₃,x₄,x₅⟩ := hx.1 i
    obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := ha.1 i
    obtain ⟨p₁,p₂,p₃,p₄,p₅⟩ := hp.1 i
    have h₀ : 0 < 2 * t * (1 - t) := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [f, mix]
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (by positivity) (mul_pos h₀ a₁)) (by positivity)
    · dsimp [g, mix]
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (by positivity) (mul_pos h₀ a₂)) (by positivity)
    · have H := mixLT _ _ _ _ t ht₀ ht₁ x₃ a₃ p₃
      dsimp [f,g,mix] at H ⊢
      linarith
    · have H := mixLT _ _ _ _ t ht₀ ht₁ x₄ a₄ p₄
      dsimp [f,g,mix] at H ⊢
      linarith
    · have H := mixLT _ _ _ _ t ht₀ ht₁ x₅ a₅ p₅
      dsimp [f,g,mix] at H ⊢
      linarith
  · dsimp [f,g,mix]
    have hx' := hx.2
    have ha' := ha.2
    have hp' := hp.2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hx' ha' hp' ⊢
    calc
      _ = (1 - t) ^ 2 * ((∑ i, x i) + ∑ i, y i) +
          2 * t * (1 - t) * ((∑ i, a i) + ∑ i, b i) +
          t ^ 2 * ((∑ i, p i) + ∑ i, q i) := by ring
      _ = 540 := by rw [hx', ha', hp']; ring

structure Witness where
  w : Fin 5 → ℚ
  x : Fin 5 → ℚ
  y : Fin 5 → ℚ
  a : Fin 5 → ℚ
  b : Fin 5 → ℚ
  p : Fin 5 → ℚ
  q : Fin 5 → ℚ

def weakQ (w b g : Fin 5 → ℚ) : Prop :=
  (∀ i, 0 ≤ b i ∧ 0 ≤ g i ∧ 2 * b i + g i ≤ 180 ∧
    b i + 2 * g i ≤ 180 ∧ b i + g (i + 1) ≤ w i) ∧
  (∑ i, (b i + g i)) = 540

def strictQ (w b g : Fin 5 → ℚ) : Prop :=
  (∀ i, 0 < b i ∧ 0 < g i ∧ 2 * b i + g i < 180 ∧
    b i + 2 * g i < 180 ∧ b i + g (i + 1) < w i) ∧
  (∑ i, (b i + g i)) = 540

def posQ (b g : Fin 5 → ℚ) : Prop :=
  (∏ i, upper (g i)) < ∏ i, lower (b i)

def Witness.valid (s : Witness) : Prop :=
  weakQ s.w s.x s.y ∧ strictQ s.w s.a s.b ∧ weakQ s.w s.p s.q ∧
    posQ s.y s.x ∧ posQ s.p s.q

instance (w b g : Fin 5 → ℚ) : Decidable (weakQ w b g) := by unfold weakQ; infer_instance
instance (w b g : Fin 5 → ℚ) : Decidable (strictQ w b g) := by unfold strictQ; infer_instance
instance (b g : Fin 5 → ℚ) : Decidable (posQ b g) := by unfold posQ; infer_instance
instance (s : Witness) : Decidable s.valid := by unfold Witness.valid; infer_instance

lemma weakReal (w b g : Fin 5 → ℚ) (h : weakQ w b g) :
    Weak (fun i => w i) (fun i => b i) (fun i => g i) := by
  constructor
  · intro i
    dsimp only
    exact_mod_cast h.1 i
  · dsimp only
    exact_mod_cast h.2

lemma strictReal (w b g : Fin 5 → ℚ) (h : strictQ w b g) :
    Strict (fun i => w i) (fun i => b i) (fun i => g i) := by
  constructor
  · intro i
    dsimp only
    exact_mod_cast h.1 i
  · dsimp only
    exact_mod_cast h.2

lemma signReal (b g : Fin 5 → ℚ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 90)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 90) (hs : posQ b g) :
    0 < omegaValue (fun i => b i) (fun i => g i) := by
  have h1 := productBounds b b (fun i => b i) (fun i => (hb i).1)
    (fun i => (hb i).2) (fun _ => le_rfl) (fun _ => le_rfl)
  have h2 := productBounds g g (fun i => g i) (fun i => (hg i).1)
    (fun i => (hg i).2) (fun _ => le_rfl) (fun _ => le_rfl)
  exact sub_pos.mpr (h2.2.trans_lt (((Rat.cast_lt (K := ℝ)).mpr hs).trans_le h1.1))

lemma validWheel (s : Witness) (h : s.valid) :
    ∃ b g, Wheel (fun i => s.w i) b g := by
  obtain ⟨hx, ha, hp, hn, hs⟩ := h
  have hneg : omegaValue (fun i => s.x i) (fun i => s.y i) < 0 := by

    have h' := signReal s.y s.x
      (fun i => ⟨(hx.1 i).2.1, by obtain ⟨a,b,_,d,_⟩ := hx.1 i; linarith⟩)
      (fun i => ⟨(hx.1 i).1, by obtain ⟨a,b,c,_⟩ := hx.1 i; linarith⟩) hn
    unfold omegaValue at *
    linarith
  exact positiveRow _ _ _ _ _ _ _ (weakReal _ _ _ hx)
    (strictReal _ _ _ ha) (weakReal _ _ _ hp) hneg
    (signReal s.p s.q
      (fun i => ⟨(hp.1 i).1, by obtain ⟨a,b,c,_⟩ := hp.1 i; linarith⟩)
      (fun i => ⟨(hp.1 i).2.1, by obtain ⟨a,b,_,d,_⟩ := hp.1 i; linarith⟩) hs)

def goodTests : List Witness := [
  ⟨![120, 120, 120, 135 / 4, 180], ![1545 / 28, 705 / 14, 285 / 7, 150 / 7, 4695 / 56], ![3495 / 56, 1815 / 28, 975 / 14, 555 / 7, 345 / 28], ![384849 / 6853, 362589 / 6853, 318069 / 6853, 229029 / 6853, 6861 / 77], ![418239 / 6853, 429369 / 6853, 451629 / 6853, 496149 / 6853, 69 / 6853], ![60, 60, 60, 105 / 4, 345 / 4], ![60, 60, 60, 60, 15 / 2]⟩,
  ⟨![105, 120, 120, 45, 180], ![285 / 7, 360 / 7, 300 / 7, 180 / 7, 1125 / 14], ![975 / 14, 450 / 7, 480 / 7, 540 / 7, 135 / 7], ![73167 / 1723, 95427 / 1723, 89067 / 1723, 76347 / 1723, 152667 / 1723], ![116097 / 1723, 104967 / 1723, 108147 / 1723, 114507 / 1723, 27 / 1723], ![45, 60, 60, 30, 165 / 2], ![135 / 2, 60, 60, 60, 15]⟩,
  ⟨![195 / 2, 120, 120, 375 / 8, 180], ![1905 / 56, 1485 / 28, 645 / 14, 225 / 7, 9255 / 112], ![8175 / 112, 3555 / 56, 1875 / 28, 1035 / 14, 825 / 56], ![486705 / 13733, 769725 / 13733, 725205 / 13733, 636165 / 13733, 1221285 / 13733], ![978015 / 13733, 836505 / 13733, 858765 / 13733, 903285 / 13733, 165 / 13733], ![75 / 2, 60, 60, 375 / 8, 90], ![285 / 4, 60, 60, 435 / 8, 0]⟩,
  ⟨![375 / 4, 120, 120, 195 / 4, 180], ![855 / 28, 375 / 7, 330 / 7, 240 / 7, 4635 / 56], ![4185 / 56, 885 / 14, 465 / 7, 510 / 7, 405 / 28], ![219501 / 6865, 388041 / 6865, 368961 / 6865, 330801 / 6865, 610641 / 6865], ![500931 / 6865, 416661 / 6865, 426201 / 6865, 445281 / 6865, 81 / 6865], ![135 / 4, 60, 60, 191 / 4, 179 / 2], ![585 / 8, 60, 60, 439 / 8, 1]⟩,
  ⟨![90, 120, 120, 105 / 2, 180], ![375 / 14, 375 / 7, 330 / 7, 240 / 7, 2265 / 28], ![2145 / 28, 885 / 14, 465 / 7, 510 / 7, 255 / 14], ![98631 / 3443, 197211 / 3443, 190851 / 3443, 178131 / 3443, 305331 / 3443], ![256041 / 3443, 206751 / 3443, 209931 / 3443, 216291 / 3443, 51 / 3443], ![30, 60, 60, 103 / 2, 179 / 2], ![75, 60, 60, 53, 1]⟩,
  ⟨![375 / 4, 105, 120, 60, 180], ![345 / 14, 585 / 14, 375 / 7, 330 / 7, 585 / 7], ![2175 / 28, 1935 / 28, 885 / 14, 465 / 7, 90 / 7], ![22269 / 857, 38169 / 857, 50889 / 857, 50889 / 857, 76329 / 857], ![65199 / 857, 57249 / 857, 50889 / 857, 50889 / 857, 9 / 857], ![105 / 4, 45, 60, 195 / 4, 675 / 8], ![615 / 8, 135 / 2, 60, 60, 45 / 4]⟩,
  ⟨![90, 120, 90, 90, 180], ![15, 45, 30, 60, 75], ![165 / 2, 135 / 2, 75, 60, 30], ![6363 / 215, 12723 / 215, 12723 / 215, 15903 / 215, 17493 / 215], ![15903 / 215, 12723 / 215, 12723 / 215, 6363 / 215, 3183 / 215], ![15, 60, 60, 75, 165 / 2], ![165 / 2, 60, 60, 30, 15]⟩,
  ⟨![90, 105, 195 / 2, 90, 180], ![75 / 4, 75 / 2, 45, 255 / 4, 615 / 8], ![645 / 8, 285 / 4, 135 / 2, 105 / 2, 105 / 4], ![19083 / 851, 38163 / 851, 50883 / 851, 60423 / 851, 68373 / 851], ![66783 / 851, 57243 / 851, 50883 / 851, 31803 / 851, 15903 / 851], ![75 / 4, 45, 60, 285 / 4, 645 / 8], ![645 / 8, 135 / 2, 60, 75 / 2, 75 / 4]⟩,
  ⟨![90, 105, 375 / 4, 375 / 4, 180], ![165 / 8, 165 / 4, 105 / 2, 555 / 8, 1245 / 16], ![1275 / 16, 555 / 8, 255 / 4, 165 / 4, 195 / 8], ![38163 / 1699, 76323 / 1699, 101763 / 1699, 124023 / 1699, 135153 / 1699], ![133563 / 1699, 114483 / 1699, 101763 / 1699, 57243 / 1699, 34983 / 1699], ![165 / 8, 45, 60, 585 / 8, 1275 / 16], ![1275 / 16, 135 / 2, 60, 135 / 4, 165 / 8]⟩,
  ⟨![735 / 8, 105, 375 / 4, 735 / 8, 180], ![45 / 2, 165 / 4, 105 / 2, 555 / 8, 315 / 4], ![315 / 4, 555 / 8, 255 / 4, 165 / 4, 45 / 2], ![41343 / 1699, 76323 / 1699, 101763 / 1699, 124023 / 1699, 136743 / 1699], ![131973 / 1699, 114483 / 1699, 101763 / 1699, 57243 / 1699, 31803 / 1699], ![45 / 2, 45, 60, 585 / 8, 645 / 8], ![315 / 4, 135 / 2, 60, 135 / 4, 75 / 4]⟩,
  ⟨![195 / 2, 195 / 2, 195 / 2, 1455 / 16, 180], ![405 / 16, 285 / 8, 225 / 4, 555 / 8, 2535 / 32], ![2475 / 32, 1155 / 16, 495 / 8, 165 / 4, 345 / 16], ![89043 / 3395, 127203 / 3395, 203523 / 3395, 241683 / 3395, 271893 / 3395], ![260763 / 3395, 241683 / 3395, 203523 / 3395, 127203 / 3395, 66783 / 3395], ![405 / 16, 75 / 2, 60, 285 / 4, 2565 / 32], ![2475 / 32, 285 / 4, 60, 75 / 2, 315 / 16]⟩]

set_option maxHeartbeats 3000000 in
lemma verifyPositive : goodTests.all (fun s => decide s.valid) = true := by
  decide +kernel

theorem positiveCases (s : Witness) (h : s ∈ goodTests) : ∃ b g, Wheel (fun i => s.w i) b g :=
  validWheel s (of_decide_eq_true (List.all_eq_true.mp verifyPositive _ h))


-- L06_positive including L01_sine above, grade lemmas from L07_grades.
def Feasible (s : List ℚ) : Prop :=
  ∃ t, t.Perm s ∧ ∃ b g, Wheel (withGrades t) b g

lemma liftGood (a b c d : ℚ) (t : Witness) (ht : t ∈ goodTests)
    (ha : t.w 0 ≤ a * 15 / 16) (hb : t.w 1 ≤ b * 15 / 16)
    (hc : t.w 2 ≤ c * 15 / 16) (hd : t.w 3 ≤ d * 15 / 16) (he : t.w 4 ≤ 180) :
    ∃ x y, Wheel (withGrades [a,b,c,d]) x y := by
  obtain ⟨x,y,h⟩ := positiveCases t ht
  refine ⟨x,y,widen h ?_⟩
  intro i
  fin_cases i
  · simpa [withGrades] using (Rat.cast_le (K := ℝ)).mpr ha
  · simpa [withGrades] using (Rat.cast_le (K := ℝ)).mpr hb
  · simpa [withGrades] using (Rat.cast_le (K := ℝ)).mpr hc
  · simpa [withGrades] using (Rat.cast_le (K := ℝ)).mpr hd
  · simpa [withGrades] using (Rat.cast_le (K := ℝ)).mpr he

set_option maxHeartbeats 800000 in
lemma rowFeasible (i j k : ℕ) (z : Shape) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (h : row i j k z) :
    Feasible [weight (.b i), weight (.b j), weight (.b k), weight z] := by
  let a := weight (.b i)
  let b := weight (.b j)
  let c := weight (.b k)
  let d := weight z
  have p : [c,a,b,d].Perm [a,b,c,d] :=
    (List.Perm.swap a c _).trans ((List.Perm.swap b c _).cons a)
  have p' : [c,b,a,d].Perm [a,b,c,d] :=
    (List.Perm.swap b c _).trans ((List.Perm.swap a c _).cons b) |>.trans (List.Perm.swap a b _)
  have p'' : [d,a,b,c].Perm [a,b,c,d] :=
    (List.Perm.swap a d _).trans (((List.Perm.swap b d _).trans ((List.Perm.swap c d _).cons b)).cons a)
  have cap (n : ℕ) (q : ℚ) (hq : weight (.b n) = q) (m : ℕ) (hm : m ≤ n) :
      q ≤ weight (.b m) := hq.symm.trans_le (bAnti hm)
  have x : 96 < a := (bWeight hi).1
  have y : 96 < b := (bWeight hj).1
  have w : 96 < c := (bWeight hk).1
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · refine ⟨[a,b,c,d], List.Perm.refl _, ?_⟩
    have a₀ : 128 ≤ a := cap 1 _ (by norm_num [weight]) i (by omega)
    have b₀ : 128 ≤ b := cap 1 _ (by norm_num [weight]) j (by omega)
    have c₀ : 128 ≤ c := cap 1 _ (by norm_num [weight]) k (by omega)
    have hd : 36 ≤ d := h.2.2.2
    apply liftGood _ _ _ _ goodTests[0] (List.getElem_mem _)
    · change 120 ≤ a * 15 / 16; linarith
    · change 120 ≤ b * 15 / 16; linarith
    · change 120 ≤ c * 15 / 16; linarith
    · change 135/4 ≤ d * 15 / 16; linarith
    · change (180 : ℚ) ≤ 180; exact le_rfl
  · refine ⟨[c,a,b,d], p, ?_⟩
    have a₀ : 128 ≤ a := cap 1 _ (by norm_num [weight]) i (by omega)
    have b₀ : 128 ≤ b := cap 1 _ (by norm_num [weight]) j (by omega)
    have c₀ : 112 ≤ c := cap 2 _ (by norm_num [weight]) k (by omega)
    have hd : 48 ≤ d := h.2.2.2
    apply liftGood _ _ _ _ goodTests[1] (List.getElem_mem _)
    · change 105 ≤ c * 15 / 16; linarith
    · change 120 ≤ a * 15 / 16; linarith
    · change 120 ≤ b * 15 / 16; linarith
    · change 45 ≤ d * 15 / 16; linarith
    · change (180 : ℚ) ≤ 180; exact le_rfl
  · refine ⟨[c,a,b,d], p, ?_⟩
    have a₀ : 128 ≤ a := cap 1 _ (by norm_num [weight]) i (by omega)
    have b₀ : 128 ≤ b := cap 1 _ (by norm_num [weight]) j (by omega)
    have c₀ : 104 ≤ c := cap 3 _ (by norm_num [weight]) k (by omega)
    have hd : 50 ≤ d := h.2.2.2
    apply liftGood _ _ _ _ goodTests[2] (List.getElem_mem _)
    · change 195/2 ≤ c * 15 / 16; linarith
    · change 120 ≤ a * 15 / 16; linarith
    · change 120 ≤ b * 15 / 16; linarith
    · change 375/8 ≤ d * 15 / 16; linarith
    · change (180 : ℚ) ≤ 180; exact le_rfl
  · refine ⟨[c,a,b,d], p, ?_⟩
    have a₀ : 128 ≤ a := cap 1 _ (by norm_num [weight]) i (by omega)
    have b₀ : 128 ≤ b := cap 1 _ (by norm_num [weight]) j (by omega)
    have c₀ : 100 ≤ c := cap 4 _ (by norm_num [weight]) k (by omega)
    have hd : 52 ≤ d := h.2.2.2
    apply liftGood _ _ _ _ goodTests[3] (List.getElem_mem _)
    · change 375/4 ≤ c * 15 / 16; linarith
    · change 120 ≤ a * 15 / 16; linarith
    · change 120 ≤ b * 15 / 16; linarith
    · change 195/4 ≤ d * 15 / 16; linarith
    · change (180 : ℚ) ≤ 180; exact le_rfl
  · refine ⟨[c,a,b,d], p, ?_⟩
    have a₀ : 128 ≤ a := cap 1 _ (by norm_num [weight]) i (by omega)
    have b₀ : 128 ≤ b := cap 1 _ (by norm_num [weight]) j (by omega)
    have hd : 56 ≤ d := h.2.2
    apply liftGood _ _ _ _ goodTests[4] (List.getElem_mem _)
    · change 90 ≤ c * 15 / 16; linarith
    · change 120 ≤ a * 15 / 16; linarith
    · change 120 ≤ b * 15 / 16; linarith
    · change 105/2 ≤ d * 15 / 16; linarith
    · change (180 : ℚ) ≤ 180; exact le_rfl
  · refine ⟨[c,b,a,d], p', ?_⟩
    have a₀ : 128 ≤ a := cap 1 _ (by norm_num [weight]) i (by omega)
    have b₀ : 112 ≤ b := cap 2 _ (by norm_num [weight]) j (by omega)
    have c₀ : 100 ≤ c := cap 4 _ (by norm_num [weight]) k (by omega)
    have hd : 64 ≤ d := h.2.2.2
    apply liftGood _ _ _ _ goodTests[5] (List.getElem_mem _)
    · change 375/4 ≤ c * 15 / 16; linarith
    · change 105 ≤ b * 15 / 16; linarith
    · change 120 ≤ a * 15 / 16; linarith
    · change 60 ≤ d * 15 / 16; linarith
    · change (180 : ℚ) ≤ 180; exact le_rfl
  · refine ⟨[b,a,c,d], List.Perm.swap a b _, ?_⟩
    have a₀ : 128 ≤ a := cap 1 _ (by norm_num [weight]) i (by omega)
    have hd : 96 < d := h.2
    apply liftGood _ _ _ _ goodTests[6] (List.getElem_mem _)
    · change 90 ≤ b * 15 / 16; linarith
    · change 120 ≤ a * 15 / 16; linarith
    · change 90 ≤ c * 15 / 16; linarith
    · change 90 ≤ d * 15 / 16; linarith
    · change (180 : ℚ) ≤ 180; exact le_rfl
  · refine ⟨[c,a,b,d], p, ?_⟩
    have a₀ : 112 ≤ a := cap 2 _ (by norm_num [weight]) i (by omega)
    have b₀ : 104 ≤ b := cap 3 _ (by norm_num [weight]) j (by omega)
    have hd : 96 < d := h.2.2
    apply liftGood _ _ _ _ goodTests[7] (List.getElem_mem _)
    · change 90 ≤ c * 15 / 16; linarith
    · change 105 ≤ a * 15 / 16; linarith
    · change 195/2 ≤ b * 15 / 16; linarith
    · change 90 ≤ d * 15 / 16; linarith
    · change (180 : ℚ) ≤ 180; exact le_rfl
  · refine ⟨[d,a,b,c], p'', ?_⟩
    have a₀ : 112 ≤ a := cap 2 _ (by norm_num [weight]) i (by omega)
    have b₀ : 100 ≤ b := cap 4 _ (by norm_num [weight]) j (by omega)
    have c₀ : 100 ≤ c := cap 4 _ (by norm_num [weight]) k (by omega)
    have hd : 96 < d := h.2.2.2
    apply liftGood _ _ _ _ goodTests[8] (List.getElem_mem _)
    · change 90 ≤ d * 15 / 16; linarith
    · change 105 ≤ a * 15 / 16; linarith
    · change 375/4 ≤ b * 15 / 16; linarith
    · change 375/4 ≤ c * 15 / 16; linarith
    · change (180 : ℚ) ≤ 180; exact le_rfl
  · refine ⟨[c,a,b,d], p, ?_⟩
    have a₀ : 112 ≤ a := cap 2 _ (by norm_num [weight]) i (by omega)
    have b₀ : 100 ≤ b := cap 4 _ (by norm_num [weight]) j (by omega)
    have c₀ : 98 ≤ c := cap 5 _ (by norm_num [weight]) k (by omega)
    have hd : 98 ≤ d := h.2.2.2
    apply liftGood _ _ _ _ goodTests[9] (List.getElem_mem _)
    · change 735/8 ≤ c * 15 / 16; linarith
    · change 105 ≤ a * 15 / 16; linarith
    · change 375/4 ≤ b * 15 / 16; linarith
    · change 735/8 ≤ d * 15 / 16; linarith
    · change (180 : ℚ) ≤ 180; exact le_rfl
  · refine ⟨[a,b,c,d], List.Perm.refl _, ?_⟩
    have a₀ : 104 ≤ a := cap 3 _ (by norm_num [weight]) i (by omega)
    have b₀ : 104 ≤ b := cap 3 _ (by norm_num [weight]) j (by omega)
    have c₀ : 104 ≤ c := cap 3 _ (by norm_num [weight]) k (by omega)
    have hd : 97 ≤ d := h.2.2.2
    apply liftGood _ _ _ _ goodTests[10] (List.getElem_mem _)
    · change 195/2 ≤ a * 15 / 16; linarith
    · change 195/2 ≤ b * 15 / 16; linarith
    · change 195/2 ≤ c * 15 / 16; linarith
    · change 1455/16 ≤ d * 15 / 16; linarith
    · change (180 : ℚ) ≤ 180; exact le_rfl

def Branches (s : List Shape) : Prop :=
  ∃ i j k z, s.Perm [.b i, .b j, .b k, z] ∧ row i j k z

lemma nonpathWeight (s : Shape) (hv : s.valid) (ha : s ≠ .a) :
    weight s ≤ 128 ∧ (weight s ≤ 64 ∨ ∃ k, s = .b k) := by
  by_cases h : ∃ k, s = .b k
  · obtain ⟨k,rfl⟩ := h
    exact ⟨(bWeight hv).2, Or.inr ⟨k,rfl⟩⟩
  have h' := (lowShape s hv ha (not_exists.mp h)).2.1
  exact ⟨h'.trans (by norm_num), Or.inl h'⟩

lemma sortedFrontier (x b c d : Shape)
    (hv : ∀ z ∈ [x,b,c,d], z.valid) (ha : ∀ z ∈ [x,b,c,d], z ≠ .a)
    (hab : weight b ≤ weight x) (hbc : weight c ≤ weight b) (hcd : weight d ≤ weight c) :
    Branches [x,b,c,d] ∨ Dominated (weight x) (weight b) (weight c) (weight d) := by
  obtain ⟨h₁, ha'⟩ := nonpathWeight x (hv x (by simp)) (ha x (by simp))
  obtain ⟨h₂, hb'⟩ := nonpathWeight b (hv b (by simp)) (ha b (by simp))
  obtain ⟨_, hc'⟩ := nonpathWeight c (hv c (by simp)) (ha c (by simp))
  rcases hc' with hc' | ⟨k,rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁,h₂,hc',hcd.trans hc'⟩))))))
  have hk : 0 < k := hv (.b k) (by simp)
  have hc := (bWeight hk).1
  obtain ⟨j,rfl⟩ := hb'.resolve_left (by linarith)
  obtain ⟨i,rfl⟩ := ha'.resolve_left (by linarith)
  have hi : 0 < i := hv (.b i) (by simp)
  have hij := bIndex.mp hab
  have hjk := bIndex.mp hbc
  have hw : row i j k d ∨ Dominated (weight (.b i)) (weight (.b j)) (weight (.b k)) (weight d) := by
    by_cases hd : ∃ l, d = .b l
    · obtain ⟨l,rfl⟩ := hd
      exact fourB i j k l hi hij hjk (bIndex.mp hcd)
    exact threeB i j k d hi hij hjk (hv d (by simp)) (ha d (by simp)) (not_exists.mp hd)
  exact hw.imp (fun h => ⟨i,j,k,d,List.Perm.refl _,h⟩) id

lemma singlePath (s : List Shape) (hs : s.length = 4)
    (hv : ∀ z ∈ s, z.valid) (ha : ∀ z ∈ s, z ≠ .a) :
    Feasible (s.map weight) ↔ Branches s := by
  constructor
  · rintro ⟨t, ht, b, g, h⟩
    let ord := fun x b : Shape => decide (weight b ≤ weight x)
    let l := s.mergeSort ord
    have hp : l.Perm s := List.mergeSort_perm _ _
    have hsort : l.Pairwise (fun x b => weight b ≤ weight x) := by
      simpa [l, ord] using List.pairwise_mergeSort (le := ord)
        (fun x b c h₁ h₂ => by
          simp only [ord, decide_eq_true_eq] at h₁ h₂ ⊢
          exact h₂.trans h₁)
        (fun x b => by simp [ord, le_total]) s
    have hl : l.length = 4 := hp.length_eq.trans hs
    have hv' : ∀ z ∈ l, z.valid := fun z hz => hv _ (hp.mem_iff.mp hz)
    have ha' : ∀ z ∈ l, z ≠ .a := fun z hz => ha _ (hp.mem_iff.mp hz)
    rcases l with _ | ⟨x, _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨k, xs⟩⟩⟩⟩⟩ <;> simp at hl
    simp at hsort
    obtain ⟨⟨hu,_,_⟩,⟨hvu,_⟩,hw⟩ := hsort
    rcases sortedFrontier x u v w hv' ha' hu hvu hw with hp' | hd
    · obtain ⟨i,j,k,z,hp',hr⟩ := hp'
      exact ⟨i,j,k,z,hp.symm.trans hp',hr⟩
    · exact (gradeComparison t _ (ht.trans (hp.map weight).symm)
        _ _ _ _ hd rfl b g h).elim
  · rintro ⟨i,j,k,z,hp,hr⟩
    have hi : 0 < i := hv (.b i) (hp.mem_iff.mpr (by simp))
    have hj : 0 < j := hv (.b j) (hp.mem_iff.mpr (by simp))
    have hk : 0 < k := hv (.b k) (hp.mem_iff.mpr (by simp))
    obtain ⟨t, ht, b, g, h⟩ := rowFeasible i j k z hi hj hk hr
    exact ⟨t,ht.trans (hp.map weight).symm,b,g,h⟩


-- L11_class above. Rotate the wheel to put A last.
def shiftFive (a : Fin 5) : Equiv.Perm (Fin 5) where
  toFun i := i + a
  invFun i := i - a
  left_inv _ := add_sub_cancel_right _ _
  right_inv _ := sub_add_cancel _ _

lemma shiftWheel (w b g : Fin 5 → ℝ) (h : Wheel w b g) (a : Fin 5) :
    Wheel (w ∘ shiftFive a) (b ∘ shiftFive a) (g ∘ shiftFive a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have he : shiftFive a (i + 1) = shiftFive a i + 1 := by
      change i + 1 + a = i + a + 1
      abel
    simp only [Function.comp_apply, he]
    exact h.1 _
  · rw [← h.2.1]
    exact Fintype.sum_equiv (shiftFive a) _ _ (fun _ => rfl)
  · exact (Fintype.prod_equiv (shiftFive a) _ _ (fun _ => rfl)).trans
      (h.2.2.trans (Fintype.prod_equiv (shiftFive a) _ _ (fun _ => rfl)).symm)

noncomputable def degrees (s : Shape) : ℝ := (weight s : ℝ) * 15 / 16

def Arranged (s : List Shape) : Prop :=
  ∃ (f : Fin 5 → Shape) (b g : Fin 5 → ℝ), (List.ofFn f).Perm s ∧ Wheel (degrees ∘ f) b g

lemma pathLast (s : List Shape) (h : Arranged (.a :: s)) :
    ∃ (f : Fin 5 → Shape) (b g : Fin 5 → ℝ),
      (List.ofFn f).Perm (.a :: s) ∧ f 4 = .a ∧ Wheel (degrees ∘ f) b g := by
  obtain ⟨f,b,g,hp,hw⟩ := h
  obtain ⟨i,hi⟩ := (List.mem_ofFn' f .a).mp (hp.mem_iff.mpr (by simp))
  let a := i - 4
  refine ⟨f ∘ shiftFive a, b ∘ shiftFive a, g ∘ shiftFive a,
    ((shiftFive a).ofFn_comp_perm f).trans hp, ?_, shiftWheel _ _ _ hw a⟩
  change f (4 + (i - 4)) = .a
  rw [show 4 + (i - 4) = i by abel]
  exact hi

lemma arrangedPath (s : List Shape) (hs : s.length = 4) :
    Arranged (.a :: s) ↔ Feasible (s.map weight) := by
  constructor
  · intro h
    obtain ⟨f,b,g,hp,ha,hw⟩ := pathLast s h
    have he : [f 0, f 1, f 2, f 3, Shape.a].Perm (.a :: s) := by
      simpa [List.ofFn_succ,ha] using hp
    have hs' : [f 0, f 1, f 2, f 3].Perm s := by
      have hc : [.a, f 0, f 1, f 2, f 3].Perm [f 0, f 1, f 2, f 3, Shape.a] :=
        List.perm_append_comm (l₁ := [Shape.a]) (l₂ := [f 0,f 1,f 2,f 3])
      exact (hc.trans he).cons_inv
    refine ⟨_, hs'.map weight, b,g, ?_⟩
    have hq : withGrades ([f 0,f 1,f 2,f 3].map weight) = degrees ∘ f := by
      funext i
      fin_cases i <;> simp [degrees, withGrades,ha,weight] <;> norm_num
    rwa [hq]
  · rintro ⟨t,ht,b,g,hw⟩
    rcases s with _ | ⟨a₀, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨z,xs⟩⟩⟩⟩⟩ <;> simp at hs
    have hf : List.Forall₂ (fun x y => x = weight y)
        ([a₀,c,d,e].map weight) [a₀,c,d,e] := by simp
    obtain ⟨r,hr,hp⟩ := List.perm_comp_forall₂ ht hf
    have hl : r.length = 4 := hp.length_eq
    rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨v,xs⟩⟩⟩⟩⟩ <;> simp at hl
    have ht' : t.length = 4 := hr.length_eq
    rcases t with _ | ⟨r₁, _ | ⟨r₂, _ | ⟨r₃, _ | ⟨r₄, _ | ⟨v,xs⟩⟩⟩⟩⟩ <;> simp at ht'
    simp at hr
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hr
    refine ⟨![x,y,z,u,.a], b,g, ?_, ?_⟩
    · have hc : [x,y,z,u,Shape.a].Perm [.a,x,y,z,u] :=
        List.perm_append_comm (l₁ := [x,y,z,u]) (l₂ := [Shape.a])
      simpa [List.ofFn_succ] using hc.trans (hp.cons Shape.a)
    · have hq : degrees ∘ ![x,y,z,u,Shape.a] = withGrades [weight x,weight y,weight z,weight u] := by
        funext i
        fin_cases i <;> simp [degrees, withGrades,weight] <;> norm_num
      rwa [hq]

theorem onePathClass (s : List Shape) (hs : s.length = 4)
    (hv : ∀ z ∈ s, z.valid) (ha : ∀ z ∈ s, z ≠ .a) :
    Arranged (.a :: s) ↔ Branches s :=
  (arrangedPath s hs).trans (singlePath s hs hv ha)


-- L12_cut
def Greedy {V : Type} (G : SimpleGraph V) (p : V → ℂ) : Prop :=
  ∀ s t, s ≠ t → ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t)

def Cut {V : Type} (G : SimpleGraph V) (p : V → ℂ) : Prop :=
  ∀ u v t, G.Adj u v → G.dist u t < G.dist v t → dist (p u) (p t) < dist (p v) (p t)

variable {V : Type} {G : SimpleGraph V}

lemma walkDist (ht : G.IsTree) {v t : V} (p : G.Walk v t) (hp : p.IsPath) :
    p.length = G.dist v t := by
  obtain ⟨q,hq,hd⟩ := ht.connected.exists_path_of_dist v t
  rw [(ht.existsUnique_path v t).unique hp hq, hd]

lemma nextStep (ht : G.IsTree) {v t : V} (h : v ≠ t) :
    ∃ u, G.Adj v u ∧ G.dist v t = G.dist u t + 1 := by
  obtain ⟨p,hp,hd⟩ := ht.connected.exists_path_of_dist v t
  cases p with
  | nil => exact (h rfl).elim
  | cons ha q =>
    exact ⟨_, ha, by rw [← hd, Walk.length_cons, walkDist ht q (Walk.IsPath.of_cons hp)]⟩

lemma uniqueStep (ht : G.IsTree) {u v t : V} (h : G.Adj v u)
    (hd : G.dist u t < G.dist v t) {w : V} (hw : G.Adj v w)
    (hw' : G.dist w t < G.dist v t) : u = w := by
  obtain ⟨p,_,hp⟩ := ht.connected.exists_path_of_dist u t
  obtain ⟨q,_,hq⟩ := ht.connected.exists_path_of_dist w t
  have h₁ : (Walk.cons h p).length = G.dist v t := by
    have hx := h.diff_dist_adj (u := t)
    rw [G.dist_comm (u := t) (v := u), G.dist_comm (u := t) (v := v)] at hx
    rw [Walk.length_cons, hp]
    omega
  have h₂ : (Walk.cons hw q).length = G.dist v t := by
    have hx := hw.diff_dist_adj (u := t)
    rw [G.dist_comm (u := t) (v := w), G.dist_comm (u := t) (v := v)] at hx
    rw [Walk.length_cons, hq]
    omega
  have he := (ht.existsUnique_path v t).unique
    ((Walk.cons h p).isPath_of_length_eq_dist h₁)
    ((Walk.cons hw q).isPath_of_length_eq_dist h₂)
  have hs := congrArg Walk.support he
  simp only [Walk.support_cons, List.cons.injEq] at hs
  cases p <;> cases q <;> simp at hs <;> aesop

lemma greedyInj {p : V → ℂ} (h : Greedy G p) : Function.Injective p := by
  intro s t he
  by_contra hn
  obtain ⟨u,_,hu⟩ := h s t hn
  rw [he,_root_.dist_self] at hu
  exact (not_lt_of_ge dist_nonneg) hu

lemma descending [Fintype V] {p : V → ℂ} (h : Greedy G p) (t : V) (v : V) :
    ∃ q : G.Walk v t, q.IsPath ∧ ∀ x ∈ q.support, dist (p x) (p t) ≤ dist (p v) (p t) := by
  let rank := fun v => (Finset.univ.filter fun x => dist (p x) (p t) < dist (p v) (p t)).card
  induction v using (measure rank).wf.induction with
  | h v ih =>
    by_cases e : v = t
    · subst v
      exact ⟨Walk.nil, by simp, by simp⟩
    obtain ⟨u,hu,hlt⟩ := h v t e
    have hr : rank u < rank v := by
      apply Finset.card_lt_card
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨_, hx'⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.trans hlt⟩
      · intro he
        exact lt_irrefl _ (Finset.mem_filter.mp (he (Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, hlt⟩))).2
    obtain ⟨q,hq,hq'⟩ := ih u hr
    refine ⟨Walk.cons hu q, hq.cons (fun hv => hlt.not_ge (hq' v hv)), ?_⟩
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (hq' x hx).trans hlt.le

theorem cutCriterion [Fintype V] (ht : G.IsTree) (p : V → ℂ) :
    Greedy G p ↔ Cut G p := by
  constructor
  · intro h u v t hu hd
    have hv : v ≠ t := by
      intro e
      subst v
      simp at hd
    obtain ⟨y,hy,hlt⟩ := h v t hv
    obtain ⟨q,hq,hq'⟩ := descending h t y
    have hpath := hq.cons (h := hy) (fun hx => hlt.not_ge (hq' v hx))
    have hlength := walkDist ht _ hpath
    rw [Walk.length_cons, walkDist ht _ hq] at hlength
    have hey := uniqueStep ht hy (by omega) hu.symm hd
    subst y
    exact hlt
  · intro h s t hs
    obtain ⟨u,hu,hd⟩ := nextStep ht hs
    exact ⟨u,hu,h u s t hu.symm (by omega)⟩


theorem toComplex : Drawable G ↔ ∃ p : V → ℂ, Greedy G p := by
  let E := Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)
  constructor
  · rintro ⟨p,h⟩
    refine ⟨fun v => E.symm (p v), fun s t hn => ?_⟩
    obtain ⟨u,ha,hd⟩ := h s t hn
    exact ⟨u,ha,by simpa only [E.symm.dist_map] using hd⟩
  · rintro ⟨p,h⟩
    refine ⟨fun v => E (p v), fun s t hn => ?_⟩
    obtain ⟨u,ha,hd⟩ := h s t hn
    exact ⟨u,ha,by simpa only [E.dist_map] using hd⟩


-- L13_rays
lemma cosineProduct (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.cos (x / y).arg * (‖x‖ * ‖y‖) = (x * star y).re := by
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr hy
  rw [Complex.cos_arg (div_ne_zero hx hy), norm_div, Complex.div_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

lemma rayBound (x y : ℂ) (h : ‖x‖ < dist x y) (h' : ‖y‖ < dist x y) :
    Real.pi / 3 < |(x / y).arg| := by
  have hx : x ≠ 0 := by rintro rfl; simpa using h'
  have hy : y ≠ 0 := by rintro rfl; simpa using h
  rw [dist_eq_norm] at h h'
  have hp : ‖x‖ ^ 2 < ‖x-y‖ ^ 2 := by gcongr
  have hq : ‖y‖ ^ 2 < ‖x-y‖ ^ 2 := by gcongr
  rw [← Complex.normSq_eq_norm_sq (x-y), Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hp hq
  by_contra! hθ
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ
  rw [Real.cos_abs, Real.cos_pi_div_three] at hc
  have hd := mul_le_mul_of_nonneg_right hc (mul_nonneg (norm_nonneg x) (norm_nonneg y))
  rw [cosineProduct x y hx hy, Complex.star_def] at hd
  rcases le_total ‖x‖ ‖y‖ with hl|hl
  · nlinarith [mul_le_mul_of_nonneg_left hl (norm_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_left hl (norm_nonneg y)]


-- L14_direction
noncomputable def direction (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

lemma directionNorm (t : ℝ) : ‖direction t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

lemma directionPlus (s t : ℝ) : direction (s + t) = direction s * direction t := by
  unfold direction
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

lemma directionSub (s t : ℝ) : direction (s - t) = direction s / direction t := by
  unfold direction
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]

lemma directionArg {t : ℝ} (h : -Real.pi < t) (h' : t ≤ Real.pi) :
    (direction t).arg = t := by
  unfold direction
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h,h'⟩

lemma directionPolar (x : ℂ) :
    (‖x‖ : ℂ) * direction x.arg = x :=
  Complex.norm_mul_exp_arg_mul_I x

lemma shiftArg (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : -Real.pi < x.arg - y.arg) (hu : x.arg - y.arg ≤ Real.pi) :
    (x / y).arg = x.arg - y.arg := by
  rw [← Complex.arg_coe_angle_toReal_eq_arg, Complex.arg_div_coe_angle hx hy,
    ← Real.Angle.coe_sub, Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hl,hu⟩]

lemma shiftArgAbs (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : -Real.pi ≤ x.arg - y.arg) (hu : x.arg - y.arg ≤ Real.pi) :
    |(x / y).arg| = |x.arg - y.arg| := by
  rcases hl.eq_or_lt with he | he
  · have h := shiftArg y x hy hx (by linarith [Real.pi_pos]) (by linarith)
    have he' : |(x / y).arg| = |(y / x).arg| := by
      rw [← Complex.arg_coe_angle_toReal_eq_arg (x / y), ← Complex.arg_coe_angle_toReal_eq_arg (y / x),
        Complex.arg_div_coe_angle hx hy, Complex.arg_div_coe_angle hy hx, ← neg_sub,
        Real.Angle.abs_toReal_neg]
    rw [he', h, abs_sub_comm]
  · rw [shiftArg x y hx hy he hu]


-- L16_diverge
noncomputable def proj (u e : ℂ) : ℝ := (u * star e).re

lemma projSym (u e : ℂ) : proj u e = proj e u := by
  simp [proj, Complex.mul_re]
  ring

lemma projSelf (u : ℂ) : proj u u = ‖u‖ ^ 2 := by
  rw [proj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma projLin (s t : ℝ) (u v e : ℂ) :
    proj (s • u - t • v) e = s * proj u e - t * proj v e := by
  simp [proj, Complex.mul_re, Complex.real_smul]
  ring

lemma projHalf (x y e : ℂ) :
    dist x y < dist (x + e) y ↔ 2 * proj (y - x) e < ‖e‖ ^ 2 := by
  rw [dist_comm x y, dist_comm (x+e) y, dist_eq_norm, dist_eq_norm,
    show y - (x + e) = y - x - e by abel]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq (y - x - e), Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  unfold proj
  rw [Complex.star_def]
  constructor <;> intro h <;> linarith

lemma projCS (e f : ℂ) : proj e f ^ 2 ≤ ‖e‖ ^ 2 * ‖f‖ ^ 2 := by
  have h := Complex.abs_re_le_norm (e * star f)
  rw [norm_mul, norm_star] at h
  rw [← mul_pow]
  unfold proj
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

lemma meetingParameters (e f : ℂ) (he : e ≠ 0) (hf : f ≠ 0) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h₁ : 2 * (s * ‖e‖ ^ 2 - t * proj e f) < ‖e‖ ^ 2)
    (h₂ : 2 * (t * ‖f‖ ^ 2 - s * proj e f) < ‖f‖ ^ 2)
    (h₃ : 2 * (s * ‖e‖ ^ 2 - (t - 1) * proj e f) < ‖e‖ ^ 2)
    (h₄ : 2 * (t * ‖f‖ ^ 2 - (s - 1) * proj e f) < ‖f‖ ^ 2) :
    s < 1 ∧ t < 1 := by
  have hp := norm_pos_iff.mpr he
  have hq := norm_pos_iff.mpr hf
  by_cases h : proj e f ≤ 0
  · constructor
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le h, sq_pos_of_pos hp]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le h, sq_pos_of_pos hq]
  have ha : 0 < proj e f := lt_of_not_ge h
  have he' : 0 < ‖e‖ ^ 2 := by positivity
  have hf' : 0 < ‖f‖ ^ 2 := by positivity
  by_contra! hbad
  have hh : 1 ≤ s ∨ 1 ≤ t := (lt_or_ge s 1).elim (fun hs => Or.inr (hbad hs)) Or.inl
  have hst : 1 < s ∧ 1 < t := by
    rcases hh with hs'|ht'
    · have ht' : 1 < t := by nlinarith [mul_nonneg (sub_nonneg.mpr hs') he'.le]
      exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) hf'.le], ht'⟩
    · have hs' : 1 < s := by nlinarith [mul_nonneg (sub_nonneg.mpr ht') hf'.le]
      exact ⟨hs', by nlinarith [mul_nonneg (sub_nonneg.mpr hs'.le) he'.le]⟩
  have hleft : (s - 1) * ‖e‖ ^ 2 < (t - 1) * proj e f := by linarith
  have hright : (t - 1) * ‖f‖ ^ 2 < (s - 1) * proj e f := by linarith
  have hst' : 0 < (s - 1) * (t - 1) := by
    exact mul_pos (sub_pos.mpr hst.1) (sub_pos.mpr hst.2)
  have hm := mul_lt_mul hleft hright.le (mul_pos (sub_pos.mpr hst.2) hf')
    (mul_pos (sub_pos.mpr hst.2) ha).le
  have hl := mul_le_mul_of_nonneg_left (projCS e f) hst'.le
  linarith


lemma rayMeeting (x y e f : ℂ) (he : e ≠ 0) (hf : f ≠ 0)
    (h₁ : dist x y < dist (x + e) y) (h₂ : dist y x < dist (y + f) x)
    (h₃ : dist x (y + f) < dist (x + e) (y + f))
    (h₄ : dist y (x + e) < dist (y + f) (x + e))
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (h : x + s • e = y + t • f) :
    s < 1 ∧ t < 1 := by
  have p₁ := (projHalf _ _ _).mp h₁
  have p₂ := (projHalf _ _ _).mp h₂
  have p₃ := (projHalf _ _ _).mp h₃
  have p₄ := (projHalf _ _ _).mp h₄
  have hxy : y - x = s • e - t • f := by rw [show y = x + s • e - t • f by rw [h]; abel]; abel
  have hyx : x - y = t • f - s • e := by rw [← neg_sub, hxy, neg_sub]
  have hxy' : y + f - x = s • e - (t - 1) • f := by
    rw [show y + f - x = y - x + f by abel, hxy, sub_smul, one_smul]
    abel
  have hyx' : x + e - y = t • f - (s - 1) • e := by
    rw [show x + e - y = x - y + e by abel, hyx, sub_smul, one_smul]
    abel
  rw [hxy, projLin, projSelf, projSym f e] at p₁
  rw [hyx, projLin, projSelf] at p₂
  rw [hxy', projLin, projSelf, projSym f e] at p₃
  rw [hyx', projLin, projSelf] at p₄
  exact meetingParameters e f he hf s t hs ht p₁ p₂ p₃ p₄


-- L17_four
def WheelFour (w b g : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 < b i ∧ 0 < g i ∧ b i + g i = 90 ∧ b i + g (i + 1) < w i) ∧
  (∏ i, Real.sin (b i * Real.pi / 180)) = ∏ i, Real.sin (g i * Real.pi / 180)

noncomputable def sinDeg (x : ℝ) : ℝ := Real.sin (x * Real.pi / 180)

lemma sinDegPositive {x : ℝ} (h : 0 < x) (h' : x ≤ 90) : 0 < sinDeg x := by
  unfold sinDeg
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos h Real.pi_pos) (by norm_num)
  · nlinarith [Real.pi_pos]

lemma shiftFour (r : Fin 4 → ℝ) (h : ∀ i j, r i - r j < 90) :
    ∃ u : ℝ, (∀ i, 0 < u + r i ∧ u + r i < 90) ∧
      (∏ i, sinDeg (u + r i)) = ∏ i, sinDeg (90 - (u + r i)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  let lo := -r i
  let hi' := 90 - r j
  have hm : lo < hi' := by dsimp [lo,hi']; linarith [h j i]
  let F := fun u => (∏ k, sinDeg (u + r k)) - (∏ k, sinDeg (90 - (u + r k)))
  have hc : Continuous F := by unfold F sinDeg; fun_prop
  have hl : F lo < 0 := by
    have hzero : (∏ k, sinDeg (lo + r k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [lo, sinDeg]
    have hpos : 0 < ∏ k, sinDeg (90 - (lo + r k)) := by
      apply Finset.prod_pos
      intro k hk
      apply sinDegPositive
      · dsimp [lo]; linarith [h k i]
      · dsimp [lo]; linarith [hi k hk]
    unfold F
    rw [hzero]
    linarith
  have hu : 0 < F hi' := by
    have hzero : (∏ k, sinDeg (90 - (hi' + r k))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hi', sinDeg]
    have hpos : 0 < ∏ k, sinDeg (hi' + r k) := by
      apply Finset.prod_pos
      intro k hk
      apply sinDegPositive
      · dsimp [hi']; linarith [h j k]
      · dsimp [hi']; linarith [hj k hk]
    unfold F
    rw [hzero]
    linarith
  obtain ⟨u,hu',he⟩ := intermediate_value_Icc hm.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F lo) (F hi') from ⟨hl.le, hu.le⟩)
  have h₁ : lo < u := lt_of_le_of_ne hu'.1 (by rintro rfl; exact hl.ne he)
  have h₂ : u < hi' := lt_of_le_of_ne hu'.2 (by rintro rfl; exact hu.ne he.symm)
  refine ⟨u, fun k => ?_, sub_eq_zero.mp he⟩
  dsimp [lo,hi'] at h₁ h₂
  exact ⟨by linarith [hi k (Finset.mem_univ k)], by linarith [hj k (Finset.mem_univ k)]⟩

theorem fourSpokes (a b c d : ℝ) (ha : a ≤ 180) (hd : 0 < d)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hs : 360 < a+b+c+d) :
    ∃ x y, WheelFour ![a,d,b,c] x y := by
  let m := 360 / (a+b+c+d)
  have hm : 0 < m := div_pos (by norm_num) (by linarith)
  have hm' : m < 1 := (div_lt_one (by linarith : 0 < a+b+c+d)).mpr hs
  have ht : m * a + m * b + m * c + m * d = 360 := by
    rw [← mul_add, ← mul_add, ← mul_add]
    exact div_mul_cancel₀ _ (by linarith)
  have ha' : m * a < 180 := by nlinarith
  have hd' : 0 < m * d := mul_pos hm hd
  have h₁ := mul_le_mul_of_nonneg_left hab hm.le
  have h₂ := mul_le_mul_of_nonneg_left hbc hm.le
  have h₃ := mul_le_mul_of_nonneg_left hcd hm.le
  let r : Fin 4 → ℝ := ![0,90-m*a,180-m*a-m*d,m*c-90]
  have h : ∀ i j, r i - r j < 90 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [r] <;> linarith
  obtain ⟨u,hu,hprod⟩ := shiftFour r h
  refine ⟨fun i => u + r i, fun i => 90 - (u + r i), ?_, hprod⟩
  intro i
  refine ⟨(hu i).1, sub_pos.mpr (hu i).2, by ring, ?_⟩
  have hla : m*a < a := by nlinarith
  have hlb : m*b < b := by nlinarith
  have hlc : m*c < c := by nlinarith
  have hld : m*d < d := by nlinarith
  fin_cases i
  · change u + 0 + (90 - (u + (90 - m*a))) < a
    linarith
  · change u + (90 - m*a) + (90 - (u + (180 - m*a - m*d))) < d
    linarith
  · change u + (180 - m*a - m*d) + (90 - (u + (m*c-90))) < b
    linarith
  · change u + (m*c-90) + (90 - (u + 0)) < c
    linarith


-- L18_small
def LinearWheel {n : ℕ} [NeZero n] (w b g : Fin n → ℝ) : Prop :=
  (∀ i, 0 < b i ∧ 0 < g i ∧ 2 * b i + g i < 180 ∧
    b i + 2 * g i < 180 ∧ b i + g (i + 1) < w i) ∧
  (∑ i, (b i + g i)) = 180 * ((n : ℝ) - 2) ∧
  (∏ i, Real.sin (b i * Real.pi / 180)) = ∏ i, Real.sin (g i * Real.pi / 180)

lemma symmetricWheel {n : ℕ} [NeZero n] (w u : Fin n → ℝ)
    (hs : ∑ i, u i = 180 * ((n : ℝ) - 2))
    (hu : ∀ i, 0 < u i ∧ u i < w i)
    (h : ∀ i, 2 * u i + u (i - 1) < 360 ∧ u i + 2 * u (i - 1) < 360) :
    ∃ b g, LinearWheel w b g := by
  let e : Equiv.Perm (Fin n) :=
    ⟨fun i => i - 1, fun i => i + 1, fun _ => sub_add_cancel _ _, fun _ => add_sub_cancel_right _ _⟩
  refine ⟨fun i => u i / 2, fun i => u (i-1) / 2, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [add_sub_cancel_right]
    obtain ⟨h₁,h₂⟩ := h i
    exact ⟨by linarith [(hu i).1], by linarith [(hu (i-1)).1],
      by linarith, by linarith, by linarith [(hu i).2]⟩
  · have hsum : (∑ i, u (i - 1)) = ∑ i, u i := Fintype.sum_equiv e _ _ (fun _ => rfl)
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, hsum, hs]
    ring
  · exact (Fintype.prod_equiv e (fun i => Real.sin (u (i-1) / 2 * Real.pi / 180))
      (fun i => Real.sin (u i / 2 * Real.pi / 180)) (fun _ => rfl)).symm

lemma scaledWheel {n : ℕ} [NeZero n] (w : Fin n → ℝ)
    (hn : 3 ≤ n) (hw : ∀ i, 0 < w i ∧ w i ≤ 120)
    (hs : 180 * ((n : ℝ) - 2) < ∑ i, w i) :
    ∃ b g, LinearWheel w b g := by
  let a := 180 * ((n : ℝ) - 2)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; linarith
  have ht : 0 < ∑ i, w i := ha.trans hs
  let m := a / ∑ i, w i
  have hm : 0 < m := div_pos ha ht
  have hm' : m < 1 := (div_lt_one ht).mpr hs
  let u := fun i => m * w i
  have hu : ∀ i, 0 < u i ∧ u i < w i := fun i =>
    ⟨mul_pos hm (hw i).1, by dsimp [u]; nlinarith [(hw i).1]⟩
  apply symmetricWheel w u _ hu
  · intro i
    constructor <;> linarith [(hu i).2, (hu (i-1)).2, (hw i).2, (hw (i-1)).2]
  · dsimp [u,m]
    rw [← Finset.mul_sum, div_mul_cancel₀ _ ht.ne']

lemma threeSpokes (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (hs : 180 < ∑ i, w i) : ∃ b g, LinearWheel w b g := by
  let m := 180 / ∑ i, w i
  have hm : 0 < m := div_pos (by norm_num) (by linarith)
  have hm' : m < 1 := (div_lt_one (by linarith : 0 < ∑ i, w i)).mpr hs
  let u := fun i => m * w i
  have hu : ∀ i, 0 < u i ∧ u i < w i := fun i =>
    ⟨mul_pos hm (hw i), by dsimp [u]; nlinarith [hw i]⟩
  have hsum : ∑ i, u i = 180 := by
    dsimp [u,m]
    rw [← Finset.mul_sum, div_mul_cancel₀ _ (by linarith)]
  apply symmetricWheel w u _ hu
  · intro i
    rw [Fin.sum_univ_three] at hsum
    have h₁ := (hu 0).1
    have h₂ := (hu 1).1
    have h₃ := (hu 2).1
    fin_cases i
    · change 2*u 0 + u 2 < 360 ∧ u 0 + 2*u 2 < 360
      constructor <;> linarith
    · change 2*u 1 + u 0 < 360 ∧ u 1 + 2*u 0 < 360
      constructor <;> linarith
    · change 2*u 2 + u 1 < 360 ∧ u 2 + 2*u 1 < 360
      constructor <;> linarith
  · norm_num
    exact hsum


-- L19_twoPaths
def SpokesFive (b g : Fin 5 → ℝ) : Prop :=
  (∀ i, 0 < b i ∧ 0 < g i ∧ 2 * b i + g i < 180 ∧ b i + 2 * g i < 180) ∧
  (∑ i, (b i + g i)) = 540

lemma spokeFacts (b g : Fin 5 → ℝ) (h : SpokesFive b g) (i : Fin 5) :
    b i < 90 ∧ g i < 90 ∧ b i + g i < 120 ∧
    2 * b i + g i < 180 ∧ b i + 2 * g i < 180 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.1 i
  exact ⟨by linarith, by linarith, by linarith, h₃, h₄⟩

lemma twoConsecutive (b g : Fin 5 → ℝ) (h : SpokesFive b g) :
    240 < (b 0 + g 1) + (b 1 + g 2) + (b 2 + g 3) := by
  have hs := h.2
  rw [Fin.sum_univ_five] at hs
  have h₀ := (spokeFacts b g h 0).2.1
  have h₃ := (spokeFacts b g h 3).1
  have h₄ := (spokeFacts b g h 4).2.2.1
  linarith

lemma twoSeparated (b g : Fin 5 → ℝ) (h : SpokesFive b g) :
    240 < (b 0 + g 1) + (b 1 + g 2) + (b 3 + g 4) := by
  have hs := h.2
  rw [Fin.sum_univ_five] at hs
  obtain ⟨_,_,_,_,h₀⟩ := spokeFacts b g h 0
  have h₁ := (spokeFacts b g h 1).2.2.1
  obtain ⟨_,_,_,h₂,_⟩ := spokeFacts b g h 2
  obtain ⟨_,_,_,_,h₃⟩ := spokeFacts b g h 3
  obtain ⟨_,_,_,h₄,_⟩ := spokeFacts b g h 4
  linarith

lemma threeConsecutive (b g : Fin 5 → ℝ) (h : SpokesFive b g) :
    120 < (b 0 + g 1) + (b 1 + g 2) := by
  have hs := h.2
  rw [Fin.sum_univ_five] at hs
  have h₀ := (spokeFacts b g h 0).2.1
  have h₂ := (spokeFacts b g h 2).1
  have h₃ := (spokeFacts b g h 3).2.2.1
  have h₄ := (spokeFacts b g h 4).2.2.1
  linarith

lemma threeSeparated (b g : Fin 5 → ℝ) (h : SpokesFive b g) :
    120 < (b 1 + g 2) + (b 3 + g 4) := by
  have hs := h.2
  rw [Fin.sum_univ_five] at hs
  have h₀ := (spokeFacts b g h 0).2.2.1
  obtain ⟨_,_,_,_,h₁⟩ := spokeFacts b g h 1
  obtain ⟨_,_,_,h₂,_⟩ := spokeFacts b g h 2
  obtain ⟨_,_,_,_,h₃⟩ := spokeFacts b g h 3
  obtain ⟨_,_,_,h₄,_⟩ := spokeFacts b g h 4
  linarith


-- L20_paths
noncomputable def sine (t : ℝ) : ℝ := Real.sin (t * Real.pi / 180)

lemma sinePositive {t : ℝ} (h : 0 < t) (h' : t < 180) : 0 < sine t := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos h Real.pi_pos) (by norm_num)
  · nlinarith [Real.pi_pos]

lemma checkFive (w b g : Fin 5 → ℝ)
    (h : ∀ i, 0 < b i ∧ 0 < g i ∧ 2 * b i + g i < 180 ∧ b i + 2 * g i < 180)
    (h₀ : b 0 + g 1 < w 0) (h₁ : b 1 + g 2 < w 1) (h₂ : b 2 + g 3 < w 2)
    (h₃ : b 3 + g 4 < w 3) (h₄ : b 4 + g 0 < w 4) :
    ∀ i, 0 < b i ∧ 0 < g i ∧ 2 * b i + g i < 180 ∧ b i + 2 * g i < 180 ∧
      b i + g (i+1) < w i := by
  intro i
  obtain ⟨ha,hb,hc,hd⟩ := h i
  refine ⟨ha,hb,hc,hd,?_⟩
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

lemma fourPaths (w : ℝ) (h : 0 < w) :
    ∃ b g, Wheel ![180,w,180,180,180] b g := by
  let x := min (w/4) 30
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x ≤ 30 := min_le_right _ _
  have hw : 2*x < w := by linarith [show x ≤ w / 4 from min_le_left _ _]
  let y := 90 - 3*x/4
  let z := 60 - x/12
  refine ⟨![z,x,y,z,z], ![z,y,x,z,z], ?_, ?_, ?_⟩
  · apply checkFive
    · intro i
      fin_cases i
      · change 0 < z ∧ 0 < z ∧ 2 * (z) + (z) < 180 ∧
            (z) + 2 * (z) < 180
        dsimp [y,z]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < x ∧ 0 < y ∧ 2 * (x) + (y) < 180 ∧
            (x) + 2 * (y) < 180
        dsimp [y,z]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < y ∧ 0 < x ∧ 2 * (y) + (x) < 180 ∧
            (y) + 2 * (x) < 180
        dsimp [y,z]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < z ∧ 0 < z ∧ 2 * (z) + (z) < 180 ∧
            (z) + 2 * (z) < 180
        dsimp [y,z]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < z ∧ 0 < z ∧ 2 * (z) + (z) < 180 ∧
            (z) + 2 * (z) < 180
        dsimp [y,z]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · change (z) + (y) < 180
      simp only [y,z]
      linarith
    · change (x) + (x) < w
      linarith
    · change (y) + (z) < 180
      simp only [y,z]
      linarith
    · change (z) + (z) < 180
      simp only [z]
      linarith
    · change (z) + (z) < 180
      simp only [z]
      linarith
  · rw [Fin.sum_univ_five]
    change z+z+(x+y)+(y+x)+(z+z)+(z+z) = 540
    dsimp [y,z]
    ring
  · rw [Fin.prod_univ_five, Fin.prod_univ_five]
    simp
    ring <;> tauto

lemma threePaths (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ 120) (hv' : v ≤ 120) (h : 120 < u + v) :
    ∃ b g, Wheel ![180,u,180,v,180] b g := by
  let a := (120 + (u + v)) / (2 * (u + v))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a < 1 := (div_lt_one (by linarith : 0 < 2 * (u + v))).mpr (by linarith)
  let x := a*u
  let y := a*v
  have hx : 0 < x := mul_pos ha hu
  have hy : 0 < y := mul_pos ha hv
  have hx' : x < u := by dsimp [x]; nlinarith
  have hy' : y < v := by dsimp [y]; nlinarith
  have ht : x + y = (120 + (u + v)) / 2 := by
    dsimp [x,y,a]
    field_simp
    <;> ring
  let δ := (x+y-120)/16
  let z := 90 - (x+y)/4 + 2*δ
  let p := 90 - x/4 - δ
  let q := 90 - y/4 - δ
  refine ⟨![z,x/2,p,y/2,q], ![z,p,x/2,q,y/2], ?_, ?_, ?_⟩
  · apply checkFive
    · intro i
      fin_cases i
      · change 0 < z ∧ 0 < z ∧ 2 * (z) + (z) < 180 ∧
            (z) + 2 * (z) < 180
        dsimp [z,p,q,δ]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < x/2 ∧ 0 < p ∧ 2 * (x/2) + (p) < 180 ∧
            (x/2) + 2 * (p) < 180
        dsimp [z,p,q,δ]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < p ∧ 0 < x/2 ∧ 2 * (p) + (x/2) < 180 ∧
            (p) + 2 * (x/2) < 180
        dsimp [z,p,q,δ]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < y/2 ∧ 0 < q ∧ 2 * (y/2) + (q) < 180 ∧
            (y/2) + 2 * (q) < 180
        dsimp [z,p,q,δ]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < q ∧ 0 < y/2 ∧ 2 * (q) + (y/2) < 180 ∧
            (q) + 2 * (y/2) < 180
        dsimp [z,p,q,δ]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · change (z) + (p) < 180
      simp only [z,p,δ]
      linarith
    · change (x/2) + (x/2) < u
      linarith
    · change (p) + (q) < 180
      simp only [p,q,δ]
      linarith
    · change (y/2) + (y/2) < v
      linarith
    · change (q) + (z) < 180
      simp only [z,q,δ]
      linarith
  · rw [Fin.sum_univ_five]
    change z+z+(x/2+p)+(p+x/2)+(y/2+q)+(q+y/2) = 540
    dsimp [z,p,q,δ]
    ring
  · rw [Fin.prod_univ_five, Fin.prod_univ_five]
    simp
    ring <;> tauto


lemma twoPaths (u v w : ℝ) (hu : 90 < u) (hv : 90 < v)
    (hu' : u ≤ 120) (hv' : v ≤ 120) (h : 240 < u+v+w) :
    ∃ b g, Wheel ![w,180,v,u,180] b g := by
  let δ := min (min (u+v+w-240) (u+v-180)) 1 / 1000
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (lt_min (lt_min (by linarith) (by linarith)) (by norm_num)) (by norm_num)
  have hδ' : δ ≤ 1 / 1000 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have h₁ : 1000*δ ≤ u+v+w-240 := by
    dsimp [δ]
    linarith [show min (min (u+v+w-240) (u+v-180)) 1 ≤ u+v+w-240 from
      (min_le_left _ _).trans (min_le_left _ _)]
  have h₂ : 1000*δ ≤ u+v-180 := by
    dsimp [δ]
    linarith [show min (min (u+v+w-240) (u+v-180)) 1 ≤ u+v-180 from
      (min_le_left _ _).trans (min_le_right _ _)]
  let a := (1-δ)*u
  let b := (1-δ)*v
  let c := 240-a-b+8*δ
  have ha : 60 < a := by dsimp [a]; nlinarith
  have hb : 60 < b := by dsimp [b]; nlinarith
  have ha' : a + δ < 120 := by dsimp [a]; nlinarith
  have hb' : b + δ < 120 := by dsimp [b]; nlinarith
  have ha'' : a < u := by dsimp [a]; nlinarith
  have hb'' : b < v := by dsimp [b]; nlinarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hc' : c < 60 := by dsimp [c,a,b]; nlinarith
  have hc'' : c < w := by dsimp [c,a,b]; nlinarith
  let B := fun x : ℝ => ![x,90-c/2+x/2-δ,b-60+δ,60-δ,120-a/2-δ]
  let D := fun x : ℝ => ![90-x/2-δ,c-x,120-b/2-δ,60-δ,a-60+δ]
  let F := fun x => (∏ i, sine (B x i)) - ∏ i, sine (D x i)
  have hF : Continuous F := by
    unfold F sine B D
    simp only [Fin.prod_univ_five]
    norm_num
    fun_prop
  have h0 : F 0 < 0 := by
    have hzero : (∏ i, sine (B 0 i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ 0)
      simp [B,sine]
    have hpos : 0 < ∏ i, sine (D 0 i) := by
      apply Finset.prod_pos
      intro i _
      apply sinePositive <;> fin_cases i <;> norm_num [D] <;> linarith
    unfold F
    rw [hzero]
    linarith
  have h1 : 0 < F c := by
    have hzero : (∏ i, sine (D c i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ 1)
      simp [D,sine]
    have hpos : 0 < ∏ i, sine (B c i) := by
      apply Finset.prod_pos
      intro i _
      apply sinePositive <;> fin_cases i <;> norm_num [B] <;> linarith
    unfold F
    rw [hzero]
    linarith
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hc.le hF.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F 0) (F c) from ⟨h0.le, h1.le⟩)
  have hx₀ : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact h0.ne he)
  have hx₁ : x < c := lt_of_le_of_ne hx.2 (by rintro rfl; exact h1.ne he.symm)
  refine ⟨B x, D x, ?_, ?_, sub_eq_zero.mp he⟩
  · apply checkFive
    · intro i
      fin_cases i
      · change 0 < x ∧ 0 < 90-x/2-δ ∧ 2 * (x) + (90-x/2-δ) < 180 ∧
            (x) + 2 * (90-x/2-δ) < 180
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < 90-c/2+x/2-δ ∧ 0 < c-x ∧ 2 * (90-c/2+x/2-δ) + (c-x) < 180 ∧
            (90-c/2+x/2-δ) + 2 * (c-x) < 180
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < b-60+δ ∧ 0 < 120-b/2-δ ∧ 2 * (b-60+δ) + (120-b/2-δ) < 180 ∧
            (b-60+δ) + 2 * (120-b/2-δ) < 180
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < 60-δ ∧ 0 < 60-δ ∧ 2 * (60-δ) + (60-δ) < 180 ∧
            (60-δ) + 2 * (60-δ) < 180
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · change 0 < 120-a/2-δ ∧ 0 < a-60+δ ∧ 2 * (120-a/2-δ) + (a-60+δ) < 180 ∧
            (120-a/2-δ) + 2 * (a-60+δ) < 180
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · change (x) + (c-x) < w
      linarith
    · change (90-c/2+x/2-δ) + (120-b/2-δ) < 180
      linarith
    · change (b-60+δ) + (60-δ) < v
      linarith
    · change (60-δ) + (a-60+δ) < u
      linarith
    · change (120-a/2-δ) + (90-x/2-δ) < 180
      linarith
  · rw [Fin.sum_univ_five]
    norm_num [B,D]
    dsimp [c]
    ring


-- L21_dilation
open Filter Topology
noncomputable def scaleAt (x y : V → ℂ) (r : ℝ) (v : V) : ℂ := x v + r • y v

def Leading (x y : V → ℂ) (u v t : V) : Prop :=
  dist (x u) (x t) < dist (x v) (x t) ∨
  (x u = x v ∧ 0 < proj (x u - x t) (y v - y u)) ∨
  (x u = x v ∧ x u = x t ∧ dist (y u) (y t) < dist (y v) (y t))

lemma scaleComparison (x y : V → ℂ) (u v t : V) (h : Leading x y u v t) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      dist (scaleAt x y r u) (scaleAt x y r t) < dist (scaleAt x y r v) (scaleAt x y r t) := by
  rcases h with h|⟨e,h⟩|⟨e,e',h⟩
  · have h₁ : Continuous fun r => dist (scaleAt x y r u) (scaleAt x y r t) := by
      unfold scaleAt
      fun_prop
    have h₂ : Continuous fun r => dist (scaleAt x y r v) (scaleAt x y r t) := by
      unfold scaleAt
      fun_prop
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact h₁.continuousAt.eventually_lt h₂.continuousAt (by simpa [scaleAt] using h)
  · let f := fun r : ℝ =>
      proj (scaleAt x y r t - scaleAt x y r u) (y v - y u)
    have hc : Continuous f := by
      unfold f proj scaleAt
      fun_prop
    have h0 : f 0 < 0 := by
      simp only [f,scaleAt,zero_smul,add_zero]
      rw [← neg_sub (x u) (x t), proj, neg_mul, Complex.neg_re]
      exact neg_lt_zero.mpr h
    have hh : ∀ᶠ r in 𝓝 (0 : ℝ), f r < 0 :=
      hc.continuousAt.eventually_lt continuousAt_const h0
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hp
    have hr0 : 0 < r := hp
    have he : scaleAt x y r v = scaleAt x y r u + r • (y v - y u) := by
      rw [scaleAt,scaleAt,e,smul_sub]
      abel
    rw [he,projHalf]
    have hlin : proj (scaleAt x y r t - scaleAt x y r u) (r • (y v - y u)) = r * f r := by
      rw [projSym, show r • (y v - y u) = r • (y v - y u) - (0 : ℝ) • (y v - y u) by simp,
        projLin,zero_mul,sub_zero,projSym]
    rw [hlin]
    exact lt_of_lt_of_le (mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg hr0 hr))
      (sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    have ev : x v = x t := e.symm.trans e'
    simp only [scaleAt, e', ev, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr0]
    rw [dist_eq_norm,dist_eq_norm] at h
    exact mul_lt_mul_of_pos_left h hr0

theorem finiteScale [Fintype V] (x y : V → ℂ)
    (h : ∀ u v t, G.Adj u v → G.dist u t < G.dist v t → Leading x y u v t) :
    ∃ r : ℝ, 0 < r ∧ Cut G (scaleAt x y r) := by
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), Cut G (scaleAt x y r) := by
    unfold Cut
    apply Filter.eventually_all.mpr
    intro u
    apply Filter.eventually_all.mpr
    intro v
    apply Filter.eventually_all.mpr
    intro t
    by_cases hh : G.Adj u v ∧ G.dist u t < G.dist v t
    · filter_upwards [scaleComparison x y u v t (h u v t hh.1 hh.2)] with r hr
      exact fun _ _ => hr
    · exact Filter.Eventually.of_forall fun _ ha hd => (hh ⟨ha,hd⟩).elim
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  exact (hpos.and he).exists


-- L22_triangle
lemma sineComparison (a b : ℝ) (hb : 0 < b) (h : b < a) (h' : a+b < Real.pi) :
    Real.sin b < Real.sin a := by
  by_cases ha : a ≤ Real.pi / 2
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ha h
  · rw [← Real.sin_pi_sub a]
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [Real.pi_pos]

lemma directionComponents (t : ℝ) :
    (direction t).re = Real.cos t ∧ (direction t).im = Real.sin t := by
  simp [direction, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma triangleVector (a b c r s : ℝ) (hc : 0 < c) (hc' : c < Real.pi)
    (hs : a+b+c = Real.pi) (hr : r * Real.sin b = s * Real.sin c) :
    (s : ℂ) * direction a - r = (↑(r * Real.sin a / Real.sin c) : ℂ) * direction (Real.pi-b) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hc hc'
  have hh : Real.sin c = Real.sin a * Real.cos b + Real.cos a * Real.sin b := by
    rw [show c = Real.pi - (a+b) by linarith, Real.sin_pi_sub, Real.sin_add]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      (directionComponents _).1, Real.cos_pi_sub, zero_mul, sub_zero]
    field_simp [hsin.ne']
    linarith [congrArg (fun t => r * t) hh, congrArg (fun t => Real.cos a * t) hr]
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      (directionComponents _).2, Real.sin_pi_sub, zero_mul, add_zero, sub_zero]
    field_simp [hsin.ne']
    linarith [congrArg (fun t => Real.sin a * t) hr]

lemma triangleSpoke (a b c r s : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hba : b < a) (hca : c < a) (hs : a+b+c = Real.pi)
    (hp : 0 < r) (_hq : 0 < s) (hr : r * Real.sin b = s * Real.sin c) :
    r < dist ((s : ℂ) * direction a) r ∧ s < dist ((s : ℂ) * direction a) r := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hc (by linarith : c < Real.pi)
  have hsin' := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < a) (by linarith : a < Real.pi)
  rw [dist_eq_norm, triangleVector a b c r s hc (by linarith) hs hr,
    norm_mul, directionNorm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  constructor
  · rw [lt_div_iff₀ hsin]
    exact mul_lt_mul_of_pos_left (sineComparison a c hc hca (by linarith)) hp
  · rw [lt_div_iff₀ hsin, ← hr]
    exact mul_lt_mul_of_pos_left (sineComparison a b hb hba (by linarith)) hp


-- L23_convex
lemma sinBack {x : ℝ} (h : Real.pi ≤ x) (h' : x < 2 * Real.pi) :
    Real.sin x ≤ 0 := by
  rw [← Real.sin_sub_two_pi x]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

lemma sinBackStrict {x : ℝ} (h : Real.pi < x) (h' : x < 2 * Real.pi) :
    Real.sin x < 0 := by
  rw [← Real.sin_sub_two_pi x]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

theorem convexSide (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n)
    (r θ : ℕ → ℝ) (hr : ∀ i < n, 0 < r i)
    (hθ : ∀ i < n, 0 ≤ θ i ∧ θ i < 2 * Real.pi)
    (hinc : ∀ i j, i < j → j < n → θ i < θ j)
    (hzero : ∑ i ∈ Finset.range n, r i * Real.sin (θ i) = 0) :
    0 < ∑ i ∈ Finset.range k, r i * Real.sin (θ i) := by
  by_cases h : θ k ≤ Real.pi
  · apply Finset.sum_pos'
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      exact mul_nonneg (hr i (hi'.trans hkn)).le
        (Real.sin_nonneg_of_nonneg_of_le_pi (hθ i (hi'.trans hkn)).1
          ((hinc i k hi' hkn).le.trans h))
    · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
      have h1 : 1 < n := by omega
      have hl : 0 < θ 1 := (hθ 0 (by omega)).1.trans_lt (hinc 0 1 (by omega) h1)
      exact mul_pos (hr 1 h1) (Real.sin_pos_of_pos_of_lt_pi hl
        ((hinc 1 k (by omega) hkn).trans_le h))
  · have hp : Real.pi < θ k := lt_of_not_ge h
    have hsum : (∑ i ∈ Finset.Ico k n, r i * Real.sin (θ i)) < 0 := by
      apply Finset.sum_neg'
      · intro i hi
        obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
        have hki : θ k ≤ θ i := by
          rcases hl.eq_or_lt with e|e
          · exact e ▸ le_rfl
          · exact (hinc k i e hu).le
        exact mul_nonpos_of_nonneg_of_nonpos (hr i hu).le
          (sinBack (hp.le.trans hki) (hθ i hu).2)
      · exact ⟨k,Finset.mem_Ico.mpr ⟨le_rfl,hkn⟩,
          mul_neg_of_pos_of_neg (hr k hkn) (sinBackStrict hp (hθ k hkn).2)⟩
    rw [← Finset.sum_range_add_sum_Ico _ hkn.le] at hzero
    linarith


-- L24_lengths
lemma lengthCycle {n : ℕ} [NeZero n] (f : Fin n → ℝ)
    (hf : ∀ i, 0 < f i) (hprod : ∏ i, f i = 1) :
    ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ ∀ i, r (i + 1) = r i * f i := by
  let g := fun k : ℕ => if h : k < n then f ⟨k,h⟩ else 1
  let r := fun i : Fin n => ∏ k ∈ Finset.range i.val, g k
  have hh : ∀ i : Fin n, g i.val = f i := by
    intro i
    simp [g,i.isLt]
  have hu : ∏ k ∈ Finset.range n, g k = 1 := by
    rw [← Fin.prod_univ_eq_prod_range]
    simpa only [hh] using hprod
  refine ⟨r, ?_, ?_⟩
  · intro i
    apply Finset.prod_pos
    intro k hk
    have h := (Finset.mem_range.mp hk).trans i.isLt
    simp only [g, dif_pos h]
    exact hf _
  · intro i
    have h₁ : i.val + 1 ≤ n := i.isLt
    have h₂ := Finset.prod_range_succ g i.val
    rw [hh] at h₂
    change r (i+1) = (∏ k ∈ Finset.range i.val, g k) * f i
    rw [← h₂]
    have hv : (i + 1).val = (i.val + 1) % n := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    by_cases h : i.val + 1 = n
    · rw [h,hu]
      simp [r,hv,h]
    · have hi : i.val + 1 < n := lt_of_le_of_ne h₁ h
      simp [r,hv,Nat.mod_eq_of_lt hi]

lemma sineLengths {n : ℕ} [NeZero n] (b g : Fin n → ℝ)
    (hb : ∀ i, 0 < Real.sin (b i)) (hg : ∀ i, 0 < Real.sin (g i))
    (h : (∏ i, Real.sin (b i)) = ∏ i, Real.sin (g i)) :
    ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ ∀ i,
      r i * Real.sin (b i) = r (i + 1) * Real.sin (g i) := by
  have hp : ∏ i, (Real.sin (b i) / Real.sin (g i)) = 1 := by
    rw [Finset.prod_div_distrib, h, div_self (Finset.prod_pos (fun i _ => hg i)).ne']
  obtain ⟨r,hr,hstep⟩ := lengthCycle _ (fun i => div_pos (hb i) (hg i)) hp
  refine ⟨r,hr,fun i => ?_⟩
  rw [hstep, mul_assoc, div_mul_cancel₀ _ (hg i).ne']


-- L25_angles
lemma argUpper {z : ℂ} (h : 0 < z.im) : 0 < z.arg ∧ z.arg < Real.pi := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have hs : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos h (norm_pos_iff.mpr hz)
  have hn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr h.le
  exact ⟨lt_of_le_of_ne hn (by rintro he; rw [← he, Real.sin_zero] at hs; exact lt_irrefl _ hs),
    Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩

lemma triangleAngles (z : ℂ) (h : 0 < z.im) :
    ∃ a b c : ℝ, a = z.arg ∧ b = Real.pi - (z-1).arg ∧
      c = (z-1).arg - z.arg ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = Real.pi ∧
      Real.sin b = ‖z‖ * Real.sin c ∧
      ‖z-1‖ * Real.sin c = Real.sin a := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have ht : 0 < (z-1).im := by simpa using h
  have hy : z-1 ≠ 0 := by rintro he; rw [he] at ht; simp at ht
  obtain ⟨ha,ha'⟩ := argUpper h
  obtain ⟨hb,hb'⟩ := argUpper ht
  have him : ((z-1)/z).im = z.im / (‖z‖ ^ 2) := by
    rw [Complex.div_im, Complex.normSq_eq_norm_sq]
    simp [sub_div]
    ring
  have hpos : 0 < ((z-1)/z).im := by rw [him]; positivity
  have harg := shiftArg (z-1) z hy hz (by linarith [Real.pi_pos]) (by linarith)
  have hc : 0 < (z-1).arg - z.arg := harg ▸ (argUpper hpos).1
  have hp := norm_pos_iff.mpr hz
  have hp' := norm_pos_iff.mpr hy
  refine ⟨z.arg, Real.pi-(z-1).arg, (z-1).arg-z.arg, rfl,rfl,rfl,ha,by linarith,hc,by ring,?_,?_⟩
  · rw [Real.sin_pi_sub, ← harg, Complex.sin_arg, Complex.sin_arg, him, norm_div]
    simp only [Complex.sub_im,Complex.one_im,sub_zero]
    field_simp
  · rw [← harg, Complex.sin_arg, Complex.sin_arg, him, norm_div]
    field_simp

lemma triangleOrder {a b c r s : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a+b+c = Real.pi) (hr : 0 < r) (_hq : 0 < s)
    (h : r * Real.sin b = s * Real.sin c)
    (hd : r < dist ((s : ℂ) * direction a) r)
    (hd' : s < dist ((s : ℂ) * direction a) r) : b < a ∧ c < a := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hc (by linarith : c < Real.pi)
  have hsin' := Real.sin_pos_of_pos_of_lt_pi ha (by linarith : a < Real.pi)
  rw [dist_eq_norm, triangleVector a b c r s hc (by linarith) hs h,
    norm_mul, directionNorm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hd hd'
  rw [lt_div_iff₀ hsin] at hd hd'
  rw [← h] at hd'
  have hca := lt_of_mul_lt_mul_left hd hr.le
  have hba := lt_of_mul_lt_mul_left hd' hr.le
  constructor
  · by_contra! hn
    rcases hn.eq_or_lt with e|e
    · exact hba.ne (congrArg Real.sin e.symm)
    · exact hba.not_ge (sineComparison b a ha e (by linarith)).le
  · by_contra! hn
    rcases hn.eq_or_lt with e|e
    · exact hca.ne (congrArg Real.sin e.symm)
    · exact hca.not_ge (sineComparison c a ha e (by linarith)).le


-- L26_branches
def Below (G : SimpleGraph V) (u v x : V) : Prop :=
  G.dist v x < G.dist u x

lemma supportDistances (ht : G.IsTree) {u v w : V} (p : G.Walk u v) (hp : p.IsPath)
    (hw : w ∈ p.support) : G.dist u v = G.dist u w + G.dist w v := by
  obtain ⟨q,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp hw
  rw [← walkDist ht _ hp, Walk.length_append, walkDist ht _ hp.of_append_left,
    walkDist ht _ hp.of_append_right]

lemma sideAlternative (ht : G.IsTree) {u v : V} (h : G.Adj u v) (z : V) :
    Below G u v z ∨ Below G v u z := by
  obtain ⟨p,hp,hd⟩ := ht.connected.exists_path_of_dist v z
  by_cases hm : u ∈ p.support
  · have he := supportDistances ht p hp hm
    rw [dist_eq_one_iff_adj.mpr h.symm] at he
    exact Or.inr (by unfold Below; omega)
  · have hh := walkDist ht _ (hp.cons (h := h) hm)
    rw [Walk.length_cons, hd] at hh
    exact Or.inl (by unfold Below; omega)

lemma belowStep {u v x : V} (h : G.Adj u v) (hx : Below G u v x) :
    G.dist u x = G.dist v x + 1 := by
  have d := h.diff_dist_adj (u := x)
  rw [G.dist_comm (u := x) (v := u), G.dist_comm (u := x) (v := v)] at d
  unfold Below at hx
  omega

lemma belowEquiv (ht : G.IsTree) {u v x : V} (h : G.Adj u v) :
    Below G u v x ↔ ¬ Below G v u x := by
  unfold Below
  have hh := sideAlternative ht h x
  unfold Below at hh
  omega

lemma nestedSide (ht : G.IsTree) {u v w x : V} (hu : G.Adj u v) (hv : G.Adj v w)
    (hne : w ≠ u) (hw : Below G v w x) : Below G u v x := by
  rcases sideAlternative ht hu x with hx|hx
  · exact hx
  · exact (hne (uniqueStep ht hv hw hu.symm hx)).elim

lemma differentSides (ht : G.IsTree) {u v w x : V} (hu : G.Adj u v) (hv : G.Adj u w)
    (hne : v ≠ w) (hx : Below G u v x) : Below G w u x := by
  rcases sideAlternative ht hv x with he|he
  · exact (hne (uniqueStep ht hu hx hv he)).elim
  · exact he

lemma rootPartition (ht : G.IsTree) (r x : V) (hx : x ≠ r) :
    ∃! v, G.Adj r v ∧ Below G r v x := by
  obtain ⟨v,hv,hd⟩ := nextStep ht hx.symm
  have he : Below G r v x := by unfold Below; omega
  exact ⟨v, ⟨hv,he⟩, fun _ h => uniqueStep ht h.1 h.2 hv he⟩


-- L27_separation
lemma segmentHalf (a b z w : ℂ) (h₁ : dist a z < dist b z) (h₂ : dist a w < dist b w)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    dist a (z + s • (w-z)) < dist b (z + s • (w-z)) := by
  have h₁' := (projHalf a z (b-a)).mp (by simpa using h₁)
  have h₂' := (projHalf a w (b-a)).mp (by simpa using h₂)
  have h₃ : z + s • (w-z) - a = (1-s) • (z-a) - (-s) • (w-a) := by
    simp only [sub_smul, one_smul, neg_smul, smul_sub]
    abel
  have hc := (projHalf a (z + s • (w-z)) (b-a))
  rw [show a + (b-a) = b by abel, h₃, projLin] at hc
  apply hc.mpr
  by_cases h : s = 0
  · rw [h]
    linarith
  · have hp : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
    linarith [mul_le_mul_of_nonneg_left h₁'.le (sub_nonneg.mpr hs'),
      mul_lt_mul_of_pos_left h₂' hp]

lemma separateEdges (ht : G.IsTree) {p : V → ℂ} (hp : Cut G p)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hne : a ≠ c) (h₁ : Below G b a c) (h₂ : Below G d c a) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      p a + s • (p b - p a) ≠ p c + t • (p d - p c) := by
  obtain ⟨v,hv,hd⟩ := nextStep ht hne
  have hc : Below G a v c := by unfold Below; omega
  have hne' : b ≠ v := by
    rintro rfl
    exact (belowEquiv ht hab).mp hc h₁
  have hbd : Below G v a b := differentSides ht hab hv hne' (by
    unfold Below
    rw [G.dist_self, dist_eq_one_iff_adj.mpr hab]
    decide)
  have hd' : Below G a v d := by
    have hu := ht.connected.dist_triangle (u := v) (v := c) (w := d)
    rw [dist_eq_one_iff_adj.mpr hcd] at hu
    have hq := belowStep hcd.symm h₂
    rw [G.dist_comm (u := d) (v := a), G.dist_comm (u := c) (v := a)] at hq
    unfold Below
    omega
  have ha : Below G v a a := by
    unfold Below
    rw [G.dist_self, dist_eq_one_iff_adj.mpr hv.symm]
    decide
  intro s t hs hs' ht₀ ht' he
  have ha' := segmentHalf (p a) (p v) (p a) (p b) (hp _ _ _ hv ha) (hp _ _ _ hv hbd) s hs hs'
  have hc' := segmentHalf (p v) (p a) (p c) (p d) (hp _ _ _ hv.symm hc)
    (hp _ _ _ hv.symm hd') t ht₀ ht'
  rw [he] at ha'
  exact ha'.not_gt hc'

lemma sideExtend (ht : G.IsTree) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hne : a ≠ c) (h₁ : Below G b a c) (h₂ : Below G d c a) : Below G b a d := by
  obtain ⟨v,hv,hd⟩ := nextStep ht hne
  have hc : Below G a v c := by unfold Below; omega
  have hne' : v ≠ b := by
    rintro rfl
    exact (belowEquiv ht hab).mp hc h₁
  apply differentSides ht hv hab hne'
  have hu := ht.connected.dist_triangle (u := v) (v := c) (w := d)
  rw [dist_eq_one_iff_adj.mpr hcd] at hu
  have hq := belowStep hcd.symm h₂
  rw [G.dist_comm (u := d) (v := a), G.dist_comm (u := c) (v := a)] at hq
  unfold Below
  omega

theorem independentRays [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hne : a ≠ c) (h₁ : Below G b a c) (h₂ : Below G d c a) :
    ∀ s t : ℝ, 0 < s → 0 < t → p a + s • (p b - p a) ≠ p c + t • (p d - p c) := by
  have hcut := (cutCriterion ht p).mp hp
  have h₃ := sideExtend ht hab hcd hne h₁ h₂
  have h₄ := sideExtend ht hcd hab hne.symm h₂ h₁
  intro s t hs ht' he
  have hp' := greedyInj hp
  obtain ⟨hsa,htb⟩ := rayMeeting (p a) (p c) (p b - p a) (p d - p c)
    (sub_ne_zero.mpr (hp'.ne hab.ne.symm)) (sub_ne_zero.mpr (hp'.ne hcd.ne.symm))
    (by simpa using hcut _ _ _ hab h₁) (by simpa using hcut _ _ _ hcd h₂)
    (by simpa using hcut _ _ _ hab h₃) (by simpa using hcut _ _ _ hcd h₄)
    s t hs ht' he
  exact separateEdges ht hcut hab hcd hne h₁ h₂ s t hs.le hsa.le ht'.le htb.le he


-- L28_labels
variable [Fintype V]

lemma childMember (r : V) (f : V → Shape) (v : V) (t : Shape) :
    t ∈ children G r f v ↔ ∃ u, G.Adj v u ∧ G.dist r v < G.dist r u ∧ f u = t := by
  classical
  simp [children, Finset.mem_filter, and_assoc]

lemma childSide {r v u : V} :
    G.dist r v < G.dist r u ↔ Below G u v r := by
  unfold Below
  rw [G.dist_comm (u := r) (v := v), G.dist_comm (u := r) (v := u)]

lemma childBranch {r v u : V}
    (hv : G.dist r v < G.dist r u) : u ≠ r := by
  intro e
  subst u
  simp at hv

lemma allValid (r : V) (f : V → Shape)
    (hf : ∀ v, v ≠ r → ∃ s, (children G r f v).Perm s ∧ Grow s (f v)) :
    ∀ v, v ≠ r → (f v).valid := by
  classical
  let rank := fun v => (Finset.univ.filter fun u => G.dist r v < G.dist r u).card
  intro v
  induction v using (measure rank).wf.induction with
  | h v ih =>
    intro hv
    obtain ⟨s,hp,hg⟩ := hf v hv
    apply growValid hg
    intro t ht
    obtain ⟨u,hu,hd,rfl⟩ := (childMember r f v t).mp (hp.mem_iff.mpr ht)
    apply ih u
    · apply Finset.card_lt_card
      refine ⟨?_, ?_⟩
      · intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.trans (Finset.mem_filter.mp hz).2⟩
      · intro h
        exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
          ⟨Finset.mem_univ u,hd⟩))).2
    · intro e
      subst u
      simp at hd

theorem centerValid (r : V) (f : V → Shape)
    (hf : ∀ v, v ≠ r → ∃ s, (children G r f v).Perm s ∧ Grow s (f v)) :
    ∀ t ∈ children G r f r, t.valid := by
  intro t ht
  obtain ⟨u,hu,hd,rfl⟩ := (childMember r f r t).mp ht
  exact allValid r f hf u hu.ne.symm


-- L29_center
lemma centerPerm {s t : List Shape} (h : s.Perm t) : Center s ↔ Center t := by
  unfold Center
  dsimp only
  rw [h.length_eq, h.count_eq, (h.map weight).sum_eq]
  constructor
  · rintro (h₁|h₂|⟨h₃,h₄|⟨ha,i,j,k,z,hp,hr⟩|h₄⟩)
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₂)
    · exact Or.inr (Or.inr ⟨h₃,Or.inl h₄⟩)
    · exact Or.inr (Or.inr ⟨h₃,Or.inr (Or.inl ⟨ha,i,j,k,z,h.symm.trans hp,hr⟩)⟩)
    · exact Or.inr (Or.inr ⟨h₃,Or.inr (Or.inr h₄)⟩)
  · rintro (h₁|h₂|⟨h₃,h₄|⟨ha,i,j,k,z,hp,hr⟩|h₄⟩)
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₂)
    · exact Or.inr (Or.inr ⟨h₃,Or.inl h₄⟩)
    · exact Or.inr (Or.inr ⟨h₃,Or.inr (Or.inl ⟨ha,i,j,k,z,h.trans hp,hr⟩)⟩)
    · exact Or.inr (Or.inr ⟨h₃,Or.inr (Or.inr h₄)⟩)

lemma arrangedPerm {s t : List Shape} (h : s.Perm t) : Arranged s ↔ Arranged t := by
  constructor
  · rintro ⟨f,b,g,hp,hw⟩
    exact ⟨f,b,g,hp.trans h,hw⟩
  · rintro ⟨f,b,g,hp,hw⟩
    exact ⟨f,b,g,hp.trans h.symm,hw⟩

lemma singleCase (s : List Shape) (hs : s.length = 4)
    (hv : ∀ z ∈ s, z.valid) (ha : ∀ z ∈ s, z ≠ .a) :
    Center (.a :: s) ↔ Arranged (.a :: s) := by
  rw [onePathClass s hs hv ha]
  have hcount : s.count Shape.a = 0 := by
    apply List.count_eq_zero.mpr
    exact fun h => ha _ h rfl
  unfold Center Branches
  simp only [List.length_cons, hs, List.count_cons, beq_self_eq_true, if_true, hcount]
  norm_num
lemma shapeDegrees (x : Shape) (hv : x.valid) (hn : x ≠ .a) :
    0 < degrees x ∧ degrees x ≤ 120 ∧ (degrees x ≤ 60 ∨ 90 < degrees x) := by
  have hp := (nonpathWeight x hv hn).1
  have hp' := (Rat.cast_le (K := ℝ)).mpr hp
  norm_num at hp'
  unfold degrees
  by_cases h : ∃ k, x = .b k
  · obtain ⟨k,rfl⟩ := h
    have h1 := (Rat.cast_lt (K := ℝ)).mpr (bWeight hv).1
    norm_num at h1
    exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  · obtain ⟨h1,h2,_⟩ := lowShape x hv hn (not_exists.mp h)
    have h1' := (Rat.cast_lt (K := ℝ)).mpr h1
    have h2' := (Rat.cast_le (K := ℝ)).mpr h2
    have hp₀ : 0 < (weight x : ℝ) := by exact_mod_cast h1
    norm_num at h2'
    exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩

lemma totalDegrees (s : List Shape) :
    (s.map degrees).sum = ((s.map weight).sum : ℝ) * 15 / 16 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.map_cons, List.sum_cons, ih, Rat.cast_add, degrees]
    ring

lemma degreesFive (f : Fin 5 → Shape) :
    ∑ i, degrees (f i) = (((List.ofFn f).map weight).sum : ℝ) * 15 / 16 := by
  rw [← totalDegrees, Fin.sum_univ_five]
  change _ = degrees (f 0) + (degrees (f 1) + (degrees (f 2) +
    (degrees (f 3) + (degrees (f 4) + 0))))
  ring

lemma noPathCase (f : Fin 5 → Shape) (hv : ∀ i, (f i).valid) (ha : ∀ i, f i ≠ .a)
    (hs : 576 < ((List.ofFn f).map weight).sum) : Arranged (List.ofFn f) := by
  have hb : ∀ i, 0 < degrees (f i) ∧ degrees (f i) ≤ 120 :=
    fun i => ⟨(shapeDegrees _ (hv i) (ha i)).1, (shapeDegrees _ (hv i) (ha i)).2.1⟩
  have hsum : 540 < ∑ i, degrees (f i) := by
    rw [degreesFive]
    have h : (576 : ℝ) < ((List.ofFn f).map weight).sum := by exact_mod_cast hs
    linarith
  obtain ⟨b,g,h⟩ := scaledWheel (degrees ∘ f) (by decide) hb (by norm_num; exact hsum)
  refine ⟨f,b,g,List.Perm.refl _,?_⟩
  exact ⟨h.1,by rw [h.2.1]; norm_num,h.2.2⟩

lemma pathSplit (s : List Shape) (k : ℕ) (h : s.count Shape.a = k+1) :
    ∃ t, s.Perm (.a :: t) ∧ t.count Shape.a = k := by
  have hm : Shape.a ∈ s := List.count_pos_iff.mp (by omega)
  have hp : s.Perm (.a :: s.erase .a) := List.perm_cons_erase hm
  refine ⟨_,hp,?_⟩
  have hc := hp.count_eq Shape.a
  simp only [List.count_cons, beq_self_eq_true, if_true] at hc
  omega

lemma fiveList (s : List Shape) (h : s.length = 5) : ∃ f : Fin 5 → Shape, List.ofFn f = s := by
  exact ⟨_, (List.ofFn_congr h s.get).symm.trans (List.ofFn_get s)⟩

lemma wheelTotal (f : Fin 5 → Shape) (b g : Fin 5 → ℝ) (h : Wheel (degrees ∘ f) b g) :
    576 < ((List.ofFn f).map weight).sum := by
  have hs := degreesFive f
  have ht := h.2.1
  rw [Fin.sum_univ_five] at ht hs
  have h₀ := ((h.1 0).2.2).2.2
  have h₁ := ((h.1 1).2.2).2.2
  have h₂ := ((h.1 2).2.2).2.2
  have h₃ := ((h.1 3).2.2).2.2
  have h₄ := ((h.1 4).2.2).2.2
  change b 0 + g 1 < degrees (f 0) at h₀
  change b 1 + g 2 < degrees (f 1) at h₁
  change b 2 + g 3 < degrees (f 2) at h₂
  change b 3 + g 4 < degrees (f 3) at h₃
  change b 4 + g 0 < degrees (f 4) at h₄
  have hz : (576 : ℝ) < ((List.ofFn f).map weight).sum := by linarith
  exact_mod_cast hz

lemma twoLarge (x y z : Shape)
    (hx : degrees x ≤ 120 ∧ (degrees x ≤ 60 ∨ 90 < degrees x))
    (hy : degrees y ≤ 120 ∧ (degrees y ≤ 60 ∨ 90 < degrees y))
    (hz : degrees z ≤ 120 ∧ (degrees z ≤ 60 ∨ 90 < degrees z))
    (hs : 240 < degrees x + degrees y + degrees z) :
    ∃ u v w, [u,v,w].Perm [x,y,z] ∧ 90 < degrees u ∧ 90 < degrees v := by
  rcases hx.2 with h₁|h₁
  · rcases hy.2 with h₂|h₂
    · linarith [hz.1]
    rcases hz.2 with h₃|h₃
    · linarith [hy.1]
    exact ⟨y,z,x,List.perm_append_comm (l₁ := [y,z]) (l₂ := [x]),h₂,h₃⟩
  rcases hy.2 with h₂|h₂
  · rcases hz.2 with h₃|h₃
    · linarith [hx.1]
    exact ⟨x,z,y,(List.Perm.swap y z []).cons x,h₁,h₃⟩
  exact ⟨x,y,z,List.Perm.refl _,h₁,h₂⟩

lemma twoPositive (x y z : Shape)
    (hx : 0 < degrees x ∧ degrees x ≤ 120 ∧ (degrees x ≤ 60 ∨ 90 < degrees x))
    (hy : 0 < degrees y ∧ degrees y ≤ 120 ∧ (degrees y ≤ 60 ∨ 90 < degrees y))
    (hz : 0 < degrees z ∧ degrees z ≤ 120 ∧ (degrees z ≤ 60 ∨ 90 < degrees z))
    (hs : 240 < degrees x + degrees y + degrees z) :
    Arranged [.a,.a,x,y,z] := by
  obtain ⟨u,v,w,hp,hu,hv⟩ := twoLarge x y z hx.2 hy.2 hz.2 hs
  have hq : ∀ t ∈ [u,v,w], degrees t ≤ 120 := by
    intro t ht
    have he := hp.mem_iff.mp ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact hx.2.1
    · exact hy.2.1
    · exact hz.2.1
  have he := (hp.map degrees).sum_eq
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at he
  obtain ⟨b,g,h⟩ := twoPaths _ _ (degrees w) hu hv (hq u (by simp)) (hq v (by simp)) (by linarith)
  refine ⟨![w,.a,v,u,.a],b,g,?_,?_⟩
  · apply List.Perm.trans _ ((hp.cons Shape.a).cons Shape.a)
    simp only [List.ofFn_succ, List.ofFn_zero]
    apply List.perm_iff_count.mpr
    intro a
    simp [List.count_cons,add_assoc,add_comm,add_left_comm]
  · have h₁ : degrees Shape.a = 180 := by norm_num [degrees,weight]
    have h₂ : degrees ∘ ![w,.a,v,u,.a] = ![degrees w,180,degrees v,degrees u,180] := by
      funext i
      fin_cases i <;> simp [h₁]
    rwa [h₂]

lemma threePositive (x y : Shape) (hx : 0 < degrees x ∧ degrees x ≤ 120)
    (hy : 0 < degrees y ∧ degrees y ≤ 120) (hs : 120 < degrees x + degrees y) :
    Arranged [.a,.a,.a,x,y] := by
  obtain ⟨b,g,h⟩ := threePaths _ _ hx.1 hy.1 hx.2 hy.2 hs
  refine ⟨![.a,x,.a,y,.a],b,g,?_,?_⟩
  · simp only [List.ofFn_succ, List.ofFn_zero]
    apply List.perm_iff_count.mpr
    intro a
    simp [List.count_cons,add_assoc,add_comm,add_left_comm]
  · have h₁ : degrees Shape.a = 180 := by norm_num [degrees,weight]
    have h₂ : degrees ∘ ![.a,x,.a,y,.a] = ![180,degrees x,180,degrees y,180] := by
      funext i
      fin_cases i <;> simp [h₁]
    rwa [h₂]

lemma fourPositive (x : Shape) (hx : 0 < degrees x) :
    Arranged [.a,.a,.a,.a,x] := by
  obtain ⟨b,g,h⟩ := fourPaths _ hx
  refine ⟨![.a,x,.a,.a,.a],b,g,?_,?_⟩
  · simp only [List.ofFn_succ, List.ofFn_zero]
    apply List.perm_iff_count.mpr
    intro a
    simp [List.count_cons,add_assoc,add_comm,add_left_comm]
  · have h₁ : degrees Shape.a = 180 := by norm_num [degrees,weight]
    have h₂ : degrees ∘ ![.a,x,.a,.a,.a] = ![180,degrees x,180,180,180] := by
      funext i
      fin_cases i <;> simp [h₁]
    rwa [h₂]

lemma pathBlock (s : List Shape) (k : ℕ) (hc : s.count Shape.a = k) :
    ∃ t, s.Perm (List.replicate k .a ++ t) ∧ ∀ x ∈ t, x ≠ .a := by
  induction k generalizing s with
  | zero =>
    refine ⟨s,List.Perm.refl _,fun x hx h => ?_⟩
    subst x
    have := List.count_pos_iff.mpr hx
    omega
  | succ k ih =>
    obtain ⟨t,hp,ht⟩ := pathSplit s k hc
    obtain ⟨u,hu,ha⟩ := ih t ht
    exact ⟨u,hp.trans (hu.cons .a),ha⟩

lemma stripTwo (s : List Shape) (hs : s.length = 5) (hc : s.count Shape.a = 2) :
    ∃ x y z, s.Perm [.a,.a,x,y,z] ∧ x ≠ .a ∧ y ≠ .a ∧ z ≠ .a := by
  obtain ⟨t,hp,ha⟩ := pathBlock s 2 hc
  have ht := hp.length_eq
  simp [hs] at ht
  match t with
  | [x,y,z] => exact ⟨x,y,z,hp,ha x (by simp),ha y (by simp),ha z (by simp)⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at ht

lemma stripThree (s : List Shape) (hs : s.length = 5) (hc : s.count Shape.a = 3) :
    ∃ x y, s.Perm [.a,.a,.a,x,y] ∧ x ≠ .a ∧ y ≠ .a := by
  obtain ⟨t,hp,ha⟩ := pathBlock s 3 hc
  have ht := hp.length_eq
  simp [hs] at ht
  match t with
  | [x,y] => exact ⟨x,y,hp,ha x (by simp),ha y (by simp)⟩
  | [] | [_] | _::_::_::_ => simp at ht

lemma stripFour (s : List Shape) (hs : s.length = 5) (hc : 4 ≤ s.count Shape.a) :
    ∃ x, s.Perm [.a,.a,.a,.a,x] := by
  obtain ⟨t,hp,ht⟩ := pathSplit s (s.count Shape.a - 1) (by omega)
  obtain ⟨u,hq,hu⟩ := pathSplit t (t.count Shape.a - 1) (by omega)
  obtain ⟨v,hr,hv⟩ := pathSplit u (u.count Shape.a - 1) (by omega)
  obtain ⟨w,hw,_⟩ := pathSplit v (v.count Shape.a - 1) (by omega)
  have h := hp.trans ((hq.trans ((hr.trans (hw.cons .a)).cons .a)).cons .a)
  have hl := h.length_eq
  simp [hs] at hl
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (by omega : w.length = 1)
  exact ⟨x,h⟩

lemma positiveCenter (s : List Shape) (hs : s.length = 5)
    (hv : ∀ x ∈ s, x.valid) (hc : Center s) : Arranged s := by
  unfold Center at hc
  dsimp only at hc
  rcases hc with h|h|⟨_,h⟩
  · omega
  · omega
  rcases h with ⟨ha,ht⟩|⟨ha,hr⟩|⟨ha,ht⟩|⟨ha,ht⟩|ha
  · obtain ⟨f,rfl⟩ := fiveList s hs
    exact noPathCase f (fun i => hv _ ((List.mem_ofFn' f _).mpr ⟨i,rfl⟩))
      (fun i h => List.count_eq_zero.mp ha ((List.mem_ofFn' f _).mpr ⟨i,h⟩)) ht
  · obtain ⟨t,hp,ht⟩ := pathSplit s 0 ha
    have hl := hp.length_eq
    simp [hs] at hl
    apply (arrangedPerm hp).mpr
    apply (singleCase t (by omega) (fun x hx => hv x (hp.mem_iff.mpr (by simp [hx])))
      (fun x hx h => List.count_eq_zero.mp ht (h ▸ hx))).mp
    exact (centerPerm hp).mp (Or.inr (Or.inr ⟨hs,Or.inr (Or.inl ⟨ha,hr⟩)⟩))
  · obtain ⟨x,y,z,hp,hx,hy,hz⟩ := stripTwo s hs ha
    apply (arrangedPerm hp).mpr
    have h := totalDegrees [.a,.a,x,y,z]
    rw [← (hp.map weight).sum_eq] at h
    have ht' := (Rat.cast_lt (K := ℝ)).mpr ht
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
      show degrees Shape.a = 180 by norm_num [degrees,weight]] at h
    norm_num only [Rat.cast_ofNat] at ht' 
    apply twoPositive _ _ _
      (shapeDegrees x (hv x (hp.mem_iff.mpr (by simp))) hx)
      (shapeDegrees y (hv y (hp.mem_iff.mpr (by simp))) hy)
      (shapeDegrees z (hv z (hp.mem_iff.mpr (by simp))) hz)
    linarith
  · obtain ⟨x,y,hp,hx,hy⟩ := stripThree s hs ha
    apply (arrangedPerm hp).mpr
    have h := totalDegrees [.a,.a,.a,x,y]
    rw [← (hp.map weight).sum_eq] at h
    have ht' := (Rat.cast_lt (K := ℝ)).mpr ht
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
      show degrees Shape.a = 180 by norm_num [degrees,weight]] at h
    norm_num only [Rat.cast_ofNat] at ht' 
    obtain ⟨h₁,h₂,_⟩ := shapeDegrees x (hv x (hp.mem_iff.mpr (by simp))) hx
    obtain ⟨h₃,h₄,_⟩ := shapeDegrees y (hv y (hp.mem_iff.mpr (by simp))) hy
    apply threePositive _ _ ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    linarith
  · obtain ⟨x,hp⟩ := stripFour s hs ha
    apply (arrangedPerm hp).mpr
    apply fourPositive
    by_cases h : x = .a
    · norm_num [h,degrees,weight]
    · exact (shapeDegrees x (hv x (hp.mem_iff.mpr (by simp))) h).1


-- L30_five
def pathPattern (m : Fin 5 → Bool) (k : ℕ) : Prop :=
  ∃ i : Fin 5, let u := m ∘ shiftFive i
    (k = 2 ∧ ((u 0 = false ∧ u 1 = false ∧ u 2 = false) ∨
              (u 0 = false ∧ u 1 = false ∧ u 3 = false))) ∨
    (k = 3 ∧ ((u 0 = false ∧ u 1 = false) ∨ (u 1 = false ∧ u 3 = false)))

lemma pathOrders : ∀ m : Fin 5 → Bool,
    ((List.ofFn m).count true = 2 → pathPattern m 2) ∧
    ((List.ofFn m).count true = 3 → pathPattern m 3) := by
  unfold pathPattern
  decide +kernel

lemma nonpathBound (f : Fin 5 → Shape) (b g : Fin 5 → ℝ)
    (hw : Wheel (degrees ∘ f) b g)
    (k : ℕ) (hk : k = 2 ∨ k = 3) (hc : (List.ofFn f).count Shape.a = k) :
    480 - 120 * (k : ℝ) < ∑ i, (if f i = .a then 0 else degrees (f i)) := by
  let m := fun i => f i == Shape.a
  have hm : (List.ofFn m).count true = k := by
    rw [← hc]
    simp [m, List.ofFn_succ, List.count_cons]
  have hp : pathPattern m k := by
    rcases hk with rfl|rfl
    · exact (pathOrders m).1 hm
    · exact (pathOrders m).2 hm
  obtain ⟨a,ha⟩ := hp
  let x := f ∘ shiftFive a
  let p := b ∘ shiftFive a
  let q := g ∘ shiftFive a
  have h : Wheel (degrees ∘ x) p q := shiftWheel _ _ _ hw a
  have hs : SpokesFive p q :=
    ⟨fun i => ⟨(h.1 i).1,(h.1 i).2.1,(h.1 i).2.2.1,((h.1 i).2.2).2.1⟩,h.2.1⟩
  have hn : ∀ i, (m ∘ shiftFive a) i = false → p i + q (i+1) < degrees (x i) :=
    fun i _ => ((h.1 i).2.2).2.2
  have he : ∀ i, (m ∘ shiftFive a) i = false → x i ≠ .a := by
    intro i hi
    simp [m,x] at hi ⊢
    exact hi
  have hz : ∀ i, 0 ≤ (if x i = .a then 0 else degrees (x i)) := by
    intro i
    split
    · exact le_rfl
    · have h' := ((h.1 i).2.2).2.2
      change p i + q (i+1) < degrees (x i) at h'
      linarith [(h.1 i).1,(h.1 (i+1)).2.1]
  have hc' : ∀ i, (m ∘ shiftFive a) i = false →
      p i + q (i+1) < (if x i = .a then 0 else degrees (x i)) := by
    intro i hi
    rw [if_neg (he i hi)]
    exact hn i hi
  rw [← (Fintype.sum_equiv (shiftFive a) (fun i => if x i = .a then 0 else degrees (x i))
    (fun i => if f i = .a then 0 else degrees (f i)) (fun _ => rfl))]
  rw [Fin.sum_univ_five]
  rcases ha with ⟨rfl,⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₃⟩⟩|⟨rfl,⟨h₀,h₁⟩|⟨h₁,h₃⟩⟩
  · have h₀' := hc' 0 h₀
    rw [show (0:Fin 5)+1 = 1 by decide] at h₀'
    have h₁' := hc' 1 h₁
    rw [show (1:Fin 5)+1 = 2 by decide] at h₁'
    have h₂' := hc' 2 h₂
    rw [show (2:Fin 5)+1 = 3 by decide] at h₂'
    norm_num
    linarith [twoConsecutive p q hs,hz 3,hz 4]
  · have h₀' := hc' 0 h₀
    rw [show (0:Fin 5)+1 = 1 by decide] at h₀'
    have h₁' := hc' 1 h₁
    rw [show (1:Fin 5)+1 = 2 by decide] at h₁'
    have h₃' := hc' 3 h₃
    rw [show (3:Fin 5)+1 = 4 by decide] at h₃'
    norm_num
    linarith [twoSeparated p q hs,hz 2,hz 4]
  · have h₀' := hc' 0 h₀
    rw [show (0:Fin 5)+1 = 1 by decide] at h₀'
    have h₁' := hc' 1 h₁
    rw [show (1:Fin 5)+1 = 2 by decide] at h₁'
    norm_num
    linarith [threeConsecutive p q hs,hz 2,hz 3,hz 4]
  · have h₁' := hc' 1 h₁
    rw [show (1:Fin 5)+1 = 2 by decide] at h₁'
    have h₃' := hc' 3 h₃
    rw [show (3:Fin 5)+1 = 4 by decide] at h₃'
    norm_num
    linarith [threeSeparated p q hs,hz 0,hz 2,hz 4]

lemma nonpathTotal (s : List Shape) :
    (s.map (fun t => if t = .a then 0 else degrees t)).sum =
      ((s.map weight).sum : ℝ) * 15 / 16 - 180 * (s.count Shape.a : ℝ) := by
  induction s with
  | nil => simp
  | cons x s ih =>
    by_cases hx : x = .a
    · subst x
      simp [ih,weight,List.count_cons]
      ring
    · simp only [List.map_cons,List.sum_cons,if_neg hx,ih,Rat.cast_add]
      simp [hx,degrees]
      ring

lemma countThreshold (f : Fin 5 → Shape) (b g : Fin 5 → ℝ)
    (h : Wheel (degrees ∘ f) b g) (k : ℕ) (hk : k = 2 ∨ k = 3)
    (hc : (List.ofFn f).count Shape.a = k) :
    512 + 64 * (k : ℚ) < ((List.ofFn f).map weight).sum := by
  have hs := nonpathBound f b g h k hk hc
  have ht := nonpathTotal (List.ofFn f)
  rw [hc] at ht
  have he : ∑ i, (if f i = .a then 0 else degrees (f i)) =
      ((List.ofFn f).map (fun t => if t = .a then 0 else degrees t)).sum := by
    rw [Fin.sum_univ_five]
    let w := fun x => if x = Shape.a then 0 else degrees x
    change _ = w (f 0) + (w (f 1) + (w (f 2) + (w (f 3) + (w (f 4) + 0))))
    dsimp [w]
    ring
  rw [he,ht] at hs
  have hd : (512:ℝ) + 64 * (k:ℝ) < ((List.ofFn f).map weight).sum := by linarith
  exact_mod_cast hd

theorem fiveCenter (s : List Shape) (hs : s.length = 5) (hv : ∀ x ∈ s, x.valid) :
    Center s ↔ Arranged s := by
  refine ⟨positiveCenter s hs hv,?_⟩
  intro ha
  by_cases h : s.count Shape.a = 1
  · obtain ⟨t,hp,ht⟩ := pathSplit s 0 h
    have hl := hp.length_eq
    simp [hs] at hl
    apply (centerPerm hp).mpr
    apply (singleCase t (by omega) (fun x hx => hv _ (hp.mem_iff.mpr (by simp [hx])))
      (fun x hx he => List.count_eq_zero.mp ht (he ▸ hx))).mpr
    exact (arrangedPerm hp).mp ha
  obtain ⟨f,b,g,hp,hw⟩ := ha
  apply (centerPerm hp).mp
  have hc := hp.count_eq Shape.a
  refine Or.inr (Or.inr ⟨List.length_ofFn, ?_⟩)
  by_cases h₀ : s.count Shape.a = 0
  · exact Or.inl ⟨hc.trans h₀,wheelTotal f b g hw⟩
  refine Or.inr (Or.inr ?_)
  by_cases h₂ : s.count Shape.a = 2
  · refine Or.inl ⟨hc.trans h₂,?_⟩
    have ht := countThreshold f b g hw 2 (Or.inl rfl) (hc.trans h₂)
    rw [show (512:ℚ) + 64 * (2:ℕ) = 640 by norm_num] at ht
    exact ht
  refine Or.inr ?_
  by_cases h₃ : s.count Shape.a = 3
  · refine Or.inl ⟨hc.trans h₃,?_⟩
    have ht := countThreshold f b g hw 3 (Or.inr rfl) (hc.trans h₃)
    rw [show (512:ℚ) + 64 * (3:ℕ) = 704 by norm_num] at ht
    exact ht
  exact Or.inr (by omega)


-- L31_sector
noncomputable def area (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

lemma areaSwap (u v : ℂ) : area u v = -area v u := by
  unfold area
  ring

lemma areaSum (x y z : ℂ) (a b : ℝ) :
    area (a • x + b • y) z = a * area x z + b * area y z := by
  simp [area,Complex.real_smul]
  ring

lemma projSum (x y z : ℂ) (a b : ℝ) :
    proj (a • x + b • y) z = a * proj x z + b * proj y z := by
  simp [proj,Complex.real_smul,Complex.mul_re]
  ring

lemma areaProj (u v x : ℂ) :
    area u v * proj x u = area x v * ‖u‖^2 + area u x * proj u v := by
  rw [← projSelf]
  simp [proj,area,Complex.mul_re]
  ring

lemma spanTwo (x u v : ℂ) (h : area u v ≠ 0) :
    ∃ a b : ℝ, x = a • u + b • v ∧
      a * area u v = area x v ∧ b * area u v = area u x := by
  refine ⟨area x v / area u v,area u x / area u v,?_,
    div_mul_cancel₀ _ h,div_mul_cancel₀ _ h⟩
  apply Complex.ext <;> simp [Complex.real_smul] <;> field_simp <;> unfold area <;> ring

lemma sectorCoeffs (x u v : ℂ) (h : 0 < area u v)
    (ha : 0 ≤ area u x) (hb : 0 ≤ area x v) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • u + b • v := by
  obtain ⟨a,b,he,h₁,h₂⟩ := spanTwo x u v h.ne'
  exact ⟨a,b,nonneg_of_mul_nonneg_left (h₁.symm ▸ hb) h,
    nonneg_of_mul_nonneg_left (h₂.symm ▸ ha) h,he⟩

lemma supportTransfer (v x b c y : ℂ) (h : 0 < area (b-v) (c-v))
    (h₁ : 0 ≤ area (b-v) (x-v)) (h₂ : 0 ≤ area (x-v) (c-v))
    (h₃ : 0 ≤ proj (x-b) (b-v)) (h₄ : 0 ≤ proj (x-c) (c-v))
    (hb : dist v y < dist b y) (hc : dist v y < dist c y) :
    dist v y < dist x y := by
  obtain ⟨a,t,ha,ht,he⟩ := sectorCoeffs _ _ _ h h₁ h₂
  have h₅ : 2 * proj (y-v) (b-v) < ‖b-v‖^2 :=
    (projHalf v y (b-v)).mp (by simpa using hb)
  have h₆ : 2 * proj (y-v) (c-v) < ‖c-v‖^2 :=
    (projHalf v y (c-v)).mp (by simpa using hc)
  have h₇ : ‖b-v‖^2 ≤ proj (x-v) (b-v) := by
    rw [← projSelf,show x-v = x-b+(b-v) by abel,show x-b+(b-v) =
      (1 : ℝ) • (x-b) + (1 : ℝ) • (b-v) by simp,projSum]
    linarith
  have h₈ : ‖c-v‖^2 ≤ proj (x-v) (c-v) := by
    rw [← projSelf,show x-v = x-c+(c-v) by abel,show x-c+(c-v) =
      (1 : ℝ) • (x-c) + (1 : ℝ) • (c-v) by simp,projSum]
    linarith
  have hz : 0 < a ∨ 0 < t := by
    by_contra! hn
    have hi : x-v = 0 := by simp [he,le_antisymm hn.1 ha,le_antisymm hn.2 ht]
    rw [hi] at h₇
    have hp : 0 < ‖b-v‖ := norm_pos_iff.mpr (by
      intro h'
      simp [h',area] at h)
    simp [proj] at h₇
    exact (norm_pos_iff.mp hp) h₇
  have hx : 2 * proj (y-v) (x-v) < ‖x-v‖^2 := by
    rw [← projSelf,projSym (y-v)]
    conv_lhs => rw [he,projSum,projSym (b-v),projSym (c-v)]
    have hq := projSum (b-v) (c-v) (x-v) a t
    rw [← he] at hq
    rw [hq,projSym (b-v) (x-v),projSym (c-v) (x-v)]
    rcases hz with ha'|ht'
    · linarith [mul_lt_mul_of_pos_left (h₅.trans_le h₇) ha',
        mul_le_mul_of_nonneg_left (h₆.le.trans h₈) ht]
    · linarith [mul_le_mul_of_nonneg_left (h₅.le.trans h₇) ha,
        mul_lt_mul_of_pos_left (h₆.trans_le h₈) ht']
  simpa using (projHalf v y (x-v)).mpr hx


-- L32_exterior
lemma projectionParts (x y e : ℂ) :
    proj x y * ‖e‖^2 = proj x e * proj y e + area e x * area e y := by
  rw [← projSelf]
  simp [proj,area,Complex.mul_re]
  ring

lemma blockedRay (e n a b : ℂ) (hn : area e n ≠ 0)
    (he : 0 < proj e n) (ha : proj a n < 0) (hb : proj b n = 0)
    (h : 0 ≤ (area e a - area e b) * area e n) :
    ∃ s t : ℝ, 0 < s ∧ 0 ≤ t ∧ a+s • e = b+t • n := by
  obtain ⟨u,v,hx,_,hy⟩ := spanTwo (a-b) e n hn
  have hv : 0 ≤ v := by
    have hv' : 0 ≤ v * (area e n)^2 := by
      rw [pow_two,← mul_assoc,hy,show area e (a-b) = area e a - area e b by simp [area]; ring]
      exact h
    exact nonneg_of_mul_nonneg_left hv' (sq_pos_of_ne_zero hn)
  have hu : u < 0 := by
    have hi : proj (a-b) n = proj a n - proj b n := by simp [proj,Complex.mul_re]; ring
    rw [hx,projSum,projSelf] at hi
    by_contra! hu
    linarith [mul_nonneg hu he.le,mul_nonneg hv (sq_nonneg ‖n‖)]
  refine ⟨-u,v,neg_pos.mpr hu,hv,?_⟩
  rw [neg_smul,show a = b + (u • e + v • n) by rw [← hx]; abel]
  abel

lemma ordinateControl (e n a b d : ℂ) (hn : area e n ≠ 0)
    (ha : proj a n < 0) (hb : proj b n = 0)
    (ha' : proj a e < 0) (hb' : proj b e < 0)
    (h₁ : ∀ s t : ℝ, 0 < s → 0 ≤ t → a+s • e ≠ b+t • n)
    (hd : 0 < proj a d) (hd' : proj b d < proj a d)
    (h : 0 ≤ area e a * area e n) :
    0 ≤ area e a * area e n ∧ area e a * area e n < area e b * area e n ∧ proj e d < 0 := by
  have he : 0 < proj e n := by
    have hp := projectionParts a n e
    rw [projSym n e] at hp
    by_contra! ht
    have hz : 0 < ‖e‖ := norm_pos_iff.mpr (by
      intro he
      exact hn (by simp [he,area]))
    linarith [mul_nonneg_of_nonpos_of_nonpos ha'.le ht, mul_neg_of_neg_of_pos ha (sq_pos_of_pos hz)]
  have hlt : area e a * area e n < area e b * area e n := by
    by_contra! ht
    obtain ⟨s,t,hs,ht',he'⟩ := blockedRay e n a b hn he ha hb (by linarith)
    exact h₁ s t hs ht' he'
  refine ⟨h,hlt,?_⟩
  obtain ⟨s,t,hx,_,hy⟩ := spanTwo a b e (by
    have hp : area e b ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at hlt
      linarith
    rwa [areaSwap,neg_ne_zero])
  have hs : 0 ≤ s ∧ s < 1 := by
    have hs' : s * (area e b * area e n) = area e a * area e n := by
      have hh : s * area b e = area a e := by
        rw [hx,areaSum,show area e e = 0 by unfold area; ring,mul_zero,add_zero]
      rw [areaSwap e b,areaSwap e a,← mul_assoc,mul_neg,hh]
    exact ⟨nonneg_of_mul_nonneg_left (hs'.symm ▸ h) (h.trans_lt hlt),
      lt_of_mul_lt_mul_right (by rw [hs',one_mul]; exact hlt) (h.trans_lt hlt).le⟩
  have ht : t < 0 := by
    have hp : proj a n = t * proj e n := by rw [hx,projSum,hb, mul_zero,zero_add]
    exact neg_of_mul_neg_left (hp ▸ ha) he.le
  rw [hx,projSum] at hd hd'
  by_contra! hn'
  have hp' := mul_nonpos_of_nonpos_of_nonneg ht.le hn'
  have hp : 0 < proj b d := by
    by_contra! hn''
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hn'']
  linarith [mul_lt_mul_of_pos_right hs.2 hp]

lemma tipOrder (x y z s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s+t)
    (hz : z = s*x+t*y) (h₁ : z ≤ 0 → x < z) (h₂ : 0 ≤ z → z < y) :
    x < z ∧ z < y := by
  rcases le_total z 0 with hn|hn
  · refine ⟨h₁ hn,?_⟩
    by_contra! hy
    linarith [mul_lt_mul_of_pos_left (h₁ hn) hs,mul_le_mul_of_nonneg_left hy ht.le,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst.le) hn]
  · refine ⟨?_,h₂ hn⟩
    by_contra! hx
    linarith [mul_le_mul_of_nonneg_left hx hs.le,mul_lt_mul_of_pos_left (h₂ hn) ht,
      mul_nonneg (sub_nonneg.mpr hst.le) hn]

lemma tipSector (n m b c a : ℂ)
    (hn : 0 < area n m) (hb : proj b n = 0) (hc : proj c m = 0)
    (hb' : proj b m < 0) (hc' : proj c n < 0)
    (ha : proj a n < 0) (ha' : proj a m < 0) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ a = s • b + t • c := by
  have h : area b c ≠ 0 := by
    have he : area b c * area n m = proj b n * proj c m - proj b m * proj c n := by
      simp [area,proj,Complex.mul_re]
      ring
    intro hz
    rw [hz,hb,hc] at he
    linarith [mul_pos_of_neg_of_neg hb' hc']
  obtain ⟨s,t,hx,_,_⟩ := spanTwo a b c h
  rw [hx,projSum,hb] at ha
  rw [hx,projSum,hc] at ha'
  exact ⟨s,t,pos_of_mul_neg_left (by simpa using ha') hb'.le,
    pos_of_mul_neg_left (by simpa using ha) hc'.le,hx⟩

lemma tipOrientation (n m b e : ℂ)
    (hn : 0 < area n m) (hb : proj b n = 0) (hb' : proj b m < 0) (he : proj b e < 0) :
    area e n < 0 := by
  have h : area n e * proj b m = area n m * proj b e + area m e * proj b n := by
    simp [area,proj,Complex.mul_re]
    ring
  rw [hb,mul_zero,add_zero] at h
  rw [areaSwap]
  exact neg_neg_of_pos (pos_of_mul_neg_left (h.symm ▸ mul_neg_of_pos_of_neg hn he) hb'.le)

lemma exteriorCut (n m b c a d e : ℂ)
    (hn : 0 < area n m) (hb : proj b n = 0) (hc : proj c m = 0)
    (hb' : proj b m < 0) (hc' : proj c n < 0)
    (ha : proj a n < 0) (ha' : proj a m < 0)
    (hd : 0 < proj a d) (hd₁ : proj b d < proj a d) (hd₂ : proj c d < proj a d)
    (h₁ : ∀ s t : ℝ, 0 < s → 0 ≤ t → a+s • e ≠ b+t • n)
    (h₂ : ∀ s t : ℝ, 0 < s → 0 ≤ t → a+s • e ≠ c+t • m)
    (h₃ : proj e d < 0 → area e b ≤ area e a → area e a ≤ area e c → False) :
    ¬ (proj b e < 0 ∧ proj c e < 0 ∧ proj a e < 0) := by
  rintro ⟨hb₀,hc₀,ha₀⟩
  have hn' := tipOrientation n m b e hn hb hb' hb₀
  have hm' : 0 < area e m := by
    have hi : area e m * proj c n = area n m * proj c e + area e n * proj c m := by
      simp [area,proj,Complex.mul_re]
      ring
    rw [hc,mul_zero,add_zero] at hi
    exact pos_of_mul_neg_left (hi.symm ▸ mul_neg_of_pos_of_neg hn hc₀) hc'.le
  have hl : area e a ≤ 0 → area e b < area e a ∧ proj e d < 0 := by
    intro ht
    obtain ⟨_,h,h'⟩ := ordinateControl e n a b d hn'.ne ha hb ha₀ hb₀ h₁ hd hd₁
      (mul_nonneg_of_nonpos_of_nonpos ht hn'.le)
    refine ⟨?_,h'⟩
    by_contra! hv
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) hn'.le]
  have hr : 0 ≤ area e a → area e a < area e c ∧ proj e d < 0 := by
    intro ht
    obtain ⟨_,h,h'⟩ := ordinateControl e m a c d hm'.ne' ha' hc ha₀ hc₀ h₂ hd hd₂
      (mul_nonneg ht hm'.le)
    exact ⟨lt_of_mul_lt_mul_right h hm'.le,h'⟩
  obtain ⟨s,t,hs,ht,hx⟩ := tipSector n m b c a hn hb hc hb' hc' ha ha'
  have hst : 1 < s+t := by
    have hi : proj a d = s * proj b d + t * proj c d := by rw [hx,projSum]
    by_contra! hbad
    linarith [mul_lt_mul_of_pos_left hd₁ hs,mul_lt_mul_of_pos_left hd₂ ht,
      mul_nonneg (sub_nonneg.mpr hbad) hd.le]
  have hy : area e a = s * area e b + t * area e c := by
    rw [areaSwap,hx,areaSum,areaSwap b e,areaSwap c e]
    ring
  obtain ⟨h₄,h₅⟩ := tipOrder _ _ _ s t hs ht hst hy (fun h => (hl h).1) (fun h => (hr h).1)
  apply h₃ _ h₄.le h₅.le
  rcases le_total (area e a) 0 with h|h
  · exact (hl h).2
  · exact (hr h).2


-- L33_cross
lemma rayMissVertex [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {a b x : V} (hab : G.Adj a b) (hx : Below G b a x) (hne : x ≠ a)
    (s : ℝ) (hs : 0 < s) : p a+s • (p b-p a) ≠ p x := by
  have hc := (cutCriterion ht p).mp hp
  intro he
  have h₁ := (projHalf (p a) (p x) (p b-p a)).mp (by simpa using hc _ _ _ hab hx)
  rw [← he,add_sub_cancel_left,show s • (p b-p a) = s • (p b-p a) - (0 : ℝ) • 0 by simp,
    projLin,projSelf,zero_mul,sub_zero] at h₁
  have hn : 0 < ‖p b-p a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ((greedyInj hp).ne hab.ne.symm))
  have hs' : s ≤ 1 := by
    by_contra! h
    linarith [mul_lt_mul_of_pos_right h (sq_pos_of_pos hn),sq_pos_of_pos hn]
  obtain ⟨v,hv,hd⟩ := nextStep ht hne.symm
  have h₂ : Below G a v x := by unfold Below; omega
  have hne' : v ≠ b := by
    rintro rfl
    exact (belowEquiv ht hab).mp h₂ hx
  have h₃ : Below G v a a := by
    unfold Below
    rw [G.dist_self,dist_eq_one_iff_adj.mpr hv.symm]
    decide
  have h₄ := differentSides ht hab hv hne'.symm (by
    unfold Below
    rw [G.dist_self,dist_eq_one_iff_adj.mpr hab]
    decide)
  have hi := segmentHalf (p a) (p v) (p a) (p b) (hc _ _ _ hv h₃) (hc _ _ _ hv h₄) s hs.le hs'
  rw [he] at hi
  exact hi.not_gt (hc _ _ _ hv.symm h₂)

lemma rayMissEdge [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {a b x y : V} (hab : G.Adj a b) (hxy : G.Adj x y)
    (hx : Below G b a x) (hy : Below G b a y) (hx' : x ≠ a) (hy' : y ≠ a)
    (s t : ℝ) (hs : 0 < s) (ht₁ : 0 ≤ t) (ht₂ : t ≤ 1) :
    p a+s • (p b-p a) ≠ p x+t • (p y-p x) := by
  by_cases hz : t = 0
  · simpa [hz] using rayMissVertex ht hp hab hx hx' s hs
  by_cases ho : t = 1
  · simpa [ho] using rayMissVertex ht hp hab hy hy' s hs
  rcases sideAlternative ht hxy a with h|h
  · intro he
    apply independentRays ht hp hab hxy.symm hy'.symm hy h s (1-t) hs (sub_pos.mpr (lt_of_le_of_ne ht₂ ho))
    rw [he,sub_smul,one_smul,smul_sub,smul_sub]
    abel
  · exact independentRays ht hp hab hxy hx'.symm hx h s t hs (lt_of_le_of_ne ht₁ (Ne.symm hz))

lemma alignRay (a e z d : ℂ) (hd : proj e d < 0)
    (hz : proj z d < proj a d) (h : area e z = area e a) :
    ∃ s : ℝ, 0 < s ∧ a + s • e = z := by
  have hn : e ≠ 0 := by rintro rfl; simp [proj] at hd
  have hq : 0 < ‖e‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  let s := proj (z-a) e / ‖e‖^2
  have hs : z-a = s • e := by
    have hh : area e (z-a) = 0 := by
      rw [show area e (z-a) = area e z - area e a by simp [area]; ring,h,sub_self]
    apply Complex.ext
    · rw [Complex.smul_re,smul_eq_mul,show s = proj (z-a) e / ‖e‖^2 from rfl,
        div_mul_eq_mul_div,eq_div_iff hq.ne',← projSelf]
      simp [proj,Complex.mul_re]
      simp [area] at hh
      linear_combination -e.im * hh
    · rw [Complex.smul_im,smul_eq_mul,show s = proj (z-a) e / ‖e‖^2 from rfl,
        div_mul_eq_mul_div,eq_div_iff hq.ne',← projSelf]
      simp [proj,Complex.mul_re]
      simp [area] at hh
      linear_combination e.re * hh
  have hi : proj (z-a) d = proj z d - proj a d := by simp [proj,Complex.mul_re]; ring
  rw [hs,show s • e = s • e - (0 : ℝ) • 0 by simp,projLin] at hi
  refine ⟨s, pos_of_mul_neg_left (by linarith) hd.le,?_⟩
  rw [← hs]
  abel

lemma pathCross [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {a b u v : V} (hab : G.Adj a b) (q : G.Walk u v)
    (hside : ∀ x ∈ q.support, Below G b a x ∧ x ≠ a)
    (d : ℂ) (hd : proj (p b-p a) d < 0)
    (h : ∀ x ∈ q.support, proj (p x) d < proj (p a) d)
    (h₁ : area (p b-p a) (p u) ≤ area (p b-p a) (p a))
    (h₂ : area (p b-p a) (p a) ≤ area (p b-p a) (p v)) : False := by
  let e := p b-p a
  induction q with
  | @nil u =>
    obtain ⟨s,hs,he⟩ := alignRay _ _ _ _ hd (h u (by simp)) (le_antisymm h₁ h₂)
    exact rayMissVertex ht hp hab (hside u (by simp)).1 (hside u (by simp)).2 s hs he
  | @cons u w v hu q ih =>
    by_cases hw : area e (p w) ≤ area e (p a)
    · exact ih (fun x hx => hside x (by simp [hx])) (fun x hx => h x (by simp [hx])) hw h₂
    have hx : area e (p u) ≤ area e (p a) := h₁
    have hpos : 0 < area e (p w) - area e (p u) := by linarith
    let t := (area e (p a) - area e (p u)) / (area e (p w) - area e (p u))
    have ht₁ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hpos.le
    have ht₂ : t < 1 := (div_lt_one hpos).mpr (by linarith)
    have he : t * (area e (p w) - area e (p u)) = area e (p a) - area e (p u) :=
      div_mul_cancel₀ _ hpos.ne'
    have hz : area e (p u + t • (p w-p u)) = area e (p a) := by
      simp [area,Complex.real_smul] at he ⊢
      linarith
    have hz' : proj (p u + t • (p w-p u)) d < proj (p a) d := by
      rw [show p u+t • (p w-p u) = (1-t) • p u + t • p w by rw [sub_smul,one_smul,smul_sub]; abel,
        projSum]
      have hq := h u (by simp)
      have hr := h w (by simp [q.start_mem_support])
      linarith [mul_lt_mul_of_pos_left hq (sub_pos.mpr ht₂),mul_le_mul_of_nonneg_left hr.le ht₁]
    obtain ⟨s,hs,he'⟩ := alignRay _ _ _ _ hd hz' hz
    have hx' := hside u (by simp)
    have hy' := hside w (by simp [q.start_mem_support])
    exact rayMissEdge ht hp hab hu hx'.1 hy'.1 hx'.2 hy'.2 s t hs ht₁ ht₂.le he'


-- L34_closed
def InsideBase (b c q x : ℂ) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t < 1 ∧ x = s • b + t • c + (1-s-t) • q

lemma insideProjection (f : ℂ → ℝ) (hf : ∀ x y z : ℂ, ∀ s t : ℝ,
    f (s • x + t • y + (1-s-t) • z) = s*f x + t*f y + (1-s-t)*f z)
    {b c q x : ℂ} (h : InsideBase b c q x) (hq : f q = 0)
    (m : ℝ) (hm : 0 < m) (hb : |f b| ≤ m) (hc : |f c| ≤ m) :
    |f x| < m := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := h
  rw [hf,hq,mul_zero,add_zero]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_pos ht]
  linarith [mul_le_mul_of_nonneg_left hb hs.le,mul_le_mul_of_nonneg_left hc ht.le,
    mul_lt_mul_of_pos_right hst hm]

lemma noDoubleBase (b c q u v r : ℂ)
    (h : area (b-q) (c-q) ≠ 0)
    (hu : InsideBase b c q u) (hv : InsideBase b c q v)
    (hb : InsideBase u v r b) (hc : InsideBase u v r c) : False := by
  let w := if r = q then b-q else r-q
  have hw : w ≠ 0 := by
    unfold w
    split
    · intro hz
      rw [hz] at h
      simp [area] at h
    · exact sub_ne_zero.mpr (by assumption)
  let f := fun x => area w (x-q)
  have hf : ∀ x y z : ℂ, ∀ s t : ℝ,
      f (s • x + t • y + (1-s-t) • z) = s*f x + t*f y + (1-s-t)*f z := by
    intros
    simp [f,area,Complex.real_smul]
    ring
  have hq : f q = 0 := by simp [f,area]
  have hr : f r = 0 := by
    by_cases he : r = q
    · rw [he,hq]
    · simp [f,w,he,area]
      ring
  let m := max |f b| |f c|
  have hm : 0 < m := by
    by_contra! ht
    have h₁ : area w (b-q) = 0 := abs_eq_zero.mp (le_antisymm
      ((le_max_left _ _).trans ht) (abs_nonneg _))
    have h₂ : area w (c-q) = 0 := abs_eq_zero.mp (le_antisymm
      ((le_max_right _ _).trans ht) (abs_nonneg _))
    obtain ⟨s,t,he,hs,ht'⟩ := spanTwo w (b-q) (c-q) h
    rw [h₂] at hs
    rw [areaSwap (b-q) w,h₁,neg_zero] at ht'
    have hs' := (mul_eq_zero.mp hs).resolve_right h
    have ht'' := (mul_eq_zero.mp ht').resolve_right h
    exact hw (by simp [he,hs',ht''])
  have hu' := insideProjection f hf hu hq m hm (le_max_left _ _) (le_max_right _ _)
  have hv' := insideProjection f hf hv hq m hm (le_max_left _ _) (le_max_right _ _)
  have hb' := insideProjection f hf hb hr m hm hu'.le hv'.le
  have hc' := insideProjection f hf hc hr m hm hu'.le hv'.le
  exact (lt_irrefl m) (max_lt hb' hc')

lemma lineMeet (b c n m : ℂ) (h : area n m ≠ 0) :
    ∃ q : ℂ, proj q n = proj b n ∧ proj q m = proj c m := by
  refine ⟨⟨(proj b n * m.im - proj c m * n.im)/area n m,
    (n.re * proj c m - m.re * proj b n)/area n m⟩,?_,?_⟩
  · simp [proj,Complex.mul_re] at *
    field_simp
    unfold area
    ring
  · simp [proj,Complex.mul_re] at *
    field_simp
    unfold area
    ring

lemma projSub (x y z : ℂ) : proj (x-y) z = proj x z - proj y z := by
  simp [proj,Complex.mul_re]
  ring

lemma closedTriangle (b c n m d : ℂ)
    (hn : area n m ≠ 0) (hd : ∃ a t : ℝ, 0 < a ∧ 0 < t ∧ d = a • n + t • m)
    (hb : proj b m < proj c m) (hc : proj c n < proj b n) :
    ∃ q : ℂ, area (b-q) (c-q) ≠ 0 ∧ ∀ x : ℂ,
      proj x n < proj b n → proj x m < proj c m →
      proj b d < proj x d → proj c d < proj x d → InsideBase b c q x := by
  obtain ⟨q,hq,hq'⟩ := lineMeet b c n m hn
  have h₁ : proj (b-q) n = 0 := by rw [projSub,hq,sub_self]
  have h₂ : proj (c-q) m = 0 := by rw [projSub,hq',sub_self]
  have h₃ : proj (b-q) m < 0 := by rw [projSub,hq']; exact sub_neg.mpr hb
  have h₄ : proj (c-q) n < 0 := by rw [projSub,hq]; exact sub_neg.mpr hc
  have h : area (b-q) (c-q) ≠ 0 := by
    intro hz
    have he : area (b-q) (c-q) * area n m =
        proj (b-q) n * proj (c-q) m - proj (b-q) m * proj (c-q) n := by
      simp [area,proj,Complex.mul_re]
      ring
    rw [hz,h₁,h₂] at he
    linarith [mul_pos_of_neg_of_neg h₃ h₄]
  refine ⟨q,h,?_⟩
  intro x hx hx' hp hp'
  obtain ⟨s,t,he,_,_⟩ := spanTwo (x-q) (b-q) (c-q) h
  have hs : 0 < s := by
    have hi : proj (x-q) m < 0 := by rw [projSub,hq']; exact sub_neg.mpr hx'
    rw [he,projSum,h₂,mul_zero,add_zero] at hi
    exact pos_of_mul_neg_left hi h₃.le
  have ht : 0 < t := by
    have hi : proj (x-q) n < 0 := by rw [projSub,hq]; exact sub_neg.mpr hx
    rw [he,projSum,h₁,mul_zero,zero_add] at hi
    exact pos_of_mul_neg_left hi h₄.le
  obtain ⟨a,k,ha,hk,rfl⟩ := hd
  let d := a • n + k • m
  have hb' : proj (b-q) d < 0 := by
    rw [projSym,projSum,projSym n,projSym m,h₁,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg hk h₃
  have hc' : proj (c-q) d < 0 := by
    rw [projSym,projSum,projSym n,projSym m,h₂,mul_zero,add_zero]
    exact mul_neg_of_pos_of_neg ha h₄
  have hpx : proj (b-q) d < proj (x-q) d := by rw [projSub,projSub]; exact sub_lt_sub_right hp _
  have hpx' : proj (c-q) d < proj (x-q) d := by rw [projSub,projSub]; exact sub_lt_sub_right hp' _
  rw [he,projSum] at hpx hpx'
  refine ⟨s,t,hs,ht,?_,?_⟩
  · by_contra! hz
    rcases le_total (proj (b-q) d) (proj (c-q) d) with hl|hl
    · linarith [mul_le_mul_of_nonneg_left hl hs.le,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz) hc'.le]
    · linarith [mul_le_mul_of_nonneg_left hl ht.le,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz) hb'.le]
  · rw [show x = (x-q)+q by abel,he,smul_sub,smul_sub,sub_smul,sub_smul,one_smul]
    abel


-- L35_blocked
def Internal (G : SimpleGraph V) (r v x y : V) : Prop :=
  G.Adj x y ∧ Below G r v x ∧ Below G y x r

def Blocked (G : SimpleGraph V) (p : V → ℂ) (r v : V) : Prop :=
  ∃ a b c d, Internal G r v a b ∧ Internal G r v c d ∧
    0 < area (p b-p a) (p r-p v) ∧ 0 < area (p r-p v) (p d-p c) ∧
    0 ≤ area (p b-p a) (p d-p c)

lemma internalTip (ht : G.IsTree) {r v x y : V} (h : Internal G r v x y) :
    Below G r v y := by
  have h₁ := belowStep h.1.symm h.2.2
  have h₂ := ht.connected.dist_triangle (u := v) (v := x) (w := y)
  rw [dist_eq_one_iff_adj.mpr h.1] at h₂
  rw [G.dist_comm (u := y) (v := r),G.dist_comm (u := x) (v := r)] at h₁
  have hx := h.2.1
  unfold Below at hx ⊢
  omega

lemma sameSide (ht : G.IsTree) {a b x y : V} (hab : G.Adj a b) (hxy : G.Adj x y)
    (hx : Below G b a x) (hne : x ≠ a) : Below G b a y := by
  rcases sideAlternative ht hxy a with h|h
  · have h₁ := belowStep hxy h
    have h₂ := belowStep hab.symm hx
    have h₃ := ht.connected.dist_triangle (u := x) (v := y) (w := b)
    rw [dist_eq_one_iff_adj.mpr hxy] at h₃
    rw [G.dist_comm (u := b) (v := x),G.dist_comm (u := a) (v := x)] at h₂
    unfold Below
    rw [G.dist_comm (u := b) (v := y),G.dist_comm (u := a) (v := y)]
    omega
  · exact sideExtend ht hab hxy hne.symm hx h

lemma walkSide (ht : G.IsTree) {a b x y : V} (hab : G.Adj a b) (p : G.Walk x y)
    (hx : Below G b a x) (hne : ∀ z ∈ p.support, z ≠ a) : Below G b a y := by
  induction p with
  | nil => exact hx
  | @cons x z y h q ih =>
    exact ih (sameSide ht hab h hx (hne x (by simp))) (fun w hw => hne w (by simp [hw]))

lemma sideSupport (ht : G.IsTree) {r v x y : V} (hr : G.Adj r v)
    (hx : Below G r v x) (hy : Below G r v y)
    (q : G.Walk x y) (hq : q.IsPath) (z : V) (hz : z ∈ q.support) :
    Below G r v z := by
  apply (belowEquiv ht hr).mpr
  intro h
  have hpath : r ∈ q.support := by
    obtain ⟨p₁,p₂,rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
    have hne : r ∈ p₁.reverse.support := by
      by_contra he
      have hx' : Below G v r x :=
        walkSide ht hr p₁.reverse h (fun w hw e => he (e ▸ hw))
      exact (belowEquiv ht hr).mp hx hx'
    simp only [Walk.support_reverse,List.mem_reverse] at hne
    exact (Walk.mem_support_append_iff p₁ p₂).mpr (Or.inl hne)
  have hf' := belowStep hr hx
  have hf'' := belowStep hr hy
  have hq' := supportDistances ht q hq hpath
  rw [G.dist_comm (u := x) (v := r)] at hq'
  rw [G.dist_comm (u := v) (v := x)] at hf'
  have hi := ht.connected.dist_triangle (u := x) (v := v) (w := y)
  omega

lemma internalOutside (ht : G.IsTree) {r v x y z : V}
    (hr : G.Adj r v) (h : Internal G r v x y) (hz : Below G v r z) :
    Below G y x z := by
  obtain ⟨q,hq,_⟩ := ht.connected.exists_path_of_dist r z
  apply walkSide ht h.1 q h.2.2
  intro w hw he
  subst w
  have hi := supportDistances ht q hq hw
  have h₁ := ht.connected.dist_triangle (u := v) (v := x) (w := z)
  have h₂ := belowStep hr h.2.1
  have h₃ := belowStep hr.symm hz
  omega

lemma tiltPair {I : Type} [Fintype I] (x : I → ℂ) (b c n m d : ℂ)
    (hn : 0 < area n d) (hm : 0 < area d m) (hd : 0 ≤ area n m)
    (hb : proj b m < proj c m) (hc : proj c n < proj b n)
    (hx : ∀ i, proj (x i) n < proj b n ∧ proj (x i) m < proj c m) :
    ∃ u v : ℂ, 0 < area u v ∧ (∃ a t : ℝ, 0 < a ∧ 0 < t ∧ d = a • u+t • v) ∧
      proj b v < proj c v ∧ proj c u < proj b u ∧
      ∀ i, proj (x i) u < proj b u ∧ proj (x i) v < proj c v := by
  have hn' (y z w : ℂ) (h : proj y w < proj z w) :
      ∀ᶠ t : ℝ in 𝓝 0, proj y (w+t • d) < proj z (w+t • d) := by
    have h₁ : Continuous fun t : ℝ => proj y (w+t • d) := by unfold proj; fun_prop
    have h₂ : Continuous fun t : ℝ => proj z (w+t • d) := by unfold proj; fun_prop
    exact h₁.continuousAt.eventually_lt h₂.continuousAt (by simpa using h)
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, proj (x i) (n+t • d) < proj b (n+t • d) ∧
      proj (x i) (m+t • d) < proj c (m+t • d) := by
    exact Filter.eventually_all.mpr (fun i => (hn' _ _ _ (hx i).1).and (hn' _ _ _ (hx i).2))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := (hp.and (((hn' _ _ _ hb).and
    ((hn' _ _ _ hc).and he)).filter_mono nhdsWithin_le_nhds)).exists
  have h : 0 < area (n+s • d) (m+s • d) := by
    simp [area,Complex.real_smul]
    unfold area at hn hm hd
    linarith [mul_pos hs hn,mul_pos hs hm]
  refine ⟨_,_,h,?_,h₁,h₂,h₃⟩
  obtain ⟨a,t,he',ha,ht⟩ := spanTwo d _ _ h.ne'
  have h₄ : 0 < area d (m+s • d) := by
    simp [area,Complex.real_smul]
    unfold area at hm
    linarith
  have h₅ : 0 < area (n+s • d) d := by
    simp [area,Complex.real_smul]
    unfold area at hn
    linarith
  exact ⟨a,t,pos_of_mul_pos_left (ha.symm ▸ h₄) h.le,pos_of_mul_pos_left (ht.symm ▸ h₅) h.le,he'⟩

noncomputable def midpointOf (x y : ℂ) : ℂ := (1/2:ℝ) • (x+y)

lemma midpointProj (x y z : ℂ) : proj (midpointOf x y) z = (proj x z + proj y z)/2 := by
  simp [midpointOf,proj,Complex.real_smul,Complex.mul_re]
  ring

lemma cutProj (x y z : ℂ) :
    dist x z < dist y z ↔ proj z (y-x) < proj (midpointOf x y) (y-x) := by
  have h := projHalf x z (y-x)
  rw [show x+(y-x) = y by abel,projSub,← projSelf,projSub y x] at h
  rw [h,midpointProj]
  simp [proj,Complex.mul_re]
  constructor <;> intro h <;> linarith

lemma otherSideMid (x y z : ℂ) (h : dist z x < dist z y) :
    proj z (y-x) < proj (midpointOf x y) (y-x) := by
  rw [dist_comm z x,dist_comm z y] at h
  exact (cutProj x y z).mp h

lemma outsideProjection (ht : G.IsTree) {p : V → ℂ} (hp : Cut G p)
    {r v a b x : V} (hr : G.Adj r v) (h : Internal G r v a b)
    (hx : Below G v r x) : proj (p x) (p b-p a) < proj (midpointOf (p a) (p b)) (p b-p a) :=
  (cutProj _ _ _).mp (hp _ _ _ h.1 (internalOutside ht hr h hx))

lemma inwardProjection {p : V → ℂ} (hp : Cut G p)
    {r v x y : V} (hr : G.Adj r v) (hx : Below G r v x) (hy : Below G v r y) :
    proj (p x) (p r-p v) < proj (p y) (p r-p v) := by
  have h₁ := (cutProj _ _ _).mp (hp _ _ _ hr.symm hx)
  have h₂ := (cutProj _ _ _).mp (hp _ _ _ hr hy)
  simp [midpointOf,proj,Complex.real_smul,Complex.mul_re] at h₁ h₂ ⊢
  linarith

lemma midpointInward (ht : G.IsTree) {p : V → ℂ} (hp : Cut G p)
    {r v a b x : V} (hr : G.Adj r v) (h : Internal G r v a b)
    (hx : Below G v r x) :
    proj (midpointOf (p a) (p b)) (p r-p v) < proj (p x) (p r-p v) := by
  rw [midpointProj]
  linarith [inwardProjection hp hr h.2.1 hx,inwardProjection hp hr (internalTip ht h) hx]

lemma pairDisjoint (ht : G.IsTree) {p : V → ℂ} (hp : Cut G p)
    {r v a b c d : V} (hr : G.Adj r v)
    (h₁ : Internal G r v a b) (h₂ : Internal G r v c d)
    (hn : 0 < area (p b-p a) (p r-p v))
    (hm : 0 < area (p r-p v) (p d-p c))
    (h : 0 ≤ area (p b-p a) (p d-p c)) :
    ∀ x, Below G r v x → Below G a b x → Below G c d x → False := by
  have hr' : Below G v r r := by
    unfold Below
    rw [G.dist_self,dist_eq_one_iff_adj.mpr hr.symm]
    decide
  intro x hx hy hx'
  have hq : proj (p r) (p b-p a) < proj (p x) (p b-p a) := by
    have hi := outsideProjection ht hp hr h₁ hr'
    have hi' := (cutProj _ _ _).mp (hp _ _ _ h₁.1.symm hy)
    simp [midpointOf,proj,Complex.real_smul,Complex.mul_re] at hi hi' ⊢
    linarith
  have hq' : proj (p r) (p d-p c) < proj (p x) (p d-p c) := by
    have hi := outsideProjection ht hp hr h₂ hr'
    have hi' := (cutProj _ _ _).mp (hp _ _ _ h₂.1.symm hx')
    simp [midpointOf,proj,Complex.real_smul,Complex.mul_re] at hi hi' ⊢
    linarith
  have h₃ := inwardProjection hp hr hx hr'
  have h₄ : area (p b-p a) (p d-p c) * (proj (p x) (p r-p v) - proj (p r) (p r-p v)) =
      area (p r-p v) (p d-p c) * (proj (p x) (p b-p a) - proj (p r) (p b-p a)) +
      area (p b-p a) (p r-p v) * (proj (p x) (p d-p c) - proj (p r) (p d-p c)) := by
    simp [area,proj,Complex.mul_re]
    ring
  linarith [mul_pos hm (sub_pos.mpr hq),mul_pos hn (sub_pos.mpr hq'),
    mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr h₃.le)]
lemma crossMidpoints (ht : G.IsTree) {p : V → ℂ} (hp : Cut G p)
    {r v a b c d : V} (h₁ : Internal G r v a b) (h₂ : Internal G r v c d)
    (h : ∀ x, Below G r v x → Below G a b x → Below G c d x → False) :
    proj (midpointOf (p c) (p d)) (p b-p a) < proj (midpointOf (p a) (p b)) (p b-p a) := by
  have hx : ∀ x, Below G r v x → Below G c d x → Below G b a x := by
    intro x hx hx'
    exact (belowEquiv ht h₁.1.symm).mpr (fun hy => h x hx hy hx')
  have hd : Below G c d d := by
    unfold Below
    rw [G.dist_self,dist_eq_one_iff_adj.mpr h₂.1]
    decide
  have he : Below G b a d := hx d (internalTip ht h₂) hd
  have he' : d ≠ a := by
    intro hd'
    subst d
    have hne : b ≠ c := by
      intro hb
      subst c
      have ht' := belowStep h₁.1.symm h₁.2.2
      have ht'' := belowStep h₂.1.symm h₂.2.2
      omega
    have hq : Below G a b b := by
      unfold Below
      rw [G.dist_self,dist_eq_one_iff_adj.mpr h₁.1]
      decide
    have hr'' := hx b (internalTip ht h₁) (nestedSide ht h₂.1 h₁.1 hne hq)
    exact (belowEquiv ht h₁.1).mp hq hr''
  have he'' := sameSide ht h₁.1 h₂.1.symm he he'
  rw [midpointProj]
  linarith [(cutProj _ _ _).mp (hp _ _ _ h₁.1 he''),
    (cutProj _ _ _).mp (hp _ _ _ h₁.1 he)]

lemma averageInside {b c q x y : ℂ} (hx : InsideBase b c q x)
    (hy : InsideBase b c q y) : InsideBase b c q (midpointOf x y) := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hx
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hy
  refine ⟨(s+u)/2,(t+v)/2,by linarith,by linarith,by linarith,?_⟩
  unfold midpointOf
  module

lemma blockedTriangle [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Cut G p)
    {r v : V} (hr : G.Adj r v) (h : Blocked G p r v) :
    ∃ b c q : ℂ, area (b-q) (c-q) ≠ 0 ∧
      (∀ x, Below G v r x → InsideBase b c q (p x)) ∧
      (∃ x y, Internal G r v x y ∧ b = midpointOf (p x) (p y)) ∧
      (∃ x y, Internal G r v x y ∧ c = midpointOf (p x) (p y)) := by
  obtain ⟨a,b,c,d,h₁,h₂,hn,hm,h⟩ := h
  have hd := pairDisjoint ht hp hr h₁ h₂ hn hm h
  have hb := crossMidpoints ht hp h₂ h₁ (fun x hx hy hz => hd x hx hz hy)
  have hc := crossMidpoints ht hp h₁ h₂ hd
  classical
  obtain ⟨n,m,hnm,hd',hb',hc',hx⟩ := tiltPair (fun x : {w // Below G v r w} => p x.val)
    _ _ _ _ _ hn hm h hb hc (fun x => ⟨outsideProjection ht hp hr h₁ x.property,
      outsideProjection ht hp hr h₂ x.property⟩)
  obtain ⟨q,hq,hq'⟩ := closedTriangle _ _ n m _ hnm.ne' hd' hb' hc'
  refine ⟨_,_,q,hq,?_,⟨a,b,h₁,rfl⟩,⟨c,d,h₂,rfl⟩⟩
  intro x hy
  exact hq' _ (hx ⟨x,hy⟩).1 (hx ⟨x,hy⟩).2
    (midpointInward ht hp hr h₁ hy) (midpointInward ht hp hr h₂ hy)

theorem noOpposite [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Cut G p)
    {r v : V} (hr : G.Adj r v) : Blocked G p r v → ¬ Blocked G p v r := by
  intro h h'
  obtain ⟨b,c,q,hq,hx,⟨i,j,hi,rfl⟩,⟨k,l,hk,rfl⟩⟩ := blockedTriangle ht hp hr h
  obtain ⟨s,t,z,_,hy,⟨u,w,hu,rfl⟩,⟨a,d,ha,rfl⟩⟩ := blockedTriangle ht hp hr.symm h'
  exact noDoubleBase _ _ q _ _ z hq
    (averageInside (hx u hu.2.1) (hx w (internalTip ht hu)))
    (averageInside (hx a ha.2.1) (hx d (internalTip ht ha)))
    (averageInside (hy i hi.2.1) (hy j (internalTip ht hi)))
    (averageInside (hy k hk.2.1) (hy l (internalTip ht hk)))


-- L36_open
noncomputable def turn (p : V → ℂ) (r v a b : V) : ℝ :=
  ((p b-p a)/(p v-p r)).arg

def IsOpenBranch (G : SimpleGraph V) (p : V → ℂ) (r v : V) : Prop :=
  ∃ l u : ℝ, -Real.pi < l ∧ l ≤ u ∧ u < Real.pi ∧ u-l < Real.pi ∧
    ∀ a b, Internal G r v a b → l ≤ turn p r v a b ∧ turn p r v a b ≤ u

lemma noReverse [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {r v a b : V} (hr : G.Adj r v) (h : Internal G r v a b) :
    turn p r v a b < Real.pi := by
  unfold turn
  apply lt_of_le_of_ne (Complex.arg_le_pi _)
  intro he
  have hi := (Complex.arg_eq_pi_iff.mp he)
  have hq : p v-p r ≠ 0 := sub_ne_zero.mpr ((greedyInj hp).ne hr.ne.symm)
  let k := -((p b-p a)/(p v-p r)).re
  have hk : 0 < k := neg_pos.mpr hi.1
  have he' : p b-p a = k • (p r-p v) := by
    have hz : (p b-p a)/(p v-p r) = (-k : ℝ) := by
      apply Complex.ext <;> simp [k,hi.2]
    rw [div_eq_iff hq] at hz
    rw [hz,Complex.real_smul]
    push_cast
    ring
  have hc := (cutCriterion ht p).mp hp
  have hr' : Below G v r r := by
    unfold Below
    rw [G.dist_self,dist_eq_one_iff_adj.mpr hr.symm]
    decide
  have h₁ := outsideProjection ht hc hr h hr'
  have h₂ := midpointInward ht hc hr h hr'
  rw [he',projSym,projSym (midpointOf _ _),show k • (p r-p v) = k • (p r-p v) - (0 : ℝ) • 0 by simp,
    projLin,projLin,zero_mul,zero_mul,sub_zero,sub_zero,projSym (p r-p v) (p r),
    projSym (p r-p v) (midpointOf _ _)] at h₁
  exact (mul_lt_mul_of_pos_left h₂ hk).not_gt h₁

lemma areaArg (x y : ℂ) : area x y = ‖x‖ * ‖y‖ * Real.sin (y.arg - x.arg) := by
  by_cases hx : x = 0
  · simp [hx,area]
  by_cases hy : y = 0
  · simp [hy,area]
  rw [Real.sin_sub,Complex.sin_arg,Complex.cos_arg hx,Complex.cos_arg hy,Complex.sin_arg]
  field_simp [norm_ne_zero_iff.mpr hx,norm_ne_zero_iff.mpr hy]
  unfold area
  ring

lemma areaDiv (x y z : ℂ) (hz : z ≠ 0) :
    area (x/z) (y/z) = area x y / ‖z‖^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [area,Complex.div_re,Complex.div_im]
  have ht := Complex.normSq_pos.mpr hz
  field_simp [ht.ne']
  rw [Complex.normSq_apply]
  ring

lemma bracketed (x y z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h₁ : (x/z).arg < Real.pi) (h₂ : (y/z).arg < Real.pi)
    (h : Real.pi ≤ (x/z).arg - (y/z).arg) :
    0 < area x (-z) ∧ 0 < area (-z) y ∧ 0 ≤ area x y := by
  have hp := Complex.neg_pi_lt_arg (x/z)
  have hp' := Complex.neg_pi_lt_arg (y/z)
  have hu : 0 < (x/z).arg := by linarith
  have hv : (y/z).arg < 0 := by linarith
  have hn : 0 < ‖z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hs : 0 < ‖x/z‖ := norm_pos_iff.mpr (div_ne_zero hx hz)
  have ht : 0 < ‖y/z‖ := norm_pos_iff.mpr (div_ne_zero hy hz)
  have ha : 0 < area (x/z) (-1) := by
    rw [areaArg,Complex.arg_neg_one,Real.sin_pi_sub]
    exact mul_pos (mul_pos hs (by norm_num)) (Real.sin_pos_of_pos_of_lt_pi hu h₁)
  have hb : 0 < area (-1) (y/z) := by
    rw [areaArg,Complex.arg_neg_one,Real.sin_sub_pi]
    exact mul_pos (mul_pos (by norm_num) ht)
      (neg_pos.mpr (Real.sin_neg_of_neg_of_neg_pi_lt hv hp'))
  have hc : 0 ≤ area (x/z) (y/z) := by
    rw [areaArg,← neg_sub (x/z).arg (y/z).arg,Real.sin_neg]
    apply mul_nonneg (mul_pos hs ht).le
    apply neg_nonneg.mpr
    have h' : (x/z).arg-(y/z).arg < 2*Real.pi := by linarith
    rw [← sub_add_cancel ((x/z).arg-(y/z).arg) Real.pi,Real.sin_add_pi]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩)
  rw [← neg_div_self hz,areaDiv _ _ _ hz] at ha hb
  rw [areaDiv _ _ _ hz] at hc
  exact ⟨(div_pos_iff_of_pos_right hn).mp ha,(div_pos_iff_of_pos_right hn).mp hb,
    by rwa [le_div_iff₀ hn,zero_mul] at hc⟩

theorem opened [Fintype V] (ht : G.IsTree) (hp : Greedy G p)
    {r v : V} (hr : G.Adj r v) (h : ¬ Blocked G p r v) :
    IsOpenBranch G p r v := by
  classical
  let T := Finset.univ.filter fun i : V × V => Internal G r v i.1 i.2
  let f := fun i : V × V => turn p r v i.1 i.2
  by_cases hT : T.Nonempty
  · obtain ⟨i,hi,h₁⟩ := Finset.exists_min_image T f hT
    obtain ⟨j,hj,h₂⟩ := Finset.exists_max_image T f hT
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    refine ⟨f i,f j,Complex.neg_pi_lt_arg _,h₁ _ hj,noReverse ht hp hr hj',?_,?_⟩
    · by_contra! he
      obtain ⟨h₃,h₄,h₅⟩ := bracketed (p j.2-p j.1) (p i.2-p i.1) (p v-p r)
        (sub_ne_zero.mpr ((greedyInj hp).ne hj'.1.ne.symm))
        (sub_ne_zero.mpr ((greedyInj hp).ne hi'.1.ne.symm))
        (sub_ne_zero.mpr ((greedyInj hp).ne hr.ne.symm))
        (noReverse ht hp hr hj') (noReverse ht hp hr hi') he
      rw [neg_sub] at h₃ h₄
      exact h ⟨_,_,_,_,hj',hi',h₃,h₄,h₅⟩
    · intro a b hab
      have hw : (a,b) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩
      exact ⟨h₁ _ hw,h₂ _ hw⟩
  · refine ⟨0,0,by linarith [Real.pi_pos],le_rfl,Real.pi_pos,
      by linarith [Real.pi_pos],?_⟩
    intro a b hab
    exact (hT ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩⟩).elim

theorem openRoot [Fintype V] (ht : G.IsTree) (hp : Greedy G p) :
    ∃ r, ∀ v, G.Adj r v → IsOpenBranch G p r v := by
  classical
  let T := Finset.univ.filter fun i : V × V => G.Adj i.1 i.2 ∧ Blocked G p i.1 i.2
  let S := fun i : V × V => Finset.univ.filter (Below G i.1 i.2)
  by_cases hT : T.Nonempty
  · obtain ⟨i,hi,h⟩ := Finset.exists_min_image T (fun i => (S i).card) hT
    obtain ⟨hr,hb⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨i.2,fun v hv => opened ht hp hv ?_⟩
    intro he
    by_cases hne : v = i.1
    · subst v
      exact noOpposite ht ((cutCriterion ht p).mp hp) hr hb he
    have hl : (i.2,v) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,he⟩
    apply (h _ hl).not_gt
    apply Finset.card_lt_card
    refine ⟨?_,?_⟩
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        nestedSide ht hr hv hne (Finset.mem_filter.mp hz).2⟩
    · intro hz
      have hw : i.2 ∈ S i := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        unfold Below
        rw [G.dist_self,dist_eq_one_iff_adj.mpr hr]
        decide
      have hx := (Finset.mem_filter.mp (hz hw)).2
      unfold Below at hx
      simp at hx
  · obtain ⟨r⟩ := ht.connected.nonempty
    refine ⟨r,fun v hv => opened ht hp hv (fun he => hT ?_)⟩
    exact ⟨(r,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,he⟩⟩


-- L37_spans
structure FanSlot where
  angle : ℝ
  lo : ℝ
  hi : ℝ
  span : ℝ

def FanWithin (t : ℝ) (a : FanSlot) : Prop :=
  0 ≤ a.angle ∧ a.angle ≤ t ∧ 0 ≤ a.span ∧
    (0 < a.span → 0 ≤ a.lo ∧ a.hi ≤ t ∧ a.span < a.hi-a.lo)

def FanPair (x y : FanSlot) (b g : ℝ) : Prop :=
  0 < b ∧ 0 < g ∧ b < y.angle-x.angle ∧ g < y.angle-x.angle ∧
  y.angle-x.angle + b+g = 180 ∧
  (0 < x.span → x.hi < x.angle+90-b) ∧
  (0 < y.span → y.lo > y.angle-90+g)

lemma fanGap (x y : FanSlot) (b g : ℝ) (h : FanPair x y b g) :
    60 < y.angle-x.angle ∧ x.angle < y.angle := by
  obtain ⟨_,_,h₁,h₂,h₃,_⟩ := h
  exact ⟨by linarith,by linarith⟩

lemma fanLimit (t : ℝ) (x : FanSlot) (h : FanWithin t x) (hp : 0 < x.span) :
    x.span < t := by
  obtain ⟨h₁,h₂,h₃⟩ := h.2.2.2 hp
  linarith

lemma fanTwo (t : ℝ) (x y : FanSlot) (b g : ℝ)
    (hx : FanWithin t x) (hy : FanWithin t y) (h : FanPair x y b g) :
    60 < t ∧ (0 < x.span → 45+x.span/2 < t) ∧
      (0 < y.span → 45+y.span/2 < t) ∧
      (0 < x.span → 0 < y.span → x.span+y.span < t) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  obtain ⟨ha,ha',_,ha''⟩ := hx
  obtain ⟨hc,hc',_,hc''⟩ := hy
  refine ⟨by linarith,?_,?_,?_⟩
  · intro hp
    obtain ⟨h₈,h₉,h₁₀⟩ := ha'' hp
    linarith [h₆ hp]
  · intro hp
    obtain ⟨h₈,h₉,h₁₀⟩ := hc'' hp
    linarith [h₇ hp]
  · intro hp hq
    obtain ⟨h₈,h₉,h₁₀⟩ := ha'' hp
    obtain ⟨h₁₁,h₁₂,h₁₃⟩ := hc'' hq
    linarith [h₆ hp,h₇ hq]

lemma fanMiddle (t : ℝ) (x y z : FanSlot) (b g c d : ℝ)
    (hx : FanWithin t x) (hy : FanWithin t y) (hz : FanWithin t z)
    (h : FanPair x y b g) (h' : FanPair y z c d) (hp : 0 < y.span) :
    90+y.span/2 < t := by
  obtain ⟨_,_,h₁,h₂,h₃,_,h₄⟩ := h
  obtain ⟨_,_,h₅,h₆,h₇,h₈,_⟩ := h'
  linarith [hx.1,hz.2.1,(hy.2.2.2 hp).2.2,h₄ hp,h₈ hp]

lemma fanEnd (t : ℝ) (x y z : FanSlot) (b g c d : ℝ)
    (hx : FanWithin t x) (hy : FanWithin t y) (hz : FanWithin t z)
    (h : FanPair x y b g) (h' : FanPair y z c d) :
    (0 < x.span → 90+x.span/2 < t) ∧ (0 < z.span → 90+z.span/2 < t) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  obtain ⟨h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩ := h'
  constructor
  · intro hp
    obtain ⟨hi,hi',hi''⟩ := hx.2.2.2 hp
    linarith [hx.1,hz.2.1,h₆ hp]
  · intro hp
    obtain ⟨hi,hi',hi''⟩ := hz.2.2.2 hp
    linarith [hx.1,hz.2.1,h₁₄ hp]

lemma fanFork (t : ℝ) (x y z : FanSlot) (b g c d : ℝ)
    (hx : FanWithin t x) (hy : FanWithin t y) (hz : FanWithin t z)
    (h : FanPair x y b g) (h' : FanPair y z c d) (hp : 0 < y.span) (hq : 0 < z.span) :
    67.5+y.span/2+3*z.span/4 < t := by
  obtain ⟨_,_,h₁,h₂,h₃,_,h₄⟩ := h
  obtain ⟨_,_,h₅,h₆,h₇,h₈,h₉⟩ := h'
  obtain ⟨hi,hi',hi''⟩ := hy.2.2.2 hp
  obtain ⟨hj,hj',hj''⟩ := hz.2.2.2 hq
  linarith [hx.1,hz.2.1,h₄ hp,h₈ hp,h₉ hq]

lemma fanForkRev (t : ℝ) (x y z : FanSlot) (b g c d : ℝ)
    (hx : FanWithin t x) (hy : FanWithin t y) (hz : FanWithin t z)
    (h : FanPair x y b g) (h' : FanPair y z c d) (hp : 0 < x.span) (hq : 0 < y.span) :
    67.5+y.span/2+3*x.span/4 < t := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨_,_,h₆,h₇,h₈,h₉,_⟩ := h'
  obtain ⟨hi,hi',hi''⟩ := hy.2.2.2 hq
  obtain ⟨hj,hj',hj''⟩ := hx.2.2.2 hp
  linarith [hx.1,hz.2.1,h₄ hp,h₅ hq,h₉ hq]

lemma fanThree (t : ℝ) (x y z : FanSlot) (b g c d : ℝ)
    (hx : FanWithin t x) (hy : FanWithin t y) (hz : FanWithin t z)
    (h : FanPair x y b g) (h' : FanPair y z c d) :
    120 < t ∧ (0 < x.span → 0 < y.span → 0 < z.span → x.span+y.span+z.span < t) := by
  refine ⟨by linarith [hx.1,hz.2.1,(fanGap x y b g h).1,(fanGap y z c d h').1],?_⟩
  intro hp hq hr
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := h
  obtain ⟨_,_,_,_,h₄,h₅,h₆⟩ := h'
  obtain ⟨h₇,_,h₈⟩ := hx.2.2.2 hp
  obtain ⟨_,_,h₉⟩ := hy.2.2.2 hq
  obtain ⟨_,h₁₀,h₁₁⟩ := hz.2.2.2 hr
  linarith [h₂ hp,h₃ hq,h₅ hq,h₆ hr]


-- L38_fit
def Ready (t : ℝ) (x : FanSlot) : Prop :=
  0 ≤ x.lo ∧ x.lo ≤ x.angle ∧ x.angle ≤ x.hi ∧ x.hi ≤ t ∧
  x.angle-90 < x.lo ∧ x.hi < x.angle+90 ∧
  (x.span = 0 ∨ x.span < x.hi-x.lo)

def Fit (x y : FanSlot) (b g : ℝ) : Prop :=
  0 < b ∧ 0 < g ∧ b < y.angle-x.angle ∧ g < y.angle-x.angle ∧
    y.angle-x.angle+b+g=180 ∧ x.hi < x.angle+90-b ∧ y.angle-90+g < y.lo

def FitTwo (t s u : ℝ) : Prop :=
  ∃ (x y : FanSlot) (b g : ℝ), x.span = s ∧ y.span = u ∧ Ready t x ∧ Ready t y ∧ Fit x y b g

def FitThree (t s u v : ℝ) : Prop :=
  ∃ (x y z : FanSlot) (b g c d : ℝ), x.span = s ∧ y.span = u ∧ z.span = v ∧
    Ready t x ∧ Ready t y ∧ Ready t z ∧ Fit x y b g ∧ Fit y z c d

lemma smallStep (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ e : ℝ, 0 < e ∧ 10*e < a ∧ 10*e < b ∧ 10*e < c := by
  let d := min a (min b c)
  have hd : 0 < d := lt_min ha (lt_min hb hc)
  have h₁ : d ≤ a := min_le_left _ _
  have h₂ : d ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : d ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨d/20,by linarith,by linarith,by linarith,by linarith⟩

lemma fitB (t s : ℝ) (hs : 60 ≤ s) (hs' : s < 90) (ht : 45+s/2 < t) :
    FitTwo t 0 s := by
  obtain ⟨e,he,h₁,h₂,h₃⟩ := smallStep (90-s) (t-45-s/2) 1 (by linarith) (by linarith) (by norm_num)
  let a := 45+s/2+e
  refine ⟨⟨0,0,0,0⟩,⟨a,a-s-e/2,a,s⟩,a-e,180-2*a+e,rfl,rfl,?_,?_,?_⟩
  all_goals dsimp [Ready,Fit,a]
  all_goals repeat' apply And.intro
  all_goals first | exact Or.inl rfl | exact Or.inr (by linarith) | linarith

lemma fitKeep (t s : ℝ) (hs : 120 ≤ s) (hs' : s < 180) (ht : s < t) :
    FitTwo t 0 s := by
  obtain ⟨e,he,h₁,h₂,h₃⟩ := smallStep (180-s) (t-s) 1 (by linarith) (by linarith) (by norm_num)
  refine ⟨⟨0,0,0,0⟩,⟨90,2*e,s+3*e,s⟩,90-e,e,rfl,rfl,?_,?_,?_⟩
  all_goals dsimp [Ready,Fit]
  all_goals repeat' apply And.intro
  all_goals first | exact Or.inl rfl | exact Or.inr (by linarith) | linarith

lemma fitMiddle (t s : ℝ) (hs : 60 ≤ s) (hs' : s < 180) (ht : 90+s/2 < t) :
    FitThree t 0 s 0 := by
  obtain ⟨e,he,h₁,h₂,h₃⟩ := smallStep (180-s) (t-90-s/2) 1 (by linarith) (by linarith) (by norm_num)
  let a := 45+s/4+e
  refine ⟨⟨0,0,0,0⟩,⟨a,a-s/2-e/2,a+s/2+e/2,s⟩,⟨2*a,2*a,2*a,0⟩,
    a-e,180-2*a+e,180-2*a+e,a-e,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  all_goals dsimp [Ready,Fit,a]
  all_goals repeat' apply And.intro
  all_goals first | exact Or.inl rfl | exact Or.inr (by linarith) | linarith

lemma fitD (t s u : ℝ) (hs : 60 ≤ s) (hs' : s < 90)
    (hu : 60 ≤ u) (hu' : u < 90) (ht : s+u < t) : FitTwo t s u := by
  obtain ⟨e,he,h₁,h₂,h₃⟩ := smallStep (90-s) (90-u) (t-s-u)
    (by linarith) (by linarith) (by linarith)
  let a := s+u+2*e
  refine ⟨⟨0,0,s+e/2,s⟩,⟨a,a-u-e/2,a,u⟩,90-s-e,90-u-e,rfl,rfl,?_,?_,?_⟩
  all_goals dsimp [Ready,Fit,a]
  all_goals repeat' apply And.intro
  all_goals first | exact Or.inl rfl | exact Or.inr (by linarith) | linarith

lemma fitE (t s u : ℝ) (hs : 60 ≤ s) (hs' : s < 90)
    (hu : 60 ≤ u) (hu' : u < 90) (ht : 67.5+s/2+3*u/4 < t) : FitThree t 0 s u := by
  obtain ⟨e,he,h₁,h₂,h₃⟩ := smallStep (90-s) (90-u) (t-67.5-s/2-3*u/4)
    (by linarith) (by linarith) (by linarith)
  let b := 45+u/2+e
  let a := s/2+b/2+2*e
  refine ⟨⟨0,0,0,0⟩,⟨a,a+90-b-s-e/2,a+90-b+e/2,s⟩,⟨a+b,a+b-u-e/2,a+b,u⟩,
    a-e,180-2*a+e,b-e,180-2*b+e,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  all_goals dsimp [Ready,Fit,a,b]
  all_goals repeat' apply And.intro
  all_goals first | exact Or.inl rfl | exact Or.inr (by linarith) | linarith

lemma fitAA (t : ℝ) (ht : 60 < t) : FitTwo t 0 0 := by
  obtain ⟨e,he,h₁,h₂,h₃⟩ := smallStep (t-60) 1 1 (by linarith) (by norm_num) (by norm_num)
  refine ⟨⟨0,0,0,0⟩,⟨60+e,60+e,60+e,0⟩,60-e/2,60-e/2,rfl,rfl,?_,?_,?_⟩
  all_goals dsimp [Ready,Fit]
  all_goals repeat' apply And.intro
  all_goals first | exact Or.inl rfl | linarith

lemma fitAAA (t : ℝ) (ht : 120 < t) : FitThree t 0 0 0 := by
  obtain ⟨e,he,h₁,h₂,h₃⟩ := smallStep (t-120) 1 1 (by linarith) (by norm_num) (by norm_num)
  refine ⟨⟨0,0,0,0⟩,⟨60+e,60+e,60+e,0⟩,⟨120+2*e,120+2*e,120+2*e,0⟩,
    60-e/2,60-e/2,60-e/2,60-e/2,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  all_goals dsimp [Ready,Fit]
  all_goals repeat' apply And.intro
  all_goals first | exact Or.inl rfl | linarith


-- L39_widths
noncomputable def required (x : Shape) : ℝ := 180 - degrees x

def WidthOK (x : Shape) (t : ℝ) : Prop := 0 ≤ t ∧ (x = .a ∨ required x < t)

def LocalClass (s : List Shape) (t : ℝ) : Prop :=
  ∃ z l, s.Perm l ∧ Grow l z ∧ WidthOK z t

lemma requiredA : required .a = 0 := by norm_num [required,degrees,weight]

lemma requiredB {k : ℕ} (h : 0 < k) : 60 ≤ required (.b k) ∧ required (.b k) < 90 := by
  have h₁ : (96:ℝ) < weight (.b k) := by exact_mod_cast (bWeight h).1
  have h₂ : (weight (.b k):ℝ) ≤ 128 := by exact_mod_cast (bWeight h).2
  unfold required degrees
  constructor <;> linarith

lemma requiredLow (x : Shape) (hv : x.valid) (ha : x ≠ .a) (hb : ∀ k, x ≠ .b k) :
    120 ≤ required x ∧ required x < 180 := by
  have h₁ : (0:ℝ) < weight x := by exact_mod_cast (lowShape x hv ha hb).1
  have h₂ : (weight x:ℝ) ≤ 64 := by exact_mod_cast (lowShape x hv ha hb).2.1
  unfold required degrees
  constructor <;> linarith

lemma labelWidth (x : Shape) (hv : x.valid) :
    required x = 0 ∨ 60 ≤ required x ∧ required x < 180 := by
  by_cases ha : x = .a
  · exact Or.inl (ha ▸ requiredA)
  by_cases hb : ∃ k, x = .b k
  · obtain ⟨k,rfl⟩ := hb
    exact Or.inr ⟨(requiredB hv).1,(requiredB hv).2.trans (by norm_num)⟩
  obtain ⟨h₁,h₂⟩ := requiredLow x hv ha (not_exists.mp hb)
  exact Or.inr ⟨by linarith,h₂⟩

lemma positiveWidth (x : Shape) (hv : x.valid) (ha : x ≠ .a) : 0 < required x := by
  by_cases hb : ∃ k, x = .b k
  · obtain ⟨k,rfl⟩ := hb
    exact lt_of_lt_of_le (by norm_num) (requiredB hv).1
  exact lt_of_lt_of_le (by norm_num) (requiredLow x hv ha (not_exists.mp hb)).1

lemma requiredBNext (k : ℕ) : required (.b (k+1)) = 45+required (.b k)/2 := by
  simp [required,degrees,weight,pow_succ]
  ring

lemma requiredCInit (k : ℕ) (h : 0 < k) : required (.c k 1) = 90+required (.b k)/2 := by
  simp [required,degrees,weight,h.ne']
  ring

lemma requiredCNext (k n : ℕ) : required (.c k (n+1)) = 90+required (.c k n)/2 := by
  simp [required,degrees,weight,pow_succ]
  ring

lemma requiredD (k l : ℕ) : required (.d k l 0) = required (.b k) + required (.b l) := by
  simp [required,degrees,weight]
  ring

lemma requiredDNext (k l n : ℕ) :
    required (.d k l (n+1)) = 90+required (.d k l n)/2 := by
  simp [required,degrees,weight,pow_succ]
  ring

lemma requiredE (k l : ℕ) :
    required (.e k l 0) = 67.5 + required (.b l)/2 + 3*required (.b k)/4 := by
  simp [required,degrees,weight]
  ring

lemma requiredENext (k l n : ℕ) :
    required (.e k l (n+1)) = 90+required (.e k l n)/2 := by
  simp [required,degrees,weight,pow_succ]
  ring

lemma extendPair (s : Shape) (hv : s.valid) (t : ℝ) (ht : 0 ≤ t)
    (h₁ : 60 < t) (h₂ : 0 < required s → 45+required s/2 < t ∧ required s < t) :
    LocalClass [.a,s] t := by
  cases s with
  | a =>
    exact ⟨_,_,List.Perm.refl _,Grow.fork,ht,Or.inr (by norm_num [required,degrees,weight]; exact h₁)⟩
  | b k =>
    refine ⟨_,_,List.Perm.refl _,Grow.longB k,ht,Or.inr ?_⟩
    rw [requiredBNext]
    exact (h₂ (positiveWidth _ hv (by simp))).1
  | c k n =>
    exact ⟨_,_,List.Perm.refl _,Grow.keepC k n,ht,Or.inr (h₂ (positiveWidth _ hv (by simp))).2⟩
  | d k l n =>
    exact ⟨_,_,List.Perm.refl _,Grow.keepD k l n,ht,Or.inr (h₂ (positiveWidth _ hv (by simp))).2⟩
  | e k l n =>
    exact ⟨_,_,List.Perm.refl _,Grow.keepE k l n,ht,Or.inr (h₂ (positiveWidth _ hv (by simp))).2⟩

lemma extendTriple (s : Shape) (hv : s.valid) (t : ℝ) (ht : 0 ≤ t)
    (h₁ : 120 < t) (h₂ : 0 < required s → 90+required s/2 < t) :
    LocalClass [.a,.a,s] t := by
  cases s with
  | a =>
    exact ⟨_,_,List.Perm.refl _,Grow.triple,ht,Or.inr (by norm_num [required,degrees,weight]; exact h₁)⟩
  | b k =>
    refine ⟨_,_,List.Perm.refl _,Grow.startC k,ht,Or.inr ?_⟩
    rw [requiredCInit k hv]
    exact h₂ (positiveWidth _ hv (by simp))
  | c k n =>
    refine ⟨_,_,List.Perm.refl _,Grow.longC k n,ht,Or.inr ?_⟩
    rw [requiredCNext]
    exact h₂ (positiveWidth _ hv (by simp))
  | d k l n =>
    refine ⟨_,_,List.Perm.refl _,Grow.longD k l n,ht,Or.inr ?_⟩
    rw [requiredDNext]
    exact h₂ (positiveWidth _ hv (by simp))
  | e k l n =>
    refine ⟨_,_,List.Perm.refl _,Grow.longE k l n,ht,Or.inr ?_⟩
    rw [requiredENext]
    exact h₂ (positiveWidth _ hv (by simp))


-- L40_joins
lemma permClass {s l : List Shape} (h : s.Perm l) {t : ℝ} (ht : LocalClass l t) :
    LocalClass s t := by
  obtain ⟨z,u,hp,hg,hw⟩ := ht
  exact ⟨z,u,h.trans hp,hg,hw⟩

lemma twoHigh (t : ℝ) (ht : t < 180) (a b : Shape) (ha : a.valid) (hb : b.valid)
    (ha' : a ≠ .a) (hb' : b ≠ .a) (h : required a+required b < t) :
    ∃ k l, a = .b k ∧ b = .b l := by
  have hp : ∀ x, x.valid → x ≠ .a → 60 ≤ required x := by
    intro x hv hn
    rcases labelWidth x hv with he|he
    · exact ((positiveWidth x hv hn).ne' he).elim
    · exact he.1
  have h₁ : ∃ k, a = .b k := by
    by_contra hi
    linarith [(requiredLow a ha ha' (not_exists.mp hi)).1,hp b hb hb']
  have h₂ : ∃ k, b = .b k := by
    by_contra hi
    linarith [(requiredLow b hb hb' (not_exists.mp hi)).1,hp a ha ha']
  exact ⟨_,_,h₁.choose_spec,h₂.choose_spec⟩

lemma joinTwo (t : ℝ) (ht : t < 180) (a b : Shape) (ha : a.valid) (hb : b.valid)
    (x y : FanSlot) (p q : ℝ) (hx : x.span = required a) (hy : y.span = required b)
    (hx' : FanWithin t x) (hy' : FanWithin t y) (h : FanPair x y p q) :
    LocalClass [a,b] t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fanTwo t x y p q hx' hy' h
  have ht' : 0 ≤ t := by linarith
  by_cases h₅ : a = .a
  · subst a
    apply extendPair b hb t ht' h₁
    rw [← hy]
    exact fun hz => ⟨h₃ hz,fanLimit t y hy' hz⟩
  by_cases h₆ : b = .a
  · subst b
    apply permClass (List.Perm.swap .a a [])
    apply extendPair a ha t ht' h₁
    rw [← hx]
    exact fun hz => ⟨h₂ hz,fanLimit t x hx' hz⟩
  have h₇ : required a + required b < t := by
    rw [← hx,← hy]
    exact h₄ (hx.symm ▸ positiveWidth a ha h₅) (hy.symm ▸ positiveWidth b hb h₆)
  obtain ⟨k,l,rfl,rfl⟩ := twoHigh t ht a b ha hb h₅ h₆ h₇
  rcases le_total k l with hk|hk
  · exact ⟨_,_,List.Perm.refl _,Grow.jointD k l hk,ht',Or.inr (by rw [requiredD]; exact h₇)⟩
  · refine ⟨_,_,List.Perm.swap _ _ [],Grow.jointD l k hk,ht',Or.inr ?_⟩
    rw [requiredD]
    linarith

lemma joinLarge (t : ℝ) (ht : t < 180) (a b : Shape) (ha : a.valid) (hb : b.valid)
    (ha' : a ≠ .a) (hb' : b ≠ .a) (h : required a+required b < t)
    (h' : 67.5+required a/2+3*required b/4 < t) :
    LocalClass [.a,a,b] t := by
  have ht' : 0 ≤ t := by linarith [positiveWidth a ha ha',positiveWidth b hb hb']
  obtain ⟨k,l,rfl,rfl⟩ := twoHigh t ht a b ha hb ha' hb' h
  rcases le_total l k with hk|hk
  · exact ⟨_,_,(List.Perm.swap (.b l) (.b k) []).cons Shape.a,Grow.jointE l k hk,ht',Or.inr (by rw [requiredE]; exact h')⟩
  · have hi : required (.b k) ≤ required (.b l) := by
      have ho : (weight (.b l) : ℝ) ≤ weight (.b k) := by exact_mod_cast bAnti hk
      unfold required degrees
      linarith
    refine ⟨_,_,List.Perm.refl _,Grow.jointE k l hk,ht',Or.inr ?_⟩
    rw [requiredE]
    linarith

lemma joinThree (t : ℝ) (ht : t < 180) (a b c : Shape) (ha : a.valid) (hb : b.valid) (hc : c.valid)
    (x y z : FanSlot) (p q r s : ℝ) (hx : x.span = required a)
    (hy : y.span = required b) (hz : z.span = required c)
    (hx' : FanWithin t x) (hy' : FanWithin t y) (hz' : FanWithin t z)
    (h : FanPair x y p q) (h' : FanPair y z r s) : LocalClass [a,b,c] t := by
  obtain ⟨ht₁,ht₂⟩ := fanThree t x y z p q r s hx' hy' hz' h h'
  obtain ⟨ht₃,ht₄⟩ := fanEnd t x y z p q r s hx' hy' hz' h h'
  have ht₅ := fanMiddle t x y z p q r s hx' hy' hz' h h'
  have ht' : 0 ≤ t := by linarith
  by_cases h₁ : a = .a
  · subst a
    by_cases h₂ : b = .a
    · subst b
      exact extendTriple c hc t ht' ht₁ (by rw [← hz]; exact ht₄)
    by_cases h₃ : c = .a
    · subst c
      apply permClass ((List.Perm.swap .a b []).cons .a)
      exact extendTriple b hb t ht' ht₁ (by rw [← hy]; exact ht₅)
    have hb' : 0 < y.span := hy.symm ▸ positiveWidth b hb h₂
    have hc' : 0 < z.span := hz.symm ▸ positiveWidth c hc h₃
    apply joinLarge t ht b c hb hc h₂ h₃
    · rw [← hy,← hz]
      exact (fanTwo t y z r s hy' hz' h').2.2.2 hb' hc'
    · rw [← hy,← hz]
      exact fanFork t x y z p q r s hx' hy' hz' h h' hb' hc'
  by_cases h₂ : b = .a
  · subst b
    apply permClass (List.Perm.swap .a a [c])
    by_cases h₃ : c = .a
    · subst c
      apply permClass ((List.Perm.swap .a a []).cons .a)
      exact extendTriple a ha t ht' ht₁ (by rw [← hx]; exact ht₃)
    have ha' : 0 < x.span := hx.symm ▸ positiveWidth a ha h₁
    have hc' : 0 < z.span := hz.symm ▸ positiveWidth c hc h₃
    have h₆ : 90+(x.span+z.span)/2 < t := by
      obtain ⟨hp,hq,hp',hq',h₄,hl,_⟩ := h
      obtain ⟨hr₁,hs,hr',hs',h₅,_,hr⟩ := h'
      obtain ⟨h₇,_,h₈⟩ := hx'.2.2.2 ha'
      obtain ⟨_,h₉,h₁₀⟩ := hz'.2.2.2 hc'
      linarith [hl ha',hr hc',hx'.1,hz'.2.1]
    have h₇ : required a + required c < t := by rw [← hx,← hz]; linarith
    obtain ⟨_,k,_,hc''⟩ := twoHigh t ht a c ha hc h₁ h₃ h₇
    subst c
    apply joinLarge t ht a (.b k) ha hc h₁ h₃ h₇
    linarith [(requiredB hc).2]
  by_cases h₃ : c = .a
  · subst c
    apply permClass (List.perm_append_comm (l₁ := [a,b]) (l₂ := [.a]))
    apply permClass ((List.Perm.swap b a []).cons .a)
    have ha' : 0 < x.span := hx.symm ▸ positiveWidth a ha h₁
    have hb' : 0 < y.span := hy.symm ▸ positiveWidth b hb h₂
    apply joinLarge t ht b a hb ha h₂ h₁
    · rw [← hy,← hx,add_comm]
      exact (fanTwo t x y p q hx' hy' h).2.2.2 ha' hb'
    · rw [← hy,← hx]
      exact fanForkRev t x y z p q r s hx' hy' hz' h h' ha' hb'
  have ha' : 0 < x.span := hx.symm ▸ positiveWidth a ha h₁
  have hb' : 0 < y.span := hy.symm ▸ positiveWidth b hb h₂
  have hc' : 0 < z.span := hz.symm ▸ positiveWidth c hc h₃
  have h₄ := ht₂ ha' hb' hc'
  rw [hx,hy,hz] at h₄
  rcases labelWidth a ha with ha₁|ha₁
  · linarith
  rcases labelWidth b hb with hb₁|hb₁
  · linarith
  rcases labelWidth c hc with hc₁|hc₁
  · linarith
  linarith [ha₁.1,hb₁.1,hc₁.1]

def LocalFit (t : ℝ) (s : List Shape) : Prop :=
  s = [] ∨ (∃ z, s = [z] ∧ WidthOK z t) ∨
    (∃ a b, s.Perm [a,b] ∧ FitTwo t (required a) (required b)) ∨
    ∃ a b c, s.Perm [a,b,c] ∧ FitThree t (required a) (required b) (required c)

lemma fitLowOne (s : Shape) (hv : s.valid) (ha : s ≠ .a) (hb : ∀ k, s ≠ .b k)
    (t : ℝ) (ht : required s < t) : LocalFit t [.a,s] := by
  obtain ⟨h₁,h₂⟩ := requiredLow s hv ha hb
  exact Or.inr (Or.inr (Or.inl ⟨_,_,List.Perm.refl _,by
    rw [requiredA]
    exact fitKeep t _ h₁ h₂ ht⟩))

lemma fitLowTwo (s : Shape) (hv : s.valid) (ha : s ≠ .a) (hb : ∀ k, s ≠ .b k)
    (t : ℝ) (ht : 90+required s/2 < t) : LocalFit t [.a,.a,s] := by
  obtain ⟨h₁,h₂⟩ := requiredLow s hv ha hb
  exact Or.inr (Or.inr (Or.inr ⟨Shape.a,s,Shape.a,List.perm_append_comm (l₁ := [Shape.a]) (l₂ := [Shape.a,s]),by
    rw [requiredA]
    exact fitMiddle t _ (by linarith) h₂ ht⟩))

theorem growFit {s : List Shape} {z : Shape} (h : Grow s z)
    (hv : ∀ x ∈ s, x.valid) (t : ℝ) (ht : WidthOK z t) : LocalFit t s := by
  cases h with
  | leaf => exact Or.inl rfl
  | unary => exact Or.inr (Or.inl ⟨_,rfl,ht⟩)
  | fork =>
    have h := ht.2.resolve_left (by simp)
    norm_num [required,degrees,weight] at h
    exact Or.inr (Or.inr (Or.inl ⟨_,_,List.Perm.refl _,by rw [requiredA]; exact fitAA t h⟩))
  | triple =>
    have h := ht.2.resolve_left (by simp)
    norm_num [required,degrees,weight] at h
    exact Or.inr (Or.inr (Or.inr ⟨_,_,_,List.Perm.refl _,by rw [requiredA]; exact fitAAA t h⟩))
  | longB k =>
    have h := ht.2.resolve_left (by simp)
    rw [requiredBNext] at h
    obtain ⟨h₁,h₂⟩ := requiredB (show 0 < k from hv (.b k) (by simp))
    exact Or.inr (Or.inr (Or.inl ⟨_,_,List.Perm.refl _,by rw [requiredA]; exact fitB t _ h₁ h₂ h⟩))
  | startC k =>
    have hk : 0 < k := hv (.b k) (by simp)
    have h := ht.2.resolve_left (by simp)
    rw [requiredCInit k hk] at h
    obtain ⟨h₁,h₂⟩ := requiredB hk
    exact Or.inr (Or.inr (Or.inr ⟨Shape.a,.b k,Shape.a,List.perm_append_comm (l₁ := [Shape.a]) (l₂ := [Shape.a,.b k]),by
      rw [requiredA]
      exact fitMiddle t _ h₁ (by linarith) h⟩))
  | keepC k n => exact fitLowOne _ (hv _ (by simp)) (by simp) (by simp) t (ht.2.resolve_left (by simp))
  | keepD k l n => exact fitLowOne _ (hv _ (by simp)) (by simp) (by simp) t (ht.2.resolve_left (by simp))
  | keepE k l n => exact fitLowOne _ (hv _ (by simp)) (by simp) (by simp) t (ht.2.resolve_left (by simp))
  | longC k n =>
    have h := ht.2.resolve_left (by simp)
    rw [requiredCNext] at h
    exact fitLowTwo _ (hv _ (by simp)) (by simp) (by simp) t h
  | longD k l n =>
    have h := ht.2.resolve_left (by simp)
    rw [requiredDNext] at h
    exact fitLowTwo _ (hv _ (by simp)) (by simp) (by simp) t h
  | longE k l n =>
    have h := ht.2.resolve_left (by simp)
    rw [requiredENext] at h
    exact fitLowTwo _ (hv _ (by simp)) (by simp) (by simp) t h
  | jointD k l _ =>
    have h := ht.2.resolve_left (by simp)
    rw [requiredD] at h
    obtain ⟨h₁,h₂⟩ := requiredB (show 0 < k from hv (.b k) (by simp))
    obtain ⟨h₃,h₄⟩ := requiredB (show 0 < l from hv (.b l) (by simp))
    exact Or.inr (Or.inr (Or.inl ⟨_,_,List.Perm.refl _,fitD t _ _ h₁ h₂ h₃ h₄ h⟩))
  | jointE k l _ =>
    have h := ht.2.resolve_left (by simp)
    rw [requiredE] at h
    obtain ⟨h₁,h₂⟩ := requiredB (show 0 < k from hv (.b k) (by simp))
    obtain ⟨h₃,h₄⟩ := requiredB (show 0 < l from hv (.b l) (by simp))
    exact Or.inr (Or.inr (Or.inr ⟨Shape.a,.b l,.b k,(List.Perm.swap (.b l) (.b k) []).cons Shape.a,by
      rw [requiredA]
      exact fitE t _ _ h₃ h₄ h₁ h₂ h⟩))


-- L41_metric
lemma acrossDist (ht : G.IsTree) {r v x : V} (hr : G.Adj r v)
    (hx : Below G r v x) {y : V} (hy : Below G v r y) :
    G.dist y x = G.dist y v + G.dist v x := by
  obtain ⟨q,hq,_⟩ := ht.connected.exists_path_of_dist y x
  apply supportDistances ht q hq
  by_contra he
  exact (belowEquiv ht hr.symm).mp hy (walkSide ht hr.symm q.reverse hx (fun z hz e => by
    subst z
    exact he (by simpa using hz)))

lemma internalToward (ht : G.IsTree) {r v b u w : V} (hr : G.Adj r v)
    (hb : Below G r v b) (h : G.Adj u w) (hu : G.dist u b = G.dist w b+1)
    (huv : G.dist v b = G.dist v u + G.dist u b) :
    Internal G r v u w := by
  have h₁ := belowStep hr hb
  have h₂ := ht.connected.dist_triangle (u := r) (v := u) (w := b)
  have h₃ := ht.connected.dist_triangle (u := r) (v := v) (w := u)
  have h₄ := ht.connected.dist_triangle (u := r) (v := w) (w := b)
  rw [dist_eq_one_iff_adj.mpr hr] at h₃
  refine ⟨h,?_,?_⟩
  · unfold Below
    omega
  · unfold Below
    rw [G.dist_comm (u := u) (v := r),G.dist_comm (u := w) (v := r)]
    omega

lemma strictPath (ht : G.IsTree) {p : V → ℂ} {a b : V} (h : a ≠ b)
    (y : ℂ) (hcut : ∀ u w, G.Adj u w → G.dist u b = G.dist w b+1 →
      G.dist a b = G.dist a u + G.dist u b → dist (p u) y < dist (p w) y) :
    dist (p a) y < dist (p b) y := by
  have hi : ∀ v, G.dist a b = G.dist a v + G.dist v b → v ≠ b →
      dist (p v) y < dist (p b) y := by
    intro v
    induction v using (measure (fun v => G.dist v b)).wf.induction with
    | h v ih =>
      intro hv hn
      obtain ⟨u,hu,hd⟩ := nextStep ht hn
      have h₁ := hcut v u hu hd hv
      by_cases he : u = b
      · exact he ▸ h₁
      apply h₁.trans
      apply ih u (show G.dist u b < G.dist v b by omega) _ he
      have h₂ := ht.connected.dist_triangle (u := a) (v := v) (w := u)
      have h₃ := ht.connected.dist_triangle (u := a) (v := u) (w := b)
      rw [dist_eq_one_iff_adj.mpr hu] at h₂
      omega
  exact hi a (by simp) h

lemma pathProjection (ht : G.IsTree) {p : V → ℂ} {r v b : V} (hr : G.Adj r v)
    (hb : Below G r v b) (n : ℂ)
    (h : ∀ x y, Internal G r v x y → 0 ≤ proj (p y-p x) n) :
    0 ≤ proj (p b-p v) n := by
  have hi : ∀ u, G.dist v b = G.dist v u + G.dist u b → 0 ≤ proj (p b-p u) n := by
    intro u
    induction u using (measure (fun u => G.dist u b)).wf.induction with
    | h u ih =>
      intro hu
      by_cases he : u = b
      · simp [he,proj]
      obtain ⟨w,hw,hd⟩ := nextStep ht he
      have hw' : G.dist v b = G.dist v w + G.dist w b := by
        have h₁ := ht.connected.dist_triangle (u := v) (v := u) (w := w)
        have h₂ := ht.connected.dist_triangle (u := v) (v := w) (w := b)
        rw [dist_eq_one_iff_adj.mpr hw] at h₁
        omega
      have hp := ih w (show G.dist w b < G.dist u b by omega) hw'
      have hq := h u w (internalToward ht hr hb hw hd hu)
      simp [proj,Complex.mul_re] at hp hq ⊢
      linarith
  exact hi v (by simp)

lemma branchContract (ht : G.IsTree) {p : V → ℂ} {r v b : V} (hr : G.Adj r v)
    (hb : Below G r v b) (h : v ≠ b) (z : ℂ)
    (hc : ∀ a c, Internal G r v a c → dist (p a) z < dist (p c) z) :
    dist (p v) z < dist (p b) z :=
  strictPath ht h z (fun _ _ ha hu hv => hc _ _ (internalToward ht hr hb ha hu hv))


-- L42_support
lemma normalTip (n m x y : ℂ) (hn : 0 < area n m) (hx : proj x n = 0)
    (hx' : 0 < proj x m) (hy : 0 < proj y n) (hy' : 0 ≤ area n y) :
    0 < area y x ∧ 0 ≤ proj x y := by
  have h : 0 < ‖n‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (by
    intro e
    simp [e,area] at hn))
  have h₁ := projectionParts x m n
  rw [hx,zero_mul,zero_add] at h₁
  have h₂ := projectionParts x y n
  rw [hx,zero_mul,zero_add] at h₂
  have h₃ : area y x * ‖n‖^2 = proj y n * area n x - area n y * proj x n := by
    rw [← projSelf]
    simp [area,proj,Complex.mul_re]
    ring
  have h₄ : 0 < area n x := pos_of_mul_pos_left (h₁ ▸ mul_pos hx' h) hn.le
  rw [hx,mul_zero,sub_zero] at h₃
  exact ⟨pos_of_mul_pos_left (h₃.symm ▸ mul_pos hy h₄) h.le,
    nonneg_of_mul_nonneg_left (h₂.symm ▸ mul_nonneg h₄.le hy') h⟩

lemma supportVector (n m b c q v : ℂ)
    (hn : 0 < area n m) (hb : proj q n = proj b n) (hc : proj q m = proj c m)
    (hb' : proj b m < proj c m) (hc' : proj c n < proj b n)
    (hv : proj v n < proj b n) (hv' : proj v m < proj c m)
    (hu : 0 ≤ area n (b-v)) (hw : 0 ≤ area (c-v) m) :
    0 < area (b-v) (c-v) ∧ 0 < area (b-v) (q-v) ∧ 0 < area (q-v) (c-v) ∧
    0 ≤ proj (q-b) (b-v) ∧ 0 ≤ proj (q-c) (c-v) := by
  obtain ⟨hu₁,hu₂⟩ := normalTip n m (q-b) (b-v) hn (by rw [projSub,hb,sub_self])
    (by rw [projSub,hc]; exact sub_pos.mpr hb') (by rw [projSub]; exact sub_pos.mpr hv) hu
  obtain ⟨hw₁,hw₂⟩ := normalTip (star m) (star n) (star (q-c)) (star (c-v))
    (by simp [area,Complex.star_def] at hn ⊢; linarith)
    (by simp [proj,Complex.mul_re,Complex.star_def] at hc ⊢; linarith)
    (by simp [proj,Complex.mul_re,Complex.star_def] at hc' hb ⊢; linarith)
    (by simp [proj,Complex.mul_re,Complex.star_def] at hv' ⊢; linarith)
    (by simp [area,Complex.star_def] at hw ⊢; linarith)
  have h₁ : 0 < area (b-v) (q-v) := by simp [area] at hu₁ ⊢; linarith
  have h₂ : 0 < area (q-v) (c-v) := by simp [area,Complex.star_def] at hw₁ ⊢; linarith
  have h₃ : 0 ≤ proj (q-c) (c-v) := by simp [proj,Complex.mul_re,Complex.star_def] at hw₂ ⊢; linarith
  have h₄ : 0 < proj (q-v) (b-v) := by
    have hp : 0 < ‖b-v‖ := norm_pos_iff.mpr (by intro he; rw [he] at h₁; simp [area] at h₁)
    rw [show q-v = (q-b)+(b-v) by abel,show (q-b)+(b-v) = (1:ℝ) • (q-b) + (1:ℝ) • (b-v) by simp,
      projSum,projSelf]
    linarith [sq_pos_of_pos hp]
  have h₅ : 0 < proj (q-v) (c-v) := by
    have hp : 0 < ‖c-v‖ := norm_pos_iff.mpr (by intro he; rw [he] at h₂; simp [area] at h₂)
    rw [show q-v = (q-c)+(c-v) by abel,show (q-c)+(c-v) = (1:ℝ) • (q-c) + (1:ℝ) • (c-v) by simp,
      projSum,projSelf]
    linarith [sq_pos_of_pos hp]
  have h₆ : area (b-v) (c-v) * ‖q-v‖^2 =
      area (b-v) (q-v) * proj (q-v) (c-v) + area (q-v) (c-v) * proj (q-v) (b-v) := by
    rw [← projSelf]
    simp [area,proj,Complex.mul_re]
    ring
  exact ⟨pos_of_mul_pos_left (h₆.symm ▸ add_pos (mul_pos h₁ h₅) (mul_pos h₂ h₄))
    (sq_nonneg _),h₁,h₂,hu₂,h₃⟩


-- L43_outer
def Exterior (G : SimpleGraph V) (p : V → ℂ) (r v : V) (q : ℂ) : Prop :=
  dist (p v) q < dist (p r) q ∧
    ∀ a b, G.Adj a b → Below G v r a → Below G b a v → dist (p a) q < dist (p b) q

lemma outerSide (ht : G.IsTree) {r v a b y : V} (hr : G.Adj r v)
    (ha : Below G v r a) (hab : G.Adj a b) (hv : Below G b a v) (hy : Below G r v y) :
    Below G b a y := by
  obtain ⟨q,hq,_⟩ := ht.connected.exists_path_of_dist v y
  have hv' : Below G r v v := by
    unfold Below
    rw [G.dist_self,dist_eq_one_iff_adj.mpr hr]
    decide
  apply walkSide ht hab q hv
  intro z hz he
  subst z
  exact (belowEquiv ht hr).mp (sideSupport ht hr hv' hy q hq _ hz) ha

lemma outerRay [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {r v i j a b : V} (hr : G.Adj r v) (hi : Internal G r v i j)
    (ha : Below G v r a) (hab : G.Adj a b) (hv : Below G b a v) (q : ℂ) :
    ∀ s t : ℝ, 0 < s → 0 ≤ t →
      (p a-q)+s • (p b-p a) ≠ (p j-q)+t • (p j-p i) := by
  intro s t hs ht' he
  have hn : a ≠ i := by
    intro h
    subst i
    exact (belowEquiv ht hr).mp hi.2.1 ha
  apply independentRays ht hp hab hi.1 hn (outerSide ht hr ha hab hv hi.2.1)
    (internalOutside ht hr hi ha) s (t+1) hs (by linarith)
  rw [add_smul,one_smul,show p a+s • (p b-p a) = (p a-q)+s • (p b-p a)+q by abel,he]
  abel

lemma exteriorPoint [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {r v i j k l : V} (hr : G.Adj r v) (hi : Internal G r v i j) (hk : Internal G r v k l)
    (q : ℂ) (hn : 0 < area (p j-p i) (p l-p k))
    (hb : proj q (p j-p i) = proj (p j) (p j-p i))
    (hc : proj q (p l-p k) = proj (p l) (p l-p k))
    (hb' : proj (p j) (p l-p k) < proj (p l) (p l-p k))
    (hc' : proj (p l) (p j-p i) < proj (p j) (p j-p i))
    (hd : proj q (p r-p v) ≤ max (proj (p j) (p r-p v)) (proj (p l) (p r-p v))) :
    Exterior G p r v q := by
  have hp' := (cutCriterion ht p).mp hp
  have hj := internalTip ht hi
  have hl := internalTip ht hk
  refine ⟨?_,?_⟩
  · apply (cutProj _ _ _).mpr
    exact hd.trans_lt (max_lt ((cutProj _ _ _).mp (hp' _ _ _ hr.symm hj))
      ((cutProj _ _ _).mp (hp' _ _ _ hr.symm hl)))
  intro a b hab ha hv
  apply (cutProj _ _ _).mpr
  by_contra! he
  have h₁ := (cutProj _ _ _).mp (hp' _ _ _ hab (outerSide ht hr ha hab hv hj))
  have h₂ := (cutProj _ _ _).mp (hp' _ _ _ hab (outerSide ht hr ha hab hv hl))
  have h₃ : proj (p a) (p b-p a) < proj (midpointOf (p a) (p b)) (p b-p a) := by
    apply (cutProj _ _ _).mp
    rw [_root_.dist_self]
    exact dist_pos.mpr ((greedyInj hp).ne hab.ne.symm)
  have h₄ := outsideProjection ht hp' hr hi ha
  have h₅ := outsideProjection ht hp' hr hk ha
  have h₄' : proj (midpointOf (p i) (p j)) (p j-p i) < proj (p j) (p j-p i) := by
    rw [midpointProj]
    have hn' : 0 < ‖p j-p i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ((greedyInj hp).ne hi.1.ne.symm))
    have hq := projSelf (p j-p i)
    rw [projSub] at hq
    linarith [sq_pos_of_pos hn']
  have h₅' : proj (midpointOf (p k) (p l)) (p l-p k) < proj (p l) (p l-p k) := by
    rw [midpointProj]
    have hn' : 0 < ‖p l-p k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ((greedyInj hp).ne hk.1.ne.symm))
    have hq := projSelf (p l-p k)
    rw [projSub] at hq
    linarith [sq_pos_of_pos hn']
  have h₆ : proj (p a) (p j-p i) < proj (p j) (p j-p i) := by
    exact h₄.trans h₄'
  have h₇ : proj (p a) (p l-p k) < proj (p l) (p l-p k) := by
    exact h₅.trans h₅'
  have h₈ := inwardProjection hp' hr hj ha
  have h₉ := inwardProjection hp' hr hl ha
  refine exteriorCut (p j-p i) (p l-p k) (p j-q) (p l-q) (p a-q) (p r-p v) (p b-p a)
    hn (by rw [projSub,hb,sub_self]) (by rw [projSub,hc,sub_self])
    (by rw [projSub,hc]; exact sub_neg.mpr hb') (by rw [projSub,hb]; exact sub_neg.mpr hc')
    (by rw [projSub,hb]; exact sub_neg.mpr h₆) (by rw [projSub,hc]; exact sub_neg.mpr h₇)
    (by rw [projSub]; exact sub_pos.mpr (hd.trans_lt (max_lt h₈ h₉)))
    (by rw [projSub,projSub]; exact sub_lt_sub_right h₈ _)
    (by rw [projSub,projSub]; exact sub_lt_sub_right h₉ _)
    (outerRay ht hp hr hi ha hab hv q) (outerRay ht hp hr hk ha hab hv q) ?_ ?_
  · intro he' hx hy
    obtain ⟨w,hw,_⟩ := ht.connected.exists_path_of_dist j l
    have hside := sideSupport ht hr hj hl w hw
    refine pathCross ht hp hab w ?_ (p r-p v) he' ?_ ?_ ?_
    · intro y hy'
      refine ⟨outerSide ht hr ha hab hv (hside y hy'),fun h => ?_⟩
      subst y
      exact (belowEquiv ht hr).mp (hside a hy') ha
    · intro y hy'
      exact inwardProjection hp' hr (hside y hy') ha
    · simp [area] at hx ⊢
      linarith
    · simp [area] at hy ⊢
      linarith
  · rw [projSub,projSub,projSub]
    exact ⟨sub_neg.mpr (h₁.trans_le he),sub_neg.mpr (h₂.trans_le he),sub_neg.mpr (h₃.trans_le he)⟩


-- L44_apex
def Facing (G : SimpleGraph V) (p : V → ℂ) (r v : V) (q : ℂ) : Prop :=
  dist (p r) q < dist (p v) q ∧
    ∀ a b, Internal G r v a b → dist (p a) q < dist (p b) q

def Apex (G : SimpleGraph V) (p : V → ℂ) (r v : V) (q : ℂ) : Prop :=
  Exterior G p r v q ∧
  (∀ x, Facing G p r v x → dist (p r) x < dist q x ∧
    ∀ a b, Internal G r v a b → 0 < proj (q-x) (p b-p a)) ∧
  ∀ n, (∀ a b, Internal G r v a b → 0 ≤ proj (p b-p a) n) → 0 ≤ proj (q-p v) n

lemma apexAtVertex [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {r v x : V} (hr : G.Adj r v) (hx : Below G r v x)
    (h : ∀ y, Facing G p r v y → ∀ a b, Internal G r v a b →
      0 < proj (p x-y) (p b-p a)) : Apex G p r v (p x) := by
  have hc := (cutCriterion ht p).mp hp
  refine ⟨⟨hc _ _ _ hr.symm hx,fun a b hab ha hv => hc _ _ _ hab (outerSide ht hr ha hab hv hx)⟩,
    ?_,fun n hn => pathProjection ht hr hx n hn⟩
  intro y hy
  refine ⟨?_,h y hy⟩
  by_cases he : v = x
  · exact he ▸ hy.1
  exact hy.1.trans (branchContract ht hr hx he y hy.2)

lemma facingTip (x y z : ℂ) (h : dist x z < dist y z) : 0 < proj (y-z) (y-x) := by
  have h₁ := (cutProj _ _ _).mp h
  rw [midpointProj] at h₁
  have h₂ := projSelf (y-x)
  rw [projSub] at h₂
  rw [projSub]
  linarith [sq_nonneg ‖y-x‖]

lemma posSpan (n m x z : ℂ) (hn : 0 < area n m) (h₁ : 0 ≤ area n x)
    (h₂ : 0 ≤ area x m) (hx : x ≠ 0) (ha : 0 < proj z n) (hb : 0 < proj z m) :
    0 < proj z x := by
  obtain ⟨s,t,hs,ht,he⟩ := sectorCoeffs x n m hn h₁ h₂
  rw [projSym,he,projSum,projSym n,projSym m]
  by_cases hz : 0 < s
  · exact add_pos_of_pos_of_nonneg (mul_pos hz ha) (mul_nonneg ht hb.le)
  have hs' : s = 0 := le_antisymm (le_of_not_gt hz) hs
  have ht' : 0 < t := by
    by_contra! hn'
    exact hx (by simp [he,hs',le_antisymm hn' ht])
  exact add_pos_of_nonneg_of_pos (mul_nonneg hs ha.le) (mul_pos ht' hb)

lemma tipSupport (n m b c q d : ℂ) (hn : 0 < area n m)
    (hb : proj q n = proj b n) (hc : proj q m = proj c m)
    (hb' : proj b m < proj c m) (hc' : proj c n < proj b n)
    (hd : area n d ≤ 0 ∨ area d m ≤ 0) :
    proj q d ≤ max (proj b d) (proj c d) := by
  obtain ⟨a,t,he,ha,ht⟩ := spanTwo d n m hn.ne'
  have h₁ : proj q d - proj b d = t * (proj c m - proj b m) := by
    rw [projSym,projSym b,he,projSum,projSum,projSym n,projSym m,projSym n,projSym m,hb,hc]
    ring
  have h₂ : proj q d - proj c d = a * (proj b n - proj c n) := by
    rw [projSym,projSym c,he,projSum,projSum,projSym n,projSym m,projSym n,projSym m,hb,hc]
    ring
  rcases hd with h|h
  · have ht' : t ≤ 0 := nonpos_of_mul_nonpos_left (ht.symm ▸ h) hn
    exact le_max_of_le_left (sub_nonpos.mp (h₁.trans_le
      (mul_nonpos_of_nonpos_of_nonneg ht' (sub_nonneg.mpr hb'.le))))
  · have ha' : a ≤ 0 := nonpos_of_mul_nonpos_left (ha.symm ▸ h) hn
    exact le_max_of_le_right (sub_nonpos.mp (h₂.trans_le
      (mul_nonpos_of_nonpos_of_nonneg ha' (sub_nonneg.mpr hc'.le))))

lemma areaDirection (n x : ℂ) : area n x = proj x (Complex.I*n) := by
  simp [area,proj,Complex.mul_re,Complex.mul_im]
  ring

lemma apexPair [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {r v i j k l : V} (hr : G.Adj r v) (hi : Internal G r v i j) (hk : Internal G r v k l)
    (hn : 0 < area (p j-p i) (p l-p k))
    (hd : area (p j-p i) (p r-p v) ≤ 0 ∨ area (p r-p v) (p l-p k) ≤ 0)
    (h : ∀ a b, Internal G r v a b → 0 ≤ area (p j-p i) (p b-p a) ∧
      0 ≤ area (p b-p a) (p l-p k)) : ∃ q, Apex G p r v q := by
  have hp' := (cutCriterion ht p).mp hp
  have hj := internalTip ht hi
  have hl := internalTip ht hk
  have hq (q : ℂ) (hu : proj (p j) (p j-p i) ≤ proj q (p j-p i))
      (hw : proj (p l) (p l-p k) ≤ proj q (p l-p k))
      (x : ℂ) (hx : Facing G p r v x) (a b : V) (hab : Internal G r v a b) :
      0 < proj (q-x) (p b-p a) := by
    have h₁ := facingTip _ _ _ (hx.2 _ _ hi)
    have h₂ := facingTip _ _ _ (hx.2 _ _ hk)
    apply posSpan _ _ _ _ hn (h a b hab).1 (h a b hab).2
      (sub_ne_zero.mpr ((greedyInj hp).ne hab.1.ne.symm))
    · rw [projSub] at h₁ ⊢
      linarith
    · rw [projSub] at h₂ ⊢
      linarith
  by_cases hb : proj (p l) (p l-p k) ≤ proj (p j) (p l-p k)
  · exact ⟨_,apexAtVertex ht hp hr hj (hq _ le_rfl hb)⟩
  by_cases hc : proj (p j) (p j-p i) ≤ proj (p l) (p j-p i)
  · exact ⟨_,apexAtVertex ht hp hr hl (hq _ hc le_rfl)⟩
  have hb' := lt_of_not_ge hb
  have hc' := lt_of_not_ge hc
  obtain ⟨q,h₁,h₂⟩ := lineMeet (p j) (p l) (p j-p i) (p l-p k) hn.ne'
  have hd' := tipSupport _ _ _ _ _ _ hn h₁ h₂ hb' hc' hd
  have hv (a b : V) (h : Internal G r v a b) : proj (p v) (p b-p a) < proj (p b) (p b-p a) := by
    have hne : r ≠ a := by
      intro e
      subst a
      have hx := h.2.1
      unfold Below at hx
      simp at hx
    have h₃ := facingTip _ _ _ (hp' _ _ _ h.1 (sameSide ht h.1 hr h.2.2 hne))
    rwa [projSub,sub_pos] at h₃
  have hv₁ := hv i j hi
  have hv₂ := hv k l hk
  have ha : 0 ≤ area (p j-p i) (p j-p v) := by
    rw [areaDirection]
    exact pathProjection ht hr hj _ (fun a b hab => by rw [← areaDirection]; exact (h a b hab).1)
  have hb₀ : 0 ≤ area (p l-p v) (p l-p k) := by
    rw [areaSwap,areaDirection,neg_nonneg]
    have h₃ := pathProjection (p := p) ht hr hl (-(Complex.I*(p l-p k))) (fun a b hab => by
      have h₄ := (h a b hab).2
      simp [area,proj,Complex.mul_re,Complex.mul_im] at h₄ ⊢
      linarith)
    simp [proj,Complex.mul_re,Complex.mul_im] at h₃ ⊢
    linarith
  obtain ⟨hs,hu,hw,h₃,h₄⟩ := supportVector _ _ _ _ _ _ hn h₁ h₂ hb' hc' hv₁ hv₂ ha hb₀
  refine ⟨q,exteriorPoint ht hp hr hi hk q hn h₁ h₂ hb' hc' hd',?_,?_⟩
  · intro x hx
    refine ⟨hx.1.trans ?_,hq q h₁.ge h₂.ge x hx⟩
    apply supportTransfer _ _ _ _ _ hs hu.le hw.le h₃ h₄
    · apply branchContract ht hr hj _ x hx.2
      intro e
      rw [e] at hv₁
      exact lt_irrefl _ hv₁
    · apply branchContract ht hr hl _ x hx.2
      intro e
      rw [e] at hv₂
      exact lt_irrefl _ hv₂
  · intro n hₙ
    obtain ⟨a,b,ha',hb'',he⟩ := sectorCoeffs _ _ _ hs hu.le hw.le
    rw [he,projSum]
    exact add_nonneg (mul_nonneg ha' (pathProjection ht hr hj n hₙ))
      (mul_nonneg hb'' (pathProjection ht hr hl n hₙ))


-- L45_openApex
lemma normParallel (x y z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : (x/z).arg = (y/z).arg) : ∃ t : ℝ, 0 < t ∧ x = t • y := by
  have h₁ := norm_pos_iff.mpr (div_ne_zero hx hz)
  have h₂ := norm_pos_iff.mpr (div_ne_zero hy hz)
  refine ⟨‖x/z‖/‖y/z‖,div_pos h₁ h₂,?_⟩
  have h₃ := directionPolar (x/z)
  have h₄ := directionPolar (y/z)
  rw [h] at h₃
  have he : x/z = ((‖x/z‖/‖y/z‖:ℝ):ℂ) * (y/z) := by
    conv_lhs => rw [← h₃]
    rw [Complex.ofReal_div]
    conv_rhs => rhs; rw [← h₄]
    have hn : (‖y/z‖:ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
    field_simp
  rw [Complex.real_smul]
  apply (div_left_inj' hz).mp
  rw [mul_div_assoc]
  exact he

lemma parallelApex [Fintype V] (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {r v i j : V} (hr : G.Adj r v) (hi : Internal G r v i j)
    (h : ∀ a b, Internal G r v a b → turn p r v a b = turn p r v i j) :
    ∃ q, Apex G p r v q := by
  classical
  let T := Finset.univ.filter fun a : V × V => Internal G r v a.1 a.2
  let f := fun a : V × V => proj (p a.2) (p j-p i)
  obtain ⟨w,hw,hw'⟩ := Finset.exists_max_image T f
    ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have he := (Finset.mem_filter.mp hw).2
  refine ⟨_,apexAtVertex ht hp hr (internalTip ht he) ?_⟩
  intro y hy a b hab
  have h₁ := facingTip _ _ _ (hy.2 a b hab)
  have h₂ := hw' (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩)
  obtain ⟨s,hs,hs'⟩ := normParallel _ _ (p v-p r)
    (sub_ne_zero.mpr ((greedyInj hp).ne hab.1.ne.symm))
    (sub_ne_zero.mpr ((greedyInj hp).ne hi.1.ne.symm))
    (sub_ne_zero.mpr ((greedyInj hp).ne hr.ne.symm)) (h a b hab)
  have h₃ : 0 < proj (p b-y) (p j-p i) := by
    rw [hs',projSym,show s • (p j-p i) = s • (p j-p i) - (0:ℝ) • 0 by simp,projLin,
      zero_mul,sub_zero,projSym] at h₁
    exact pos_of_mul_pos_right h₁ hs.le
  change proj (p b) (p j-p i) ≤ proj (p w.2) (p j-p i) at h₂
  rw [hs',projSym,show s • (p j-p i) = s • (p j-p i) - (0:ℝ) • 0 by simp,projLin,
    zero_mul,sub_zero,projSym]
  apply mul_pos hs
  rw [projSub] at h₃ ⊢
  linarith

lemma angleArea (x y z : ℂ) (hz : z ≠ 0)
    (h : 0 ≤ (y/z).arg-(x/z).arg) (h' : (y/z).arg-(x/z).arg < Real.pi) :
    0 ≤ area x y := by
  have h₁ : 0 ≤ area (x/z) (y/z) := by
    rw [areaArg]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.sin_nonneg_of_mem_Icc ⟨h,h'.le⟩)
  rw [areaDiv _ _ _ hz] at h₁
  rwa [le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz)),zero_mul] at h₁

lemma anglePositive (x y z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : 0 < (y/z).arg-(x/z).arg) (h' : (y/z).arg-(x/z).arg < Real.pi) :
    0 < area x y := by
  have h₁ : 0 < area (x/z) (y/z) := by
    rw [areaArg]
    exact mul_pos (mul_pos (norm_pos_iff.mpr (div_ne_zero hx hz))
      (norm_pos_iff.mpr (div_ne_zero hy hz))) (Real.sin_pos_of_pos_of_lt_pi h h')
  rw [areaDiv _ _ _ hz] at h₁
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hz))).mp h₁

lemma oppositeArea (x y z : ℂ) (hz : z ≠ 0)
    (h : (x/z).arg ≤ (y/z).arg) :
    area x (-z) ≤ 0 ∨ area (-z) y ≤ 0 := by
  have h₁ := Complex.neg_pi_lt_arg (x/z)
  have h₂ := Complex.arg_le_pi (y/z)
  have h₃ := sq_pos_of_pos (norm_pos_iff.mpr hz)
  by_cases he : (x/z).arg ≤ 0
  · have hp : area (x/z) (-1) ≤ 0 := by
      rw [areaArg,Complex.arg_neg_one,Real.sin_pi_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le he h₁.le)
    rw [← neg_div_self hz,areaDiv _ _ _ hz] at hp
    exact Or.inl (by rwa [div_le_iff₀ h₃,zero_mul] at hp)
  · have hp : area (-1) (y/z) ≤ 0 := by
      rw [areaArg,Complex.arg_neg_one,Real.sin_sub_pi]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc ⟨by linarith,h₂⟩))
    rw [← neg_div_self hz,areaDiv _ _ _ hz] at hp
    exact Or.inr (by rwa [div_le_iff₀ h₃,zero_mul] at hp)

theorem openApex [Fintype V] (ht : G.IsTree) (hp : Greedy G p)
    {r v : V} (hr : G.Adj r v) (h : IsOpenBranch G p r v) :
    ∃ q, Apex G p r v q := by
  classical
  let T := Finset.univ.filter fun a : V × V => Internal G r v a.1 a.2
  let f := fun a : V × V => turn p r v a.1 a.2
  by_cases hT : T.Nonempty
  · obtain ⟨i,hi,h₁⟩ := Finset.exists_min_image T f hT
    obtain ⟨j,hj,h₂⟩ := Finset.exists_max_image T f hT
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    obtain ⟨l,u,_,_,_,hw,hs⟩ := h
    have hd : f j-f i < Real.pi := by
      have hi₁ : l ≤ f i := (hs _ _ hi').1
      have hj₁ : f j ≤ u := (hs _ _ hj').2
      linarith
    rcases (h₁ _ hj).eq_or_lt with he|he
    · apply parallelApex ht hp hr hi'
      intro a b hab
      have hq : (a,b) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩
      exact le_antisymm ((h₂ _ hq).trans he.ge) (h₁ _ hq)
    have hz := sub_ne_zero.mpr ((greedyInj hp).ne hr.ne.symm)
    have hn := anglePositive _ _ _ (sub_ne_zero.mpr ((greedyInj hp).ne hi'.1.ne.symm))
      (sub_ne_zero.mpr ((greedyInj hp).ne hj'.1.ne.symm)) hz (sub_pos.mpr he) hd
    have h₃ := oppositeArea _ _ _ hz he.le
    rw [neg_sub] at h₃
    apply apexPair ht hp hr hi' hj' hn h₃
    intro a b hab
    have hq : (a,b) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩
    have h₄ := h₁ _ hq
    have h₅ := h₂ _ hq
    dsimp [f,turn] at h₄ h₅ hd
    exact ⟨angleArea _ _ _ hz (sub_nonneg.mpr h₄) (by linarith),
      angleArea _ _ _ hz (sub_nonneg.mpr h₅) (by linarith)⟩
  · have hv : Below G r v v := by
      unfold Below
      rw [G.dist_self,dist_eq_one_iff_adj.mpr hr]
      decide
    refine ⟨_,apexAtVertex ht hp hr hv ?_⟩
    intro y _ a b hab
    exact (hT ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩⟩).elim

lemma apexFacing (ht : G.IsTree) {p : V → ℂ} {r u v : V}
    (hu : G.Adj r u) (hv : G.Adj r v) (hne : u ≠ v)
    {q : ℂ} (hq : Apex G p r u q) : Facing G p r v q := by
  have hu' : Below G r u u := by
    unfold Below
    rw [G.dist_self,dist_eq_one_iff_adj.mpr hu]
    decide
  have hr : Below G u r r := by
    unfold Below
    rw [G.dist_self,dist_eq_one_iff_adj.mpr hu.symm]
    decide
  have hy := differentSides ht hu hv hne hu'
  refine ⟨hq.1.2 _ _ hv hr hy,?_⟩
  intro a b hab
  have h₁ : Below G u r a := by
    have hv' : Below G r v a := hab.2.1
    exact differentSides ht hv hu hne.symm hv'
  exact hq.1.2 _ _ hab.1 h₁ (internalOutside ht hv hab hy)

lemma apexDistance (ht : G.IsTree) {p : V → ℂ} {r u v : V}
    (hu : G.Adj r u) (hv : G.Adj r v) (hne : u ≠ v)
    {q s : ℂ} (hq : Apex G p r u q) (hs : Apex G p r v s) :
    dist (p r) s < dist q s ∧ dist (p r) q < dist q s :=
  ⟨(hq.2.1 s (apexFacing ht hv hu hne.symm hs)).1,
    by rw [dist_comm q s]; exact (hs.2.1 q (apexFacing ht hu hv hne hq)).1⟩


-- L46_pointAngles
noncomputable def rad (x : ℝ) : ℝ := x*Real.pi/180
noncomputable def deg (x : ℝ) : ℝ := 180*x/Real.pi
noncomputable def unitAt (x : ℝ) : ℂ := direction (rad x)

lemma radDeg (x : ℝ) : rad (deg x) = x := by
  unfold rad deg
  field_simp [Real.pi_ne_zero]

lemma degRad (x : ℝ) : deg (rad x) = x := by
  unfold rad deg
  field_simp [Real.pi_ne_zero]

lemma radMono : StrictMono rad := by
  intro x y h
  unfold rad
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h Real.pi_pos) (by norm_num)

lemma radSub (x y : ℝ) : rad (x-y) = rad x - rad y := by unfold rad; ring

lemma unitProj (s t : ℝ) : proj (unitAt s) (unitAt t) = Real.cos (rad (s-t)) := by
  rw [radSub,Real.cos_sub]
  simp [proj,unitAt,direction,Complex.exp_mul_I,Complex.mul_re,Complex.mul_im,Complex.sin_ofReal_re,Complex.cos_ofReal_re]

lemma insideDual (s t : ℝ) (h : -180 < s-t) (h' : s-t < 180) :
    0 < proj (unitAt s) (unitAt t) ↔ -90 < s-t ∧ s-t < 90 := by
  rw [unitProj]
  have h₁ : -Real.pi < rad (s-t) := by rw [← show rad (-180) = -Real.pi by unfold rad; ring]; exact radMono h
  have h₂ : rad (s-t) < Real.pi := by rw [← show rad 180 = Real.pi by unfold rad; ring]; exact radMono h'
  have h₃ : rad (-90) = -(Real.pi/2) := by unfold rad; ring
  have h₄ : rad 90 = Real.pi/2 := by unfold rad; ring
  constructor
  · intro he
    have hm : |rad (s-t)| < Real.pi/2 := by
      by_contra! hn
      have hq := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ Real.pi/2)
        (abs_lt.mpr ⟨h₁,h₂⟩).le hn
      rw [Real.cos_abs,Real.cos_pi_div_two] at hq
      exact he.not_ge hq
    rw [abs_lt] at hm
    exact ⟨radMono.lt_iff_lt.mp (h₃.symm ▸ hm.1),radMono.lt_iff_lt.mp (h₄.symm ▸ hm.2)⟩
  · rintro ⟨h₅,h₆⟩
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨h₃ ▸ radMono h₅,h₄ ▸ radMono h₆⟩

structure Gap (a b g : ℝ) : Prop where
  left : 0 < b
  right : 0 < g
  sum : a+b+g = 180
  first : b < a
  second : g < a

lemma unitAtNorm (s : ℝ) : ‖unitAt s‖ = 1 := directionNorm _
lemma unitAtNe (s : ℝ) : unitAt s ≠ 0 := norm_pos_iff.mp (by rw [unitAtNorm]; norm_num)

lemma unitAtAdd (s t : ℝ) : unitAt (s+t) = unitAt s * unitAt t := by
  unfold unitAt rad
  rw [show (s+t)*Real.pi/180 = s*Real.pi/180+t*Real.pi/180 by ring,directionPlus]

lemma unitAtSub (s t : ℝ) : unitAt (s-t) = unitAt s / unitAt t := by
  unfold unitAt
  rw [radSub,directionSub]

lemma unitAtAngle (s : ℝ) (h : -180 < s) (h' : s ≤ 180) :
    (unitAt s).arg = rad s := by
  apply directionArg
  · have h₁ := radMono h
    rw [show rad (-180) = -Real.pi by unfold rad; ring] at h₁
    exact h₁
  · have h₂ := radMono.monotone h'
    rw [show rad 180 = Real.pi by unfold rad; ring] at h₂
    exact h₂

lemma unitCoord (x : ℂ) (u : ℝ) (h : x = (‖x‖:ℂ)*unitAt u)
    (hx : x ≠ 0) (y : ℂ) (v : ℝ) (h' : y = (‖y‖:ℂ)*unitAt v) :
    y/x = (‖y/x‖:ℂ)*unitAt (v-u) := by
  have hs : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hx).ne'
  rw [norm_div,Complex.ofReal_div,unitAtSub]
  conv_lhs => rw [h,h']
  rw [mul_div_mul_comm]

lemma pointAngles (x y : ℂ) (u v : ℝ) (hu : x = (‖x‖:ℂ)*unitAt u)
    (hv : y = (‖y‖:ℂ)*unitAt v) (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : 0 < v-u) (ha' : v-u < 180)
    (h : ‖x‖ < dist x y) (h' : ‖y‖ < dist x y) :
    ∃ b g, Gap (v-u) b g ∧
      y-x = (‖y-x‖:ℂ)*unitAt (u+180-b) ∧
      ‖x‖*sine b = ‖y‖*sine g := by
  have hz := unitCoord x u hu hx y v hv
  have hn : 0 < ‖y/x‖ := norm_pos_iff.mpr (div_ne_zero hy hx)
  have ht : 0 < rad (v-u) := by unfold rad; positivity
  have ht' : rad (v-u) < Real.pi := by
    have hi := radMono ha'
    rw [show rad 180 = Real.pi by unfold rad; ring] at hi
    exact hi
  have him : 0 < (y/x).im := by
    rw [hz]
    simp only [unitAt,direction,Complex.exp_mul_I,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.add_im,Complex.I_im,Complex.I_re,Complex.sin_ofReal_re,Complex.cos_ofReal_im,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add]
    exact mul_pos hn (Real.sin_pos_of_pos_of_lt_pi ht ht')
  obtain ⟨a,b,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_⟩ := triangleAngles (y/x) him
  have ha₁ : a = rad (v-u) := by
    rw [h₁,hz,Complex.arg_real_mul _ hn,unitAtAngle _ (by linarith) ha'.le]
  have hd : y/x-1=(y-x)/x := by rw [sub_div,div_self hx]
  have ha₂ : dist ((‖y/x‖:ℂ)*direction a) ((1:ℝ):ℂ) = dist x y / ‖x‖ := by
    rw [h₁,directionPolar,Complex.ofReal_one,dist_eq_norm,hd,norm_div,_root_.dist_comm x y,dist_eq_norm]
  have hp := norm_pos_iff.mpr hx
  obtain ⟨hb,hg⟩ := triangleOrder h₄ h₅ h₆ h₇ (by norm_num : (0:ℝ) < 1)
    hn (by rw [one_mul]; exact h₈)
    (by rw [ha₂,lt_div_iff₀ hp,one_mul]; exact h)
    (by rw [ha₂,norm_div]; exact div_lt_div_of_pos_right h' hp)
  refine ⟨deg b,deg g,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · unfold deg
    positivity
  · unfold deg
    positivity
  · rw [← degRad (v-u),← ha₁]
    unfold deg
    field_simp [Real.pi_ne_zero]
    linarith
  · rw [← degRad (v-u),← ha₁]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hb (by norm_num)) Real.pi_pos
  · rw [← degRad (v-u),← ha₁]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hg (by norm_num)) Real.pi_pos
  · have hq := directionPolar (y/x-1)
    rw [hd,norm_div,Complex.ofReal_div,div_mul_eq_mul_div] at hq
    have hpx : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [show u+180-deg b = (180-deg b)+u by ring,unitAtAdd]
    have he : rad (180-deg b) = ((y-x)/x).arg := by
      rw [radSub,radDeg,h₂,hd]
      unfold rad
      ring
    rw [unitAt,he]
    calc
      y-x = ((y-x)/x)*x := (div_mul_cancel₀ _ hx).symm
      _ = ((‖y-x‖:ℂ)*direction ((y-x)/x).arg / ‖x‖)*((‖x‖:ℂ)*unitAt u) :=
        congrArg₂ (· * ·) hq.symm hu
      _ = _ := by field_simp
  · change ‖x‖*Real.sin (rad (deg b)) = ‖y‖*Real.sin (rad (deg g))
    rw [radDeg,radDeg,h₈,norm_div]
    field_simp


-- L47_sides
lemma Gap.bounds {a b g : ℝ} (h : Gap a b g) :
    60 < a ∧ a < 180 ∧ b < 90 ∧ g < 90 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma normalGap (a b x y : ℝ) (h : Gap (b-a) x y)
    (s : ℝ) (hs : -90 < s-a ∧ s-a < 90) :
    0 < proj (unitAt (a-x)) (unitAt s) ↔ s < a+90-x := by
  have he := h.bounds
  rw [insideDual _ _ (by linarith [he.2.2.1,hs.2]) (by linarith [h.left,hs.1])]
  constructor
  · intro hi
    linarith [hi.1]
  · intro hi
    exact ⟨by linarith,by linarith [h.left,hs.1]⟩

lemma normalGapRight (a b x y : ℝ) (h : Gap (b-a) x y)
    (s : ℝ) (hs : -90 < s-b ∧ s-b < 90) :
    0 < proj (unitAt (b+y)) (unitAt s) ↔ b-90+y < s := by
  have he := h.bounds
  rw [insideDual _ _ (by linarith [h.right,hs.2]) (by linarith [he.2.2.2,hs.1])]
  constructor
  · intro hi
    linarith [hi.2]
  · intro hi
    exact ⟨by linarith [h.right,hs.2],by linarith⟩

lemma unitNeg (s : ℝ) : unitAt (s+180) = -unitAt s := by
  rw [unitAtAdd]
  have h : unitAt 180 = -1 := by
    unfold unitAt
    rw [show rad 180 = Real.pi by unfold rad; ring]
    simp [direction,Complex.exp_mul_I]
  rw [h,mul_neg_one]

lemma unitProjection (x : ℂ) (u : ℝ) (h : x = (‖x‖:ℂ)*unitAt u)
    (hx : x ≠ 0) (s : ℝ) : 0 < proj x (unitAt s) ↔ 0 < proj (unitAt u) (unitAt s) := by
  conv_lhs => rw [h,← Complex.real_smul,show ‖x‖ • unitAt u =
    ‖x‖ • unitAt u - (0:ℝ) • 0 by simp,projLin,zero_mul,sub_zero]
  exact mul_pos_iff_of_pos_left (norm_pos_iff.mpr hx)

lemma recoverPair (u v : FanSlot) (x y : ℂ)
    (hx : x = (‖x‖:ℂ)*unitAt u.angle) (hy : y = (‖y‖:ℂ)*unitAt v.angle)
    (hx' : x ≠ 0) (hy' : y ≠ 0) (h : ‖x‖ < dist x y) (h' : ‖y‖ < dist x y)
    (ha : 0 < v.angle-u.angle) (ha' : v.angle-u.angle < 180)
    (hl : 0 < u.span → 0 < proj x (unitAt u.hi) ∧ 0 < proj (x-y) (unitAt u.hi))
    (hr : 0 < v.span → 0 < proj y (unitAt v.lo) ∧ 0 < proj (y-x) (unitAt v.lo))
    (hs : 0 < u.span → -180 < u.hi-u.angle ∧ u.hi-u.angle < 180)
    (ht : 0 < v.span → -180 < v.lo-v.angle ∧ v.lo-v.angle < 180) :
    ∃ b g, FanPair u v b g := by
  obtain ⟨b,g,hgap,hcord,_⟩ := pointAngles _ _ _ _ hx hy hx' hy' ha ha' h h'
  have hn : x ≠ y := dist_pos.mp (lt_of_le_of_lt (norm_nonneg _) h)
  have hc : x-y = (‖x-y‖:ℂ)*unitAt (u.angle-b) := by
    calc
      x-y = -(y-x) := (neg_sub y x).symm
      _ = -((‖y-x‖:ℂ)*unitAt (u.angle+180-b)) := congrArg Neg.neg hcord
      _ = _ := by rw [show u.angle+180-b = u.angle-b+180 by ring,
        unitNeg,mul_neg,neg_neg,norm_sub_rev]
  have hc' : y-x = (‖y-x‖:ℂ)*unitAt (v.angle+g) := by
    rw [show v.angle+g = u.angle+180-b by linarith [hgap.sum]]; exact hcord
  refine ⟨b,g,hgap.left,hgap.right,hgap.first,hgap.second,hgap.sum,?_,?_⟩
  · intro h₁
    have hs' := (unitProjection x _ hx hx' _).mp (hl h₁).1
    rw [projSym] at hs'
    have hs'' := (insideDual _ _ (hs h₁).1 (hs h₁).2).mp hs'
    exact (normalGap _ _ _ _ hgap _ hs'').mp
      ((unitProjection _ _ hc (sub_ne_zero.mpr hn) _).mp (hl h₁).2)
  · intro h₁
    have ht' := (unitProjection y _ hy hy' _).mp (hr h₁).1
    rw [projSym] at ht'
    have ht'' := (insideDual _ _ (ht h₁).1 (ht h₁).2).mp ht'
    exact (normalGapRight _ _ _ _ hgap _ ht'').mp
      ((unitProjection _ _ hc' (sub_ne_zero.mpr hn.symm) _).mp (hr h₁).2)

lemma gapRadian {a b g : ℝ} (h : Gap a b g) :
    0 < rad b ∧ 0 < rad g ∧ rad b < rad a ∧ rad g < rad a ∧
      rad a + rad b + rad g = Real.pi := by
  refine ⟨by unfold rad; exact div_pos (mul_pos h.left Real.pi_pos) (by norm_num),
    by unfold rad; exact div_pos (mul_pos h.right Real.pi_pos) (by norm_num),
    radMono h.first,radMono h.second,?_⟩
  unfold rad
  linear_combination Real.pi / 180 * h.sum

lemma unitTriangle (u v b g r s : ℝ) (h : Gap (v-u) b g) (hr : 0 < r) (hs : 0 < s)
    (hsin : r*sine b = s*sine g) :
    let x := (r:ℂ)*unitAt u
    let y := (s:ℂ)*unitAt v
    r < dist x y ∧ s < dist x y ∧ y-x = (‖y-x‖:ℂ)*unitAt (v+g) := by
  obtain ⟨hb,hg,hb',hg',h₁⟩ := gapRadian h
  have h₂ : rad g < Real.pi := by linarith
  have hd := triangleSpoke _ _ _ _ _ hb hg hb' hg' h₁ hr hs hsin
  let x := (r:ℂ)*unitAt u
  let y := (s:ℂ)*unitAt v
  have he : y-x = ((s:ℂ)*direction (rad (v-u)) - r)*unitAt u := by
    rw [show direction (rad (v-u)) = unitAt v / unitAt u from unitAtSub v u,
      sub_mul,mul_assoc,div_mul_cancel₀ _ (unitAtNe u)]
  have hi : dist x y = dist ((s:ℂ)*direction (rad (v-u))) r := by
    rw [_root_.dist_comm,dist_eq_norm,he,norm_mul,unitAtNorm,mul_one,dist_eq_norm]
  refine ⟨hi.symm ▸ hd.1,hi.symm ▸ hd.2,?_⟩
  have h₃ := triangleVector _ _ _ _ _ hg h₂ h₁ hsin
  let k := r*Real.sin (rad (v-u))/Real.sin (rad g)
  have hk : 0 < k := div_pos (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith))) (Real.sin_pos_of_pos_of_lt_pi hg h₂)
  have h₄ : y-x = (k:ℂ)*unitAt (v+g) := by
    rw [he,h₃,show Real.pi-rad b = rad (v+g-u) by unfold rad at *; linarith]
    rw [show direction (rad (v+g-u)) = unitAt (v+g) / unitAt u from unitAtSub _ _,
      mul_assoc,div_mul_cancel₀ _ (unitAtNe u)]
  have h₅ : ‖y-x‖ = k := by
    rw [h₄,norm_mul,unitAtNorm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  rw [h₅]
  exact h₄

lemma fitsProjections (t : ℝ) (x y : FanSlot) (b g : ℝ)
    (hx : Ready t x) (hy : Ready t y) (h : Fit x y b g) :
    (∀ s, x.lo ≤ s → s ≤ x.hi → 0 < proj (unitAt (x.angle-b)) (unitAt s)) ∧
    (∀ s, y.lo ≤ s → s ≤ y.hi → 0 < proj (unitAt (y.angle+g)) (unitAt s)) := by
  obtain ⟨hb,hg,h₁,h₂,h₃,h₄,h₅⟩ := h
  have hgap : Gap (y.angle-x.angle) b g := ⟨hb,hg,h₃,h₁,h₂⟩
  constructor
  · intro s hs hs'
    exact (normalGap _ _ _ _ hgap _ ⟨by linarith [((hx.2.2).2.2).1],
      by linarith [((hx.2.2).2.2).2.1]⟩).mpr (by linarith)
  · intro s hs hs'
    exact (normalGapRight _ _ _ _ hgap _ ⟨by linarith [((hy.2.2).2.2).1],
      by linarith [((hy.2.2).2.2).2.1]⟩).mpr (by linarith)


-- L48_frame
def Bearing (e x : ℂ) (a : ℝ) : Prop :=
  x/e = (‖x/e‖:ℂ) * unitAt a

lemma shiftBearing {e x : ℂ} {a t : ℝ} (h : Bearing e x a) (he : e ≠ 0) :
    Bearing (e*unitAt t) x (a-t) := by
  unfold Bearing at h ⊢
  rw [show x/(e*unitAt t) = x/e / unitAt t by simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm],
    norm_div,unitAtNorm,div_one,unitAtSub]
  conv_lhs => rw [h]
  ring

lemma bearingArg {e x : ℂ} {a : ℝ} (h : Bearing e x a) (hx : x ≠ 0) (he : e ≠ 0)
    (ha : -180 < a) (ha' : a ≤ 180) : (x/e).arg = rad a := by
  unfold Bearing at h
  rw [h,Complex.arg_real_mul _ (norm_pos_iff.mpr (div_ne_zero hx he)),unitAtAngle _ ha ha']

lemma bearingOrder {e x y : ℂ} {a b : ℝ} (he : e ≠ 0)
    (hx : Bearing e x a) (hy : Bearing e y b) (h : 0 ≤ b-a) (h' : b-a < 180) :
    0 ≤ area x y := by
  have hθ : 0 ≤ area (x/e) (y/e) := by
    unfold Bearing at hx hy
    rw [hx,hy]
    have hu : 0 ≤ area (unitAt a) (unitAt b) := by
      have hp : 0 ≤ rad (b-a) := by rw [← show rad 0 = 0 by simp [rad]]; exact radMono.monotone h
      have hp' := radMono h'
      rw [show rad 180 = Real.pi by unfold rad; ring] at hp'
      have H : area (unitAt a) (unitAt b) = Real.sin (rad (b-a)) := by
        rw [radSub,Real.sin_sub]
        simp [area,unitAt,direction,Complex.exp_mul_I,Complex.mul_re,Complex.mul_im,Complex.sin_ofReal_re,Complex.cos_ofReal_re]
        ring
      rw [H]
      exact Real.sin_nonneg_of_mem_Icc ⟨hp,hp'.le⟩
    have hv : area ((‖x/e‖:ℂ)*unitAt a) ((‖y/e‖:ℂ)*unitAt b) =
        ‖x/e‖*‖y/e‖*area (unitAt a) (unitAt b) := by
      simp [area,Complex.mul_re,Complex.mul_im]
      ring
    rw [hv]
    exact mul_nonneg (by positivity) hu
  rw [areaDiv _ _ _ he] at hθ
  rwa [le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr he)),zero_mul] at hθ

lemma sectorBearing (x e : ℂ) (t : ℝ) (hx : x ≠ 0) (he : e ≠ 0)
    (ht : 0 < t) (ht' : t < 180)
    (h₁ : 0 ≤ area e x) (h₂ : 0 ≤ area x (e*unitAt t)) :
    ∃ a, 0 ≤ a ∧ a ≤ t ∧ Bearing e x a := by
  have hn : 0 < ‖e‖^2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  have hd : 0 ≤ area (e/e) (x/e) := by
    rw [areaDiv _ _ _ he]
    exact div_nonneg h₁ hn.le
  have hd' : 0 ≤ area (x/e) ((e*unitAt t)/e) := by
    rw [areaDiv _ _ _ he]
    exact div_nonneg h₂ hn.le
  rw [div_self he] at hd
  rw [mul_div_cancel_left₀ _ he,areaArg,unitAtNorm,unitAtAngle _ (by linarith) ht'.le] at hd'
  have ha : 0 ≤ (x/e).arg := Complex.arg_nonneg_iff.mpr (by simpa [area] using hd)
  have hb : (x/e).arg ≤ rad t := by
    by_contra! h
    have he' : -Real.pi < rad t - (x/e).arg := by
      have h₃ : 0 < rad t := by unfold rad; positivity
      linarith [Complex.arg_le_pi (x/e)]
    have h₄ := Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h) he'
    exact hd'.not_gt (mul_neg_of_pos_of_neg (mul_pos (norm_pos_iff.mpr (div_ne_zero hx he)) zero_lt_one) h₄)
  refine ⟨deg (x/e).arg,?_,?_,?_⟩
  · unfold deg
    positivity
  · exact radMono.le_iff_le.mp (by rw [radDeg]; exact hb)
  · unfold Bearing unitAt
    rw [radDeg,directionPolar]

lemma projDiv (x y e : ℂ) (he : e ≠ 0) :
    proj (x/e) (y/e) = proj x y / ‖e‖^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  have hn := Complex.normSq_pos.mpr he
  simp only [proj,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.div_re,Complex.div_im]
  field_simp [hn.ne']
  rw [Complex.normSq_apply]
  ring

lemma bearingProj {e x y : ℂ} {a : ℝ} (he : e ≠ 0) (hy : y ≠ 0) (h : Bearing e y a) :
    0 < proj x y ↔ 0 < proj (x/e) (unitAt a) := by
  have hx : 0 < ‖e‖^2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  have hn : 0 < ‖y/e‖ := norm_pos_iff.mpr (div_ne_zero hy he)
  rw [← div_pos_iff_of_pos_right hx,← projDiv _ _ _ he]
  unfold Bearing at h
  rw [h,projSym,← Complex.real_smul,show ‖y/e‖ • unitAt a =
    ‖y/e‖ • unitAt a - (0:ℝ) • 0 by simp,projLin,zero_mul,sub_zero,projSym]
  exact mul_pos_iff_of_pos_left hn


-- L49_mark
noncomputable def nextList (G : SimpleGraph V) (r v : V) : List V := by
  classical
  exact ((G.neighborFinset v).erase r).toList

def Marked (G : SimpleGraph V) (r v : V) (z : Shape) : Prop :=
  ∃ f : V → Shape, f v = z ∧
    ∀ x, Below G r v x → ∃ l, (children G r f x).Perm l ∧ Grow l (f x)

lemma nextMember (r v w : V) : w ∈ nextList G r v ↔ G.Adj v w ∧ w ≠ r := by
  classical
  simp [nextList,and_comm]

lemma nextChildren (ht : G.IsTree) (f : V → Shape) {r v : V} (hr : G.Adj r v) :
    children G r f v = (nextList G r v).map f := by
  classical
  unfold children nextList
  apply congrArg (fun s : Finset V => s.toList.map f)
  ext w
  simp only [Finset.mem_filter,Finset.mem_erase,mem_neighborFinset]
  constructor
  · rintro ⟨h,hd⟩
    exact ⟨by intro e; subst w; simp at hd,h⟩
  · rintro ⟨h,hw⟩
    refine ⟨hw,?_⟩
    rw [G.dist_comm (u := r) (v := v),G.dist_comm (u := r) (v := w)]
    rcases sideAlternative ht hw r with he|he
    · exact (h (uniqueStep ht hw he hr.symm (by rw [G.dist_self,dist_eq_one_iff_adj.mpr hr.symm]; decide))).elim
    · exact he

open Classical in
lemma rootChildren (r : V) (f : V → Shape) :
    children G r f r = (G.neighborFinset r).toList.map f := by
  classical
  unfold children
  have h₁ : (G.neighborFinset r).filter (fun u => G.dist r r < G.dist r u) = G.neighborFinset r := by
    apply Finset.filter_eq_self.mpr
    intro w hw
    rw [G.dist_self,dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset r w).mp hw)]
    decide
  rw [h₁]

lemma inheritChildren (ht : G.IsTree) (f : V → Shape) {r v x : V}
    (hr : G.Adj r v) (hx : Below G r v x) (hne : x ≠ v) :
    children G r f x = children G v f x := by
  classical
  unfold children
  apply congrArg (fun s : Finset V => s.toList.map f)
  ext y
  simp only [Finset.mem_filter,mem_neighborFinset]
  constructor
  · rintro ⟨hy,hd⟩
    have h₁ := belowStep hr hx
    have h₂ := ht.connected.dist_triangle (u := r) (v := v) (w := y)
    rw [dist_eq_one_iff_adj.mpr hr] at h₂
    exact ⟨hy,by omega⟩
  · rintro ⟨hy,hd⟩
    exact ⟨hy,childSide.mpr (sameSide ht hy hr.symm (childSide.mp hd) hne.symm)⟩

lemma mergeLabels (ht : G.IsTree) (r : V) (z : Shape) (g : V → V → Shape) :
    ∃ f : V → Shape, f r = z ∧ ∀ w, G.Adj r w → ∀ x, Below G r w x → f x = g w x := by
  classical
  let f := fun x => if h : x ≠ r then g (rootPartition ht r x h).choose x else z
  refine ⟨f,by simp [f],?_⟩
  intro w hw x hx
  have hn : x ≠ r := by
    intro e
    subst x
    unfold Below at hx
    simp at hx
  have he := (rootPartition ht r x hn).choose_spec.2 w ⟨hw,hx⟩
  simp [f,hn,he]

lemma sameChildren (ht : G.IsTree) {r v x : V} (hr : G.Adj r v)
    (hx : Below G r v x) (f g : V → Shape) (he : ∀ y, Below G r v y → f y = g y) :
    children G r f x = children G r g x := by
  classical
  unfold children
  apply List.map_congr_left
  intro y hy
  have h := Finset.mem_filter.mp (Finset.mem_toList.mp hy)
  exact he y (internalTip ht ⟨(G.mem_neighborFinset _ _).mp h.1,hx,childSide.mp h.2⟩)

lemma markJoin (ht : G.IsTree) {r v : V} (hr : G.Adj r v) (z : Shape)
    (f : V → Shape) (hf : ∀ w ∈ nextList G r v, Marked G v w (f w))
    (l : List Shape) (hl : ((nextList G r v).map f).Perm l) (hg : Grow l z) :
    Marked G r v z := by
  classical
  have h₁ : ∀ w : V, ∃ g : V → Shape, w ∈ nextList G r v → g w = f w ∧
      ∀ x, Below G v w x → ∃ s, (children G v g x).Perm s ∧ Grow s (g x) := by
    intro w
    by_cases hw : w ∈ nextList G r v
    · obtain ⟨g,hg',hg''⟩ := hf w hw
      exact ⟨g,fun _ => ⟨hg',hg''⟩⟩
    · exact ⟨f,fun h => (hw h).elim⟩
  choose g hg' using h₁
  obtain ⟨u,hu,hu'⟩ := mergeLabels ht v z g
  refine ⟨u,hu,?_⟩
  intro x hx
  by_cases h : x = v
  · subst x
    rw [nextChildren ht _ hr,hu]
    have he : (nextList G r v).map u = (nextList G r v).map f := by
      apply List.map_congr_left
      intro w hw
      have hw' := (nextMember _ _ _).mp hw
      have hq : Below G v w w := by
        unfold Below
        rw [G.dist_self,dist_eq_one_iff_adj.mpr hw'.1]
        decide
      exact (hu' w hw'.1 w hq).trans (hg' w hw).1
    rw [he]
    exact ⟨l,hl,hg⟩
  obtain ⟨w,⟨hw,hw'⟩,_⟩ := rootPartition ht v x h
  have hm : w ∈ nextList G r v := (nextMember _ _ _).mpr ⟨hw,by
    intro e
    subst w
    exact (belowEquiv ht hr).mp hx hw'⟩
  obtain ⟨s,hs,hs'⟩ := (hg' w hm).2 x hw'
  rw [inheritChildren ht _ hr hx h,sameChildren ht hw hw' _ _ (hu' w hw),hu' w hw x hw']
  exact ⟨s,hs,hs'⟩

lemma markValid {r v : V} {s : Shape} (h : Marked G r v s) (hr : G.Adj r v)
    (ht : G.IsTree) : s.valid := by
  classical
  obtain ⟨f,rfl,hf⟩ := h
  have h₁ : ∀ x, Below G r v x → (f x).valid := by
    let rank := fun x => (Finset.univ.filter fun y => G.dist r x < G.dist r y).card
    intro x
    induction x using (measure rank).wf.induction with
    | h x ih =>
      intro hx
      obtain ⟨l,hl,hg⟩ := hf x hx
      apply growValid hg
      intro t ht'
      obtain ⟨y,hy,hd,rfl⟩ := (childMember r f x t).mp (hl.mem_iff.mpr ht')
      apply ih y _ (internalTip ht ⟨hy,hx,childSide.mp hd⟩)
      apply Finset.card_lt_card
      refine ⟨?_,?_⟩
      · intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.trans (Finset.mem_filter.mp hz).2⟩
      · intro h
        exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
          ⟨Finset.mem_univ y,hd⟩))).2
  apply h₁
  unfold Below
  rw [G.dist_self,dist_eq_one_iff_adj.mpr hr]
  decide

open Classical in
def MarkedRoot (G : SimpleGraph V) : Prop :=
  ∃ (r : V) (f : V → Shape), Center ((G.neighborFinset r).toList.map f) ∧
    ∀ v, G.Adj r v → Marked G r v (f v)

theorem markEquiv (ht : G.IsTree) : Recognized G ↔ MarkedRoot G := by
  classical
  constructor
  · rintro ⟨r,f,h,hf⟩
    rw [rootChildren] at h
    refine ⟨r,f,h,fun v _ => ⟨f,rfl,fun x hx => hf x ?_⟩⟩
    intro he
    subst x
    unfold Below at hx
    simp at hx
  · rintro ⟨r,f,h,hf⟩
    have h₁ : ∀ v, ∃ g : V → Shape, G.Adj r v → g v = f v ∧
        ∀ x, Below G r v x → ∃ s, (children G r g x).Perm s ∧ Grow s (g x) := by
      intro v
      by_cases hv : G.Adj r v
      · obtain ⟨g,hg,hg'⟩ := hf v hv
        exact ⟨g,fun _ => ⟨hg,hg'⟩⟩
      · exact ⟨f,fun he => (hv he).elim⟩
    choose g hg using h₁
    obtain ⟨u,_,hu⟩ := mergeLabels ht r .a g
    refine ⟨r,u,?_,?_⟩
    · rw [rootChildren]
      have he : (G.neighborFinset r).toList.map u = (G.neighborFinset r).toList.map f := by
        apply List.map_congr_left
        intro v hv
        have hv' := (G.mem_neighborFinset r _).mp (Finset.mem_toList.mp hv)
        have hq : Below G r v v := by
          unfold Below
          rw [G.dist_self,dist_eq_one_iff_adj.mpr hv']
          decide
        exact (hu v hv' v hq).trans (hg v hv').1
      rwa [he]
    · intro x hx
      obtain ⟨v,⟨hv,hv'⟩,_⟩ := rootPartition ht r x hx
      rw [sameChildren ht hv hv' u (g v) (hu v hv),hu v hv x hv']
      exact (hg v hv).2 x hv'


-- L50_window
def Window (G : SimpleGraph V) (p : V → ℂ) (r v : V) (e : ℂ) (t : ℝ) : Prop :=
  e ≠ 0 ∧ 0 < t ∧ t < 180 ∧
  ∀ a b, Internal G r v a b → ∃ s, 0 ≤ s ∧ s ≤ t ∧ Bearing e (p b-p a) s

lemma childInternal (ht : G.IsTree) {r v w a b : V} (hr : G.Adj r v) (hw : G.Adj v w)
    (hne : w ≠ r) (h : Internal G v w a b) : Internal G r v a b := by
  have he : v ≠ a := by
    intro he
    subst a
    have h₁ := h.2.1
    unfold Below at h₁
    simp at h₁
  exact ⟨h.1,nestedSide ht hr hw hne h.2.1,sameSide ht h.1 hr.symm h.2.2 he⟩

lemma basicBearing (x e : ℂ) : Bearing e x (deg (x/e).arg) := by
  unfold Bearing unitAt
  rw [radDeg,directionPolar]

lemma radMax : rad 180 = Real.pi := by unfold rad; ring

lemma openWindow {p : V → ℂ} {r v : V} (hp : Greedy G p) (hr : G.Adj r v)
    (h : IsOpenBranch G p r v) : ∃ e t, Window G p r v e t := by
  obtain ⟨l,u,_,hlu,_,hw,h₁⟩ := h
  have he := sub_ne_zero.mpr ((greedyInj hp).ne hr.ne.symm)
  have hd : deg u-deg l < 180 := by
    apply radMono.lt_iff_lt.mp
    rw [radSub,radDeg,radDeg,radMax]
    exact hw
  have hd' : 0 ≤ deg u-deg l := by
    apply sub_nonneg.mpr
    exact radMono.le_iff_le.mp (by rw [radDeg,radDeg]; exact hlu)
  obtain ⟨t,ht,h₃⟩ := exists_between hd
  refine ⟨_,t,mul_ne_zero he (unitAtNe (deg l)),hd'.trans_lt ht,h₃,?_⟩
  intro a b hab
  obtain ⟨ha,hb⟩ := h₁ a b hab
  refine ⟨deg (turn p r v a b)-deg l,sub_nonneg.mpr (radMono.le_iff_le.mp
    (by rw [radDeg,radDeg]; exact ha)),?_,shiftBearing (basicBearing _ _) he⟩
  exact (sub_le_sub_right (radMono.le_iff_le.mp (by rw [radDeg,radDeg]; exact hb)) _).trans ht.le

lemma windowFirst (ht : G.IsTree) {r v w : V} (hr : G.Adj r v) (hw : G.Adj v w)
    (hne : w ≠ r) : Internal G r v v w := by
  have hv : Below G r v v := by
    unfold Below
    rw [G.dist_self,dist_eq_one_iff_adj.mpr hr]
    decide
  exact ⟨hw,hv,differentSides ht hr.symm hw hne.symm (by
    unfold Below
    rw [G.dist_self,dist_eq_one_iff_adj.mpr hr.symm]
    decide)⟩

lemma relativeTurn {e x y : ℂ} {a b : ℝ} (he : e ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Bearing e x a) (h' : Bearing e y b)
    (h₁ : -180 < a-b) (h₂ : a-b < 180) : (x/y).arg = rad (a-b) := by
  have he' : x/y = (x/e)/(y/e) := by field_simp
  have h₃ := unitCoord _ _ h' (div_ne_zero hy he) _ _ h
  rw [he',h₃,Complex.arg_real_mul _ (norm_pos_iff.mpr
    (div_ne_zero (div_ne_zero hx he) (div_ne_zero hy he))),unitAtAngle _ h₁ h₂.le]

lemma childOpen (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {r v w : V} (hr : G.Adj r v) (hw : G.Adj v w) (hne : w ≠ r)
    {e : ℂ} {t : ℝ} (h : Window G p r v e t) :
    IsOpenBranch G p v w := by
  obtain ⟨he,ht₁,ht₂,h₁⟩ := h
  obtain ⟨s,hs,hs',hb⟩ := h₁ v w (windowFirst ht hr hw hne)
  refine ⟨rad (0-s),rad (t-s),?_,radMono.monotone (by linarith),?_,?_,?_⟩
  · rw [← radMax,← show rad (-180) = -rad 180 by unfold rad; ring]
    exact radMono (by linarith)
  · rw [← radMax]
    exact radMono (by linarith)
  · rw [← radSub,← radMax]
    exact radMono (by linarith)
  · intro a b hab
    obtain ⟨u,hu,hu',hu''⟩ := h₁ _ _ (childInternal ht hr hw hne hab)
    unfold turn
    rw [relativeTurn he (sub_ne_zero.mpr ((greedyInj hp).ne hab.1.ne.symm))
      (sub_ne_zero.mpr ((greedyInj hp).ne hw.ne.symm)) hu'' hb (by linarith) (by linarith)]
    exact ⟨radMono.monotone (by linarith),radMono.monotone (by linarith)⟩

lemma bearingBase (e : ℂ) (he : e ≠ 0) : Bearing e e 0 := by
  simp [Bearing,he,unitAt,direction,rad]

lemma supportBearing (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {r v w : V} (hr : G.Adj r v) (hw : G.Adj v w) (hne : w ≠ r)
    {e : ℂ} {t : ℝ} (h : Window G p r v e t) {q : ℂ} (hq : Apex G p v w q) :
    ∃ a, 0 ≤ a ∧ a ≤ t ∧ Bearing e (q-p v) a := by
  obtain ⟨he,ht₁,ht₂,h₁⟩ := h
  have hb : Bearing e (e*unitAt t) t := by
    simp [Bearing,he,unitAtNorm]
  have hm : ∀ a b, Internal G r v a b →
      0 ≤ area e (p b-p a) ∧ 0 ≤ area (p b-p a) (e*unitAt t) := by
    intro a b hab
    obtain ⟨s,hs,hs',hs''⟩ := h₁ a b hab
    exact ⟨bearingOrder he (bearingBase e he) hs'' (by linarith) (by linarith),
      bearingOrder he hs'' hb (by linarith) (by linarith)⟩
  have h₂ : 0 ≤ area e (q-p w) := by
    rw [areaDirection]
    exact hq.2.2 _ (fun a b hab => by rw [← areaDirection]; exact (hm a b
      (childInternal ht hr hw hne hab)).1)
  have h₃ : 0 ≤ area (q-p w) (e*unitAt t) := by
    have hi : ∀ x, area x (e*unitAt t) = proj x (-(Complex.I*(e*unitAt t))) := by
      intro x
      simp [area,proj,Complex.mul_re,Complex.mul_im]
      ring
      simp
    rw [hi]
    exact hq.2.2 _ (fun a b hab => by rw [← hi]; exact (hm a b
      (childInternal ht hr hw hne hab)).2)
  have h₄ := hm v w (windowFirst ht hr hw hne)
  have hn : q-p v ≠ 0 := by
    intro h
    have h' := hq.1.1
    rw [sub_eq_zero.mp h,_root_.dist_self] at h'
    exact h'.not_ge dist_nonneg
  apply sectorBearing _ _ _ hn he ht₁ ht₂
  · simp [area] at h₂ h₄ ⊢
    linarith [h₄.1]
  · simp [area] at h₃ h₄ ⊢
    linarith [h₄.2]


-- L51_slot
structure ChildSlot (G : SimpleGraph V) (p : V → ℂ) (v w : V) (e : ℂ) (t : ℝ) where
  label : Shape
  apex : ℂ
  slot : FanSlot
  marked : Marked G v w label
  valid : label.valid
  span : slot.span = required label
  facing : Apex G p v w apex
  bearing : Bearing e (apex-p v) slot.angle
  within : FanWithin t slot
  lo : 0 < slot.span → ∃ a b, Internal G v w a b ∧ Bearing e (p b-p a) slot.lo
  hi : 0 < slot.span → ∃ a b, Internal G v w a b ∧ Bearing e (p b-p a) slot.hi

lemma getSlot (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {r v w : V} (hr : G.Adj r v) (hw : G.Adj v w) (hne : w ≠ r)
    {e : ℂ} {t : ℝ} (h : Window G p r v e t)
    (ih : ∀ e t, Window G p v w e t → ∃ s, Marked G v w s ∧ WidthOK s t) :
    Nonempty (ChildSlot G p v w e t) := by
  classical
  obtain ⟨q,hq⟩ := openApex ht hp hw (childOpen ht hp hr hw hne h)
  obtain ⟨a,ha,ha',ha''⟩ := supportBearing ht hp hr hw hne h hq
  let T := Finset.univ.filter (fun i : V × V => Internal G v w i.1 i.2)
  have hm : ∀ i : V × V, i ∈ T → ∃ z, 0 ≤ z ∧ z ≤ t ∧ Bearing e (p i.2-p i.1) z :=
    fun i hi => h.2.2.2 _ _ (childInternal ht hr hw hne (Finset.mem_filter.mp hi).2)
  by_cases hT : T.Nonempty
  · let f := fun i => if hi : i ∈ T then (hm i hi).choose else 0
    have hf (i : V × V) (hi : i ∈ T) : 0 ≤ f i ∧ f i ≤ t ∧ Bearing e (p i.2-p i.1) (f i) := by
      simpa [f,hi] using (hm i hi).choose_spec
    obtain ⟨i,hi,h₁⟩ := Finset.exists_min_image T f hT
    obtain ⟨j,hj,h₂⟩ := Finset.exists_max_image T f hT
    have hd := h₁ _ hj
    have ht' := h.2.2.1
    have h₃ := (hf i hi).1
    have h₄ := (hf j hj).2.1
    let k := if f i = f j then (1:ℝ) else f j-f i
    have hk : 0 < k ∧ k < 180 ∧ f j-f i ≤ k := by
      unfold k
      split
      · exact ⟨by linarith,by linarith,by linarith⟩
      · exact ⟨sub_pos.mpr (lt_of_le_of_ne hd ‹f i ≠ f j›),by linarith,le_rfl⟩
    have hwin : Window G p v w (e*unitAt (f i)) k := by
      refine ⟨mul_ne_zero h.1 (unitAtNe _),hk.1,hk.2.1,?_⟩
      intro b c hh
      have hbc : (b,c) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
      exact ⟨f (b,c)-f i,sub_nonneg.mpr (h₁ _ hbc),
        (sub_le_sub_right (h₂ _ hbc) _).trans hk.2.2,shiftBearing (hf _ hbc).2.2 h.1⟩
    obtain ⟨z,hz,hz'⟩ := ih _ _ hwin
    have hv := markValid hz hw ht
    have hpos : 0 ≤ required z := by
      rcases labelWidth z hv with he|he
      · exact he.ge
      · linarith [he.1]
    refine ⟨⟨z,q,⟨a,f i,f j,required z⟩,hz,hv,rfl,hq,ha'',⟨ha,ha',hpos,?_⟩,?_,?_⟩⟩
    · intro hp'
      have hn : z ≠ .a := by intro e; subst z; rw [requiredA] at hp'; exact lt_irrefl _ hp'
      have hs := hz'.2.resolve_left hn
      have hne' : f i ≠ f j := by
        intro he
        simp [k,he] at hs
        rcases labelWidth z hv with he'|he'
        · linarith
        · linarith [he'.1]
      exact ⟨h₃,h₄,by simpa [k,hne'] using hs⟩
    · exact fun _ => ⟨i.1,i.2,(Finset.mem_filter.mp hi).2,(hf _ hi).2.2⟩
    · exact fun _ => ⟨j.1,j.2,(Finset.mem_filter.mp hj).2,(hf _ hj).2.2⟩
  · have hwin : Window G p v w e 1 := by
      refine ⟨h.1,by norm_num,by norm_num,?_⟩
      intro b c hh
      exact (hT ⟨(b,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩).elim
    obtain ⟨z,hz,hz'⟩ := ih _ _ hwin
    have hv := markValid hz hw ht
    have hs : required z = 0 := by
      rcases hz'.2 with he|he
      · rw [he,requiredA]
      · rcases labelWidth z hv with he'|he'
        · exact he'
        · linarith [he'.1]
    refine ⟨⟨z,q,⟨a,0,0,0⟩,hz,hv,hs.symm,hq,ha'',⟨ha,ha',le_rfl,?_⟩,?_,?_⟩⟩
    all_goals intro h'; exact (lt_irrefl _ h').elim

lemma facingRoot (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {v w : V} (hw : G.Adj v w) : Facing G p v w (p v) := by
  have hp' := (cutCriterion ht p).mp hp
  have hv : Below G w v v := by
    unfold Below
    rw [G.dist_self,dist_eq_one_iff_adj.mpr hw.symm]
    decide
  exact ⟨hp' _ _ _ hw hv,fun _ _ h => hp' _ _ _ h.1 h.2.2⟩

lemma ChildSlot.ne {p : V → ℂ} {v w : V} {e : ℂ} {t : ℝ}
    (x : ChildSlot G p v w e t) : x.apex - p v ≠ 0 := by
  intro he
  have h := x.facing.1.1
  rw [sub_eq_zero.mp he,_root_.dist_self] at h
  exact h.not_ge dist_nonneg

lemma slotDistances (ht : G.IsTree) {p : V → ℂ} {v u w : V}
    (hu : G.Adj v u) (hw : G.Adj v w) (hne : u ≠ w)
    {e : ℂ} {t : ℝ} (he : e ≠ 0)
    (x : ChildSlot G p v u e t) (y : ChildSlot G p v w e t) :
    ‖(x.apex-p v)/e‖ < dist ((x.apex-p v)/e) ((y.apex-p v)/e) ∧
    ‖(y.apex-p v)/e‖ < dist ((x.apex-p v)/e) ((y.apex-p v)/e) := by
  obtain ⟨h₁,h₂⟩ := apexDistance ht hu hw hne x.facing y.facing
  rw [dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,norm_div,norm_div]
  rw [dist_eq_norm,dist_eq_norm,norm_sub_rev (p v)] at h₁ h₂
  exact ⟨div_lt_div_of_pos_right h₂ (norm_pos_iff.mpr he),
    div_lt_div_of_pos_right h₁ (norm_pos_iff.mpr he)⟩

lemma slotNormal (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {v u w : V} (hu : G.Adj v u) (hw : G.Adj v w) (hne : u ≠ w)
    {e : ℂ} {t : ℝ} (he : e ≠ 0)
    (x : ChildSlot G p v u e t) (y : ChildSlot G p v w e t)
    (s : ℝ) (h : ∃ a b, Internal G v u a b ∧ Bearing e (p b-p a) s) :
    0 < proj ((x.apex-p v)/e) (unitAt s) ∧
      0 < proj ((x.apex-p v)/e - (y.apex-p v)/e) (unitAt s) := by
  obtain ⟨a,b,hab,hb⟩ := h
  have hn := sub_ne_zero.mpr ((greedyInj hp).ne hab.1.ne.symm)
  have h₁ := (x.facing.2.1 _ (facingRoot ht hp hu)).2 a b hab
  have h₂ := (x.facing.2.1 _ (apexFacing ht hw hu hne.symm y.facing)).2 a b hab
  rw [← sub_div,sub_sub_sub_cancel_right]
  exact ⟨(bearingProj he hn hb).mp h₁,(bearingProj he hn hb).mp h₂⟩

lemma slotPair (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {v u w : V} (hu : G.Adj v u) (hw : G.Adj v w) (hne : u ≠ w)
    {e : ℂ} {t : ℝ} (he : e ≠ 0) (ht' : t < 180)
    (x : ChildSlot G p v u e t) (y : ChildSlot G p v w e t)
    (h : x.slot.angle < y.slot.angle) :
    ∃ b g, FanPair x.slot y.slot b g := by
  obtain ⟨h₁,h₂⟩ := slotDistances ht hu hw hne he x y
  apply recoverPair _ _ _ _ x.bearing y.bearing (div_ne_zero x.ne he) (div_ne_zero y.ne he)
    h₁ h₂ (sub_pos.mpr h) (by linarith [x.within.1,y.within.2.1])
    (fun h => slotNormal ht hp hu hw hne he x y _ (x.hi h))
    (fun h => slotNormal ht hp hw hu hne.symm he y x _ (y.lo h))
  · intro hp'
    obtain ⟨h₃,h₄,h₅⟩ := x.within.2.2.2 hp'
    exact ⟨by linarith [x.within.2.1],by linarith [x.within.1]⟩
  · intro hp'
    obtain ⟨h₃,h₄,h₅⟩ := y.within.2.2.2 hp'
    exact ⟨by linarith [y.within.2.1],by linarith [y.within.1]⟩


-- L52_branchUpper
lemma strictSorted {I : Type} (u : List I) (f : I → ℝ) (h₁ : u.Nodup)
    (h : u.Pairwise (fun x y => f x ≤ f y))
    (h₂ : ∀ x ∈ u, ∀ y ∈ u, x ≠ y → f x ≠ f y) :
    u.Pairwise (fun x y => f x < f y) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    obtain ⟨hx,hx'⟩ := List.nodup_cons.mp h₁
    obtain ⟨ha,ha'⟩ := List.pairwise_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun y hy => lt_of_le_of_ne (ha _ hy)
      (h₂ x (by simp) y (by simp [hy]) (fun e => hx (e.symm ▸ hy))),
      ih hx' ha' (fun a ha b hb => h₂ a (by simp [ha]) b (by simp [hb]))⟩

lemma sortedSpokes {I : Type} (l : List I) (f : I → ℝ) (hn : l.Nodup)
    (he : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → f x ≠ f y) :
    ∃ u, l.Perm u ∧ u.Pairwise (fun x y => f x < f y) := by
  classical
  let u := l.mergeSort (fun x y => decide (f x ≤ f y))
  have hp : u.Perm l := List.mergeSort_perm _ _
  have h : u.Pairwise (fun x y => f x ≤ f y) := by
    simpa [u] using (List.pairwise_mergeSort (le := fun x y => decide (f x ≤ f y))
      (fun _ _ _ h₁ h₂ => by simp at h₁ h₂ ⊢; exact h₁.trans h₂)
      (fun x y => by simpa using le_total (f x) (f y)) l)
  refine ⟨u,hp.symm,?_⟩
  have h₁ := hp.nodup_iff.mpr hn
  have h₂ : ∀ x ∈ u, ∀ y ∈ u, x ≠ y → f x ≠ f y :=
    fun x hx y hy => he x (hp.mem_iff.mp hx) y (hp.mem_iff.mp hy)
  exact strictSorted u f h₁ h h₂

lemma spokeDistinct {x y : ℂ} {a b : ℝ}
    (hx : x = (‖x‖:ℂ)*unitAt a) (hy : y = (‖y‖:ℂ)*unitAt b)
    (h₁ : ‖x‖ < dist x y) (h₂ : ‖y‖ < dist x y) : a ≠ b := by
  intro e
  subst b
  have hd : dist x y = |‖x‖-‖y‖| := by
    rw [dist_eq_norm]
    conv_lhs => rw [hx,hy,← sub_mul,norm_mul,unitAtNorm,mul_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  rw [hd] at h₁ h₂
  rcases le_total ‖x‖ ‖y‖ with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at h₂
    linarith [norm_nonneg x]
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at h₁
    linarith [norm_nonneg y]

lemma fanLabels {I : Type} (l : List I) (t : ℝ) (ht : 0 < t) (ht' : t < 180)
    (f : I → Shape) (g : I → FanSlot) (hv : ∀ x, (f x).valid)
    (hs : ∀ x, (g x).span = required (f x)) (hw : ∀ x, FanWithin t (g x))
    (h : ∀ x y, (g x).angle < (g y).angle → ∃ b c, FanPair (g x) (g y) b c)
    (hl : l.Pairwise (fun x y => (g x).angle < (g y).angle)) : LocalClass (l.map f) t := by
  match l with
  | [] => exact ⟨_,_,List.Perm.refl _,Grow.leaf,ht.le,Or.inl rfl⟩
  | [x] =>
    refine ⟨_,_,List.Perm.refl _,Grow.unary (f x),ht.le,?_⟩
    by_cases he : f x = .a
    · exact Or.inl he
    · rw [← hs]
      exact Or.inr (fanLimit t _ (hw x) ((hs x).symm ▸ positiveWidth _ (hv x) he))
  | [x,y] =>
    obtain ⟨b,c,h₁⟩ := h x y ((List.pairwise_cons.mp hl).1 y (by simp))
    exact joinTwo t ht' _ _ (hv x) (hv y) _ _ _ _ (hs x) (hs y) (hw x) (hw y) h₁
  | [x,y,z] =>
    obtain ⟨b,c,h₁⟩ := h x y ((List.pairwise_cons.mp hl).1 y (by simp))
    obtain ⟨d,e,h₂⟩ := h y z ((List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1 z (by simp))
    exact joinThree t ht' _ _ _ (hv x) (hv y) (hv z) _ _ _ _ _ _ _ (hs x) (hs y) (hs z)
      (hw x) (hw y) (hw z) h₁ h₂
  | x::y::z::a::l =>
    obtain ⟨b,c,h₁⟩ := h x y ((List.pairwise_cons.mp hl).1 y (by simp))
    have hl₁ := (List.pairwise_cons.mp hl).2
    obtain ⟨d,e,h₂⟩ := h y z ((List.pairwise_cons.mp hl₁).1 z (by simp))
    obtain ⟨i,j,h₃⟩ := h z a ((List.pairwise_cons.mp (List.pairwise_cons.mp hl₁).2).1 a (by simp))
    linarith [(fanGap _ _ _ _ h₁).1,(fanGap _ _ _ _ h₂).1,(fanGap _ _ _ _ h₃).1,
      (hw x).1,(hw a).2.1]

theorem markUpper (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {r v : V} (hr : G.Adj r v) {e : ℂ} {t : ℝ} (h : Window G p r v e t) :
    ∃ s, Marked G r v s ∧ WidthOK s t := by
  classical
  let rank := fun i : V × V => (Finset.univ.filter (Below G i.1 i.2)).card
  have hi : ∀ i : V × V, G.Adj i.1 i.2 → ∀ e t, Window G p i.1 i.2 e t →
      ∃ s, Marked G i.1 i.2 s ∧ WidthOK s t := by
    intro i
    induction i using (measure rank).wf.induction with
    | h i ih =>
      intro ha e t hwin
      let L := nextList G i.1 i.2
      let I := {w // w ∈ L}
      have hw (w : I) := (nextMember i.1 i.2 w.val).mp w.property
      have hs (w : I) : rank (i.2,w.val) < rank i := by
        apply Finset.card_lt_card
        refine ⟨?_,?_⟩
        · intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, nestedSide ht ha (hw w).1 (hw w).2
            (Finset.mem_filter.mp hz).2⟩
        · intro he
          have hx : i.2 ∈ Finset.univ.filter (Below G i.1 i.2) := by
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _,?_⟩
            unfold Below
            rw [G.dist_self,dist_eq_one_iff_adj.mpr ha]
            decide
          have hy := (Finset.mem_filter.mp (he hx)).2
          unfold Below at hy
          simp at hy
      let C := fun w : I => Classical.choice (getSlot ht hp ha (hw w).1 (hw w).2 hwin
        (ih (i.2,w.val) (hs w) (hw w).1))
      have hn : L.attach.Nodup := List.Nodup.attach (by
        unfold L nextList
        exact Finset.nodup_toList _)
      have hne : ∀ x ∈ L.attach, ∀ y ∈ L.attach, x ≠ y → (C x).slot.angle ≠ (C y).slot.angle := by
        intro x _ y _ hxy
        have hne' : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
        obtain ⟨h₁,h₂⟩ := slotDistances ht (hw x).1 (hw y).1 hne' hwin.1 (C x) (C y)
        exact spokeDistinct (C x).bearing (C y).bearing h₁ h₂
      obtain ⟨l,hl,hl'⟩ := sortedSpokes L.attach (fun x => (C x).slot.angle) hn hne
      let f := fun x : I => (C x).label
      have h₁ : LocalClass (l.map f) t := by
        apply fanLabels l t hwin.2.1 hwin.2.2.1 f (fun x => (C x).slot)
          (fun x => (C x).valid) (fun x => (C x).span) (fun x => (C x).within) _ hl'
        intro x y hxy
        have hne' : x.val ≠ y.val := by
          intro he
          have he' := Subtype.ext he
          subst y
          exact lt_irrefl _ hxy
        exact slotPair ht hp (hw x).1 (hw y).1 hne' hwin.1 hwin.2.2.1 _ _ hxy
      obtain ⟨s,u,hu,hg,hs'⟩ := h₁
      let g := fun x => if hx : x ∈ L then f ⟨x,hx⟩ else Shape.a
      have h₂ : L.map g = L.attach.map f := by
        apply Eq.trans (congrArg (List.map g) (List.attach_map_subtype_val L).symm)
        rw [List.map_map]
        apply List.map_congr_left
        intro x _
        simp [g,x.property]
      refine ⟨s,markJoin ht ha s g ?_ u ?_ hg,hs'⟩
      · intro w hw'
        simpa [g,L,hw'] using (C ⟨w,hw'⟩).marked
      · exact (h₂ ▸ ((hl.map f).trans hu) : (L.map g).Perm u)
  exact hi (r,v) hr e t h


-- L53_spoke
structure Spoke where
  point : ℂ
  angle : ℝ
  lo : ℝ
  hi : ℝ

def SpokeValid (x : Spoke) (z : Shape) : Prop :=
  x.point ≠ 0 ∧ x.point = (‖x.point‖:ℂ)*unitAt x.angle ∧
  x.angle-90 < x.lo ∧ x.lo ≤ x.hi ∧ x.hi < x.angle+90 ∧
  (required z = 0 ∨ required z < x.hi-x.lo)

def SpokePair (x y : Spoke) : Prop :=
  ‖x.point‖ < dist x.point y.point ∧
  0 < proj (x.point-y.point) (unitAt x.lo) ∧
  0 < proj (x.point-y.point) (unitAt x.hi)

lemma globalAngle (x : ℂ) : x = (‖x‖:ℂ) * unitAt (deg x.arg) := by
  unfold unitAt
  rw [radDeg,directionPolar]

lemma positiveAngle (x y : ℂ) (h : 0 < proj x y) :
    -90 < deg (y/x).arg ∧ deg (y/x).arg < 90 := by
  have hx : x ≠ 0 := by rintro rfl; simp [proj] at h
  have hy : y ≠ 0 := by rintro rfl; simp [proj] at h
  have he := basicBearing y x
  have h₁ := (bearingProj hx hy he).mp h
  rw [div_self hx] at h₁
  have h₂ : 0 < (y/x).re := by
    have h₃ := (div_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr h
    rw [← projDiv _ _ _ hx,div_self hx] at h₃
    rw [proj,one_mul,Complex.star_def,Complex.conj_re] at h₃
    exact h₃
  have h₄ : 0 < Real.cos (y/x).arg := by
    rw [Complex.cos_arg (div_ne_zero hy hx)]
    exact div_pos h₂ (norm_pos_iff.mpr (div_ne_zero hy hx))
  have h₅ : |(y/x).arg| < Real.pi/2 := by
    by_contra! hn
    have h₆ := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ Real.pi/2)
      (Complex.abs_arg_le_pi _) hn
    rw [Real.cos_abs,Real.cos_pi_div_two] at h₆
    exact h₄.not_ge h₆
  rw [abs_lt] at h₅
  constructor
  · apply radMono.lt_iff_lt.mp
    rw [radDeg,show rad (-90) = -(Real.pi/2) by unfold rad; ring]
    exact h₅.1
  · apply radMono.lt_iff_lt.mp
    rw [radDeg,show rad 90 = Real.pi/2 by unfold rad; ring]
    exact h₅.2

lemma spokeNormal (x y a : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : 0 < proj a y) : 0 < proj a (unitAt (deg x.arg+deg (y/x).arg)) := by
  have h₁ := globalAngle x
  have h₂ := globalAngle (y/x)
  have hh : y = (‖y‖:ℂ)*unitAt (deg x.arg+deg (y/x).arg) := by
    rw [unitAtAdd,← show ‖x‖ * ‖y/x‖ = ‖y‖ by rw [norm_div,mul_div_cancel₀ _ (norm_pos_iff.mpr hx).ne'],
      Complex.ofReal_mul]
    conv_rhs => rw [show (‖x‖:ℂ)*‖y/x‖ * (unitAt (deg x.arg) * unitAt (deg (y/x).arg)) =
      ((‖x‖:ℂ)*unitAt (deg x.arg)) * ((‖y/x‖:ℂ)*unitAt (deg (y/x).arg)) by ring]
    rw [← h₂,← h₁,mul_div_cancel₀ _ hx]
  rw [hh,projSym,← Complex.real_smul,show ‖y‖ • unitAt (deg x.arg+deg (y/x).arg) =
    ‖y‖ • unitAt (deg x.arg+deg (y/x).arg) - (0:ℝ) • 0 by simp,projLin,zero_mul,sub_zero,projSym] at h
  exact pos_of_mul_pos_right h (norm_nonneg _)

lemma supportSpoke (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p)
    {r v : V} (hr : G.Adj r v) {q : ℂ} (hq : Apex G p r v q) :
    ∃ (z : Shape) (x : Spoke), Marked G r v z ∧ SpokeValid x z ∧ x.point = q-p r ∧ x.angle = deg (q-p r).arg ∧
      ∀ y, Facing G p r v y → dist (p r) q < dist q y → SpokePair x ⟨y-p r,0,0,0⟩ := by
  classical
  let x := q-p r
  have hx : x ≠ 0 := by
    intro h
    have h₁ := hq.1.1
    rw [sub_eq_zero.mp h,_root_.dist_self] at h₁
    exact h₁.not_ge dist_nonneg
  have hd : ∀ y, dist (p r) q < dist q y → ‖x‖ < dist x (y-p r) := by
    intro y hy
    rw [_root_.dist_comm (p r) q,dist_eq_norm,dist_eq_norm] at hy
    rw [dist_eq_norm,sub_sub_sub_cancel_right]
    exact hy
  let T := Finset.univ.filter (fun i : V × V => Internal G r v i.1 i.2)
  let f := fun i : V × V => deg ((p i.2-p i.1)/x).arg
  have hf (i : V × V) (hi : i ∈ T) : -90 < f i ∧ f i < 90 :=
    positiveAngle x _ ((hq.2.1 _ (facingRoot ht hp hr)).2 _ _ (Finset.mem_filter.mp hi).2)
  have hproj (i : V × V) (hi : i ∈ T) (y : ℂ) (hy : Facing G p r v y) :
      0 < proj (x-(y-p r)) (unitAt (deg x.arg+f i)) := by
    have hr' := (Finset.mem_filter.mp hi).2
    rw [show x-(y-p r) = q-y by unfold x; abel]
    exact spokeNormal _ _ _ hx (sub_ne_zero.mpr ((greedyInj hp).ne hr'.1.ne.symm))
      ((hq.2.1 y hy).2 _ _ hr')
  by_cases hT : T.Nonempty
  · obtain ⟨i,hi,h₁⟩ := Finset.exists_min_image T f hT
    obtain ⟨j,hj,h₂⟩ := Finset.exists_max_image T f hT
    have h₃ := h₁ _ hj
    have h₄ := (hf i hi).1
    have h₅ := (hf j hj).2
    let t := if f i = f j then (1:ℝ) else f j-f i
    have ht' : 0 < t ∧ t < 180 ∧ f j-f i ≤ t := by
      unfold t
      split
      · exact ⟨by linarith,by linarith,by linarith⟩
      · exact ⟨sub_pos.mpr (lt_of_le_of_ne h₃ ‹f i ≠ f j›),by linarith,le_rfl⟩
    have hwin : Window G p r v (x*unitAt (f i)) t := by
      refine ⟨mul_ne_zero hx (unitAtNe _),ht'.1,ht'.2.1,?_⟩
      intro a b hab
      have he : (a,b) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩
      exact ⟨f (a,b)-f i,sub_nonneg.mpr (h₁ _ he),(sub_le_sub_right (h₂ _ he) _).trans ht'.2.2,
        shiftBearing (basicBearing _ _) hx⟩
    obtain ⟨z,hz,hz'⟩ := markUpper ht hp hr hwin
    refine ⟨z,⟨x,deg x.arg,deg x.arg+f i,deg x.arg+f j⟩,hz,⟨hx,globalAngle x,
      by linarith,by linarith,by linarith,?_⟩,rfl,rfl,fun y hy hy' => ⟨hd y hy',hproj i hi y hy,hproj j hj y hy⟩⟩
    by_cases he : f i = f j
    · left
      rcases hz'.2 with hw|hw
      · rw [hw,requiredA]
      · simp [t,he] at hw
        rcases labelWidth z (markValid hz hr ht) with h|h
        · exact h
        · linarith [h.1]
    · rcases hz'.2 with hw|hw
      · left
        rw [hw,requiredA]
      · right
        simp [t,he] at hw
        linarith
  · have hwin : Window G p r v x 1 := by
      refine ⟨hx,by norm_num,by norm_num,?_⟩
      intro a b hab
      exact (hT ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩⟩).elim
    obtain ⟨z,hz,hz'⟩ := markUpper ht hp hr hwin
    have hz'' : required z = 0 := by
      rcases hz'.2 with hw|hw
      · rw [hw,requiredA]
      · rcases labelWidth z (markValid hz hr ht) with h|h
        · exact h
        · linarith [h.1]
    refine ⟨z,⟨x,deg x.arg,deg x.arg,deg x.arg⟩,hz,
      ⟨hx,globalAngle x,by linarith,le_rfl,by linarith,Or.inl hz''⟩,rfl,rfl,?_⟩
    intro y hy hy'
    have he : 0 < proj (x-(y-p r)) (unitAt (deg x.arg)) := by
      have hf : 0 < proj (x-(y-p r)) x := by
        rw [show x-(y-p r) = q-y by unfold x; abel]
        exact facingTip _ _ _ (hq.2.1 y hy).1
      rw [projSym] at hf
      conv at hf =>
        rhs
        lhs
        rw [globalAngle x,← Complex.real_smul]
      rw [show ‖x‖ • unitAt (deg x.arg) = ‖x‖ • unitAt (deg x.arg) - (0:ℝ) • 0 by simp,
        projLin,zero_mul,sub_zero,projSym] at hf
      exact pos_of_mul_pos_right hf (norm_nonneg _)
    exact ⟨hd y hy',he,he⟩


-- L54_star
def Star {n : ℕ} (z : Fin n → Shape) (x : Fin n → Spoke) : Prop :=
  (∀ i, SpokeValid (x i) (z i)) ∧ (∀ i j, i ≠ j → SpokePair (x i) (x j))

noncomputable def Shifted (x : Spoke) (a : ℝ) : Spoke :=
  ⟨x.point,x.angle+a,x.lo+a,x.hi+a⟩

lemma unitAtFull (x : ℝ) : unitAt (x+360) = unitAt x := by
  rw [show x+360 = x+180+180 by ring,unitNeg,unitNeg,neg_neg]

lemma shiftValid {x : Spoke} {a : Shape} (hx : SpokeValid x a) :
    SpokeValid (Shifted x 360) a := by
  obtain ⟨hn,he,hl,hm,hu,hs⟩ := hx
  refine ⟨hn,?_,?_,?_,?_,?_⟩
  · change x.point = (‖x.point‖:ℂ)*unitAt (x.angle+360)
    rw [unitAtFull]; exact he
  · simp [Shifted]; linarith
  · simp [Shifted]; linarith
  · simp [Shifted]; linarith
  · simpa [Shifted] using hs

lemma shiftPair {x y : Spoke} (h : SpokePair x y) :
    SpokePair (Shifted x 360) y ∧ SpokePair x (Shifted y 360) := by
  exact ⟨by simpa [SpokePair,Shifted,unitAtFull] using h,h⟩

lemma starPair {x y : Spoke} {a b : Shape}
    (hx : SpokeValid x a) (hy : SpokeValid y b) (h : SpokePair x y) (h' : SpokePair y x)
    (ha : x.angle < y.angle) (hb : y.angle-x.angle < 180) :
    ∃ b g, Gap (y.angle-x.angle) b g ∧
      x.hi < x.angle+90-b ∧ y.angle-90+g < y.lo ∧ ‖x.point‖*sine b = ‖y.point‖*sine g := by
  obtain ⟨u,v,hg,hcord,hs⟩ := pointAngles _ _ _ _ hx.2.1 hy.2.1 hx.1 hy.1
    (sub_pos.mpr ha) hb h.1 (by rw [_root_.dist_comm]; exact h'.1)
  have hn : x.point ≠ y.point := dist_pos.mp (lt_of_le_of_lt (norm_nonneg _) h.1)
  have hc : x.point-y.point = (‖x.point-y.point‖:ℂ)*unitAt (x.angle-u) := by
    calc
      x.point-y.point = -(y.point-x.point) := (neg_sub y.point x.point).symm
      _ = -((‖y.point-x.point‖:ℂ)*unitAt (x.angle+180-u)) := congrArg Neg.neg hcord
      _ = _ := by rw [show x.angle+180-u = x.angle-u+180 by ring,unitNeg,mul_neg,neg_neg,norm_sub_rev]
  have hc' : y.point-x.point = (‖y.point-x.point‖:ℂ)*unitAt (y.angle+v) := by
    rw [show y.angle+v = x.angle+180-u by linarith [hg.sum]]; exact hcord
  refine ⟨u,v,hg,?_,?_,hs⟩
  · exact (normalGap _ _ _ _ hg _ ⟨by linarith [hx.2.2.1,(hx.2.2).2.1],
      by linarith [((hx.2.2).2.2).1]⟩).mp
      ((unitProjection _ _ hc (sub_ne_zero.mpr hn) _).mp h.2.2)
  · exact (normalGapRight _ _ _ _ hg _ ⟨by linarith [hy.2.2.1],
      by linarith [(hy.2.2).2.1,((hy.2.2).2.2).1]⟩).mp
      ((unitProjection _ _ hc' (sub_ne_zero.mpr hn.symm) _).mp h'.2.1)

lemma starGap {x y : Spoke} {a b : Shape}
    (hx : SpokeValid x a) (hy : SpokeValid y b) (h : SpokePair x y) (h' : SpokePair y x)
    (ha : x.angle < y.angle) (hb : y.angle-x.angle < 360) :
    60 < y.angle-x.angle ∧ x.hi < y.lo := by
  by_cases ht : y.angle-x.angle < 180
  · obtain ⟨u,v,hg,h₁,h₂,_⟩ := starPair hx hy h h' ha ht
    exact ⟨hg.bounds.1,by linarith [hg.sum]⟩
  · exact ⟨by linarith,by linarith [((hx.2.2).2.2).1,hy.2.2.1]⟩


-- L55_cycle
def StarOrder {n : ℕ} (x : Fin n → Spoke) : Prop :=
  ∀ i j, i < j → (x i).angle < (x j).angle ∧ (x j).angle - (x i).angle < 360

noncomputable def nextSpoke {n : ℕ} [NeZero n] (x : Fin n → Spoke) (i : Fin n) : Spoke :=
  if i+1 = 0 then Shifted (x (i+1)) 360 else x (i+1)

lemma cycleSum {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (∑ i, f (i+1)) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ (fun _ => rfl)

lemma cycleProd {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (∏ i, f (i+1)) = ∏ i, f i :=
  Fintype.prod_equiv (Equiv.addRight (1 : Fin n)) _ _ (fun _ => rfl)

lemma cycleLast {n : ℕ} [NeZero n] (i : Fin n) :
    i+1 = 0 ↔ i.val+1 = n := by
  have hv : (i+1).val = (i.val+1)%n := by
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  constructor
  · intro he
    by_contra h
    have hl : i.val+1 < n := lt_of_le_of_ne i.isLt h
    rw [he,Fin.val_zero,Nat.mod_eq_of_lt hl] at hv
    omega
  · intro he
    apply Fin.ext
    rw [hv,he,Nat.mod_self,Fin.val_zero]

lemma cycleStep {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    i ≠ i+1 ∧ ((i+1 = 0 ∧ i+1 < i) ∨ (i+1 ≠ 0 ∧ i < i+1)) := by
  have hv : (i+1).val = (i.val+1)%n := by
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  by_cases he : i+1 = 0
  · have hi := (cycleLast i).mp he
    have h : i+1 < i := by rw [he]; change 0 < i.val; omega
    exact ⟨h.ne',Or.inl ⟨he,h⟩⟩
  · have hi := mt (cycleLast i).mpr he
    have h : i < i+1 := by
      change i.val < (i+1).val
      rw [hv,Nat.mod_eq_of_lt (lt_of_le_of_ne i.isLt hi)]
      omega
    exact ⟨h.ne,Or.inr ⟨he,h⟩⟩

lemma nextProperties {n : ℕ} [NeZero n] (hn : 2 ≤ n) {z : Fin n → Shape}
    {x : Fin n → Spoke} (h : Star z x) (ho : StarOrder x) (i : Fin n) :
    SpokeValid (nextSpoke x i) (z (i+1)) ∧ SpokePair (x i) (nextSpoke x i) ∧
      SpokePair (nextSpoke x i) (x i) ∧ (x i).angle < (nextSpoke x i).angle ∧
      (nextSpoke x i).angle - (x i).angle < 360 := by
  obtain ⟨he,h₁|h₁⟩ := cycleStep hn i
  · obtain ⟨h₃,h₄⟩ := ho _ _ h₁.2
    rw [nextSpoke,if_pos h₁.1]
    exact ⟨shiftValid (h.1 _),(shiftPair (h.2 _ _ he)).2,(shiftPair (h.2 _ _ he.symm)).1,
      by simp [Shifted]; linarith,by simp [Shifted]; linarith⟩
  · rw [nextSpoke,if_neg h₁.1]
    exact ⟨h.1 _,h.2 _ _ he,h.2 _ _ he.symm,ho _ _ h₁.2⟩

lemma nextSum {n : ℕ} [NeZero n] (x : Fin n → Spoke) (f : Spoke → ℝ)
    (hf : ∀ s, f (Shifted s 360) = f s + 360) :
    (∑ i, f (nextSpoke x i)) = (∑ i, f (x i)) + 360 := by
  let g := fun j => if j = 0 then f (x j)+360 else f (x j)
  have h : ∀ i, f (nextSpoke x i) = g (i+1) := by
    intro i
    unfold nextSpoke g
    split <;> simp [hf]
  simp_rw [h]
  rw [cycleSum]
  have h₁ : ∀ i, g i = f (x i) + (if i = 0 then 360 else 0) := by
    intro i
    unfold g
    split <;> simp
  simp_rw [h₁]
  rw [Finset.sum_add_distrib]
  simp

lemma starGaps {n : ℕ} [NeZero n] (hn : 2 ≤ n) {z : Fin n → Shape} {x : Fin n → Spoke}
    (h : Star z x) (ho : StarOrder x) (i : Fin n) :
    60 < (nextSpoke x i).angle-(x i).angle ∧ (x i).hi < (nextSpoke x i).lo := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := nextProperties hn h ho i
  exact starGap (h.1 i) h₁ h₂ h₃ h₄ h₅

lemma starSum {n : ℕ} [NeZero n] (hn : 2 ≤ n) {z : Fin n → Shape} {x : Fin n → Spoke}
    (h : Star z x) (ho : StarOrder x) :
    n ≤ 5 ∧ 180*((n:ℝ)-2) < ∑ i, degrees (z i) := by
  have hp : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0,Finset.mem_univ _⟩
  have hs : ∑ i, (60:ℝ) < ∑ i, ((nextSpoke x i).angle-(x i).angle) :=
    Finset.sum_lt_sum_of_nonempty hp (fun i _ => (starGaps hn h ho i).1)
  rw [Finset.sum_sub_distrib,nextSum x Spoke.angle (fun _ => rfl)] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hc : n < 6 := by exact_mod_cast (show (n:ℝ) < 6 by linarith)
  have hu : ∑ i, (x i).hi < ∑ i, (nextSpoke x i).lo :=
    Finset.sum_lt_sum_of_nonempty hp (fun i _ => (starGaps hn h ho i).2)
  rw [nextSum x Spoke.lo (fun _ => rfl)] at hu
  have hv : ∑ i, required (z i) ≤ ∑ i, ((x i).hi-(x i).lo) := by
    apply Finset.sum_le_sum
    intro i _
    have hi := h.1 i
    rcases ((hi.2.2).2.2).2 with he|he
    · rw [he]
      exact sub_nonneg.mpr (hi.2.2).2.1
    · exact he.le
  rw [Finset.sum_sub_distrib] at hv
  simp only [required,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hv
  exact ⟨by omega,by linarith⟩

lemma starAcuteGap {n : ℕ} [NeZero n] (hn : 4 ≤ n) {z : Fin n → Shape} {x : Fin n → Spoke}
    (h : Star z x) (ho : StarOrder x) (i : Fin n) :
    (nextSpoke x i).angle-(x i).angle < 180 := by
  let d := fun j => (nextSpoke x j).angle-(x j).angle
  have hsum : ∑ j, d j = 360 := by
    unfold d
    rw [Finset.sum_sub_distrib,nextSum x Spoke.angle (fun _ => rfl)]
    ring
  by_contra! h'
  have hl : ∀ j, 60 + (if j = i then 120 else 0) ≤ d j := by
    intro j
    by_cases he : j = i
    · subst j
      simp [d]; linarith
    · simpa [he,d] using (starGaps (by omega) h ho j).1.le
  have hj : i ≠ i+1 := (cycleStep (by omega) i).1
  have hs : ∑ j, (60 + (if j = i then 120 else 0) : ℝ) < ∑ j, d j := by
    apply Finset.sum_lt_sum (fun j _ => hl j)
    exact ⟨i+1,Finset.mem_univ _,by simpa [hj.symm,d] using (starGaps (by omega) h ho (i+1)).1⟩
  rw [hsum,Finset.sum_add_distrib] at hs
  simp [nsmul_eq_mul] at hs
  have h₁ : (4:ℝ) ≤ n := by exact_mod_cast hn
  linarith

def reverseCycle (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) where
  toFun i := -i
  invFun i := -i
  left_inv i := neg_neg i
  right_inv i := neg_neg i

lemma starWheel {n : ℕ} [NeZero n] (hn : 4 ≤ n) {z : Fin n → Shape} {x : Fin n → Spoke}
    (h : Star z x) (ho : StarOrder x) :
    ∃ b g, LinearWheel (degrees ∘ z ∘ reverseCycle n) b g := by
  have he : ∀ i, ∃ b g, Gap ((nextSpoke x i).angle-(x i).angle) b g ∧
      (x i).hi < (x i).angle+90-b ∧
      (nextSpoke x i).angle-90+g < (nextSpoke x i).lo ∧
      ‖(x i).point‖*sine b = ‖(x (i+1)).point‖*sine g := by
    intro i
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := nextProperties (by omega) h ho i
    have hp : (nextSpoke x i).point = (x (i+1)).point := by unfold nextSpoke; split <;> rfl
    rw [← hp]
    exact starPair (h.1 i) h₁ h₂ h₃ h₄ (starAcuteGap hn h ho i)
  choose b g hg using he
  let σ := reverseCycle n
  refine ⟨b ∘ σ,g ∘ σ,?_,?_,?_⟩
  · intro j
    let i := σ j
    have he' : σ (j+1) = i-1 := by change -(j+1) = -j-1; abel
    simp only [Function.comp_apply,he']
    change 0 < b i ∧ 0 < g i ∧ 2*b i + g i < 180 ∧ b i + 2*g i < 180 ∧
      b i + g (i-1) < degrees (z i)
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (hg i).1
    have h₆ : (x i).angle - 90 + g (i-1) < (x i).lo := by
      have hi := (hg (i-1)).2.2.1
      unfold nextSpoke at hi
      rw [sub_add_cancel] at hi
      split at hi
      · simp [Shifted] at hi
        linarith
      · exact hi
    have h₇ : required (z i) ≤ (x i).hi-(x i).lo := by
      obtain ⟨_,_,_,hb,_,hc⟩ := h.1 i
      rcases hc with hc|hc
      · rw [hc]; exact sub_nonneg.mpr hb
      · exact hc.le
    have h₈ := (hg i).2.1
    have h₉ : b i + g (i-1) < degrees (z i) := by
      unfold required at h₇
      linarith
    exact ⟨h₁,h₂,by linarith,by linarith,h₉⟩
  · simp only [Function.comp_apply]
    rw [Fintype.sum_equiv σ _ (fun i => b i + g i) (fun _ => rfl)]
    have hs : ∑ i, ((nextSpoke x i).angle-(x i).angle+(b i+g i)) = ∑ _ : Fin n, (180:ℝ) := by
      exact Finset.sum_congr rfl fun i _ => by linarith [(hg i).1.sum]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,nextSum x Spoke.angle (fun _ => rfl)] at hs
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    linarith
  · change (∏ i, sine (b (σ i))) = ∏ i, sine (g (σ i))
    rw [Fintype.prod_equiv σ _ (fun i => sine (b i)) (fun _ => rfl),
      Fintype.prod_equiv σ _ (fun i => sine (g i)) (fun _ => rfl)]
    have hs : ∏ i, ‖(x i).point‖ * sine (b i) = ∏ i, ‖(x (i+1)).point‖ * sine (g i) :=
      Finset.prod_congr rfl (fun i _ => (hg i).2.2.2)
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,cycleProd (fun i => ‖(x i).point‖)] at hs
    have hp : 0 < ∏ i, ‖(x i).point‖ :=
      Finset.prod_pos (fun i _ => norm_pos_iff.mpr (h.1 i).1)
    exact mul_left_cancel₀ hp.ne' hs


-- L56_centerUpper
lemma degreesTotal {n : ℕ} (z : Fin n → Shape) :
    ∑ i, degrees (z i) = (((List.ofFn z).map weight).sum : ℝ) * 15 / 16 := by
  rw [← totalDegrees]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,List.map_cons,List.sum_cons]
    exact congrArg (degrees (z 0) + ·) (ih _)

lemma starCenter {n : ℕ} {z : Fin n → Shape} {x : Fin n → Spoke}
    (h : Star z x) (ho : StarOrder x) (hv : ∀ i, (z i).valid) :
    Center (List.ofFn z) := by
  by_cases h₁ : n ≤ 2
  · exact Or.inl (by simpa using h₁)
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨h₂,h₃⟩ := starSum (by omega) h ho
  by_cases h₄ : n ≤ 4
  · refine Or.inr (Or.inl ⟨by simp; omega,by simpa using h₄,?_⟩)
    rw [List.length_ofFn]
    rw [degreesTotal] at h₃
    have h₅ : 192 * (((n-2:ℕ):ℝ)) < ((List.ofFn z).map weight).sum := by
      rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
      linarith
    exact_mod_cast h₅
  have he : n = 5 := by omega
  subst n
  obtain ⟨b,g,hg⟩ := starWheel (by decide) h ho
  have hs : (List.ofFn z).length = 5 := by simp
  have hz : ∀ t ∈ List.ofFn z, t.valid := by
    intro t ht
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' z _).mp ht
    exact hv i
  apply (fiveCenter _ hs hz).mpr
  refine ⟨z ∘ reverseCycle 5,b,g,(reverseCycle 5).ofFn_comp_perm z,hg.1,?_,hg.2.2⟩
  rw [hg.2.1]
  norm_num

lemma allSpokes {I : Type} (l : List I) (hn : l.Nodup)
    (z : I → Shape) (x : I → Spoke) (hz : ∀ i, (z i).valid)
    (hx : ∀ i, SpokeValid (x i) (z i)) (hp : ∀ i j, i ≠ j → SpokePair (x i) (x j))
    (ha : ∀ i, -180 < (x i).angle ∧ (x i).angle ≤ 180) :
    Center (l.map z) := by
  have hne : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → (x i).angle ≠ (x j).angle :=
    fun i _ j _ h => spokeDistinct (hx i).2.1 (hx j).2.1 (hp i j h).1 (by
      rw [_root_.dist_comm]
      exact (hp j i h.symm).1)
  obtain ⟨m,hm,hm'⟩ := sortedSpokes l (fun i => (x i).angle) hn hne
  apply (centerPerm (hm.map z)).mpr
  let f := fun i : Fin m.length => z (m.get i)
  let g := fun i : Fin m.length => x (m.get i)
  have he : List.ofFn f = m.map z := by rw [List.ofFn_comp',List.ofFn_get]
  rw [← he]
  apply starCenter (x := g)
  · refine ⟨fun i => hx _,?_⟩
    intro i j hij
    have hne' : m.get i ≠ m.get j := by
      intro he'
      exact hij ((List.nodup_iff_injective_get.mp (hm.nodup_iff.mp hn)) he')
    exact hp _ _ hne'
  · intro i j hij
    have h₁ : (x (m.get i)).angle < (x (m.get j)).angle :=
      (List.pairwise_iff_getElem.mp hm') i.val j.val i.isLt j.isLt hij
    exact ⟨h₁,by
      change (x (m.get j)).angle - (x (m.get i)).angle < 360
      linarith [(ha (m.get i)).1,(ha (m.get j)).2]⟩
  · exact fun i => hz _

theorem upperTree (ht : G.IsTree) {p : V → ℂ} (hp : Greedy G p) :
    MarkedRoot G := by
  classical
  obtain ⟨r,hr⟩ := openRoot ht hp
  let L := (G.neighborFinset r).toList
  let I := {w // w ∈ L}
  have hw (w : I) : G.Adj r w.val := (G.mem_neighborFinset r _).mp (Finset.mem_toList.mp w.property)
  have h₁ (w : I) : ∃ (z : Shape) (x : Spoke) (q : ℂ), Marked G r w.val z ∧
      SpokeValid x z ∧ x.point = q-p r ∧ Apex G p r w.val q ∧
      (∀ y, Facing G p r w.val y → dist (p r) q < dist q y → SpokePair x ⟨y-p r,0,0,0⟩) ∧
      -180 < x.angle ∧ x.angle ≤ 180 := by
    obtain ⟨q,hq⟩ := openApex ht hp (hw w) (hr _ (hw w))
    obtain ⟨z,x,hz,hx,hx',ha,hf⟩ := supportSpoke ht hp (hw w) hq
    refine ⟨z,x,q,hz,hx,hx',hq,hf,?_⟩
    rw [ha]
    constructor
    · apply radMono.lt_iff_lt.mp
      rw [radDeg,show rad (-180) = -Real.pi by unfold rad; ring]
      exact Complex.neg_pi_lt_arg _
    · apply radMono.le_iff_le.mp
      rw [radDeg,radMax]
      exact Complex.arg_le_pi _
  choose z x q he using h₁
  let f := fun w : V => if h : w ∈ L then z ⟨w,h⟩ else Shape.a
  refine ⟨r,f,?_,?_⟩
  · have hl : L.map f = L.attach.map z := by
      apply Eq.trans (congrArg (List.map f) (List.attach_map_subtype_val L).symm)
      rw [List.map_map]
      apply List.map_congr_left
      intro w _
      simp [f,w.property]
    change Center (L.map f)
    rw [hl]
    apply allSpokes _ (List.Nodup.attach (Finset.nodup_toList _)) z x
      (fun w => markValid (he w).1 (hw w) ht) (fun w => (he w).2.1) _
      (fun w => (((he w).2.2).2.2).2)
    intro u v huv
    have hne : u.val ≠ v.val := fun h => huv (Subtype.ext h)
    have h := (((he u).2.2).2.2).1 _ (apexFacing ht (hw v) (hw u) hne.symm ((he v).2.2).2.1)
      (apexDistance ht (hw u) (hw v) hne ((he u).2.2).2.1 ((he v).2.2).2.1).2
    unfold SpokePair at h ⊢
    rw [(he v).2.2.1]
    exact h
  · intro w hw'
    have hmem : w ∈ L := Finset.mem_toList.mpr ((G.mem_neighborFinset r _).mpr hw')
    simpa [f,hmem] using (he ⟨w,hmem⟩).1













-- L57_joinCuts
def CutOn (G : SimpleGraph V) (p : V → ℂ) (P : V → Prop) : Prop :=
  ∀ a b t, G.Adj a b → P a → P b → P t → Below G b a t → dist (p a) (p t) < dist (p b) (p t)

def Shell (G : SimpleGraph V) (v : V) (P : V → Prop) : Prop :=
  P v ∧ ∀ w, G.Adj v w → ∀ t, Below G v w t → (P t ↔ P w)

def Piece (G : SimpleGraph V) (v w : V) (p : V → ℂ) (q : ℂ) : Prop :=
  q ≠ 0 ∧ p w = 0 ∧ CutOn G p (Below G v w) ∧
  ∀ a b, Internal G v w a b → 0 < proj q (p b-p a)

def GlueOK (G : SimpleGraph V) (v : V) (P : V → Prop) (p : V → V → ℂ) (q : V → ℂ) : Prop :=
  (∀ w, G.Adj v w → P w → Piece G v w (p w) (q w)) ∧
  (∀ u w, G.Adj v u → G.Adj v w → P u → P w → u ≠ w →
    ‖q w‖ < dist (q u) (q w) ∧ ∀ a b, Internal G v u a b → 0 < proj (q u-q w) (p u b-p u a))

lemma finiteOn (x y : V → ℂ) (P : V → Prop)
    (h : ∀ a b t, G.Adj a b → P a → P b → P t → Below G b a t → Leading x y a b t) :
    ∃ r : ℝ, 0 < r ∧ CutOn G (scaleAt x y r) P := by
  classical
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), CutOn G (scaleAt x y r) P := by
    unfold CutOn
    apply Filter.eventually_all.mpr
    intro a
    apply Filter.eventually_all.mpr
    intro b
    apply Filter.eventually_all.mpr
    intro t
    by_cases hh : G.Adj a b ∧ P a ∧ P b ∧ P t ∧ Below G b a t
    · filter_upwards [scaleComparison x y a b t (h a b t hh.1 hh.2.1 hh.2.2.1 (hh.2.2).2.1
        (hh.2.2).2.2)] with r hr
      exact fun _ _ _ _ _ => hr
    · exact Filter.Eventually.of_forall fun _ ha hx hy hz hd => (hh ⟨ha,hx,hy,hz,hd⟩).elim
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  exact (hpos.and he).exists

lemma selfSide {v w : V} (h : G.Adj v w) : Below G v w w := by
  unfold Below
  rw [G.dist_self,dist_eq_one_iff_adj.mpr h]
  decide

lemma shellSide (ht : G.IsTree) {r v : V} (hr : G.Adj r v) : Shell G v (Below G r v) := by
  refine ⟨selfSide hr,?_⟩
  intro w hw t ht'
  by_cases he : w = r
  · subst w
    exact iff_of_false ((belowEquiv ht hr).mp · ht') (by unfold Below; simp)
  · exact iff_of_true (nestedSide ht hr hw he ht') (nestedSide ht hr hw he (selfSide hw))

lemma joinedPositions (ht : G.IsTree) (v : V) (p : V → V → ℂ) (q : V → ℂ) :
    ∃ x y : V → ℂ, x v = 0 ∧ y v = 0 ∧
      ∀ w, G.Adj v w → ∀ t, Below G v w t → x t = q w ∧ y t = p w t := by
  classical
  let x := fun t => if h : t ≠ v then q (rootPartition ht v t h).choose else 0
  let y := fun t => if h : t ≠ v then p (rootPartition ht v t h).choose t else 0
  refine ⟨x,y,by simp [x],by simp [y],?_⟩
  intro w hw t ht'
  have hn : t ≠ v := by
    intro h
    subst t
    unfold Below at ht'
    simp at ht'
  have h := (rootPartition ht v t hn).choose_spec.2 w ⟨hw,ht'⟩
  simp [x,y,hn,h]

lemma leadingSpoke (ht : G.IsTree) {v : V} {P : V → Prop} (hP : Shell G v P)
    {p : V → V → ℂ} {q : V → ℂ} (h : GlueOK G v P p q)
    {x y : V → ℂ} (hx : x v = 0) (hy : y v = 0)
    (he : ∀ w, G.Adj v w → ∀ t, Below G v w t → x t = q w ∧ y t = p w t)
    {w t : V} (hw : G.Adj v w) (hw' : P w) (ht' : P t) :
    (Below G w v t → Leading x y v w t) ∧ (Below G v w t → Leading x y w v t) := by
  have hq := (h.1 w hw hw').1
  have hxw := (he w hw w (selfSide hw)).1
  constructor
  · intro h₁
    apply Or.inl
    rw [hx,hxw]
    by_cases hv : t = v
    · rw [hv,hx,_root_.dist_self,dist_zero_right]
      exact norm_pos_iff.mpr hq
    obtain ⟨u,⟨hu,hu'⟩,_⟩ := rootPartition ht v t hv
    have hne : w ≠ u := by
      intro e
      subst u
      exact (belowEquiv ht hw).mp hu' h₁
    rw [(he u hu t hu').1,dist_zero_left]
    exact (h.2 w u hw hu hw' ((hP.2 u hu t hu').mp ht') hne).1
  · intro h₁
    apply Or.inl
    rw [hx,hxw,(he w hw t h₁).1,_root_.dist_self,dist_zero_left]
    exact norm_pos_iff.mpr hq

lemma leadingInner (ht : G.IsTree) {v : V} {P : V → Prop} (hP : Shell G v P)
    {p : V → V → ℂ} {q : V → ℂ} (h : GlueOK G v P p q)
    {x y : V → ℂ} (hx : x v = 0)
    (he : ∀ w, G.Adj v w → ∀ t, Below G v w t → x t = q w ∧ y t = p w t)
    {w a b t : V} (hw : G.Adj v w) (hw' : P w) (ht' : P t)
    (hab : Internal G v w a b) :
    (Below G b a t → Leading x y a b t) ∧ (Below G a b t → Leading x y b a t) := by
  have hb := internalTip ht hab
  have ha := he w hw a hab.2.1
  have hb' := he w hw b hb
  have hxy := ha.1.trans hb'.1.symm
  have hchild := h.1 w hw hw'
  constructor
  · intro h₁
    by_cases he' : Below G v w t
    · exact Or.inr (Or.inr ⟨hxy,ha.1.trans (he w hw t he').1.symm,by
        rw [ha.2,hb'.2,(he w hw t he').2]
        exact hchild.2.2.1 _ _ _ hab.1 hab.2.1 hb he' h₁⟩)
    refine Or.inr (Or.inl ⟨hxy,?_⟩)
    rw [ha.1,ha.2,hb'.2]
    by_cases hv : t = v
    · rw [hv,hx,sub_zero]
      exact hchild.2.2.2 _ _ hab
    obtain ⟨u,⟨hu,hu'⟩,_⟩ := rootPartition ht v t hv
    have hne : w ≠ u := by intro e; subst u; exact he' hu'
    rw [(he u hu t hu').1]
    exact (h.2 w u hw hu hw' ((hP.2 u hu t hu').mp ht') hne).2 _ _ hab
  · intro h₁
    have he' : Below G v w t :=
      (belowEquiv ht hw).mpr (fun h => (belowEquiv ht hab.1).mp h₁ (internalOutside ht hw hab h))
    exact Or.inr (Or.inr ⟨hxy.symm,hb'.1.trans (he w hw t he').1.symm,by
      rw [ha.2,hb'.2,(he w hw t he').2]
      exact hchild.2.2.1 _ _ _ hab.1.symm hb hab.2.1 he' h₁⟩)

theorem joinCuts (ht : G.IsTree) {v : V} {P : V → Prop} (hP : Shell G v P)
    {p : V → V → ℂ} {q : V → ℂ} (h : GlueOK G v P p q) :
    ∃ f : V → ℂ, f v = 0 ∧ CutOn G f P ∧ (∀ w, G.Adj v w → P w → f w = q w) ∧
      ∃ t : ℝ, 0 < t ∧ ∀ w, G.Adj v w → P w → ∀ a b, Internal G v w a b →
        f b-f a = t • (p w b-p w a) := by
  obtain ⟨x,y,hx,hy,he⟩ := joinedPositions ht v p q
  have hlead : ∀ a b t, G.Adj a b → P a → P b → P t → Below G b a t → Leading x y a b t := by
    intro a b t hab ha hb ht' hd
    by_cases hv : a = v
    · subst a
      exact (leadingSpoke ht hP h hx hy he hab hb ht').1 hd
    by_cases hw : b = v
    · subst b
      exact (leadingSpoke ht hP h hx hy he hab.symm ha ht').2 hd
    rcases sideAlternative ht hab v with hv'|hv'
    · obtain ⟨w,⟨hw₁,hw₂⟩,_⟩ := rootPartition ht v b hw
      exact (leadingInner ht hP h hx he hw₁ ((hP.2 w hw₁ b hw₂).mp hb) ht'
        ⟨hab.symm,hw₂,hv'⟩).2 hd
    · obtain ⟨w,⟨hw₁,hw₂⟩,_⟩ := rootPartition ht v a hv
      exact (leadingInner ht hP h hx he hw₁ ((hP.2 w hw₁ a hw₂).mp ha) ht'
        ⟨hab,hw₂,hv'⟩).1 hd
  obtain ⟨s,hs,hc⟩ := finiteOn x y P hlead
  refine ⟨scaleAt x y s,by simp [scaleAt,hx,hy],hc,?_,s,hs,?_⟩
  · intro w hw hw'
    obtain ⟨h₁,h₂⟩ := he w hw w (selfSide hw)
    simp [scaleAt,h₁,h₂,(h.1 w hw hw').2.1]
  · intro w hw hw' a b hab
    obtain ⟨h₁,h₂⟩ := he w hw a hab.2.1
    obtain ⟨h₃,h₄⟩ := he w hw b (internalTip ht hab)
    rw [scaleAt,scaleAt,h₁,h₂,h₃,h₄,add_sub_add_left_eq_sub,smul_sub]


-- L58_place
def Placed (x : Spoke) : Prop :=
  x.point ≠ 0 ∧ x.point = (‖x.point‖:ℂ)*unitAt x.angle ∧
    x.angle-90 < x.lo ∧ x.lo ≤ x.angle ∧ x.angle ≤ x.hi ∧ x.hi < x.angle+90

def DirectedPair (x y : Spoke) : Prop :=
  ‖x.point‖ < dist x.point y.point ∧
    ∀ s, x.lo ≤ s → s ≤ x.hi → 0 < proj (x.point-y.point) (unitAt s)

noncomputable def nextPoint (x : FanSlot) (r : ℝ) : Spoke :=
  ⟨(r:ℂ)*unitAt x.angle,x.angle,x.lo,x.hi⟩

lemma nextNorm (x : FanSlot) (r : ℝ) (hr : 0 < r) :
    ‖(nextPoint x r).point‖ = r := by
  simp [nextPoint,norm_mul,unitAtNorm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

lemma nextPlaced (t : ℝ) (x : FanSlot) (r : ℝ) (hx : Ready t x) (hr : 0 < r) :
    Placed (nextPoint x r) := by
  obtain ⟨_,h₁,h₂,_,h₃,h₄,_⟩ := hx
  exact ⟨norm_pos_iff.mp (by rw [nextNorm _ _ hr]; exact hr),by rw [nextNorm _ _ hr]; rfl,
    h₃,h₁,h₂,h₄⟩

lemma fitGap {x y : FanSlot} {b g : ℝ} (h : Fit x y b g) :
    Gap (y.angle-x.angle) b g := ⟨h.1,h.2.1,((h.2.2).2.2).1,h.2.2.1,(h.2.2).2.1⟩

lemma placedPair (t : ℝ) (x y : FanSlot) (b g r s : ℝ)
    (hx : Ready t x) (hy : Ready t y) (h : Fit x y b g) (hr : 0 < r) (hs : 0 < s)
    (h₁ : r*sine b = s*sine g) :
    DirectedPair (nextPoint x r) (nextPoint y s) ∧ DirectedPair (nextPoint y s) (nextPoint x r) := by
  obtain ⟨hd,hd',hv⟩ := unitTriangle _ _ _ _ _ _ (fitGap h) hr hs h₁
  have hc : (nextPoint y s).point-(nextPoint x r).point =
      (‖(nextPoint y s).point-(nextPoint x r).point‖:ℂ)*unitAt (y.angle+g) := hv
  have hc' : (nextPoint x r).point-(nextPoint y s).point =
      (‖(nextPoint x r).point-(nextPoint y s).point‖:ℂ)*unitAt (x.angle-b) := by
    calc
      (nextPoint x r).point-(nextPoint y s).point =
          -((nextPoint y s).point-(nextPoint x r).point) := (neg_sub _ _).symm
      _ = -((‖(nextPoint y s).point-(nextPoint x r).point‖:ℂ)*unitAt (y.angle+g)) := congrArg Neg.neg hc
      _ = _ := by rw [show y.angle+g = x.angle-b+180 by linarith [(fitGap h).sum],
        unitNeg,mul_neg,neg_neg,norm_sub_rev]
  have hn : (nextPoint x r).point ≠ (nextPoint y s).point :=
    dist_pos.mp (hr.trans hd)
  obtain ⟨h₂,h₃⟩ := fitsProjections t x y b g hx hy h
  refine ⟨⟨by rw [nextNorm _ _ hr]; exact hd,?_⟩,⟨by rw [nextNorm _ _ hs,_root_.dist_comm]; exact hd',?_⟩⟩
  · exact fun u h₄ h₅ => (unitProjection _ _ hc' (sub_ne_zero.mpr hn) _).mpr (h₂ u h₄ h₅)
  · exact fun u h₄ h₅ => (unitProjection _ _ hc (sub_ne_zero.mpr hn.symm) _).mpr (h₃ u h₄ h₅)

lemma sineGap {a b g : ℝ} (h : Gap a b g) : 0 < sine b ∧ 0 < sine g := by
  obtain ⟨hb,hg,hb',hg',h₁⟩ := gapRadian h
  change 0 < Real.sin (rad b) ∧ 0 < Real.sin (rad g)
  exact ⟨Real.sin_pos_of_pos_of_lt_pi hb (by linarith),Real.sin_pos_of_pos_of_lt_pi hg (by linarith)⟩

lemma nextLength {a b g r : ℝ} (h : Gap a b g) (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ r*sine b = s*sine g := by
  obtain ⟨hb,hg⟩ := sineGap h
  exact ⟨_,div_pos (mul_pos hr hb) hg,(div_mul_cancel₀ _ hg.ne').symm⟩

lemma wideDistance {x y : Spoke} (hx : Placed x) (hy : Placed y)
    (h : 120 < y.angle-x.angle) (h' : y.angle-x.angle < 240) :
    ‖x.point‖ < dist x.point y.point ∧ ‖y.point‖ < dist x.point y.point := by
  have h₁ : 0 < ‖x.point‖ := norm_pos_iff.mpr hx.1
  have h₂ : 0 < ‖y.point‖ := norm_pos_iff.mpr hy.1
  have h₃ : proj x.point y.point < 0 := by
    rw [hx.2.1,hy.2.1]
    have hc : Real.cos (rad (x.angle-y.angle)) < 0 := by
      have h₄ : Real.pi/2 < rad (y.angle-x.angle) := by
        rw [← show rad 90 = Real.pi/2 by unfold rad; ring]
        exact radMono (by linarith)
      have h₅ : rad (y.angle-x.angle) < 3*Real.pi/2 := by
        rw [← show rad 270 = 3*Real.pi/2 by unfold rad; ring]
        exact radMono (by linarith)
      rw [← neg_sub,show rad (-(y.angle-x.angle)) = -rad (y.angle-x.angle) by unfold rad; ring,
        Real.cos_neg]
      rw [← sub_add_cancel (rad (y.angle-x.angle)) Real.pi,Real.cos_add_pi]
      exact neg_neg_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)
    have hd : proj ((‖x.point‖:ℂ)*unitAt x.angle) ((‖y.point‖:ℂ)*unitAt y.angle) =
        ‖x.point‖*‖y.point‖*proj (unitAt x.angle) (unitAt y.angle) := by
      simp [proj,Complex.mul_re,Complex.mul_im]
      ring
    rw [hd,unitProj]
    exact mul_neg_of_pos_of_neg (mul_pos h₁ h₂) hc
  have h₄ : dist x.point y.point ^ 2 = ‖x.point‖^2 + ‖y.point‖^2 - 2 * proj x.point y.point := by
    rw [dist_eq_norm,← projSelf,← projSelf,← projSelf]
    simp [proj,Complex.mul_re]
    ring
  constructor <;> nlinarith [sq_nonneg ‖x.point‖,sq_nonneg ‖y.point‖,dist_nonneg (x := x.point) (y := y.point)]


-- L59_outerPair
lemma chordArea (x y : ℂ) (a b : ℝ)
    (hx : x = (‖x‖:ℂ)*unitAt a) (hy : y = (‖y‖:ℂ)*unitAt b) :
    area x y = ‖x‖ * ‖y‖ * Real.sin (rad (b-a)) := by
  conv_lhs => rw [hx,hy]
  rw [radSub,Real.sin_sub]
  simp [unitAt,area,direction,Complex.exp_mul_I,Complex.mul_re,Complex.mul_im,Complex.sin_ofReal_re,Complex.cos_ofReal_re]
  ring

lemma chordPositive (x y : ℂ) (a b : ℝ)
    (hx : x = (‖x‖:ℂ)*unitAt a) (hy : y = (‖y‖:ℂ)*unitAt b)
    (hx' : x ≠ 0) (hy' : y ≠ 0) (h : 0 < b-a) (h' : b-a < 180) :
    0 < area x y := by
  rw [chordArea _ _ _ _ hx hy]
  apply mul_pos (mul_pos (norm_pos_iff.mpr hx') (norm_pos_iff.mpr hy'))
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold rad; positivity
  · rw [← show rad 180 = Real.pi by unfold rad; ring]
    exact radMono h'

lemma chordOrder (x y : ℂ) (a b : ℝ)
    (hx : x = (‖x‖:ℂ)*unitAt a) (hy : y = (‖y‖:ℂ)*unitAt b)
    (h : 0 < area x y) (h' : -180 < b-a) : a < b := by
  by_contra! he
  rw [chordArea _ _ _ _ hx hy] at h
  have h₁ : -Real.pi ≤ rad (b-a) := by
    rw [← show rad (-180) = -Real.pi by unfold rad; ring]
    exact radMono.monotone h'.le
  have h₂ : rad (b-a) ≤ 0 := by
    rw [← show rad 0 = 0 by unfold rad; ring]
    exact radMono.monotone (sub_nonpos.mpr he)
  exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le h₂ h₁))

lemma outerPair (x y z : Spoke) (b g c d : ℝ)
    (hx : Placed x) (hy : Placed y) (hz : Placed z)
    (h : Gap (y.angle-x.angle) b g) (h' : Gap (z.angle-y.angle) c d)
    (ha : z.angle-x.angle < 180)
    (h₁ : y.point-x.point = (‖y.point-x.point‖:ℂ)*unitAt (y.angle+g))
    (h₂ : z.point-y.point = (‖z.point-y.point‖:ℂ)*unitAt (z.angle+d))
    (h₃ : x.hi < x.angle+90-b) (h₄ : z.angle-90+d < z.lo) :
    DirectedPair x z ∧ DirectedPair z x := by
  have h₅ := h.bounds
  have h₆ := h'.bounds
  have hd := wideDistance hx hz (by linarith [h₅.1,h₆.1]) (by linarith)
  obtain ⟨u,v,hg,hcord,_⟩ := pointAngles _ _ _ _ hx.2.1 hz.2.1 hx.1 hz.1
    (by linarith [h₅.1,h₆.1]) ha hd.1 hd.2
  rw [show x.angle+180-u = z.angle+v by linarith [hg.sum]] at hcord
  have h₇ : y.point-x.point ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    have ht := chordPositive _ _ _ _ hx.2.1 hy.2.1 hx.1 hy.1 (by linarith [h₅.1]) h₅.2.1
    rw [he'] at ht
    simp [area] at ht
    linarith
  have h₈ : z.point-y.point ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    have ht := chordPositive _ _ _ _ hy.2.1 hz.2.1 hy.1 hz.1 (by linarith [h₆.1]) h₆.2.1
    rw [he'] at ht
    simp [area] at ht
    linarith
  have h₉ : 0 < area (y.point-x.point) (z.point-y.point) :=
    chordPositive _ _ _ _ h₁ h₂ h₇ h₈
      (by linarith [h₅.2.2.2,h₆.2.2.1,h'.sum])
      (by linarith [h'.sum,h.right,h'.left])
  have h₁₀ : 0 < area (y.point-x.point) (z.point-x.point) := by
    simp [area] at h₉ ⊢
    linarith
  have h₁₁ : 0 < area (z.point-x.point) (z.point-y.point) := by
    simp [area] at h₉ ⊢
    linarith
  have hu : u < b := by
    have he := chordOrder _ _ _ _ h₁ hcord h₁₀
      (by linarith [h₅.2.2.2,hg.right,h₆.1])
    linarith [h.sum,hg.sum]
  have hv : v < d := by
    have he := chordOrder _ _ _ _ hcord h₂ h₁₁
      (by linarith [hg.bounds.2.2.2,h'.right])
    linarith
  have hn : x.point ≠ z.point := dist_pos.mp ((norm_pos_iff.mpr hx.1).trans hd.1)
  have hc : x.point-z.point = (‖x.point-z.point‖:ℂ)*unitAt (x.angle-u) := by
    calc
      x.point-z.point = -(z.point-x.point) := (neg_sub _ _).symm
      _ = -((‖z.point-x.point‖:ℂ)*unitAt (z.angle+v)) := congrArg Neg.neg hcord
      _ = _ := by rw [show z.angle+v = x.angle-u+180 by linarith [hg.sum],unitNeg,mul_neg,
        neg_neg,norm_sub_rev]
  obtain ⟨_,_,hx₁,hx₂,hx₃,hx₄⟩ := hx
  obtain ⟨_,_,hz₁,hz₂,hz₃,hz₄⟩ := hz
  refine ⟨⟨hd.1,?_⟩,⟨by rw [_root_.dist_comm]; exact hd.2,?_⟩⟩
  · intro s hs hs'
    apply (unitProjection _ _ hc (sub_ne_zero.mpr hn) _).mpr
    exact (normalGap _ _ _ _ hg _ ⟨by linarith,by linarith⟩).mpr (by linarith)
  · intro s hs hs'
    apply (unitProjection _ _ hcord (sub_ne_zero.mpr hn.symm) _).mpr
    exact (normalGapRight _ _ _ _ hg _ ⟨by linarith,by linarith⟩).mpr (by linarith)


-- L60_layout
def Layout (s : List Shape) (P : Spoke → Prop) : Prop :=
  ∃ (n : ℕ) (z : Fin n → Shape) (x : Fin n → Spoke), (List.ofFn z).Perm s ∧
    (∀ i, Placed (x i) ∧ WidthOK (z i) ((x i).hi-(x i).lo) ∧ P (x i)) ∧
    ∀ i j, i ≠ j → DirectedPair (x i) (x j)

def WithinSpan (t : ℝ) (x : Spoke) : Prop := 0 ≤ x.lo ∧ x.hi ≤ t

lemma fitWidth (t r : ℝ) (z : Shape) (x : FanSlot) (h : Ready t x)
    (h₁ : x.span = required z) (hv : z.valid) (hr : 0 < r) :
    Placed (nextPoint x r) ∧ WidthOK z ((nextPoint x r).hi-(nextPoint x r).lo) ∧
      WithinSpan t (nextPoint x r) := by
  have h' := h
  obtain ⟨h₃,h₄,h₅,h₆,_,_,h₇⟩ := h'
  refine ⟨nextPlaced t x r h hr,⟨sub_nonneg.mpr (h₄.trans h₅),?_⟩,h₃,h₆⟩
  rcases h₇ with h₇|h₇
  · by_cases he : z = .a
    · exact Or.inl he
    · exact ((positiveWidth _ hv he).ne' (h₁.symm.trans h₇)).elim
  · exact Or.inr (h₁ ▸ h₇)

lemma localLayout (t : ℝ) (ht : 0 ≤ t) (ht' : t < 180)
    (s : List Shape) (h : LocalFit t s) (hv : ∀ z ∈ s, z.valid) : Layout s (WithinSpan t) := by
  rcases h with rfl|⟨a,rfl,ha⟩|⟨a,b,hp,x,y,p,q,h₁,h₂,hx,hy,hxy⟩|
    ⟨a,b,c,hp,x,y,z,p,q,u,v,h₁,h₂,h₃,hx,hy,hz,hxy,hyz⟩
  · refine ⟨0,Fin.elim0,Fin.elim0,List.Perm.refl _,fun i => i.elim0,fun i => i.elim0⟩
  · let x : Spoke := ⟨unitAt (t/2),t/2,0,t⟩
    refine ⟨1,![a],![x],List.Perm.refl _,?_,?_⟩
    · intro i
      fin_cases i
      exact ⟨⟨unitAtNe _,by simp [x,unitAtNorm],by dsimp [x]; linarith,by dsimp [x]; linarith,
        by dsimp [x]; linarith,by dsimp [x]; linarith⟩,by simpa [x] using ha,le_rfl,le_rfl⟩
    · intro i j he
      exact (he (Subsingleton.elim _ _)).elim
  · obtain ⟨r,hr,he⟩ := nextLength (fitGap hxy) (by norm_num : (0:ℝ) < 1)
    obtain ⟨hl,hl'⟩ := placedPair t x y p q 1 r hx hy hxy (by norm_num) hr he
    refine ⟨2,![a,b],![nextPoint x 1,nextPoint y r],hp.symm,?_,?_⟩
    · intro i
      fin_cases i
      · exact fitWidth _ _ _ _ hx h₁ (hv _ (hp.mem_iff.mpr (by simp))) (by norm_num)
      · exact fitWidth _ _ _ _ hy h₂ (hv _ (hp.mem_iff.mpr (by simp))) hr
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hl | exact hl'
  · obtain ⟨r,hr,he⟩ := nextLength (fitGap hxy) (by norm_num : (0:ℝ) < 1)
    obtain ⟨r',hr',he'⟩ := nextLength (fitGap hyz) hr
    obtain ⟨hl,hl'⟩ := placedPair t x y p q 1 r hx hy hxy (by norm_num) hr he
    obtain ⟨hm,hm'⟩ := placedPair t y z u v r r' hy hz hyz hr hr' he'
    have h₄ := (unitTriangle _ _ _ _ _ _ (fitGap hxy) (by norm_num) hr he).2.2
    have h₅ := (unitTriangle _ _ _ _ _ _ (fitGap hyz) hr hr' he').2.2
    obtain ⟨hn,hn'⟩ := outerPair (nextPoint x 1) (nextPoint y r) (nextPoint z r') p q u v
      (nextPlaced t x 1 hx (by norm_num)) (nextPlaced _ _ _ hy hr) (nextPlaced _ _ _ hz hr')
      (fitGap hxy) (fitGap hyz) (by
        change z.angle-x.angle < 180
        linarith [hz.2.2.1,(hz.2.2).2.1,hx.1,hx.2.1]) h₄ h₅
      ((hxy.2.2).2.2).2.1 ((hyz.2.2).2.2).2.2
    refine ⟨3,![a,b,c],![nextPoint x 1,nextPoint y r,nextPoint z r'],hp.symm,?_,?_⟩
    · intro i
      fin_cases i
      · exact fitWidth _ _ _ _ hx h₁ (hv _ (hp.mem_iff.mpr (by simp))) (by norm_num)
      · exact fitWidth _ _ _ _ hy h₂ (hv _ (hp.mem_iff.mpr (by simp))) hr
      · exact fitWidth _ _ _ _ hz h₃ (hv _ (hp.mem_iff.mpr (by simp))) hr'
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hl
      · exact hn
      · exact hl'
      · exact (hij rfl).elim
      · exact hm
      · exact hn'
      · exact hm'
      · exact (hij rfl).elim


-- L61_forward
open Fin.NatCast
def Forward {n : ℕ} [NeZero n] (w b g : Fin n → ℝ) : Prop :=
  (∀ i, Gap (180-b i-g i) (b i) (g i) ∧ b i + g (i-1) < w i) ∧
  (∑ i, (180-b i-g i)) = 360 ∧ (∏ i, sine (b i)) = ∏ i, sine (g i)

lemma forwardWheel {n : ℕ} [NeZero n] {w b g : Fin n → ℝ} (h : LinearWheel w b g) :
    Forward (w ∘ reverseCycle n) (b ∘ reverseCycle n) (g ∘ reverseCycle n) := by
  let σ := reverseCycle n
  change Forward (w ∘ σ) (b ∘ σ) (g ∘ σ)
  refine ⟨?_,?_,?_⟩
  · intro i
    have he : σ (i-1) = σ i + 1 := by change -(i-1) = -i+1; abel
    simp only [Function.comp_apply,he]
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.1 (σ i)
    exact ⟨⟨h₁,h₂,by ring,by linarith,by linarith⟩,h₅⟩
  · simp only [Function.comp_apply]
    rw [Fintype.sum_equiv σ _ (fun i => 180-b i-g i) (fun _ => rfl)]
    have hs := h.2.1
    rw [Finset.sum_add_distrib] at hs
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  · simp only [Function.comp_apply]
    rw [Fintype.prod_equiv σ _ (fun i => sine (b i)) (fun _ => rfl),
      Fintype.prod_equiv σ _ (fun i => sine (g i)) (fun _ => rfl)]
    exact h.2.2

noncomputable def arcSum {n : ℕ} [NeZero n] (a : Fin n → ℝ) (i : Fin n) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, a (i+↑k)

lemma arcNext {n : ℕ} [NeZero n] (a : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    arcSum a i (m+1) = arcSum a i m + a (i+↑m) := Finset.sum_range_succ _ _

lemma arcFull {n : ℕ} [NeZero n] (a : Fin n → ℝ) (i : Fin n) :
    arcSum a i n = ∑ j, a j := by
  unfold arcSum
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun j => by
    change a (i+(j.val:Fin n)) = a (i+j)
    rw [Fin.cast_val_eq_self])

lemma cycleAngles {n : ℕ} [NeZero n] (a : Fin n → ℝ) (ha : (∑ i, a i) = 360) :
    ∃ θ : Fin n → ℝ, ∀ i, unitAt (θ i + a i) = unitAt (θ (i+1)) := by
  let θ := fun i : Fin n => arcSum a 0 i.val
  refine ⟨θ,?_⟩
  intro i
  have h : θ i + a i = arcSum a 0 (i.val+1) := by
    rw [arcNext,zero_add,Fin.cast_val_eq_self]
  rw [h]
  by_cases he : i+1 = 0
  · rw [he,(cycleLast i).mp he,arcFull,ha]
    have h₁ : θ 0 = 0 := by simp [θ,arcSum]
    rw [h₁,← unitAtFull 0,zero_add]
  · have h₁ : (i+1).val = i.val+1 := by
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt
        (lt_of_le_of_ne i.isLt (mt (cycleLast i).mpr he))]
    unfold θ
    rw [h₁]


-- L62_cyclePoints
def Loop {n : ℕ} [NeZero n] (z : Fin n → Shape) (x : Fin n → Spoke) (b g : Fin n → ℝ) : Prop :=
  Forward (degrees ∘ z) b g ∧
    (∀ i, Placed (x i) ∧ WidthOK (z i) ((x i).hi-(x i).lo) ∧
      (x i).angle-90+g (i-1) < (x i).lo ∧ (x i).hi < (x i).angle+90-b i) ∧
    (∀ i, unitAt ((x i).angle+(180-b i-g i)) = unitAt (x (i+1)).angle) ∧
    ∀ i, (x (i+1)).point - (x i).point =
      (‖(x (i+1)).point-(x i).point‖:ℂ)*unitAt ((x i).angle+180-b i) ∧
      ‖(x i).point‖ < dist (x i).point (x (i+1)).point ∧
      ‖(x (i+1)).point‖ < dist (x i).point (x (i+1)).point

lemma freeInterval (z : Shape) (θ b g : ℝ) (hb : 0 < b) (hb' : b < 90)
    (hg : 0 < g) (hg' : g < 90) (h : b+g < degrees z) :
    ∃ l u : ℝ, θ-90+g < l ∧ l ≤ θ ∧ θ ≤ u ∧ u < θ+90-b ∧ WidthOK z (u-l) := by
  let δ := min (90-b) (min (90-g) (degrees z-b-g))
  have h₁ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have h₂ : δ ≤ 90-b := min_le_left _ _
  have h₃ : δ ≤ 90-g := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ degrees z-b-g := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ-90+g+δ/4,θ+90-b-δ/4,by linarith,by linarith,by linarith,by linarith,
    by linarith,Or.inr ?_⟩
  unfold required
  linarith

lemma cyclePoints {n : ℕ} [NeZero n] (z : Fin n → Shape) (b g : Fin n → ℝ)
    (h : Forward (degrees ∘ z) b g) : ∃ x, Loop z x b g := by
  let a := fun i => 180-b i-g i
  obtain ⟨θ,hθ⟩ := cycleAngles a h.2.1
  obtain ⟨r,hr,hs⟩ := sineLengths (fun i => rad (b i)) (fun i => rad (g i))
    (fun i => (sineGap (h.1 i).1).1) (fun i => (sineGap (h.1 i).1).2) h.2.2
  have h₁ : ∀ i, ∃ l u : ℝ, θ i-90+g (i-1) < l ∧ l ≤ θ i ∧ θ i ≤ u ∧
      u < θ i+90-b i ∧ WidthOK (z i) (u-l) := by
    intro i
    have hi := (h.1 i).1
    have hj := (h.1 (i-1)).1
    exact freeInterval _ _ _ _ hi.left hi.bounds.2.2.1 hj.right hj.bounds.2.2.2 (h.1 i).2
  choose l u hu using h₁
  let x := fun i => Spoke.mk ((r i:ℂ)*unitAt (θ i)) (θ i) (l i) (u i)
  have hn : ∀ i, ‖(x i).point‖ = r i := by
    intro i
    simp [x,norm_mul,unitAtNorm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr i)]
  refine ⟨x,h,?_,hθ,?_⟩
  · intro i
    obtain ⟨h₂,h₃,h₄,h₅,h₆⟩ := hu i
    exact ⟨⟨norm_pos_iff.mp (by rw [hn]; exact hr i),by rw [hn],
      by dsimp [x]; linarith [(h.1 (i-1)).1.right],h₃,h₄,
      by dsimp [x]; linarith [(h.1 i).1.left]⟩,h₆,h₂,h₅⟩
  · intro i
    have hi := (h.1 i).1
    have hgap : Gap ((θ i+a i)-θ i) (b i) (g i) := by rw [add_sub_cancel_left]; exact hi
    have h₃ := unitTriangle _ _ _ _ _ _ hgap (hr i) (hr (i+1)) (hs i)
    dsimp only at h₃
    rw [hθ i,show θ i+a i+g i = θ i+180-b i by unfold a; ring] at h₃
    rw [hn,hn]
    exact ⟨h₃.2.2,h₃.1,h₃.2.1⟩


-- L63_cycleProjection
lemma arcUnit {n : ℕ} [NeZero n] {z : Fin n → Shape} {x : Fin n → Spoke} {b g : Fin n → ℝ}
    (h : Loop z x b g) (i : Fin n) (k : ℕ) :
    unitAt ((x i).angle + arcSum (fun j => 180-b j-g j) i k) = unitAt (x (i+↑k)).angle := by
  induction k with
  | zero => simp [arcSum]
  | succ k ih =>
    rw [arcNext,← add_assoc,unitAtAdd,ih,← unitAtAdd,h.2.2.1]
    simp only [Nat.cast_add,Nat.cast_one,add_assoc]

lemma arcGrowth {n : ℕ} [NeZero n] (a : Fin n → ℝ) (ha : ∀ i, 60 < a i)
    (i : Fin n) (k : ℕ) : 60 * (k:ℝ) ≤ arcSum a i k := by
  induction k with
  | zero => simp [arcSum]
  | succ k ih =>
    rw [arcNext,Nat.cast_succ]
    linarith [ha (i+↑k)]

lemma arcEnd {n : ℕ} [NeZero n] (a : Fin n → ℝ) (ha : ∑ i, a i = 360)
    (i : Fin n) : arcSum a i (n-1) = 360-a (i-1) := by
  have hn : 0 < n := NeZero.pos _
  have h₁ := arcNext a i (n-1)
  rw [Nat.sub_add_cancel hn,arcFull,ha] at h₁
  have h₂ : (↑(n-1) : Fin n) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      _ = (↑(n-1+1):Fin n) := by rw [Nat.cast_add,Nat.cast_one]
      _ = 0 := by rw [Nat.sub_add_cancel hn,Fin.natCast_self]
  rw [h₂,← sub_eq_add_neg] at h₁
  linarith

lemma loopAngles {n : ℕ} [NeZero n] {z : Fin n → Shape} {x : Fin n → Spoke} {b g : Fin n → ℝ}
    (h : Loop z x b g) (i : Fin n) (s : ℝ) (hs : (x i).lo ≤ s) (hs' : s ≤ (x i).hi) :
    let d := fun k => (x i).angle + arcSum (fun j => 180-b j-g j) i k + 90 - b (i+↑k) - s
    (∀ k < n, 0 < d k ∧ d k < 360) ∧ (∀ j k, j < k → d j < d k) ∧ d 0 < 180 := by
  let d := fun k => (x i).angle + arcSum (fun j => 180-b j-g j) i k + 90 - b (i+↑k) - s
  have hi : StrictMono d := by
    apply strictMono_nat_of_lt_succ
    intro k
    let j := i+(k:Fin n)
    have h₁ := ((h.1.1 j).1.bounds).2.2.2
    have h₂ := ((h.1.1 (j+1)).1.bounds).2.2.1
    unfold d
    rw [arcNext,Nat.cast_add,Nat.cast_one,← add_assoc i (k:Fin n) 1]
    change g j < 90 at h₁
    change b (j+1) < 90 at h₂
    dsimp [j] at h₁ h₂
    linarith
  have h₀ : 0 < d 0 := by
    simp [d,arcSum]
    linarith [(h.2.1 i).2.2.2]
  have h₃ : d (n-1) < 360 := by
    have hn : 0 < n := NeZero.pos _
    have h₄ : (↑(n-1) : Fin n) = -1 := by
      apply eq_neg_iff_add_eq_zero.mpr
      calc
        _ = (↑(n-1+1):Fin n) := by rw [Nat.cast_add,Nat.cast_one]
        _ = 0 := by rw [Nat.sub_add_cancel hn,Fin.natCast_self]
    unfold d
    rw [arcEnd _ h.1.2.1,h₄,← sub_eq_add_neg]
    linarith [(h.2.1 i).2.2.1]
  refine ⟨fun k hk => ⟨h₀.trans_le (hi.monotone (Nat.zero_le k)),
    (hi.monotone (show k ≤ n-1 by omega)).trans_lt h₃⟩,fun _ _ hlt => hi hlt,?_⟩
  simp [d,arcSum]
  linarith [(h.2.1 i).2.2.1,(h.1.1 i).1.left,(h.1.1 (i-1)).1.right]

lemma loopChord {n : ℕ} [NeZero n] {z : Fin n → Shape} {x : Fin n → Spoke} {b g : Fin n → ℝ}
    (h : Loop z x b g) (i : Fin n) (s : ℝ) (k : ℕ) :
    let a := (x i).angle + arcSum (fun j => 180-b j-g j) i k
    let j := i+(k:Fin n)
    proj ((x j).point - (x (j+1)).point) (unitAt s) =
      ‖(x (j+1)).point-(x j).point‖ * Real.sin (rad (a+90-b j-s)) := by
  let a := (x i).angle + arcSum (fun j => 180-b j-g j) i k
  let j := i+(k:Fin n)
  have hc := (h.2.2.2 j).1
  have h₁ : unitAt (a+180-b j) = unitAt ((x j).angle+180-b j) := by
    rw [show a+180-b j = a+(180-b j) by ring,show (x j).angle+180-b j = (x j).angle+(180-b j) by ring,
      unitAtAdd a (180-b j),unitAtAdd (x j).angle (180-b j),arcUnit h i k]
  change proj ((x j).point - (x (j+1)).point) (unitAt s) =
    ‖(x (j+1)).point-(x j).point‖ * Real.sin (rad (a+90-b j-s))
  conv_lhs => rw [← neg_sub,hc,← h₁,show a+180-b j = a-b j+180 by ring,unitNeg,mul_neg,neg_neg]
  change proj ((‖(x (j+1)).point-(x j).point‖:ℂ)*unitAt (a-b j)) (unitAt s) = _
  rw [← Complex.real_smul, show ‖(x (j+1)).point-(x j).point‖ • unitAt (a-b j) =
    ‖(x (j+1)).point-(x j).point‖ • unitAt (a-b j) - (0:ℝ) • 0 by simp,
    projLin,zero_mul,sub_zero,unitProj]
  rw [show rad (a+90-b j-s) = rad (a-b j-s)+Real.pi/2 by unfold rad; ring,Real.sin_add_pi_div_two]

lemma cycleProjection {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {z : Fin n → Shape} {x : Fin n → Spoke} {b g : Fin n → ℝ}
    (h : Loop z x b g) (i : Fin n) (k : ℕ) (hk : 0 < k) (hk' : k < n)
    (s : ℝ) (hs : (x i).lo ≤ s) (hs' : s ≤ (x i).hi) :
    0 < proj ((x i).point - (x (i+↑k)).point) (unitAt s) := by
  let r := fun j : ℕ => ‖(x (i+↑j+1)).point-(x (i+↑j)).point‖
  let d := fun j : ℕ => (x i).angle + arcSum (fun j => 180-b j-g j) i j + 90 - b (i+↑j) - s
  let θ := fun j => rad (d j)
  obtain ⟨h₁,h₂,h₃⟩ := loopAngles h i s hs hs'
  have hr : ∀ j < n, 0 < r j := by
    intro j _
    have ht := (h.2.2.2 (i+↑j)).2.1
    rw [_root_.dist_comm,dist_eq_norm] at ht
    exact (norm_nonneg _).trans_lt ht
  have ht : ∀ j < n, 0 ≤ θ j ∧ θ j < 2*Real.pi := by
    intro j hj
    have hp : 0 < d j ∧ d j < 360 := h₁ j hj
    have hp₀ := radMono hp.1
    rw [show rad 0 = 0 by unfold rad; ring] at hp₀
    refine ⟨hp₀.le,?_⟩
    rw [← show rad 360 = 2*Real.pi by unfold rad; ring]
    exact radMono hp.2
  have hsum : ∀ m : ℕ, (∑ j ∈ Finset.range m, r j * Real.sin (θ j)) =
      proj ((x i).point-(x (i+↑m)).point) (unitAt s) := by
    intro m
    induction m with
    | zero => simp [proj]
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,← loopChord h i s m,Nat.cast_add,Nat.cast_one,← add_assoc]
      simp [proj,Complex.mul_re]
      ring
  have hzero : (∑ j ∈ Finset.range n, r j * Real.sin (θ j)) = 0 := by
    rw [hsum,Fin.natCast_self]
    simp [proj]
  rw [← hsum]
  by_cases he : k = 1
  · rw [he,Finset.sum_range_one]
    have hp : 0 < d 0 := (h₁ 0 (by omega)).1
    have hq : θ 0 < Real.pi := by
      rw [← show rad 180 = Real.pi by unfold rad; ring]
      exact radMono h₃
    have hp₀ := radMono hp
    rw [show rad 0 = 0 by unfold rad; ring] at hp₀
    exact mul_pos (hr 0 (by omega)) (Real.sin_pos_of_pos_of_lt_pi hp₀ hq)
  · exact convexSide n k (by omega) hk' _ _ hr ht (fun i j hij _ => radMono (h₂ i j hij)) hzero


-- L64_centerLayout
lemma arcNarrow {n : ℕ} [NeZero n] (a : Fin n → ℝ) (ha : ∀ i, 60 < a i)
    (hs : ∑ i, a i = 360) (i : Fin n) (k : ℕ) (hk : 2 ≤ k) (hk' : k+1 < n) :
    120 < arcSum a i k ∧ arcSum a i k < 240 := by
  have h₁ : 60*(k:ℝ) < arcSum a i k := by
    cases k with
    | zero => omega
    | succ k =>
      rw [arcNext,Nat.cast_succ]
      linarith [arcGrowth a ha i k,ha (i+↑k)]
  have h₂ : 60*((n-k:ℕ):ℝ) < arcSum a (i+↑k) (n-k) := by
    have he : 0 < n-k := by omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [hm,arcNext,Nat.cast_succ]
    linarith [arcGrowth a ha (i+↑k) m,ha (i+↑k+↑m)]
  have h₃ : arcSum a i k + arcSum a (i+↑k) (n-k) = 360 := by
    rw [← hs,← arcFull a i]
    unfold arcSum
    rw [← show Finset.range (k+(n-k)) = Finset.range n by congr 1; omega,Finset.sum_range_add]
    apply congrArg (fun x => (∑ j ∈ Finset.range k, a (i+↑j)) + x)
    exact Finset.sum_congr rfl (fun j _ => by rw [Nat.cast_add,add_assoc])
  have h₄ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₅ : (2:ℝ) ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ n-k by omega)
  exact ⟨by linarith,by linarith⟩

lemma cycleDistance {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {z : Fin n → Shape} {x : Fin n → Spoke} {b g : Fin n → ℝ}
    (h : Loop z x b g) (i j : Fin n) (hne : i ≠ j) :
    ‖(x i).point‖ < dist (x i).point (x j).point := by
  let k := (j-i).val
  have hk : k < n := (j-i).isLt
  have he : i+(k:Fin n) = j := by
    unfold k
    rw [Fin.cast_val_eq_self]
    abel
  have h₁ : 0 < k := by
    by_contra! h₁
    have h₂ : k = 0 := by omega
    rw [h₂,Nat.cast_zero,add_zero] at he
    exact hne he
  by_cases h₂ : k = 1
  · rw [h₂,Nat.cast_one] at he
    rw [← he]
    exact (h.2.2.2 i).2.1
  by_cases h₃ : k+1 = n
  · have hi : j+1 = i := by
      rw [← he,add_assoc,← Nat.cast_one,← Nat.cast_add,h₃,
        Fin.natCast_self,add_zero]
    rw [_root_.dist_comm,← hi]
    exact (h.2.2.2 j).2.2
  let a := fun m => 180-b m-g m
  obtain ⟨h₄,h₅⟩ := arcNarrow a (fun i => (h.1.1 i).1.bounds.1) h.1.2.1 i k (by omega) (by omega)
  let u := (x i).angle+arcSum a i k
  let y := Spoke.mk (x j).point u u u
  have hy : Placed y := by
    refine ⟨(h.2.1 j).1.1,?_,by dsimp [y]; linarith,le_rfl,le_rfl,by dsimp [y]; linarith⟩
    change (x j).point = (‖(x j).point‖:ℂ)*unitAt ((x i).angle+arcSum a i k)
    rw [arcUnit h i k,he]
    exact (h.2.1 j).1.2.1
  exact (wideDistance (h.2.1 i).1 hy (by dsimp [y,u]; linarith)
    (by dsimp [y,u]; linarith)).1

lemma cyclePairs {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {z : Fin n → Shape} {x : Fin n → Spoke} {b g : Fin n → ℝ}
    (h : Loop z x b g) (i j : Fin n) (hne : i ≠ j) :
    DirectedPair (x i) (x j) := by
  refine ⟨cycleDistance hn h i j hne,?_⟩
  intro s hs hs'
  let k := (j-i).val
  have hk : k < n := (j-i).isLt
  have he : i+(k:Fin n) = j := by
    unfold k
    rw [Fin.cast_val_eq_self]
    abel
  have h₁ : 0 < k := by
    by_contra! h₁
    have h₂ : k = 0 := by omega
    rw [h₂,Nat.cast_zero,add_zero] at he
    exact hne he
  rw [← he]
  exact cycleProjection hn h i k h₁ hk s hs hs'

lemma wheelLayout {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (z : Fin n → Shape) (b g : Fin n → ℝ) (h : LinearWheel (degrees ∘ z) b g) :
    Layout (List.ofFn z) (fun _ => True) := by
  obtain ⟨x,hx⟩ := cyclePoints (z ∘ reverseCycle n) _ _ (forwardWheel h)
  exact ⟨n,_,x,(reverseCycle n).ofFn_comp_perm z,fun i =>
    ⟨(hx.2.1 i).1,(hx.2.1 i).2.1,trivial⟩,cyclePairs hn hx⟩

lemma layoutPerm {s u : List Shape} (h : s.Perm u) {P : Spoke → Prop} (hx : Layout u P) :
    Layout s P := by
  obtain ⟨n,z,x,hz,ha,hb⟩ := hx
  exact ⟨n,z,x,hz.trans h.symm,ha,hb⟩

lemma fullDegrees (a : Shape) (h : a.valid) : 0 < degrees a ∧ degrees a ≤ 180 := by
  by_cases he : a = .a
  · norm_num [he,degrees,weight]
  obtain ⟨h₁,h₂,_⟩ := shapeDegrees a h he
  exact ⟨h₁,by linarith⟩

lemma fourLayout (s : List Shape) (hs : s.length = 4)
    (hv : ∀ x ∈ s, x.valid) (h : 384 < (s.map weight).sum) :
    Layout s (fun _ => True) := by
  classical
  let l := s.mergeSort (fun a b => decide (degrees b ≤ degrees a))
  have hp : l.Perm s := List.mergeSort_perm _ _
  have hm : l.Pairwise (fun a b => degrees b ≤ degrees a) := by
    simpa [l] using (List.pairwise_mergeSort (le := fun a b => decide (degrees b ≤ degrees a))
      (fun _ _ _ h₁ h₂ => by simp at h₁ h₂ ⊢; exact h₂.trans h₁)
      (fun x y => by simpa using le_total (degrees y) (degrees x)) s)
  have hl : l.length = 4 := hp.length_eq.trans hs
  have hv' : ∀ x ∈ l, x.valid := fun x hx => hv x (hp.mem_iff.mp hx)
  have ht : 384 < (l.map weight).sum := by rw [(hp.map weight).sum_eq]; exact h
  apply layoutPerm hp.symm
  match l with
  | [a,b,c,d] =>
    have h₁ := (List.pairwise_cons.mp hm).1 b (by simp)
    have h₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hm).2).1 c (by simp)
    have h₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hm).2).2).1 d (by simp)
    have h₄ : 360 < degrees a+degrees b+degrees c+degrees d := by
      have he := totalDegrees [a,b,c,d]
      have hq : (384:ℝ) < (([a,b,c,d].map weight).sum : ℝ) := by exact_mod_cast ht
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at he hq
      linarith
    obtain ⟨x,y,hxy⟩ := fourSpokes _ _ _ _ (fullDegrees a (hv' _ (by simp))).2
      (fullDegrees d (hv' _ (by simp))).1 h₁ h₂ h₃ h₄
    have hw : LinearWheel (degrees ∘ ![a,d,b,c]) x y := by
      have he : degrees ∘ ![a,d,b,c] = ![degrees a,degrees d,degrees b,degrees c] := by
        funext i
        fin_cases i <;> rfl
      rw [he]
      refine ⟨?_,?_,hxy.2⟩
      · intro i
        obtain ⟨h₅,h₆,h₇,h₈⟩ := hxy.1 i
        exact ⟨h₅,h₆,by linarith,by linarith,h₈⟩
      · have hs' : (∑ i, (x i+y i)) = ∑ _ : Fin 4, (90:ℝ) :=
          Finset.sum_congr rfl (fun i _ => (hxy.1 i).2.2.1)
        rw [hs']
        norm_num
    apply layoutPerm _ (wheelLayout (by decide) _ _ _ hw)
    change [a,b,c,d].Perm [a,d,b,c]
    exact (List.perm_append_comm (l₁ := [b,c]) (l₂ := [d])).cons a
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hl

lemma centerLayout (s : List Shape) (hc : Center s) (hv : ∀ x ∈ s, x.valid) :
    Layout s (fun _ => True) := by
  unfold Center at hc
  dsimp only at hc
  rcases hc with h|⟨h₁,h₂,h₃⟩|⟨h₁,h₄⟩
  · match s with
    | [] => exact ⟨0,Fin.elim0,Fin.elim0,List.Perm.refl _,fun i => i.elim0,fun i => i.elim0⟩
    | [a] =>
      let x := Spoke.mk (unitAt 0) 0 (-90+degrees a/4) (90-degrees a/4)
      have hq := fullDegrees a (hv _ (by simp))
      refine ⟨1,![a],![x],List.Perm.refl _,?_,fun i j h => (h (Subsingleton.elim _ _)).elim⟩
      intro i
      fin_cases i
      refine ⟨⟨unitAtNe _,by simp [x,unitAtNorm],by dsimp [x]; linarith,
        by dsimp [x]; linarith,by dsimp [x]; linarith,by dsimp [x]; linarith⟩,
        ⟨by dsimp [x]; linarith,Or.inr ?_⟩,trivial⟩
      dsimp [x,required]
      linarith
    | [a,b] =>
      let x := Spoke.mk (unitAt 0) 0 (-90+degrees a/4) (90-degrees a/4)
      let y := Spoke.mk (unitAt 180) 180 (90+degrees b/4) (270-degrees b/4)
      have ha := fullDegrees a (hv _ (by simp))
      have hb := fullDegrees b (hv _ (by simp))
      have hx : Placed x := by
        refine ⟨unitAtNe _,by simp [x,unitAtNorm],?_,?_,?_,?_⟩ <;> dsimp [x] <;> linarith
      have hy : Placed y := by
        refine ⟨unitAtNe _,by simp [y,unitAtNorm],?_,?_,?_,?_⟩ <;> dsimp [y] <;> linarith
      have hd := wideDistance hx hy (by norm_num [x,y]) (by norm_num [x,y])
      refine ⟨2,![a,b],![x,y],List.Perm.refl _,?_,?_⟩
      · intro i
        fin_cases i
        · exact ⟨hx,⟨by dsimp [x]; linarith,Or.inr (by dsimp [x,required]; linarith)⟩,trivial⟩
        · exact ⟨hy,⟨by dsimp [y]; linarith,Or.inr (by dsimp [y,required]; linarith)⟩,trivial⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · refine ⟨hd.1,?_⟩
          intro u hu hu'
          change 0 < proj (unitAt 0-unitAt 180) (unitAt u)
          rw [show unitAt 180 = -unitAt 0 by simpa using unitNeg 0]
          change x.lo ≤ u at hu
          change u ≤ x.hi at hu'
          dsimp [x] at hu hu'
          have h₄ := (insideDual 0 u (by linarith) (by linarith)).mpr ⟨by linarith,by linarith⟩
          simp [proj,Complex.mul_re] at h₄ ⊢
          linarith
        · refine ⟨by rw [_root_.dist_comm]; exact hd.2,?_⟩
          intro u hu hu'
          change 0 < proj (unitAt 180-unitAt 0) (unitAt u)
          rw [show unitAt 0 = -unitAt 180 by simpa using (congrArg Neg.neg (unitNeg 0)).symm]
          change y.lo ≤ u at hu
          change u ≤ y.hi at hu'
          dsimp [y] at hu hu'
          have h₄ := (insideDual 180 u (by linarith) (by linarith)).mpr ⟨by linarith,by linarith⟩
          simp [proj,Complex.mul_re] at h₄ ⊢
          linarith
        · exact (hij rfl).elim
    | _::_::_::_ => simp at h
  · by_cases he : s.length = 4
    · apply fourLayout s he hv
      rw [he] at h₃
      rw [show (192:ℚ) * ((4-2:ℕ):ℚ) = 384 by norm_num] at h₃
      exact h₃
    · have hs : s.length = 3 := by omega
      rw [hs] at h₃
      obtain ⟨f,rfl⟩ : ∃ f : Fin 3 → Shape, List.ofFn f = s :=
        ⟨_,(List.ofFn_congr hs s.get).symm.trans (List.ofFn_get s)⟩
      have hi : 180 < ∑ i, degrees (f i) := by
        rw [degreesTotal]
        have ht : (192:ℝ) < ((List.ofFn f).map weight).sum := by
          rw [show (192:ℚ) * ((3-2:ℕ):ℚ) = 192 by norm_num] at h₃
          exact_mod_cast h₃
        linarith
      obtain ⟨b,g,h⟩ := threeSpokes (degrees ∘ f)
        (fun i => (fullDegrees _ (hv _ ((List.mem_ofFn' f _).mpr ⟨i,rfl⟩))).1) hi
      exact wheelLayout (by decide) _ _ _ h
  · have h : Center s := Or.inr (Or.inr ⟨h₁,h₄⟩)
    obtain ⟨f,b,g,hp,hw⟩ := (fiveCenter s h₁ hv).mp h
    apply layoutPerm hp.symm
    exact wheelLayout (by decide) _ b g ⟨hw.1,by rw [hw.2.1]; norm_num,hw.2.2⟩














-- L65_assign
lemma liftLabels {I : Type} (z : I → Shape) (s : List Shape) (l : List I)
    (h : (l.map z).Perm s) : ∃ r : List I, r.Perm l ∧ r.map z = s := by
  classical
  induction s generalizing l with
  | nil =>
    have h₁ : l = [] := by simpa using h.length_eq
    exact ⟨[],by rw [h₁],rfl⟩
  | cons a s ih =>
    obtain ⟨i,hi,he⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_cons_self))
    have hp : l.Perm (i::l.erase i) := List.perm_cons_erase hi
    have h₁ := (hp.map z).symm.trans h
    rw [List.map_cons,he] at h₁
    obtain ⟨r,hr,hr'⟩ := ih (l.erase i) h₁.cons_inv
    exact ⟨i::r,(hr.cons i).trans hp.symm,by rw [List.map_cons,he,hr']⟩


lemma layoutAssign (l : List V) (hn : l.Nodup) (f : V → Shape) (P : Spoke → Prop)
    (h : Layout (l.map f) P) :
    ∃ q : V → Spoke, (∀ w ∈ l, Placed (q w) ∧ WidthOK (f w) ((q w).hi-(q w).lo) ∧ P (q w)) ∧
      ∀ u ∈ l, ∀ w ∈ l, u ≠ w → DirectedPair (q u) (q w) := by
  classical
  obtain ⟨n,z,x,hp,hx,hy⟩ := h
  rw [List.ofFn_eq_map] at hp
  obtain ⟨r,hr,he⟩ := liftLabels z _ _ hp
  have hlen : r.length = l.length := by simpa using congrArg List.length he
  have hn' : r.Nodup := hr.nodup_iff.mpr (List.nodup_finRange n)
  let j := fun i : Fin l.length => r.get (Fin.cast hlen.symm i)
  have hj : Function.Injective j := fun i k h => Fin.cast_injective hlen.symm
    ((List.nodup_iff_injective_get.mp hn') h)
  have h₁ : ∀ i, z (j i) = f (l.get i) := by
    intro i
    have h₂ := congrArg (fun a : List Shape => a[i.val]?) he
    simp [j, List.getElem?_map, List.getElem?_eq_getElem, i.isLt,hlen] at h₂
    exact h₂
  let q := fun v => if h : v ∈ l then x (j ((List.mem_iff_get.mp h).choose))
    else Spoke.mk 0 0 0 0
  have hq : ∀ i, q (l.get i) = x (j i) := by
    intro i
    have hi := List.get_mem l i
    have he' := (List.mem_iff_get.mp hi).choose_spec
    have he'' := (List.nodup_iff_injective_get.mp hn) he'
    simp [q,hi,he'']
  refine ⟨q,?_,?_⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    rw [hq,← h₁]
    exact hx _
  · intro u hu v hv hne
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hv
    rw [hq,hq]
    exact hy _ _ (hj.ne (fun e => hne (congrArg l.get e)))


-- L66_shell
def DrawnSide (G : SimpleGraph V) (r v : V) (l u : ℝ) : Prop :=
  ∃ p : V → ℂ, p v = 0 ∧ CutOn G p (Below G r v) ∧
    ∀ a b, Internal G r v a b → p b-p a ≠ 0 ∧
      ∃ s, l ≤ s ∧ s ≤ u ∧ p b-p a = (‖p b-p a‖:ℂ)*unitAt s

lemma placedProjection {x : Spoke} (h : Placed x) (s : ℝ)
    (hs : x.lo ≤ s) (hs' : s ≤ x.hi) : 0 < proj x.point (unitAt s) := by
  obtain ⟨hn,he,h₁,h₂,h₃,h₄⟩ := h
  apply (unitProjection x.point _ he hn _).mpr
  exact (insideDual _ _ (by linarith) (by linarith)).mpr ⟨by linarith,by linarith⟩

lemma scaledDirection (u : ℂ) (a r : ℝ) (hr : 0 < r) (h : u = (‖u‖:ℂ)*unitAt a) :
    r • u = (‖r • u‖:ℂ)*unitAt a := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,Complex.ofReal_mul,Complex.real_smul]
  conv_lhs => rw [h]
  rw [mul_assoc]

lemma placeShell (ht : G.IsTree) {v : V} {P : V → Prop} (hP : Shell G v P)
    (q : V → Spoke)
    (hq : ∀ w, G.Adj v w → P w → Placed (q w) ∧ DrawnSide G v w (q w).lo (q w).hi)
    (hp : ∀ u w, G.Adj v u → G.Adj v w → P u → P w → u ≠ w → DirectedPair (q u) (q w)) :
    ∃ f : V → ℂ, f v = 0 ∧ CutOn G f P ∧
      (∀ w, G.Adj v w → P w → f w = (q w).point) ∧
      ∀ w, G.Adj v w → P w → ∀ a b, Internal G v w a b → f b-f a ≠ 0 ∧
        ∃ s, (q w).lo ≤ s ∧ s ≤ (q w).hi ∧ f b-f a = (‖f b-f a‖:ℂ)*unitAt s := by
  classical
  have h₁ : ∀ w, ∃ p : V → ℂ, G.Adj v w → P w → p w = 0 ∧ CutOn G p (Below G v w) ∧
      ∀ a b, Internal G v w a b → p b-p a ≠ 0 ∧
        ∃ s, (q w).lo ≤ s ∧ s ≤ (q w).hi ∧ p b-p a = (‖p b-p a‖:ℂ)*unitAt s := by
    intro w
    by_cases he : G.Adj v w ∧ P w
    · obtain ⟨p,hp'⟩ := (hq w he.1 he.2).2
      exact ⟨p,fun _ _ => hp'⟩
    · exact ⟨fun _ => 0,fun hu hv => (he ⟨hu,hv⟩).elim⟩
  choose p hp' using h₁
  have along (x y : ℂ) (s : ℝ) (he : x = (‖x‖:ℂ)*unitAt s) (hn : x ≠ 0)
      (hp : 0 < proj y (unitAt s)) : 0 < proj y x := by
    rw [projSym y x,he,← Complex.real_smul,show ‖x‖ • unitAt s =
      ‖x‖ • unitAt s - (0:ℝ) • 0 by simp,projLin,zero_mul,sub_zero,projSym]
    exact mul_pos (norm_pos_iff.mpr hn) hp
  have hg : GlueOK G v P p (fun w => (q w).point) := by
    constructor
    · intro w hw hw'
      obtain ⟨h₂,h₃,h₄⟩ := hp' w hw hw'
      refine ⟨(hq w hw hw').1.1,h₂,h₃,?_⟩
      intro a b hab
      obtain ⟨hn,s,hs,hs',he⟩ := h₄ a b hab
      apply along _ _ _ he hn
      exact placedProjection (hq w hw hw').1 s hs hs'
    · intro u w hu hw hu' hw' hne
      refine ⟨by rw [_root_.dist_comm]; exact (hp w u hw hu hw' hu' hne.symm).1,?_⟩
      intro a b hab
      obtain ⟨hn,s,hs,hs',he⟩ := (hp' u hu hu').2.2 a b hab
      apply along _ _ _ he hn
      exact (hp u w hu hw hu' hw' hne).2 s hs hs'
  obtain ⟨f,hf,hc,hw,r,hr,he⟩ := joinCuts ht hP hg
  refine ⟨f,hf,hc,hw,?_⟩
  intro w ha ha' a b hab
  obtain ⟨hn,s,hs,hs',h₂⟩ := (hp' w ha ha').2.2 a b hab
  rw [he w ha ha' a b hab]
  exact ⟨smul_ne_zero hr.ne' hn,s,hs,hs',scaledDirection _ _ _ hr h₂⟩


-- L67_build
lemma subMark (ht : G.IsTree) {r v w : V} (hr : G.Adj r v)
    (hw : G.Adj v w) (hne : w ≠ r) (f : V → Shape)
    (hf : ∀ x, Below G r v x → ∃ s, (children G r f x).Perm s ∧ Grow s (f x)) :
    Marked G v w (f w) := by
  refine ⟨f,rfl,?_⟩
  intro x hx
  have h₁ := nestedSide ht hr hw hne hx
  have he : x ≠ v := by
    intro he
    subst x
    unfold Below at hx
    simp at hx
  rw [← inheritChildren ht f hr h₁ he]
  exact hf x h₁

lemma rotateSide {r v : V} (l u : ℝ) (h : DrawnSide G r v 0 (u-l)) :
    DrawnSide G r v l u := by
  obtain ⟨p,hp,hc,hd⟩ := h
  refine ⟨fun x => unitAt l * p x,by simp [hp],?_,?_⟩
  · intro a b x hab ha hb hx h
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,← mul_sub,norm_mul,norm_mul,unitAtNorm,one_mul,one_mul]
    simpa only [dist_eq_norm] using hc a b x hab ha hb hx h
  · intro a b hab
    obtain ⟨hn,s,hs,hs',he⟩ := hd a b hab
    rw [← mul_sub]
    refine ⟨mul_ne_zero (unitAtNe _) hn,l+s,by linarith,by linarith,?_⟩
    rw [norm_mul,unitAtNorm,one_mul,unitAtAdd]
    conv_lhs => rw [he]
    ring

lemma makeSide (ht : G.IsTree) {r v : V} (hr : G.Adj r v) (t : ℝ)
    (q : V → Spoke)
    (h : ∀ w ∈ nextList G r v, Placed (q w) ∧ WithinSpan t (q w) ∧
      DrawnSide G v w (q w).lo (q w).hi)
    (hp : ∀ u ∈ nextList G r v, ∀ w ∈ nextList G r v, u ≠ w → DirectedPair (q u) (q w)) :
    DrawnSide G r v 0 t := by
  have hm : ∀ w, G.Adj v w → Below G r v w → w ∈ nextList G r v := by
    intro w hw hw'
    exact (nextMember _ _ _).mpr ⟨hw,by
      intro he
      subst w
      unfold Below at hw'
      simp at hw'⟩
  obtain ⟨f,hf,hc,hw,hd⟩ := placeShell ht (shellSide ht hr) q
    (fun w hw hw' => ⟨(h w (hm w hw hw')).1,(h w (hm w hw hw')).2.2⟩)
    (fun u w hu hw hu' hw' => hp u (hm u hu hu') w (hm w hw hw'))
  refine ⟨f,hf,hc,?_⟩
  intro a b hab
  by_cases he : a = v
  · subst a
    have hb := internalTip ht hab
    obtain ⟨h₁,h₂,h₃⟩ := h b (hm b hab.1 hb)
    rw [hf,sub_zero,hw b hab.1 hb]
    exact ⟨h₁.1,(q b).angle,h₂.1.trans (h₁.2.2).2.1,
      ((h₁.2.2).2.2).1.trans h₂.2,h₁.2.1⟩
  obtain ⟨w,⟨hw₁,hw₂⟩,_⟩ := rootPartition ht v a he
  have hw₃ : Below G r v w := (shellSide ht hr).2 w hw₁ a hw₂ |>.mp hab.2.1
  have h₁ : Internal G v w a b := ⟨hab.1,hw₂,sameSide ht hab.1 hr hab.2.2 (by
    intro e
    subst a
    have hx := hab.2.1
    unfold Below at hx
    simp at hx)⟩
  obtain ⟨hn,s,hs,hs',he'⟩ := hd w hw₁ hw₃ a b h₁
  have hi := (h w (hm w hw₁ hw₃)).2.1
  exact ⟨hn,s,hi.1.trans hs,hs'.trans hi.2,he'⟩

theorem drawSide (ht : G.IsTree) {r v : V} (hr : G.Adj r v)
    {z : Shape} (hz : Marked G r v z) (l u : ℝ) (hu : u-l < 180)
    (ht' : WidthOK z (u-l)) : DrawnSide G r v l u := by
  classical
  let rank := fun i : V × V => (Finset.univ.filter (Below G i.1 i.2)).card
  have hh : ∀ i : V × V, G.Adj i.1 i.2 → ∀ z, Marked G i.1 i.2 z →
      ∀ l u, u-l < 180 → WidthOK z (u-l) → DrawnSide G i.1 i.2 l u := by
    intro i
    induction i using (measure rank).wf.induction with
    | h i ih =>
      intro ha z hz l u hu ht'
      apply rotateSide l u
      obtain ⟨f,hf,hf'⟩ := hz
      obtain ⟨s,hs,hg⟩ := hf' i.2 (selfSide ha)
      rw [hf] at hg
      rw [nextChildren ht _ ha] at hs
      let L := nextList G i.1 i.2
      have hm : ∀ w ∈ L, Marked G i.2 w (f w) := by
        intro w hw
        have hw' := (nextMember _ _ _).mp hw
        exact subMark ht ha hw'.1 hw'.2 f hf'
      have hv : ∀ x ∈ L.map f, x.valid := by
        intro x hx
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
        exact markValid (hm w hw) ((nextMember _ _ _).mp hw).1 ht
      have hfit := growFit hg (fun x hx => hv x (hs.mem_iff.mpr hx)) _ ht'
      have hplan := layoutPerm hs (localLayout _ ht'.1 hu s hfit
        (fun x hx => hv x (hs.mem_iff.mpr hx)))
      have hn : L.Nodup := by unfold L nextList; exact Finset.nodup_toList _
      obtain ⟨q,hq,hp⟩ := layoutAssign L hn f _ hplan
      apply makeSide ht ha _ q _ hp
      intro w hw
      have hw' := (nextMember _ _ _).mp hw
      obtain ⟨h₁,h₂,h₃⟩ := hq w hw
      have hlt : rank (i.2,w) < rank i := by
        apply Finset.card_lt_card
        refine ⟨?_,?_⟩
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nestedSide ht ha hw'.1 hw'.2
            (Finset.mem_filter.mp hx).2⟩
        · intro h
          have hx := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,selfSide ha⟩))).2
          unfold Below at hx
          simp at hx
      refine ⟨h₁,h₃,ih (i.2,w) hlt hw'.1 _ (hm w hw) _ _ ?_ h₂⟩
      linarith [h₃.1,h₃.2]
  exact hh (r,v) hr z hz l u hu ht'















-- L68_close
theorem lowerTree (ht : G.IsTree) (h : MarkedRoot G) : ∃ p : V → ℂ, Greedy G p := by
  classical
  obtain ⟨r,f,hc,hf⟩ := h
  let L := (G.neighborFinset r).toList
  have hv : ∀ x ∈ L.map f, x.valid := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    have hw' := (G.mem_neighborFinset r _).mp (Finset.mem_toList.mp hw)
    exact markValid (hf w hw') hw' ht
  obtain ⟨q,hq,hp⟩ := layoutAssign L (Finset.nodup_toList _) f _
    (centerLayout (L.map f) hc hv)
  have hmem : ∀ w, G.Adj r w → w ∈ L := fun w hw =>
    Finset.mem_toList.mpr ((G.mem_neighborFinset r _).mpr hw)
  have hshell : Shell G r (fun _ => True) := ⟨trivial,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨p,_,hp',_⟩ := placeShell ht hshell q (by
    intro w hw _
    obtain ⟨h₁,h₂,_⟩ := hq w (hmem w hw)
    refine ⟨h₁,drawSide ht hw (hf w hw) _ _ ?_ h₂⟩
    obtain ⟨_,_,h₃,_,_,h₄⟩ := h₁
    linarith) (fun u w hu hw _ _ => hp u (hmem u hu) w (hmem w hw))
  exact ⟨p,(cutCriterion ht p).mpr (fun a b t hab h => hp' a b t hab trivial trivial trivial h)⟩

theorem characterized (ht : G.IsTree) : Drawable G ↔ Recognized G := by
  rw [toComplex,markEquiv ht]
  exact ⟨fun ⟨_,hp⟩ => upperTree ht hp,lowerTree ht⟩
















end OMA.S_arxiv_2203_04664_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_04664_c2.main := by
  intro V inst G ht
  exact OMA.S_arxiv_2203_04664_c2.characterized ht
