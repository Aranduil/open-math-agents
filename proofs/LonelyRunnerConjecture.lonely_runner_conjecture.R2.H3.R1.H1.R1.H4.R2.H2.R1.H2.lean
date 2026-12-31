import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1.H2: hypothesis H2 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1
-- Credit: @PeytonNowlin
-- H2 := ∀ m a b c d : ℕ, 1018 ≤ m → 0 < a → 0 < b → 0 < c → 0 < d →     2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c) →     ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],       1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

/-!
# Proof of `LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1.H2`

For every `m ≥ 1018` and positive integers `a, b, c, d` (in fact without needing the reciprocal-sum
hypothesis), there exists `t ≥ 0` such that `dist ((t * v : ℝ) : UnitAddCircle) 0 ≥ 1 / 19` for
all `v ∈ List.range' m 14 ++ [a, b, c, d]`.

Method (elementary open-interval covering, zero `MeasureTheory`):
- A 45-leaf binary decision tree branches on membership of small speeds in `[a, b, c, d]`.
- Each leaf `(F, excl, raw)` provides an explicit integer-weighted collection of one-sided rational
  intervals `[aN / 8400, bN / 8400]` near rationals `h / q` (`1 ≤ q ≤ 8`) that are completely safe
  for every `f ∈ F`.
- On each interval, the 14-speed block `{m, ..., m + 13}` is reduced via `q * (m + j) * t` to a
  single speed `Q = q * (2 * m + 13) / 2 ≥ 2049 * q / 2` with linear clearance threshold
  `q / 19 + (13 / 2) * q * |t - h / q|`, whose open cover length is bounded in closed form via
  the triangular-number sum (`sum_linear_range`).
- For each remaining free speed `v ∉ F ∪ excl`, an `O(1)` closed-form bad-measure formula
  `badNum aN bN v = F_bad (19 * v * bN) - F_bad (19 * v * aN)` gives exact verification for
  `1 ≤ v ≤ 500` via a single primitive-`Nat` `decide +kernel` check, plus an analytic tail bound
  for `v ≥ 501`.
-/

namespace LRC_H4_R2_H2_R1_H2

/-! ### 1. Elementary open-interval covering bound -/

private lemma sum_map_max_zero_nonneg (L : List (ℝ × ℝ)) (a b : ℝ) :
    0 ≤ (L.map fun p => max (0 : ℝ) (min b p.2 - max a p.1)).sum := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (le_max_left _ _) ih

private lemma sum_map_mono_left (L : List (ℝ × ℝ)) {a a' b : ℝ} (haa' : a ≤ a') :
    (L.map fun p => max (0 : ℝ) (min b p.2 - max a' p.1)).sum ≤
      (L.map fun p => max (0 : ℝ) (min b p.2 - max a p.1)).sum := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : max a p.1 ≤ max a' p.1 := max_le_max_right p.1 haa'
    have h2 : max (0 : ℝ) (min b p.2 - max a' p.1) ≤ max (0 : ℝ) (min b p.2 - max a p.1) :=
      max_le_max_left 0 (by linarith)
    linarith

private lemma open_cover_le_sum : ∀ (n : ℕ) (L : List (ℝ × ℝ)), L.length = n →
    ∀ a b : ℝ, a ≤ b →
    (∀ t : ℝ, a ≤ t → t ≤ b → ∃ p ∈ L, p.1 < t ∧ t < p.2) →
    b - a ≤ (L.map fun p => max (0 : ℝ) (min b p.2 - max a p.1)).sum := by
  intro n
  induction n with
  | zero =>
    intro L hL a b hab hcov
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hL
    subst hnil
    obtain ⟨p, hp, _⟩ := hcov a le_rfl hab
    simp at hp
  | succ n ih =>
    intro L hL a b hab hcov
    obtain ⟨p, hpL, hp1, hp2⟩ := hcov a le_rfl hab
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hpL
    let L' := L₁ ++ L₂
    have hL' : L'.length = n := by
      simp only [L', List.length_append, List.length_cons] at hL ⊢
      omega
    have hsplit : ((L₁ ++ p :: L₂).map fun q => max (0 : ℝ) (min b q.2 - max a q.1)).sum =
        max (0 : ℝ) (min b p.2 - max a p.1) +
        (L'.map fun q => max (0 : ℝ) (min b q.2 - max a q.1)).sum := by
      simp only [L', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      ring
    rw [hsplit]
    by_cases hbr : b ≤ p.2
    · have hp_term : max (0 : ℝ) (min b p.2 - max a p.1) = b - a := by
        rw [min_eq_left hbr, max_eq_left (le_of_lt hp1), max_eq_right (by linarith)]
      have hrest := sum_map_max_zero_nonneg L' a b
      linarith
    · push Not at hbr
      have hcov' : ∀ t : ℝ, p.2 ≤ t → t ≤ b → ∃ q ∈ L', q.1 < t ∧ t < q.2 := by
        intro t ht1 ht2
        obtain ⟨q, hq, hq1, hq2⟩ := hcov t (le_trans (le_of_lt hp2) ht1) ht2
        simp only [List.mem_append, List.mem_cons] at hq
        rcases hq with hq | rfl | hq
        · exact ⟨q, List.mem_append_left _ hq, hq1, hq2⟩
        · linarith
        · exact ⟨q, List.mem_append_right _ hq, hq1, hq2⟩
      have hih := ih L' hL' p.2 b (le_of_lt hbr) hcov'
      have hmono := sum_map_mono_left L' (le_of_lt hp2) (b := b)
      have hp_term : max (0 : ℝ) (min b p.2 - max a p.1) = p.2 - a := by
        rw [min_eq_right (le_of_lt hbr), max_eq_left (le_of_lt hp1), max_eq_right (by linarith)]
      linarith

/-! ### 2. `UnitAddCircle` distance helpers -/

private lemma dist_ge_of_between_int (x : ℝ) (q : ℤ)
    (hlo : (q : ℝ) + 1 / 19 ≤ x) (hhi : x ≤ (q : ℝ) + 18 / 19) :
    (1 / 19 : ℝ) ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  by_cases hm : round x ≤ q
  · have hq : (round x : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hq : (q : ℝ) + 1 ≤ (round x : ℝ) := by
      exact_mod_cast (show q + 1 ≤ round x by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma dist_lt_iff_exists_int (x η : ℝ) :
    dist (x : UnitAddCircle) 0 < η → |x - (round x : ℝ)| < η := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  exact id

private lemma abs_sub_round_le (x : ℝ) (z : ℤ) :
    |x - (round x : ℝ)| ≤ |x - (z : ℝ)| := by
  by_cases hz : z = round x
  · rw [hz]
  · have hr := abs_sub_round x
    have hdiff : (1 : ℝ) ≤ |(z : ℝ) - (round x : ℝ)| := by
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hle : (z : ℝ) + 1 ≤ (round x : ℝ) := by exact_mod_cast (show z + 1 ≤ round x by omega)
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hle : (round x : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast (show round x + 1 ≤ z by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
    have htri : |(z : ℝ) - (round x : ℝ)| ≤ |x - (round x : ℝ)| + |x - (z : ℝ)| := by
      calc |(z : ℝ) - (round x : ℝ)|
          = |(x - (round x : ℝ)) + ((z : ℝ) - x)| := by ring_nf
        _ ≤ |x - (round x : ℝ)| + |(z : ℝ) - x| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x - (z : ℝ)| := by rw [abs_sub_comm (z : ℝ) x]
    linarith

private lemma round_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : (0 : ℤ) ≤ round x := by
  rw [round_eq]
  exact Int.floor_nonneg.mpr (by linarith)

private lemma dist_le_abs_sub_int (x : ℝ) (z : ℤ) :
    dist (x : UnitAddCircle) 0 ≤ |x - (z : ℝ)| := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  exact abs_sub_round_le x z

private lemma dist_nat_mul_le (q : ℕ) (x : ℝ) :
    dist (((q : ℝ) * x : ℝ) : UnitAddCircle) 0 ≤ (q : ℝ) * dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  have hle := abs_sub_round_le ((q : ℝ) * x) ((q : ℤ) * round x)
  have hcalc : |(q : ℝ) * x - (((q : ℤ) * round x : ℤ) : ℝ)| =
      (q : ℝ) * |x - (round x : ℝ)| := by
    push_cast
    rw [show (q : ℝ) * x - (q : ℝ) * (round x : ℝ) = (q : ℝ) * (x - (round x : ℝ)) by ring]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
  rw [hcalc] at hle
  simpa [dist_zero_right, UnitAddCircle.norm_eq] using hle

private lemma dist_neg_eq (x : ℝ) :
    dist ((-x : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, dist_zero_right]
  have h : ((-x : ℝ) : UnitAddCircle) = -((x : ℝ) : UnitAddCircle) :=
    map_neg (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) x
  rw [h, norm_neg]

/-! ### 3. Pure-`ℕ` parameters, primitive-`Nat` checker, and `O(1)` closed-form `badNum` -/

private def D : ℕ := 8400
private def Vmax : ℕ := 500
private def DEN_BLK : ℕ := 38 * 2049 * 2049 * 840 * D

private def F_bad (X : ℕ) : ℕ :=
  2 * D * Nat.div X (19 * D) +
    (if Nat.ble (Nat.mod X (19 * D)) D then Nat.mod X (19 * D) else D) +
    (Nat.mod X (19 * D) - 18 * D)

private def badNum (aN bN v : ℕ) : ℕ :=
  F_bad (19 * v * bN) - F_bad (19 * v * aN)

private abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Leaf  := List ℕ × List ℕ × List Entry

private def sumBad (raw : List Entry) (v : ℕ) : ℕ :=
  match raw with
  | [] => 0
  | (c, _, _, aN, bN) :: tl => c * badNum aN bN v + sumBad tl v

private def sumMtot (raw : List Entry) : ℕ :=
  match raw with
  | [] => 0
  | (c, _, _, aN, bN) :: tl => c * (bN - aN) + sumMtot tl

private def sumC (raw : List Entry) : ℕ :=
  match raw with
  | [] => 0
  | (c, _, _, _, _) :: tl => c + sumC tl

private def entryBlkNum (e : Entry) : ℕ :=
  let (c, q, h, aN, bN) := e
  let cN := h * Nat.div D q
  let u0N := if Nat.ble cN aN then aN - cN else cN - bN
  let u1N := if Nat.ble cN aN then bN - cN else cN - aN
  let lenN := bN - aN
  let A := 2049 * q * lenN + 4 * D
  let B := 4 * 2049 * q * D + 19 * 2049 * 13 * q * (u0N + u1N) + 38 * 26 * D
  c * A * B * Nat.div 840 q

private def sumBlk (raw : List Entry) : ℕ :=
  match raw with
  | [] => 0
  | e :: tl => entryBlkNum e + sumBlk tl

private def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: tl => if Nat.beq x y then true else memNat x tl

private def nodupNat : List ℕ → Bool
  | [] => true
  | x :: tl => !memNat x tl && nodupNat tl

private def isSafeNat (aN bN f : ℕ) : Bool :=
  let k := Nat.div (f * aN) D
  Nat.ble ((19 * k + 1) * D) (19 * f * aN) && Nat.ble (19 * f * bN) ((19 * k + 18) * D)

private def allSafe (aN bN : ℕ) : List ℕ → Bool
  | [] => true
  | f :: tl => isSafeNat aN bN f && allSafe aN bN tl

private def checkEntry (F : List ℕ) (e : Entry) : Bool :=
  let (_, q, h, aN, bN) := e
  let cN := h * Nat.div D q
  let u1N := if Nat.ble cN aN then bN - cN else cN - aN
  Nat.ble 1 q && Nat.ble q 8 && Nat.ble h q && Nat.blt aN bN && Nat.ble bN D &&
  (Nat.ble cN aN || Nat.ble bN cN) &&
  Nat.blt (2 * q * D + 19 * 13 * q * u1N) (19 * D) &&
  allSafe aN bN F

private def allEntries (F : List ℕ) : List Entry → Bool
  | [] => true
  | e :: tl => checkEntry F e && allEntries F tl

private def checkSmall (F excl : List ℕ) (raw : List Entry) (remDen gap : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let v := n + 1
    (if memNat v F || memNat v excl then true
     else Nat.blt (remDen * sumBad raw v) (19 * v * gap)) &&
    checkSmall F excl raw remDen gap n

private def checkLeaf (lf : Leaf) : Bool :=
  let (F, excl, raw) := lf
  let rem := 4 - F.length
  let M_tot := sumMtot raw
  let blk_num := sumBlk raw
  let sum_c := sumC raw
  nodupNat F &&
  Nat.ble F.length 4 &&
  allEntries F raw &&
  Nat.blt blk_num (M_tot * DEN_BLK) &&
  (if Nat.beq rem 0 then true
   else
     let gap := M_tot * DEN_BLK - blk_num
     let tail_num := 38 * (Vmax + 1) * M_tot + 34 * D * sum_c
     let remDen := rem * DEN_BLK
     Nat.blt (remDen * tail_num) (361 * (Vmax + 1) * gap) &&
     checkSmall F excl raw remDen gap Vmax)

private def checkAll : List Leaf → Bool
  | [] => true
  | lf :: tl => checkLeaf lf && checkAll tl

/-! ### 4. Bridge lemmas from primitive-`Nat` helpers to `Prop`/`List` -/

private lemma F_bad_eq (X : ℕ) :
    F_bad X = 2 * D * (X / (19 * D)) + min (X % (19 * D)) D + (X % (19 * D) - 18 * D) := by
  unfold F_bad
  change 2 * D * (X / (19 * D)) +
    (if Nat.ble (X % (19 * D)) D then X % (19 * D) else D) +
    (X % (19 * D) - 18 * D) = _
  congr 1; congr 1
  by_cases h : X % (19 * D) ≤ D
  · rw [Nat.ble_eq.mpr h, if_pos rfl, min_eq_left h]
  · have hfalse : Nat.ble (X % (19 * D)) D = false := by
      cases hval : Nat.ble (X % (19 * D)) D
      · rfl
      · exact absurd (Nat.ble_eq.mp hval) h
    rw [min_eq_right (Nat.le_of_not_le h)]; simp [hfalse]

private lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hv : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hv) h

private lemma memNat_iff (x : ℕ) (l : List ℕ) : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons y tl ih =>
    simp only [memNat, List.mem_cons]
    by_cases hxy : x = y
    · subst hxy; simp [Nat.beq_refl]
    · have hbf : Nat.beq x y = false := nat_beq_false hxy
      simp [hbf, ih, hxy]

private lemma memNat_false_iff (x : ℕ) (l : List ℕ) : memNat x l = false ↔ x ∉ l := by
  rw [Bool.eq_false_iff, ne_eq, memNat_iff]

private lemma nodup_of_nodupNat (l : List ℕ) (h : nodupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x tl ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    exact ⟨(memNat_false_iff x tl).mp h.1, ih h.2⟩

private lemma allSafe_sound (aN bN : ℕ) (F : List ℕ) (h : allSafe aN bN F = true) :
    ∀ f ∈ F, isSafeNat aN bN f = true := by
  induction F with
  | nil => intro _ hf; simp at hf
  | cons f tl ih =>
    simp only [allSafe, Bool.and_eq_true] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

private lemma allEntries_sound (F : List ℕ) (raw : List Entry) (h : allEntries F raw = true) :
    ∀ e ∈ raw, checkEntry F e = true := by
  induction raw with
  | nil => intro _ he; simp at he
  | cons e tl ih =>
    simp only [allEntries, Bool.and_eq_true] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

private lemma checkSmall_sound (F excl : List ℕ) (raw : List Entry) (remDen gap : ℕ) :
    ∀ n, checkSmall F excl raw remDen gap n = true →
      ∀ v, 1 ≤ v → v ≤ n → v ∉ F → v ∉ excl →
        remDen * sumBad raw v < 19 * v * gap := by
  intro n
  induction n with
  | zero => intro _ _ hv1 hv0 _ _; omega
  | succ k ih =>
    intro h v hv1 hvk hvF hvE
    simp only [checkSmall, Bool.and_eq_true] at h
    by_cases hveq : v = k + 1
    · subst hveq
      have h1 := h.1
      rw [(memNat_false_iff (k + 1) F).mpr hvF, (memNat_false_iff (k + 1) excl).mpr hvE] at h1
      simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h1
      exact Nat.blt_eq.mp h1
    · exact ih h.2 v hv1 (by omega) hvF hvE

private lemma checkAll_sound (L : List Leaf) (h : checkAll L = true) :
    ∀ lf ∈ L, checkLeaf lf = true := by
  induction L with
  | nil => intro _ hmem; simp at hmem
  | cons lf tl ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

private lemma sumMtot_eq (raw : List Entry) :
    sumMtot raw = (raw.map fun e => e.1 * (e.2.2.2.2 - e.2.2.2.1)).sum := by
  induction raw with
  | nil => rfl
  | cons e tl ih => rcases e with ⟨c, q, h, aN, bN⟩; simp [sumMtot, ih]

private lemma sumBlk_eq (raw : List Entry) :
    sumBlk raw = (raw.map entryBlkNum).sum := by
  induction raw with
  | nil => rfl
  | cons e tl ih => simp [sumBlk, ih]

private lemma sumC_eq (raw : List Entry) :
    sumC raw = (raw.map fun e => e.1).sum := by
  induction raw with
  | nil => rfl
  | cons e tl ih => rcases e with ⟨c, q, h, aN, bN⟩; simp [sumC, ih]

private lemma sumBad_eq (raw : List Entry) (v : ℕ) :
    sumBad raw v = (raw.map fun e => e.1 * badNum e.2.2.2.1 e.2.2.2.2 v).sum := by
  induction raw with
  | nil => rfl
  | cons e tl ih => rcases e with ⟨c, q, h, aN, bN⟩; simp [sumBad, ih]

private lemma safe_of_isSafeNat (aN bN f : ℕ) (h : isSafeNat aN bN f = true) :
    ∀ t : ℝ, (aN : ℝ) / (D : ℝ) ≤ t → t ≤ (bN : ℝ) / (D : ℝ) →
      (1 / 19 : ℝ) ≤ dist ((t * (f : ℝ) : ℝ) : UnitAddCircle) 0 := by
  simp only [isSafeNat, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  set k : ℕ := Nat.div (f * aN) D
  intro t ht1 ht2
  have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have h1R : ((19 * k + 1 : ℕ) : ℝ) * (D : ℝ) ≤ 19 * (f : ℝ) * (aN : ℝ) := by
    exact_mod_cast h1
  have h2R : 19 * (f : ℝ) * (bN : ℝ) ≤ ((19 * k + 18 : ℕ) : ℝ) * (D : ℝ) := by
    exact_mod_cast h2
  push_cast at h1R h2R
  have hf0 : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
  have hlo : ((k : ℤ) : ℝ) + 1 / 19 ≤ t * (f : ℝ) := by
    have htf : (aN : ℝ) / (D : ℝ) * (f : ℝ) ≤ t * (f : ℝ) := mul_le_mul_of_nonneg_right ht1 hf0
    have hstep : (k : ℝ) + 1 / 19 ≤ (aN : ℝ) / (D : ℝ) * (f : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hDpos]
      linarith
    push_cast; linarith
  have hhi : t * (f : ℝ) ≤ ((k : ℤ) : ℝ) + 18 / 19 := by
    have htf : t * (f : ℝ) ≤ (bN : ℝ) / (D : ℝ) * (f : ℝ) := mul_le_mul_of_nonneg_right ht2 hf0
    have hstep : (bN : ℝ) / (D : ℝ) * (f : ℝ) ≤ (k : ℝ) + 18 / 19 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]
      linarith
    push_cast; linarith
  exact dist_ge_of_between_int (t * (f : ℝ)) (k : ℤ) hlo hhi

private lemma F_bad_bounds (X : ℕ) :
    2 * X ≤ 19 * F_bad X + 17 * D ∧ 19 * F_bad X ≤ 2 * X + 17 * D := by
  rw [F_bad_eq]
  have hdiv : (19 * D) * (X / (19 * D)) + X % (19 * D) = X := Nat.div_add_mod X (19 * D)
  have hrlt : X % (19 * D) < 19 * D := Nat.mod_lt X (by norm_num [D])
  dsimp only [D] at hdiv hrlt ⊢
  by_cases h1 : X % (19 * 8400) ≤ 8400
  · rw [min_eq_left h1]; omega
  · by_cases h2 : X % (19 * 8400) ≤ 18 * 8400
    · rw [min_eq_right (by omega)]; omega
    · rw [min_eq_right (by omega)]; omega

private lemma F_bad_mono {X Y : ℕ} (hXY : X ≤ Y) : F_bad X ≤ F_bad Y := by
  rw [F_bad_eq, F_bad_eq]
  have hPpos : 0 < 19 * D := by norm_num [D]
  have hq : X / (19 * D) ≤ Y / (19 * D) := Nat.div_le_div_right hXY
  have hdivX : (19 * D) * (X / (19 * D)) + X % (19 * D) = X := Nat.div_add_mod X (19 * D)
  have hdivY : (19 * D) * (Y / (19 * D)) + Y % (19 * D) = Y := Nat.div_add_mod Y (19 * D)
  have hrX : X % (19 * D) < 19 * D := Nat.mod_lt X hPpos
  have hrY : Y % (19 * D) < 19 * D := Nat.mod_lt Y hPpos
  dsimp only [D] at hPpos hq hdivX hdivY hrX hrY ⊢
  by_cases hqeq : X / (19 * 8400) = Y / (19 * 8400)
  · rw [hqeq]
    have hrm : X % (19 * 8400) ≤ Y % (19 * 8400) := by omega
    have hmin : min (X % (19 * 8400)) 8400 ≤ min (Y % (19 * 8400)) 8400 := min_le_min_right 8400 hrm
    have hsub : X % (19 * 8400) - 18 * 8400 ≤ Y % (19 * 8400) - 18 * 8400 := Nat.sub_le_sub_right hrm _
    omega
  · have hqlt : X / (19 * 8400) + 1 ≤ Y / (19 * 8400) := by omega
    have h1 : min (X % (19 * 8400)) 8400 ≤ 8400 := min_le_right _ _
    have h2 : X % (19 * 8400) - 18 * 8400 ≤ 8400 := by omega
    omega

private lemma badNum_tail_le (aN bN v : ℕ) (hab : aN ≤ bN) :
    19 * badNum aN bN v ≤ 38 * v * (bN - aN) + 34 * D := by
  have hle : 19 * v * aN ≤ 19 * v * bN := Nat.mul_le_mul_left _ hab
  have hmono : F_bad (19 * v * aN) ≤ F_bad (19 * v * bN) := F_bad_mono hle
  have h1 := (F_bad_bounds (19 * v * bN)).2
  have h2 := (F_bad_bounds (19 * v * aN)).1
  have hdiff : 19 * v * bN = 19 * v * aN + 19 * v * (bN - aN) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hab]
  have h38 : 38 * v * (bN - aN) = 2 * (19 * v * (bN - aN)) := by ring
  unfold badNum
  have hmulsub : 19 * (F_bad (19 * v * bN) - F_bad (19 * v * aN)) =
      19 * F_bad (19 * v * bN) - 19 * F_bad (19 * v * aN) := Nat.mul_sub _ _ _
  rw [hmulsub, h38]
  omega

/-! ### 5. Speed bad-set open cover matching `badNum` exactly -/

private def segLen (X : ℝ) (k : ℕ) : ℝ :=
  max (0 : ℝ) (min X (((k * (19 * D) + D : ℕ) : ℝ)) -
    max (0 : ℝ) (((k * (19 * D) : ℕ) : ℝ) - (D : ℝ)))

private lemma segLen_zero_of_ge (X : ℕ) (k : ℕ) (hk : X / (19 * D) + 2 ≤ k) :
    segLen (X : ℝ) k = 0 := by
  unfold segLen
  have hP : 0 < 19 * D := by norm_num [D]
  have hX : X < (X / (19 * D) + 1) * (19 * D) := by
    have := Nat.div_add_mod X (19 * D)
    have := Nat.mod_lt X hP
    nlinarith
  have hle : (X : ℝ) ≤ ((k * (19 * D) : ℕ) : ℝ) - (D : ℝ) := by
    have hN : X + D ≤ k * (19 * D) := by nlinarith
    have hNR : (X : ℝ) + (D : ℝ) ≤ ((k * (19 * D) : ℕ) : ℝ) := by exact_mod_cast hN
    linarith
  have hmax : (X : ℝ) ≤ max (0 : ℝ) (((k * (19 * D) : ℕ) : ℝ) - (D : ℝ)) :=
    le_trans hle (le_max_right _ _)
  have hmin : min (X : ℝ) (((k * (19 * D) + D : ℕ) : ℝ)) ≤ (X : ℝ) := min_le_left _ _
  exact max_eq_left (by linarith)

private lemma sum_segLen_eq_F_bad (X K : ℕ) (hK : X / (19 * D) + 2 ≤ K) :
    ((List.range K).map fun (k : ℕ) => segLen (X : ℝ) k).sum = (F_bad X : ℝ) := by
  rw [F_bad_eq]
  set q : ℕ := X / (19 * D)
  set r : ℕ := X % (19 * D)
  have hdiv : (19 * D) * q + r = X := Nat.div_add_mod X (19 * D)
  have hrlt : r < 19 * D := Nat.mod_lt X (by norm_num [D])
  have hreduce : ∀ n, q + 2 ≤ n →
      ((List.range n).map fun (k : ℕ) => segLen (X : ℝ) k).sum =
      ((List.range (q + 2)).map fun (k : ℕ) => segLen (X : ℝ) k).sum := by
    intro n hn
    induction n with
    | zero => exact absurd hn (Nat.not_succ_le_zero _)
    | succ m ih =>
      by_cases hm : q + 2 ≤ m
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rw [segLen_zero_of_ge X m hm, add_zero]
        exact ih hm
      · have : m + 1 = q + 2 := by omega
        rw [this]
  rw [hreduce K hK]
  have h0 : segLen (X : ℝ) 0 = min (X : ℝ) (D : ℝ) := by
    unfold segLen
    have hDpos : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have hmax : max (0 : ℝ) ((((0 * (19 * D) : ℕ) : ℝ) - (D : ℝ))) = 0 := by
      simp only [zero_mul, Nat.cast_zero, zero_sub]
      exact max_eq_left (by linarith)
    rw [hmax, sub_zero]
    simp only [zero_mul, zero_add]
    exact max_eq_right (le_min (Nat.cast_nonneg X) hDpos)
  have hmid : ∀ k, 1 ≤ k → k < q → segLen (X : ℝ) k = 2 * (D : ℝ) := by
    intro k hk1 hkq
    unfold segLen
    have h1 : k * (19 * D) + D ≤ X := by
      have : (k + 1) * (19 * D) ≤ q * (19 * D) := Nat.mul_le_mul_right (19 * D) hkq
      linarith
    have h2 : D ≤ k * (19 * D) := by
      have : 1 * (19 * D) ≤ k * (19 * D) := Nat.mul_le_mul_right (19 * D) hk1
      linarith
    have h1R : ((k * (19 * D) + D : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
    have h2R : (D : ℝ) ≤ ((k * (19 * D) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [min_eq_right h1R, max_eq_right (by linarith : (0 : ℝ) ≤ ((k * (19 * D) : ℕ) : ℝ) - (D : ℝ))]
    push_cast
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ ((k : ℝ) * (19 * (D : ℝ)) + (D : ℝ)) - ((k : ℝ) * (19 * (D : ℝ)) - (D : ℝ)))]
    ring
  have hlast : segLen (X : ℝ) (q + 1) = ((r - 18 * D : ℕ) : ℝ) := by
    unfold segLen
    have h1 : X ≤ (q + 1) * (19 * D) + D := by linarith
    have h2 : D ≤ (q + 1) * (19 * D) := by
      have : 1 * (19 * D) ≤ (q + 1) * (19 * D) := Nat.mul_le_mul_right (19 * D) (Nat.succ_le_succ (Nat.zero_le q))
      linarith
    have h1R : (X : ℝ) ≤ (((q + 1) * (19 * D) + D : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (D : ℝ) ≤ (((q + 1) * (19 * D) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [min_eq_left h1R, max_eq_right (by linarith : (0 : ℝ) ≤ (((q + 1) * (19 * D) : ℕ) : ℝ) - (D : ℝ))]
    have hXeq : (X : ℝ) = (q : ℝ) * (19 * (D : ℝ)) + (r : ℝ) := by
      have hXnat : X = q * (19 * D) + r := by linarith
      exact_mod_cast hXnat
    have hsub : (X : ℝ) - ((((q + 1) * (19 * D) : ℕ) : ℝ) - (D : ℝ)) = (r : ℝ) - 18 * (D : ℝ) := by
      rw [hXeq]; push_cast; ring
    rw [hsub]
    by_cases hr18 : 18 * D ≤ r
    · have h18R : 18 * (D : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr18
      rw [max_eq_right (by linarith), Nat.cast_sub hr18]
      push_cast; ring
    · have h18R : (r : ℝ) ≤ 18 * (D : ℝ) := by exact_mod_cast (show r ≤ 18 * D by omega)
      rw [max_eq_left (by linarith)]
      have : r - 18 * D = 0 := by omega
      rw [this]; simp
  by_cases hq0 : q = 0
  · have hrX : r = X := by rw [← hdiv, hq0]; omega
    have hlast0 : segLen (X : ℝ) 1 = ((r - 18 * D : ℕ) : ℝ) := by
      have h' := hlast; rw [hq0, zero_add] at h'; exact h'
    rw [hq0]
    simp only [zero_add, List.range_succ, List.range_zero, List.nil_append,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rw [h0, hlast0, hrX]
    push_cast
    ring
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hq_term : segLen (X : ℝ) q = (D : ℝ) + ((min r D : ℕ) : ℝ) := by
      unfold segLen
      have h2 : D ≤ q * (19 * D) := by
        have : 1 * (19 * D) ≤ q * (19 * D) := Nat.mul_le_mul_right (19 * D) hq1
        linarith
      have h2R : (D : ℝ) ≤ ((q * (19 * D) : ℕ) : ℝ) := by exact_mod_cast h2
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ ((q * (19 * D) : ℕ) : ℝ) - (D : ℝ))]
      have hXeq : (X : ℝ) = ((q * (19 * D) : ℕ) : ℝ) + (r : ℝ) := by
        have hXnat : X = q * (19 * D) + r := by linarith
        exact_mod_cast hXnat
      rw [hXeq]
      push_cast
      by_cases hrD : r ≤ D
      · have hrDR : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hrD
        rw [min_eq_left (by linarith), min_eq_left hrDR, max_eq_right (by linarith)]
        ring
      · have hrDR : (D : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show D ≤ r by omega)
        rw [min_eq_right (by linarith), min_eq_right hrDR, max_eq_right (by linarith)]
        ring
    have h0_val : segLen (X : ℝ) 0 = (D : ℝ) := by
      rw [h0]
      have hDX : D ≤ X := by
        have : 1 * (19 * D) ≤ q * (19 * D) := Nat.mul_le_mul_right (19 * D) hq1
        linarith
      have hDXR : (D : ℝ) ≤ (X : ℝ) := by exact_mod_cast hDX
      exact min_eq_right hDXR
    have hsum_q : ∀ m, 1 ≤ m → m ≤ q →
        ((List.range m).map fun (k : ℕ) => segLen (X : ℝ) k).sum =
        (D : ℝ) + ((m - 1 : ℕ) : ℝ) * (2 * (D : ℝ)) := by
      intro m hm1 hmq
      induction m with
      | zero => omega
      | succ j ih =>
        by_cases hj : j = 0
        · subst hj; simp [h0_val]
        · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          rw [ih (by omega) (by omega), hmid j (by omega) (by omega)]
          have hsub : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show j = j - 1 + 1 by omega)
          simp only [Nat.add_sub_cancel]
          rw [hsub]; ring
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [hsum_q q hq1 le_rfl, hq_term, hlast]
    have hqsub : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show q = q - 1 + 1 by omega)
    push_cast
    rw [hqsub]; ring

private lemma clipped_sub_eq (X0 X1 u w : ℝ) (h0 : 0 ≤ X0) (h01 : X0 ≤ X1) :
    max (0 : ℝ) (min X1 w - max X0 u) =
      max (0 : ℝ) (min X1 w - max (0 : ℝ) u) - max (0 : ℝ) (min X0 w - max (0 : ℝ) u) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma speed_bad_cover (aN bN v : ℕ) (hab : aN ≤ bN) (hv : 0 < v) :
    ∃ L : List (ℝ × ℝ),
      (∀ t : ℝ, (aN : ℝ) / (D : ℝ) ≤ t → t ≤ (bN : ℝ) / (D : ℝ) →
        dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 < (1 / 19 : ℝ) →
        ∃ p ∈ L, p.1 < t ∧ t < p.2) ∧
      (L.map fun p => max (0 : ℝ) (min ((bN : ℝ) / (D : ℝ)) p.2 - max ((aN : ℝ) / (D : ℝ)) p.1)).sum =
        (badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D : ℝ)) := by
  set X0 : ℕ := 19 * v * aN
  set X1 : ℕ := 19 * v * bN
  set K : ℕ := X1 / (19 * D) + 2
  have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hSpos : (0 : ℝ) < 19 * (v : ℝ) * (D : ℝ) := by positivity
  let L : List (ℝ × ℝ) := (List.range K).map fun (k : ℕ) =>
    (((k : ℝ) - 1 / 19) / (v : ℝ), ((k : ℝ) + 1 / 19) / (v : ℝ))
  refine ⟨L, ?_, ?_⟩
  · intro t ht1 ht2 hdist
    have habs := dist_lt_iff_exists_int (t * (v : ℝ)) (1 / 19) hdist
    have htv0 : 0 ≤ t * (v : ℝ) := by
      have ht0 : (0 : ℝ) ≤ t := le_trans (div_nonneg (Nat.cast_nonneg aN) (le_of_lt hDpos)) ht1
      exact mul_nonneg ht0 (le_of_lt hvpos)
    have hz0 : (0 : ℤ) ≤ round (t * (v : ℝ)) := round_nonneg_of_nonneg htv0
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hz0
    have habsk : |t * (v : ℝ) - (k : ℝ)| < 1 / 19 := by
      have : (round (t * (v : ℝ)) : ℝ) = (k : ℝ) := by exact_mod_cast hk
      rwa [this] at habs
    rw [abs_lt] at habsk
    have hk_lt : k < K := by
      have htv_hi : t * (v : ℝ) ≤ (X1 : ℝ) / ((19 * D : ℕ) : ℝ) := by
        have hX1 : (X1 : ℝ) = 19 * (v : ℝ) * (bN : ℝ) := by simp only [X1]; push_cast; ring
        rw [hX1]; push_cast
        have := mul_le_mul_of_nonneg_right ht2 (le_of_lt hvpos)
        have hcancel : 19 * (v : ℝ) * (bN : ℝ) / (19 * (D : ℝ)) = (bN : ℝ) / (D : ℝ) * (v : ℝ) := by
          field_simp [ne_of_gt hDpos]
        linarith
      have hdiv : (X1 : ℝ) / ((19 * D : ℕ) : ℝ) < ((X1 / (19 * D) + 1 : ℕ) : ℝ) := by
        have hPpos : 0 < 19 * D := by norm_num [D]
        have h1 : X1 < (X1 / (19 * D) + 1) * (19 * D) := by
          have := Nat.div_add_mod X1 (19 * D)
          have := Nat.mod_lt X1 hPpos
          nlinarith
        have h1R : (X1 : ℝ) < ((X1 / (19 * D) + 1 : ℕ) : ℝ) * ((19 * D : ℕ) : ℝ) := by
          exact_mod_cast h1
        exact (div_lt_iff₀ (Nat.cast_pos.mpr hPpos)).mpr h1R
      have hkR : (k : ℝ) < (K : ℝ) := by
        have hKeq : (K : ℝ) = ((X1 / (19 * D) + 1 : ℕ) : ℝ) + 1 := by simp only [K]; push_cast; ring
        linarith
      exact_mod_cast hkR
    refine ⟨(((k : ℝ) - 1 / 19) / (v : ℝ), ((k : ℝ) + 1 / 19) / (v : ℝ)), ?_, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩
    · exact (div_lt_iff₀ hvpos).mpr (by linarith)
    · exact (lt_div_iff₀ hvpos).mpr (by linarith)
  · have hterm : ∀ k : ℕ,
        max (0 : ℝ) (min ((bN : ℝ) / (D : ℝ)) (((k : ℝ) + 1 / 19) / (v : ℝ)) -
          max ((aN : ℝ) / (D : ℝ)) (((k : ℝ) - 1 / 19) / (v : ℝ))) =
        (segLen (X1 : ℝ) k - segLen (X0 : ℝ) k) / (19 * (v : ℝ) * (D : ℝ)) := by
      intro k
      have hscale : ∀ x y : ℝ, max (0 : ℝ) (x - y) =
          max (0 : ℝ) (19 * (v : ℝ) * (D : ℝ) * x - 19 * (v : ℝ) * (D : ℝ) * y) /
            (19 * (v : ℝ) * (D : ℝ)) := by
        intro x y
        rcases le_total x y with hxy | hyx
        · rw [max_eq_left (by linarith), max_eq_left (by nlinarith), zero_div]
        · rw [max_eq_right (by linarith), max_eq_right (by nlinarith)]
          field_simp [ne_of_gt hSpos]
      rw [hscale]
      have hminS : 19 * (v : ℝ) * (D : ℝ) * min ((bN : ℝ) / (D : ℝ)) (((k : ℝ) + 1 / 19) / (v : ℝ)) =
          min (X1 : ℝ) (((k * (19 * D) + D : ℕ) : ℝ)) := by
        rw [mul_min_of_nonneg _ _ (le_of_lt hSpos)]
        congr 1
        · simp only [X1]; push_cast; field_simp [ne_of_gt hDpos]
        · push_cast; field_simp [ne_of_gt hvpos]
      have hmaxS : 19 * (v : ℝ) * (D : ℝ) * max ((aN : ℝ) / (D : ℝ)) (((k : ℝ) - 1 / 19) / (v : ℝ)) =
          max (X0 : ℝ) (((k * (19 * D) : ℕ) : ℝ) - (D : ℝ)) := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hSpos)]
        congr 1
        · simp only [X0]; push_cast; field_simp [ne_of_gt hDpos]
        · push_cast; field_simp [ne_of_gt hvpos]
      rw [hminS, hmaxS]
      have hX01 : (X0 : ℝ) ≤ (X1 : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left (19 * v) hab)
      have hcs := clipped_sub_eq (X0 : ℝ) (X1 : ℝ)
        (((k * (19 * D) : ℕ) : ℝ) - (D : ℝ)) (((k * (19 * D) + D : ℕ) : ℝ))
        (Nat.cast_nonneg X0) hX01
      rw [hcs]; rfl
    have hmap : (L.map fun p => max (0 : ℝ) (min ((bN : ℝ) / (D : ℝ)) p.2 -
        max ((aN : ℝ) / (D : ℝ)) p.1)) =
        (List.range K).map (fun (k : ℕ) => (segLen (X1 : ℝ) k - segLen (X0 : ℝ) k) /
          (19 * (v : ℝ) * (D : ℝ))) := by
      simp only [L, List.map_map]
      congr 1; funext k; exact hterm k
    rw [hmap]
    have hsum_div : ∀ (l : List ℕ) (f g : ℕ → ℝ) (c : ℝ),
        (l.map fun k => (f k - g k) / c).sum = ((l.map f).sum - (l.map g).sum) / c := by
      intro l f g c
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    rw [hsum_div]
    have hK0 : X0 / (19 * D) + 2 ≤ K := by
      have hX01 : X0 ≤ X1 := Nat.mul_le_mul_left (19 * v) hab
      have hdiv_le : X0 / (19 * D) ≤ X1 / (19 * D) := Nat.div_le_div_right hX01
      exact Nat.add_le_add_right hdiv_le 2
    rw [sum_segLen_eq_F_bad X1 K le_rfl, sum_segLen_eq_F_bad X0 K hK0]
    have hmono : F_bad X0 ≤ F_bad X1 := F_bad_mono (Nat.mul_le_mul_left (19 * v) hab)
    unfold badNum
    rw [Nat.cast_sub hmono]

/-! ### 6. Gauss-sum one-sided 14-speed block cover -/

private lemma block_reduction_ineq (m q h : ℕ) (t : ℝ) (j : ℕ) (hj : j < 14)
    (hq : 0 < q)
    (hbad : dist ((t * ((m + j : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 < (1 / 19 : ℝ)) :
    dist ((((q : ℝ) * (2 * (m : ℝ) + 13) / 2) * (t - (h : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) 0 <
      (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * |t - (h : ℝ) / (q : ℝ)| := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have h1 : dist (((q : ℝ) * (t * ((m + j : ℕ) : ℝ)) : ℝ) : UnitAddCircle) 0 < (q : ℝ) / 19 := by
    have hle := dist_nat_mul_le q (t * ((m + j : ℕ) : ℝ))
    have hlt : (q : ℝ) * dist ((t * ((m + j : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 < (q : ℝ) * (1 / 19) :=
      mul_lt_mul_of_pos_left hbad hqpos
    linarith
  set Q : ℝ := (q : ℝ) * (2 * (m : ℝ) + 13) / 2
  set u : ℝ := t - (h : ℝ) / (q : ℝ)
  set z : ℤ := round ((q : ℝ) * (t * ((m + j : ℕ) : ℝ)))
  have habs1 : |(q : ℝ) * (t * ((m + j : ℕ) : ℝ)) - (z : ℝ)| < (q : ℝ) / 19 :=
    dist_lt_iff_exists_int _ _ h1
  have hident : Q * u - ((z - ((h * (m + j) : ℕ) : ℤ) : ℤ) : ℝ) =
      ((q : ℝ) * (t * ((m + j : ℕ) : ℝ)) - (z : ℝ)) +
      ((13 / 2 : ℝ) - (j : ℝ)) * (q : ℝ) * u := by
    simp only [Q, u]
    push_cast
    field_simp [hqne]
    ring
  have hshift_le : |((13 / 2 : ℝ) - (j : ℝ)) * (q : ℝ) * u| ≤ (13 / 2 : ℝ) * (q : ℝ) * |u| := by
    have hjR : (j : ℝ) ≤ 13 := by exact_mod_cast (show j ≤ 13 by omega)
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have habsj : |(13 / 2 : ℝ) - (j : ℝ)| ≤ 13 / 2 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (le_of_lt hqpos)]
    have hq_u : 0 ≤ (q : ℝ) * |u| := mul_nonneg (le_of_lt hqpos) (abs_nonneg u)
    have := mul_le_mul_of_nonneg_right habsj hq_u
    linarith
  have htri := dist_le_abs_sub_int (Q * u) (z - ((h * (m + j) : ℕ) : ℤ))
  rw [hident] at htri
  have htri2 := abs_add_le ((q : ℝ) * (t * ((m + j : ℕ) : ℝ)) - (z : ℝ))
    (((13 / 2 : ℝ) - (j : ℝ)) * (q : ℝ) * u)
  linarith

private lemma sum_linear_range (N : ℕ) (a b : ℝ) :
    ((List.range N).map fun (j : ℕ) => a + b * (j : ℝ)).sum =
      (N : ℝ) * a + b * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
    push_cast
    ring

private lemma block_sum_bound (q u0N u1N lenN : ℕ) (Q : ℝ)
    (hq1 : 1 ≤ q) (hq8 : q ≤ 8)
    (hu1_add : u1N = u0N + lenN)
    (hQge : (2049 : ℝ) * (q : ℝ) / 2 ≤ Q) :
    let A := 2049 * q * lenN + 4 * D
    let B := 4 * 2049 * q * D + 19 * 2049 * 13 * q * (u0N + u1N) + 38 * 26 * D
    let u0 : ℝ := (u0N : ℝ) / (D : ℝ)
    let u1 : ℝ := (u1N : ℝ) / (D : ℝ)
    let k0 : ℕ := ⌊Q * u0 + 1 / 2⌋₊
    let k1 : ℕ := ⌊Q * u1 + 1 / 2⌋₊
    let N : ℕ := k1 + 1 - k0
    ((List.range N).map fun (j : ℕ) =>
      2 * ((q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * (((k0 + j : ℕ) : ℝ) + 1 / 2) / Q) / Q).sum ≤
    ((A * B * (840 / q) : ℕ) : ℝ) / ((DEN_BLK : ℝ) * (D : ℝ)) := by
  intro A B u0 u1 k0 k1 N
  have hq_div_840 : q ∣ 840 := by
    have : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hQpos : 0 < Q := by linarith [mul_pos (by norm_num : (0 : ℝ) < 2049 / 2) hqpos]
  set Llen : ℝ := (lenN : ℝ) / (D : ℝ)
  have hu0_nonneg : 0 ≤ u0 := div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos)
  have hLlen_nonneg : 0 ≤ Llen := div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos)
  have hu1_eq : u1 = u0 + Llen := by
    simp only [u0, u1, Llen, hu1_add]; push_cast; ring
  have hk01 : k0 ≤ k1 := Nat.floor_mono (by
    have : Q * u0 ≤ Q * u1 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hQpos)
    linarith)
  have hrewrite : ((List.range N).map fun (j : ℕ) =>
      2 * ((q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * (((k0 + j : ℕ) : ℝ) + 1 / 2) / Q) / Q) =
      (List.range N).map fun (j : ℕ) =>
        (2 * (q : ℝ) / (19 * Q) + 13 * (q : ℝ) * ((k0 : ℝ) + 1 / 2) / (Q * Q)) +
        (13 * (q : ℝ) / (Q * Q)) * (j : ℝ) := by
    congr 1; funext j; push_cast; ring
  rw [hrewrite, sum_linear_range]
  have hfactor : (N : ℝ) * (2 * (q : ℝ) / (19 * Q) + 13 * (q : ℝ) * ((k0 : ℝ) + 1 / 2) / (Q * Q)) +
      (13 * (q : ℝ) / (Q * Q)) * ((N : ℝ) * ((N : ℝ) - 1) / 2) =
      ((N : ℝ) / Q) * (2 * (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * (((2 * k0 + N : ℕ) : ℝ) / Q)) := by
    push_cast; field_simp [ne_of_gt hQpos]; ring
  rw [hfactor]
  have hk0_gt : Q * u0 - 1 / 2 < (k0 : ℝ) := by
    have := Nat.lt_floor_add_one (Q * u0 + 1 / 2); linarith
  have hk0_le : (k0 : ℝ) ≤ Q * u0 + 1 / 2 :=
    Nat.floor_le (by linarith [mul_nonneg (le_of_lt hQpos) hu0_nonneg])
  have hk1_le : (k1 : ℝ) ≤ Q * u1 + 1 / 2 :=
    Nat.floor_le (by
      have : 0 ≤ Q * u1 := mul_nonneg (le_of_lt hQpos) (by linarith)
      linarith)
  have hN_le : (N : ℝ) ≤ Q * Llen + 2 := by
    have hNeq : (N : ℝ) = (k1 : ℝ) + 1 - (k0 : ℝ) := by
      have : k0 ≤ k1 + 1 := by omega
      have := Nat.cast_sub (R := ℝ) this
      push_cast at this; linarith
    have hQL : Q * u1 - Q * u0 = Q * Llen := by rw [hu1_eq]; ring
    rw [hNeq]; linarith
  have hNQ_le : (N : ℝ) / Q ≤ Llen + 2 / Q := by
    rw [div_le_iff₀ hQpos]
    have hcancel : (Llen + 2 / Q) * Q = Q * Llen + 2 := by field_simp [ne_of_gt hQpos]
    linarith
  have h2kN : ((2 * k0 + N : ℕ) : ℝ) ≤ Q * (u0 + u1) + 2 := by
    have hsumN : 2 * k0 + N = k0 + k1 + 1 := by omega
    rw [hsumN]; push_cast; linarith
  have hmid_le : ((2 * k0 + N : ℕ) : ℝ) / Q ≤ u0 + u1 + 2 / Q := by
    rw [div_le_iff₀ hQpos]
    have hcancel : (u0 + u1 + 2 / Q) * Q = Q * (u0 + u1) + 2 := by field_simp [ne_of_gt hQpos]
    linarith
  have hinvQ : 1 / Q ≤ 2 / (2049 * (q : ℝ)) := by
    rw [div_le_div_iff₀ hQpos (mul_pos (by norm_num) hqpos)]
    linarith
  have h2invQ : 2 / Q ≤ 4 / (2049 * (q : ℝ)) := by
    have h1 : 2 / Q = 2 * (1 / Q) := by ring
    have h2 : 4 / (2049 * (q : ℝ)) = 2 * (2 / (2049 * (q : ℝ))) := by ring
    linarith
  have hNQ_le2 : (N : ℝ) / Q ≤ Llen + 4 / (2049 * (q : ℝ)) := by linarith
  have hsec_le : 2 * (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * (((2 * k0 + N : ℕ) : ℝ) / Q) ≤
      2 * (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * (u0 + u1) + 26 / 2049 := by
    have h13_1 : (13 / 2 : ℝ) * (q : ℝ) * (((2 * k0 + N : ℕ) : ℝ) / Q) ≤
        (13 / 2 : ℝ) * (q : ℝ) * (u0 + u1 + 2 / Q) :=
      mul_le_mul_of_nonneg_left hmid_le (mul_nonneg (by norm_num) (le_of_lt hqpos))
    have h13_2 : (13 / 2 : ℝ) * (q : ℝ) * (2 / Q) ≤ 26 / 2049 := by
      have hstep : (13 / 2 : ℝ) * (q : ℝ) * (2 / Q) = 13 * (q : ℝ) * (1 / Q) := by ring
      rw [hstep]
      have hmul := mul_le_mul_of_nonneg_left hinvQ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13) (le_of_lt hqpos))
      have hcalc : 13 * (q : ℝ) * (2 / (2049 * (q : ℝ))) = 26 / 2049 := by
        field_simp [ne_of_gt hqpos]; ring
      linarith
    have hexp : (13 / 2 : ℝ) * (q : ℝ) * (u0 + u1 + 2 / Q) =
        (13 / 2 : ℝ) * (q : ℝ) * (u0 + u1) + (13 / 2 : ℝ) * (q : ℝ) * (2 / Q) := by ring
    linarith
  have hprod_nonneg1 : 0 ≤ 2 * (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * (((2 * k0 + N : ℕ) : ℝ) / Q) :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) (le_of_lt hqpos)) (by norm_num))
      (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hqpos))
        (div_nonneg (Nat.cast_nonneg _) (le_of_lt hQpos)))
  have hprod_nonneg2 : 0 ≤ Llen + 4 / (2049 * (q : ℝ)) :=
    add_nonneg hLlen_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (le_of_lt hqpos)))
  have hprod : ((N : ℝ) / Q) *
      (2 * (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * (((2 * k0 + N : ℕ) : ℝ) / Q)) ≤
      (Llen + 4 / (2049 * (q : ℝ))) *
        (2 * (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * (u0 + u1) + 26 / 2049) :=
    mul_le_mul hNQ_le2 hsec_le hprod_nonneg1 hprod_nonneg2
  have hexact : (Llen + 4 / (2049 * (q : ℝ))) *
      (2 * (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * (u0 + u1) + 26 / 2049) =
      ((A * B * (840 / q) : ℕ) : ℝ) / ((DEN_BLK : ℝ) * (D : ℝ)) := by
    have h840 : (q : ℝ) * ((840 / q : ℕ) : ℝ) = 840 := by
      exact_mod_cast Nat.mul_div_cancel' hq_div_840
    have hA_eq : (A : ℝ) = 2049 * (q : ℝ) * (lenN : ℝ) + 4 * (D : ℝ) := by
      simp only [A]; push_cast; ring
    have hB_eq : (B : ℝ) = 4 * 2049 * (q : ℝ) * (D : ℝ) +
        19 * 2049 * 13 * (q : ℝ) * ((u0N : ℝ) + (u1N : ℝ)) + 38 * 26 * (D : ℝ) := by
      simp only [B]; push_cast; ring
    have hDEN_eq : (DEN_BLK : ℝ) = 38 * 2049 * 2049 * 840 * (D : ℝ) := by
      simp only [DEN_BLK]; push_cast; ring
    simp only [Llen, u0, u1]
    rw [Nat.cast_mul, Nat.cast_mul, hA_eq, hB_eq, hDEN_eq]
    have h840_div : ((840 / q : ℕ) : ℝ) = 840 / (q : ℝ) := by
      rw [eq_div_iff (ne_of_gt hqpos)]; linarith
    rw [h840_div]
    field_simp [ne_of_gt hDpos, ne_of_gt hqpos]
    ring
  linarith

private lemma block_offset_hit (q : ℕ) (Q u0 u1 d : ℝ)
    (hqpos : (0 : ℝ) < (q : ℝ)) (hQpos : 0 < Q)
    (hu0_nonneg : 0 ≤ u0) (hd_lo : u0 ≤ d) (hd_hi : d ≤ u1)
    (heta_half : (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * u1 < 1 / 2)
    (hred : dist ((Q * d : ℝ) : UnitAddCircle) 0 < (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * d) :
    let k0 : ℕ := ⌊Q * u0 + 1 / 2⌋₊
    let k1 : ℕ := ⌊Q * u1 + 1 / 2⌋₊
    let N : ℕ := k1 + 1 - k0
    ∃ j < N,
      let k := k0 + j
      let η := (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * ((k : ℝ) + 1 / 2) / Q
      ((k : ℝ) - η) / Q < d ∧ d < ((k : ℝ) + η) / Q := by
  intro k0 k1 N
  have hd0 : 0 ≤ d := le_trans hu0_nonneg hd_lo
  have hred_half : dist ((Q * d : ℝ) : UnitAddCircle) 0 < 1 / 2 := by
    have : (13 / 2 : ℝ) * (q : ℝ) * d ≤ (13 / 2 : ℝ) * (q : ℝ) * u1 :=
      mul_le_mul_of_nonneg_left hd_hi (mul_nonneg (by norm_num) (le_of_lt hqpos))
    linarith
  have habs := dist_lt_iff_exists_int (Q * d) _ hred
  have habs_half : |Q * d - (round (Q * d) : ℝ)| < 1 / 2 :=
    dist_lt_iff_exists_int _ _ hred_half
  have hz0 : (0 : ℤ) ≤ round (Q * d) :=
    round_nonneg_of_nonneg (mul_nonneg (le_of_lt hQpos) hd0)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hz0
  have hkR : (round (Q * d) : ℝ) = (k : ℝ) := by exact_mod_cast hk
  rw [hkR] at habs habs_half
  rw [abs_lt] at habs habs_half
  have hk_ge : k0 ≤ k := by
    have hQu0 : Q * u0 ≤ Q * d := mul_le_mul_of_nonneg_left hd_lo (le_of_lt hQpos)
    have hlt : Q * u0 + 1 / 2 < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hfl : k0 < k + 1 :=
      (Nat.floor_lt (by linarith [mul_nonneg (le_of_lt hQpos) hu0_nonneg])).mpr hlt
    omega
  have hk_le : k ≤ k1 := by
    have hQu1 : Q * d ≤ Q * u1 := mul_le_mul_of_nonneg_left hd_hi (le_of_lt hQpos)
    exact Nat.le_floor (by linarith)
  have hj_lt : k - k0 < N := by omega
  have hd_lt_k : d < ((k : ℝ) + 1 / 2) / Q := (lt_div_iff₀ hQpos).mpr (by linarith)
  set η := (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * ((k : ℝ) + 1 / 2) / Q
  have habs_eta : -η < Q * d - (k : ℝ) ∧ Q * d - (k : ℝ) < η := by
    have hmono : (13 / 2 : ℝ) * (q : ℝ) * d <
        (13 / 2 : ℝ) * (q : ℝ) * (((k : ℝ) + 1 / 2) / Q) :=
      mul_lt_mul_of_pos_left hd_lt_k (mul_pos (by norm_num) hqpos)
    have heq : (13 / 2 : ℝ) * (q : ℝ) * (((k : ℝ) + 1 / 2) / Q) =
        (13 / 2 : ℝ) * (q : ℝ) * ((k : ℝ) + 1 / 2) / Q := by ring
    dsimp only [η]
    constructor <;> linarith
  refine ⟨k - k0, hj_lt, ?_, ?_⟩
  · have hkadd : k0 + (k - k0) = k := Nat.add_sub_cancel' hk_ge
    rw [hkadd]
    exact (div_lt_iff₀ hQpos).mpr (by dsimp only [η] at habs_eta; rw [mul_comm d Q]; linarith)
  · have hkadd : k0 + (k - k0) = k := Nat.add_sub_cancel' hk_ge
    rw [hkadd]
    exact (lt_div_iff₀ hQpos).mpr (by dsimp only [η] at habs_eta; rw [mul_comm d Q]; linarith)

private lemma block_bad_cover_one_sided (m q h aN bN : ℕ)
    (hm : 1018 ≤ m) (hq1 : 1 ≤ q) (hq8 : q ≤ 8) (hh : h ≤ q)
    (hab : aN < bN) (_hbD : bN ≤ D)
    (hside : h * (D / q) ≤ aN ∨ bN ≤ h * (D / q))
    (heta : let cN := h * (D / q)
            let u1N := if cN ≤ aN then bN - cN else cN - aN
            2 * q * D + 19 * 13 * q * u1N < 19 * D) :
    let cN := h * (D / q)
    let u0N := if cN ≤ aN then aN - cN else cN - bN
    let u1N := if cN ≤ aN then bN - cN else cN - aN
    let lenN := bN - aN
    let A := 2049 * q * lenN + 4 * D
    let B := 4 * 2049 * q * D + 19 * 2049 * 13 * q * (u0N + u1N) + 38 * 26 * D
    ∃ L : List (ℝ × ℝ),
      (∀ t : ℝ, (aN : ℝ) / (D : ℝ) ≤ t → t ≤ (bN : ℝ) / (D : ℝ) →
        (∃ j < 14, dist ((t * ((m + j : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 < (1 / 19 : ℝ)) →
        ∃ p ∈ L, p.1 < t ∧ t < p.2) ∧
      (L.map fun p => max (0 : ℝ) (min ((bN : ℝ) / (D : ℝ)) p.2 - max ((aN : ℝ) / (D : ℝ)) p.1)).sum ≤
        ((A * B * (840 / q) : ℕ) : ℝ) / ((DEN_BLK : ℝ) * (D : ℝ)) := by
  intro cN u0N u1N lenN A B
  have hq_div_D : q ∣ D := by
    have : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hq_div_840 : q ∣ 840 := by
    have : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  set c : ℝ := (h : ℝ) / (q : ℝ)
  have hc_eq : (cN : ℝ) / (D : ℝ) = c := by
    have hmul : q * (D / q) = D := Nat.mul_div_cancel' hq_div_D
    have hmulR : (q : ℝ) * ((D / q : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast hmul
    simp only [cN, c]
    push_cast
    field_simp [ne_of_gt hDpos, ne_of_gt hqpos]
    rw [← hmulR]; ring
  set Q : ℝ := (q : ℝ) * (2 * (m : ℝ) + 13) / 2
  have hQge : (2049 : ℝ) * (q : ℝ) / 2 ≤ Q := by
    have hmR : (1018 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hstep : (2049 : ℝ) ≤ 2 * (m : ℝ) + 13 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hqpos)
    simp only [Q]; linarith
  have hQpos : 0 < Q := by linarith [mul_pos (by norm_num : (0 : ℝ) < 2049 / 2) hqpos]
  set u0 : ℝ := (u0N : ℝ) / (D : ℝ)
  set u1 : ℝ := (u1N : ℝ) / (D : ℝ)
  set Llen : ℝ := (lenN : ℝ) / (D : ℝ)
  have hu0_nonneg : 0 ≤ u0 := div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos)
  have hLlen_nonneg : 0 ≤ Llen := div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos)
  have hu1_eq : u1 = u0 + Llen := by
    simp only [u0, u1, Llen, u0N, u1N, lenN]
    split_ifs with hca
    · have : bN - cN = (aN - cN) + (bN - aN) := by omega
      rw [this]; push_cast; ring
    · have hbc : bN ≤ cN := hside.resolve_left hca
      have : cN - aN = (cN - bN) + (bN - aN) := by omega
      rw [this]; push_cast; ring
  have heta_half : (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * u1 < 1 / 2 := by
    have hR : 2 * (q : ℝ) * (D : ℝ) + 19 * 13 * (q : ℝ) * (u1N : ℝ) < 19 * (D : ℝ) := by
      exact_mod_cast heta
    have h38D : (0 : ℝ) < 38 * (D : ℝ) := mul_pos (by norm_num) hDpos
    have hlhs : (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * u1 =
        (2 * (q : ℝ) * (D : ℝ) + 19 * 13 * (q : ℝ) * (u1N : ℝ)) / (38 * (D : ℝ)) := by
      simp only [u1]; field_simp [ne_of_gt hDpos]; ring
    rw [hlhs, div_lt_iff₀ h38D]
    linarith
  set k0 : ℕ := ⌊Q * u0 + 1 / 2⌋₊
  set k1 : ℕ := ⌊Q * u1 + 1 / 2⌋₊
  have hk01 : k0 ≤ k1 := Nat.floor_mono (by
    have : Q * u0 ≤ Q * u1 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hQpos)
    linarith)
  set N : ℕ := k1 + 1 - k0
  have hu1_nat : u1N = u0N + lenN := by
    simp only [u0N, u1N, lenN]
    split_ifs with hca
    · omega
    · have hbc : bN ≤ cN := hside.resolve_left hca; omega
  have hsum_bound := block_sum_bound q u0N u1N lenN Q hq1 hq8 hu1_nat hQge
  have hclip_le : ∀ (lo hi p1 p2 : ℝ), p1 ≤ p2 →
      max (0 : ℝ) (min hi p2 - max lo p1) ≤ p2 - p1 := by
    intro lo hi p1 p2 hp
    exact max_le (by linarith) (by have := min_le_right hi p2; have := le_max_right lo p1; linarith)
  have hlist_le : ∀ (l : List ℕ) (f g : ℕ → ℝ), (∀ x ∈ l, f x ≤ g x) →
      (l.map f).sum ≤ (l.map g).sum := by
    intro l f g hfg
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hfg a (List.mem_cons_self ..)) (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))
  by_cases hca : cN ≤ aN
  · let L : List (ℝ × ℝ) := (List.range N).map fun (j : ℕ) =>
      let k := k0 + j
      let η := (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * ((k : ℝ) + 1 / 2) / Q
      (c + ((k : ℝ) - η) / Q, c + ((k : ℝ) + η) / Q)
    refine ⟨L, ?_, ?_⟩
    · intro t ht1 ht2 ⟨j, hj14, hbad⟩
      have hred := block_reduction_ineq m q h t j hj14 (by omega) hbad
      have htc_lo : u0 ≤ t - c := by
        have hlo_eq : (aN : ℝ) / (D : ℝ) - c = u0 := by
          rw [← hc_eq]; simp only [u0, u0N, hca, ↓reduceIte]
          rw [Nat.cast_sub hca]; ring
        linarith
      have htc_hi : t - c ≤ u1 := by
        have hhi_eq : (bN : ℝ) / (D : ℝ) - c = u1 := by
          rw [← hc_eq]; simp only [u1, u1N, hca, ↓reduceIte]
          rw [Nat.cast_sub (le_trans hca (le_of_lt hab))]; ring
        linarith
      rw [abs_of_nonneg (le_trans hu0_nonneg htc_lo)] at hred
      obtain ⟨idx, hidx, hlt1, hlt2⟩ :=
        block_offset_hit q Q u0 u1 (t - c) hqpos hQpos hu0_nonneg htc_lo htc_hi heta_half hred
      set k := k0 + idx
      set η := (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * ((k : ℝ) + 1 / 2) / Q
      refine ⟨(c + ((k : ℝ) - η) / Q, c + ((k : ℝ) + η) / Q),
        List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩, by linarith, by linarith⟩
    · have hle_each : (L.map fun p => max (0 : ℝ) (min ((bN : ℝ) / (D : ℝ)) p.2 -
          max ((aN : ℝ) / (D : ℝ)) p.1)).sum ≤
          ((List.range N).map fun (j : ℕ) =>
            2 * ((q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * (((k0 + j : ℕ) : ℝ) + 1 / 2) / Q) / Q).sum := by
        simp only [L, List.map_map]
        apply hlist_le; intro j _
        set k := k0 + j
        set η := (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * ((k : ℝ) + 1 / 2) / Q
        have hη0 : 0 ≤ η := add_nonneg (div_nonneg (le_of_lt hqpos) (by norm_num))
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hqpos))
            (by linarith [Nat.cast_nonneg (α := ℝ) k])) (le_of_lt hQpos))
        have hstep := hclip_le ((aN : ℝ) / (D : ℝ)) ((bN : ℝ) / (D : ℝ))
          (c + ((k : ℝ) - η) / Q) (c + ((k : ℝ) + η) / Q)
          (by have : ((k : ℝ) - η) / Q ≤ ((k : ℝ) + η) / Q :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hQpos)
              linarith)
        have hdiff : (c + ((k : ℝ) + η) / Q) - (c + ((k : ℝ) - η) / Q) = 2 * η / Q := by ring
        dsimp only [Function.comp_apply]
        exact le_trans hstep (le_of_eq hdiff)
      exact le_trans hle_each hsum_bound
  · have hbc : bN ≤ cN := hside.resolve_left hca
    let L : List (ℝ × ℝ) := (List.range N).map fun (j : ℕ) =>
      let k := k0 + j
      let η := (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * ((k : ℝ) + 1 / 2) / Q
      (c - ((k : ℝ) + η) / Q, c - ((k : ℝ) - η) / Q)
    refine ⟨L, ?_, ?_⟩
    · intro t ht1 ht2 ⟨j, hj14, hbad⟩
      have hred := block_reduction_ineq m q h t j hj14 (by omega) hbad
      have hct_lo : u0 ≤ c - t := by
        have hlo_eq : c - (bN : ℝ) / (D : ℝ) = u0 := by
          rw [← hc_eq]; simp only [u0, u0N, hca, ↓reduceIte]
          rw [Nat.cast_sub hbc]; ring
        linarith
      have hct_hi : c - t ≤ u1 := by
        have hhi_eq : c - (aN : ℝ) / (D : ℝ) = u1 := by
          rw [← hc_eq]; simp only [u1, u1N, hca, ↓reduceIte]
          rw [Nat.cast_sub (le_trans (le_of_lt hab) hbc)]; ring
        linarith
      have habs_eq : |t - c| = c - t := by rw [abs_of_nonpos (by linarith)]; ring
      rw [habs_eq] at hred
      have hneg : dist ((Q * (c - t) : ℝ) : UnitAddCircle) 0 =
          dist ((Q * (t - c) : ℝ) : UnitAddCircle) 0 := by
        rw [show Q * (c - t) = -(Q * (t - c)) by ring]; exact dist_neg_eq _
      rw [← hneg] at hred
      obtain ⟨idx, hidx, hlt1, hlt2⟩ :=
        block_offset_hit q Q u0 u1 (c - t) hqpos hQpos hu0_nonneg hct_lo hct_hi heta_half hred
      set k := k0 + idx
      set η := (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * ((k : ℝ) + 1 / 2) / Q
      refine ⟨(c - ((k : ℝ) + η) / Q, c - ((k : ℝ) - η) / Q),
        List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩, by linarith, by linarith⟩
    · have hle_each : (L.map fun p => max (0 : ℝ) (min ((bN : ℝ) / (D : ℝ)) p.2 -
          max ((aN : ℝ) / (D : ℝ)) p.1)).sum ≤
          ((List.range N).map fun (j : ℕ) =>
            2 * ((q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * (((k0 + j : ℕ) : ℝ) + 1 / 2) / Q) / Q).sum := by
        simp only [L, List.map_map]
        apply hlist_le; intro j _
        set k := k0 + j
        set η := (q : ℝ) / 19 + (13 / 2 : ℝ) * (q : ℝ) * ((k : ℝ) + 1 / 2) / Q
        have hη0 : 0 ≤ η := add_nonneg (div_nonneg (le_of_lt hqpos) (by norm_num))
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hqpos))
            (by linarith [Nat.cast_nonneg (α := ℝ) k])) (le_of_lt hQpos))
        have hstep := hclip_le ((aN : ℝ) / (D : ℝ)) ((bN : ℝ) / (D : ℝ))
          (c - ((k : ℝ) + η) / Q) (c - ((k : ℝ) - η) / Q)
          (by have : ((k : ℝ) - η) / Q ≤ ((k : ℝ) + η) / Q :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hQpos)
              linarith)
        have hdiff : (c - ((k : ℝ) - η) / Q) - (c - ((k : ℝ) + η) / Q) = 2 * η / Q := by ring
        dsimp only [Function.comp_apply]
        exact le_trans hstep (le_of_eq hdiff)
      exact le_trans hle_each hsum_bound

/-! ### 7. Weighted-interval contradiction theorem -/

private lemma length_filter_split {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter fun x => !p x).length + (l.filter p).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> simp [List.filter, hp] <;> omega

private lemma nodup_subset_length_le : ∀ (F L : List ℕ), F.Nodup → (∀ x ∈ F, x ∈ L) →
    F.length ≤ L.length := by
  intro F
  induction F with
  | nil => intro _ _ _; simp
  | cons a tl ih =>
    intro L hnd hsub
    rw [List.nodup_cons] at hnd
    have haL : a ∈ L := hsub a (List.mem_cons_self ..)
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem haL
    have htl : ∀ x ∈ tl, x ∈ L₁ ++ L₂ := by
      intro x hx
      have hxne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      have hxL : x ∈ L₁ ++ a :: L₂ := hsub x (List.mem_cons_of_mem _ hx)
      simp only [List.mem_append, List.mem_cons] at hxL ⊢
      rcases hxL with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd rfl hxne
      · exact Or.inr h2
    have hrec := ih (L₁ ++ L₂) hnd.2 htl
    simp only [List.length_cons, List.length_append] at hrec ⊢
    omega

private lemma rem_list_length_le (S F : List ℕ) (hFn : F.Nodup) (hFS : ∀ f ∈ F, f ∈ S) :
    (S.dedup.filter fun x => !memNat x F).length + F.length ≤ S.length := by
  have h1 := length_filter_split S.dedup (fun x => memNat x F)
  have h2 : F.length ≤ (S.dedup.filter fun x => memNat x F).length := by
    apply nodup_subset_length_le F _ hFn
    intro x hx
    rw [List.mem_filter]
    exact ⟨List.mem_dedup.mpr (hFS x hx), (memNat_iff x F).mpr hx⟩
  have h3 : S.dedup.length ≤ S.length := List.Sublist.length_le (List.dedup_sublist S)
  omega

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_nat_cast {α : Type*} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℝ) = (l.map fun x => (f x : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

private lemma list_sum_swap {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → ℝ) :
    (l₁.map fun x => (l₂.map fun y => f x y).sum).sum =
      (l₂.map fun y => (l₁.map fun x => f x y).sum).sum := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction l₂ with
    | nil => simp
    | cons _ tl ih => rw [List.map_cons, List.sum_cons, zero_add, ← ih]
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, list_sum_map_add, ih]

private lemma ite_ble_eq {a b : ℕ} {α : Type*} (x y : α) :
    (if Nat.ble a b = true then x else y) = (if a ≤ b then x else y) := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, if_pos rfl, if_pos h]
  · have hf : Nat.ble a b = false := by
      cases hv : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp hv) h
    simp [hf, h]

private lemma entry_cover_ineq (m : ℕ) (hm : 1018 ≤ m)
    (F U : List ℕ) (hUpos : ∀ v ∈ U, 0 < v)
    (e : Entry) (he : checkEntry F e = true)
    (hfail : ∀ t : ℝ, (e.2.2.2.1 : ℝ) / (D : ℝ) ≤ t → t ≤ (e.2.2.2.2 : ℝ) / (D : ℝ) →
      (∃ j < 14, dist ((t * ((m + j : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 < (1 / 19 : ℝ)) ∨
      (∃ v ∈ U, dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 < (1 / 19 : ℝ))) :
    ((e.2.2.2.2 - e.2.2.2.1 : ℕ) : ℝ) / (D : ℝ) ≤
      (((entryBlkNum (1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) : ℕ) : ℝ) / ((DEN_BLK : ℝ) * (D : ℝ))) +
      (U.map fun v => (badNum e.2.2.2.1 e.2.2.2.2 v : ℝ) / (19 * (v : ℝ) * (D : ℝ))).sum := by
  rcases e with ⟨_c, q, h, aN, bN⟩
  simp only [checkEntry, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨hq1, hq8⟩, hh⟩, hab⟩, hbD⟩, hside⟩, heta_raw⟩, _hsafe⟩ := he
  have heta : (let cN := h * (D / q)
               let u1N := if cN ≤ aN then bN - cN else cN - aN
               2 * q * D + 19 * 13 * q * u1N < 19 * D) := heta_raw
  obtain ⟨Lblk, hblk_cov, hblk_sum⟩ :=
    block_bad_cover_one_sided m q h aN bN hm hq1 hq8 hh hab hbD hside heta
  have hU_cov : ∀ (W : List ℕ), (∀ v ∈ W, 0 < v) →
      ∃ Lw : List (ℝ × ℝ),
        (∀ t : ℝ, (aN : ℝ) / (D : ℝ) ≤ t → t ≤ (bN : ℝ) / (D : ℝ) →
          (∃ v ∈ W, dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 < (1 / 19 : ℝ)) →
          ∃ p ∈ Lw, p.1 < t ∧ t < p.2) ∧
        (Lw.map fun p => max (0 : ℝ) (min ((bN : ℝ) / (D : ℝ)) p.2 - max ((aN : ℝ) / (D : ℝ)) p.1)).sum =
          (W.map fun v => (badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D : ℝ))).sum := by
    intro W
    induction W with
    | nil =>
      intro _
      exact ⟨[], by intro _ _ _ ⟨_, hmem, _⟩; simp at hmem, by simp only [List.map_nil, List.sum_nil]⟩
    | cons v tl ih =>
      intro hpos
      obtain ⟨Lv, hv_cov, hv_sum⟩ := speed_bad_cover aN bN v (le_of_lt hab) (hpos v (List.mem_cons_self ..))
      obtain ⟨Ltl, htl_cov, htl_sum⟩ := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      refine ⟨Lv ++ Ltl, ?_, ?_⟩
      · intro t ht1 ht2 ⟨w, hw, hwbad⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · obtain ⟨p, hp, hp1, hp2⟩ := hv_cov t ht1 ht2 hwbad
          exact ⟨p, List.mem_append_left _ hp, hp1, hp2⟩
        · obtain ⟨p, hp, hp1, hp2⟩ := htl_cov t ht1 ht2 ⟨w, hw, hwbad⟩
          exact ⟨p, List.mem_append_right _ hp, hp1, hp2⟩
      · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hv_sum, htl_sum]
  obtain ⟨LU, hU_c, hU_s⟩ := hU_cov U hUpos
  have hcov_all : ∀ t : ℝ, (aN : ℝ) / (D : ℝ) ≤ t → t ≤ (bN : ℝ) / (D : ℝ) →
      ∃ p ∈ Lblk ++ LU, p.1 < t ∧ t < p.2 := by
    intro t ht1 ht2
    rcases hfail t ht1 ht2 with hblk | hU
    · obtain ⟨p, hp, hp1, hp2⟩ := hblk_cov t ht1 ht2 hblk
      exact ⟨p, List.mem_append_left _ hp, hp1, hp2⟩
    · obtain ⟨p, hp, hp1, hp2⟩ := hU_c t ht1 ht2 hU
      exact ⟨p, List.mem_append_right _ hp, hp1, hp2⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hle : (aN : ℝ) / (D : ℝ) ≤ (bN : ℝ) / (D : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hab) (le_of_lt hDpos)
  have hopen := open_cover_le_sum (Lblk ++ LU).length (Lblk ++ LU) rfl
    ((aN : ℝ) / (D : ℝ)) ((bN : ℝ) / (D : ℝ)) hle hcov_all
  simp only [List.map_append, List.sum_append, hU_s] at hopen
  have hlen_eq : (bN : ℝ) / (D : ℝ) - (aN : ℝ) / (D : ℝ) = ((bN - aN : ℕ) : ℝ) / (D : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hab)]; ring
  have hblk_id : entryBlkNum (1, q, h, aN, bN) =
      (let cN := h * (D / q)
       let u0N := if cN ≤ aN then aN - cN else cN - bN
       let u1N := if cN ≤ aN then bN - cN else cN - aN
       let lenN := bN - aN
       let A := 2049 * q * lenN + 4 * D
       let B := 4 * 2049 * q * D + 19 * 2049 * 13 * q * (u0N + u1N) + 38 * 26 * D
       A * B * (840 / q)) := by
    simp only [entryBlkNum, one_mul, ite_ble_eq]
    rfl
  rw [hblk_id]
  linarith

private lemma leaf_sound (m a b c d : ℕ) (hm : 1018 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (lf : Leaf) (hchk : checkLeaf lf = true)
    (hF_in : ∀ f ∈ lf.1, f ∈ ([a, b, c, d] : List ℕ))
    (hE_out : ∀ x ∈ lf.2.1, x ∉ ([a, b, c, d] : List ℕ)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      (1 / 19 : ℝ) ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  rcases lf with ⟨F, excl, raw⟩
  dsimp only at hF_in hE_out
  set S : List ℕ := [a, b, c, d]
  set U : List ℕ := S.dedup.filter fun x => !memNat x F
  have hchk' := hchk
  simp only [checkLeaf, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk'
  obtain ⟨⟨⟨⟨hFn_b, hFlen⟩, hraw_b⟩, hblk_lt⟩, hrem_ok⟩ := hchk'
  have hFn : F.Nodup := nodup_of_nodupNat F hFn_b
  have hraw_ok : ∀ e ∈ raw, checkEntry F e = true := allEntries_sound F raw hraw_b
  have hU_len : U.length ≤ 4 - F.length := by
    have h := rem_list_length_le S F hFn hF_in
    change U.length + F.length ≤ S.length at h
    have hSlen : S.length = 4 := rfl
    omega
  have hU_pos : ∀ v ∈ U, 0 < v := by
    intro v hv
    have hvS : v ∈ S := List.mem_dedup.mp (List.mem_filter.mp hv).1
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hvS
    rcases hvS with rfl | rfl | rfl | rfl <;> assumption
  have hU_notF : ∀ v ∈ U, v ∉ F := by
    intro v hv
    have hnf := (List.mem_filter.mp hv).2
    simp only [Bool.not_eq_true'] at hnf
    exact (memNat_false_iff v F).mp hnf
  have hU_notE : ∀ v ∈ U, v ∉ excl := by
    intro v hv hvE
    have hvS : v ∈ S := List.mem_dedup.mp (List.mem_filter.mp hv).1
    exact hE_out v hvE hvS
  have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hDENpos : (0 : ℝ) < (DEN_BLK : ℝ) := by norm_num [DEN_BLK, D]
  by_contra hno
  push Not at hno
  have hfail_entry : ∀ e ∈ raw,
      ∀ t : ℝ, (e.2.2.2.1 : ℝ) / (D : ℝ) ≤ t → t ≤ (e.2.2.2.2 : ℝ) / (D : ℝ) →
        (∃ j < 14, dist ((t * ((m + j : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 < (1 / 19 : ℝ)) ∨
        (∃ v ∈ U, dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 < (1 / 19 : ℝ)) := by
    intro e he t ht1 ht2
    have ht0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos)) ht1
    obtain ⟨v, hv_mem, hv_bad⟩ := hno t ht0
    rw [List.mem_append] at hv_mem
    rcases hv_mem with hv_blk | hv_S
    · rw [List.mem_range'] at hv_blk
      obtain ⟨j, hj14, rfl⟩ := hv_blk
      exact Or.inl ⟨j, hj14, by simpa using hv_bad⟩
    · by_cases hvF : v ∈ F
      · have hsafe_all : allSafe e.2.2.2.1 e.2.2.2.2 F = true := by
          have := hraw_ok e he
          simp only [checkEntry, Bool.and_eq_true] at this
          exact this.2
        have hsafe_v : isSafeNat e.2.2.2.1 e.2.2.2.2 v = true :=
          allSafe_sound e.2.2.2.1 e.2.2.2.2 F hsafe_all v hvF
        have hge := safe_of_isSafeNat e.2.2.2.1 e.2.2.2.2 v hsafe_v t ht1 ht2
        linarith
      · refine Or.inr ⟨v, ?_, hv_bad⟩
        rw [List.mem_filter]
        refine ⟨List.mem_dedup.mpr hv_S, ?_⟩
        simp only [Bool.not_eq_true']
        exact (memNat_false_iff v F).mpr hvF
  set M_tot : ℕ := sumMtot raw
  set blk_num : ℕ := sumBlk raw
  set sum_c : ℕ := sumC raw
  have hMtot_eq : M_tot = (raw.map fun e => e.1 * (e.2.2.2.2 - e.2.2.2.1)).sum := sumMtot_eq raw
  have hblk_eq : blk_num = (raw.map entryBlkNum).sum := sumBlk_eq raw
  have hsumc_eq : sum_c = (raw.map fun e => e.1).sum := sumC_eq raw
  have hweight :
      (M_tot : ℝ) / (D : ℝ) ≤
        (blk_num : ℝ) / ((DEN_BLK : ℝ) * (D : ℝ)) +
        (U.map fun v => (sumBad raw v : ℝ) / (19 * (v : ℝ) * (D : ℝ))).sum := by
    have hper : ∀ e ∈ raw,
        (e.1 : ℝ) * (((e.2.2.2.2 - e.2.2.2.1 : ℕ) : ℝ) / (D : ℝ)) ≤
        (e.1 : ℝ) * (((entryBlkNum (1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) : ℕ) : ℝ) /
            ((DEN_BLK : ℝ) * (D : ℝ))) +
        (U.map fun v => (e.1 : ℝ) * ((badNum e.2.2.2.1 e.2.2.2.2 v : ℝ) /
            (19 * (v : ℝ) * (D : ℝ)))).sum := by
      intro e he
      have hineq := entry_cover_ineq m hm F U hU_pos e (hraw_ok e he) (hfail_entry e he)
      have hc0 : (0 : ℝ) ≤ (e.1 : ℝ) := Nat.cast_nonneg e.1
      have hmul := mul_le_mul_of_nonneg_left hineq hc0
      rw [mul_add, ← list_sum_map_mul_left] at hmul
      exact hmul
    have hsum_le := list_sum_map_le raw _ _ hper
    rw [list_sum_map_add, list_sum_swap] at hsum_le
    have hlhs : (raw.map fun e => (e.1 : ℝ) * (((e.2.2.2.2 - e.2.2.2.1 : ℕ) : ℝ) / (D : ℝ))).sum =
        (M_tot : ℝ) / (D : ℝ) := by
      rw [hMtot_eq, list_sum_map_nat_cast]
      have hrew : (raw.map fun e => (e.1 : ℝ) * (((e.2.2.2.2 - e.2.2.2.1 : ℕ) : ℝ) / (D : ℝ))) =
          (raw.map fun e => (1 / (D : ℝ)) * ((e.1 * (e.2.2.2.2 - e.2.2.2.1) : ℕ) : ℝ)) := by
        congr 1; funext e; push_cast; ring
      rw [hrew, list_sum_map_mul_left]; ring
    have hrhs1 : (raw.map fun e => (e.1 : ℝ) *
          (((entryBlkNum (1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) : ℕ) : ℝ) /
            ((DEN_BLK : ℝ) * (D : ℝ)))).sum =
        (blk_num : ℝ) / ((DEN_BLK : ℝ) * (D : ℝ)) := by
      rw [hblk_eq, list_sum_map_nat_cast]
      have hrew : (raw.map fun e => (e.1 : ℝ) *
            (((entryBlkNum (1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) : ℕ) : ℝ) /
              ((DEN_BLK : ℝ) * (D : ℝ)))) =
          (raw.map fun e => (1 / ((DEN_BLK : ℝ) * (D : ℝ))) * (entryBlkNum e : ℝ)) := by
        congr 1; funext e
        have hmulN : entryBlkNum e = e.1 * entryBlkNum (1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) := by
          rcases e with ⟨c, q, h, aN, bN⟩
          simp only [entryBlkNum]; ring
        rw [hmulN]; push_cast; ring
      rw [hrew, list_sum_map_mul_left]; ring
    have hrhs2 : (U.map fun v => (raw.map fun e =>
          (e.1 : ℝ) * ((badNum e.2.2.2.1 e.2.2.2.2 v : ℝ) / (19 * (v : ℝ) * (D : ℝ)))).sum).sum =
        (U.map fun v => (sumBad raw v : ℝ) / (19 * (v : ℝ) * (D : ℝ))).sum := by
      have hmap_eq : (U.map fun v => (raw.map fun e =>
            (e.1 : ℝ) * ((badNum e.2.2.2.1 e.2.2.2.2 v : ℝ) / (19 * (v : ℝ) * (D : ℝ)))).sum) =
          (U.map fun v => (sumBad raw v : ℝ) / (19 * (v : ℝ) * (D : ℝ))) := by
        apply List.map_congr_left
        intro v _
        rw [sumBad_eq, list_sum_map_nat_cast]
        have hrew : (raw.map fun e =>
              (e.1 : ℝ) * ((badNum e.2.2.2.1 e.2.2.2.2 v : ℝ) / (19 * (v : ℝ) * (D : ℝ)))) =
            (raw.map fun e => (1 / (19 * (v : ℝ) * (D : ℝ))) * ((e.1 * badNum e.2.2.2.1 e.2.2.2.2 v : ℕ) : ℝ)) := by
          congr 1; funext e; push_cast; ring
        rw [hrew, list_sum_map_mul_left]; ring
      rw [hmap_eq]
    linarith
  set rem : ℕ := 4 - F.length
  by_cases hrem0 : rem = 0
  · have hU_nil : U = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hU_nil] at hweight
    simp only [List.map_nil, List.sum_nil, add_zero] at hweight
    have hblkR : (blk_num : ℝ) < (M_tot : ℝ) * (DEN_BLK : ℝ) := by exact_mod_cast hblk_lt
    have hmul := (div_le_div_iff₀ hDpos (mul_pos hDENpos hDpos)).mp hweight
    have h1 : (M_tot : ℝ) * ((DEN_BLK : ℝ) * (D : ℝ)) = ((M_tot : ℝ) * (DEN_BLK : ℝ)) * (D : ℝ) := by ring
    have h2 : (blk_num : ℝ) * (D : ℝ) < ((M_tot : ℝ) * (DEN_BLK : ℝ)) * (D : ℝ) :=
      mul_lt_mul_of_pos_right hblkR hDpos
    linarith
  · have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem0
    have hbeq_false : Nat.beq rem 0 = false := nat_beq_false hrem0
    rw [hbeq_false] at hrem_ok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at hrem_ok
    obtain ⟨htail_lt, hsmall_ok⟩ := hrem_ok
    set gap : ℕ := M_tot * DEN_BLK - blk_num
    have hgapR : (gap : ℝ) = (M_tot : ℝ) * (DEN_BLK : ℝ) - (blk_num : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hblk_lt)]; push_cast; ring
    have hremRpos : (0 : ℝ) < (rem : ℝ) := Nat.cast_pos.mpr hrem_pos
    have hDEN_D_pos : (0 : ℝ) < (DEN_BLK : ℝ) * (D : ℝ) := mul_pos hDENpos hDpos
    have hremDEN_D_pos : (0 : ℝ) < (rem : ℝ) * (DEN_BLK : ℝ) * (D : ℝ) :=
      mul_pos (mul_pos hremRpos hDENpos) hDpos
    have hU_each : ∀ v ∈ U,
        (sumBad raw v : ℝ) / (19 * (v : ℝ) * (D : ℝ)) <
        (gap : ℝ) / ((rem : ℝ) * (DEN_BLK : ℝ) * (D : ℝ)) := by
      intro v hvU
      have hvpos : 0 < v := hU_pos v hvU
      have hvRpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hvpos
      have h19vD_pos : (0 : ℝ) < 19 * (v : ℝ) * (D : ℝ) :=
        mul_pos (mul_pos (by norm_num) hvRpos) hDpos
      have hstrict_nat : rem * DEN_BLK * sumBad raw v < 19 * v * gap := by
        by_cases hv_le : v ≤ Vmax
        · exact checkSmall_sound F excl raw (rem * DEN_BLK) gap Vmax hsmall_ok
            v hvpos hv_le (hU_notF v hvU) (hU_notE v hvU)
        · have hv_ge : Vmax + 1 ≤ v := by omega
          have hsum_bad : 19 * sumBad raw v ≤ 38 * v * M_tot + 34 * D * sum_c := by
            rw [sumBad_eq, hMtot_eq, hsumc_eq]
            have haux : ∀ (l : List Entry), (∀ e ∈ l, e.2.2.2.1 ≤ e.2.2.2.2) →
                19 * (l.map fun e => e.1 * badNum e.2.2.2.1 e.2.2.2.2 v).sum ≤
                38 * v * (l.map fun e => e.1 * (e.2.2.2.2 - e.2.2.2.1)).sum +
                34 * D * (l.map fun e => e.1).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons e tl ih =>
                simp only [List.map_cons, List.sum_cons]
                have he_le := hl e (List.mem_cons_self ..)
                have hbad := badNum_tail_le e.2.2.2.1 e.2.2.2.2 v he_le
                have h1 : 19 * (e.1 * badNum e.2.2.2.1 e.2.2.2.2 v) ≤
                    38 * v * (e.1 * (e.2.2.2.2 - e.2.2.2.1)) + 34 * D * e.1 := by
                  have hmul := Nat.mul_le_mul_left e.1 hbad
                  have h1a : 19 * (e.1 * badNum e.2.2.2.1 e.2.2.2.2 v) =
                      e.1 * (19 * badNum e.2.2.2.1 e.2.2.2.2 v) := by ring
                  have h1b : e.1 * (38 * v * (e.2.2.2.2 - e.2.2.2.1) + 34 * D) =
                      38 * v * (e.1 * (e.2.2.2.2 - e.2.2.2.1)) + 34 * D * e.1 := by ring
                  omega
                have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
                omega
            apply haux raw
            intro e he
            rcases e with ⟨c, q, h, aN, bN⟩
            have hce := hraw_ok (c, q, h, aN, bN) he
            simp only [checkEntry, Bool.and_eq_true, Nat.blt_eq] at hce
            exact le_of_lt hce.1.1.1.1.2
          have hstep1 : 19 * (Vmax + 1) * sumBad raw v ≤
              v * (38 * (Vmax + 1) * M_tot + 34 * D * sum_c) := by
            have hm1 := Nat.mul_le_mul_left (Vmax + 1) hsum_bad
            have hm2 : (Vmax + 1) * (34 * D * sum_c) ≤ v * (34 * D * sum_c) :=
              Nat.mul_le_mul_right _ hv_ge
            have hl1 : 19 * (Vmax + 1) * sumBad raw v = (Vmax + 1) * (19 * sumBad raw v) := by ring
            have hr1 : (Vmax + 1) * (38 * v * M_tot + 34 * D * sum_c) =
                v * (38 * (Vmax + 1) * M_tot) + (Vmax + 1) * (34 * D * sum_c) := by ring
            have hr2 : v * (38 * (Vmax + 1) * M_tot + 34 * D * sum_c) =
                v * (38 * (Vmax + 1) * M_tot) + v * (34 * D * sum_c) := by ring
            omega
          have h1 : 19 * (Vmax + 1) * (rem * DEN_BLK * sumBad raw v) ≤
              v * (rem * DEN_BLK * (38 * (Vmax + 1) * M_tot + 34 * D * sum_c)) := by
            have hmul := Nat.mul_le_mul_left (rem * DEN_BLK) hstep1
            have ha1 : 19 * (Vmax + 1) * (rem * DEN_BLK * sumBad raw v) =
                rem * DEN_BLK * (19 * (Vmax + 1) * sumBad raw v) := by ring
            have ha2 : v * (rem * DEN_BLK * (38 * (Vmax + 1) * M_tot + 34 * D * sum_c)) =
                rem * DEN_BLK * (v * (38 * (Vmax + 1) * M_tot + 34 * D * sum_c)) := by ring
            omega
          have h2 : v * (rem * DEN_BLK * (38 * (Vmax + 1) * M_tot + 34 * D * sum_c)) <
              v * (361 * (Vmax + 1) * gap) :=
            Nat.mul_lt_mul_of_pos_left htail_lt hvpos
          have h3 : 19 * (Vmax + 1) * (rem * DEN_BLK * sumBad raw v) <
              19 * (Vmax + 1) * (19 * v * gap) := by
            have h361 : v * (361 * (Vmax + 1) * gap) = 19 * (Vmax + 1) * (19 * v * gap) := by ring
            omega
          exact Nat.lt_of_mul_lt_mul_left h3
      have hstrictR : (rem : ℝ) * (DEN_BLK : ℝ) * (sumBad raw v : ℝ) <
          19 * (v : ℝ) * (gap : ℝ) := by exact_mod_cast hstrict_nat
      rw [div_lt_div_iff₀ h19vD_pos hremDEN_D_pos]
      have hmulD := mul_lt_mul_of_pos_right hstrictR hDpos
      have hl : (sumBad raw v : ℝ) * ((rem : ℝ) * (DEN_BLK : ℝ) * (D : ℝ)) =
          ((rem : ℝ) * (DEN_BLK : ℝ) * (sumBad raw v : ℝ)) * (D : ℝ) := by ring
      have hr : (gap : ℝ) * (19 * (v : ℝ) * (D : ℝ)) =
          (19 * (v : ℝ) * (gap : ℝ)) * (D : ℝ) := by ring
      linarith
    have hU_sum_lt :
        (U.map fun v => (sumBad raw v : ℝ) / (19 * (v : ℝ) * (D : ℝ))).sum <
        (gap : ℝ) / ((DEN_BLK : ℝ) * (D : ℝ)) := by
      have hgap_pos : (0 : ℝ) < (gap : ℝ) := Nat.cast_pos.mpr (by omega)
      by_cases hU0 : U = []
      · rw [hU0]; simp only [List.map_nil, List.sum_nil]
        exact div_pos hgap_pos hDEN_D_pos
      · have hstrict : ∀ (l : List ℕ) (f : ℕ → ℝ) (B : ℝ), l ≠ [] → (∀ x ∈ l, f x < B) →
            (l.map f).sum < (l.length : ℝ) * B := by
          intro l f B hne hlt
          induction l with
          | nil => exact absurd rfl hne
          | cons x tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            by_cases htl : tl = []
            · subst htl; simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero,
                zero_add, one_mul, add_zero]; exact hlt x (List.mem_cons_self ..)
            · have h1 := hlt x (List.mem_cons_self ..)
              have h2 := ih htl (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
              linarith
        have h1 := hstrict U _ ((gap : ℝ) / ((rem : ℝ) * (DEN_BLK : ℝ) * (D : ℝ))) hU0 hU_each
        have hlenR : (U.length : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hU_len
        have h2 : (U.length : ℝ) * ((gap : ℝ) / ((rem : ℝ) * (DEN_BLK : ℝ) * (D : ℝ))) ≤
            (rem : ℝ) * ((gap : ℝ) / ((rem : ℝ) * (DEN_BLK : ℝ) * (D : ℝ))) :=
          mul_le_mul_of_nonneg_right hlenR (le_of_lt (div_pos hgap_pos hremDEN_D_pos))
        have h3 : (rem : ℝ) * ((gap : ℝ) / ((rem : ℝ) * (DEN_BLK : ℝ) * (D : ℝ))) =
            (gap : ℝ) / ((DEN_BLK : ℝ) * (D : ℝ)) := by
          field_simp [ne_of_gt hremRpos, ne_of_gt hDENpos, ne_of_gt hDpos]
        linarith
    have hgap_eq : (M_tot : ℝ) / (D : ℝ) - (blk_num : ℝ) / ((DEN_BLK : ℝ) * (D : ℝ)) =
        (gap : ℝ) / ((DEN_BLK : ℝ) * (D : ℝ)) := by
      rw [hgapR]; field_simp [ne_of_gt hDENpos, ne_of_gt hDpos]
    linarith

/-! ### 8. Explicit 45-leaf certificate table & single kernel verification -/

private def allLeaves : List Leaf := [
  ([1, 2, 3, 4], [], [(2000, 5, 1, 1680, 1701)]),
  ([1, 2, 3, 5], [4], [(2000, 4, 1, 2100, 2132)]),
  ([1, 2, 3, 8], [4, 5], [(2000, 5, 1, 1680, 1701)]),
  ([1, 2, 3], [4, 5, 8], [(789, 4, 1, 2100, 2151), (2000, 4, 1, 2138, 2191), (728, 4, 1, 2031, 2100), (762, 4, 1, 2031, 2081), (1441, 4, 1, 2009, 2062), (243, 5, 1, 1680, 1725), (577, 5, 1, 1680, 1735), (83, 5, 1, 1693, 1725), (353, 5, 1, 1625, 1680), (88, 5, 2, 3360, 3393), (38, 5, 2, 3360, 3415), (87, 5, 2, 3305, 3360), (235, 5, 2, 3315, 3347)]),
  ([1, 2, 4, 5], [3], [(2000, 3, 2, 5600, 5651)]),
  ([1, 2, 4, 6], [3, 5], [(2000, 5, 1, 1680, 1701)]),
  ([1, 2, 4], [3, 5, 6], [(49, 3, 1, 2800, 2880), (2000, 3, 1, 2830, 2909), (1269, 3, 1, 2691, 2770), (588, 3, 1, 2655, 2741), (328, 5, 1, 1680, 1713), (8, 5, 1, 1693, 1725), (475, 5, 1, 1647, 1680), (817, 5, 2, 3373, 3405), (425, 5, 2, 3327, 3360), (815, 6, 1, 1400, 1421), (1087, 6, 1, 1379, 1400)]),
  ([1, 2, 5], [3, 4], [(1471, 3, 1, 2800, 2934), (1591, 3, 1, 2859, 2945), (1088, 3, 1, 2881, 2945), (2000, 3, 1, 2655, 2741), (1678, 3, 1, 2655, 2719), (759, 4, 1, 2100, 2169), (909, 4, 1, 2100, 2185), (1275, 4, 1, 2015, 2100)]),
  ([1, 2, 6, 8], [3, 4, 5], [(2000, 5, 1, 1680, 1701)]),
  ([1, 2, 6], [3, 4, 5, 8], [(2000, 3, 1, 2874, 2909), (1292, 3, 1, 2691, 2726), (763, 3, 1, 2666, 2726), (452, 4, 1, 2119, 2169), (768, 4, 1, 2138, 2191), (1888, 4, 1, 2031, 2100), (804, 4, 1, 2031, 2081), (1041, 5, 1, 1680, 1725), (207, 5, 1, 1635, 1680), (312, 5, 1, 1625, 1680), (534, 5, 2, 3305, 3360)]),
  ([1, 2, 9], [3, 4, 5, 6], [(622, 3, 1, 2850, 2880), (1718, 3, 1, 2850, 2909), (18, 3, 1, 2720, 2750), (2000, 3, 1, 2691, 2750), (675, 4, 1, 2100, 2151), (352, 4, 1, 2031, 2100), (343, 4, 1, 2031, 2081), (616, 5, 1, 1693, 1725), (50, 5, 1, 1647, 1680), (157, 5, 1, 1635, 1667), (992, 5, 2, 3360, 3393), (255, 5, 2, 3373, 3405), (860, 6, 1, 1400, 1421), (197, 6, 1, 1379, 1400)]),
  ([1, 2], [3, 4, 5, 6, 9], [(1090, 3, 1, 2800, 2880), (1625, 3, 1, 2830, 2909), (927, 3, 1, 2830, 2945), (784, 3, 1, 2720, 2800), (2000, 3, 1, 2691, 2770), (986, 3, 1, 2655, 2770), (317, 4, 1, 2009, 2062), (793, 5, 1, 1680, 1735), (63, 5, 1, 1625, 1680), (362, 5, 1, 1635, 1667), (340, 5, 2, 3360, 3405), (493, 5, 2, 3373, 3405), (298, 5, 2, 3315, 3347)]),
  ([1, 3, 4, 5], [2], [(2000, 2, 1, 4311, 4390)]),
  ([1, 3, 4, 6], [2, 5], [(2000, 5, 1, 1680, 1701)]),
  ([1, 3, 4, 10], [2, 5, 6], [(2000, 2, 1, 4311, 4390)]),
  ([1, 3, 4, 12], [2, 5, 6, 10], [(2000, 5, 1, 1680, 1701)]),
  ([1, 3, 4], [2, 5, 6, 10, 12], [(1708, 2, 1, 4311, 4339), (2000, 2, 1, 4311, 4433), (1278, 5, 1, 1693, 1725), (1012, 5, 1, 1693, 1740), (1959, 5, 1, 1635, 1667), (933, 5, 2, 3373, 3405), (1007, 5, 2, 3315, 3347), (476, 6, 1, 1400, 1429), (1796, 6, 1, 1400, 1436), (822, 6, 1, 1371, 1400), (1136, 6, 1, 1364, 1400), (270, 7, 1, 1178, 1200)]),
  ([1, 3], [2, 4], [(471, 2, 1, 4200, 4339), (570, 2, 1, 4251, 4390), (2000, 2, 1, 4251, 4451), (935, 4, 1, 2100, 2132), (811, 4, 1, 2068, 2100), (618, 5, 1, 1705, 1740), (378, 5, 1, 1635, 1667), (488, 5, 1, 1620, 1655), (663, 5, 2, 3385, 3420), (129, 5, 2, 3315, 3347), (220, 5, 2, 3300, 3335), (111, 7, 1, 1200, 1222)]),
  ([1, 4, 5], [2, 3], [(1017, 2, 1, 4311, 4339), (1269, 2, 1, 4311, 4390), (2000, 2, 1, 4311, 4433), (131, 3, 1, 2800, 2909), (801, 3, 1, 2800, 2934), (9, 3, 1, 2830, 2909), (536, 3, 1, 2691, 2800), (396, 3, 1, 2666, 2800)]),
  ([1, 4, 6, 10], [2, 3, 5], [(2000, 2, 1, 4311, 4390)]),
  ([1, 4, 6, 15], [2, 3, 5, 10], [(2000, 2, 1, 4311, 4390)]),
  ([1, 4, 6, 20], [2, 3, 5, 10, 15], [(2000, 2, 1, 4311, 4390)]),
  ([1, 4, 6], [2, 3, 5, 10, 15, 20], [(1210, 2, 1, 4311, 4339), (297, 3, 1, 2874, 2909), (37, 3, 1, 2874, 2934), (305, 5, 1, 1680, 1713), (138, 5, 1, 1680, 1725), (1319, 5, 1, 1693, 1725), (2000, 5, 1, 1635, 1667), (1679, 5, 2, 3373, 3405), (1843, 5, 2, 3315, 3347), (263, 7, 2, 2378, 2400), (9, 7, 3, 3578, 3600)]),
  ([1, 4, 9], [2, 3, 5, 6], [(318, 2, 1, 4311, 4390), (1273, 3, 1, 2850, 2880), (967, 3, 1, 2850, 2909), (857, 3, 1, 2720, 2750), (1413, 3, 1, 2691, 2750), (400, 5, 1, 1693, 1725), (261, 5, 1, 1647, 1680), (208, 5, 1, 1635, 1667), (171, 5, 2, 3360, 3393), (143, 5, 2, 3373, 3405), (17, 5, 2, 3327, 3360), (488, 5, 2, 3315, 3347), (520, 6, 1, 1400, 1421), (2000, 6, 1, 1379, 1400)]),
  ([1, 4], [2, 3, 5, 6, 9], [(490, 2, 1, 4311, 4339), (375, 2, 1, 4311, 4390), (1045, 3, 1, 2800, 2880), (1643, 3, 1, 2830, 2909), (689, 3, 1, 2830, 2945), (804, 3, 1, 2720, 2800), (2000, 3, 1, 2691, 2770), (963, 3, 1, 2655, 2770), (68, 5, 1, 1680, 1725), (853, 5, 1, 1693, 1725), (153, 5, 1, 1635, 1680), (510, 5, 2, 3360, 3405), (565, 5, 2, 3315, 3360)]),
  ([1, 5], [2, 3, 4], [(462, 2, 1, 4200, 4339), (731, 2, 1, 4251, 4390), (2000, 2, 1, 4251, 4451), (1832, 4, 1, 2068, 2100), (191, 7, 2, 2378, 2400)]),
  ([1, 6, 8], [2, 3, 4, 5], [(1352, 2, 1, 4274, 4339), (2000, 2, 1, 4274, 4433), (926, 5, 1, 1693, 1725), (1083, 5, 1, 1635, 1667), (105, 5, 2, 3360, 3405), (598, 5, 2, 3373, 3405), (87, 5, 2, 3327, 3360)]),
  ([1, 6, 12], [2, 3, 4, 5, 8], [(1352, 2, 1, 4274, 4339), (2000, 2, 1, 4274, 4433), (926, 5, 1, 1693, 1725), (1083, 5, 1, 1635, 1667), (105, 5, 2, 3360, 3405), (598, 5, 2, 3373, 3405), (87, 5, 2, 3327, 3360)]),
  ([1, 6], [2, 3, 4, 5, 8, 12], [(849, 2, 1, 4274, 4339), (375, 2, 1, 4274, 4390), (2000, 2, 1, 4274, 4433), (1581, 4, 1, 2100, 2151), (1611, 4, 1, 2049, 2100), (148, 5, 1, 1693, 1725), (129, 5, 1, 1635, 1667), (85, 5, 2, 3360, 3393), (127, 5, 2, 3373, 3405), (153, 5, 2, 3315, 3347)]),
  ([1, 8], [2, 3, 4, 5, 6], [(1670, 2, 1, 4256, 4288), (687, 2, 1, 4256, 4339), (2000, 2, 1, 4256, 4390), (1050, 3, 1, 2800, 2880), (743, 3, 1, 2720, 2800), (357, 3, 1, 2691, 2770), (98, 5, 1, 1680, 1713), (373, 5, 1, 1680, 1725), (281, 5, 1, 1635, 1680), (155, 5, 2, 3360, 3405), (167, 5, 2, 3327, 3360)]),
  ([1, 10], [2, 3, 4, 5, 6, 8], [(2000, 2, 1, 4245, 4288), (1510, 2, 1, 4245, 4339), (906, 2, 1, 4245, 4390), (795, 3, 1, 2800, 2880), (958, 3, 1, 2720, 2800), (10, 3, 1, 2691, 2770), (358, 4, 1, 2100, 2132), (314, 4, 1, 2068, 2100)]),
  ([1], [2, 3, 4, 5, 6, 8, 10], [(1409, 2, 1, 4200, 4288), (1258, 2, 1, 4200, 4339), (9, 2, 1, 4200, 4433), (2000, 2, 1, 4251, 4390), (492, 2, 1, 4251, 4451), (140, 3, 1, 2691, 2770), (185, 5, 1, 1635, 1667), (372, 5, 2, 3373, 3405), (328, 5, 2, 3327, 3360)]),
  ([2, 3], [1], [(562, 1, 0, 222, 316), (2000, 1, 0, 222, 431), (157, 1, 0, 222, 529), (822, 4, 1, 2119, 2169), (321, 4, 1, 2049, 2100), (654, 4, 1, 2031, 2081), (422, 5, 2, 3373, 3405), (95, 5, 2, 3385, 3420), (296, 6, 1, 1371, 1400)]),
  ([2, 4], [1, 3], [(869, 1, 0, 222, 316), (2000, 1, 0, 222, 431), (297, 1, 0, 222, 529), (616, 3, 1, 2800, 2880), (585, 3, 1, 2830, 2909), (269, 3, 1, 2720, 2800), (559, 3, 1, 2691, 2770), (920, 5, 1, 1693, 1725), (1143, 5, 1, 1635, 1667), (19, 5, 2, 3360, 3393), (362, 5, 2, 3373, 3405), (1134, 5, 2, 3315, 3347)]),
  ([2, 6], [1, 3, 4], [(465, 1, 0, 222, 316), (2000, 1, 0, 222, 431), (106, 1, 0, 222, 529), (28, 4, 1, 2100, 2151), (957, 4, 1, 2119, 2169), (430, 4, 1, 2049, 2100), (845, 4, 1, 2031, 2081), (133, 5, 2, 3385, 3420), (22, 5, 2, 3300, 3335)]),
  ([2, 9], [1, 3, 4, 6], [(409, 1, 0, 222, 316), (2000, 1, 0, 222, 431), (1161, 3, 1, 2850, 2880), (105, 3, 1, 2850, 2909), (1597, 3, 1, 2720, 2750), (306, 4, 1, 2100, 2151), (220, 4, 1, 2119, 2169), (212, 4, 1, 2049, 2100), (589, 4, 1, 2031, 2081), (242, 5, 1, 1693, 1725), (51, 6, 1, 1379, 1400)]),
  ([2, 12], [1, 3, 4, 6, 9], [(653, 1, 0, 222, 316), (2000, 1, 0, 222, 431), (1095, 3, 1, 2837, 2880), (1172, 3, 1, 2720, 2763), (33, 5, 1, 1680, 1713), (262, 5, 1, 1693, 1725), (179, 5, 2, 3373, 3405), (177, 5, 2, 3315, 3360), (284, 5, 2, 3315, 3347)]),
  ([2, 15], [1, 3, 4, 6, 9, 12], [(384, 1, 0, 222, 316), (2000, 1, 0, 222, 431), (1397, 3, 1, 2830, 2880), (1171, 3, 1, 2720, 2770), (32, 4, 1, 2100, 2132), (244, 4, 1, 2100, 2151), (34, 4, 1, 2068, 2100), (30, 4, 1, 2049, 2100), (232, 4, 1, 2031, 2100)]),
  ([2, 18], [1, 3, 4, 6, 9, 12, 15], [(661, 1, 0, 222, 316), (2000, 1, 0, 222, 431), (273, 1, 0, 222, 442), (1723, 3, 1, 2825, 2880), (1600, 3, 1, 2720, 2775), (344, 4, 1, 2100, 2151), (84, 4, 1, 2049, 2100), (228, 4, 1, 2031, 2100), (250, 5, 2, 3360, 3381), (114, 5, 2, 3360, 3393), (34, 5, 2, 3360, 3405)]),
  ([2, 21], [1, 3, 4, 6, 9, 12, 15, 18], [(1052, 1, 0, 222, 316), (32, 1, 0, 222, 378), (565, 1, 0, 231, 378), (861, 3, 1, 2822, 2851), (1473, 3, 1, 2822, 2880), (536, 3, 1, 2749, 2778), (2000, 3, 1, 2720, 2778), (605, 4, 1, 2100, 2132), (203, 4, 1, 2100, 2151), (953, 4, 1, 2049, 2100), (16, 4, 1, 2022, 2100), (769, 5, 1, 1680, 1713), (355, 5, 2, 3360, 3381), (478, 5, 2, 3360, 3393)]),
  ([2, 24], [1, 3, 4, 6, 9, 12, 15, 18, 21], [(347, 1, 0, 222, 316), (1618, 1, 0, 222, 331), (385, 1, 0, 231, 331), (1195, 3, 1, 2819, 2851), (1923, 3, 1, 2819, 2880), (1248, 3, 1, 2749, 2781), (2000, 3, 1, 2720, 2781), (48, 3, 1, 2691, 2781), (43, 4, 1, 2119, 2151), (80, 5, 1, 1680, 1713)]),
  ([2], [1, 3, 4, 6, 9, 12, 15, 18, 21, 24], [(604, 3, 1, 2800, 2851), (2000, 3, 1, 2800, 2880), (399, 3, 1, 2800, 2934), (1054, 3, 1, 2830, 2909), (482, 3, 1, 2749, 2800), (1827, 3, 1, 2720, 2800), (83, 3, 1, 2691, 2800), (833, 3, 1, 2691, 2770), (319, 4, 1, 2100, 2132), (722, 4, 1, 2100, 2151), (197, 4, 1, 2049, 2100), (561, 4, 1, 2031, 2100), (190, 5, 1, 1680, 1713), (10, 5, 1, 1680, 1725), (161, 5, 2, 3360, 3393), (174, 5, 2, 3327, 3360), (67, 5, 2, 3315, 3360)]),
  ([3], [1, 2], [(2000, 1, 0, 148, 316), (1640, 1, 0, 148, 431), (542, 2, 1, 4200, 4288), (275, 2, 1, 4200, 4339), (336, 2, 1, 4200, 4390), (298, 2, 1, 4251, 4390), (370, 5, 2, 3360, 3393), (533, 5, 2, 3373, 3405), (337, 5, 2, 3315, 3347)]),
  ([4], [1, 2, 3], [(2000, 1, 0, 111, 201), (1300, 1, 0, 111, 316), (444, 1, 0, 111, 431), (683, 3, 1, 2800, 2880), (273, 3, 1, 2749, 2800), (455, 3, 1, 2720, 2800), (27, 5, 1, 1635, 1667), (118, 5, 2, 3373, 3405), (149, 5, 2, 3315, 3347)]),
  ([], [1, 2, 3, 4], [(1809, 1, 0, 0, 316), (2000, 1, 0, 116, 431), (363, 2, 1, 4200, 4339), (205, 4, 1, 2119, 2169), (140, 4, 1, 2031, 2081), (34, 4, 1, 2009, 2081), (354, 7, 3, 3600, 3622)])
]

private lemma all_leaves_ok : checkAll allLeaves = true := by
  decide +kernel

private lemma apply_leaf (m a b c d : ℕ) (hm : 1018 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (idx : ℕ) (hidx : idx < allLeaves.length)
    (F excl : List ℕ)
    (hFeq : (allLeaves[idx]'hidx).1 = F) (hEeq : (allLeaves[idx]'hidx).2.1 = excl)
    (hF_in : ∀ f ∈ F, f ∈ ([a, b, c, d] : List ℕ))
    (hE_out : ∀ x ∈ excl, x ∉ ([a, b, c, d] : List ℕ)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      (1 / 19 : ℝ) ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  have hchk : checkLeaf (allLeaves[idx]'hidx) = true :=
    checkAll_sound allLeaves all_leaves_ok (allLeaves[idx]'hidx) (List.getElem_mem hidx)
  exact leaf_sound m a b c d hm ha hb hc hd (allLeaves[idx]'hidx) hchk (hFeq ▸ hF_in) (hEeq ▸ hE_out)

/-! ### 9. Decision-tree dispatch proving `H2` -/

theorem H2_proof :
    ∀ m a b c d : ℕ, 1018 ≤ m → 0 < a → 0 < b → 0 < c → 0 < d →
      2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c) →
      ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
        (1 / 19 : ℝ) ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  intro m a b c d hm ha hb hc hd _hsum
  by_cases h_in_1 : 1 ∈ ([a, b, c, d] : List ℕ)
  ·
    by_cases h_in_2 : 2 ∈ ([a, b, c, d] : List ℕ)
    ·
      by_cases h_in_3 : 3 ∈ ([a, b, c, d] : List ℕ)
      ·
        by_cases h_in_4 : 4 ∈ ([a, b, c, d] : List ℕ)
        ·
          exact apply_leaf m a b c d hm ha hb hc hd 0 (by decide) [1, 2, 3, 4] [] rfl rfl
            (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_2; exact h_in_3; exact h_in_4) (by intro v hv; simp at hv)
        · have h_out_4 : 4 ∉ ([a, b, c, d] : List ℕ) := h_in_4
          by_cases h_in_5 : 5 ∈ ([a, b, c, d] : List ℕ)
          ·
            exact apply_leaf m a b c d hm ha hb hc hd 1 (by decide) [1, 2, 3, 5] [4] rfl rfl
              (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_2; exact h_in_3; exact h_in_5) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl; exact h_out_4)
          · have h_out_5 : 5 ∉ ([a, b, c, d] : List ℕ) := h_in_5
            by_cases h_in_8 : 8 ∈ ([a, b, c, d] : List ℕ)
            ·
              exact apply_leaf m a b c d hm ha hb hc hd 2 (by decide) [1, 2, 3, 8] [4, 5] rfl rfl
                (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_2; exact h_in_3; exact h_in_8) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_out_4; exact h_out_5)
            · have h_out_8 : 8 ∉ ([a, b, c, d] : List ℕ) := h_in_8
              exact apply_leaf m a b c d hm ha hb hc hd 3 (by decide) [1, 2, 3] [4, 5, 8] rfl rfl
                (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_in_1; exact h_in_2; exact h_in_3) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_out_4; exact h_out_5; exact h_out_8)
      · have h_out_3 : 3 ∉ ([a, b, c, d] : List ℕ) := h_in_3
        by_cases h_in_4 : 4 ∈ ([a, b, c, d] : List ℕ)
        ·
          by_cases h_in_5 : 5 ∈ ([a, b, c, d] : List ℕ)
          ·
            exact apply_leaf m a b c d hm ha hb hc hd 4 (by decide) [1, 2, 4, 5] [3] rfl rfl
              (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_2; exact h_in_4; exact h_in_5) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl; exact h_out_3)
          · have h_out_5 : 5 ∉ ([a, b, c, d] : List ℕ) := h_in_5
            by_cases h_in_6 : 6 ∈ ([a, b, c, d] : List ℕ)
            ·
              exact apply_leaf m a b c d hm ha hb hc hd 5 (by decide) [1, 2, 4, 6] [3, 5] rfl rfl
                (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_2; exact h_in_4; exact h_in_6) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_out_3; exact h_out_5)
            · have h_out_6 : 6 ∉ ([a, b, c, d] : List ℕ) := h_in_6
              exact apply_leaf m a b c d hm ha hb hc hd 6 (by decide) [1, 2, 4] [3, 5, 6] rfl rfl
                (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_in_1; exact h_in_2; exact h_in_4) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_out_3; exact h_out_5; exact h_out_6)
        · have h_out_4 : 4 ∉ ([a, b, c, d] : List ℕ) := h_in_4
          by_cases h_in_5 : 5 ∈ ([a, b, c, d] : List ℕ)
          ·
            exact apply_leaf m a b c d hm ha hb hc hd 7 (by decide) [1, 2, 5] [3, 4] rfl rfl
              (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_in_1; exact h_in_2; exact h_in_5) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_out_3; exact h_out_4)
          · have h_out_5 : 5 ∉ ([a, b, c, d] : List ℕ) := h_in_5
            by_cases h_in_6 : 6 ∈ ([a, b, c, d] : List ℕ)
            ·
              by_cases h_in_8 : 8 ∈ ([a, b, c, d] : List ℕ)
              ·
                exact apply_leaf m a b c d hm ha hb hc hd 8 (by decide) [1, 2, 6, 8] [3, 4, 5] rfl rfl
                  (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_2; exact h_in_6; exact h_in_8) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_out_3; exact h_out_4; exact h_out_5)
              · have h_out_8 : 8 ∉ ([a, b, c, d] : List ℕ) := h_in_8
                exact apply_leaf m a b c d hm ha hb hc hd 9 (by decide) [1, 2, 6] [3, 4, 5, 8] rfl rfl
                  (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_in_1; exact h_in_2; exact h_in_6) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_out_3; exact h_out_4; exact h_out_5; exact h_out_8)
            · have h_out_6 : 6 ∉ ([a, b, c, d] : List ℕ) := h_in_6
              by_cases h_in_9 : 9 ∈ ([a, b, c, d] : List ℕ)
              ·
                exact apply_leaf m a b c d hm ha hb hc hd 10 (by decide) [1, 2, 9] [3, 4, 5, 6] rfl rfl
                  (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_in_1; exact h_in_2; exact h_in_9) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_out_3; exact h_out_4; exact h_out_5; exact h_out_6)
              · have h_out_9 : 9 ∉ ([a, b, c, d] : List ℕ) := h_in_9
                exact apply_leaf m a b c d hm ha hb hc hd 11 (by decide) [1, 2] [3, 4, 5, 6, 9] rfl rfl
                  (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_1; exact h_in_2) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl; exact h_out_3; exact h_out_4; exact h_out_5; exact h_out_6; exact h_out_9)
    · have h_out_2 : 2 ∉ ([a, b, c, d] : List ℕ) := h_in_2
      by_cases h_in_3 : 3 ∈ ([a, b, c, d] : List ℕ)
      ·
        by_cases h_in_4 : 4 ∈ ([a, b, c, d] : List ℕ)
        ·
          by_cases h_in_5 : 5 ∈ ([a, b, c, d] : List ℕ)
          ·
            exact apply_leaf m a b c d hm ha hb hc hd 12 (by decide) [1, 3, 4, 5] [2] rfl rfl
              (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_3; exact h_in_4; exact h_in_5) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl; exact h_out_2)
          · have h_out_5 : 5 ∉ ([a, b, c, d] : List ℕ) := h_in_5
            by_cases h_in_6 : 6 ∈ ([a, b, c, d] : List ℕ)
            ·
              exact apply_leaf m a b c d hm ha hb hc hd 13 (by decide) [1, 3, 4, 6] [2, 5] rfl rfl
                (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_3; exact h_in_4; exact h_in_6) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_out_2; exact h_out_5)
            · have h_out_6 : 6 ∉ ([a, b, c, d] : List ℕ) := h_in_6
              by_cases h_in_10 : 10 ∈ ([a, b, c, d] : List ℕ)
              ·
                exact apply_leaf m a b c d hm ha hb hc hd 14 (by decide) [1, 3, 4, 10] [2, 5, 6] rfl rfl
                  (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_3; exact h_in_4; exact h_in_10) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_out_2; exact h_out_5; exact h_out_6)
              · have h_out_10 : 10 ∉ ([a, b, c, d] : List ℕ) := h_in_10
                by_cases h_in_12 : 12 ∈ ([a, b, c, d] : List ℕ)
                ·
                  exact apply_leaf m a b c d hm ha hb hc hd 15 (by decide) [1, 3, 4, 12] [2, 5, 6, 10] rfl rfl
                    (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_3; exact h_in_4; exact h_in_12) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_5; exact h_out_6; exact h_out_10)
                · have h_out_12 : 12 ∉ ([a, b, c, d] : List ℕ) := h_in_12
                  exact apply_leaf m a b c d hm ha hb hc hd 16 (by decide) [1, 3, 4] [2, 5, 6, 10, 12] rfl rfl
                    (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_in_1; exact h_in_3; exact h_in_4) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_5; exact h_out_6; exact h_out_10; exact h_out_12)
        · have h_out_4 : 4 ∉ ([a, b, c, d] : List ℕ) := h_in_4
          exact apply_leaf m a b c d hm ha hb hc hd 17 (by decide) [1, 3] [2, 4] rfl rfl
            (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_1; exact h_in_3) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_out_2; exact h_out_4)
      · have h_out_3 : 3 ∉ ([a, b, c, d] : List ℕ) := h_in_3
        by_cases h_in_4 : 4 ∈ ([a, b, c, d] : List ℕ)
        ·
          by_cases h_in_5 : 5 ∈ ([a, b, c, d] : List ℕ)
          ·
            exact apply_leaf m a b c d hm ha hb hc hd 18 (by decide) [1, 4, 5] [2, 3] rfl rfl
              (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_in_1; exact h_in_4; exact h_in_5) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_out_2; exact h_out_3)
          · have h_out_5 : 5 ∉ ([a, b, c, d] : List ℕ) := h_in_5
            by_cases h_in_6 : 6 ∈ ([a, b, c, d] : List ℕ)
            ·
              by_cases h_in_10 : 10 ∈ ([a, b, c, d] : List ℕ)
              ·
                exact apply_leaf m a b c d hm ha hb hc hd 19 (by decide) [1, 4, 6, 10] [2, 3, 5] rfl rfl
                  (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_4; exact h_in_6; exact h_in_10) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_5)
              · have h_out_10 : 10 ∉ ([a, b, c, d] : List ℕ) := h_in_10
                by_cases h_in_15 : 15 ∈ ([a, b, c, d] : List ℕ)
                ·
                  exact apply_leaf m a b c d hm ha hb hc hd 20 (by decide) [1, 4, 6, 15] [2, 3, 5, 10] rfl rfl
                    (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_4; exact h_in_6; exact h_in_15) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_5; exact h_out_10)
                · have h_out_15 : 15 ∉ ([a, b, c, d] : List ℕ) := h_in_15
                  by_cases h_in_20 : 20 ∈ ([a, b, c, d] : List ℕ)
                  ·
                    exact apply_leaf m a b c d hm ha hb hc hd 21 (by decide) [1, 4, 6, 20] [2, 3, 5, 10, 15] rfl rfl
                      (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_in_1; exact h_in_4; exact h_in_6; exact h_in_20) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_5; exact h_out_10; exact h_out_15)
                  · have h_out_20 : 20 ∉ ([a, b, c, d] : List ℕ) := h_in_20
                    exact apply_leaf m a b c d hm ha hb hc hd 22 (by decide) [1, 4, 6] [2, 3, 5, 10, 15, 20] rfl rfl
                      (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_in_1; exact h_in_4; exact h_in_6) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_5; exact h_out_10; exact h_out_15; exact h_out_20)
            · have h_out_6 : 6 ∉ ([a, b, c, d] : List ℕ) := h_in_6
              by_cases h_in_9 : 9 ∈ ([a, b, c, d] : List ℕ)
              ·
                exact apply_leaf m a b c d hm ha hb hc hd 23 (by decide) [1, 4, 9] [2, 3, 5, 6] rfl rfl
                  (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_in_1; exact h_in_4; exact h_in_9) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_5; exact h_out_6)
              · have h_out_9 : 9 ∉ ([a, b, c, d] : List ℕ) := h_in_9
                exact apply_leaf m a b c d hm ha hb hc hd 24 (by decide) [1, 4] [2, 3, 5, 6, 9] rfl rfl
                  (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_1; exact h_in_4) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_5; exact h_out_6; exact h_out_9)
        · have h_out_4 : 4 ∉ ([a, b, c, d] : List ℕ) := h_in_4
          by_cases h_in_5 : 5 ∈ ([a, b, c, d] : List ℕ)
          ·
            exact apply_leaf m a b c d hm ha hb hc hd 25 (by decide) [1, 5] [2, 3, 4] rfl rfl
              (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_1; exact h_in_5) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_4)
          · have h_out_5 : 5 ∉ ([a, b, c, d] : List ℕ) := h_in_5
            by_cases h_in_6 : 6 ∈ ([a, b, c, d] : List ℕ)
            ·
              by_cases h_in_8 : 8 ∈ ([a, b, c, d] : List ℕ)
              ·
                exact apply_leaf m a b c d hm ha hb hc hd 26 (by decide) [1, 6, 8] [2, 3, 4, 5] rfl rfl
                  (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_in_1; exact h_in_6; exact h_in_8) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_4; exact h_out_5)
              · have h_out_8 : 8 ∉ ([a, b, c, d] : List ℕ) := h_in_8
                by_cases h_in_12 : 12 ∈ ([a, b, c, d] : List ℕ)
                ·
                  exact apply_leaf m a b c d hm ha hb hc hd 27 (by decide) [1, 6, 12] [2, 3, 4, 5, 8] rfl rfl
                    (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_in_1; exact h_in_6; exact h_in_12) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_4; exact h_out_5; exact h_out_8)
                · have h_out_12 : 12 ∉ ([a, b, c, d] : List ℕ) := h_in_12
                  exact apply_leaf m a b c d hm ha hb hc hd 28 (by decide) [1, 6] [2, 3, 4, 5, 8, 12] rfl rfl
                    (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_1; exact h_in_6) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_4; exact h_out_5; exact h_out_8; exact h_out_12)
            · have h_out_6 : 6 ∉ ([a, b, c, d] : List ℕ) := h_in_6
              by_cases h_in_8 : 8 ∈ ([a, b, c, d] : List ℕ)
              ·
                exact apply_leaf m a b c d hm ha hb hc hd 29 (by decide) [1, 8] [2, 3, 4, 5, 6] rfl rfl
                  (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_1; exact h_in_8) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_4; exact h_out_5; exact h_out_6)
              · have h_out_8 : 8 ∉ ([a, b, c, d] : List ℕ) := h_in_8
                by_cases h_in_10 : 10 ∈ ([a, b, c, d] : List ℕ)
                ·
                  exact apply_leaf m a b c d hm ha hb hc hd 30 (by decide) [1, 10] [2, 3, 4, 5, 6, 8] rfl rfl
                    (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_1; exact h_in_10) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_4; exact h_out_5; exact h_out_6; exact h_out_8)
                · have h_out_10 : 10 ∉ ([a, b, c, d] : List ℕ) := h_in_10
                  exact apply_leaf m a b c d hm ha hb hc hd 31 (by decide) [1] [2, 3, 4, 5, 6, 8, 10] rfl rfl
                    (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl; exact h_in_1) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact h_out_2; exact h_out_3; exact h_out_4; exact h_out_5; exact h_out_6; exact h_out_8; exact h_out_10)
  · have h_out_1 : 1 ∉ ([a, b, c, d] : List ℕ) := h_in_1
    by_cases h_in_2 : 2 ∈ ([a, b, c, d] : List ℕ)
    ·
      by_cases h_in_3 : 3 ∈ ([a, b, c, d] : List ℕ)
      ·
        exact apply_leaf m a b c d hm ha hb hc hd 32 (by decide) [2, 3] [1] rfl rfl
          (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_2; exact h_in_3) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl; exact h_out_1)
      · have h_out_3 : 3 ∉ ([a, b, c, d] : List ℕ) := h_in_3
        by_cases h_in_4 : 4 ∈ ([a, b, c, d] : List ℕ)
        ·
          exact apply_leaf m a b c d hm ha hb hc hd 33 (by decide) [2, 4] [1, 3] rfl rfl
            (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_2; exact h_in_4) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_out_1; exact h_out_3)
        · have h_out_4 : 4 ∉ ([a, b, c, d] : List ℕ) := h_in_4
          by_cases h_in_6 : 6 ∈ ([a, b, c, d] : List ℕ)
          ·
            exact apply_leaf m a b c d hm ha hb hc hd 34 (by decide) [2, 6] [1, 3, 4] rfl rfl
              (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_2; exact h_in_6) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_out_1; exact h_out_3; exact h_out_4)
          · have h_out_6 : 6 ∉ ([a, b, c, d] : List ℕ) := h_in_6
            by_cases h_in_9 : 9 ∈ ([a, b, c, d] : List ℕ)
            ·
              exact apply_leaf m a b c d hm ha hb hc hd 35 (by decide) [2, 9] [1, 3, 4, 6] rfl rfl
                (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_2; exact h_in_9) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_out_1; exact h_out_3; exact h_out_4; exact h_out_6)
            · have h_out_9 : 9 ∉ ([a, b, c, d] : List ℕ) := h_in_9
              by_cases h_in_12 : 12 ∈ ([a, b, c, d] : List ℕ)
              ·
                exact apply_leaf m a b c d hm ha hb hc hd 36 (by decide) [2, 12] [1, 3, 4, 6, 9] rfl rfl
                  (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_2; exact h_in_12) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl; exact h_out_1; exact h_out_3; exact h_out_4; exact h_out_6; exact h_out_9)
              · have h_out_12 : 12 ∉ ([a, b, c, d] : List ℕ) := h_in_12
                by_cases h_in_15 : 15 ∈ ([a, b, c, d] : List ℕ)
                ·
                  exact apply_leaf m a b c d hm ha hb hc hd 37 (by decide) [2, 15] [1, 3, 4, 6, 9, 12] rfl rfl
                    (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_2; exact h_in_15) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl; exact h_out_1; exact h_out_3; exact h_out_4; exact h_out_6; exact h_out_9; exact h_out_12)
                · have h_out_15 : 15 ∉ ([a, b, c, d] : List ℕ) := h_in_15
                  by_cases h_in_18 : 18 ∈ ([a, b, c, d] : List ℕ)
                  ·
                    exact apply_leaf m a b c d hm ha hb hc hd 38 (by decide) [2, 18] [1, 3, 4, 6, 9, 12, 15] rfl rfl
                      (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_2; exact h_in_18) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact h_out_1; exact h_out_3; exact h_out_4; exact h_out_6; exact h_out_9; exact h_out_12; exact h_out_15)
                  · have h_out_18 : 18 ∉ ([a, b, c, d] : List ℕ) := h_in_18
                    by_cases h_in_21 : 21 ∈ ([a, b, c, d] : List ℕ)
                    ·
                      exact apply_leaf m a b c d hm ha hb hc hd 39 (by decide) [2, 21] [1, 3, 4, 6, 9, 12, 15, 18] rfl rfl
                        (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_2; exact h_in_21) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact h_out_1; exact h_out_3; exact h_out_4; exact h_out_6; exact h_out_9; exact h_out_12; exact h_out_15; exact h_out_18)
                    · have h_out_21 : 21 ∉ ([a, b, c, d] : List ℕ) := h_in_21
                      by_cases h_in_24 : 24 ∈ ([a, b, c, d] : List ℕ)
                      ·
                        exact apply_leaf m a b c d hm ha hb hc hd 40 (by decide) [2, 24] [1, 3, 4, 6, 9, 12, 15, 18, 21] rfl rfl
                          (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_in_2; exact h_in_24) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact h_out_1; exact h_out_3; exact h_out_4; exact h_out_6; exact h_out_9; exact h_out_12; exact h_out_15; exact h_out_18; exact h_out_21)
                      · have h_out_24 : 24 ∉ ([a, b, c, d] : List ℕ) := h_in_24
                        exact apply_leaf m a b c d hm ha hb hc hd 41 (by decide) [2] [1, 3, 4, 6, 9, 12, 15, 18, 21, 24] rfl rfl
                          (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl; exact h_in_2) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact h_out_1; exact h_out_3; exact h_out_4; exact h_out_6; exact h_out_9; exact h_out_12; exact h_out_15; exact h_out_18; exact h_out_21; exact h_out_24)
    · have h_out_2 : 2 ∉ ([a, b, c, d] : List ℕ) := h_in_2
      by_cases h_in_3 : 3 ∈ ([a, b, c, d] : List ℕ)
      ·
        exact apply_leaf m a b c d hm ha hb hc hd 42 (by decide) [3] [1, 2] rfl rfl
          (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl; exact h_in_3) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exact h_out_1; exact h_out_2)
      · have h_out_3 : 3 ∉ ([a, b, c, d] : List ℕ) := h_in_3
        by_cases h_in_4 : 4 ∈ ([a, b, c, d] : List ℕ)
        ·
          exact apply_leaf m a b c d hm ha hb hc hd 43 (by decide) [4] [1, 2, 3] rfl rfl
            (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl; exact h_in_4) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exact h_out_1; exact h_out_2; exact h_out_3)
        · have h_out_4 : 4 ∉ ([a, b, c, d] : List ℕ) := h_in_4
          exact apply_leaf m a b c d hm ha hb hc hd 44 (by decide) [] [1, 2, 3, 4] rfl rfl
            (by intro v hv; simp at hv) (by rintro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exact h_out_1; exact h_out_2; exact h_out_3; exact h_out_4)


end LRC_H4_R2_H2_R1_H2

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1.H2 :=
  LRC_H4_R2_H2_R1_H2.H2_proof
