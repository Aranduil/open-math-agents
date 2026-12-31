import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1
-- Finite base-scale check at generation 126 using a strict-evaluated 520-stride Nat bitboard.
-- Credit: bitboard simulation structure adapted from @PythonProgrammer77 / @nnkostov (Apache-2.0).
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391173

open Finset

namespace KnightWindow126

private abbrev Cell := ℤ × ℤ

private def force {α : Type _} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

private lemma force_eq {α : Type _} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

private def uniqueEight (a b c d e f g h : ℕ) : ℕ :=
  force (a ||| b) fun ab =>
  force (c ||| d) fun cd =>
  force (e ||| f) fun ef =>
  force (g ||| h) fun gh =>
  force (ab ||| cd) fun abcd =>
  force (ef ||| gh) fun efgh =>
  force (abcd ||| efgh) fun any1 =>
  force ((a &&& b) ||| (c &&& d) ||| (e &&& f) ||| (g &&& h) |||
         (ab &&& cd) ||| (ef &&& gh) ||| (abcd &&& efgh)) fun any2 =>
  any1 ^^^ any2

private lemma uniqueEight_testBit (a b c d e f g h i : ℕ) :
    (uniqueEight a b c d e f g h).testBit i = true ↔
      (a.testBit i).toNat + (b.testBit i).toNat + (c.testBit i).toNat + (d.testBit i).toNat +
      (e.testBit i).toNat + (f.testBit i).toNat + (g.testBit i).toNat + (h.testBit i).toNat = 1 := by
  have hh : ∀ a b c d e f g h : Bool,
      (((((a || b) || (c || d)) || ((e || f) || (g || h))) ^^
        ((((((a && b) || (c && d)) || (e && f)) || (g && h)) ||
          ((a || b) && (c || d))) || ((e || f) && (g || h)) ||
          (((a || b) || (c || d)) && ((e || f) || (g || h))))) = true) ↔
      a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat = 1 := by
    decide +kernel
  simp only [uniqueEight, force_eq, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  exact hh _ _ _ _ _ _ _ _

-- Stride 520, origin at (260, 260) -> bit 135460 = 260 + 520 * 260.
private def pos (x y : ℤ) : ℕ := (x + 520 * y + 135460).toNat

private def step (a : ℕ) : ℕ :=
  force (a <<< 1041) fun b0 =>
  force (a <<< 522) fun b1 =>
  force (a <<< 1039) fun b2 =>
  force (a <<< 518) fun b3 =>
  force (a >>> 1041) fun b4 =>
  force (a >>> 522) fun b5 =>
  force (a >>> 1039) fun b6 =>
  force (a >>> 518) fun b7 =>
  a ||| uniqueEight b0 b1 b2 b3 b4 b5 b6 b7

private def gridAux : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => force (step acc) fun next => gridAux n next

private def grid (n : ℕ) : ℕ := gridAux n (1 <<< 135460)

private lemma gridAux_succ (n acc : ℕ) : gridAux (n + 1) acc = step (gridAux n acc) := by
  induction n generalizing acc with
  | zero =>
    dsimp only [gridAux]
    rw [force_eq]
  | succ n ih =>
    change force (step acc) (fun next => gridAux (n + 1) next) =
      step (force (step acc) (fun next => gridAux n next))
    rw [force_eq, force_eq]
    exact ih (step acc)

private lemma grid_succ (n : ℕ) : grid (n + 1) = step (grid n) := gridAux_succ n _

private def rowMask (k : ℕ) : ℕ := (1 <<< k) - 1

private lemma rowMask_testBit (k i : ℕ) (h : i < k) : (rowMask k).testBit i = true := by
  unfold rowMask
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true h]

private def checkRows126 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, y, shiftedCh =>
    force (shiftedCh &&& rowMask 260) fun row =>
    let ok := (List.range 202).all fun i =>
      let x := i + 1
      if y < x ∧ x ≤ 2 * y + 9 ∧ 4 * x ≤ 2 * y + 404 ∧ x + y < 346 then
        !(row.testBit x)
      else true
    if ok then
      force (shiftedCh >>> 520) fun nextCh =>
      checkRows126 rem (y + 1) nextCh
    else false

private def check126 : Bool :=
  force (grid 125) fun g125 =>
  force (step g125 ^^^ g125) fun ch =>
  force (ch >>> (135460 + 520)) fun startCh =>
  checkRows126 173 1 startCh

set_option maxRecDepth 8192 in
private theorem checked126 : check126 = true := by decide +kernel

private lemma checkRows126_sound : ∀ (rem y0 ch : ℕ),
    checkRows126 rem y0 ch = true →
    ∀ (y x : ℕ), y0 ≤ y → y < y0 + rem →
      1 ≤ x → x ≤ 202 → y < x → x ≤ 2 * y + 9 → 4 * x ≤ 2 * y + 404 → x + y < 346 →
      ch.testBit (x + 520 * (y - y0)) = false := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _; omega
  | succ rem ih =>
    intro y0 ch hok y x hy0 hylt hx1 hx2 hyx hx2y h4x hsum
    unfold checkRows126 at hok
    simp only [force_eq] at hok
    split_ifs at hok with hrow
    · by_cases hy : y = y0
      · subst hy
        have hi := List.all_eq_true.mp hrow (x - 1) (List.mem_range.mpr (by omega))
        have hx_eq : x - 1 + 1 = x := by omega
        rw [hx_eq, if_pos (And.intro hyx (And.intro hx2y (And.intro h4x hsum))), Bool.not_eq_true'] at hi
        rw [Nat.testBit_and, rowMask_testBit 260 x (by omega), Bool.and_true] at hi
        simpa using hi
      · have hrec := ih (y0 + 1) (ch >>> 520) hok y x (by omega) (by omega) hx1 hx2 hyx hx2y h4x hsum
        rw [Nat.testBit_shiftRight] at hrec
        have hidx : 520 + (x + 520 * (y - (y0 + 1))) = x + 520 * (y - y0) := by omega
        rwa [hidx] at hrec

private def alive (A : ℕ → Finset Cell) (n : ℕ) (p : Cell) : Bool := decide (p ∈ A n)

private lemma birth_iff (n : ℕ) (p : Cell) :
    p ∈ OMA.S_oeis_a322051.gen (n + 1) ↔
      p ∈ OMA.S_oeis_a322051.gen n ∨
      ((OMA.S_oeis_a322051.nbrs p).filter (· ∈ OMA.S_oeis_a322051.gen n)).card = 1 := by
  rw [OMA.R_oeis_a322051_R1_H1_R1.mem_gen_succ]
  constructor
  · exact fun h => h.imp_right fun k => k.2.2
  · rintro (ho | hc)
    · exact Or.inl ho
    by_cases ho : p ∈ OMA.S_oeis_a322051.gen n
    · exact Or.inl ho
    refine Or.inr ⟨?_, ho, hc⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    have hx : a ∈ (OMA.S_oeis_a322051.nbrs p).filter (· ∈ OMA.S_oeis_a322051.gen n) := by
      rw [ha]; simp
    obtain ⟨hp, hg⟩ := Finset.mem_filter.mp hx
    exact ⟨a, hg, OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.reverse_nbr hp⟩

private lemma nbCount (A : ℕ → Finset Cell) (n : ℕ) (x y : ℤ) :
    ((OMA.S_oeis_a322051.nbrs (x, y)).filter (· ∈ A n)).card =
      (alive A n (x - 1, y - 2)).toNat +
      (alive A n (x - 2, y - 1)).toNat +
      (alive A n (x + 1, y - 2)).toNat +
      (alive A n (x + 2, y - 1)).toNat +
      (alive A n (x + 1, y + 2)).toNat +
      (alive A n (x + 2, y + 1)).toNat +
      (alive A n (x - 1, y + 2)).toNat +
      (alive A n (x - 2, y + 1)).toNat := by
  rw [Finset.card_filter, OMA.S_oeis_a322051.nbrs,
      Finset.sum_image (by intro a _ b _ h; exact add_left_cancel h)]
  unfold OMA.S_oeis_a322051.knight
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have ha (p : Cell) : (alive A n p).toNat = if p ∈ A n then 1 else 0 := by
    by_cases h : p ∈ A n <;> simp [alive, h]
  simp only [ha, Prod.mk_add_mk, sub_eq_add_neg]
  ring

private lemma extent (A : ℕ → Finset Cell) (h0 : A 0 = {(0, 0)})
    (hstep : ∀ n p, p ∈ A (n + 1) ↔
      p ∈ A n ∨ ((OMA.S_oeis_a322051.nbrs p).filter (· ∈ A n)).card = 1)
    (n : ℕ) {p : Cell} (hp : p ∈ A n) :
    -2 * (n : ℤ) ≤ p.1 ∧ p.1 ≤ 2 * (n : ℤ) ∧ -2 * (n : ℤ) ≤ p.2 ∧ p.2 ≤ 2 * (n : ℤ) := by
  induction n generalizing p with
  | zero =>
    rw [h0, Finset.mem_singleton] at hp
    subst hp; decide
  | succ n ih =>
    rw [hstep] at hp
    rcases hp with hp | hcard
    · have := ih hp; omega
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((OMA.S_oeis_a322051.nbrs p).filter (· ∈ A n)).card)
      obtain ⟨hn, hmem⟩ := Finset.mem_filter.mp ha
      have := ih hmem
      rw [OMA.R_oeis_a322051_R1_H1_R1.mem_nbrs'] at hn
      rcases hn with h | h | h | h | h | h | h | h <;> omega

private lemma shift_hit (A : ℕ → Finset Cell) (h0 : A 0 = {(0, 0)})
    (hstep : ∀ n p, p ∈ A (n + 1) ↔
      p ∈ A n ∨ ((OMA.S_oeis_a322051.nbrs p).filter (· ∈ A n)).card = 1)
    {g : ℕ} {n : ℕ} (hn : n ≤ 127)
    (hsupp : ∀ i, g.testBit i = true →
      ∃ x y : ℤ, -2 * (n : ℤ) ≤ x ∧ x ≤ 2 * (n : ℤ) ∧ -2 * (n : ℤ) ≤ y ∧ y ≤ 2 * (n : ℤ) ∧
        i = pos x y)
    (hread : ∀ x y : ℤ, -258 ≤ x → x ≤ 258 → -258 ≤ y → y ≤ 258 →
      g.testBit (pos x y) = alive A n (x, y))
    (x y : ℤ) (hx : -258 ≤ x ∧ x ≤ 258) (hy : -258 ≤ y ∧ y ≤ 258) :
    ((g <<< 1041).testBit (pos x y) = alive A n (x - 1, y - 2)) ∧
    ((g <<< 522).testBit (pos x y) = alive A n (x - 2, y - 1)) ∧
    ((g <<< 1039).testBit (pos x y) = alive A n (x + 1, y - 2)) ∧
    ((g <<< 518).testBit (pos x y) = alive A n (x + 2, y - 1)) ∧
    ((g >>> 1041).testBit (pos x y) = alive A n (x + 1, y + 2)) ∧
    ((g >>> 522).testBit (pos x y) = alive A n (x + 2, y + 1)) ∧
    ((g >>> 1039).testBit (pos x y) = alive A n (x - 1, y + 2)) ∧
    ((g >>> 518).testBit (pos x y) = alive A n (x - 2, y + 1)) := by
  have checkL : ∀ (k : ℕ) (dx dy : ℤ), (k : ℤ) = dx + 520 * dy → -2 ≤ dx → dx ≤ 2 → 1 ≤ dy → dy ≤ 2 →
      (g <<< k).testBit (pos x y) = alive A n (x - dx, y - dy) := by
    intro k dx dy hk hdx1 hdx2 hdy1 hdy2
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hin : -258 ≤ x - dx ∧ x - dx ≤ 258 ∧ -258 ≤ y - dy ∧ y - dy ≤ 258
    · have hge : k ≤ pos x y := by unfold pos; omega
      have hidx : pos x y - k = pos (x - dx) (y - dy) := by unfold pos; omega
      rw [hidx, hread (x - dx) (y - dy) hin.1 hin.2.1 hin.2.2.1 hin.2.2.2]
      exact ⟨fun h => h.2, fun h => ⟨hge, h⟩⟩
    · refine iff_of_false ?_ ?_
      · rintro ⟨hge, hbit⟩
        obtain ⟨x0, y0, hx01, hx02, hy01, hy02, heq⟩ := hsupp _ hbit
        unfold pos at heq hge
        omega
      · intro hal
        have hmem : (x - dx, y - dy) ∈ A n := by
          unfold alive at hal; exact of_decide_eq_true hal
        have he := extent A h0 hstep n hmem
        dsimp only at he; omega
  have checkR : ∀ (k : ℕ) (dx dy : ℤ), (k : ℤ) = dx + 520 * dy → -2 ≤ dx → dx ≤ 2 → 1 ≤ dy → dy ≤ 2 →
      (g >>> k).testBit (pos x y) = alive A n (x + dx, y + dy) := by
    intro k dx dy hk hdx1 hdx2 hdy1 hdy2
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_shiftRight]
    by_cases hin : -258 ≤ x + dx ∧ x + dx ≤ 258 ∧ -258 ≤ y + dy ∧ y + dy ≤ 258
    · have hidx : k + pos x y = pos (x + dx) (y + dy) := by unfold pos; omega
      rw [hidx, hread (x + dx) (y + dy) hin.1 hin.2.1 hin.2.2.1 hin.2.2.2]
    · refine iff_of_false ?_ ?_
      · intro hbit
        obtain ⟨x0, y0, hx01, hx02, hy01, hy02, heq⟩ := hsupp _ hbit
        unfold pos at heq
        omega
      · intro hal
        have hmem : (x + dx, y + dy) ∈ A n := by
          unfold alive at hal; exact of_decide_eq_true hal
        have he := extent A h0 hstep n hmem
        dsimp only at he; omega
  refine ⟨checkL 1041 1 2 (by norm_num) (by omega) (by omega) (by omega) (by omega),
          checkL 522 2 1 (by norm_num) (by omega) (by omega) (by omega) (by omega),
          by simpa only [sub_neg_eq_add] using checkL 1039 (-1) 2 (by norm_num) (by omega) (by omega) (by omega) (by omega),
          by simpa only [sub_neg_eq_add] using checkL 518 (-2) 1 (by norm_num) (by omega) (by omega) (by omega) (by omega),
          checkR 1041 1 2 (by norm_num) (by omega) (by omega) (by omega) (by omega),
          checkR 522 2 1 (by norm_num) (by omega) (by omega) (by omega) (by omega),
          by simpa only [← sub_eq_add_neg] using checkR 1039 (-1) 2 (by norm_num) (by omega) (by omega) (by omega) (by omega),
          by simpa only [← sub_eq_add_neg] using checkR 518 (-2) 1 (by norm_num) (by omega) (by omega) (by omega) (by omega)⟩

private lemma simulate (A : ℕ → Finset Cell) (h0 : A 0 = {(0, 0)})
    (hstep : ∀ n p, p ∈ A (n + 1) ↔
      p ∈ A n ∨ ((OMA.S_oeis_a322051.nbrs p).filter (· ∈ A n)).card = 1)
    (n : ℕ) (hn : n ≤ 126) :
    (∀ i, (grid n).testBit i = true →
      ∃ x y : ℤ, -2 * (n : ℤ) ≤ x ∧ x ≤ 2 * (n : ℤ) ∧ -2 * (n : ℤ) ≤ y ∧ y ≤ 2 * (n : ℤ) ∧
        i = pos x y) ∧
    (∀ x y : ℤ, -258 ≤ x → x ≤ 258 → -258 ≤ y → y ≤ 258 →
      (grid n).testBit (pos x y) = alive A n (x, y)) := by
  induction n with
  | zero =>
    constructor
    · intro i hi
      simp only [grid, gridAux, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
      exact ⟨0, 0, by omega, by omega, by omega, by omega, by unfold pos; omega⟩
    · intro x y hx1 hx2 hy1 hy2
      apply Bool.eq_iff_iff.mpr
      simp only [grid, gridAux, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero, alive, h0, Finset.mem_singleton, Prod.mk.injEq, pos]
      omega
  | succ n ih =>
    obtain ⟨hsupp, hread⟩ := ih (by omega)
    constructor
    · intro i hi
      rw [grid_succ] at hi
      simp only [step, force_eq, Nat.testBit_or, Bool.or_eq_true] at hi
      rcases hi with hold | hnew
      · obtain ⟨x, y, hx1, hx2, hy1, hy2, rfl⟩ := hsupp i hold
        exact ⟨x, y, by omega, by omega, by omega, by omega, rfl⟩
      · rw [uniqueEight_testBit] at hnew
        have hex : (grid n <<< 1041).testBit i = true ∨ (grid n <<< 522).testBit i = true ∨
            (grid n <<< 1039).testBit i = true ∨ (grid n <<< 518).testBit i = true ∨
            (grid n >>> 1041).testBit i = true ∨ (grid n >>> 522).testBit i = true ∨
            (grid n >>> 1039).testBit i = true ∨ (grid n >>> 518).testBit i = true := by
          by_contra! h
          simp [h] at hnew
        rcases hex with h | h | h | h | h | h | h | h
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨x, y, hx1, hx2, hy1, hy2, heq⟩ := hsupp _ h.2
          exact ⟨x + 1, y + 2, by omega, by omega, by omega, by omega, by unfold pos at heq ⊢; omega⟩
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨x, y, hx1, hx2, hy1, hy2, heq⟩ := hsupp _ h.2
          exact ⟨x + 2, y + 1, by omega, by omega, by omega, by omega, by unfold pos at heq ⊢; omega⟩
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨x, y, hx1, hx2, hy1, hy2, heq⟩ := hsupp _ h.2
          exact ⟨x - 1, y + 2, by omega, by omega, by omega, by omega, by unfold pos at heq ⊢; omega⟩
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨x, y, hx1, hx2, hy1, hy2, heq⟩ := hsupp _ h.2
          exact ⟨x - 2, y + 1, by omega, by omega, by omega, by omega, by unfold pos at heq ⊢; omega⟩
        · rw [Nat.testBit_shiftRight] at h
          obtain ⟨x, y, hx1, hx2, hy1, hy2, heq⟩ := hsupp _ h
          exact ⟨x - 1, y - 2, by omega, by omega, by omega, by omega, by unfold pos at heq ⊢; omega⟩
        · rw [Nat.testBit_shiftRight] at h
          obtain ⟨x, y, hx1, hx2, hy1, hy2, heq⟩ := hsupp _ h
          exact ⟨x - 2, y - 1, by omega, by omega, by omega, by omega, by unfold pos at heq ⊢; omega⟩
        · rw [Nat.testBit_shiftRight] at h
          obtain ⟨x, y, hx1, hx2, hy1, hy2, heq⟩ := hsupp _ h
          exact ⟨x + 1, y - 2, by omega, by omega, by omega, by omega, by unfold pos at heq ⊢; omega⟩
        · rw [Nat.testBit_shiftRight] at h
          obtain ⟨x, y, hx1, hx2, hy1, hy2, heq⟩ := hsupp _ h
          exact ⟨x + 2, y - 1, by omega, by omega, by omega, by omega, by unfold pos at heq ⊢; omega⟩
    · intro x y hx1 hx2 hy1 hy2
      apply Bool.eq_iff_iff.mpr
      rw [grid_succ]
      simp only [step, force_eq, Nat.testBit_or, Bool.or_eq_true, uniqueEight_testBit]
      obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ :=
        shift_hit A h0 hstep (by omega) hsupp hread x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      rw [hread x y hx1 hx2 hy1 hy2, w0, w1, w2, w3, w4, w5, w6, w7, ← nbCount]
      simp only [alive, decide_eq_true_eq]
      exact (hstep n (x, y)).symm

private lemma check126_eq (g : ℕ) :
    (force g fun g125 => force (step g125 ^^^ g125) fun ch =>
      force (ch >>> (135460 + 520)) fun startCh => checkRows126 173 1 startCh) =
    checkRows126 173 1 ((step g ^^^ g) >>> (135460 + 520)) := by
  rw [force_eq, force_eq, force_eq]

theorem window (A : ℕ → Finset Cell) (h0 : A 0 = {(0, 0)})
    (hstep : ∀ n p, p ∈ A (n + 1) ↔
      p ∈ A n ∨ ((OMA.S_oeis_a322051.nbrs p).filter (· ∈ A n)).card = 1)
    (x y : ℤ) (hy : 0 < y) (hyx : y < x) (hx2y : x ≤ 2 * y + 9)
    (h4x : 4 * x - 2 * y ≤ 404) (hsum : x + y < 346) :
    (x, y) ∉ A 126 \ A 125 := by
  intro hmem
  obtain ⟨h126, h125⟩ := Finset.mem_sdiff.mp hmem
  have hchk : checkRows126 173 1 ((step (grid 125) ^^^ grid 125) >>> (135460 + 520)) = true :=
    (check126_eq (grid 125)).symm.trans checked126
  have hbit := checkRows126_sound 173 1 ((step (grid 125) ^^^ grid 125) >>> (135460 + 520)) hchk
    y.toNat x.toNat (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.testBit_shiftRight, Nat.testBit_xor, ← grid_succ 125] at hbit
  have hidx : 135460 + 520 + (x.toNat + 520 * (y.toNat - 1)) = pos x y := by
    unfold pos; omega
  rw [hidx] at hbit
  have hr126 := (simulate A h0 hstep 126 le_rfl).2 x y (by omega) (by omega) (by omega) (by omega)
  have hr125 := (simulate A h0 hstep 125 (by omega)).2 x y (by omega) (by omega) (by omega) (by omega)
  have ht126 : (grid 126).testBit (pos x y) = true := by
    rw [hr126]; unfold alive; exact decide_eq_true h126
  have hf125 : (grid 125).testBit (pos x y) = false := by
    rw [hr125]; unfold alive; exact decide_eq_false h125
  rw [ht126, hf125] at hbit
  exact Bool.noConfusion hbit

end KnightWindow126

theorem OMA.solution :
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro x y hy hyx hx2y h4x hsum
  exact KnightWindow126.window OMA.S_oeis_a322051.gen rfl KnightWindow126.birth_iff
    x y hy hyx hx2y h4x hsum
