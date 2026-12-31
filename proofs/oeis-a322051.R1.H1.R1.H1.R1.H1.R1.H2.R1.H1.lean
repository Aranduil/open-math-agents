import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
-- Zero lower density along x + y + d = 3 * 2^n for d ≤ 0.
-- Credit: KnightBits / KnightPascal leading-diagonal binary Pascal characterization adapted from
-- @nnkostov, @a458312, @egil10, @rantech-za (Apache-2.0).
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390583
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377897
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/334536

/-!
# Leading diagonal sparsity at dyadic times (`d ≤ 0`)

Every cell `(x, y) ∈ gen t` satisfies `x + y ≤ 3 * t`. Hence for `d < 0` the line
`x + y + d = 3 * 2^n` is empty in `gen (2^n)`. For `d = 0`, cells on the leading diagonal
`x + y = 3 * t` satisfy the binary Pascal recurrence `Row t (x - y)`, which at `t = 2^n`
reduces to `x - y = ±2^n`, leaving at most the two tips `(2 * 2^n, 2^n)` and `(2^n, 2 * 2^n)`.
Thus the filtered cardinality is always at most `2`, giving `C * card < 2^n` for `n = max N (2 * C + 2)`.
-/

namespace DiagZeroDensity

open Finset OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

abbrev Cell := ℤ × ℤ

lemma reverse_step {a c : Cell} (h : c ∈ nbrs a) : a ∈ nbrs c := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub c a]
  rcases (knight_mem _).mp h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

lemma birth_iff (t : ℕ) (p : Cell) : p ∈ gen (t + 1) ↔ p ∈ gen t ∨
    ((nbrs p).filter (fun c => c ∈ gen t)).card = 1 := by
  rw [mem_gen_succ]
  constructor
  · exact fun h => h.imp_right (fun k => k.2.2)
  · rintro (ho | hc)
    · exact Or.inl ho
    by_cases ho : p ∈ gen t
    · exact Or.inl ho
    refine Or.inr ⟨?_, ho, hc⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    have hx : a ∈ (nbrs p).filter (fun c => c ∈ gen t) := by rw [ha]; simp
    obtain ⟨hp, hg⟩ := Finset.mem_filter.mp hx
    exact ⟨a, hg, reverse_step hp⟩

lemma sum_bound {t : ℕ} {p : Cell} (hp : p ∈ gen t) :
    p.1 + p.2 ≤ 3 * (t : ℤ) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton] at hp
    subst p
    decide
  | succ t ih =>
    rw [mem_gen_succ] at hp
    rcases hp with hp | ⟨⟨a, ha, hn⟩, _⟩
    · have := ih hp
      omega
    have := ih ha
    rw [mem_nbrs'] at hn
    rcases hn with h | h | h | h | h | h | h | h <;> omega

def Mask (t i : ℕ) : Prop := i &&& t = i

def Row (t : ℕ) (Y : ℤ) : Prop := ∃ i : ℕ, Mask t i ∧ Y = (t : ℤ) - 2 * i

lemma Mask.le {t i : ℕ} (h : Mask t i) : i ≤ t := by
  unfold Mask at h
  exact h ▸ (Nat.and_le_right (n := i) (m := t))

lemma mask_zero (t : ℕ) : Mask t 0 := by simp [Mask]

lemma mask_parts (n t i : ℕ) :
    Mask t i ↔ Mask (t % 2^n) (i % 2^n) ∧ Mask (t / 2^n) (i / 2^n) := by
  unfold Mask
  rw [← Nat.and_mod_two_pow, ← Nat.and_div_two_pow]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    have h := Nat.mod_add_div (i &&& t) (2^n)
    rw [h₁, h₂, Nat.mod_add_div] at h
    exact h.symm

lemma mask_choose (t i : ℕ) : Mask t i ↔ t.choose i % 2 = 1 := by
  induction i using Nat.strong_induction_on generalizing t with
  | h i ih =>
    by_cases hi : i = 0
    · simp [hi, mask_zero]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := t) (k := i)
    change t.choose i % 2 = _ at h
    rw [mask_parts 1, pow_one, ih (i / 2) (by omega), h]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;>
      rcases Nat.mod_two_eq_zero_or_one i with hj | hj <;>
      simp [ht, hj, Mask]

lemma row_index (t i : ℕ) : Row t (t - 2 * (i : ℤ)) ↔ Mask t i := by
  constructor
  · rintro ⟨j, hj, he⟩
    rwa [show i = j by omega]
  · exact fun h => ⟨i, h, rfl⟩

lemma row_step (t : ℕ) (Y : ℤ) :
    Row (t + 1) Y ↔ ¬ (Row t (Y - 1) ↔ Row t (Y + 1)) := by
  by_cases h : ∃ i : ℕ, Y = ((t + 1 : ℕ) : ℤ) - 2 * i
  · obtain ⟨i, hi⟩ := h
    have hp : Y - 1 = (t : ℤ) - 2 * i := by omega
    rw [hp, row_index]
    cases i with
    | zero =>
      have hq : ¬ Row t (Y + 1) := by rintro ⟨j, _, hj⟩; omega
      rw [hi, row_index]
      simp [mask_zero]
      simpa [hi] using hq
    | succ i =>
      have hq : Y + 1 = (t : ℤ) - 2 * i := by omega
      rw [hq, row_index, hi, row_index, mask_choose, mask_choose, mask_choose,
        Nat.choose_succ_succ, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one (t.choose i) with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one (t.choose i.succ) with hb | hb <;>
        simp [ha, hb, Nat.succ_eq_add_one] at *
  · have hs : ¬ Row (t + 1) Y := by rintro ⟨i, _, hi⟩; exact h ⟨i, hi⟩
    have hp : ¬ Row t (Y - 1) := by rintro ⟨i, _, hi⟩; exact h ⟨i, by omega⟩
    have hq : ¬ Row t (Y + 1) := by rintro ⟨i, _, hi⟩; exact h ⟨i + 1, by omega⟩
    tauto

private lemma two_slots {p a b : Cell} {t : ℕ} (old : p ∉ gen t)
    (ha : a ∈ nbrs p) (hb : b ∈ nbrs p) (hne : a ≠ b)
    (only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b) :
    p ∈ gen (t + 1) ↔ ¬ (a ∈ gen t ↔ b ∈ gen t) := by
  rw [birth_iff, or_iff_right old, Finset.card_eq_one]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq⟩ h
    have hmem := (hq q).mpr rfl
    have hab : a ∈ gen t ∧ b ∈ gen t := by
      rcases only q hmem.1 hmem.2 with rfl | rfl
      · exact ⟨hmem.2, h.mp hmem.2⟩
      · exact ⟨h.mpr hmem.2, hmem.2⟩
    exact hne (((hq a).mp ⟨ha, hab.1⟩).trans ((hq b).mp ⟨hb, hab.2⟩).symm)
  · intro h
    by_cases h₁ : a ∈ gen t
    · refine ⟨a, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with ha' | rfl
        · exact ha'
        exact (h (iff_of_true h₁ hq.2)).elim
      · rintro rfl
        exact ⟨ha, h₁⟩
    · have h₂ : b ∈ gen t := by
        by_contra h₂
        exact h (iff_of_false h₁ h₂)
      refine ⟨b, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with rfl | hb'
        · exact (h₁ hq.2).elim
        exact hb'
      · rintro rfl
        exact ⟨hb, h₂⟩

lemma row_zero (Y : ℤ) : Row 0 Y ↔ Y = 0 := by
  constructor
  · rintro ⟨i, hi, he⟩
    have := hi.le
    omega
  · rintro rfl
    exact ⟨0, mask_zero 0, by omega⟩

theorem diagonal {t : ℕ} {p : Cell} (h : p.1 + p.2 = 3 * (t : ℤ)) :
    p ∈ gen t ↔ Row t (p.1 - p.2) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton, row_zero, Prod.ext_iff]
    omega
  | succ t ih =>
    let a : Cell := (p.1 - 2, p.2 - 1)
    let b : Cell := (p.1 - 1, p.2 - 2)
    have old : p ∉ gen t := by intro hp; have := sum_bound hp; omega
    have only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b := by
      intro q hq hg
      have := sum_bound hg
      rw [mem_nbrs'] at hq
      simp only [Prod.ext_iff, a, b]
      omega
    have ha : a ∈ nbrs p := by rw [mem_nbrs']; dsimp only [a]; omega
    have hb : b ∈ nbrs p := by rw [mem_nbrs']; dsimp only [b]; omega
    have hne : a ≠ b := by
      intro he
      have := congrArg Prod.snd he
      dsimp only [a, b] at this
      omega
    rw [two_slots old ha hb hne only, ih (p := a) (by dsimp only [a]; omega),
      ih (p := b) (by dsimp only [b]; omega), row_step,
      show a.1 - a.2 = p.1 - p.2 - 1 by dsimp only [a]; omega,
      show b.1 - b.2 = p.1 - p.2 + 1 by dsimp only [b]; omega]

lemma row_one (Y : ℤ) : Row 1 Y ↔ Y = 1 ∨ Y = -1 := by
  rw [row_step, row_zero, row_zero]
  omega

lemma mask_block {n b j : ℕ} (hb : b < 2^n) (hj : j < 2^n) (a i : ℕ) :
    Mask (2^n * a + b) (2^n * i + j) ↔ Mask b j ∧ Mask a i := by
  have h : 0 < (2 : ℕ)^n := by positivity
  rw [mask_parts n, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hj, Nat.mul_add_div h, Nat.mul_add_div h, Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hj, add_zero, add_zero]

lemma row_block {n b : ℕ} (hb : b < 2^n) (a : ℕ) (Y : ℤ) :
    Row (2^n * a + b) Y ↔ ∃ Z : ℤ, Row a Z ∧ Row b (Y - 2^n * Z) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨i, j, hj, rfl⟩ : ∃ i j : ℕ, j < 2^n ∧ k = 2^n * i + j :=
      ⟨k / 2^n, k % 2^n, Nat.mod_lt _ (by positivity), (Nat.div_add_mod k _).symm⟩
    obtain ⟨hl, hh⟩ := (mask_block hb hj a i).mp hk
    refine ⟨(a : ℤ) - 2 * i, ⟨i, hh, rfl⟩, j, hl, ?_⟩
    push_cast
    ring
  · rintro ⟨Z, ⟨i, hi, rfl⟩, j, hj, he⟩
    refine ⟨2^n * i + j, (mask_block hb (hj.le.trans_lt hb) a i).mpr ⟨hj, hi⟩, ?_⟩
    push_cast
    linear_combination he

theorem row_pow (n : ℕ) (Y : ℤ) :
    Row (2^n) Y ↔ Y = (2 : ℤ)^n ∨ Y = -(2 : ℤ)^n := by
  simpa [add_zero, row_one, row_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_and_right, exists_or] using
    row_block (show 0 < (2 : ℕ)^n by positivity) 1 Y

end DiagZeroDensity

theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro d hd C N
  let n : ℕ := max N (2 * C + 2)
  refine ⟨n, le_max_left _ _, ?_⟩
  let S := (OMA.S_oeis_a322051.gen (2^n) \ OMA.S_oeis_a322051.gen (2^n - 1)).filter
    (fun p => p.1 + p.2 + d = 3 * (2:ℤ)^n)
  have hsub : S ⊆ ({(2 * (2:ℤ)^n, (2:ℤ)^n), ((2:ℤ)^n, 2 * (2:ℤ)^n)} : Finset (ℤ × ℤ)) := by
    intro p hp
    obtain ⟨hsd, hline⟩ := Finset.mem_filter.mp hp
    have hmem : p ∈ OMA.S_oeis_a322051.gen (2^n) := (Finset.mem_sdiff.mp hsd).1
    have hsb := DiagZeroDensity.sum_bound hmem
    have hcast : ((2^n : ℕ) : ℤ) = (2:ℤ)^n := by push_cast; rfl
    rw [hcast] at hsb
    have hsum : p.1 + p.2 = 3 * ((2^n : ℕ) : ℤ) := by rw [hcast]; omega
    have hrow := (DiagZeroDensity.diagonal hsum).mp hmem
    rw [DiagZeroDensity.row_pow] at hrow
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hrow with hpos | hneg
    · left; exact Prod.ext (by rw [hcast] at hsum; omega) (by rw [hcast] at hsum; omega)
    · right; exact Prod.ext (by rw [hcast] at hsum; omega) (by rw [hcast] at hsum; omega)
  have hcard : S.card ≤ 2 := by
    have h1 := Finset.card_le_card hsub
    have h2 : ({(2 * (2:ℤ)^n, (2:ℤ)^n), ((2:ℤ)^n, 2 * (2:ℤ)^n)} : Finset (ℤ × ℤ)).card ≤ 2 := by
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact h1.trans h2
  have hpow : 2 * C < 2^n := by
    have h1 : 2 * C + 2 < 2^(2 * C + 2) := Nat.lt_two_pow_self
    have h2 : 2^(2 * C + 2) ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _)
    omega
  calc C * S.card ≤ C * 2 := Nat.mul_le_mul_left C hcard
    _ = 2 * C := by ring
    _ < 2^n := hpow
