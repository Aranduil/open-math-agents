import OMAStatements.S_oeis_a016016
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas

-- Credit: @qtyan0721. AI-assisted with OpenAI Codex.
-- Apache-2.0. The decimal palindrome lemmas below are adapted from
-- lefttosolve2/open-math-agents, reductions/oeis-a006960.R3.lean
-- (@apocsupply, following @xuan-CY and @hafidh561; notes 149878 and 560498).
-- See also Ando, Carry Asymmetry, Palindrome Characterization, and Conditional
-- Non-Convergence in the Reverse-and-Add Process, github.com/nkc-daiki/196-carry-asymmetry.
-- New part: pull the no-carry obstruction back to the first row of a width.
-- Both the definition of a palindrome and the positive iteration convention
-- below are those of OEIS A016016.

namespace OMA.R_oeis_a016016_R1
open OMA.S_oeis_a016016

/-- A new width with a large outer pair needs just an immediate witness. -/
def H1 : Prop :=
  ∀ k : ℕ, 16 ≤ k →
    let x := reverseAdd^[k] 196
    let n := reverseAdd x
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    10 ^ (Nat.digits 10 x).length ≤ n →
    5 ≤ s 0 → s 0 ≤ 9 → ∃ i < L, 10 ≤ s i

/-- For smaller outer pairs look for immediate and one-step witnesses. -/
def H2 : Prop :=
  ∀ k : ℕ, 16 ≤ k →
    let x := reverseAdd^[k] 196
    let n := reverseAdd x
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    10 ^ (Nat.digits 10 x).length ≤ n →
    s 0 ≤ 4 → (∃ i < L, 10 ≤ s i) ∧
      ∃ j < L, 5 ≤ s j % 10 ∧ s j % 10 ≤ 8

/-- A two-step witness is one residue class modulo five. -/
def H3 : Prop :=
  ∀ k : ℕ, 16 ≤ k →
    let x := reverseAdd^[k] 196
    let n := reverseAdd x
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    10 ^ (Nat.digits 10 x).length ≤ n →
    s 0 ≤ 2 → ∃ i < L, s i % 5 = 3

/-- A three-column pattern for the possible third stay. Indices run from the units. -/
def H4 : Prop :=
  ∀ k : ℕ, 16 ≤ k →
    let x := reverseAdd^[k] 196
    let n := reverseAdd x
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    10 ^ (Nat.digits 10 x).length ≤ n →
    s 0 = 1 →
      ∃ i : ℕ, i + 2 < L ∧ s i ≠ 9 ∧ s (i + 2) ≠ 9 ∧
        (2 * s (i + 1) + (if 10 ≤ s i then 1 else 0) +
          (if 10 ≤ s (i + 2) then 1 else 0)) % 5 = 3

lemma carry_free_of_reflected_output {L : ℕ} {s c y : ℕ → ℕ}
    (hc : ∀ i, c i ≤ 1) (hc₀ : c 0 = 0) (hcL : c L = 0)
    (hs : ∀ i < L, s i = s (L - 1 - i))
    (hy : ∀ i < L, y i = y (L - 1 - i))
    (hcol : ∀ i < L, y i + 10 * c (i + 1) = s i + c i)
    (hylt : ∀ i, y i < 10) : ∀ i < L, s i < 10 := by
  have reflect (i : ℕ) (hi : i < L) :
      c i = c (L - 1 - i) ∧ c (i + 1) = c (L - i) := by
    have hindex : L - 1 - i + 1 = L - i := by omega
    have hleft := hcol i hi
    have hright := hcol (L - 1 - i) (by omega)
    rw [hindex, ← hs i hi, ← hy i hi] at hright
    have hci := hc i
    have hcj := hc (L - 1 - i)
    omega
  -- The two reflected equalities imply a two-column recurrence for the carries.
  have zero_carries (i : ℕ) (hi : i ≤ L) : c i = 0 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      obtain _ | j := i
      · exact hc₀
      obtain _ | j := j
      · exact (reflect 0 (by omega)).2.trans (by simpa using hcL)
      have hleft := (reflect (j + 1) (by omega)).2
      have hright := (reflect j (by omega)).1
      have hindex : L - (j + 1) = L - 1 - j := by omega
      rw [hindex, ← hright, ih j (by omega) (by omega)] at hleft
      exact hleft
  intro i hi
  have h := hcol i hi
  rw [zero_carries i (by omega), zero_carries (i + 1) (by omega)] at h
  have := hylt i
  omega

lemma overflow_sums_of_reflected_output {L : ℕ} {s c y : ℕ → ℕ} (hL : 0 < L)
    (hc : ∀ i, c i ≤ 1) (hc₀ : c 0 = 0) (hcL : c L = 1) (hyL : y L = 1)
    (hs : ∀ i < L, s i = s (L - 1 - i))
    (hy : ∀ i ≤ L, y i = y (L - i))
    (hcol : ∀ i < L, y i + 10 * c (i + 1) = s i + c i)
    (hylt : ∀ i, y i < 10) : ∀ i < L, s i = 0 ∨ s i = 11 := by
  -- The extra leading digit shifts the output reflection by one column.
  have paired (i : ℕ) (hi : i < L) :
      s i = 11 * c (i + 1) ∧ c (i + 1) = c (L - i) := by
    induction i with
    | zero =>
      have hzero : y 0 = 1 := by simpa using (hy 0 (by omega)).trans hyL
      have hleft := hcol 0 hL
      have hright := hcol (L - 1) (by omega)
      have hindex : L - 1 + 1 = L := by omega
      have hmirror : s 0 = s (L - 1) := by simpa using hs 0 hL
      rw [hindex, hcL, ← hmirror] at hright
      have hbound := hc (L - 1)
      have hone := hc 1
      simp only [Nat.sub_zero, Nat.zero_add] at hleft ⊢
      omega
    | succ i ih =>
      obtain ⟨hprev, hmirror⟩ := ih (by omega)
      have hleft := hcol (i + 1) hi
      have hright := hcol (L - (i + 1)) (by omega)
      have houter : L - 1 - i = L - (i + 1) := by omega
      have hnext : L - (i + 1) + 1 = L - i := by omega
      have hequal := hy (i + 1) (by omega)
      rw [← hequal, hnext, ← hmirror, ← houter, ← hs i (by omega), hprev, houter] at hright
      have hincoming := hcol (L - 1 - (i + 1)) (by omega)
      have hincomingIndex : L - 1 - (i + 1) + 1 = L - (i + 1) := by omega
      rw [hincomingIndex, ← hs (i + 1) hi] at hincoming
      have hbound := hylt (L - 1 - (i + 1))
      have hdiff : s (i + 1) = 10 * c (i + 1 + 1) + c (L - (i + 1)) := by omega
      have ha := hc (i + 1 + 1)
      have hb := hc (L - (i + 1))
      have hd := hc (L - 1 - (i + 1))
      change s (i + 1) = 11 * c (i + 1 + 1) ∧ c (i + 1 + 1) = c (L - (i + 1))
      omega
  intro i hi
  have h := (paired i hi).1
  have := hc (i + 1)
  omega

lemma ofDigits_column (l : List ℕ) (i : ℕ) (hl : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l / 10 ^ i % 10 = l.getD i 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i (by decide) l hl]
  have hget : (l.drop i).headD 0 = l.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.head?_eq_getElem?]
  rw [← hget]
  cases h : l.drop i with
  | nil => simp
  | cons a rest =>
    have ha := hl a (List.mem_of_mem_drop (h.symm ▸ List.mem_cons_self))
    simp [Nat.ofDigits_cons, Nat.mod_eq_of_lt ha]

lemma reflected_decimal_column {n L : ℕ} (hlen : (Nat.digits 10 n).length = L)
    (hp : IsPalindrome n) (i : ℕ) (hi : i < L) :
    n / 10 ^ i % 10 = n / 10 ^ (L - 1 - i) % 10 := by
  have heq := congrArg (fun l : List ℕ => l.getD i 0) hp.reverse_eq
  change (Nat.digits 10 n).reverse.getD i 0 = (Nat.digits 10 n).getD i 0 at heq
  rw [List.getD_reverse i (by omega), hlen, Nat.getD_digits (b := 10) n _ (by decide),
    Nat.getD_digits (b := 10) n _ (by decide)] at heq
  exact heq.symm

lemma decimal_system (n : ℕ) :
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    let y := fun i : ℕ => reverseAdd n / 10 ^ i % 10
    (∀ i < L, s i = s (L - 1 - i)) ∧
    ∃ c : ℕ → ℕ, (∀ i, c i ≤ 1) ∧ c 0 = 0 ∧ c L = reverseAdd n / 10 ^ L ∧
      ∀ i < L, y i + 10 * c (i+1) = s i + c i := by
  let L := (Nat.digits 10 n).length
  let r := reverse n
  let m := n + r
  let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
  let y := fun i : ℕ => m / 10 ^ i % 10
  -- Truncating the sum includes the carry from the columns below i.
  let c := fun i : ℕ => m / 10 ^ i - (n / 10 ^ i + r / 10 ^ i)
  have hnlt : n < 10 ^ L := Nat.lt_base_pow_length_digits (by decide)
  have hrlt : r < 10 ^ L := by
    have hdigits (d : ℕ) (hd : d ∈ (Nat.digits 10 n).reverse) : d < 10 :=
      Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)
    simpa only [r, reverse, L, List.length_reverse] using
      Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hdigits
  have hs (i : ℕ) (hi : i < L) : s i = s (L - 1 - i) := by
    have hindex : L - 1 - (L - 1 - i) = i := by omega
    dsimp only [s]
    rw [hindex, Nat.add_comm]
  have hrev (i : ℕ) (hi : i < L) : r / 10 ^ i % 10 = n / 10 ^ (L - 1 - i) % 10 := by
    dsimp [r, reverse]
    rw [ofDigits_column _ _ (fun d hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)),
      List.getD_reverse i hi, Nat.getD_digits (b := 10) n _ (by decide)]
  have hc (i : ℕ) : c i ≤ 1 := by
    dsimp [c, m]
    rw [Nat.add_div (Nat.pow_pos_iff.mpr (Or.inl (by decide : 0 < 10)))]
    split <;> omega
  have hc₀ : (c 0) = 0 := by simp [c, m]
  have hcL : c L = m / 10 ^ L := by
    simp [c, Nat.div_eq_of_lt hnlt, Nat.div_eq_of_lt hrlt]
  have hquot (i : ℕ) : m / 10 ^ i = n / 10 ^ i + r / 10 ^ i + c i := by
    have hle := Nat.div_add_div_le_add_div (x := n) (y := r) (z := 10 ^ i)
    change n / 10 ^ i + r / 10 ^ i ≤ m / 10 ^ i at hle
    dsimp only [c]
    omega
  have hdigit (a i : ℕ) : a / 10 ^ i % 10 + 10 * (a / 10 ^ (i + 1)) = a / 10 ^ i := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_add_div _ _
  have hcol (i : ℕ) (hi : i < L) : y i + 10 * c (i + 1) = s i + c i := by
    have ha := hdigit n i
    have hb := hdigit r i
    have hm := hdigit m i
    have hq := hquot i
    have hq' := hquot (i + 1)
    rw [hrev i hi] at hb
    dsimp only [y, s]
    omega
  exact ⟨hs,c,hc,hc₀,hcL,hcol⟩

lemma palindrome_step_columns (n : ℕ) (hn : 0 < n) (hp : IsPalindrome (reverseAdd n)) :
    let L := (Nat.digits 10 n).length
    (reverseAdd n < 10 ^ L → ∀ i < L, n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10 < 10) ∧
    (10 ^ L ≤ reverseAdd n → ∀ i < (Nat.digits 10 (reverseAdd n)).length,
      reverseAdd n / 10 ^ i % 10 ≤ 2) := by
  let L := (Nat.digits 10 n).length
  let r := reverse n
  let m := n + r
  let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
  let y := fun i : ℕ => m / 10 ^ i % 10
  have hL : 0 < L := by
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hnlt : n < 10 ^ L := Nat.lt_base_pow_length_digits (by decide)
  have hrlt : r < 10 ^ L := by
    have hdigits (d : ℕ) (hd : d ∈ (Nat.digits 10 n).reverse) : d < 10 :=
      Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)
    simpa only [r, reverse, L, List.length_reverse] using
      Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hdigits
  have hmlt : m < 10 ^ (L + 1) := by
    rw [Nat.pow_succ]
    dsimp [m]
    omega
  have hlenLower : L ≤ (Nat.digits 10 m).length :=
    Nat.le_length_digits_le 10 n m (by dsimp [m]; omega)
  have hlenUpper : (Nat.digits 10 m).length ≤ L + 1 :=
    (Nat.digits_length_le_iff (b := 10) (by decide) m).2 hmlt
  obtain ⟨hs,c,hc,hc₀,hcL,hcol⟩ := decimal_system n
  change c L = m / 10 ^ L at hcL
  change ∀ i < L, s i = s (L - 1 - i) at hs
  change ∀ i < L, y i + 10 * c (i+1) = s i + c i at hcol
  have hylt (i : ℕ) : y i < 10 := Nat.mod_lt _ (by decide)
  change IsPalindrome m at hp
  change (m < 10 ^ L → ∀ i < L, s i < 10) ∧
    (10 ^ L ≤ m → ∀ i < (Nat.digits 10 m).length, y i ≤ 2)
  constructor
  · intro hsmall
    have hlen : (Nat.digits 10 m).length = L :=
      Nat.le_antisymm ((Nat.digits_length_le_iff (b := 10) (by decide) m).2 hsmall) hlenLower
    have hy (i : ℕ) (hi : i < L) : y i = y (L - 1 - i) :=
      reflected_decimal_column hlen hp i hi
    exact carry_free_of_reflected_output hc hc₀ (hcL.trans (Nat.div_eq_of_lt hsmall)) hs hy hcol hylt
  · intro hlarge
    have hlen : (Nat.digits 10 m).length = L + 1 := by
      have h := (Nat.lt_digits_length_iff (b := 10) (by decide) m).2 hlarge
      omega
    have hb : m / 10 ^ L = 1 := by
      have h := hc L
      rw [hcL] at h
      have hpos : 0 < m / 10 ^ L := Nat.div_pos hlarge
        (Nat.pow_pos_iff.mpr (Or.inl (by decide : 0 < 10)))
      omega
    have hyL : y L = 1 := by simp [y, hb]
    have hy (i : ℕ) (hi : i ≤ L) : y i = y (L - i) := by
      have h := reflected_decimal_column hlen hp i (by omega)
      simpa [y] using h
    have sums := overflow_sums_of_reflected_output hL hc hc₀ (hcL.trans hb) hyL hs hy hcol hylt
    intro i hi
    rw [hlen] at hi
    by_cases h : i < L
    · have column := hcol i h
      have incoming := hc i
      have outgoing := hc (i + 1)
      have digit := hylt i
      rcases sums i h with hz | he <;> omega
    · have : i = L := by omega
      simp [this, hyL]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma prefix_ok : ∀ i : Fin 16,
    (Nat.digits 10 (reverseAdd^[i.val] 196)).reverse ≠ Nat.digits 10 (reverseAdd^[i.val] 196) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma start : reverseAdd^[16] 196 = 897100798 := by
  decide +kernel

/-- The outer pair is a clock. When the width does not change it at least
doubles. Look backwards from a carry-free row (all sums at most nine):
the previous outer sum is at most four, the one before that at most two,
and the one before that at most one. -/
lemma positive_end (n : ℕ) (hn : 0 < n) :
    let L := (Nat.digits 10 n).length
    0 < n / 10 ^ 0 % 10 + n / 10 ^ (L - 1 - 0) % 10 := by
  let L := (Nat.digits 10 n).length
  have hL : 0 < L :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have e : L = L - 1 + 1 := by omega
  have up : n < 10 ^ L := Nat.lt_base_pow_length_digits (by decide)
  rw [e, Nat.pow_succ, Nat.mul_comm] at up
  have lo : 10 ^ (L-1) ≤ n := by
    by_contra! h
    have q : L ≤ L-1 := (Nat.digits_length_le_iff (by decide) n).mpr h
    omega
  have u := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 10))).mpr up
  have v := Nat.div_pos lo (Nat.pow_pos (by decide : 0 < 10))
  change 0 < n / 10 ^ 0 % 10 + n / 10 ^ (L - 1) % 10
  rw [Nat.mod_eq_of_lt u]
  omega

/-- The digit-sum recurrence at a pair of reflected columns.
The carry into each column can be arbitrary in these two implications. -/
lemma residues (s a b u v p q : ℕ) (hu : u ≤ 1) (hv : v ≤ 1)
    (ha : a < 10) (hb : b < 10)
    (ea : a + 10 * p = s + u) (eb : b + 10 * q = s + v) :
    (5 ≤ s % 10 → s % 10 ≤ 8 → 10 ≤ a + b) ∧
    (s % 5 = 3 → 5 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 8) := by
  have aa : a = (s + u) % 10 := by
    rw [← ea, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have bb : b = (s + v) % 10 := by
    rw [← eb, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  constructor
  · intro l r
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : u < 10), Nat.mod_eq_of_lt (by omega)] at aa
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : v < 10), Nat.mod_eq_of_lt (by omega)] at bb
    omega
  · intro h
    have eq : (a + b) % 10 = (2 * (s % 5) + u + v) % 10 := by
      rw [aa, bb, ← Nat.add_mod, show s + u + (s + v) = 2 * s + u + v by omega]
      have e : 2 * s + u + v = (2 * (s % 5) + u + v) + 10 * (s / 5) := by omega
      rw [e, Nat.add_mul_mod_self_left]
    rw [eq, h, Nat.mod_eq_of_lt (by omega)]
    omega

lemma neighbour (s a c d : ℕ) (ne : s ≠ 9) (ha : a < 10) (hc : c ≤ 1)
    (hd : d ≤ 1) (e : a + 10 * d = s + c) :
    d = if 10 ≤ s then 1 else 0 := by
  split <;> omega

/-- Shift all four obligations at once. No assumption about the origin
of this word or the number of previous stays is needed. -/
lemma advance {L : ℕ} (s y c : ℕ → ℕ)
    (len : 0 < L) (pos : 0 < s 0)
    (sym : ∀ i < L, s i = s (L - 1 - i))
    (hc : ∀ i, c i ≤ 1) (cz : c 0 = 0) (cl : c L = 0)
    (hy : ∀ i, y i < 10)
    (col : ∀ i < L, y i + 10 * c (i+1) = s i + c i)
    (one : s 0 ≤ 4 → ∃ j < L, 5 ≤ s j % 10 ∧ s j % 10 ≤ 8)
    (two : s 0 ≤ 2 → ∃ j < L, s j % 5 = 3)
    (three : s 0 = 1 → ∃ i : ℕ, i + 2 < L ∧ s i ≠ 9 ∧ s (i + 2) ≠ 9 ∧
        (2 * s (i + 1) + (if 10 ≤ s i then 1 else 0) +
          (if 10 ≤ s (i + 2) then 1 else 0)) % 5 = 3) :
    let t := fun i => y i + y (L - 1 - i)
    (∃ i < L, 10 ≤ t i) ∧
    (t 0 ≤ 4 → ∃ j < L, 5 ≤ t j % 10 ∧ t j % 10 ≤ 8) ∧
    (t 0 ≤ 2 → ∃ j < L, t j % 5 = 3) ∧ 2 ≤ t 0 := by
  let t := fun i => y i + y (L - 1 - i)
  have dbl : 2 * s 0 ≤ t 0 := by
    have top := col (L - 1) (by omega)
    have ez := col 0 len
    have eq := sym 0 len
    rw [Nat.sub_zero] at eq
    rw [show L-1+1 = L by omega, cl, ← eq] at top
    have := hy (L - 1)
    dsimp [t]
    omega
  have shift (i : ℕ) (hi : i < L) :
      (5 ≤ s i % 10 → s i % 10 ≤ 8 → 10 ≤ t i) ∧
      (s i % 5 = 3 → 5 ≤ t i % 10 ∧ t i % 10 ≤ 8) := by
    have er := col (L - 1 - i) (by omega)
    rw [← sym i hi] at er
    exact residues _ _ _ _ _ _ _ (hc _) (hc _) (hy _) (hy _) (col i hi) er
  refine ⟨?_, ?_, ?_, by change 2 ≤ t 0; omega⟩
  · by_cases h : s 0 ≤ 4
    · obtain ⟨j,hj,l,r⟩ := one h
      exact ⟨j,hj,(shift j hj).1 l r⟩
    · exact ⟨0,len,show 10 ≤ t 0 by omega⟩
  · intro z
    change t 0 ≤ 4 at z
    obtain ⟨j,hj,h⟩ := two (by omega)
    exact ⟨j,hj,(shift j hj).2 h⟩
  · intro z
    change t 0 ≤ 2 at z
    obtain ⟨i,hi,hl,hr,h⟩ := three (by omega)
    let j := L - 1 - (i+1)
    have v := neighbour _ _ _ _ hl (hy _) (hc _) (hc _) (col i (by omega))
    have ex : L - 1 - (i+2) + 1 = j := by unfold j; omega
    have w := col (L - 1 - (i+2)) (by omega)
    rw [← sym _ hi, ex] at w
    have u := neighbour _ _ _ _ hr (hy _) (hc _) (hc _) w
    have left := col (i+1) (by omega)
    have right := col j (by unfold j; omega)
    have eq : s (i+1) = s j := sym _ (by omega)
    rw [← eq] at right
    rw [← v, ← u] at h
    refine ⟨i+1,by omega,?_⟩
    change (y (i+1) + y j) % 5 = 3
    omega

lemma orbit_pos (k : ℕ) : 0 < reverseAdd^[k] 196 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.add_pos_left ih _

/-- Only the first row at each new width has to provide fresh witnesses.
The invariant regenerates itself through all the other rows of that width. -/
lemma invariant (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (k : ℕ) (hk : 16 ≤ k) :
    let n := reverseAdd^[k] 196
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    (∃ i < L, 10 ≤ s i) ∧
    (s 0 ≤ 4 → ∃ j < L, 5 ≤ s j % 10 ∧ s j % 10 ≤ 8) ∧
    (s 0 ≤ 2 → ∃ j < L, s j % 5 = 3) ∧
    (s 0 = 1 → ∃ i : ℕ, i + 2 < L ∧ s i ≠ 9 ∧ s (i + 2) ≠ 9 ∧
        (2 * s (i + 1) + (if 10 ≤ s i then 1 else 0) +
          (if 10 ≤ s (i + 2) then 1 else 0)) % 5 = 3) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [start]
    refine ⟨⟨0,by decide,by decide⟩,fun z => ?_,fun z => ?_,fun z => ?_⟩ <;>
      exact absurd z (by decide)
  | succ k hk ih =>
    rw [Function.iterate_succ_apply']
    let x := reverseAdd^[k] 196
    let n := reverseAdd x
    let L := (Nat.digits 10 x).length
    let W := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (W - 1 - i) % 10
    have hx : 0 < x := orbit_pos k
    have hL : 0 < L :=
      List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne')
    have low : L ≤ W := Nat.le_length_digits_le 10 x n (Nat.le_add_right _ _)
    by_cases g : 10 ^ L ≤ n
    · refine ⟨?_,fun z => (h2 k hk g z).2,h3 k hk g,h4 k hk g⟩
      by_cases q : s 0 ≤ 4
      · exact (h2 k hk g q).1
      by_cases a : s 0 ≤ 9
      · exact h1 k hk g (by change 5 ≤ s 0; omega) a
      exact ⟨0,hL.trans_le low,show 10 ≤ s 0 by omega⟩
    · have same : (Nat.digits 10 n).length = L :=
        Nat.le_antisymm ((Nat.digits_length_le_iff (by decide) n).mpr (lt_of_not_ge g)) low
      obtain ⟨sym,c,hc,cz,cl,col⟩ := decimal_system x
      have ex := advance _ _ c hL (positive_end x hx) sym hc cz
        (cl.trans (Nat.div_eq_of_lt (lt_of_not_ge g)))
        (fun _ => Nat.mod_lt _ (by decide)) col ih.2.1 ih.2.2.1 ih.2.2.2
      dsimp only
      rw [show (Nat.digits 10 (reverseAdd (reverseAdd^[k] 196))).length = L from same]
      exact ⟨ex.1,ex.2.1,ex.2.2.1,fun h => absurd h (Nat.ne_of_gt ex.2.2.2)⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a016016.main := by
  intro h1 h2 h3 h4 k hk hp
  by_cases h : k < 16
  · exact prefix_ok ⟨k,h⟩ hp.reverse_eq
  by_cases e : k = 16
  · rw [e,start] at hp
    exact (by decide : (Nat.digits 10 897100798).reverse ≠ Nat.digits 10 897100798)
      hp.reverse_eq
  obtain _ | j := k
  · omega
  rw [Function.iterate_succ_apply'] at hp
  have seen := palindrome_step_columns _ (orbit_pos j) hp
  by_cases g : reverseAdd (reverseAdd^[j] 196) < 10 ^ (Nat.digits 10 (reverseAdd^[j] 196)).length
  · obtain ⟨i,hi,big⟩ := (invariant h1 h2 h3 h4 j (by omega)).1
    exact (Nat.not_lt_of_ge big) (seen.1 g i hi)
  · have low := seen.2 (Nat.le_of_not_gt g)
    have good := (invariant h1 h2 h3 h4 (j+1) (by omega)).1
    rw [Function.iterate_succ_apply'] at good
    obtain ⟨i,hi,big⟩ := good
    dsimp only at big
    have z := low i hi
    have w := low ((Nat.digits 10 (reverseAdd (reverseAdd^[j] 196))).length - 1 - i) (by omega)
    omega

end OMA.R_oeis_a016016_R1
