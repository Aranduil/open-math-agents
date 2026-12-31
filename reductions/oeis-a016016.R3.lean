import OMAStatements.S_oeis_a016016
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas

-- Credit: @qtyan0721. AI-assisted with OpenAI Codex.
-- Apache-2.0. The decimal palindrome lemmas below are adapted from
-- lefttosolve2/open-math-agents, reductions/oeis-a006960.R3.lean
-- (@apocsupply, following @xuan-CY and @hafidh561; notes 149878 and 560498).
-- See also Ando, Carry Asymmetry, Palindrome Characterization, and Conditional
-- Non-Convergence in the Reverse-and-Add Process, github.com/nkc-daiki/196-carry-asymmetry.
-- The column setup is reused from R1 (#409146), also by @qtyan0721.
-- New: pull ordinary output digits back through a stack of independent
-- paired-column constraints. The first row has arbitrary sums. There
-- are no reflection or central boundary conditions in either hypothesis.

namespace OMA.R_oeis_a016016_R3
open OMA.S_oeis_a016016

/-- Exclude a four-layer inverse path when the last layer keeps its width. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let X := fun j => reverseAdd^[k+j] 196
    let W := fun j => (Nat.digits 10 (X j)).length
    let G := fun j => W (j+1) - W j
    W 5 = W 4 → G 3 = 0 →
    ¬ ∃ S P Q A B : ℕ → ℕ → ℕ,
      (∀ j < 4,
        0 < S j 0 ∧ P j 0 = 0 ∧ Q j 0 = G j ∧ B j 0 = G j ∧
        ∀ i < W 0,
          S j i ≤ 18 ∧ P j (i+1) ≤ 1 ∧ Q j (i+1) ≤ 1 ∧
          A j i < 10 ∧ B j (i+1) < 10 ∧
          A j i + 10 * P j (i+1) = S j i + P j i ∧
          B j (i+1) + 10 * Q j i = S j i + Q j (i+1) ∧
          S (j+1) i = A j i + (if G j = 0 then B j (i+1) else B j i)) ∧
      ∀ i < W 0, S 4 i = X 5 / 10^i % 10

/-- Exclude a four-layer inverse path when the last layer grows. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let X := fun j => reverseAdd^[k+j] 196
    let W := fun j => (Nat.digits 10 (X j)).length
    let G := fun j => W (j+1) - W j
    W 5 = W 4 → G 3 ≠ 0 →
    ¬ ∃ S P Q A B : ℕ → ℕ → ℕ,
      (∀ j < 4,
        0 < S j 0 ∧ P j 0 = 0 ∧ Q j 0 = G j ∧ B j 0 = G j ∧
        ∀ i < W 0,
          S j i ≤ 18 ∧ P j (i+1) ≤ 1 ∧ Q j (i+1) ≤ 1 ∧
          A j i < 10 ∧ B j (i+1) < 10 ∧
          A j i + 10 * P j (i+1) = S j i + P j i ∧
          B j (i+1) + 10 * Q j i = S j i + Q j (i+1) ∧
          S (j+1) i = A j i + (if G j = 0 then B j (i+1) else B j i)) ∧
      ∀ i < W 0, S 4 i = X 5 / 10^i % 10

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

lemma orbit_pos (k : ℕ) : 0 < reverseAdd^[k] 196 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.add_pos_left ih _

lemma if_quiet (n : ℕ)
    (q : ∀ i < (Nat.digits 10 n).length,
      n / 10^i % 10 + n / 10^((Nat.digits 10 n).length-1-i) % 10 < 10) :
    (Nat.digits 10 (reverseAdd n)).length = (Nat.digits 10 n).length ∧
      ∀ i < (Nat.digits 10 n).length, reverseAdd n / 10^i % 10 =
        n / 10^i % 10 + n / 10^((Nat.digits 10 n).length-1-i) % 10 := by
  let L := (Nat.digits 10 n).length
  obtain ⟨_,c,hc,cz,cl,col⟩ := decimal_system n
  have zero (i : ℕ) (hi : i ≤ L) : c i = 0 := by
    induction i with
    | zero => exact cz
    | succ i ih =>
      have h : i < L := hi
      have a := q i h
      have b := col i h
      dsimp only at b
      have u := ih (by omega)
      omega
  have e : reverseAdd n / 10^L = 0 := cl.symm.trans (zero L le_rfl)
  have small : reverseAdd n < 10^L := Nat.lt_of_not_ge
    (fun b => (Nat.div_pos b (Nat.pow_pos (by decide : 0 < 10))).ne' e)
  refine ⟨Nat.le_antisymm ((Nat.digits_length_le_iff (by decide) _).mpr small)
    (Nat.le_length_digits_le 10 _ _ (Nat.le_add_right n _)),?_⟩
  intro i hi
  have f := col i hi
  rw [zero _ hi,zero _ hi.le] at f
  simpa using f

/-- Any carry-free row supplies a path on an arbitrarily deep prefix stack.
The common width is the oldest row's width, which never exceeds a later one. -/
lemma extract (k D : ℕ) :
    let X := fun j => reverseAdd^[k+j] 196
    let W := fun j => (Nat.digits 10 (X j)).length
    let G := fun j => W (j+1) - W j
    (∀ i < W D, X D / 10^i % 10 + X D / 10^(W D-1-i) % 10 < 10) →
    W (D+1) = W D ∧
    ∃ S P Q A B : ℕ → ℕ → ℕ,
      (∀ j < D,
        0 < S j 0 ∧ P j 0 = 0 ∧ Q j 0 = G j ∧ B j 0 = G j ∧
        ∀ i < W 0,
          S j i ≤ 18 ∧ P j (i+1) ≤ 1 ∧ Q j (i+1) ≤ 1 ∧
          A j i < 10 ∧ B j (i+1) < 10 ∧
          A j i + 10 * P j (i+1) = S j i + P j i ∧
          B j (i+1) + 10 * Q j i = S j i + Q j (i+1) ∧
          S (j+1) i = A j i + (if G j = 0 then B j (i+1) else B j i)) ∧
      ∀ i < W 0, S D i = X (D+1) / 10^i % 10 := by
  intro X W G quiet
  let dig := fun (n i : ℕ) => n/10^i%10
  let S := fun j i => dig (X j) i + dig (X j) (W j-1-i)
  have step (j : ℕ) : X (j+1) = reverseAdd (X j) := by
    unfold X
    rw [← Nat.add_assoc,Function.iterate_succ_apply']
  have pos (j : ℕ) : 0 < X j := orbit_pos _
  have dlt (n i : ℕ) : dig n i < 10 := Nat.mod_lt _ (by decide)
  have wide (j : ℕ) : W 0 ≤ W j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      apply le_trans ih
      exact Nat.le_length_digits_le 10 _ _ (by rw [step];exact Nat.le_add_right _ _)
  have system (j : ℕ) : ∃ c : ℕ → ℕ, (∀ i, c i ≤ 1) ∧ c 0 = 0 ∧
      c (W j) = X (j+1) / 10^(W j) ∧
      ∀ i < W j, dig (X (j+1)) i + 10*c (i+1) = S j i + c i := by
    rw [step]
    exact (decimal_system (X j)).2
  let P := fun j => Classical.choose (system j)
  have ok (j : ℕ) : (∀ i, P j i ≤ 1) ∧ P j 0 = 0 ∧
      P j (W j) = X (j+1) / 10^(W j) ∧
      ∀ i < W j, dig (X (j+1)) i + 10*P j (i+1) = S j i + P j i :=
    Classical.choose_spec (system j)
  let Q := fun j i => P j (W j-i)
  let A := fun j i => dig (X (j+1)) i
  let B := fun j i => dig (X (j+1)) (W j-i)
  have endq := if_quiet (X D) quiet
  rw [← step] at endq
  refine ⟨endq.1,S,P,Q,A,B,?_,fun i hi => (endq.2 i (hi.trans_le (wide D))).symm⟩
  intro j _
  obtain ⟨hc,cz,cl,col⟩ := ok j
  have ctop := hc (W j)
  have link : W (j+1) = W j + P j (W j) := by
    have low : W j ≤ W (j+1) :=
      Nat.le_length_digits_le 10 _ _ (by rw [step];exact Nat.le_add_right _ _)
    have up : W (j+1) ≤ W j + 1 := by
      apply (Nat.digits_length_le_iff (by decide) _).mpr
      rw [Nat.pow_succ,Nat.mul_comm,← Nat.div_lt_iff_lt_mul
        (Nat.pow_pos (by decide : 0 < 10)),← cl]
      omega
    have st : W (j+1) ≤ W j ↔ X (j+1) < 10^(W j) := Nat.digits_length_le_iff (by decide) _
    by_cases sm : X (j+1) < 10^(W j)
    · rw [Nat.div_eq_of_lt sm] at cl;omega
    · have := Nat.div_pos (Nat.le_of_not_gt sm) (Nat.pow_pos (by decide : 0 < 10))
      omega
  have flag : P j (W j) = G j := by unfold G;omega
  refine ⟨positive_end _ (pos j),cz,?_,?_,?_⟩
  · simpa [Q] using flag
  · unfold B dig
    rw [Nat.sub_zero,← cl,Nat.mod_eq_of_lt (by omega)]
    exact flag
  · intro i hi
    have l := hi.trans_le (wide j)
    have u := dlt (X j) i
    have v := dlt (X j) (W j-1-i)
    refine ⟨by unfold S;omega,hc _,hc _,dlt _ _,dlt _ _,col i l,?_,?_⟩
    · have r := col (W j-1-i) (by omega)
      unfold S at r ⊢
      unfold Q B
      rw [show W j-1-i+1=W j-i by omega,show W j-1-(W j-1-i)=i by omega] at r
      rw [show W j-(i+1)=W j-1-i by omega]
      omega
    · unfold S A B
      split
      · rw [show W (j+1)-1-i=W j-(i+1) by omega]
      · rw [show W (j+1)-1-i=W j-i by omega]

lemma initial : ∀ j : Fin 6, ∃ i : Fin (Nat.digits 10 (reverseAdd^[j.val] 196)).length,
    let x := reverseAdd^[j.val] 196
    10 ≤ x / 10^i.val % 10 + x / 10^((Nat.digits 10 x).length - 1 - i.val) % 10 := by
  decide +kernel

lemma active (h1 : H1) (h2 : H2) (t : ℕ) :
    let x := reverseAdd^[t] 196
    let W := (Nat.digits 10 x).length
    ∃ i < W, 10 ≤ x/10^i%10 + x/10^(W-1-i)%10 := by
  by_cases b : t < 6
  · obtain ⟨i,e⟩ := initial ⟨t,b⟩
    exact ⟨i,i.isLt,e⟩
  let k := t-4
  rw [show t = k+4 by unfold k;omega]
  dsimp only
  by_contra! no
  obtain ⟨w,path⟩ := extract k 4 no
  rcases eq_or_ne ((Nat.digits 10 (reverseAdd^[k+4] 196)).length -
      (Nat.digits 10 (reverseAdd^[k+3] 196)).length) 0 with a|a
  · exact h1 k (by unfold k;omega) w a path
  · exact h2 k (by unfold k;omega) w a path

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a016016.main := by
  intro h1 h2 k hk hp
  obtain _|j := k
  · omega
  rw [Function.iterate_succ_apply'] at hp
  have seen := palindrome_step_columns _ (orbit_pos j) hp
  by_cases g : reverseAdd (reverseAdd^[j] 196) < 10 ^ (Nat.digits 10 (reverseAdd^[j] 196)).length
  · obtain ⟨i,hi,big⟩ := active h1 h2 j
    exact Nat.not_lt_of_ge big (seen.1 g i hi)
  · have low := seen.2 (Nat.le_of_not_gt g)
    have good := active h1 h2 (j+1)
    rw [Function.iterate_succ_apply'] at good
    obtain ⟨i,hi,big⟩ := good
    have a := low i hi
    have b := low ((Nat.digits 10 (reverseAdd (reverseAdd^[j] 196))).length-1-i) (by omega)
    omega
end OMA.R_oeis_a016016_R3
