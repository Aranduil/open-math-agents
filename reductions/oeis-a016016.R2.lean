import OMAStatements.S_oeis_a016016
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas

-- Credit: @qtyan0721. AI-assisted with OpenAI Codex. Apache-2.0.
-- The decimal column setup and palindrome dichotomy adapt the author's
-- A016016 R1 (PR 409146), following reductions/oeis-a006960.R3.lean
-- by @apocsupply, in turn following @xuan-CY and @hafidh561.
-- See also Ando, Carry Asymmetry, Palindrome Characterization, and Conditional
-- Non-Convergence in the Reverse-and-Add Process, github.com/nkc-daiki/196-carry-asymmetry.
-- New argument: telescope output digit sums along each parity. The two
-- remaining problems are about ordinary digit strings without reflection.
namespace OMA.R_oeis_a016016_R2
open OMA.S_oeis_a016016

/-- On a stay, look for one digit strictly between five and nine. -/
def H1 : Prop :=
  ∀ k : ℕ, 30 ≤ k →
    let x := reverseAdd^[k] 196
    let L := (Nat.digits 10 x).length
    let n := reverseAdd x
    n < 10^L → ∃ i < L, 6 ≤ n / 10^i % 10 ∧ n / 10^i % 10 ≤ 8

/-- On a growth, look for excess digit sum in an even block of the
output, omitting the new leading one. The correction at the units end is zero. -/
def H2 : Prop :=
  ∀ k : ℕ, 30 ≤ k →
    let x := reverseAdd^[k] 196
    let L := (Nat.digits 10 x).length
    let n := reverseAdd x
    10^L ≤ n → ∃ i r : ℕ, i+2*r ≤ L ∧
      9*r + (if i=0 then 0 else 1) <
        ((List.range (2*r)).map (fun j => n / 10^(i+j) % 10)).sum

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


lemma orbit_pos (k : ℕ) : 0 < reverseAdd^[k] 196 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.add_pos_left ih _

/-- A growth producing a carry-free input forces a palindrome of the
outgoing carries. A 0/1 mismatch would have to propagate all the way
to the units, where it would meet the new leading one. -/
theorem symmetry {b L : ℕ} (_hb : 2 ≤ b) (s y c : ℕ → ℕ)
    (hc : ∀ i, c i ≤ 1) (_hy : ∀ i, y i < b) (lead : y L = 1)
    (hs : ∀ i < L, s i = s (L - 1 - i))
    (col : ∀ i < L, y i + b * c (i+1) = s i + c i)
    (free : ∀ i ≤ L, y i + y (L - i) < b) :
    ∀ i < L, c (i+1) = c (L-i) := by
  have back (i : ℕ) (hi : i < L) (lo : c (i+1) = 0) (up : c (L-i) = 1) :
      c i = 0 ∧ y (L-i) = 0 := by
    have a := col i hi
    have d := col (L-1-i) (by omega)
    rw [lo, Nat.mul_zero] at a
    rw [show L-1-i+1 = L-i by omega, up, Nat.mul_one, ← hs i hi] at d
    have h := hc (L-1-i)
    have f := free i (by omega)
    omega
  have le (i : ℕ) (hi : i < L) : c (L-i) ≤ c (i+1) := by
    induction i with
    | zero =>
      by_contra! h
      have := hc (L-0)
      have z := (back 0 hi (by omega) (by omega)).2
      rw [Nat.sub_zero] at z
      omega
    | succ i ih =>
      by_contra! h
      have := hc (L-(i+1))
      have u : c (L-(i+1)) = 1 := by omega
      obtain ⟨a,d⟩ := back (i+1) hi (by omega) u
      have hprev := ih (by omega)
      have p := col (L-(i+1)) (by omega)
      rw [show L-(i+1)+1 = L-i by omega, show c (L-i) = 0 by omega, Nat.mul_zero] at p
      omega
  intro i hi
  have h := le i hi
  have h' := le (L-1-i) (by omega)
  rw [show L-(L-1-i) = i+1 by omega, show L-1-i+1 = L-i by omega] at h'
  omega

/-- A bound on all even windows, in any base. The carry on the far
side is retained to make the estimate close under concatenation. -/
lemma interval {b L : ℕ} (hb : 2 ≤ b) (s y c : ℕ → ℕ)
    (hc : ∀ i, c i ≤ 1) (hy : ∀ i, y i < b) (lead : y L = 1)
    (hs : ∀ i < L, s i = s (L-1-i))
    (col : ∀ i < L, y i + b * c (i+1) = s i + c i)
    (free : ∀ i ≤ L, y i + y (L-i) < b)
    (i r : ℕ) (endpt : i+2*r ≤ L) :
    ((List.range (2*r)).map (fun j => y (i+j))).sum + c (i+2*r)
      ≤ (b-1)*r + c i := by
  have sym := symmetry hb s y c hc hy lead hs col free
  have step (j : ℕ) (hj : j+1 < L) :
      y j + y (j+1) + c (j+2) ≤ b-1 + c j := by
    have a := col j (by omega)
    have d := col (L-1-j) (by omega)
    have f := free (j+1) (by omega)
    rw [show L-1-j+1 = L-j by omega,← sym j (by omega),← hs j (by omega),
        show L-1-j = L-(j+1) by omega,← sym (j+1) hj] at d
    rw [show j+1+1=j+2 by omega] at d
    omega
  induction r with
  | zero => simp
  | succ r ih =>
    have v := step (i+2*r) (by omega)
    have u := ih (by omega)
    rw [Nat.mul_succ, List.sum_range_succ, List.sum_range_succ, Nat.mul_succ]
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    omega

lemma after_stay (n : ℕ) (h : reverseAdd n < 10^(Nat.digits 10 n).length)
    (mark : ∃ i < (Nat.digits 10 n).length, 6 ≤ reverseAdd n / 10^i % 10 ∧
      reverseAdd n / 10^i % 10 ≤ 8) :
    let m := reverseAdd n
    let W := (Nat.digits 10 m).length
    ∃ i < W, 10 ≤ m / 10^i % 10 + m / 10^(W-1-i) % 10 := by
  have eq : (Nat.digits 10 (reverseAdd n)).length = (Nat.digits 10 n).length :=
    Nat.le_antisymm ((Nat.digits_length_le_iff (by decide) _).mpr h)
      (Nat.le_length_digits_le 10 _ _ (Nat.le_add_right _ _))
  obtain ⟨sym,c,hc,_,_,col⟩ := decimal_system n
  obtain ⟨i,hi,low,high⟩ := mark
  have f := col i hi
  have g := col ((Nat.digits 10 n).length-1-i) (by omega)
  rw [← sym i hi] at g
  dsimp only at f g
  have a := hc i
  have d := hc ((Nat.digits 10 n).length-1-i)
  have b : reverseAdd n / 10^((Nat.digits 10 n).length-1-i) % 10 < 10 :=
    Nat.mod_lt _ (by decide)
  dsimp only
  rw [eq]
  exact ⟨i,hi,by omega⟩

lemma after_growth (n : ℕ) (h : 10^(Nat.digits 10 n).length ≤ reverseAdd n)
    (exc : ∃ i r : ℕ, i+2*r ≤ (Nat.digits 10 n).length ∧
      9*r + (if i=0 then 0 else 1) <
        ((List.range (2*r)).map (fun j => reverseAdd n / 10^(i+j) % 10)).sum) :
    let m := reverseAdd n
    let W := (Nat.digits 10 m).length
    ∃ i < W, 10 ≤ m / 10^i % 10 + m / 10^(W-1-i) % 10 := by
  let L := (Nat.digits 10 n).length
  let m := reverseAdd n
  let y := fun j => m / 10^j % 10
  let s := fun j => n / 10^j % 10 + n / 10^(L-1-j) % 10
  obtain ⟨sym,c,hc,cz,cl,col⟩ := decimal_system n
  have val : m / 10^L = 1 := by
    have low : 0 < m / 10^L := Nat.div_pos h (Nat.pow_pos (by decide : 0 < 10))
    have up : m / 10^L ≤ 1 := cl ▸ hc _
    omega
  have lead : y L = 1 := by unfold y; rw [val]
  have eq : (Nat.digits 10 m).length = L+1 := by
    have lt : m < 10^(L+1) := by
      rw [Nat.pow_succ,Nat.mul_comm,← Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 10)),val]
      decide
    have hi := (Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr lt
    have lo : ¬ (Nat.digits 10 m).length ≤ L :=
      fun he => Nat.not_lt_of_ge h ((Nat.digits_length_le_iff (by decide) m).mp he)
    omega
  change ∃ i < (Nat.digits 10 m).length, 10 ≤ y i + y ((Nat.digits 10 m).length-1-i)
  rw [eq,Nat.add_sub_cancel]
  by_contra no
  have free (i : ℕ) (hi : i ≤ L) : y i + y (L-i) < 10 :=
    Nat.lt_of_not_ge (fun bad => no ⟨i,by omega,bad⟩)
  obtain ⟨i,r,he,gt⟩ := exc
  have bound := interval (L:=L) (by decide : 2 ≤ 10) s y c hc
    (fun _ => Nat.mod_lt _ (by decide)) lead sym col free i r he
  have cost : c i ≤ (if i=0 then 0 else 1) := by
    split
    · subst i; exact cz.le
    · exact hc i
  change 9*r + (if i=0 then 0 else 1) < ((List.range (2*r)).map (fun j => y (i+j))).sum at gt
  omega

lemma keeps_carry (m1 : H1) (m2 : H2) (k : ℕ) (hk : 31 ≤ k) :
    let n := reverseAdd^[k] 196
    let W := (Nat.digits 10 n).length
    ∃ i < W, 10 ≤ n / 10^i % 10 + n / 10^(W-1-i) % 10 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Function.iterate_succ_apply']
    let n := reverseAdd^[k] 196
    by_cases g : 10^(Nat.digits 10 n).length ≤ reverseAdd n
    · exact after_growth n g (m2 k (by omega) g)
    · exact after_stay n (lt_of_not_ge g) (m1 k (by omega) (lt_of_not_ge g))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma first_rows : ∀ i : Fin 32,
    (Nat.digits 10 (reverseAdd^[i.val] 196)).reverse ≠ Nat.digits 10 (reverseAdd^[i.val] 196) := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a016016.main := by
  intro m1 m2 k _ hp
  by_cases e : k < 32
  · exact first_rows ⟨k,e⟩ hp.reverse_eq
  obtain _ | j := k
  · omega
  rw [Function.iterate_succ_apply'] at hp
  have seen := palindrome_step_columns _ (orbit_pos j) hp
  by_cases g : reverseAdd (reverseAdd^[j] 196) < 10 ^ (Nat.digits 10 (reverseAdd^[j] 196)).length
  · obtain ⟨i,hi,big⟩ := keeps_carry m1 m2 j (by omega)
    exact (Nat.not_lt_of_ge big) (seen.1 g i hi)
  · have low := seen.2 (Nat.le_of_not_gt g)
    have good := keeps_carry m1 m2 (j+1) (by omega)
    rw [Function.iterate_succ_apply'] at good
    obtain ⟨i,hi,big⟩ := good
    have z := low i hi
    have w := low ((Nat.digits 10 (reverseAdd (reverseAdd^[j] 196))).length - 1 - i) (by omega)
    omega

end OMA.R_oeis_a016016_R2
