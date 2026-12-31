import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma

/-!
# Listing all distinct string powers of exponent at least three

Source: Jingzhe Tang, https://mathoverflow.net/questions/309877
Credit: @MacChan1203

A text is the first n letters of w, numbered from zero. Repetitions use a
nonempty root. Equality is by content, even across different exponents.
An output (i,L) represents the interval [i,i+L). The count is the list length.

We use the standard indexed word RAM formulation. A suffix array with LCP
range minima gives constant-time LCE. Delete suffixes in increasing text
order from its linked list: the larger LCE with the two surviving neighbours
is the longest later match. At each dyadic width, cut the suffix array at
adjacent LCPs below that width and scan text positions backwards, recording
the last position per class. This gives the first return distances, ignoring
suffixes shorter than the width. These tables take O(n log n) preparation
with prefix doubling, radix sorting and sparse table RMQ. The formal work
measure below counts indexed scan cells and the three reads in each cell,
not machine instructions for constructing a suffix array. Powers of two are
one shift, and arithmetic on word indices includes integer division.
-/

namespace OMA.S_mo_309877

def Same {α : Type*} (w : ℕ → α) (i j L : ℕ) : Prop :=
  ∀ a < L, w (i + a) = w (j + a)

def Period {α : Type*} (w : ℕ → α) (i L p : ℕ) : Prop :=
  ∀ a, a + p < L → w (i + a) = w (i + (a + p))

/-- The L letters are a concatenation of at least three equal blocks. -/
def Power {α : Type*} (w : ℕ → α) (n i L : ℕ) : Prop :=
  i + L ≤ n ∧ ∃ d, 0 < d ∧ d ∣ L ∧ 3 * d ≤ L ∧ Period w i L d

def MatchAt {α : Type*} (w : ℕ → α) (n i d t : ℕ) : Prop :=
  i + d + t ≤ n ∧ Same w i (i + d) t

def LastCopy {α : Type*} (w : ℕ → α) (n i L : ℕ) : Prop :=
  ¬ ∃ d, 0 < d ∧ MatchAt w n i d L

structure Index where
  gap : ℕ → ℕ → ℕ
  lce : ℕ → ℕ → ℕ
  later : ℕ → ℕ

/-- gap i e is the first positive return of a length 2^(e+1) prefix,
or zero if absent. lce uses a shift, not an absolute second position. -/
structure Valid {α : Type*} (w : ℕ → α) (n : ℕ) (T : Index) : Prop where
  hit : ∀ i e, 0 < T.gap i e → MatchAt w n i (T.gap i e) (2 ^ (e+1))
  first : ∀ i e d, 0 < d → MatchAt w n i d (2 ^ (e+1)) →
    0 < T.gap i e ∧ T.gap i e ≤ d
  extend : ∀ i d t, 0 < t → (t ≤ T.lce i d ↔ MatchAt w n i d t)
  last : ∀ i L, 0 < L → (T.later i < L ↔ LastCopy w n i L)

/-- Ordinary suffix-array data. Positions n and above denote missing
neighbours. At deletion i only the positions i through n-1 remain.
Keys name dyadic blocks, giving short suffixes separate names. -/
structure SuffixData where
  rank : ℕ → ℕ
  key : ℕ → ℕ → ℕ
  lcp : ℕ → ℕ → ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ

/-- The only order property used is that all suffixes with a given
prefix form an interval. The links bracket every surviving suffix. -/
structure OrderedData {α : Type*} (w : ℕ → α) (n : ℕ) (S : SuffixData) : Prop where
  names : ∀ i j e, i < j → j < n →
    (S.key e i = S.key e j ↔ MatchAt w n i (j-i) (2^(e+1)))
  lengths : ∀ i j t, i < j → 0 < t →
    (t ≤ S.lcp i j ↔ MatchAt w n i (j-i) t)
  leftPos : ∀ i, i < n → i < S.left i
  rightPos : ∀ i, i < n → i < S.right i
  bracket : ∀ i j, i < j → j < n →
    (S.left i < n ∧ S.rank j ≤ S.rank (S.left i) ∧ S.rank (S.left i) ≤ S.rank i) ∨
    (S.right i < n ∧ S.rank i ≤ S.rank (S.right i) ∧ S.rank (S.right i) ≤ S.rank j)
  interval : ∀ i j k, i < n → j < n → k < n →
    ((S.rank j ≤ S.rank k ∧ S.rank k ≤ S.rank i) ∨
     (S.rank i ≤ S.rank k ∧ S.rank k ≤ S.rank j)) → S.lcp i j ≤ S.lcp i k
  diagonal : ∀ i, S.lcp i i = n-i

/-- State of a backwards scan after r insertions. The update changes
only the array entry for the newly inserted block name. -/
def seen (key : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | r+1, c => if c = key (n-(r+1)) then n-(r+1) else seen key n r c

def firstGap (key : ℕ → ℕ) (n i : ℕ) :=
  let j := seen key n (n-(i+1)) (key i)
  if j < n then j-i else 0

def prepare (n : ℕ) (S : SuffixData) : Index where
  gap i e := firstGap (S.key e) n i
  lce i d := S.lcp i (i+d)
  later i := if i < n then max (S.lcp i (S.left i)) (S.lcp i (S.right i)) else 0

def grid (n : ℕ) := List.range n ×ˢ List.range (Nat.log 2 n + 1)

def rounded (d t : ℕ) := d + d * (t / d)

/-- A candidate period d, its match length t and the longest later match b. -/
def emit (n i e d t b : ℕ) : Option (ℕ × ℕ) :=
  let L := rounded d t
  if i < n ∧ e ≤ Nat.log 2 n ∧ 0 < d ∧ 2^e ≤ d ∧ d < 2^(e+1) ∧
      3*d ≤ L ∧ b < L then some (i,L) else none

def cell (n : ℕ) (T : Index) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let d := T.gap x.1 x.2
  emit n x.1 x.2 d (T.lce x.1 d) (T.later x.1)

def report (n : ℕ) (T : Index) := (grid n).filterMap (cell n T)

inductive ReadKey where
  | gap (i e : ℕ)
  | lce (i d : ℕ)
  | later (i : ℕ)

def reads (n : ℕ) (T : Index) : List ReadKey :=
  (grid n).flatMap fun x =>
    [.gap x.1 x.2, .lce x.1 (T.gap x.1 x.2), .later x.1]

/-- No assumptions on occurrences or their number. Each content has exactly
one entry, at its last occurrence. A separate bound counts all scan reads. -/
theorem main :
    ∀ {α : Type} (w : ℕ → α) (n : ℕ),
      (∃ T, Valid w n T) ∧
      (∀ S, OrderedData w n S → Valid w n (prepare n S)) ∧
      ∀ T, Valid w n T →
        (reads n T).length = 3 * (n * (Nat.log 2 n + 1)) ∧
        (report n T).length ≤ n * (Nat.log 2 n + 1) ∧
        (report n T).Nodup ∧
        (∀ i L, (i,L) ∈ report n T ↔ Power w n i L ∧ LastCopy w n i L) ∧
        ∀ i L, Power w n i L →
          ∃! j, (j,L) ∈ report n T ∧ Same w i j L := by
  sorry

end OMA.S_mo_309877
