import OMAStatements.S_g_lz77_linear_pattern_matching
import Mathlib

-- Reduction g-lz77-linear-pattern-matching.R1
-- Credit: @iKzN with OpenAI Codex
-- The primary occurrence principle is classical. See e.g. ICALP 2025,
-- doi:10.4230/LIPIcs.ICALP.2025.88, on LZ77 phrase boundaries.
-- Here the parse need not be greedy, and the copy can overlap its source.

namespace OMA.R_g_lz77_linear_pattern_matching_R1

open OMA.S_g_lz77_linear_pattern_matching

/-- The newly copied block has a witness at its source in the text with
one fewer letter, even when the source reaches into the copy itself. -/
def H1 : Prop :=
  ∀ (t : List ℕ) (s n : ℕ), s < t.length →
    (copyFrom s (n + 1) t).drop t.length <+: (copyFrom s n t).drop s

/-- Decide the disjunction of local tests directly on the compressed input.
Keep at most m - 1 old letters. For back distance q let r = m - q
with truncated subtraction. Let b be the longest common suffix length
of P and its length-r prefix. When b < r, keep at most b new letters.
Otherwise keep at most m - 1. A literal contributes its single letter.
The windows specify a predicate. They need not be materialized. -/
def H2 : Prop :=
  ∃ (p : Program) (B : ℕ) (C : ℝ), 1 ≤ B ∧
    ∀ (ps : List Phrase) (P : List ℕ), Valid ps [] →
      let N := (encode ps P).length + (decode ps).length
      (∀ a ∈ encode ps P, a < 2 ^ (B * Nat.clog 2 (N + 2))) →
      ∃ v : Bool, run p (B * Nat.clog 2 (N + 2)) (encode ps P)
          ⌊C * ((ps.length + P.length + 1 : ℕ) : ℝ)⌋₊ (init (encode ps P).length) = some v ∧
        (v = true ↔ P = [] ∨ ∃ (l : List Phrase) (a : Phrase) (r : List Phrase),
          ps = l ++ a :: r ∧
          let t := decode l
          let d := P.length - 1
          let u := match a with
            | .lit c => t ++ [c]
            | .copy s n =>
              let r := P.length - (t.length - s)
              let b := Nat.findGreatest (fun j => P.drop (P.length - j) <:+ P.take r) r
              copyFrom s (min n (if b = r then d else b)) t
          P <:+: u.drop (t.length - d))

theorem copySize (t : List ℕ) (s n : ℕ) :
    (copyFrom s n t).length = t.length + n := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    rw [copyFrom, ih, List.length_append, List.length_singleton]
    omega

theorem copyLast (t : List ℕ) (s n : ℕ) :
    ∃ c, copyFrom s (n + 1) t = copyFrom s n t ++ [c] := by
  induction n generalizing t s with
  | zero => exact ⟨t.getD s 0, rfl⟩
  | succ n ih => exact ih (t ++ [t.getD s 0]) (s + 1)

/-- At the end of a copy of length j, the final min j r letters of a
matched pattern must also end at the source end, q positions earlier. -/
theorem alignment {P y : List ℕ} {a s j : ℕ}
    (hy : y.length = a + j) (hs : s < a)
    (last : P <:+ y) (src : y.drop a <:+ y.take (s + j)) :
    let r := P.length - (a - s)
    P.drop (P.length - min j r) <:+ P.take r := by
  intro r
  have hr : r ≤ P.length := Nat.sub_le _ _
  have ps : P.take r <:+ y.take (s + j) := by
    by_cases hz : r = 0
    · simp [hz]
    obtain ⟨l, hl⟩ := last
    have len := congrArg List.length hl
    rw [List.length_append] at len
    have eq : s + j = l.length + r := by unfold r at *; omega
    rw [← hl, eq, List.take_append, List.take_of_length_le (Nat.le_add_right l.length r),
      Nat.add_sub_cancel_left]
    exact List.suffix_append _ _
  have suff := (List.drop_suffix (P.length - min j r) P).trans last
  have bound : (P.drop (P.length - min j r)).length = min j r := by
    rw [List.length_drop]; omega
  have inside := List.suffix_of_suffix_length_le suff (List.drop_suffix a y)
    (by rw [bound, List.length_drop]; omega)
  exact List.suffix_of_suffix_length_le (inside.trans src) ps
    (by rw [bound, List.length_take]; omega)

theorem clip (h : H1) (t : List ℕ) (s : ℕ) (hs : s < t.length) (P : List ℕ) (n : ℕ) :
    let r := P.length - (t.length - s)
    let b := Nat.findGreatest (fun j => P.drop (P.length - j) <:+ P.take r) r
    let cap := if b = r then P.length - 1 else b
    P <:+: copyFrom s n t → P <:+: copyFrom s (min n cap) t := by
  intro r b cap
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n + 1 ≤ cap
    · rw [min_eq_left hn]
      exact id
    rw [show min (n + 1) cap = min n cap by omega]
    intro hp
    apply ih
    obtain ⟨c, hc⟩ := copyLast t s n
    rw [hc, List.infix_concat_iff] at hp
    rcases hp with last | earlier
    · rw [← hc] at last
      have shift := h t s n hs
      have sz : ((copyFrom s (n + 1) t).drop t.length).length = n + 1 := by
        rw [List.length_drop, copySize]; omega
      by_cases small : P.length ≤ n + 1
      · have inCopy := List.suffix_of_suffix_length_le last
          (List.drop_suffix t.length _) (by rwa [sz])
        exact (inCopy.isInfix.trans shift.isInfix).trans (List.drop_suffix _ _).isInfix
      have origin : (copyFrom s (n + 1) t).drop t.length <+:
          (copyFrom s (n + 1) t).drop s := by
        apply shift.trans
        rw [hc, List.drop_append_of_le_length (by rw [copySize]; omega)]
        exact List.prefix_append _ _
      have src : (copyFrom s (n + 1) t).drop t.length <:+
          (copyFrom s (n + 1) t).take (s + (n + 1)) := by
        have eq := List.prefix_iff_eq_take.mp origin
        rw [sz, List.take_drop] at eq
        rw [eq]
        exact List.drop_suffix _ _
      have low : min (n + 1) r ≤ b :=
        Nat.le_findGreatest (min_le_right _ _) (alignment (copySize t s (n + 1)) hs last src)
      have hi : b ≤ r := Nat.findGreatest_le _
      unfold cap at hn
      split at hn <;> omega
    · exact earlier

theorem copyPrefix (t : List ℕ) (s n k : ℕ) (hk : k ≤ n) :
    copyFrom s k t <+: copyFrom s n t := by
  induction k generalizing t s n with
  | zero =>
    rw [copyFrom]
    clear hk
    induction n generalizing t s with
    | zero => exact List.prefix_rfl
    | succ n ih =>
      rw [copyFrom]
      exact (List.prefix_append _ _).trans (ih _ _)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => rw [copyFrom, copyFrom]; exact ih _ _ _ (by omega)

theorem trim {t u P : List ℕ} (ht : t <+: u) (hp : P <:+: u) :
    P <:+: t ∨ P <:+: u.drop (t.length - (P.length - 1)) := by
  obtain ⟨l, r, he⟩ := hp
  by_cases small : (l ++ P).length ≤ t.length
  · have hl : l ++ P <+: u := ⟨r, he⟩
    exact Or.inl (List.infix_append_right.trans
      (List.prefix_of_prefix_length_le hl ht small).isInfix)
  · rw [List.length_append] at small
    right
    rw [← he, List.append_assoc, List.drop_append_of_le_length (by omega)]
    exact List.infix_append' _ _ _

theorem validSplit {l r : List Phrase} {t : List ℕ} (h : Valid (l ++ r) t) :
    Valid l t ∧ Valid r (l.foldl (fun x ph => match ph with
      | .lit c => x ++ [c]
      | .copy s n => copyFrom s n x) t) := by
  induction l generalizing t with
  | nil => exact ⟨trivial, h⟩
  | cons a l ih =>
    cases a with
    | lit c => exact ih h
    | copy s n =>
      obtain ⟨hs, hn, hv⟩ := h
      obtain ⟨hl, hr⟩ := ih hv
      exact ⟨⟨hs, hn, hl⟩, hr⟩

theorem decodeLast (l : List Phrase) (a : Phrase) :
    decode (l ++ [a]) = (match a with
      | .lit c => decode l ++ [c]
      | .copy s n => copyFrom s n (decode l)) := by
  cases a <;> simp [decode, List.foldl_append]

theorem decodePrefix (l r : List Phrase) : decode l <+: decode (l ++ r) := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r a ih =>
    rw [← List.append_assoc, decodeLast]
    apply ih.trans
    cases a with
    | lit c => exact List.prefix_append _ _
    | copy s n => exact copyPrefix _ _ _ 0 (Nat.zero_le n)

theorem main : H1 → H2 → type_of% @OMA.S_g_lz77_linear_pattern_matching.main := by
  rintro h ⟨p, B, C, hB, hm⟩
  refine ⟨p, B, C, hB, ?_⟩
  intro ps P hv N fit
  obtain ⟨v, runOk, hit⟩ := hm ps P hv fit
  refine ⟨v, runOk, hit.trans ?_⟩
  let d := P.length - 1
  let short := fun (l : List Phrase) (a : Phrase) => match a with
    | .lit c => decode l ++ [c]
    | .copy s n =>
      let r := P.length - ((decode l).length - s)
      let b := Nat.findGreatest (fun j => P.drop (P.length - j) <:+ P.take r) r
      copyFrom s (min n (if b = r then d else b)) (decode l)
  let window := fun l a => (short l a).drop ((decode l).length - d)
  change (P = [] ∨ ∃ l a r, ps = l ++ a :: r ∧ P <:+: window l a) ↔ P <:+: decode ps
  constructor
  · rintro (rfl | ⟨l, a, r, rfl, hw⟩)
    · exact List.nil_infix
    have hc : short l a <+: decode (l ++ [a]) := by
      rw [decodeLast]
      cases a with
      | lit c => exact List.prefix_rfl
      | copy s n => exact copyPrefix _ _ _ _ (min_le_left _ _)
    have full := hc.trans (decodePrefix (l ++ [a]) r)
    rw [List.append_assoc, List.singleton_append] at full
    exact (hw.trans (List.drop_suffix _ _).isInfix).trans full.isInfix
  · clear fit N runOk hit
    induction ps using List.reverseRecOn with
    | nil => exact fun hp => Or.inl (List.infix_nil.mp hp)
    | append_singleton l a ih =>
      intro hp
      obtain ⟨hl, ha⟩ := validSplit hv
      have loc : P <:+: short l a := by
        rw [decodeLast] at hp
        cases a with
        | lit c => exact hp
        | copy s n => exact clip h _ s ha.1 P n hp
      have old : decode l <+: short l a := by
        cases a with
        | lit c => exact List.prefix_append _ _
        | copy s n => exact copyPrefix _ _ _ 0 (Nat.zero_le _)
      rcases trim old loc with prev | here
      · rcases ih hl prev with empty | ⟨u, b, r, eq, hu⟩
        · exact Or.inl empty
        · exact Or.inr ⟨u, b, r ++ [a], by rw [eq, List.append_assoc, List.cons_append], hu⟩
      · exact Or.inr ⟨l, a, [], rfl, here⟩

end OMA.R_g_lz77_linear_pattern_matching_R1
