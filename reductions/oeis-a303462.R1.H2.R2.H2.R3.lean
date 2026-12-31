import OMAReductions.R_oeis_a303462_R1_H2_R2
import Mathlib

-- Reduction oeis-a303462.R1.H2.R2.H2.R3 of step oeis-a303462.R1.H2.R2.H2
-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon
-- Source: https://oeis.org/A303462
-- Parent board https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933
-- The eligibility, word, and greedy-step lemmas (`Fits`, `ext_iff`, `earlier`) adapt @Ho2ru's notes.
-- uses note #2662934
-- uses note #2662943
-- uses note #2662947
-- uses note #2662958

/-!
Parity-locked leading-digit and zero-interleaved reduction for one-digit descent (`R1.H2.R2.H2`).

Given a term `a n` with `10^k ≤ a n < 10^(k+1)` and `0 < a n % 10^k`:

* `H1` supplies the non-self-reference length bound `(Nat.digits 10 (a (p + 1))).length <
  (digitStr (fun i => a (i + 1)) p).length` for all `p ≥ 20`.
* `H2` supplies:
  1. one-digit descent for the first twenty terms `1 ≤ n ≤ 20`;
  2. unconditional appearance of all decimal repunits `c * (10^d - 1) / 9`;
  3. unconditional appearance of all even-length positive integers whose odd-indexed decimal digits
     are all `0`.
* `H3` restricts one-digit descent to `n = p + 1` (`p ≥ 20`) where:
  1. either start parity is even (`cut p % 2 = 0`) or leading digit is `1` (`a (p + 1) < 2 * 10^k`),
  2. `a (p + 1) % 10^k` is neither a decimal repunit nor an even-length odd-zero-digit integer, and
  3. `a (p + 1)` is not an even-length odd-zero-digit integer with leading digit `≥ 2`.

In `main`, when `p ≥ 20`, `cut p % 2 = 1`, and `2 * 10^k ≤ a (p + 1)`, replacing the leading digit
by `d₀ - 1` produces `y = a (p + 1) - 10^k < a (p + 1)` of the same decimal length and identical
digits at all positions `t ≥ 1`; because `cut p` is odd, every even absolute position in
`stream p ++ word y` misses digit `0`, while `H1` keeps `Erasure.next` inside `stream p`, so
`Fits (stream p) y` holds and greed forces `y` to appear strictly earlier (`j ≤ p`).
-/
namespace OMA.R_oeis_a303462_R1_H2_R2_H2_R3
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1

def H1 : Prop :=
  ∀ p : ℕ, 20 ≤ p →
    (Nat.digits 10 (a (p + 1))).length < (digitStr (fun i => a (i + 1)) p).length

def H2 : Prop :=
  (∀ n k : ℕ, 1 ≤ n → n ≤ 20 → 10 ^ k ≤ a n → a n < 10 ^ (k + 1) →
    0 < a n % 10 ^ k →
    ∃ j : ℕ, 1 ≤ j ∧ a j < a n ∧ a j % 10 ^ k = a n % 10 ^ k) ∧
  (∀ c d : ℕ, 1 ≤ c → c < 10 → 1 ≤ d → ∃ i ≥ 1, a i = c * (10 ^ d - 1) / 9) ∧
  (∀ m : ℕ, 1 ≤ m → (Nat.digits 10 m).length % 2 = 0 →
    (∀ t < (Nat.digits 10 m).length, t % 2 = 1 → (Nat.digits 10 m).reverse.getD t 0 = 0) →
    ∃ i ≥ 1, a i = m)

def H3 : Prop :=
  ∀ p k : ℕ, 20 ≤ p → 10 ^ k ≤ a (p + 1) → a (p + 1) < 10 ^ (k + 1) →
    0 < a (p + 1) % 10 ^ k →
    ((digitStr (fun i => a (i + 1)) p).length % 2 = 0 ∨ a (p + 1) < 2 * 10 ^ k) →
    (∀ c d : ℕ, 1 ≤ c → c < 10 → 1 ≤ d → a (p + 1) % 10 ^ k ≠ c * (10 ^ d - 1) / 9) →
    ¬((Nat.digits 10 (a (p + 1) % 10 ^ k)).length % 2 = 0 ∧
      ∀ t < (Nat.digits 10 (a (p + 1) % 10 ^ k)).length, t % 2 = 1 →
        (Nat.digits 10 (a (p + 1) % 10 ^ k)).reverse.getD t 0 = 0) →
    ¬((Nat.digits 10 (a (p + 1))).length % 2 = 0 ∧ 2 * 10 ^ k ≤ a (p + 1) ∧
      ∀ t < (Nat.digits 10 (a (p + 1))).length, t % 2 = 1 →
        (Nat.digits 10 (a (p + 1))).reverse.getD t 0 = 0) →
    ∃ j : ℕ, 1 ≤ j ∧ a j < a (p + 1) ∧ a j % 10 ^ k = a (p + 1) % 10 ^ k

section

private def word (m : ℕ) := (Nat.digits 10 m).reverse
private def tape (l : List ℕ) := (l.map word).flatten
private def next (s : List ℕ) :=
  if 0 < s.length ∧ s.length % 2 = 0 then s.getD (s.length / 2) 0 else 1
private def Basic (l : List ℕ) := l.Nodup ∧ (∀ m ∈ l, 0 < m) ∧ SelfSimilar (tape l)
private def Good (l : List ℕ) := Basic l ∧ next (tape l) ≠ 0
private def Fits (s : List ℕ) (m : ℕ) : Prop :=
  SelfSimilar (s ++ word m) ∧ next (s ++ word m) ≠ 0
private def Fresh (l : List ℕ) (m : ℕ) : Prop := 0 < m ∧ m ∉ l ∧ Fits (tape l) m

private lemma tape_add (l r : List ℕ) : tape (l ++ r) = tape l ++ tape r := by
  simp [tape]

private lemma tape_single (m : ℕ) : tape [m] = word m := by
  simp [tape]

private lemma tape_mem {l : List ℕ} {x : ℕ} (h : x ∈ tape l) : x < 10 := by
  obtain ⟨u, hu, hx⟩ := List.mem_flatten.mp h
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hu
  exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)

private lemma size {l : List ℕ} {m : ℕ} (h : m ∈ l) : (word m).length ≤ (tape l).length := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h
  simp [tape]; omega

private lemma lead {n : ℕ} (h : 0 < n) : (word n).getD 0 0 ≠ 0 := by
  have he : (Nat.digits 10 n) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h.ne'
  have hne : word n ≠ [] := by simpa [word] using he
  rw [List.getD_eq_getElem _ _ (List.length_pos_iff.mpr hne)]
  simpa [word, List.getElem_reverse, List.getLast_eq_getElem] using Nat.getLast_digit_ne_zero 10 h.ne'

private lemma headsize {n : ℕ} (h : 0 < n) : 0 < (word n).length := by
  exact List.length_pos_iff.mpr (by simpa [word] using (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr h.ne')

private lemma encode {d : ℕ} {r : List ℕ} (h : d ≠ 0) (hd : ∀ c ∈ d :: r, c < 10) :
    ∃ n, 0 < n ∧ word n = d :: r := by
  let n := Nat.ofDigits 10 (d :: r).reverse
  have he : word n = d :: r := by
    unfold word n
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun x hx => hd x (List.mem_reverse.mp hx))
      (by intro hv; rw [List.getLast_reverse]; exact h), List.reverse_reverse]
  exact ⟨n, Nat.pos_of_ne_zero (fun z => by rw [z] at he; simp [word] at he), he⟩

private lemma next_lt {s : List ℕ} (h : ∀ d ∈ s, d < 10) : next s < 10 := by
  unfold next
  split
  · have hi : s.length / 2 < s.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · decide

private lemma fill_one {s : List ℕ} (h : SelfSimilar s) : SelfSimilar (s ++ [next s]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hl : 2 * i < s.length
  · rw [List.getD_append _ _ _ _ hl, List.getD_append _ _ _ _ (show i < s.length by omega)]
    exact h i hl
  by_cases hz : i = 0
  · simp [hz]
  have e : 2 * i = s.length := by omega
  rw [e, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
    List.getD_append _ _ _ _ (show i < s.length by omega)]
  unfold next
  rw [if_pos (by omega), show s.length / 2 = i by omega]

private lemma fill_more (k : ℕ) {s : List ℕ} (h : SelfSimilar s) (d : ∀ x ∈ s, x < 10) :
    ∃ r : List ℕ, r.length = k ∧ (∀ x ∈ r, x < 10) ∧ SelfSimilar (s ++ r) := by
  induction k generalizing s with
  | zero => exact ⟨[], rfl, by simp, by simpa using h⟩
  | succ k ih =>
    have hd := next_lt d
    obtain ⟨r, hl, hr, hs⟩ := ih (fill_one h) (by simpa [or_imp, forall_and] using And.intro d hd)
    exact ⟨next s :: r, by simp [hl], by simpa using And.intro hd hr, by simpa using hs⟩

private lemma grow {l : List ℕ} (h : Good l) : ∃ m, Good (l ++ [m]) := by
  let s := tape l
  have d : ∀ x ∈ s, x < 10 := fun _ hx => tape_mem hx
  have hd := next_lt d
  obtain ⟨r, hl, hr, hs⟩ := fill_more s.length (fill_one h.1.2.2)
    (by change ∀ x ∈ s ++ [next s], x < 10; simpa [or_imp, forall_and] using And.intro d hd)
  obtain ⟨m, hm, hw⟩ := encode (r := r) h.2 (by simpa using And.intro hd hr)
  have H : tape (l ++ [m]) = (s ++ [next s]) ++ r := by simp [hw, s, tape_add, tape_single]
  refine ⟨m, ⟨?_, ?_, by rw [H]; exact hs⟩, ?_⟩
  · refine List.nodup_append.mpr ⟨h.1.1, by simp, ?_⟩
    intro x hx y hy he
    have e : y = m := by simpa using hy
    have hm' : m ∈ l := by rwa [← e, ← he]
    have le := size hm'
    rw [hw, List.length_cons, hl] at le
    exact Nat.not_succ_le_self _ le
  · simpa [or_imp, forall_and] using And.intro h.1.2.1 hm
  · rw [H]
    have hj : ((s ++ [next s]) ++ r).length = 2 * s.length + 1 := by simp [hl]; omega
    rw [next, if_neg (by rw [hj]; omega)]
    decide

private def seg (f : ℕ → ℕ) (n : ℕ) := (List.range n).map f

private lemma seglen (f : ℕ → ℕ) (n : ℕ) : (seg f n).length = n := by simp [seg]

private lemma atSeg (f : ℕ → ℕ) {n i : ℕ} (hi : i < n) : (seg f n).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (show i < (seg f n).length by rw [seglen]; exact hi)]
  simp [seg]

private lemma str_eq (f : ℕ → ℕ) (n : ℕ) : digitStr f n = tape (seg f n) := by
  simp [digitStr, tape, seg, word, Function.comp_def]

private lemma fixed_seg {l : List ℕ} {f : ℕ → ℕ} (h : ∀ i < l.length, f i = l.getD i 0) :
    seg f l.length = l := by
  apply List.ext_getElem (seglen f l.length)
  intro i h1 h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, atSeg _ h2, h i h2]

private lemma basic_prefix {u v : List ℕ} (p : u <+: v) (h : Basic v) : Basic u := by
  refine ⟨p.nodup h.1, fun x hx => h.2.1 x (p.subset hx), ?_⟩
  obtain ⟨w, rfl⟩ := p
  intro i hi
  have e := h.2.2 i (by rw [tape_add, List.length_append]; omega)
  rw [tape_add, List.getD_append _ _ _ _ hi,
    List.getD_append _ _ _ _ (show i < (tape u).length by omega)] at e
  exact e

private lemma basic_seg {f : ℕ → ℕ} (h : Valid f) (k : ℕ) : Basic (seg f k) := by
  refine ⟨List.nodup_range.map h.1, ?_, by rw [← str_eq]; exact h.2.2 k⟩
  intro m hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  exact h.2.1 i

private lemma needs {l : List ℕ} (h : Extendable l) : Good l := by
  obtain ⟨f, hf, hl⟩ := h
  have ha := basic_seg hf l.length
  rw [fixed_seg hl] at ha
  refine ⟨ha, ?_⟩
  let n := f l.length
  have hn := hf.2.1 l.length
  have w : SelfSimilar (tape l ++ word n) := by
    have z := (basic_seg hf (l.length + 1)).2.2
    rw [show seg f (l.length + 1) = seg f l.length ++ [n] by simp [seg, List.range_succ, n],
      fixed_seg hl, tape_add, tape_single] at z
    exact z
  unfold next
  split
  · rename_i h'
    have e : 2 * ((tape l).length / 2) = (tape l).length := by omega
    have he := w ((tape l).length / 2) (by
      rw [List.length_append, e]
      exact Nat.lt_add_of_pos_right (headsize hn))
    rw [e, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
      List.getD_append _ _ _ _ (show (tape l).length / 2 < (tape l).length by omega)] at he
    exact he ▸ lead hn
  · decide

private noncomputable def growAt (l : {l // Good l}) : {l // Good l} :=
  ⟨l.val ++ [(grow l.property).choose], (grow l.property).choose_spec⟩

private lemma ext_iff (l : List ℕ) : Extendable l ↔ Good l := by
  refine ⟨needs, fun h => ?_⟩
  let L (n : ℕ) := (growAt^[n] ⟨l, h⟩).val
  have st (n : ℕ) : L (n + 1) = L n ++ [(grow (growAt^[n] ⟨l, h⟩).property).choose] := by
    simp only [L, Function.iterate_succ_apply', growAt]
  have lg (n : ℕ) : (L n).length = l.length + n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [st, List.length_append, List.length_singleton, ih, Nat.add_assoc]
  have pre {n m : ℕ} (e : n ≤ m) : L n <+: L m := by
    induction m, e using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ m _ ih => rw [st]; exact ih.trans (List.prefix_append _ _)
  let f (i : ℕ) := (L (i + 1)).getD i 0
  have matchL (i n : ℕ) (hi : i < (L n).length) : f i = (L n).getD i 0 := by
    have mono {x y : ℕ} (hu : i < (L x).length) (xy : x ≤ y) :
        (L x).getD i 0 = (L y).getD i 0 := by
      obtain ⟨w, hw⟩ := pre xy
      rw [← hw, List.getD_append _ _ _ _ hu]
    unfold f
    rcases le_total (i + 1) n with e | e
    · exact mono (by rw [lg]; omega) e
    · exact (mono hi e).symm
  have all (n : ℕ) : Basic (seg f n) := by
    have g : Good (L n) := (growAt^[n] ⟨l, h⟩).property
    apply basic_prefix _ g.1
    conv_rhs => rw [← fixed_seg (f := f) (l := L n) (fun i hi => matchL i n hi)]
    have r : ∀ m, n ≤ m → List.range n <+: List.range m := by
      intro m e
      induction m, e using Nat.le_induction with
      | base => exact List.prefix_rfl
      | succ m _ ih => rw [List.range_succ]; exact ih.trans (List.prefix_append _ _)
    exact (r _ (by rw [lg]; omega)).map f
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun i hi => matchL i 0 hi⟩
  · intro i j e
    let n := i + j + 1
    have hi : i < n := by unfold n; omega
    have hj : j < n := by unfold n; omega
    rw [← atSeg f hi, ← atSeg f hj, List.getD_eq_getElem _ _ (by rw [seglen]; exact hi),
      List.getD_eq_getElem _ _ (by rw [seglen]; exact hj)] at e
    exact (all n).1.getElem_inj_iff.mp e
  · intro i
    exact (all (i + 1)).2.1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  · intro n
    rw [str_eq]
    exact (all n).2.2

private lemma allowed {l : List ℕ} (h : Good l) (m : ℕ) :
    Extendable (l ++ [m]) ↔ Fresh l m := by
  rw [ext_iff]
  simp only [Good, Basic, List.nodup_append_comm (l₁ := l) (l₂ := [m]), List.singleton_append,
    List.nodup_cons, List.mem_append, List.mem_singleton, tape_add, tape_single,
    h.1.1, Fresh, Fits, and_true]
  constructor
  · rintro ⟨⟨hn, hp, hs⟩, hg⟩
    exact ⟨hp m (.inr rfl), hn, hs, hg⟩
  · rintro ⟨hp, hn, hs, hg⟩
    exact ⟨⟨hn, by rintro x (hx | rfl); exact h.1.2.1 _ hx; exact hp, hs⟩, hg⟩

private lemma good (k : ℕ) : Good (terms k) := by
  induction k with
  | zero =>
    change Good []
    simp [Good, Basic, tape, SelfSimilar, next]
  | succ k ih =>
    obtain ⟨x, hx⟩ := grow ih
    rw [terms]
    exact (ext_iff _).mp (Nat.sInf_mem (s := {m | Extendable (terms k ++ [m])})
      ⟨x, (ext_iff _).mpr hx⟩)

private lemma unroll (k : ℕ) :
    a (k + 1) = sInf {m | Extendable (terms k ++ [m])} := by
  unfold a
  rw [terms, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

private lemma step (k : ℕ) : IsLeast {m | Fresh (terms k) m} (a (k + 1)) := by
  rw [unroll]
  have e : {m | Fresh (terms k) m} = {m | Extendable (terms k ++ [m])} :=
    Set.ext fun _ => (allowed (good k) _).symm
  rw [e]
  obtain ⟨m, hm⟩ := grow (good k)
  exact ⟨Nat.sInf_mem ⟨m, (ext_iff _).mpr hm⟩, fun _ h => Nat.sInf_le h⟩

private lemma earlier {m k : ℕ} (hp : 0 < m) (hf : Fits (tape (terms k)) m) (h : m < a (k + 1)) :
    m ∈ terms k := by
  by_contra hn
  exact (not_le.mpr h) ((step k).2 (show Fresh _ _ from ⟨hp, hn, hf⟩))

private lemma seg_a_eq_terms (k : ℕ) : seg (fun i => a (i + 1)) k = terms k := by
  apply List.ext_getElem
  · rw [seglen, terms_length]
  · intro i h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2,
      atSeg _ (by rwa [seglen] at h1)]
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) (by rw [terms_length] at h2; omega)
    simpa only [Nat.add_sub_cancel] using eq.symm

private lemma digitStr_a_eq_tape (k : ℕ) :
    digitStr (fun i => a (i + 1)) k = tape (terms k) := by
  rw [str_eq, seg_a_eq_terms]

private lemma terms_succ_eq (k : ℕ) : terms (k + 1) = terms k ++ [a (k + 1)] := by
  rw [terms, unroll]

private lemma digits_getElem_eq (t : ℕ) :
    ∀ x : ℕ, (ht : t < (Nat.digits 10 x).length) → (Nat.digits 10 x)[t] = (x / 10 ^ t) % 10 := by
  induction t with
  | zero =>
    intro x ht
    have hx : x ≠ 0 := by intro h; subst h; simp at ht
    simp [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx)]
  | succ t ih =>
    intro x ht
    have hx : x ≠ 0 := by intro h; subst h; simp at ht
    have hdef := Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx)
    have ht' : t < (Nat.digits 10 (x / 10)).length := by
      rw [hdef, List.length_cons] at ht; omega
    have hstep : (Nat.digits 10 x)[t + 1]'ht = (Nat.digits 10 (x / 10))[t]'ht' := by
      simp only [hdef, List.getElem_cons_succ]
    rw [hstep, ih (x / 10) ht', Nat.div_div_eq_div_mul, ← pow_succ']

private lemma word_length_eq_succ {x k : ℕ} (hlo : 10 ^ k ≤ x) (hhi : x < 10 ^ (k + 1)) :
    (word x).length = k + 1 := by
  have hpow_pos : 0 < 10 ^ k := by positivity
  have hx : x ≠ 0 := by omega
  have hlen : (word x).length = (Nat.digits 10 x).length := by unfold word; rw [List.length_reverse]
  rw [hlen]
  have hlog := Nat.length_digits 10 x (by decide) hx
  have h1 : k ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) hlo
  have h2 : Nat.log 10 x < k + 1 := Nat.log_lt_of_lt_pow hx hhi
  omega

private lemma word_replace_lead {x k c : ℕ} (hlo : 10 ^ k ≤ x) (hhi : x < 10 ^ (k + 1))
    (hc1 : 1 ≤ c) (hc9 : c < 10) :
    let m := c * 10 ^ k + x % 10 ^ k
    10 ^ k ≤ m ∧ m < 10 ^ (k + 1) ∧ (word m).length = k + 1 ∧ (word x).length = k + 1 ∧
      ∀ t : ℕ, 1 ≤ t → t < k + 1 → (word m).getD t 0 = (word x).getD t 0 := by
  intro m
  have hpow : 0 < 10 ^ k := by positivity
  have hrem : x % 10 ^ k < 10 ^ k := Nat.mod_lt _ hpow
  have hmlo : 10 ^ k ≤ m := by
    have : 1 * 10 ^ k ≤ c * 10 ^ k := Nat.mul_le_mul_right _ hc1
    dsimp [m]; omega
  have hmhi : m < 10 ^ (k + 1) := by
    have : c * 10 ^ k ≤ 9 * 10 ^ k := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ']
    dsimp [m]; omega
  have hmlen : (word m).length = k + 1 := word_length_eq_succ hmlo hmhi
  have hxlen : (word x).length = k + 1 := word_length_eq_succ hlo hhi
  refine ⟨hmlo, hmhi, hmlen, hxlen, ?_⟩
  intro t ht1 htk
  have hmt : t < (Nat.digits 10 m).reverse.length := by simpa only [word] using (show t < (word m).length by omega)
  have hxt : t < (Nat.digits 10 x).reverse.length := by simpa only [word] using (show t < (word x).length by omega)
  have hdm : (Nat.digits 10 m).length = k + 1 := by
    simpa only [word, List.length_reverse] using hmlen
  have hdx : (Nat.digits 10 x).length = k + 1 := by
    simpa only [word, List.length_reverse] using hxlen
  unfold word
  rw [List.getD_eq_getElem _ _ hmt, List.getD_eq_getElem _ _ hxt,
    List.getElem_reverse, List.getElem_reverse]
  have hstep_m : (Nat.digits 10 m)[(Nat.digits 10 m).length - 1 - t]'(by omega) =
      (Nat.digits 10 m)[k - t]'(by omega) := by congr 1; omega
  have hstep_x : (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - t]'(by omega) =
      (Nat.digits 10 x)[k - t]'(by omega) := by congr 1; omega
  rw [hstep_m, hstep_x, digits_getElem_eq (k - t) m (by omega),
    digits_getElem_eq (k - t) x (by omega)]
  have hm_mod : m % 10 ^ k = x % 10 ^ k := by
    dsimp [m]
    rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
  have hdvd : 10 ^ (k - t + 1) ∣ 10 ^ k := Nat.pow_dvd_pow 10 (by omega)
  have hmod_small : m % 10 ^ (k - t + 1) = x % 10 ^ (k - t + 1) := by
    rw [← Nat.mod_mod_of_dvd m hdvd, hm_mod, Nat.mod_mod_of_dvd x hdvd]
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ, hmod_small]

private lemma odd_cut_lead_ge_two_descent (h1 : H1) {p k : ℕ} (hp20 : 20 ≤ p)
    (hlo : 10 ^ k ≤ a (p + 1)) (hhi : a (p + 1) < 10 ^ (k + 1))
    (hodd : (tape (terms p)).length % 2 = 1) (h2 : 2 * 10 ^ k ≤ a (p + 1)) :
    ∃ j : ℕ, 1 ≤ j ∧ a j < a (p + 1) ∧ a j % 10 ^ k = a (p + 1) % 10 ^ k := by
  have hpow : 0 < 10 ^ k := by positivity
  let q := a (p + 1) / 10 ^ k
  have hq2 : 2 ≤ q := by
    dsimp [q]
    exact (Nat.le_div_iff_mul_le hpow).mpr h2
  have hq10 : q < 10 := by
    dsimp [q]
    exact (Nat.div_lt_iff_lt_mul hpow).mpr (by rw [pow_succ'] at hhi; exact hhi)
  let c := q - 1
  have hc1 : 1 ≤ c := by omega
  have hc9 : c < 10 := by omega
  let y := c * 10 ^ k + a (p + 1) % 10 ^ k
  obtain ⟨hylo, _, hylen, hxlen, hyget⟩ := word_replace_lead hlo hhi hc1 hc9
  have hy_pos : 0 < y := by omega
  have hdiv_mod : q * 10 ^ k + a (p + 1) % 10 ^ k = a (p + 1) := by
    dsimp [q]
    rw [mul_comm]
    exact Nat.div_add_mod (a (p + 1)) (10 ^ k)
  have hy_lt : y < a (p + 1) := by
    have hq_eq : c * 10 ^ k + 10 ^ k = q * 10 ^ k := by
      have : q = c + 1 := by omega
      rw [this, add_mul, one_mul]
    dsimp [y]
    omega
  have hy_mod : y % 10 ^ k = a (p + 1) % 10 ^ k := by
    dsimp [y]
    rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
  have hroom : (word (a (p + 1))).length < (tape (terms p)).length := by
    have hlt := h1 p hp20
    rw [digitStr_a_eq_tape] at hlt
    simpa only [word, List.length_reverse] using hlt
  have hstep_tape : tape (terms (p + 1)) = tape (terms p) ++ word (a (p + 1)) := by
    rw [terms_succ_eq, tape_add, tape_single]
  have hfits : Fits (tape (terms p)) y := by
    have hlen_y_eq : (word y).length = (word (a (p + 1))).length := by rw [hylen, hxlen]
    constructor
    · intro r hr
      rw [List.length_append] at hr
      have hrm : r < (tape (terms p)).length := by omega
      have hW_fits := (good (p + 1)).1.2.2 r (by
        rw [hstep_tape, List.length_append, ← hlen_y_eq]; exact hr)
      rw [hstep_tape, List.getD_append _ _ _ r hrm] at hW_fits
      rw [List.getD_append _ _ _ r hrm]
      by_cases h2r : 2 * r < (tape (terms p)).length
      · rw [List.getD_append _ _ _ _ h2r]
        rwa [List.getD_append _ _ _ _ h2r] at hW_fits
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [List.getD_append_right _ _ _ _ (by omega)] at hW_fits
        have hpos_idx : 1 ≤ 2 * r - (tape (terms p)).length := by omega
        have hlt_idx : 2 * r - (tape (terms p)).length < k + 1 := by omega
        rw [hyget _ hpos_idx hlt_idx]
        exact hW_fits
    · unfold next
      by_cases hne : 0 < (tape (terms p) ++ word y).length ∧ (tape (terms p) ++ word y).length % 2 = 0
      · rw [if_pos hne]
        rw [List.length_append] at hne ⊢
        have hlt : ((tape (terms p)).length + (word y).length) / 2 < (tape (terms p)).length := by
          omega
        rw [List.getD_append _ _ _ _ hlt]
        have hnext := (good (p + 1)).2
        unfold next at hnext
        have hlen_s : (tape (terms (p + 1))).length = (tape (terms p)).length + (word y).length := by
          rw [hstep_tape, List.length_append, ← hlen_y_eq]
        rw [hlen_s, if_pos hne, hstep_tape, List.getD_append _ _ _ _ hlt] at hnext
        exact hnext
      · rw [if_neg hne]; decide
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hy_pos hfits hy_lt)
  have hi_lt : i < p := by rwa [terms_length] at hi
  have ha_eq : a (i + 1) = y := by
    have eq := terms_getD_eq_a (n := i + 1) (N := p) (by omega) (by omega)
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  exact ⟨i + 1, by omega, by rw [ha_eq]; exact hy_lt, by rw [ha_eq]; exact hy_mod⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a303462_R1_H2_R2.H2 := by
  intro h1 h2 h3 n k hn hlo hhi hrem
  by_cases hn20 : n ≤ 20
  · exact h2.1 n k hn hn20 hlo hhi hrem
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have hp20 : 20 ≤ p := by omega
  let r := a (p + 1) % 10 ^ k
  have hr_lt : r < 10 ^ k := Nat.mod_lt _ (by positivity)
  have hr_mod : r % 10 ^ k = r := Nat.mod_eq_of_lt hr_lt
  by_cases hrep : ∃ c d : ℕ, 1 ≤ c ∧ c < 10 ∧ 1 ≤ d ∧ r = c * (10 ^ d - 1) / 9
  · obtain ⟨c, d, hc1, hc9, hd, hr_eq⟩ := hrep
    obtain ⟨i, hi, hai⟩ := h2.2.1 c d hc1 hc9 hd
    exact ⟨i, hi, by rw [hai, ← hr_eq]; omega, by rw [hai, ← hr_eq]; exact hr_mod⟩
  by_cases hzero_r : (Nat.digits 10 r).length % 2 = 0 ∧
      ∀ t < (Nat.digits 10 r).length, t % 2 = 1 → (Nat.digits 10 r).reverse.getD t 0 = 0
  · obtain ⟨i, hi, hai⟩ := h2.2.2 r hrem hzero_r.1 hzero_r.2
    exact ⟨i, hi, by rw [hai]; omega, by rw [hai]; exact hr_mod⟩
  by_cases hzero_a : (Nat.digits 10 (a (p + 1))).length % 2 = 0 ∧ 2 * 10 ^ k ≤ a (p + 1) ∧
      ∀ t < (Nat.digits 10 (a (p + 1))).length, t % 2 = 1 →
        (Nat.digits 10 (a (p + 1))).reverse.getD t 0 = 0
  · let m := 1 * 10 ^ k + r
    obtain ⟨hmlo, _, hmlen, hxlen, hmget⟩ := word_replace_lead hlo hhi (c := 1) le_rfl (by decide)
    have hm_pos : 1 ≤ m := by have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide); dsimp [m]; omega
    have hm_lt : m < a (p + 1) := by dsimp [m]; omega
    have hm_mod : m % 10 ^ k = r := by
      dsimp [m]; rw [Nat.mul_add_mod_self_right, hr_mod]
    have hdm : (Nat.digits 10 m).length = k + 1 := by
      simpa only [word, List.length_reverse] using hmlen
    have hdx : (Nat.digits 10 (a (p + 1))).length = k + 1 := by
      simpa only [word, List.length_reverse] using hxlen
    have hm_even : (Nat.digits 10 m).length % 2 = 0 := by rw [hdm, ← hdx]; exact hzero_a.1
    have hm_odd_zero : ∀ t < (Nat.digits 10 m).length, t % 2 = 1 →
        (Nat.digits 10 m).reverse.getD t 0 = 0 := by
      intro t ht hodd_t
      have ht1 : 1 ≤ t := by omega
      have htk : t < k + 1 := by omega
      change (word m).getD t 0 = 0
      rw [hmget t ht1 htk]
      exact hzero_a.2.2 t (by omega) hodd_t
    obtain ⟨i, hi, hai⟩ := h2.2.2 m hm_pos hm_even hm_odd_zero
    exact ⟨i, hi, by rw [hai]; exact hm_lt, by rw [hai]; exact hm_mod⟩
  by_cases hpar_or : (digitStr (fun i => a (i + 1)) p).length % 2 = 0 ∨ a (p + 1) < 2 * 10 ^ k
  · push Not at hrep
    exact h3 p k hp20 hlo hhi hrem hpar_or hrep hzero_r hzero_a
  · have hodd_cut : (tape (terms p)).length % 2 = 1 := by
      rw [← digitStr_a_eq_tape]
      have : (digitStr (fun i => a (i + 1)) p).length % 2 ≠ 0 := fun h => hpar_or (.inl h)
      omega
    have h2_ge : 2 * 10 ^ k ≤ a (p + 1) := by
      have : ¬ a (p + 1) < 2 * 10 ^ k := fun h => hpar_or (.inr h)
      omega
    exact odd_cut_lead_ge_two_descent h1 hp20 hlo hhi hodd_cut h2_ge

end

end OMA.R_oeis_a303462_R1_H2_R2_H2_R3
