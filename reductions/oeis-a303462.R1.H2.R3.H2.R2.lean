import OMAReductions.R_oeis_a303462_R1_H2_R3
import Mathlib

-- Reduction oeis-a303462.R1.H2.R3.H2.R2 of step oeis-a303462.R1.H2.R3.H2
-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon
-- Source: https://oeis.org/A303462
-- Parent board https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933
-- The eligibility, word, and greedy-step lemmas (`Fits`, `ext_iff`, `earlier`) adapt @Ho2ru's notes.
-- uses note #2662934
-- uses note #2662943
-- uses note #2662947
-- uses note #2662958

/-!
Parity-locked minimal-prefix reduction for ordered affine branches (R1.H2.R3.H2).

Given an infinite ordered affine branch `a (k n + 1) = T^[n] u` with `0 < u < b` and
`T x = 10^|digits 10 b| * x + b`:

* `H1` supplies the non-self-reference length bound `(Nat.digits 10 (a (p + 1))).length <
  (digitStr (fun i => a (i + 1)) p).length` for all `p ≥ 20`.
* `H2` supplies unconditional appearance of all decimal repunits `c * (10^d - 1) / 9`
  and all even-length positive integers whose odd-indexed decimal digits are all `0`.
* `H3` restricts descent on ordered affine branches to steps `b` outside both families in `H2`
  and prefixes `u` that are either powers of `10` (`evenMin ∧ oddMin`) or one-parity-minimal
  with constant start parity `cut (k n) % 2` for all `n ≥ 20`.

In `main`, whenever a non-minimal digit `j` of `u` sits at a free (odd) absolute tape position
at step `k n` (`n ≥ 20`), decrementing digit `j` by `1` preserves decimal length and all forced
digits, keeps `Erasure.next` unchanged by `H1`, and yields `y < u` with `T^[n] y < a (k n + 1)`
fitting `stream (k n)`, forcing `T^[n] y` to appear earlier by greed.
-/
namespace OMA.R_oeis_a303462_R1_H2_R3_H2_R2
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1

def H1 : Prop :=
  ∀ p : ℕ, 20 ≤ p →
    (Nat.digits 10 (a (p + 1))).length < (digitStr (fun i => a (i + 1)) p).length

def H2 : Prop :=
  (∀ c d : ℕ, 1 ≤ c → c < 10 → 1 ≤ d → ∃ i ≥ 1, a i = c * (10 ^ d - 1) / 9) ∧
  (∀ m : ℕ, 1 ≤ m → (Nat.digits 10 m).length % 2 = 0 →
    (∀ t < (Nat.digits 10 m).length, t % 2 = 1 → (Nat.digits 10 m).reverse.getD t 0 = 0) →
    ∃ i ≥ 1, a i = m)

def H3 : Prop :=
  ∀ u b : ℕ, 0 < u → u < b →
    (∀ c d : ℕ, 1 ≤ c → c < 10 → 1 ≤ d → b ≠ c * (10 ^ d - 1) / 9) →
    ¬((Nat.digits 10 b).length % 2 = 0 ∧
      ∀ t < (Nat.digits 10 b).length, t % 2 = 1 → (Nat.digits 10 b).reverse.getD t 0 = 0) →
    let T : ℕ → ℕ := fun x => 10 ^ (Nat.digits 10 b).length * x + b
    let w := (Nat.digits 10 u).reverse
    let evenMin := w.getD 0 0 = 1 ∧ ∀ j : ℕ, 1 ≤ j → 2 * j < w.length → w.getD (2 * j) 0 = 0
    let oddMin := ∀ j : ℕ, 2 * j + 1 < w.length → w.getD (2 * j + 1) 0 = 0
    (∃ k : ℕ → ℕ, StrictMono k ∧ (∀ n, a (k n + 1) = T^[n] u) ∧
      ((evenMin ∧ oddMin) ∨
       (oddMin ∧ ∀ n ≥ 20, (digitStr (fun i => a (i + 1)) (k n)).length % 2 = 0) ∨
       (evenMin ∧ ∀ n ≥ 20, (digitStr (fun i => a (i + 1)) (k n)).length % 2 = 1))) →
    ∃ n : ℕ, 0 < n ∧ ∃ y < u, ∃ i : ℕ, a (i + 1) = T^[n] y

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

private lemma word_append_pow (x z : ℕ) :
    word (10 ^ (word z).length * x + z) = word x ++ word z := by
  unfold word
  rw [List.length_reverse, Nat.add_comm, ← Nat.digits_append_digits (by decide : 0 < 10),
    List.reverse_append]

private lemma iter_pos {u b : ℕ} (hu : 0 < u) (hb : 0 < b) (n : ℕ) :
    0 < (fun x => 10 ^ (Nat.digits 10 b).length * x + b)^[n] u := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    omega

private lemma iter_strictMono (b : ℕ) (n : ℕ) :
    StrictMono (fun x => 10 ^ (Nat.digits 10 b).length * x + b)^[n] := by
  have hs : StrictMono (fun x => 10 ^ (Nat.digits 10 b).length * x + b) := by
    intro x y hxy
    have hp : 0 < 10 ^ (Nat.digits 10 b).length := by positivity
    have := Nat.mul_lt_mul_of_pos_left hxy hp
    dsimp only; omega
  exact hs.iterate n

private lemma iter_word (u b n : ℕ) :
    word ((fun x => 10 ^ (Nat.digits 10 b).length * x + b)^[n] u) =
      word u ++ (List.replicate n (word b)).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hlen : (Nat.digits 10 b).length = (word b).length := by unfold word; simp
    have hw := word_append_pow ((fun x => 10 ^ (Nat.digits 10 b).length * x + b)^[n] u) b
    rw [← hlen] at hw
    rw [hw, ih, List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc]

private lemma ofDigits_set_sub_one (l : List ℕ) (k : ℕ) (hk : k < l.length)
    (hpos : 1 ≤ l[k]) :
    Nat.ofDigits 10 (l.set k (l[k] - 1)) < Nat.ofDigits 10 l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons d t ih =>
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, Nat.ofDigits_cons] at hpos ⊢
      omega
    | succ k' =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, Nat.ofDigits_cons] at hpos ⊢
      have hk' : k' < t.length := by simp at hk; omega
      have hlt := ih k' hk' hpos
      omega

private lemma reverse_set_eq {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) (x : α) :
    (l.set j x).reverse = l.reverse.set (l.length - 1 - j) x := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_reverse, List.length_set, List.getElem_set]
    by_cases h : j = l.length - 1 - i
    · have h2 : l.length - 1 - j = i := by simp at hi1; omega
      rw [if_pos h, if_pos h2]
    · have h2 : l.length - 1 - j ≠ i := by simp at hi1; omega
      rw [if_neg h, if_neg h2]

private lemma dec_digit_exists {u j : ℕ} (hu : 0 < u) (hj : j < (word u).length)
    (hdec : (j = 0 ∧ 2 ≤ (word u).getD 0 0) ∨ (1 ≤ j ∧ 1 ≤ (word u).getD j 0)) :
    ∃ y < u, 0 < y ∧ (word y).length = (word u).length ∧
      ∀ t < (word u).length, t ≠ j → (word y).getD t 0 = (word u).getD t 0 := by
  let w := (word u).set j ((word u).getD j 0 - 1)
  have hw_len : w.length = (word u).length := List.length_set
  have hw_pos : 0 < w.length := by rw [hw_len]; exact headsize hu
  have hwu_lt : ∀ x ∈ word u, x < 10 := fun x hx => by
    unfold word at hx
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hx)
  have hw_lt : ∀ x ∈ w, x < 10 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    dsimp [w] at hi ⊢
    rw [List.getElem_set]
    split
    · have hd_lt : (word u).getD j 0 < 10 := by
        rw [List.getD_eq_getElem _ _ hj]; exact hwu_lt _ (List.getElem_mem hj)
      omega
    · exact hwu_lt _ (List.getElem_mem (by simp at hi; exact hi))
  have hw_head_pos : 0 < w[0]'hw_pos := by
    dsimp [w]
    rw [List.getElem_set]
    by_cases hj0 : j = 0
    · rw [if_pos hj0, hj0]
      rcases hdec with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    · rw [if_neg hj0]
      have := lead hu
      rw [List.getD_eq_getElem _ _ (headsize hu)] at this
      omega
  cases hw_cons : w with
  | nil => simp [hw_cons] at hw_pos
  | cons d0 tail =>
    have hd0_pos : d0 ≠ 0 := by
      have : w[0]'hw_pos = d0 := by simp [hw_cons]
      omega
    obtain ⟨y, hy_pos, hy_word⟩ := encode hd0_pos (fun x hx => hw_lt x (hw_cons ▸ hx))
    have hyw : word y = w := by rw [hy_word, hw_cons]
    have hy_lt : y < u := by
      have hdy : Nat.digits 10 y = (word y).reverse := by unfold word; simp
      have hdu : Nat.digits 10 u = (word u).reverse := by unfold word; simp
      have hrev := reverse_set_eq (word u) j hj ((word u).getD j 0 - 1)
      have hidx : (word u).length - 1 - j < (Nat.digits 10 u).length := by
        rw [hdu, List.length_reverse]; omega
      have hget_eq : (Nat.digits 10 u)[(word u).length - 1 - j]'hidx = (word u).getD j 0 := by
        rw [List.getD_eq_getElem _ _ hj]
        simp only [hdu, List.getElem_reverse]
        congr 1; omega
      have hpos_k : 1 ≤ (Nat.digits 10 u)[(word u).length - 1 - j]'hidx := by
        rw [hget_eq]
        rcases hdec with ⟨hj0, h2⟩ | ⟨_, h1⟩
        · rw [hj0]; omega
        · omega
      have hdigits_eq : Nat.digits 10 y =
          (Nat.digits 10 u).set ((word u).length - 1 - j)
            ((Nat.digits 10 u)[(word u).length - 1 - j]'hidx - 1) := by
        rw [hdy, hyw, hrev, ← hdu, hget_eq]
      rw [← Nat.ofDigits_digits 10 y, ← Nat.ofDigits_digits 10 u, hdigits_eq]
      exact ofDigits_set_sub_one (Nat.digits 10 u) ((word u).length - 1 - j) hidx hpos_k
    refine ⟨y, hy_lt, hy_pos, by rw [hyw, hw_len], ?_⟩
    intro t ht hne
    rw [hyw, List.getD_eq_getElem _ _ (by rw [hw_len]; exact ht),
      List.getD_eq_getElem _ _ ht]
    dsimp [w]
    rw [List.getElem_set_ne (Ne.symm hne)]

private lemma free_digit_decrement_descent (h1 : H1) {u b : ℕ} (hu : 0 < u) (hb : 0 < b)
    {k n j : ℕ} (hk : 20 ≤ k)
    (ha : a (k + 1) = (fun x => 10 ^ (Nat.digits 10 b).length * x + b)^[n] u)
    (hj : j < (word u).length)
    (hfree : ((tape (terms k)).length + j) % 2 = 1)
    (hdec : (j = 0 ∧ 2 ≤ (word u).getD 0 0) ∨ (1 ≤ j ∧ 1 ≤ (word u).getD j 0)) :
    ∃ y < u, ∃ i < k, a (i + 1) = (fun x => 10 ^ (Nat.digits 10 b).length * x + b)^[n] y := by
  let T : ℕ → ℕ := fun x => 10 ^ (Nat.digits 10 b).length * x + b
  obtain ⟨y, hy_lt, hy_pos, hy_len, hy_eq⟩ := dec_digit_exists hu hj hdec
  let m := T^[n] y
  have hm_pos : 0 < m := iter_pos hy_pos hb n
  have hm_lt : m < a (k + 1) := by
    rw [ha]; exact iter_strictMono b n hy_lt
  have hwm : word m = word y ++ (List.replicate n (word b)).flatten := iter_word y b n
  have hwm0 : word (a (k + 1)) = word u ++ (List.replicate n (word b)).flatten := by
    rw [ha]; exact iter_word u b n
  have hlen_eq : (word m).length = (word (a (k + 1))).length := by
    rw [hwm, hwm0, List.length_append, List.length_append, hy_len]
  have hroom : (word (a (k + 1))).length < (tape (terms k)).length := by
    have hlt := h1 k hk
    rw [digitStr_a_eq_tape] at hlt
    simpa only [word, List.length_reverse] using hlt
  have hget_eq : ∀ t < (word m).length, t ≠ j →
      (word m).getD t 0 = (word (a (k + 1))).getD t 0 := by
    intro t ht hne
    rw [hwm, hwm0]
    by_cases htu : t < (word u).length
    · rw [List.getD_append _ _ _ t (by rw [hy_len]; exact htu),
        List.getD_append _ _ _ t htu]
      exact hy_eq t htu hne
    · rw [List.getD_append_right _ _ _ t (by rw [hy_len]; omega),
        List.getD_append_right _ _ _ t (by omega), hy_len]
  have hstep_tape : tape (terms (k + 1)) = tape (terms k) ++ word (a (k + 1)) := by
    rw [terms_succ_eq, tape_add, tape_single]
  have hfits : Fits (tape (terms k)) m := by
    constructor
    · intro r hr
      rw [List.length_append] at hr
      have hrm : r < (tape (terms k)).length := by omega
      have hW_fits := (good (k + 1)).1.2.2 r (by
        rw [hstep_tape, List.length_append, ← hlen_eq]; exact hr)
      rw [hstep_tape, List.getD_append _ _ _ r hrm] at hW_fits
      rw [List.getD_append _ _ _ r hrm]
      by_cases h2r : 2 * r < (tape (terms k)).length
      · rw [List.getD_append _ _ _ _ h2r]
        rwa [List.getD_append _ _ _ _ h2r] at hW_fits
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [List.getD_append_right _ _ _ _ (by omega)] at hW_fits
        rw [hget_eq (2 * r - (tape (terms k)).length) (by omega) (by omega)]
        exact hW_fits
    · unfold next
      by_cases hne : 0 < (tape (terms k) ++ word m).length ∧ (tape (terms k) ++ word m).length % 2 = 0
      · rw [if_pos hne]
        rw [List.length_append] at hne ⊢
        have hlt : ((tape (terms k)).length + (word m).length) / 2 < (tape (terms k)).length := by
          omega
        rw [List.getD_append _ _ _ _ hlt]
        have hnext := (good (k + 1)).2
        unfold next at hnext
        have hlen_s : (tape (terms (k + 1))).length = (tape (terms k)).length + (word m).length := by
          rw [hstep_tape, List.length_append, hlen_eq]
        rw [hlen_s, if_pos hne, hstep_tape, List.getD_append _ _ _ _ hlt] at hnext
        exact hnext
      · rw [if_neg hne]; decide
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hm_pos hfits hm_lt)
  have hi_lt : i < k := by rwa [terms_length] at hi
  have ha_eq : a (i + 1) = m := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) (by omega)
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  exact ⟨y, hy_lt, i, hi_lt, ha_eq⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a303462_R1_H2_R3.H2 := by
  intro h1 h2 h3 u b hu hub T hbranch
  have hb : 0 < b := by omega
  by_cases hrep : ∃ c d : ℕ, 1 ≤ c ∧ c < 10 ∧ 1 ≤ d ∧ b = c * (10 ^ d - 1) / 9
  · obtain ⟨c, d, hc1, hc9, hd, rfl⟩ := hrep
    obtain ⟨i, hi, hai⟩ := h2.1 c d hc1 hc9 hd
    refine ⟨1, by decide, 0, hu, i - 1, ?_⟩
    rw [Nat.sub_add_cancel hi, hai, Function.iterate_one]
    simp [T]
  by_cases hzero : (Nat.digits 10 b).length % 2 = 0 ∧
      ∀ t < (Nat.digits 10 b).length, t % 2 = 1 → (Nat.digits 10 b).reverse.getD t 0 = 0
  · obtain ⟨i, hi, hai⟩ := h2.2 b hb hzero.1 hzero.2
    refine ⟨1, by decide, 0, hu, i - 1, ?_⟩
    rw [Nat.sub_add_cancel hi, hai, Function.iterate_one]
    simp [T]
  push Not at hrep
  obtain ⟨k, hk, ha⟩ := hbranch
  let w := (Nat.digits 10 u).reverse
  let evenMin := w.getD 0 0 = 1 ∧ ∀ j : ℕ, 1 ≤ j → 2 * j < w.length → w.getD (2 * j) 0 = 0
  let oddMin := ∀ j : ℕ, 2 * j + 1 < w.length → w.getD (2 * j + 1) 0 = 0
  by_cases h_evenMin : evenMin
  · by_cases h_oddMin : oddMin
    · exact h3 u b hu hub hrep hzero ⟨k, hk, ha, Or.inl ⟨h_evenMin, h_oddMin⟩⟩
    · -- `evenMin ∧ ¬oddMin`: either some `n ≥ 20` has even `cut (k n)` (descent!), or all `n ≥ 20` are odd (`H3`).
      by_cases hall_odd : ∀ n ≥ 20, (digitStr (fun i => a (i + 1)) (k n)).length % 2 = 1
      · exact h3 u b hu hub hrep hzero ⟨k, hk, ha, Or.inr (Or.inr ⟨h_evenMin, hall_odd⟩)⟩
      · push Not at hall_odd
        obtain ⟨n, hn20, hpar_ne⟩ := hall_odd
        have hpar0 : (tape (terms (k n))).length % 2 = 0 := by
          rw [← digitStr_a_eq_tape]; omega
        dsimp [oddMin] at h_oddMin
        push Not at h_oddMin
        obtain ⟨j, hjlt, hjne⟩ := h_oddMin
        have hjlt' : 2 * j + 1 < (word u).length := hjlt
        have hkn : 20 ≤ k n := le_trans hn20 (hk.id_le n)
        obtain ⟨y, hy_lt, i, _, hi⟩ := free_digit_decrement_descent h1 hu hb hkn (ha n) hjlt'
          (by omega) (.inr ⟨by omega, by change 1 ≤ w.getD (2 * j + 1) 0; omega⟩)
        exact ⟨n, by omega, y, hy_lt, i, hi⟩
  · -- `¬evenMin`: there is a non-minimal even-indexed digit of `u`.
    have hex_even : 2 ≤ (word u).getD 0 0 ∨
        ∃ j : ℕ, 1 ≤ j ∧ 2 * j < (word u).length ∧ 1 ≤ (word u).getD (2 * j) 0 := by
      by_cases h0 : (word u).getD 0 0 = 1
      · right
        dsimp [evenMin] at h_evenMin
        have hnot2 : ¬∀ j : ℕ, 1 ≤ j → 2 * j < w.length → w.getD (2 * j) 0 = 0 :=
          fun h => h_evenMin ⟨h0, h⟩
        push Not at hnot2
        obtain ⟨j, hj1, hjlt, hjne⟩ := hnot2
        exact ⟨j, hj1, hjlt, by change 1 ≤ w.getD (2 * j) 0; omega⟩
      · left
        have hlead := lead hu
        omega
    by_cases hall_even : ∀ n ≥ 20, (digitStr (fun i => a (i + 1)) (k n)).length % 2 = 0
    · by_cases h_oddMin : oddMin
      · exact h3 u b hu hub hrep hzero ⟨k, hk, ha, Or.inr (Or.inl ⟨h_oddMin, hall_even⟩)⟩
      · -- Both `¬evenMin` and `¬oddMin`, and `cut (k 20)` is even → decrement odd digit at `n = 20`!
        have hpar0 : (tape (terms (k 20))).length % 2 = 0 := by
          rw [← digitStr_a_eq_tape]; exact hall_even 20 le_rfl
        dsimp [oddMin] at h_oddMin
        push Not at h_oddMin
        obtain ⟨j, hjlt, hjne⟩ := h_oddMin
        have hjlt' : 2 * j + 1 < (word u).length := hjlt
        have hk20 : 20 ≤ k 20 := hk.id_le 20
        obtain ⟨y, hy_lt, i, _, hi⟩ := free_digit_decrement_descent h1 hu hb hk20 (ha 20) hjlt'
          (by omega) (.inr ⟨by omega, by change 1 ≤ w.getD (2 * j + 1) 0; omega⟩)
        exact ⟨20, by decide, y, hy_lt, i, hi⟩
    · -- Some `n ≥ 20` has odd `cut (k n)` → decrement the non-minimal even digit at `n`!
      push Not at hall_even
      obtain ⟨n, hn20, hpar_ne⟩ := hall_even
      have hpar1 : (tape (terms (k n))).length % 2 = 1 := by
        rw [← digitStr_a_eq_tape]; omega
      have hkn : 20 ≤ k n := le_trans hn20 (hk.id_le n)
      rcases hex_even with h0 | ⟨j, hj1, hjlt, hjpos⟩
      · obtain ⟨y, hy_lt, i, _, hi⟩ := free_digit_decrement_descent h1 hu hb hkn (ha n) (headsize hu)
          (by omega) (.inl ⟨rfl, h0⟩)
        exact ⟨n, by omega, y, hy_lt, i, hi⟩
      · obtain ⟨y, hy_lt, i, _, hi⟩ := free_digit_decrement_descent h1 hu hb hkn (ha n) hjlt
          (by omega) (.inr ⟨by omega, hjpos⟩)
        exact ⟨n, by omega, y, hy_lt, i, hi⟩

end
end OMA.R_oeis_a303462_R1_H2_R3_H2_R2
