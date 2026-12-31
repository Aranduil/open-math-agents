import OMAReductions.R_oeis_a303462_R1_H2_R2_H2_R3
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon
-- The `Good`/`Extendable` characterization (`ext_iff`, `good`, `step`) follows the standard
-- greedy-prefix equivalence from `OMAReductions.R_oeis_a303462_R1_H2_R2_H2_R3` (adapting @Ho2ru).

/-!
Proof of `OMA.R_oeis_a303462_R1_H2_R2_H2_R3.H1`: for every `p ≥ 20`,
`(Nat.digits 10 (a (p + 1))).length < (digitStr (fun i => a (i + 1)) p).length`.

Let `s = digitStr (fun i => a (i + 1)) p` and `L = s.length ≥ p ≥ 20`. Set `K = (L - 1) / 2 ≥ 9`,
so `2^K > L ≥ p`. For each `v : Fin K → Bool`, we build a base-10 word `w v` of length `L - 1`
matching `s` at every even position `L + t` and placing `if v ⟨t / 2, _⟩ then 2 else 1` at the
`K` odd positions `L + t`. Then `s ++ w v` is self-similar, has odd total length `2L - 1` (hence
`next ≠ 0`), and `w v` has nonzero leading digit. Since `v ↦ Nat.ofDigits 10 (w v).reverse` is
injective, pigeonhole (`2^K > p`) produces a fresh extendable candidate `m` of length `L - 1`,
forcing `a (p + 1) ≤ m` and therefore `(Nat.digits 10 (a (p + 1))).length ≤ L - 1 < L`.
-/

namespace OMA.P_oeis_a303462_R1_H2_R2_H2_R3_H1

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1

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

private lemma length_le_tape_length {l : List ℕ} (hpos : ∀ m ∈ l, 0 < m) :
    l.length ≤ (tape l).length := by
  induction l with
  | nil => simp [tape]
  | cons x xs ih =>
    have hx : 0 < (word x).length := headsize (hpos x (by simp))
    have hxs : xs.length ≤ (tape xs).length := ih (fun m hm => hpos m (by simp [hm]))
    simp only [tape, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at hxs ⊢
    omega

private lemma two_pow_gt_two_mul_add_two (k : ℕ) (hk : 4 ≤ k) : 2 * k + 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ']
    omega

private lemma digits_length_le_of_le {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    (Nat.digits 10 x).length ≤ (Nat.digits 10 y).length := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [Nat.length_digits 10 x (by decide) hx.ne', Nat.length_digits 10 y (by decide) hy.ne']
  exact Nat.add_le_add_right (Nat.log_mono_right hxy) 1

theorem h1_proof : OMA.R_oeis_a303462_R1_H2_R2_H2_R3.H1 := by
  intro p hp
  rw [digitStr_a_eq_tape]
  let s := tape (terms p)
  let L := s.length
  have hgp : Good (terms p) := good p
  have hL_ge_p : p ≤ L := by
    have h := length_le_tape_length hgp.1.2.1
    rwa [terms_length] at h
  have hL20 : 20 ≤ L := le_trans hp hL_ge_p
  let K := (L - 1) / 2
  have hK4 : 4 ≤ K := by dsimp [K]; omega
  have hpow : p < 2 ^ K := by
    have h1 := two_pow_gt_two_mul_add_two K hK4
    have h2 : L ≤ 2 * K + 2 := by dsimp [K]; omega
    omega
  let digit : (Fin K → Bool) → ℕ → ℕ := fun v t =>
    if (L + t) % 2 = 0 then
      s.getD ((L + t) / 2) 0
    else
      if h : t / 2 < K then (if v ⟨t / 2, h⟩ then 2 else 1) else 1
  let w : (Fin K → Bool) → List ℕ := fun v => List.ofFn (fun i : Fin (L - 1) => digit v i.val)
  let m : (Fin K → Bool) → ℕ := fun v => Nat.ofDigits 10 (w v).reverse
  have hw_len : ∀ v, (w v).length = L - 1 := fun v => List.length_ofFn
  have hw_getD : ∀ v t, t < L - 1 → (w v).getD t 0 = digit v t := by
    intro v t ht
    rw [List.getD_eq_getElem _ _ (by rw [hw_len]; exact ht)]
    simp [w]
  have hdigit_lt : ∀ v t, t < L - 1 → digit v t < 10 := by
    intro v t ht
    dsimp only [digit]
    split_ifs
    · have hi : (L + t) / 2 < s.length := by dsimp [L]; omega
      rw [List.getD_eq_getElem _ _ hi]
      exact tape_mem (List.getElem_mem hi)
    · decide
    · decide
    · decide
  have hlead_ne : ∀ v, digit v 0 ≠ 0 := by
    intro v
    dsimp only [digit]
    by_cases heven : (L + 0) % 2 = 0
    · rw [if_pos heven]
      have hnext := hgp.2
      unfold next at hnext
      rw [if_pos (by change 0 < L ∧ L % 2 = 0; omega)] at hnext
      simpa [L] using hnext
    · rw [if_neg heven]
      split_ifs <;> decide
  have hword_m : ∀ v, word (m v) = w v := by
    intro v
    unfold word m
    have hlt : ∀ d ∈ (w v).reverse, d < 10 := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hd)
      have hi' : i < L - 1 := by rwa [hw_len] at hi
      rw [← List.getD_eq_getElem _ 0 hi, hw_getD v i hi']
      exact hdigit_lt v i hi'
    have hlast : ∀ hne : (w v).reverse ≠ [], (w v).reverse.getLast hne ≠ 0 := by
      intro hne
      rw [List.getLast_reverse]
      have h0 : 0 < (w v).length := by rw [hw_len]; omega
      rw [List.head_eq_getElem_zero, ← List.getD_eq_getElem _ 0 h0, hw_getD v 0 (by omega)]
      exact hlead_ne v
    rw [Nat.digits_ofDigits 10 (by decide) _ hlt hlast, List.reverse_reverse]
  have hm_pos : ∀ v, 0 < m v := by
    intro v
    refine Nat.pos_of_ne_zero fun hz => ?_
    have h1 := hword_m v
    rw [hz] at h1
    have h2 : (word 0).length = L - 1 := by rw [h1, hw_len]
    simp [word] at h2
    omega
  have hm_fits : ∀ v, Fits s (m v) := by
    intro v
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [hword_m v, List.length_append, hw_len] at hi
      have hlen_s : s.length = L := rfl
      have hi_lt : i < s.length := by omega
      rw [hword_m v, List.getD_append _ _ _ i hi_lt]
      by_cases h2i : 2 * i < s.length
      · rw [List.getD_append _ _ _ (2 * i) h2i]
        exact hgp.1.2.2 i h2i
      · rw [List.getD_append_right _ _ _ (2 * i) (by omega)]
        have ht : 2 * i - s.length < L - 1 := by omega
        rw [hw_getD v (2 * i - s.length) ht]
        dsimp only [digit]
        have hev : (L + (2 * i - s.length)) % 2 = 0 := by omega
        rw [if_pos hev]
        congr 1
        omega
    · unfold next
      have hlen : (s ++ word (m v)).length = 2 * L - 1 := by
        rw [List.length_append, hword_m v, hw_len]
        change L + (L - 1) = 2 * L - 1
        omega
      rw [if_neg (by rw [hlen]; omega)]
      decide
  have hm_inj : Function.Injective m := by
    intro v₁ v₂ heq
    have hweq : w v₁ = w v₂ := by rw [← hword_m v₁, ← hword_m v₂, heq]
    funext j
    let pos := if L % 2 = 0 then 2 * j.val + 1 else 2 * j.val
    have hpos_lt : pos < L - 1 := by
      dsimp only [pos, K] at j ⊢
      split_ifs <;> omega
    have hpos_odd : (L + pos) % 2 = 1 := by
      dsimp only [pos]
      split_ifs <;> omega
    have hpos_div : pos / 2 = j.val := by
      dsimp only [pos]
      split_ifs <;> omega
    have hget : (w v₁).getD pos 0 = (w v₂).getD pos 0 := by rw [hweq]
    rw [hw_getD v₁ pos hpos_lt, hw_getD v₂ pos hpos_lt] at hget
    dsimp only [digit] at hget
    rw [if_neg (by omega), if_neg (by omega), dif_pos (by omega), dif_pos (by omega)] at hget
    have hj_eq : (⟨pos / 2, by omega⟩ : Fin K) = j := Fin.ext hpos_div
    rw [hj_eq] at hget
    cases h1 : v₁ j <;> cases h2 : v₂ j <;> simp [h1, h2] at hget ⊢
  have hexists : ∃ v : Fin K → Bool, m v ∉ terms p := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ.image m ⊆ (terms p).toFinset := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (hall v)
    have hcard1 : (Finset.univ.image m).card = 2 ^ K := by
      rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hcard2 : (terms p).toFinset.card ≤ p := by
      calc (terms p).toFinset.card ≤ (terms p).length := List.toFinset_card_le _
        _ = p := terms_length p
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨v, hv_notMem⟩ := hexists
  have hfresh : Fresh (terms p) (m v) := ⟨hm_pos v, hv_notMem, hm_fits v⟩
  have ha_le : a (p + 1) ≤ m v := (step p).2 hfresh
  have ha_pos : 0 < a (p + 1) := (step p).1.1
  have hlen_le : (Nat.digits 10 (a (p + 1))).length ≤ (Nat.digits 10 (m v)).length :=
    digits_length_le_of_le ha_pos ha_le
  have hlen_mv : (Nat.digits 10 (m v)).length = L - 1 := by
    have h := congrArg List.length (hword_m v)
    simpa only [word, List.length_reverse, hw_len] using h
  change (Nat.digits 10 (a (p + 1))).length < L
  omega

end OMA.P_oeis_a303462_R1_H2_R2_H2_R3_H1

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R2_H2_R3.H1 :=
  OMA.P_oeis_a303462_R1_H2_R2_H2_R3_H1.h1_proof
