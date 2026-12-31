import OMAReductions.R_oeis_a303462_R1_H2_R2_H2_R1

-- Proof of oeis-a303462.R1.H2.R2.H2.R1.H2
-- Credit: @ordinarybob
-- Source: https://oeis.org/A303462

/-!
Guarded right truncation for OEIS A303462: if `a (k + 1) = 10 ^ d * x + z` with
`x > 0`, `z > 0`, and `d = (Nat.digits 10 z).length`, then `x` already occurred
as `a (i + 1)` for some `i < k`.

Proof outline:
1. Show every greedy prefix `terms k` is `Extendable` (anchored at `k = 0` by the
   repunit sequence `1, 11, 111, ...`), so `a (k + 1)` is the `sInf` of all
   extendable extensions of `terms k`.
2. Characterize extendable prefixes via `Good l` (`Nodup`, positive entries,
   `SelfSimilar (tape l)`, and nonzero forced next digit when `(tape l).length`
   is even), and prove `Good l → Extendable l` by iteratively appending an
   encoded word whose length exceeds `(tape l).length` and makes the new tape
   length odd.
3. Since `z > 0`, `word (10 ^ d * x + z) = word x ++ word z` and the leading
   digit of `word z` is nonzero. Thus if `x` did not occur in `terms k`, then
   `Good (terms k ++ [x])` holds, giving `Extendable (terms k ++ [x])` and
   `a (k + 1) ≤ x`, contradicting `x < 10 ^ d * x + z`.
-/

namespace OMA.Sol_oeis_a303462_R1_H2_R2_H2_R1_H2

open OMA.S_oeis_a303462
open OMA.R_oeis_a303462_R1 (terms_length terms_getD_eq_a)

private def word (n : ℕ) : List ℕ :=
  (Nat.digits 10 n).reverse

private def tape (l : List ℕ) : List ℕ :=
  (l.map word).flatten

private def nextDigit (s : List ℕ) : ℕ :=
  if s.length % 2 = 0 then s.getD (s.length / 2) 0 else 1

private def Good (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ m ∈ l, 0 < m) ∧ SelfSimilar (tape l) ∧ nextDigit (tape l) ≠ 0

private lemma tape_append (u v : List ℕ) :
    tape (u ++ v) = tape u ++ tape v := by
  simp [tape, List.map_append, List.flatten_append]

private lemma tape_singleton (m : ℕ) :
    tape [m] = word m := by
  simp [tape]

private lemma word_lt_ten {n c : ℕ} (hc : c ∈ word n) : c < 10 :=
  Nat.digits_lt_base (by decide) (List.mem_reverse.mp hc)

private lemma tape_lt_ten {l : List ℕ} {c : ℕ} (hc : c ∈ tape l) : c < 10 := by
  rcases List.mem_flatten.mp hc with ⟨w, hw, hcw⟩
  rcases List.mem_map.mp hw with ⟨m, _, rfl⟩
  exact word_lt_ten hcw

private lemma word_length_le_tape {l : List ℕ} {m : ℕ} (hm : m ∈ l) :
    (word m).length ≤ (tape l).length := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hm
  simp [tape]
  omega

private lemma word_ne_nil {n : ℕ} (hn : 0 < n) : word n ≠ [] := by
  unfold word
  simpa using (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hn.ne'

private lemma word_length_pos {n : ℕ} (hn : 0 < n) : 0 < (word n).length :=
  List.length_pos_iff.mpr (word_ne_nil hn)

private lemma word_head_ne_zero {n : ℕ} (hn : 0 < n) : (word n).getD 0 0 ≠ 0 := by
  have hpos := word_length_pos hn
  rw [List.getD_eq_getElem _ _ hpos]
  simpa [word, List.getElem_reverse, List.getLast_eq_getElem] using
    Nat.getLast_digit_ne_zero 10 hn.ne'

private lemma word_concat {x z : ℕ} (hx : 0 < x) :
    word (10 ^ (Nat.digits 10 z).length * x + z) = word x ++ word z := by
  let L := Nat.digits 10 z ++ Nat.digits 10 x
  have hlt : ∀ c ∈ L, c < 10 := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact Nat.digits_lt_base (by decide) h1
    · exact Nat.digits_lt_base (by decide) h2
  have hxne : Nat.digits 10 x ≠ [] :=
    (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hx.ne'
  have hlast : ∀ h : L ≠ [], L.getLast h ≠ 0 := by
    intro h
    dsimp only [L]
    rw [List.getLast_append_of_ne_nil _ hxne]
    exact Nat.getLast_digit_ne_zero 10 hx.ne'
  have hval : Nat.ofDigits 10 L = 10 ^ (Nat.digits 10 z).length * x + z := by
    dsimp only [L]
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, Nat.ofDigits_digits, Nat.add_comm]
  have hdig : Nat.digits 10 (10 ^ (Nat.digits 10 z).length * x + z) = L := by
    rw [← hval]
    exact Nat.digits_ofDigits 10 (by decide) L hlt hlast
  unfold word
  rw [hdig]
  simp [L, List.reverse_append]

private lemma encode_word {d : ℕ} {r : List ℕ} (hd : d ≠ 0) (hlt : ∀ c ∈ d :: r, c < 10) :
    ∃ m : ℕ, 0 < m ∧ word m = d :: r := by
  let m := Nat.ofDigits 10 (d :: r).reverse
  have hrev : ∀ c ∈ (d :: r).reverse, c < 10 := fun c hc => hlt c (List.mem_reverse.mp hc)
  have hlast : ∀ h : (d :: r).reverse ≠ [], (d :: r).reverse.getLast h ≠ 0 := by
    intro h
    rw [List.getLast_reverse]
    exact hd
  have hw : word m = d :: r := by
    unfold word m
    rw [Nat.digits_ofDigits 10 (by decide) _ hrev hlast, List.reverse_reverse]
  have hpos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm
    rw [hm] at hw
    simp [word] at hw
  exact ⟨m, hpos, hw⟩

private lemma selfSimilar_prefix {u v : List ℕ} (h : SelfSimilar (u ++ v)) :
    SelfSimilar u := by
  intro i hi
  have h2 : 2 * i < (u ++ v).length := by simp; omega
  have he := h i h2
  rw [List.getD_append _ _ _ _ hi,
    List.getD_append _ _ _ _ (show i < u.length by omega)] at he
  exact he

private lemma nextDigit_lt_ten {s : List ℕ} (hlt : ∀ c ∈ s, c < 10) :
    nextDigit s < 10 := by
  unfold nextDigit
  split
  · by_cases h0 : s.length = 0
    · simp [List.length_eq_zero_iff.mp h0]
    · have hi : s.length / 2 < s.length := by omega
      rw [List.getD_eq_getElem _ _ hi]
      exact hlt _ (List.getElem_mem hi)
  · decide

private lemma selfSimilar_snoc_next {s : List ℕ} (h : SelfSimilar s) :
    SelfSimilar (s ++ [nextDigit s]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : 2 * i < s.length
  · rw [List.getD_append _ _ _ _ hlt,
      List.getD_append _ _ _ _ (show i < s.length by omega)]
    exact h i hlt
  · by_cases hi0 : i = 0
    · simp [hi0]
    · have heq : 2 * i = s.length := by omega
      rw [heq, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
        List.getD_append _ _ _ _ (show i < s.length by omega)]
      unfold nextDigit
      rw [if_pos (by omega), show s.length / 2 = i by omega]

private lemma extend_selfSimilar (k : ℕ) {s : List ℕ} (hs : SelfSimilar s)
    (hlt : ∀ c ∈ s, c < 10) :
    ∃ r : List ℕ, r.length = k ∧ (∀ c ∈ r, c < 10) ∧ SelfSimilar (s ++ r) := by
  induction k generalizing s with
  | zero =>
    exact ⟨[], rfl, by simp, by simpa using hs⟩
  | succ k ih =>
    have hd : nextDigit s < 10 := nextDigit_lt_ten hlt
    have hlt' : ∀ c ∈ s ++ [nextDigit s], c < 10 := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hlt c h1
      · simpa using (List.mem_singleton.mp h2 ▸ hd)
    obtain ⟨r, hrlen, hrlt, hrss⟩ := ih (selfSimilar_snoc_next hs) hlt'
    refine ⟨nextDigit s :: r, by simp [hrlen], ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hcr
      · exact hd
      · exact hrlt c hcr
    · simpa [List.append_assoc] using hrss

private lemma grow_good {l : List ℕ} (hl : Good l) :
    ∃ m : ℕ, Good (l ++ [m]) := by
  rcases hl with ⟨hnodup, hpos, hss, hnext⟩
  let s := tape l
  have hlt : ∀ c ∈ s, c < 10 := fun c hc => tape_lt_ten hc
  have hd : nextDigit s < 10 := nextDigit_lt_ten hlt
  have hlt1 : ∀ c ∈ s ++ [nextDigit s], c < 10 := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hlt c h1
    · simpa using (List.mem_singleton.mp h2 ▸ hd)
  obtain ⟨r, hrlen, hrlt, hrss⟩ := extend_selfSimilar s.length (selfSimilar_snoc_next hss) hlt1
  have hlt2 : ∀ c ∈ nextDigit s :: r, c < 10 := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hcr
    · exact hd
    · exact hrlt c hcr
  obtain ⟨m, hmpos, hwm⟩ := encode_word hnext hlt2
  have htape : tape (l ++ [m]) = (s ++ [nextDigit s]) ++ r := by
    rw [tape_append, tape_singleton, hwm]
    simp [s]
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hnodup, List.nodup_singleton m, ?_⟩
    intro a ha b hb hab
    have hbm : b = m := List.mem_singleton.mp hb
    have hml : m ∈ l := by rwa [← hbm, ← hab]
    have hle := word_length_le_tape hml
    rw [hwm, List.length_cons, hrlen] at hle
    exact Nat.not_succ_le_self s.length hle
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hpos u h1
    · rw [List.mem_singleton.mp h2]
      exact hmpos
  · rw [htape]
    exact hrss
  · rw [htape]
    have hlen : ((s ++ [nextDigit s]) ++ r).length = 2 * s.length + 1 := by
      simp [hrlen]
      omega
    change (if ((s ++ [nextDigit s]) ++ r).length % 2 = 0 then _ else 1) ≠ 0
    rw [if_neg (by rw [hlen]; omega)]
    decide

private lemma extendable_of_good {l : List ℕ} (hl : Good l) : Extendable l := by
  classical
  let step : {u : List ℕ // Good u} → {u : List ℕ // Good u} := fun u =>
    ⟨u.1 ++ [Classical.choose (grow_good u.2)], Classical.choose_spec (grow_good u.2)⟩
  let seq : ℕ → {u : List ℕ // Good u} := fun n => Nat.rec ⟨l, hl⟩ (fun _ acc => step acc) n
  have hlen : ∀ n, (seq n).1.length = l.length + n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change ((seq n).1 ++ [_]).length = l.length + (n + 1)
      simp [ih]
      omega
  have hpref : ∀ m n, m ≤ n → (seq m).1 <+: (seq n).1 := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih =>
      exact ih.trans (List.prefix_append _ _)
  have hgetD_mono : ∀ {m n i}, m ≤ n → i < (seq m).1.length →
      (seq n).1.getD i 0 = (seq m).1.getD i 0 := by
    intro m n i hmn hi
    obtain ⟨w, hw⟩ := hpref m n hmn
    rw [← hw, List.getD_append _ _ _ _ hi]
  let f : ℕ → ℕ := fun i => (seq (i + 1)).1.getD i 0
  have hgetD_eq_f : ∀ n i, i < (seq n).1.length → (seq n).1.getD i 0 = f i := by
    intro n i hi
    dsimp only [f]
    rcases le_or_gt n (i + 1) with hle | hgt
    · exact (hgetD_mono hle hi).symm
    · exact hgetD_mono (Nat.le_of_lt hgt) (by have := hlen (i + 1); omega)
  have hmap_pref : ∀ N, (List.range N).map f <+: (seq N).1 := by
    intro N
    have hN : N ≤ (seq N).1.length := by rw [hlen]; omega
    have heq : (List.range N).map f = (seq N).1.take N := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hN]
      · intro i h1 h2
        have hi : i < N := by simpa using h1
        have hi' : i < (seq N).1.length := lt_of_lt_of_le hi hN
        rw [List.getElem_map, List.getElem_range, List.getElem_take]
        rw [← List.getD_eq_getElem _ 0 hi', hgetD_eq_f N i hi']
    rw [heq]
    exact List.take_prefix N (seq N).1
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    let N := max i j + 1
    have hNlen := hlen N
    have hi : i < (seq N).1.length := by omega
    have hj : j < (seq N).1.length := by omega
    have h1 : (seq N).1[i] = f i := by
      rw [← List.getD_eq_getElem _ 0 hi, hgetD_eq_f N i hi]
    have h2 : (seq N).1[j] = f j := by
      rw [← List.getD_eq_getElem _ 0 hj, hgetD_eq_f N j hj]
    have he : (seq N).1[i] = (seq N).1[j] := h1.trans (hij.trans h2.symm)
    exact (List.Nodup.getElem_inj_iff (seq N).2.1).mp he
  · intro i
    have hi : i < (seq (i + 1)).1.length := by have := hlen (i + 1); omega
    have hmem : f i ∈ (seq (i + 1)).1 := by
      dsimp only [f]
      rw [List.getD_eq_getElem _ 0 hi]
      exact List.getElem_mem hi
    exact (seq (i + 1)).2.2.1 _ hmem
  · intro N
    obtain ⟨w, hw⟩ := hmap_pref N
    have hstr : digitStr f N = tape ((List.range N).map f) := by
      simp [digitStr, tape, word, Function.comp_def]
    have hss : SelfSimilar (tape ((List.range N).map f) ++ tape w) := by
      rw [← tape_append, hw]
      exact (seq N).2.2.2.1
    rw [hstr]
    exact selfSimilar_prefix hss
  · intro i hi
    exact (hgetD_eq_f 0 i hi).symm

private def repunit : ℕ → ℕ
  | 0 => 1
  | n + 1 => 10 * repunit n + 1

private lemma repunit_pos (n : ℕ) : 0 < repunit n := by
  cases n with
  | zero => decide
  | succ n => simp [repunit]

private lemma repunit_strictMono : StrictMono repunit :=
  strictMono_nat_of_lt_succ fun n => by
    have := repunit_pos n
    change repunit n < 10 * repunit n + 1
    omega

private lemma repunit_digits (n : ℕ) :
    Nat.digits 10 (repunit n) = List.replicate (n + 1) 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hne : repunit n ≠ 0 := (repunit_pos n).ne'
    have hadd : repunit (n + 1) = 1 + 10 * repunit n := by
      simp [repunit, Nat.add_comm]
    rw [hadd, Nat.digits_add 10 (by decide) 1 (repunit n) (by decide) (Or.inr hne), ih]
    rfl

private lemma extendable_nil : Extendable [] := by
  refine ⟨repunit, ⟨repunit_strictMono.injective, repunit_pos, ?_⟩, ?_⟩
  · intro N
    have hall : ∀ c ∈ digitStr repunit N, c = 1 := by
      intro c hc
      rcases List.mem_flatten.mp hc with ⟨w, hw, hcw⟩
      rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
      rw [repunit_digits, List.reverse_replicate] at hcw
      exact List.eq_of_mem_replicate hcw
    intro i hi
    have h2 : (digitStr repunit N).getD (2 * i) 0 = 1 := by
      rw [List.getD_eq_getElem _ _ hi]
      exact hall _ (List.getElem_mem hi)
    have h1 : (digitStr repunit N).getD i 0 = 1 := by
      have hi1 : i < (digitStr repunit N).length := by omega
      rw [List.getD_eq_getElem _ _ hi1]
      exact hall _ (List.getElem_mem hi1)
    rw [h2, h1]
  · intro i hi
    simp at hi

private lemma extendable_terms (k : ℕ) : Extendable (terms k) := by
  induction k with
  | zero => exact extendable_nil
  | succ k ih =>
    obtain ⟨f, hf, hmatch⟩ := ih
    have hne : {m : ℕ | Extendable (terms k ++ [m])}.Nonempty := by
      refine ⟨f (terms k).length, f, hf, ?_⟩
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < (terms k).length
      · rw [List.getD_append _ _ _ _ hlt]
        exact hmatch i hlt
      · have heq : i = (terms k).length := by omega
        subst heq
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    exact Nat.sInf_mem hne

private lemma a_succ_eq_sInf (k : ℕ) :
    a (k + 1) = sInf {m : ℕ | Extendable (terms k ++ [m])} := by
  unfold a
  change (terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]).getD k 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [terms_length]), terms_length, Nat.sub_self,
    List.getD_cons_zero]

private lemma digitStr_eq_tape_of_match {l : List ℕ} {f : ℕ → ℕ}
    (hmatch : ∀ i < l.length, f i = l.getD i 0) :
    digitStr f l.length = tape l := by
  have hmap : (List.range l.length).map f = l := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, hmatch i h2, List.getD_eq_getElem _ _ h2]
  calc
    digitStr f l.length = (((List.range l.length).map f).map word).flatten := by
      simp [digitStr, word, Function.comp_def]
    _ = tape l := by rw [hmap]; rfl

theorem main : OMA.R_oeis_a303462_R1_H2_R2_H2_R1.H2 := by
  intro x z k hx hz ha
  by_contra hno
  obtain ⟨f, ⟨hinj, hfpos, hfss⟩, hmatch⟩ := extendable_terms (k + 1)
  have htk1 : terms (k + 1) = terms k ++ [a (k + 1)] := by
    change terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}] = terms k ++ [a (k + 1)]
    rw [a_succ_eq_sInf]
  have hmatch_k : ∀ i < (terms k).length, f i = (terms k).getD i 0 := by
    intro i hi
    have hi1 : i < (terms (k + 1)).length := by rw [terms_length] at hi ⊢; omega
    have h1 := hmatch i hi1
    rw [htk1, List.getD_append _ _ _ _ hi] at h1
    exact h1
  have hnodup_k : (terms k).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have h1 : f i.val = (terms k)[i.val] := by
      rw [hmatch_k i.val i.isLt, List.getD_eq_getElem _ _ i.isLt]
    have h2 : f j.val = (terms k)[j.val] := by
      rw [hmatch_k j.val j.isLt, List.getD_eq_getElem _ _ j.isLt]
    exact Fin.ext (hinj (h1.trans (hij.trans h2.symm)))
  have hpos_k : ∀ u ∈ terms k, 0 < u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rw [← List.getD_eq_getElem _ 0 hi, ← hmatch_k i hi]
    exact hfpos i
  have hx_not_mem : x ∉ terms k := by
    intro hxmem
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hxmem
    have hik : i < k := by rwa [terms_length] at hi
    apply hno
    refine ⟨i, hik, ?_⟩
    rw [← terms_getD_eq_a (by omega) (show i + 1 ≤ k by omega),
      show i + 1 - 1 = i by omega, List.getD_eq_getElem _ _ hi]
    exact hix
  have htape_full : tape (terms (k + 1)) = tape (terms k ++ [x]) ++ word z := by
    rw [htk1, tape_append, tape_singleton, ha, word_concat hx, tape_append, tape_singleton,
      List.append_assoc]
  have hss_full : SelfSimilar (tape (terms k ++ [x]) ++ word z) := by
    rw [← htape_full, ← digitStr_eq_tape_of_match hmatch]
    exact hfss (terms (k + 1)).length
  have hss_x : SelfSimilar (tape (terms k ++ [x])) :=
    selfSimilar_prefix hss_full
  have hnext_x : nextDigit (tape (terms k ++ [x])) ≠ 0 := by
    set s := tape (terms k ++ [x])
    unfold nextDigit
    split
    · rename_i heven
      have hslen_pos : 0 < s.length := by
        have hw : (word x).length ≤ s.length := word_length_le_tape (by simp)
        exact lt_of_lt_of_le (word_length_pos hx) hw
      let j := s.length / 2
      have h2j : 2 * j = s.length := by omega
      have hj_lt : j < s.length := by omega
      have h2j_lt : 2 * j < (s ++ word z).length := by
        have := word_length_pos hz
        simp only [List.length_append]
        omega
      have he := hss_full j h2j_lt
      rw [h2j, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
        List.getD_append _ _ _ _ hj_lt] at he
      rw [← he]
      exact word_head_ne_zero hz
    · decide
  have hgood_x : Good (terms k ++ [x]) := by
    refine ⟨?_, ?_, hss_x, hnext_x⟩
    · refine List.nodup_append.mpr ⟨hnodup_k, List.nodup_singleton x, ?_⟩
      intro u hu v hv huv
      have hvx : v = x := List.mem_singleton.mp hv
      exact hx_not_mem (by rwa [← hvx, ← huv])
    · intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hpos_k u h1
      · rw [List.mem_singleton.mp h2]
        exact hx
  have hext_x : Extendable (terms k ++ [x]) := extendable_of_good hgood_x
  have hle : a (k + 1) ≤ x := by
    rw [a_succ_eq_sInf]
    exact Nat.sInf_le hext_x
  have hd_pos : 1 ≤ (Nat.digits 10 z).length := by
    have hwp := word_length_pos hz
    simp only [word, List.length_reverse] at hwp
    omega
  have h10 : 10 ≤ 10 ^ (Nat.digits 10 z).length := by
    calc
      10 = 10 ^ 1 := by decide
      _ ≤ 10 ^ (Nat.digits 10 z).length := Nat.pow_le_pow_right (by decide) hd_pos
  have hmul : x ≤ 10 ^ (Nat.digits 10 z).length * x :=
    Nat.le_mul_of_pos_left x (by omega)
  omega

end OMA.Sol_oeis_a303462_R1_H2_R2_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R2_H2_R1.H2 :=
  OMA.Sol_oeis_a303462_R1_H2_R2_H2_R1_H2.main
