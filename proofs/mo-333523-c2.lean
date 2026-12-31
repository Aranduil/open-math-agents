import OMAStatements.S_mo_333523_c2
import Mathlib

namespace OMA.P_mo_333523_c2

open scoped BigOperators PowerSeries
open Finset PowerSeries

-- Step 1: Identify `cat` with Mathlib's `catalan`.

private lemma cat_eq_catalan (m : ℕ) : OMA.S_mo_333523_c2.cat m = catalan m := by
  unfold OMA.S_mo_333523_c2.cat
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]

-- Step 2: Basic properties of `words`, `ok`, `dyckPaths`, and `splitAux` / `factors`.

private lemma words_nodup : ∀ k, (OMA.S_mo_333523_c2.words k).Nodup
  | 0 => List.nodup_singleton []
  | k + 1 => by
    unfold OMA.S_mo_333523_c2.words
    rw [List.nodup_flatMap]
    refine ⟨fun w _ => by simp, ?_⟩
    exact (words_nodup k).pairwise_of_forall_ne fun w1 _ w2 _ hne x hx1 hx2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp_all

private lemma mem_words_iff : ∀ k w, w ∈ OMA.S_mo_333523_c2.words k ↔ w.length = k
  | 0, w => by simp [OMA.S_mo_333523_c2.words]
  | k + 1, w => by
    simp only [OMA.S_mo_333523_c2.words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      mem_words_iff]
    constructor
    · rintro ⟨u, hu, rfl | rfl⟩ <;> simp [hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons b u =>
        refine ⟨u, by simp at hw; omega, ?_⟩
        cases b <;> simp

private lemma dyckPaths_nodup (n : ℕ) : (OMA.S_mo_333523_c2.dyckPaths n).Nodup :=
  (words_nodup (2 * n)).filter _

private lemma mem_dyckPaths_iff (n : ℕ) (w : List Bool) :
    w ∈ OMA.S_mo_333523_c2.dyckPaths n ↔ w.length = 2 * n ∧ OMA.S_mo_333523_c2.ok w 0 = true := by
  simp [OMA.S_mo_333523_c2.dyckPaths, mem_words_iff]

-- Lift `ok` by a constant offset `c`: `okFrom w h c` means starting at `h`, stays `≥ c` and ends at `c`.
private def okShift : List Bool → ℕ → ℕ → Bool
  | [], h, c => h == c
  | true :: w, h, c => okShift w (h + 1) c
  | false :: w, h, c => h > c && okShift w (h - 1) c

private lemma ok_eq_okShift (w : List Bool) (h : ℕ) :
    OMA.S_mo_333523_c2.ok w h = okShift w h 0 := by
  induction w generalizing h with
  | nil => simp [OMA.S_mo_333523_c2.ok, okShift]
  | cons b w ih =>
    cases b with
    | true => simp [OMA.S_mo_333523_c2.ok, okShift, ih]
    | false =>
      simp only [OMA.S_mo_333523_c2.ok, okShift, ih]
      cases h <;> simp

private lemma okShift_add (w : List Bool) (h c d : ℕ) :
    okShift w (h + d) (c + d) = okShift w h c := by
  induction w generalizing h with
  | nil => simp [okShift]
  | cons b w ih =>
    cases b with
    | true =>
      have := ih (h + 1)
      simp only [okShift] at this ⊢
      rw [show h + d + 1 = h + 1 + d by omega, this]
    | false =>
      simp only [okShift]
      by_cases hgt : h > c
      · have hgt' : h + d > c + d := by omega
        simp only [hgt, hgt', decide_true, Bool.true_and]
        have := ih (h - 1)
        rw [show h + d - 1 = h - 1 + d by omega, this]
      · have hgt' : ¬ (h + d > c + d) := by omega
        simp [hgt, hgt']

private lemma ok_append_right (p q : List Bool) :
    ∀ h, OMA.S_mo_333523_c2.ok p h = true →
      OMA.S_mo_333523_c2.ok (p ++ q) h = OMA.S_mo_333523_c2.ok q 0 := by
  induction p with
  | nil =>
    intro h hp; simp only [OMA.S_mo_333523_c2.ok, beq_iff_eq] at hp; subst hp; rfl
  | cons b p ih =>
    intro h hp
    cases b with
    | true => exact ih (h + 1) hp
    | false =>
      simp only [OMA.S_mo_333523_c2.ok, Bool.and_eq_true, bne_iff_ne] at hp
      simp only [List.cons_append, OMA.S_mo_333523_c2.ok, hp.1, bne_iff_ne.mpr hp.1,
        Bool.true_and, ih (h - 1) hp.2]

private lemma ok_wrap_of_ok (u : List Bool) (hu : OMA.S_mo_333523_c2.ok u 0 = true) :
    OMA.S_mo_333523_c2.ok (true :: (u ++ [false])) 0 = true := by
  have hgen : ∀ (w : List Bool) (h : ℕ), okShift w h 0 = true → okShift (w ++ [false]) (h + 1) 0 = true := by
    intro w h hw
    induction w generalizing h with
    | nil => simp only [okShift, beq_iff_eq] at hw; subst hw; simp [okShift]
    | cons b w ih =>
      cases b with
      | true => exact ih (h + 1) hw
      | false =>
        simp only [okShift, Bool.and_eq_true, decide_eq_true_eq] at hw
        simp only [List.cons_append, okShift, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, by rw [show h + 1 - 1 = (h - 1) + 1 by omega]; exact ih (h - 1) hw.2⟩
  rw [ok_eq_okShift] at hu ⊢
  exact hgen u 0 hu

-- Characterization of `splitAux` when starting at `h > 0` with `cur ≠ []` (or `h = 0, cur = []`).
private lemma splitAux_wrap_append (u rest : List Bool) (hu : OMA.S_mo_333523_c2.ok u 0 = true) :
    OMA.S_mo_333523_c2.splitAux (true :: (u ++ [false]) ++ rest) 0 [] =
      (true :: (u ++ [false])) :: OMA.S_mo_333523_c2.splitAux rest 0 [] := by
  have hgen : ∀ (w : List Bool) (h : ℕ) (cur : List Bool), okShift w h 0 = true →
      OMA.S_mo_333523_c2.splitAux (w ++ [false] ++ rest) (h + 1) cur =
        (cur.reverse ++ w ++ [false]) :: OMA.S_mo_333523_c2.splitAux rest 0 [] := by
    intro w h cur hw
    induction w generalizing h cur with
    | nil =>
      simp only [okShift, beq_iff_eq] at hw; subst hw
      simp [OMA.S_mo_333523_c2.splitAux]
    | cons b w ih =>
      cases b with
      | true =>
        simp only [okShift] at hw
        have := ih (h + 1) (true :: cur) hw
        simp only [List.cons_append, OMA.S_mo_333523_c2.splitAux, ↓reduceIte,
          show h + 1 + 1 ≠ 0 by omega] at this ⊢
        simpa [List.reverse_cons, List.append_assoc] using this
      | false =>
        simp only [okShift, Bool.and_eq_true, decide_eq_true_eq] at hw
        have hne : h + 1 - 1 ≠ 0 := by omega
        have := ih (h - 1) (false :: cur) hw.2
        simp only [List.cons_append, OMA.S_mo_333523_c2.splitAux, Bool.false_eq_true, ↓reduceIte,
          hne] at this ⊢
        rw [show h + 1 - 1 = (h - 1) + 1 by omega]
        simpa [List.reverse_cons, List.append_assoc] using this
  rw [ok_eq_okShift] at hu
  simp only [List.cons_append, OMA.S_mo_333523_c2.splitAux, ↓reduceIte,
    show (0 : ℕ) + 1 ≠ 0 by omega]
  simpa using hgen u 0 [true] hu

-- Decomposition lemma: every nonempty Dyck path splits at its first return to 0!
private lemma ok_first_return (w : List Bool) (hw : OMA.S_mo_333523_c2.ok w 0 = true) (hne : w ≠ []) :
    ∃ (a b : List Bool),
      w = true :: (a ++ [false]) ++ b ∧
      OMA.S_mo_333523_c2.ok a 0 = true ∧
      OMA.S_mo_333523_c2.ok b 0 = true := by
  have hgen : ∀ (v : List Bool) (h : ℕ) (acc : List Bool),
      okShift v (h + 1) 0 = true →
      ∃ (a b : List Bool),
        acc.reverse ++ v = (acc.reverse ++ a ++ [false]) ++ b ∧
        okShift a h 0 = true ∧ okShift b 0 0 = true := by
    intro v h acc hv
    induction v generalizing h acc with
    | nil => simp [okShift] at hv
    | cons c v ih =>
      cases c with
      | true =>
        simp only [okShift] at hv
        obtain ⟨a, b, heq, ha, hb⟩ := ih (h + 1) (true :: acc) hv
        refine ⟨true :: a, b, ?_, ha, hb⟩
        simpa [List.reverse_cons, List.append_assoc] using heq
      | false =>
        simp only [okShift, Bool.and_eq_true, decide_eq_true_eq] at hv
        by_cases h0 : h = 0
        · subst h0
          refine ⟨[], v, by simp [List.append_assoc], by simp [okShift], hv.2⟩
        · have hv' : okShift v (h - 1 + 1) 0 = true := by
            rw [show h - 1 + 1 = h + 1 - 1 by omega]; exact hv.2
          obtain ⟨a, b, heq, ha, hb⟩ := ih (h - 1) (false :: acc) hv'
          refine ⟨false :: a, b, ?_, ?_, hb⟩
          · simpa [List.reverse_cons, List.append_assoc] using heq
          · simp only [okShift, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, ha⟩
  cases w with
  | nil => exact absurd rfl hne
  | cons c v =>
    cases c with
    | false => simp [OMA.S_mo_333523_c2.ok] at hw
    | true =>
      rw [ok_eq_okShift] at hw
      simp only [OMA.S_mo_333523_c2.ok, okShift] at hw
      obtain ⟨a, b, heq, ha, hb⟩ := hgen v 0 [] hw
      refine ⟨a, b, ?_, by rw [ok_eq_okShift]; exact ha, by rw [ok_eq_okShift]; exact hb⟩
      simpa [List.append_assoc] using congrArg (true :: ·) heq

private def irredList (m : ℕ) : List (List Bool) :=
  if m = 0 then [] else (OMA.S_mo_333523_c2.dyckPaths (m - 1)).map fun a => true :: (a ++ [false])

private lemma irredList_mem_iff (m : ℕ) (f : List Bool) :
    f ∈ irredList m ↔ 1 ≤ m ∧ ∃ a, a ∈ OMA.S_mo_333523_c2.dyckPaths (m - 1) ∧ f = true :: (a ++ [false]) := by
  unfold irredList
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm]; simp only [List.mem_map, show 1 ≤ m by omega, true_and]
    exact ⟨fun ⟨a, ha, hf⟩ => ⟨a, ha, hf.symm⟩, fun ⟨a, ha, hf⟩ => ⟨a, ha, hf.symm⟩⟩

private lemma irredList_nodup (m : ℕ) : (irredList m).Nodup := by
  unfold irredList
  split_ifs
  · exact List.nodup_nil
  · refine (dyckPaths_nodup (m - 1)).map fun a1 a2 h => ?_
    simp only [List.cons.injEq, true_and] at h
    exact List.append_inj_left' h rfl

private lemma ok_len_even : ∀ (w : List Bool) (h : ℕ), OMA.S_mo_333523_c2.ok w h = true → (w.length + h) % 2 = 0
  | [], h, hw => by simp only [OMA.S_mo_333523_c2.ok, beq_iff_eq] at hw; subst hw; simp
  | true :: w, h, hw => by
    have := ok_len_even w (h + 1) hw; simp only [List.length_cons]; omega
  | false :: w, h, hw => by
    simp only [OMA.S_mo_333523_c2.ok, Bool.and_eq_true, bne_iff_ne] at hw
    have := ok_len_even w (h - 1) hw.2; simp only [List.length_cons]; omega

private lemma factors_spec (w : List Bool) (hw : OMA.S_mo_333523_c2.ok w 0 = true) :
    (∀ f ∈ OMA.S_mo_333523_c2.factors w, f ∈ irredList (f.length / 2)) ∧
    ((OMA.S_mo_333523_c2.factors w).map fun f => f.length / 2).sum = w.length / 2 := by
  suffices h : ∀ n (v : List Bool), v.length = n → OMA.S_mo_333523_c2.ok v 0 = true →
      (∀ f ∈ OMA.S_mo_333523_c2.factors v, f ∈ irredList (f.length / 2)) ∧
      ((OMA.S_mo_333523_c2.factors v).map fun f => f.length / 2).sum = v.length / 2 from
    h w.length w rfl hw
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hlen hv
    by_cases hnil : v = []
    · subst hnil; simp [OMA.S_mo_333523_c2.factors, OMA.S_mo_333523_c2.splitAux]
    · obtain ⟨a, b, heq, ha, hb⟩ := ok_first_return v hv hnil
      have hfac : OMA.S_mo_333523_c2.factors v = (true :: (a ++ [false])) :: OMA.S_mo_333523_c2.factors b := by
        unfold OMA.S_mo_333523_c2.factors; rw [heq]; exact splitAux_wrap_append a b ha
      have ha_ev := ok_len_even a 0 ha
      have hb_ev := ok_len_even b 0 hb
      have hlen_eq : v.length = a.length + 2 + b.length := by rw [heq]; simp; omega
      obtain ⟨hbf, hbs⟩ := ih b.length (by omega) b rfl hb
      rw [hfac]
      constructor
      · intro f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · rw [irredList_mem_iff]
          have hfl : (true :: (a ++ [false])).length / 2 = a.length / 2 + 1 := by simp; omega
          rw [hfl]
          exact ⟨by omega, a, (mem_dyckPaths_iff (a.length / 2) a).mpr ⟨by omega, ha⟩, rfl⟩
        · exact hbf f hf
      · simp only [List.map_cons, List.sum_cons, hbs]
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega

private lemma flatten_ok_and_factors (L : List (List Bool))
    (hL : ∀ f ∈ L, f ∈ irredList (f.length / 2)) :
    OMA.S_mo_333523_c2.ok L.flatten 0 = true ∧
    OMA.S_mo_333523_c2.factors L.flatten = L ∧
    L.flatten.length = 2 * (L.map fun f => f.length / 2).sum := by
  induction L with
  | nil => simp [OMA.S_mo_333523_c2.ok, OMA.S_mo_333523_c2.factors, OMA.S_mo_333523_c2.splitAux]
  | cons f fs ih =>
    have hf := (irredList_mem_iff (f.length / 2) f).mp (hL f (by simp))
    obtain ⟨hm1, a, ha, rfl⟩ := hf
    have ha_ok := ((mem_dyckPaths_iff _ a).mp ha).2
    have ha_len := ((mem_dyckPaths_iff _ a).mp ha).1
    obtain ⟨hfs_ok, hfs_fac, hfs_len⟩ := ih (fun g hg => hL g (by simp [hg]))
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.flatten_cons]
      rw [ok_append_right _ _ 0 (ok_wrap_of_ok a ha_ok), hfs_ok]
    · unfold OMA.S_mo_333523_c2.factors
      simp only [List.flatten_cons]
      rw [splitAux_wrap_append a fs.flatten ha_ok]
      exact congrArg _ hfs_fac
    · rw [List.flatten_cons, List.length_append, List.length_cons, List.length_append,
        List.length_cons, List.length_nil, List.map_cons, List.sum_cons, hfs_len, ha_len]
      omega

private lemma irred_length_even (m : ℕ) (f : List Bool) (hf : f ∈ irredList m) : f.length = 2 * m := by
  obtain ⟨hm1, a, ha, rfl⟩ := (irredList_mem_iff m f).mp hf
  have := ((mem_dyckPaths_iff _ a).mp ha).1
  simp; omega

-- Step 3: Dyck paths count = Catalan number!

private lemma card_dyckPaths_clean (n : ℕ) : (OMA.S_mo_333523_c2.dyckPaths n).length = catalan n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [← List.toFinset_card_of_nodup (dyckPaths_nodup n)]
    cases n with
    | zero =>
      have : (OMA.S_mo_333523_c2.dyckPaths 0).toFinset = {[]} := by
        ext w; simp [mem_dyckPaths_iff]
        rintro rfl; rfl
      rw [this, card_singleton, catalan_zero]
    | succ k =>
      rw [catalan_succ]
      let T := Finset.univ.sigma fun i : Fin (k + 1) =>
        (OMA.S_mo_333523_c2.dyckPaths i.1).toFinset ×ˢ (OMA.S_mo_333523_c2.dyckPaths (k - i.1)).toFinset
      have hcardT : T.card = ∑ i : Fin (k + 1), catalan i.1 * catalan (k - i.1) := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_product, List.toFinset_card_of_nodup (dyckPaths_nodup i.1),
          List.toFinset_card_of_nodup (dyckPaths_nodup (k - i.1)), ih i.1 (by omega), ih (k - i.1) (by omega)]
      rw [← hcardT]; symm
      refine Finset.card_bij (fun x _ => true :: (x.2.1 ++ [false]) ++ x.2.2) ?_ ?_ ?_
      · rintro ⟨i, ⟨a, b⟩⟩ hx
        simp only [T, mem_sigma, mem_univ, true_and, mem_product, List.mem_toFinset, mem_dyckPaths_iff] at hx ⊢
        refine ⟨by simp [hx.1.1, hx.2.1]; omega, ?_⟩
        rw [ok_append_right _ _ 0 (ok_wrap_of_ok a hx.1.2), hx.2.2]
      · rintro ⟨i1, ⟨a1, b1⟩⟩ hx1 ⟨i2, ⟨a2, b2⟩⟩ hx2 heq
        simp only [T, mem_sigma, mem_univ, true_and, mem_product, List.mem_toFinset, mem_dyckPaths_iff] at hx1 hx2
        have hf1 := splitAux_wrap_append a1 b1 hx1.1.2
        have hf2 := splitAux_wrap_append a2 b2 hx2.1.2
        have hfeq := congrArg (fun w => OMA.S_mo_333523_c2.splitAux w 0 []) heq
        rw [hf1, hf2] at hfeq
        simp only [List.cons.injEq] at hfeq
        have ha_eq : a1 = a2 := List.append_inj_left' hfeq.1.2 rfl
        have hi_eq : i1 = i2 := Fin.ext (by have := hx1.1.1; have := hx2.1.1; rw [ha_eq] at hx1; omega)
        subst hi_eq; subst ha_eq
        have hb_eq : b1 = b2 := by
          have h' : true :: (a1 ++ false :: b1) = true :: (a1 ++ false :: b2) := by
            simpa [List.append_assoc] using heq
          simpa using h'
        subst hb_eq; rfl
      · intro w hw
        simp only [List.mem_toFinset, mem_dyckPaths_iff] at hw
        obtain ⟨a, b, heq, ha, hb⟩ := ok_first_return w hw.2 (by intro h; subst h; simp at hw)
        have ha_ev := ok_len_even a 0 ha
        have hb_ev := ok_len_even b 0 hb
        have hlen : a.length + 2 + b.length = 2 * (k + 1) := by rw [heq] at hw; simp at hw; omega
        let i : Fin (k + 1) := ⟨a.length / 2, by omega⟩
        refine ⟨⟨i, ⟨a, b⟩⟩, ?_, heq.symm⟩
        simp only [T, mem_sigma, mem_univ, true_and, mem_product, List.mem_toFinset, mem_dyckPaths_iff]
        exact ⟨⟨by dsimp only [i]; omega, ha⟩, ⟨by dsimp only [i]; omega, hb⟩⟩

-- Step 4: Identify `classes n` with coefficient of `X^n` in `∏_{m=1}^N (1 - X^m)^{-cat(m-1)}`.

private noncomputable def invOneSub (m : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if m ∣ n then 1 else 0

private lemma one_sub_X_pow_mul_invOneSub (m : ℕ) (hm : 1 ≤ m) :
    ((1 : ℚ⟦X⟧) - X ^ m) * invOneSub m = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one, invOneSub, coeff_mk]
  by_cases hlt : m ≤ n
  · rw [if_pos hlt, coeff_mk]
    by_cases hn0 : n = 0
    · omega
    · rw [if_neg hn0]
      have hdiv : m ∣ n ↔ m ∣ n - m :=
        ⟨fun ⟨c, hc⟩ => ⟨c - 1, by
          cases c with
          | zero => simp at hc; omega
          | succ c =>
            rw [Nat.add_sub_cancel]
            have hmc : m * (c + 1) = m * c + m := by ring
            omega⟩,
         fun ⟨c, hc⟩ => ⟨c + 1, by
          have hmc : m * (c + 1) = m * c + m := by ring
          omega⟩⟩
      by_cases hd : m ∣ n <;> simp [hd, hdiv.mp, mt hdiv.mpr]
  · rw [if_neg hlt, sub_zero]
    by_cases hn0 : n = 0
    · simp [hn0]
    · rw [if_neg hn0]; exact if_neg fun ⟨c, hc⟩ => by
        cases c with | zero => simp at hc; exact hn0 hc | succ c => nlinarith

private lemma coeff_prod_invOneSub (I : Finset (List Bool)) (hI : ∀ f ∈ I, 1 ≤ f.length / 2) (n : ℕ) :
    coeff n (∏ f ∈ I, invOneSub (f.length / 2)) =
      (((Fintype.piFinset fun _ : I => range (n + 1)).filter
        fun cnt => ∑ f : I, cnt f * (f.1.length / 2) = n).card : ℚ) := by
  induction I using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, coeff_one]
    have hcard : ((Fintype.piFinset fun _ : (∅ : Finset (List Bool)) => range (n + 1)).filter
        fun cnt => ∑ f : (∅ : Finset (List Bool)), cnt f * (f.1.length / 2) = n).card =
        if n = 0 then 1 else 0 := by
      have huniq : (Fintype.piFinset fun _ : (∅ : Finset (List Bool)) => range (n + 1)) =
          {fun f => False.elim (Finset.notMem_empty f.1 f.2)} := by
        ext cnt; simp only [Fintype.mem_piFinset, mem_singleton]
        exact ⟨fun _ => funext fun f => False.elim (Finset.notMem_empty f.1 f.2),
               fun _ f => False.elim (Finset.notMem_empty f.1 f.2)⟩
      rw [huniq]
      by_cases hn0 : n = 0 <;> simp [hn0, Ne.symm]
    rw [hcard]; split_ifs <;> simp
  | @insert g s hg ih =>
    rw [Finset.prod_insert hg, coeff_mul]
    set d := g.length / 2
    have hd : 1 ≤ d := hI g (Finset.mem_insert_self g s)
    have hs : ∀ f ∈ s, 1 ≤ f.length / 2 := fun f hf => hI f (Finset.mem_insert_of_mem hf)
    have hsum_eq' : ∑ p ∈ HasAntidiagonal.antidiagonal n,
        coeff p.1 (invOneSub d) * coeff p.2 (∏ f ∈ s, invOneSub (f.length / 2)) =
        ∑ r ∈ range (n + 1), if r * d ≤ n then coeff (n - r * d) (∏ f ∈ s, invOneSub (f.length / 2)) else 0 := by
      trans ∑ k ∈ (range (n + 1)).filter (fun k => d ∣ k), coeff (n - k) (∏ f ∈ s, invOneSub (f.length / 2))
      · calc ∑ p ∈ HasAntidiagonal.antidiagonal n, coeff p.1 (invOneSub d) * coeff p.2 (∏ f ∈ s, invOneSub (f.length / 2))
            = ∑ k ∈ range (n + 1), coeff k (invOneSub d) * coeff (n - k) (∏ f ∈ s, invOneSub (f.length / 2)) := by
              refine Finset.sum_nbij' (fun p => p.1) (fun k => (k, n - k)) ?_ ?_ ?_ ?_ ?_
              · intro p hp; rw [HasAntidiagonal.mem_antidiagonal] at hp; exact mem_range.mpr (by omega)
              · intro k hk; rw [HasAntidiagonal.mem_antidiagonal]; simp only [mem_range] at hk; omega
              · intro p hp; rw [HasAntidiagonal.mem_antidiagonal] at hp; exact Prod.ext rfl (by omega)
              · intro _ _; rfl
              · intro p hp; rw [HasAntidiagonal.mem_antidiagonal] at hp; rw [show n - p.1 = p.2 by omega]
          _ = ∑ k ∈ range (n + 1), if d ∣ k then coeff (n - k) (∏ f ∈ s, invOneSub (f.length / 2)) else 0 := by
              refine Finset.sum_congr rfl fun k _ => by simp only [invOneSub, coeff_mk]; split_ifs <;> simp
          _ = ∑ k ∈ (range (n + 1)).filter (fun k => d ∣ k), coeff (n - k) (∏ f ∈ s, invOneSub (f.length / 2)) := by
              rw [Finset.sum_filter]
      · rw [← Finset.sum_filter]
        refine Finset.sum_nbij' (fun k => k / d) (fun r => r * d) ?_ ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_filter, mem_range] at hk ⊢
          have := Nat.div_mul_cancel hk.2
          exact ⟨(Nat.div_le_self k d).trans_lt hk.1, by omega⟩
        · intro r hr; simp only [mem_filter, mem_range] at hr ⊢
          exact ⟨by omega, dvd_mul_left d r⟩
        · intro k hk; simp only [mem_filter] at hk; exact Nat.div_mul_cancel hk.2
        · intro r _; exact Nat.mul_div_cancel r (by omega)
        · intro k hk; simp only [mem_filter] at hk; rw [Nat.div_mul_cancel hk.2]
    rw [hsum_eq']
    have hcoe : ∀ r, (if r * d ≤ n then coeff (n - r * d) (∏ f ∈ s, invOneSub (f.length / 2)) else 0) =
      (((if r * d ≤ n then ((Fintype.piFinset fun _ : s => range (n - r * d + 1)).filter
        fun cnt => ∑ f : s, cnt f * (f.1.length / 2) = n - r * d).card else 0) : ℕ) : ℚ) := fun r => by
      by_cases h : r * d ≤ n
      · rw [if_pos h, if_pos h, ih hs (n - r * d)]
      · rw [if_neg h, if_neg h]; simp
    rw [Finset.sum_congr rfl fun r _ => hcoe r, ← Nat.cast_sum]
    congr 1
    let LHS := (Fintype.piFinset fun _ : (insert g s : Finset (List Bool)) => range (n + 1)).filter
      fun cnt => ∑ f : (insert g s : Finset (List Bool)), cnt f * (f.1.length / 2) = n
    have hpart : LHS.card = ∑ r ∈ range (n + 1), (LHS.filter fun cnt => cnt ⟨g, Finset.mem_insert_self g s⟩ = r).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext cnt; simp only [LHS, mem_biUnion, mem_filter, Fintype.mem_piFinset, mem_range]
        exact ⟨fun h => ⟨cnt ⟨g, Finset.mem_insert_self g s⟩, h.1 _, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro r1 _ r2 _ hne; refine Finset.disjoint_left.mpr fun cnt h1 h2 => hne ?_
        simp only [mem_filter] at h1 h2; exact h1.2.symm.trans h2.2
    rw [hpart]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [mem_range] at hr
    by_cases hle : r * d ≤ n
    · rw [if_pos hle]; symm
      refine Finset.card_bij (fun cnt _ (f : s) => cnt ⟨f.1, Finset.mem_insert_of_mem f.2⟩) ?_ ?_ ?_
      · intro cnt hcnt
        simp only [LHS, mem_filter, Fintype.mem_piFinset, mem_range] at hcnt ⊢
        have hsum_split : ∑ f : (insert g s : Finset (List Bool)), cnt f * (f.1.length / 2) =
            cnt ⟨g, Finset.mem_insert_self g s⟩ * d + ∑ f : s, cnt ⟨f.1, Finset.mem_insert_of_mem f.2⟩ * (f.1.length / 2) := by
          have := Finset.add_sum_erase Finset.univ
            (fun f : (insert g s : Finset (List Bool)) => cnt f * (f.1.length / 2))
            (Finset.mem_univ ⟨g, Finset.mem_insert_self g s⟩)
          rw [← this]; congr 1
          refine Finset.sum_bij (fun f hf => ⟨f.1, by
              have hne : f.1 ≠ g := fun h => (Finset.mem_erase.mp hf).1 (Subtype.ext h)
              exact (Finset.mem_insert.mp f.2).resolve_left hne⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : s → List Bool) h))
            (fun (f : s) _ => ⟨⟨f.1, Finset.mem_insert_of_mem f.2⟩,
              Finset.mem_erase.mpr ⟨fun h => hg (by
                have hfeq : f.1 = g := by
                  have h1 := congrArg (fun x : ↥(insert g s) => x.val) h
                  exact h1
                rw [← hfeq]; exact f.2), Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hcnt.2] at hsum_split
        have hsub_sum : ∑ f : s, cnt ⟨f.1, Finset.mem_insert_of_mem f.2⟩ * (f.1.length / 2) = n - r * d := by omega
        refine ⟨fun f => ?_, hsub_sum⟩
        have h1 := Finset.single_le_sum (f := fun f' : s => cnt ⟨f'.1, Finset.mem_insert_of_mem f'.2⟩ * (f'.1.length / 2))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
        have hf1 := hs f.1 f.2
        nlinarith
      · intro c1 hc1 c2 hc2 h
        simp only [mem_filter] at hc1 hc2
        funext ⟨f, hf⟩
        by_cases hfg : f = g
        · subst hfg; exact hc1.2.trans hc2.2.symm
        · exact congrFun h ⟨f, (Finset.mem_insert.mp hf).resolve_left hfg⟩
      · intro sub hsub
        simp only [LHS, mem_filter, Fintype.mem_piFinset, mem_range] at hsub ⊢
        let cnt : ↥(insert g s) → ℕ :=
          fun (f : ↥(insert g s)) => if h : f.1 = g then r else sub ⟨f.1, (Finset.mem_insert.mp f.2).resolve_left h⟩
        refine ⟨cnt, ⟨⟨?_, ?_⟩, by simp [cnt]⟩, ?_⟩
        · intro ⟨f, hf⟩; by_cases hfg : f = g
          · simp [cnt, hfg, hr]
          · have := hsub.1 ⟨f, (Finset.mem_insert.mp hf).resolve_left hfg⟩
            simp [cnt, hfg]; omega
        · have := Finset.add_sum_erase Finset.univ
            (fun f : (insert g s : Finset (List Bool)) => cnt f * (f.1.length / 2))
            (Finset.mem_univ ⟨g, Finset.mem_insert_self g s⟩)
          rw [← this, show cnt ⟨g, Finset.mem_insert_self g s⟩ = r by simp [cnt]]
          have hrest : ∑ f ∈ Finset.univ.erase ⟨g, Finset.mem_insert_self g s⟩, cnt f * (f.1.length / 2) =
              ∑ f : s, sub f * (f.1.length / 2) :=
            Finset.sum_bij (fun f hf => ⟨f.1, by
                have hne : f.1 ≠ g := fun h => (Finset.mem_erase.mp hf).1 (Subtype.ext h)
                exact (Finset.mem_insert.mp f.2).resolve_left hne⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : ↥s => x.val) h))
              (fun f _ => ⟨⟨f.1, Finset.mem_insert_of_mem f.2⟩,
                Finset.mem_erase.mpr ⟨fun h => hg (by
                  have hfeq : f.1 = g := congrArg (fun x : ↥(insert g s) => x.val) h
                  rw [← hfeq]; exact f.2), Finset.mem_univ _⟩, rfl⟩)
              (fun f hf => by
                have hne : f.1 ≠ g := fun h => (Finset.mem_erase.mp hf).1 (Subtype.ext h)
                simp [cnt, hne])
          rw [hrest, hsub.2]
          change r * d + (n - r * d) = n
          omega
        · funext (f : s); have hne : f.1 ≠ g := fun h => hg (h ▸ f.2); simp [cnt, hne]
    · rw [if_neg hle]
      symm; refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun cnt hcnt hcr => hle ?_)
      simp only [LHS, mem_filter] at hcnt
      have h1 := Finset.single_le_sum (f := fun f : (insert g s : Finset (List Bool)) => cnt f * (f.1.length / 2))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨g, Finset.mem_insert_self g s⟩)
      rw [hcr, hcnt.2] at h1; exact h1

private noncomputable def Fser (N : ℕ) : ℚ⟦X⟧ :=
  ∏ m ∈ Icc 1 N, (invOneSub m) ^ (OMA.S_mo_333523_c2.cat (m - 1))

private lemma coeff_Fser_eq_classes (N n : ℕ) (hn : n ≤ N) :
    coeff n (Fser N) = (OMA.S_mo_333523_c2.classes n : ℚ) := by
  let I : Finset (List Bool) := (Icc 1 N).biUnion fun m => (irredList m).toFinset
  have hI_len : ∀ f ∈ I, 1 ≤ f.length / 2 ∧ f.length / 2 ≤ N := by
    intro f hf
    simp only [I, mem_biUnion, mem_Icc, List.mem_toFinset] at hf
    rcases hf with ⟨m, ⟨hm1, hmN⟩, hfm⟩
    have := irred_length_even m f hfm
    omega
  have hF_eq : Fser N = ∏ f ∈ I, invOneSub (f.length / 2) := by
    unfold Fser
    rw [Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun m hm => ?_
      simp only [mem_Icc] at hm
      calc (invOneSub m) ^ (OMA.S_mo_333523_c2.cat (m - 1))
          = (invOneSub m) ^ ((irredList m).toFinset.card) := by
            congr 1; rw [List.toFinset_card_of_nodup (irredList_nodup m)]
            unfold irredList; rw [if_neg (by omega), List.length_map, card_dyckPaths_clean, cat_eq_catalan]
        _ = ∏ _f ∈ (irredList m).toFinset, invOneSub m := by rw [Finset.prod_const]
        _ = ∏ f ∈ (irredList m).toFinset, invOneSub (f.length / 2) :=
            Finset.prod_congr rfl fun f hf => by
              have := irred_length_even m f (List.mem_toFinset.mp hf)
              rw [show f.length / 2 = m by omega]
    · intro m1 _ m2 _ hne
      refine Finset.disjoint_left.mpr fun f h1 h2 => hne ?_
      have l1 := irred_length_even m1 f (List.mem_toFinset.mp h1)
      have l2 := irred_length_even m2 f (List.mem_toFinset.mp h2)
      omega
  rw [hF_eq, coeff_prod_invOneSub I (fun f hf => (hI_len f hf).1) n]
  congr 1
  unfold OMA.S_mo_333523_c2.classes
  rw [← List.card_toFinset]
  let cntSet := (Fintype.piFinset fun _ : I => range (n + 1)).filter
    fun cnt => ∑ f : I, cnt f * (f.1.length / 2) = n
  refine Finset.card_bij
    (fun cnt _ => ∑ f : I, Multiset.replicate (cnt f) f.1) ?_ ?_ ?_
  · intro cnt hcnt
    simp only [cntSet, mem_filter, Fintype.mem_piFinset, mem_range] at hcnt
    let M : Multiset (List Bool) := ∑ f : I, Multiset.replicate (cnt f) f.1
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨M.toList.flatten, ?_, ?_⟩
    · have hM_irred : ∀ g ∈ M.toList, g ∈ irredList (g.length / 2) := by
        intro g hg
        rw [Multiset.mem_toList] at hg
        change g ∈ ∑ f : I, Multiset.replicate (cnt f) f.1 at hg
        rw [Multiset.mem_sum] at hg
        rcases hg with ⟨f, _, hgf⟩
        have hgeq : g = f.1 := Multiset.eq_of_mem_replicate hgf
        subst hgeq
        have hfi := f.2
        simp only [I, mem_biUnion, mem_Icc, List.mem_toFinset] at hfi
        rcases hfi with ⟨m, _, hfm⟩
        have := irred_length_even m f.1 hfm
        rwa [show f.1.length / 2 = m by omega]
      obtain ⟨hok, _, hlen⟩ := flatten_ok_and_factors M.toList hM_irred
      rw [mem_dyckPaths_iff]
      refine ⟨?_, hok⟩
      rw [hlen]
      have hsum : (M.toList.map fun f => f.length / 2).sum = n := by
        have hmap_sum : ∀ (s : Finset I),
            ((∑ f ∈ s, Multiset.replicate (cnt f) f.1).map (fun g => g.length / 2)).sum =
            ∑ f ∈ s, cnt f * (f.1.length / 2) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t hat ih =>
            rw [Finset.sum_insert hat, Finset.sum_insert hat, Multiset.map_add, Multiset.sum_add, ih]
            simp
        calc (M.toList.map fun f => f.length / 2).sum
            = (M.map fun f => f.length / 2).sum := by
              rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
          _ = ∑ f : I, cnt f * (f.1.length / 2) := hmap_sum Finset.univ
          _ = n := hcnt.2
      rw [hsum]
    · have hM_irred : ∀ g ∈ M.toList, g ∈ irredList (g.length / 2) := by
        intro g hg
        rw [Multiset.mem_toList] at hg
        change g ∈ ∑ f : I, Multiset.replicate (cnt f) f.1 at hg
        rw [Multiset.mem_sum] at hg
        rcases hg with ⟨f, _, hgf⟩
        have hgeq : g = f.1 := Multiset.eq_of_mem_replicate hgf
        subst hgeq
        have hfi := f.2
        simp only [I, mem_biUnion, mem_Icc, List.mem_toFinset] at hfi
        rcases hfi with ⟨m, _, hfm⟩
        have := irred_length_even m f.1 hfm
        rwa [show f.1.length / 2 = m by omega]
      rw [(flatten_ok_and_factors M.toList hM_irred).2.1, Multiset.coe_toList]
  · intro c1 _ c2 _ heq
    funext f
    have hcount := congrArg (fun M : Multiset (List Bool) => M.count f.1) heq
    simp only [Multiset.count_sum'] at hcount
    have hside : ∀ c : I → ℕ, ∑ g : I, (Multiset.replicate (c g) g.1).count f.1 = c f := fun c => by
      rw [Finset.sum_eq_single f]
      · simp
      · intro g _ hne; exact Multiset.count_eq_zero.mpr fun hm => hne (Subtype.ext (Multiset.eq_of_mem_replicate hm).symm)
      · intro h; exact absurd (Finset.mem_univ f) h
    rw [hside c1, hside c2] at hcount; exact hcount
  · intro M hM
    rw [List.mem_toFinset, List.mem_map] at hM
    rcases hM with ⟨w, hw, rfl⟩
    have hw_m := (mem_dyckPaths_iff n w).mp hw
    obtain ⟨hf_irred, hf_sum⟩ := factors_spec w hw_m.2
    have hmem_I : ∀ f ∈ OMA.S_mo_333523_c2.factors w, f ∈ I := by
      intro f hf
      have hle_sum := List.single_le_sum (fun _ _ => Nat.zero_le _) (f.length / 2)
        (List.mem_map_of_mem (f := fun g : List Bool => g.length / 2) hf)
      have hpos : 1 ≤ f.length / 2 := ((irredList_mem_iff (f.length / 2) f).mp (hf_irred f hf)).1
      simp only [I, mem_biUnion, mem_Icc, List.mem_toFinset]
      exact ⟨f.length / 2, ⟨hpos, by rw [hf_sum, hw_m.1] at hle_sum; omega⟩, hf_irred f hf⟩
    let cnt : I → ℕ := fun f => ((OMA.S_mo_333523_c2.factors w : Multiset (List Bool)).count f.1)
    refine ⟨cnt, ?_, ?_⟩
    · simp only [cntSet, mem_filter, Fintype.mem_piFinset, mem_range]
      have hsum_eq : ∑ f : I, cnt f * (f.1.length / 2) = n := by
        have hcount_sum : ∀ (M : Multiset (List Bool)), (∀ g ∈ M, g ∈ I) →
            ∑ g ∈ I, M.count g * (g.length / 2) = (M.map fun g => g.length / 2).sum := by
          intro M hMI
          induction M using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            have haI : a ∈ I := hMI a (Multiset.mem_cons_self a s)
            have hsI : ∀ g ∈ s, g ∈ I := fun g hg => hMI g (Multiset.mem_cons_of_mem hg)
            simp only [Multiset.map_cons, Multiset.sum_cons, ← ih hsI]
            have h1 := Finset.add_sum_erase I (fun g => (a ::ₘ s).count g * (g.length / 2)) haI
            have h2 := Finset.add_sum_erase I (fun g => s.count g * (g.length / 2)) haI
            rw [← h1, ← h2]
            have hrest : ∑ g ∈ I.erase a, (a ::ₘ s).count g * (g.length / 2) =
                ∑ g ∈ I.erase a, s.count g * (g.length / 2) :=
              Finset.sum_congr rfl fun g hg => by rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hg).1]
            rw [hrest, Multiset.count_cons_self]; ring
        have h1 : ∑ f : I, cnt f * (f.1.length / 2) =
            ((OMA.S_mo_333523_c2.factors w : Multiset (List Bool)).map fun g => g.length / 2).sum := by
          calc ∑ f : I, cnt f * (f.1.length / 2)
              = ∑ g ∈ I, (OMA.S_mo_333523_c2.factors w : Multiset (List Bool)).count g * (g.length / 2) :=
                Finset.sum_coe_sort I (fun g => (OMA.S_mo_333523_c2.factors w : Multiset (List Bool)).count g * (g.length / 2))
            _ = ((OMA.S_mo_333523_c2.factors w : Multiset (List Bool)).map fun g => g.length / 2).sum :=
                hcount_sum _ fun g hg => hmem_I g (Multiset.mem_coe.mp hg)
        rw [h1, Multiset.map_coe, Multiset.sum_coe, hf_sum, hw_m.1]; omega
      refine ⟨fun f => ?_, hsum_eq⟩
      have h1 := Finset.single_le_sum (f := fun g : I => cnt g * (g.1.length / 2))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
      have := (hI_len f.1 f.2).1; nlinarith
    · ext g
      have hcount_sum_I : ∀ (s : Finset I) (c : I → ℕ),
          (∑ f ∈ s, Multiset.replicate (c f) f.1).count g =
          ∑ f ∈ s, (Multiset.replicate (c f) f.1).count g := by
        intro s c
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat, Multiset.count_add, ih]
      rw [hcount_sum_I Finset.univ cnt]
      by_cases hg : g ∈ I
      · rw [Finset.sum_eq_single (⟨g, hg⟩ : I)]
        · simp [cnt]
        · intro f _ hne; exact Multiset.count_eq_zero.mpr fun hm => hne (Subtype.ext (Multiset.eq_of_mem_replicate hm).symm)
        · intro h; exact absurd (Finset.mem_univ (⟨g, hg⟩ : I)) h
      · rw [Multiset.count_eq_zero.mpr fun hm => hg (hmem_I g (Multiset.mem_coe.mp hm))]
        refine Finset.sum_eq_zero fun f _ => Multiset.count_eq_zero.mpr fun hm => ?_
        have := Multiset.eq_of_mem_replicate hm; exact hg (this ▸ f.2)

-- Step 5: Differential equation `d/dX Fser = Fser * d/dX Sser` and `d/dX Gser = Gser * d/dX Sser` mod `X^N`!

private noncomputable def Sser (N : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun i => if 1 ≤ i ∧ i ≤ N then OMA.S_mo_333523_c2.sCoeff i else 0

private noncomputable def Gser (N : ℕ) : ℚ⟦X⟧ :=
  ∑ j ∈ range (N + 1), ((j.factorial : ℚ)⁻¹) • (Sser N) ^ j

private lemma coeff_powS_eq_pow_Sser (N j : ℕ) :
    ∀ i ≤ N, (OMA.S_mo_333523_c2.powS N j).getD i 0 = coeff i ((Sser N) ^ j) := by
  induction j with
  | zero =>
    intro i hi
    simp only [OMA.S_mo_333523_c2.powS, pow_zero, coeff_one]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  | succ j ih =>
    intro i hi
    simp only [OMA.S_mo_333523_c2.powS, OMA.S_mo_333523_c2.mulL, pow_succ, coeff_mul]
    have hlen : (OMA.S_mo_333523_c2.powS N j).length = N + 1 := by
      clear ih i hi; induction j with
      | zero => simp [OMA.S_mo_333523_c2.powS]
      | succ k ihk => simp [OMA.S_mo_333523_c2.powS, OMA.S_mo_333523_c2.mulL, ihk]
    rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega)]
    simp only [List.getElem_map, List.getElem_range]
    trans ∑ t ∈ range (i + 1), coeff t ((Sser N) ^ j) * coeff (i - t) (Sser N)
    · refine Finset.sum_congr rfl fun t ht => ?_
      simp only [mem_range] at ht
      rw [ih t (by omega)]
      congr 1
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, Sser, coeff_mk]
      by_cases h0 : i - t = 0
      · rw [h0]; simp [OMA.S_mo_333523_c2.sCoeff]
      · rw [if_pos ⟨by omega, by omega⟩]
    · symm
      refine Finset.sum_nbij' (fun p => p.1) (fun t => (t, i - t)) ?_ ?_ ?_ ?_ ?_
      · intro p hp; rw [HasAntidiagonal.mem_antidiagonal] at hp; exact mem_range.mpr (by omega)
      · intro t ht; rw [HasAntidiagonal.mem_antidiagonal]; simp only [mem_range] at ht; omega
      · intro p hp; rw [HasAntidiagonal.mem_antidiagonal] at hp; exact Prod.ext rfl (by omega)
      · intro _ _; rfl
      · intro p hp; rw [HasAntidiagonal.mem_antidiagonal] at hp; rw [show i - p.1 = p.2 by omega]

private lemma coeff_Gser_eq_expCoeff (N : ℕ) :
    coeff N (Gser N) = OMA.S_mo_333523_c2.expCoeff N := by
  unfold Gser OMA.S_mo_333523_c2.expCoeff
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_smul, smul_eq_mul, coeff_powS_eq_pow_Sser N j N le_rfl, div_eq_inv_mul]

private lemma derivative_invOneSub (m : ℕ) (hm : 1 ≤ m) :
    d⁄dX ℚ (invOneSub m) = (m : ℚ) • (X ^ (m - 1) * (invOneSub m) ^ 2) := by
  have hmul := congrArg (d⁄dX ℚ) (one_sub_X_pow_mul_invOneSub m hm)
  rw [Derivation.leibniz, derivative_one, map_sub, derivative_one, zero_sub, derivative_pow,
    derivative_X, mul_one] at hmul
  have hmul' : ((1 : ℚ⟦X⟧) - X ^ m) * d⁄dX ℚ (invOneSub m) =
      (m : ℚ) • (X ^ (m - 1) * invOneSub m) := by
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def, map_natCast] at hmul ⊢
    linear_combination hmul
  have hstep := congrArg (invOneSub m * ·) hmul'
  rw [← mul_assoc, mul_comm (invOneSub m), one_sub_X_pow_mul_invOneSub m hm, one_mul] at hstep
  rw [hstep, mul_smul_comm]; congr 1; ring

private lemma derivative_Fser (N : ℕ) :
    d⁄dX ℚ (Fser N) = Fser N * ∑ m ∈ Icc 1 N,
      ((OMA.S_mo_333523_c2.cat (m - 1) * m : ℕ) : ℚ) • (X ^ (m - 1) * invOneSub m) := by
  have hprod : ∀ (s : Finset ℕ), (∀ m ∈ s, 1 ≤ m) →
      d⁄dX ℚ (∏ m ∈ s, (invOneSub m) ^ (OMA.S_mo_333523_c2.cat (m - 1))) =
      (∏ m ∈ s, (invOneSub m) ^ (OMA.S_mo_333523_c2.cat (m - 1))) *
        ∑ m ∈ s, ((OMA.S_mo_333523_c2.cat (m - 1) * m : ℕ) : ℚ) • (X ^ (m - 1) * invOneSub m) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [derivative_one]
    | @insert m t hmt ih =>
      have hm1 : 1 ≤ m := hs m (Finset.mem_insert_self m t)
      have ht : ∀ r ∈ t, 1 ≤ r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
      rw [Finset.prod_insert hmt, Finset.sum_insert hmt, Derivation.leibniz, ih ht, derivative_pow,
        derivative_invOneSub m hm1]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def, map_natCast, map_mul,
        Nat.cast_mul, nsmul_eq_mul]
      set c := OMA.S_mo_333523_c2.cat (m - 1)
      cases c with
      | zero => simp
      | succ k => simp only [pow_succ, Nat.add_sub_cancel]; push_cast; ring
  exact hprod (Icc 1 N) fun m hm => (mem_Icc.mp hm).1

private lemma coeff_logDeriv_eq_derivative_Sser (N k : ℕ) (hk : k < N) :
    coeff k (∑ m ∈ Icc 1 N,
      ((OMA.S_mo_333523_c2.cat (m - 1) * m : ℕ) : ℚ) • (X ^ (m - 1) * invOneSub m)) =
    coeff k (d⁄dX ℚ (Sser N)) := by
  rw [coeff_derivative, Sser, coeff_mk, if_pos ⟨by omega, by omega⟩,
    OMA.S_mo_333523_c2.sCoeff, Finset.sum_mul, map_sum]
  have hL : ∑ m ∈ Icc 1 N, coeff k (((OMA.S_mo_333523_c2.cat (m - 1) * m : ℕ) : ℚ) •
        (X ^ (m - 1) * invOneSub m)) =
      ∑ m ∈ (Icc 1 N).filter (fun m => m ∣ k + 1),
        ((OMA.S_mo_333523_c2.cat (m - 1) * m : ℕ) : ℚ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 := (mem_Icc.mp hm).1
    rw [coeff_smul, smul_eq_mul, coeff_X_pow_mul']
    by_cases hle : m - 1 ≤ k
    · rw [if_pos hle, invOneSub, coeff_mk]
      have hdiv : m ∣ k - (m - 1) ↔ m ∣ k + 1 := by
        rw [show k + 1 = k - (m - 1) + m by omega]; exact (Nat.dvd_add_left (dvd_refl m)).symm
      by_cases hd : m ∣ k + 1
      · rw [if_pos (hdiv.mpr hd), if_pos hd, mul_one]
      · rw [if_neg (mt hdiv.mp hd), if_neg hd, mul_zero]
    · rw [if_neg hle, mul_zero, if_neg (fun ⟨c, hc⟩ => by
        cases c with
        | zero => omega
        | succ c =>
          have hmc : m * (c + 1) = m * c + m := by ring
          omega)]
  rw [hL]
  refine Finset.sum_nbij' (fun m => (k + 1) / m) (fun d => (k + 1) / d) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [mem_filter, mem_Icc, Nat.mem_divisors] at hm ⊢
    exact ⟨Nat.div_dvd_of_dvd hm.2, Nat.succ_ne_zero k⟩
  · intro d hd; simp only [mem_filter, mem_Icc, Nat.mem_divisors] at hd ⊢
    have hq_pos : 1 ≤ (k + 1) / d :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hd.1) (Nat.pos_of_dvd_of_pos hd.1 (by omega))
    exact ⟨⟨hq_pos, by have := Nat.div_le_self (k + 1) d; omega⟩, Nat.div_dvd_of_dvd hd.1⟩
  · intro m hm; simp only [mem_filter] at hm
    exact Nat.div_div_self hm.2 (by omega)
  · intro d hd; simp only [Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1 (by omega)
  · intro m hm; simp only [mem_filter] at hm
    have hq : (k + 1) / ((k + 1) / m) = m := Nat.div_div_self hm.2 (by omega)
    rw [hq]
    have hd_pos : (0 : ℚ) < ((k + 1) / m : ℕ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hm.2) (Nat.pos_of_dvd_of_pos hm.2 (Nat.succ_pos k))
    have hmul : (((k + 1) / m : ℕ) : ℚ) * (m : ℚ) = ((k + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hm.2
    push_cast at hmul ⊢; field_simp [hd_pos.ne']
    rw [mul_assoc, mul_comm (m : ℚ), hmul]

private lemma coeff_derivative_Gser (N k : ℕ) (hk : k < N) :
    coeff k (d⁄dX ℚ (Gser N)) = coeff k (Gser N * d⁄dX ℚ (Sser N)) := by
  have hS0 : coeff 0 (Sser N) = 0 := by simp [Sser]
  have hpow_van : ∀ j i, i < j → coeff i ((Sser N) ^ j) = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi; rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h2 : p.2 = 0
      · rw [h2, hS0, mul_zero]
      · rw [ih p.1 (by omega), zero_mul]
  have hG' : d⁄dX ℚ (Gser N) = (∑ j ∈ range N, ((j.factorial : ℚ)⁻¹) • (Sser N) ^ j) * d⁄dX ℚ (Sser N) := by
    unfold Gser; rw [map_sum, Finset.sum_range_succ', pow_zero, Algebra.smul_def, mul_one,
      Derivation.map_algebraMap, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, Derivation.leibniz,
      Derivation.map_algebraMap, smul_zero, add_zero, derivative_pow]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, map_natCast, Nat.add_sub_cancel, nsmul_eq_mul]
    have hfac : (((j + 1).factorial : ℚ))⁻¹ * ((j + 1 : ℕ) : ℚ) = (j.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ]; push_cast
      have h1 : ((j : ℚ) + 1) ≠ 0 := by positivity
      have h2 : (j.factorial : ℚ) ≠ 0 := by positivity
      field_simp [h1, h2]
    rw [show algebraMap ℚ ℚ⟦X⟧ (j.factorial : ℚ)⁻¹ =
      algebraMap ℚ ℚ⟦X⟧ (((j + 1).factorial : ℚ)⁻¹ * ((j + 1 : ℕ) : ℚ)) by rw [hfac],
      map_mul, map_natCast]
    push_cast; ring
  rw [hG']
  have hdiff : Gser N = (∑ j ∈ range N, ((j.factorial : ℚ)⁻¹) • (Sser N) ^ j) +
      ((N.factorial : ℚ)⁻¹) • (Sser N) ^ N := by unfold Gser; exact Finset.sum_range_succ ..
  rw [hdiff, add_mul, map_add]
  symm
  rw [add_eq_left, coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_smul, smul_eq_mul, hpow_van N p.1 (by omega), mul_zero, zero_mul]

private lemma coeff_Fser_eq_Gser (N : ℕ) : ∀ n ≤ N, coeff n (Fser N) = coeff n (Gser N) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases n with
    | zero =>
      have hF0 : coeff 0 (Fser N) = 1 := by
        rw [coeff_Fser_eq_classes N 0 (by omega)]
        simp [OMA.S_mo_333523_c2.classes, OMA.S_mo_333523_c2.dyckPaths, OMA.S_mo_333523_c2.words,
          OMA.S_mo_333523_c2.ok, OMA.S_mo_333523_c2.factors, OMA.S_mo_333523_c2.splitAux]
      have hG0 : coeff 0 (Gser N) = 1 := by
        rw [Gser, map_sum, Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; rw [coeff_smul, smul_eq_mul]
          have hS0 : coeff 0 (Sser N) = 0 := by simp [Sser]
          cases j with | zero => exact absurd rfl hj | succ j =>
            rw [pow_succ, coeff_mul]; simp [hS0]
        · intro h; exact absurd (mem_range.mpr (by omega)) h
      rw [hF0, hG0]
    | succ k =>
      have hmul_eq : ∀ (A B : ℚ⟦X⟧), (∀ i ≤ k, coeff i A = coeff i B) →
          coeff k (Fser N * A) = coeff k (Fser N * B) := by
        intro A B hAB; rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        rw [hAB p.2 (by omega)]
      have h1 : coeff (k + 1) (Fser N) * ((k : ℚ) + 1) = coeff k (Fser N * d⁄dX ℚ (Sser N)) := by
        rw [← coeff_derivative, derivative_Fser]
        exact hmul_eq _ _ fun i hi => coeff_logDeriv_eq_derivative_Sser N i (by omega)
      have h2 : coeff k (Fser N * d⁄dX ℚ (Sser N)) = coeff k (Gser N * d⁄dX ℚ (Sser N)) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        rw [ih p.1 (by omega) (by omega)]
      have h3 : coeff k (Gser N * d⁄dX ℚ (Sser N)) = coeff (k + 1) (Gser N) * ((k : ℚ) + 1) := by
        rw [← coeff_derivative_Gser N k (by omega), coeff_derivative]
      have hpos : ((k : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hpos (h1.trans (h2.trans h3))

end OMA.P_mo_333523_c2

theorem OMA.solution : type_of% @OMA.S_mo_333523_c2.main := by
  intro n _hn
  rw [← OMA.P_mo_333523_c2.coeff_Fser_eq_classes n n le_rfl,
      OMA.P_mo_333523_c2.coeff_Fser_eq_Gser n n le_rfl,
      OMA.P_mo_333523_c2.coeff_Gser_eq_expCoeff n]
