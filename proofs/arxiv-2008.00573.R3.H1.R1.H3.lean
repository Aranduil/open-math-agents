import OMAReductions.R_arxiv_2008_00573_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Adapts the marked rectangle-list budget induction from arxiv-2008.00573.R4
-- (Apache-2.0, credit @Cameron-Lyons and r3) to close step H3 of R3.H1.R1.

namespace OMA.P_arxiv_2008_00573_R3_H1_R1_H3

open Finset OMA.S_arxiv_2008_00573

section
variable {V F : Type} [DecidableEq V] [DecidableEq F]
open Function

omit [DecidableEq V] in
theorem pick_large (I : Finset V) (d : V → ℕ) (x : ℕ)
    (h : (∀ i ∈ I, 7 ≤ d i) ∨ 10 * (I.card + 2) ≤ x + ∑ i ∈ I, d i)
    (hx : x < x + ∑ i ∈ I, d i) (hb : x ≤ 10 ∨ ∀ i ∈ I, 7 ≤ d i) :
    ∃ i ∈ I, 7 ≤ d i := by
  have hn : I.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh] at hx
    simp at hx
  obtain ⟨i, hi⟩ := hn
  by_cases ht : ∀ i ∈ I, 7 ≤ d i
  · exact ⟨i, hi, ht i hi⟩
  have hs := h.resolve_left ht
  have hl := hb.resolve_right ht
  by_contra! hno
  have hu := sum_le_card_nsmul I (fun i => d i) 6 (fun a ha => by have := hno a ha; omega)
  rw [smul_eq_mul] at hu
  omega

theorem clean_erase (I : Finset V) (d : V → ℕ) (x i : V)
    (hi : i ∈ I) (hx : x ∉ I)
    (hd : ∀ a, a ≠ x → a ∉ I → d a = 0) (k : ℕ) :
    (∀ a, a ≠ i → a ∉ I.erase i → update (update d x 0) i k a = 0) ∧
    (∀ a ∈ I.erase i, update (update d x 0) i k a = d a) ∧
    (∑ a ∈ I.erase i, update (update d x 0) i k a) + d i = ∑ a ∈ I, d a ∧
    (I.erase i).card + 1 = I.card := by
  have he (a) (ha : a ∈ I.erase i) : update (update d x 0) i k a = d a := by
    obtain ⟨hai, ha⟩ := mem_erase.mp ha
    have hax : a ≠ x := by rintro rfl; contradiction
    simp [hai, hax]
  refine ⟨?_, he, ?_, card_erase_add_one hi⟩
  · intro a hai ha
    rw [update_of_ne hai]
    by_cases e : a = x
    · simp [e]
    rw [update_of_ne e]
    exact hd a e fun hh => ha (mem_erase.mpr ⟨hai, hh⟩)
  · rw [sum_congr rfl he, sum_erase_add _ _ hi]

theorem clean_keep (I : Finset V) (d : V → ℕ) (x : V)
    (hx : x ∉ I) (hd : ∀ a, a ≠ x → a ∉ I → d a = 0) (k : ℕ) :
    (∀ a, a ≠ x → a ∉ I → update d x k a = 0) ∧
    (∀ a ∈ I, update d x k a = d a) ∧
    (∑ a ∈ I, update d x k a) = ∑ a ∈ I, d a := by
  have he (a) (ha : a ∈ I) : update d x k a = d a :=
    update_of_ne (by rintro rfl; contradiction) _ _
  exact ⟨fun a h g => (update_of_ne h _ _).trans (hd a h g), he, sum_congr rfl he⟩

theorem clean_low (I : Finset V) (d : V → ℕ) (x i : V)
    (hi : i ∈ I) (hx : x ∉ I)
    (hd : ∀ a, a ≠ x → a ∉ I → d a = 0) (k : ℕ) :
    (∀ a, a ≠ x → a ∉ I.erase i → update (update d i 0) x k a = 0) ∧
    (∀ a ∈ I.erase i, update (update d i 0) x k a = d a) ∧
    (∑ a ∈ I.erase i, update (update d i 0) x k a) + d i = ∑ a ∈ I, d a ∧
    (I.erase i).card + 1 = I.card := by
  have he (a) (ha : a ∈ I.erase i) : update (update d i 0) x k a = d a := by
    obtain ⟨hai, ha⟩ := mem_erase.mp ha
    have hax : a ≠ x := by rintro rfl; contradiction
    simp [hai, hax]
  refine ⟨?_, he, ?_, card_erase_add_one hi⟩
  · intro a hax ha
    rw [update_of_ne hax]
    by_cases e : a = i
    · simp [e]
    rw [update_of_ne e]
    exact hd a hax fun hh => ha (mem_erase.mpr ⟨e, hh⟩)
  · rw [sum_congr rfl he, sum_erase_add _ _ hi]

theorem budget_induction (P : (V → ℕ) → (F → ℕ) → V → F → Prop)
    (Pbase : ∀ (d : V → ℕ) (t : F → ℕ) (x : V) (y : F),
      (∀ i, i ≠ x → d i = 0) → (∀ j, j ≠ y → t j = 0) →
      0 < d x → d x = t y → Even (d x) → P d t x y)
    (Prow : ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y : F) (c : ℕ),
      x ≠ u → 0 < d x → c = 2 - d x % 2 → c < d u → d x + c < t y →
      P (update (update d x 0) u (d u - c)) (update t y (t y - (d x + c))) u y →
      P d t x y ∧ P d t u y)
    (Pcol : ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x : V) (c : ℕ),
      y ≠ w → 0 < t y → c = 2 - t y % 2 → c < t w → t y + c < d x →
      P (update d x (d x - (t y + c))) (update (update t y 0) w (t w - c)) x w →
      P d t x y ∧ P d t x w)
    (Psq : ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y w : F),
      x ≠ u → y ≠ w → 2 ≤ d x → d x ≤ t y → t y ≤ d x + (2 - d x % 2) →
      7 ≤ d u → 7 ≤ t w →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → d x + a = t y + b → Even (d x + a) →
        P (update (update d x 0) u (d u - a)) (update (update t y 0) w (t w - b)) u w) →
      P d t x y)
    (PsqT : ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x u : V),
      y ≠ w → x ≠ u → 2 ≤ t y → t y ≤ d x → d x ≤ t y + (2 - t y % 2) →
      7 ≤ t w → 7 ≤ d u →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → t y + a = d x + b → Even (t y + a) →
        P (update (update d x 0) u (d u - b)) (update (update t y 0) w (t w - a)) u w) →
      P d t x y)
    (N : ℕ) (I : Finset V) (J : Finset F) (d : V → ℕ) (t : F → ℕ) (x : V) (y : F)
    (hN : I.card + J.card = N) (hx : x ∉ I) (hy : y ∉ J)
    (hd0 : ∀ i, i ≠ x → i ∉ I → d i = 0) (ht0 : ∀ j, j ≠ y → j ∉ J → t j = 0)
    (hI : ∀ i ∈ I, 0 < d i) (hJ : ∀ j ∈ J, 0 < t j)
    (hd : 0 < d x) (ht : 0 < t y)
    (hr : 3 ≤ d x ∨ 3 ≤ t y ∨ (2 ≤ d x ∧ 2 ≤ t y))
    (s : ℕ) (sd : d x + (∑ i ∈ I, d i) = s) (st : t y + (∑ j ∈ J, t j) = s)
    (hs : Even s)
    (hl : 10 * (N + 2) ≤ s ∨ ((∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j)) :
    P d t x y := by
  induction N using Nat.strong_induction_on generalizing I J d t x y s with
  | h N ih =>
    rw [Nat.even_iff] at hs
    have hdx : d x ≤ s := by omega
    have hty : t y ≤ s := by omega
    by_cases he : s = d x ∧ s = t y
    · have hi : I = ∅ := by
        by_contra h
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h
        have := single_le_sum (f := d) (fun a _ => Nat.zero_le _) hi
        have := hI i hi
        omega
      have hj : J = ∅ := by
        by_contra h
        obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr h
        have := single_le_sum (f := t) (fun a _ => Nat.zero_le _) hj
        have := hJ j hj
        omega
      apply Pbase d t x y (fun i h => hd0 i h (by simp [hi])) (fun j h => ht0 j h (by simp [hj])) hd
      · omega
      · rw [Nat.even_iff]; omega
    by_cases hlow : (d x ≤ 8 ∨ t y ≤ 8) ∨ ((∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j)
    swap
    · rw [not_or] at hlow
      obtain ⟨h, ha⟩ := hlow
      have hb := hl.resolve_right ha
      rw [not_and_or] at ha
      rcases ha with ha | ha
      · push Not at ha
        obtain ⟨i, hi, hdi⟩ := ha
        let c := 2 - d i % 2
        have hix : i ≠ x := by rintro rfl; contradiction
        have hdi0 := hI i hi
        obtain ⟨hd1, hd2, hd3, hd4⟩ := clean_low I d x i hi hx hd0 (d x - c)
        obtain ⟨ht1, ht2, ht3⟩ := clean_keep J t y hy ht0 (t y - (d i + c))
        refine (Prow d t i x y c hix hdi0 rfl (by omega) (by omega) ?_).2
        refine ih ((I.erase i).card + J.card) (by omega) (I.erase i) J _ _ x y rfl
          (fun hh => hx (mem_of_mem_erase hh)) hy hd1 ht1 ?_ ?_ ?_ ?_ ?_
          (s - (d i + c)) ?_ ?_ ?_ (Or.inl (by omega))
        · intro a hm; rw [hd2 a hm]; exact hI _ (mem_of_mem_erase hm)
        · intro a hm; rw [ht2 a hm]; exact hJ _ hm
        all_goals (simp only [update_self, Nat.even_iff]; omega)
      · push Not at ha
        obtain ⟨j, hj, htj⟩ := ha
        let c := 2 - t j % 2
        have hjy : j ≠ y := by rintro rfl; contradiction
        have htj0 := hJ j hj
        obtain ⟨ht1, ht2, ht3, ht4⟩ := clean_low J t y j hj hy ht0 (t y - c)
        obtain ⟨hd1, hd2, hd3⟩ := clean_keep I d x hx hd0 (d x - (t j + c))
        refine (Pcol t d j y x c hjy htj0 rfl (by omega) (by omega) ?_).2
        refine ih ((J.erase j).card + I.card) (by omega) I (J.erase j) _ _ x y (by omega)
          hx (fun hh => hy (mem_of_mem_erase hh)) hd1 ht1 ?_ ?_ ?_ ?_ ?_
          (s - (t j + c)) ?_ ?_ ?_ (Or.inl (by omega))
        · intro a hm; rw [hd2 a hm]; exact hI _ hm
        · intro a hm; rw [ht2 a hm]; exact hJ _ (mem_of_mem_erase hm)
        all_goals (simp only [update_self, Nat.even_iff]; omega)
    have hpick : ∀ (z : ℕ), z ≤ 10 ∨ ((∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j) →
        (z = d x → z < s → ∃ i ∈ I, 7 ≤ d i) ∧
        (z = t y → z < s → ∃ j ∈ J, 7 ≤ t j) := by
      intro z hz
      constructor
      · rintro rfl' h
        apply pick_large I d (d x) _ (by omega)
        · exact hz.imp (by omega) And.left
        · exact hl.symm.imp And.left (by omega)
      · rintro rfl' h
        apply pick_large J t (t y) _ (by omega)
        · exact hz.imp (by omega) And.right
        · exact hl.symm.imp And.right (by omega)
    rcases le_total (d x) (t y) with hle | hle
    · have hdb : d x ≤ 8 ∨ ((∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j) :=
        hlow.imp_left (by omega)
      obtain ⟨i, hi, hdi⟩ := (hpick (d x) (hdb.imp_left (by omega))).1 rfl (by omega)
      have hix : x ≠ i := by rintro rfl; contradiction
      let c := 2 - d x % 2
      by_cases hf : d x + c < t y
      · obtain ⟨hd1, hd2, hd3, hd4⟩ := clean_erase I d x i hi hx hd0 (d i - c)
        obtain ⟨ht1, ht2, ht3⟩ := clean_keep J t y hy ht0 (t y - (d x + c))
        refine (Prow d t x i y c hix hd rfl (by omega) hf ?_).1
        refine ih ((I.erase i).card + J.card) (by omega) (I.erase i) J _ _ i y rfl
          (notMem_erase _ _) hy hd1 ht1 ?_ ?_ ?_ ?_ ?_ (s - (d x + c)) ?_ ?_ ?_ ?_
        · intro a hm; rw [hd2 a hm]; exact hI _ (mem_of_mem_erase hm)
        · intro a hm; rw [ht2 a hm]; exact hJ _ hm
        case refine_9 =>
          by_cases hb : (∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j
          · exact Or.inr ⟨fun a hm => (hd2 a hm).symm ▸ hb.1 _ (mem_of_mem_erase hm),
              fun a hm => (ht2 a hm).symm ▸ hb.2 _ hm⟩
          · have := hl.resolve_right hb
            have := hdb.resolve_right hb
            exact Or.inl (by omega)
        all_goals (simp only [update_self, Nat.even_iff]; omega)
      have hts : t y < s := by
        by_contra h
        have := single_le_sum (f := d) (fun a _ => Nat.zero_le _) hi
        omega
      obtain ⟨j, hj, htj⟩ := (hpick (t y) (hdb.imp_left (by omega))).2 rfl hts
      have hjy : y ≠ j := by rintro rfl; contradiction
      apply Psq d t x i y j hix hjy (by omega) hle (by omega) hdi htj
      intro a b ha hb hab hev
      rw [Nat.even_iff] at hev
      obtain ⟨hd1, hd2, hd3, hd4⟩ := clean_erase I d x i hi hx hd0 (d i - a)
      obtain ⟨ht1, ht2, ht3, ht4⟩ := clean_erase J t y j hj hy ht0 (t j - b)
      refine ih ((I.erase i).card + (J.erase j).card) (by omega) (I.erase i) (J.erase j) _ _ i j rfl
        (notMem_erase _ _) (notMem_erase _ _) hd1 ht1 ?_ ?_ ?_ ?_ ?_ (s - (d x + a)) ?_ ?_ ?_ ?_
      · intro z hm; rw [hd2 z hm]; exact hI _ (mem_of_mem_erase hm)
      · intro z hm; rw [ht2 z hm]; exact hJ _ (mem_of_mem_erase hm)
      case refine_9 =>
        by_cases h : (∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j
        · exact Or.inr ⟨fun z hm => (hd2 z hm).symm ▸ h.1 _ (mem_of_mem_erase hm),
            fun z hm => (ht2 z hm).symm ▸ h.2 _ (mem_of_mem_erase hm)⟩
        · have := hl.resolve_right h
          have := hdb.resolve_right h
          exact Or.inl (by omega)
      all_goals (simp only [update_self, Nat.even_iff]; omega)
    · have htb : t y ≤ 8 ∨ ((∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j) :=
        hlow.imp_left (by omega)
      obtain ⟨j, hj, htj⟩ := (hpick (t y) (htb.imp_left (by omega))).2 rfl (by omega)
      have hjy : y ≠ j := by rintro rfl; contradiction
      let c := 2 - t y % 2
      by_cases hf : t y + c < d x
      · obtain ⟨ht1, ht2, ht3, ht4⟩ := clean_erase J t y j hj hy ht0 (t j - c)
        obtain ⟨hd1, hd2, hd3⟩ := clean_keep I d x hx hd0 (d x - (t y + c))
        refine (Pcol t d y j x c hjy ht rfl (by omega) hf ?_).1
        refine ih ((J.erase j).card + I.card) (by omega) I (J.erase j) _ _ x j (by omega)
          hx (notMem_erase _ _) hd1 ht1 ?_ ?_ ?_ ?_ ?_ (s - (t y + c)) ?_ ?_ ?_ ?_
        · intro a hm; rw [hd2 a hm]; exact hI _ hm
        · intro a hm; rw [ht2 a hm]; exact hJ _ (mem_of_mem_erase hm)
        case refine_9 =>
          by_cases hb : (∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j
          · exact Or.inr ⟨fun a hm => (hd2 a hm).symm ▸ hb.1 _ hm,
              fun a hm => (ht2 a hm).symm ▸ hb.2 _ (mem_of_mem_erase hm)⟩
          · have := hl.resolve_right hb
            have := htb.resolve_right hb
            exact Or.inl (by omega)
        all_goals (simp only [update_self, Nat.even_iff]; omega)
      have hds : d x < s := by
        by_contra h
        have := single_le_sum (f := t) (fun a _ => Nat.zero_le _) hj
        omega
      obtain ⟨i, hi, hdi⟩ := (hpick (d x) (htb.imp_left (by omega))).1 rfl hds
      have hix : x ≠ i := by rintro rfl; contradiction
      apply PsqT t d y j x i hjy hix (by omega) hle (by omega) htj hdi
      intro a b ha hb hab hev
      rw [Nat.even_iff] at hev
      obtain ⟨ht1, ht2, ht3, ht4⟩ := clean_erase J t y j hj hy ht0 (t j - a)
      obtain ⟨hd1, hd2, hd3, hd4⟩ := clean_erase I d x i hi hx hd0 (d i - b)
      refine ih ((J.erase j).card + (I.erase i).card) (by omega) (I.erase i) (J.erase j) _ _ i j (by omega)
        (notMem_erase _ _) (notMem_erase _ _) hd1 ht1 ?_ ?_ ?_ ?_ ?_ (s - (t y + a)) ?_ ?_ ?_ ?_
      · intro z hm; rw [hd2 z hm]; exact hI _ (mem_of_mem_erase hm)
      · intro z hm; rw [ht2 z hm]; exact hJ _ (mem_of_mem_erase hm)
      case refine_9 =>
        by_cases h : (∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j
        · exact Or.inr ⟨fun z hm => (hd2 z hm).symm ▸ h.1 _ (mem_of_mem_erase hm),
            fun z hm => (ht2 z hm).symm ▸ h.2 _ (mem_of_mem_erase hm)⟩
        · have := hl.resolve_right h
          have := htb.resolve_right h
          exact Or.inl (by omega)
      all_goals (simp only [update_self, Nat.even_iff]; omega)

end

section
variable {V F : Type} [DecidableEq V] [DecidableEq F]
open Function
variable (P : (V → ℕ) → (F → ℕ) → V → F → Prop)
    (Q : (V → ℕ) → (F → ℕ) → (V → F → Prop) → Prop)
    (root : ∀ d t x y, P d t x y ↔ ∃ S, Q d t S ∧ S x y)
    (add : ∀ {d t S} (u x : V) (w y : F) (k : ℕ), Q d t S →
      S u w → (d x = 0 ∨ S x w) → (t y = 0 ∨ S u y) → (u = x ∨ w = y ∨ Even k) →
      ∀ S' : V → F → Prop,
        (∀ i j, S' i j → S i j ∨ (0 < k ∧ (i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
        Q (fun i => d i + (if i = u then k else 0) + (if i = x then k else 0))
          (fun j => t j + (if j = w then k else 0) + (if j = y then k else 0)) S')
include root add

theorem start_map (Qstart : ∀ (x : V) (y : F),
      Q (fun i => if i = x then 2 else 0) (fun j => if j = y then 2 else 0)
        (fun i j => i = x ∧ j = y)) (d : V → ℕ) (t : F → ℕ) (x : V) (y : F)
    (hd : ∀ i, i ≠ x → d i = 0) (ht : ∀ j, j ≠ y → t j = 0)
    (hpos : 0 < d x) (he : d x = t y) (hv : Even (d x)) : P d t x y := by
  obtain ⟨k, hk⟩ := hv
  let S := fun (i : V) (j : F) => i = x ∧ j = y
  have hs : S x y := ⟨rfl, rfl⟩
  have h := add x x y y (k - 1) (Qstart x y) hs (.inr hs) (.inr hs) (.inl rfl)
    S (fun _ _ a => .inl a)
  refine (root _ _ _ _).mpr ⟨S, ?_, hs⟩
  convert h using 1
  · funext i
    by_cases hi : i = x
    · simp [hi]; omega
    · simp [hi, hd i hi]
  · funext j
    by_cases hj : j = y
    · simp [hj]; omega
    · simp [hj, ht j hj]

theorem attach_row : ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y : F) (c : ℕ),
      x ≠ u → 0 < d x → c = 2 - d x % 2 → c < d u → d x + c < t y →
      P (update (update d x 0) u (d u - c)) (update t y (t y - (d x + c))) u y →
      P d t x y ∧ P d t u y := by
  intro d t x u y c hxu hx hc hu hy prev
  obtain ⟨S, h, hS⟩ := (root _ _ _ _).mp prev
  let B := fun i j => (i = u ∨ i = x) ∧ j = y
  have hB : B x y := ⟨.inr rfl, rfl⟩
  have h1 := add u x y y c h hS (.inl (by simp [hxu])) (.inr hS) (.inr (.inl rfl))
    B (fun i j hij => .inr ⟨by omega, hij.1, .inl hij.2⟩)
  let k := (d x - c) / 2
  have hk : c + k + k = d x := by unfold k; omega
  have h2 := add x x y y k h1 hB (.inr hB) (.inr hB) (.inl rfl)
    B (fun _ _ a => .inl a)
  have h3 : Q d t B := by
    convert h2 using 1
    · funext i
      by_cases hi : i = x
      · simp [hi, hxu]; omega
      by_cases hi' : i = u
      · simp [hi', Ne.symm hxu]; omega
      simp [hi, hi']
    · funext j
      by_cases hj : j = y
      · simp [hj]; omega
      simp [hj]
  exact ⟨(root _ _ _ _).mpr ⟨B, h3, hB⟩, (root _ _ _ _).mpr ⟨B, h3, ⟨.inl rfl, rfl⟩⟩⟩

theorem attach_square : ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y w : F),
      x ≠ u → y ≠ w → 2 ≤ d x → d x ≤ t y → t y ≤ d x + (2 - d x % 2) →
      7 ≤ d u → 7 ≤ t w →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → d x + a = t y + b → Even (d x + a) →
        P (update (update d x 0) u (d u - a)) (update (update t y 0) w (t w - b)) u w) →
      P d t x y := by
  intro d t x u y w hxu hyw hx hle hgap hu hw prev
  let p := d x % 2
  let q := t y % 2
  let r := t y / 2 - d x / 2
  let k := d x / 2 - 1
  let a := 2 + p + q + q + r + r
  let b := 2 + p + p + q
  have hh : a ≤ 5 ∧ b ≤ 5 ∧ d x + a = t y + b ∧ Even (d x + a) ∧
      d x = 2 + p + k + k ∧ t y = 2 + q + r + r + k + k := by
    rw [Nat.even_iff]
    unfold a b p q r k
    omega
  obtain ⟨ha, hb, hab, hev, hk, hr⟩ := hh
  obtain ⟨S, h, hS⟩ := (root _ _ _ _).mp (prev a b ha hb hab hev)
  let B := fun i j => (i = u ∨ i = x) ∧ (j = w ∨ j = y)
  have h1 := add u x w y 2 h hS (.inl (by simp [hxu])) (.inl (by simp [hyw]))
    (.inr (.inr (by decide))) B (fun _ _ a => .inr ⟨by decide, a⟩)
  have huw : B u w := ⟨.inl rfl, .inl rfl⟩
  have hxw : B x w := ⟨.inr rfl, .inl rfl⟩
  have huy : B u y := ⟨.inl rfl, .inr rfl⟩
  have hxy : B x y := ⟨.inr rfl, .inr rfl⟩
  have h2 := add u x w w p h1 huw (.inr hxw) (.inr huw) (.inr (.inl rfl))
    B (fun _ _ a => .inl a)
  have h3 := add u u w y q h2 huw (.inr huw) (.inr huy) (.inl rfl)
    B (fun _ _ a => .inl a)
  have h4 := add u u y y r h3 huy (.inr huy) (.inr huy) (.inl rfl)
    B (fun _ _ a => .inl a)
  have h5 := add x x y y k h4 hxy (.inr hxy) (.inr hxy) (.inl rfl)
    B (fun _ _ a => .inl a)
  refine (root _ _ _ _).mpr ⟨B, ?_, hxy⟩
  convert h5 using 1
  · funext i
    by_cases hi : i = x
    · simp [hi, hxu]; omega
    by_cases hi' : i = u
    · simp [hi', Ne.symm hxu]; unfold a at *; omega
    simp [hi, hi']
  · funext j
    by_cases hj : j = y
    · simp [hj, hyw]; omega
    by_cases hj' : j = w
    · simp [hj', Ne.symm hyw]; unfold b at *; omega
    simp [hj, hj']

theorem attach_duals : ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x : V) (c : ℕ),
      y ≠ w → 0 < t y → c = 2 - t y % 2 → c < t w → t y + c < d x →
      P (update d x (d x - (t y + c))) (update (update t y 0) w (t w - c)) x w →
      P d t x y ∧ P d t x w := by
  apply attach_row (fun t d y x => P d t x y) (fun t d S => Q d t (fun i j => S j i))
  · intro t d y x
    rw [root]
    exact ⟨fun ⟨S, h, g⟩ => ⟨fun i j => S j i, h, g⟩, fun ⟨S, h, g⟩ => ⟨fun i j => S j i, h, g⟩⟩
  · intro t d S w y u x k h hs ht hd he S' hS'
    apply add u x w y k h hs hd ht (by tauto)
    intro i j hij
    specialize hS' j i hij
    exact hS'.imp_right fun a => ⟨a.1, a.2.2, a.2.1⟩

theorem attach_dual_square : ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x u : V),
      y ≠ w → x ≠ u → 2 ≤ t y → t y ≤ d x → d x ≤ t y + (2 - t y % 2) →
      7 ≤ t w → 7 ≤ d u →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → t y + a = d x + b → Even (t y + a) →
        P (update (update d x 0) u (d u - b)) (update (update t y 0) w (t w - a)) u w) →
      P d t x y := by
  apply attach_square (fun t d y x => P d t x y) (fun t d S => Q d t (fun i j => S j i))
  · intro t d y x
    rw [root]
    exact ⟨fun ⟨S, h, g⟩ => ⟨fun i j => S j i, h, g⟩, fun ⟨S, h, g⟩ => ⟨fun i j => S j i, h, g⟩⟩
  · intro t d S w y u x k h hs ht hd he S' hS'
    apply add u x w y k h hs hd ht (by tauto)
    intro i j hij
    specialize hS' j i hij
    exact hS'.imp_right fun a => ⟨a.1, a.2.2, a.2.1⟩

end

section
variable {V F : Type} [DecidableEq V] [DecidableEq F]
open Function

omit [DecidableEq F] in
theorem link_insert (C : V → F → Prop) (d : V → ℕ) (u x : V) (w y : F)
    (hpos : ∀ i j, C i j → 0 < d i) (hs : C u w) (hx : d x = 0 ∨ C x w)
    (z : V → F → Bool)
    (ho : ∀ i j l, C i j → C i l → z i j = z i l)
    (hn : ∀ i, i = u ∨ i = x → z i w = z i y) :
    ∀ i j l, (C i j ∨ ((i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
      (C i l ∨ ((i = u ∨ i = x) ∧ (l = w ∨ l = y))) → z i j = z i l := by
  intro i j l h g
  by_cases hi : i = u ∨ i = x
  · have step (a) (ha : C i a ∨ ((i = u ∨ i = x) ∧ (a = w ∨ a = y))) : z i a = z i w := by
      rcases ha with ha | ⟨_, rfl | rfl⟩
      · apply ho i a w ha
        rcases hi with rfl | rfl
        · exact hs
        exact hx.resolve_left (Nat.ne_of_gt (hpos i a ha))
      · rfl
      · exact (hn i hi).symm
    exact (step j h).trans (step l g).symm
  exact ho _ _ _ (h.resolve_right (fun a => hi a.1)) (g.resolve_right (fun a => hi a.1))

omit [DecidableEq V] [DecidableEq F] in
theorem global_insert (C : V → F → Prop) (u x : V) (w y : F)
    (hs : C u w) (z : V → F → Bool)
    (ho : ∀ i j a b, C i j → C a b → z i j = z a b)
    (hn : ∀ i j, (i = u ∨ i = x) → (j = w ∨ j = y) → z i j = z u w) :
    ∀ i j a b, (C i j ∨ ((i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
      (C a b ∨ ((a = u ∨ a = x) ∧ (b = w ∨ b = y))) → z i j = z a b := by
  have step (i j) (h : C i j ∨ ((i = u ∨ i = x) ∧ (j = w ∨ j = y))) : z i j = z u w :=
    h.elim (fun g => ho i j u w g hs) (fun g => hn i j g.1 g.2)
  exact fun i j a b h g => (step i j h).trans (step a b g).symm

theorem load_pair (u x i : V) (k : ℕ) :
    k * ((if u = i then 1 else 0) + (if x = i then 1 else 0)) =
    (if i = u then k else 0) + (if i = x then k else 0) := by
  simp [mul_add, eq_comm]

theorem even_block (u x i : V) (w y j : F) (k : ℕ) (h : u = x ∨ w = y ∨ Even k) :
    Even (k * (((if u = i then 1 else 0) + (if x = i then 1 else 0)) *
      ((if w = j then 1 else 0) + (if y = j then 1 else 0)))) := by
  have twice (n : ℕ) : Even (n + n) := ⟨n, rfl⟩
  rcases h with rfl | rfl | h
  · exact Even.mul_left ((twice _).mul_right _) _
  · exact Even.mul_left ((twice _).mul_left _) _
  exact h.mul_right _

variable
    (A : (Bool → V) → V → ℕ) (B : (Bool → F) → F → ℕ)
    (hA : ∀ a i, A a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
    (hB : ∀ a i, B a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
    (Q : (V → ℕ) → (F → ℕ) → (V → F → Prop) → Prop)
    (Qok : ∀ d t S, Q d t S ↔ ∃ (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop),
      (∀ i j, S i j → C i j) ∧ (∀ i j, C i j → 0 < d i ∧ 0 < t j) ∧
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b))
include hA hB Qok

theorem one_block : ∀ (x : V) (y : F),
      Q (fun i => if i = x then 2 else 0) (fun j => if j = y then 2 else 0)
        (fun i j => i = x ∧ j = y) := by
  intro x y
  let R : (Bool → V) × (Bool → F) := (fun _ => x, fun _ => y)
  refine (Qok _ _ _).mpr ⟨[R], fun i j => i = x ∧ j = y,
    fun _ _ a => a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i j ⟨rfl, rfl⟩; simp
  · intro i; by_cases h : i = x <;> simp [R, hA, h, Ne.symm]
  · intro j; by_cases h : j = y <;> simp [R, hB, h, Ne.symm]
  · intro i j; simp [R, hA, hB]
  · intro r h b c
    simp only [List.mem_singleton] at h
    exact h.symm ▸ (show R.1 b = x ∧ R.2 c = y from ⟨rfl, rfl⟩)
  · rintro z _ i j l ⟨_, rfl⟩ ⟨_, e⟩; rw [e]
  · rintro z _ j i l ⟨rfl, _⟩ ⟨e, _⟩; rw [e]
  · rintro z _ i j a b ⟨rfl, rfl⟩ ⟨e, f⟩; rw [e, f]

theorem extend_blocks : ∀ {d t S} (u x : V) (w y : F) (k : ℕ), Q d t S →
      S u w → (d x = 0 ∨ S x w) → (t y = 0 ∨ S u y) → (u = x ∨ w = y ∨ Even k) →
      ∀ S' : V → F → Prop,
        (∀ i j, S' i j → S i j ∨ (0 < k ∧ (i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
        Q (fun i => d i + (if i = u then k else 0) + (if i = x then k else 0))
          (fun j => t j + (if j = w then k else 0) + (if j = y then k else 0)) S' := by
  intro d t S u x w y k h hs hx hy he S' hS
  obtain ⟨L, C, sc, hp, hd, ht, hpar, hsup, hv, hf, hg⟩ := (Qok _ _ _).mp h
  apply (Qok _ _ _).mpr
  by_cases hk : k = 0
  · subst k
    simp only [ite_self, add_zero]
    exact ⟨L, C, fun i j a => sc i j ((hS i j a).resolve_right (by simp)), hp, hd, ht, hpar,
      hsup, hv, hf, hg⟩
  let R : (Bool → V) × (Bool → F) :=
    (fun b => if b then x else u, fun b => if b then y else w)
  let M := L ++ List.replicate k R
  have old (a) (ha : a ∈ L) : a ∈ M := List.mem_append_left _ ha
  have new : R ∈ M := by simp [M, hk]
  have hcw := sc _ _ hs
  refine ⟨M, fun i j => C i j ∨ ((i = u ∨ i = x) ∧ (j = w ∨ j = y)),
    fun i j a => (hS i j a).imp (sc i j) And.right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hc
    rcases hc with hc | ⟨hix, hjy⟩
    · obtain ⟨hi, hj⟩ := hp _ _ hc
      constructor <;> omega
    · constructor
      · rcases hix with rfl | rfl <;> simp <;> omega
      · rcases hjy with rfl | rfl <;> simp <;> omega
  · intro i
    simp only [M, List.map_append, List.sum_append, hd, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    simp only [hA, R, Bool.false_eq_true, if_false, if_true, load_pair, add_assoc]
  · intro j
    simp only [M, List.map_append, List.sum_append, ht, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    simp only [hB, R, Bool.false_eq_true, if_false, if_true, load_pair, add_assoc]
  · intro i j
    simp only [M, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, smul_eq_mul]
    apply (hpar i j).add
    rw [hA, hB]
    exact even_block u x i w y j k he
  · intro a ha b c
    rcases List.mem_append.mp ha with ho | hn
    · exact .inl (hsup _ ho b c)
    · have hR := (List.mem_replicate.mp hn).2
      subst a
      right
      cases b <;> cases c <;> simp [R]
  · intro z hz
    apply link_insert C d u x w y (fun i j g => (hp i j g).1) hcw (hx.imp_right (sc _ _))
      z (hv z (fun a ha => hz a (old a ha)))
    rintro i (rfl | rfl)
    · exact hz R new false
    · exact hz R new true
  · intro z hz j i l hi hl
    have hflip := link_insert (fun j i => C i j) t w y u x (fun a b g => (hp b a g).2)
      hcw (hy.imp_right (sc _ _)) (fun a b => z b a) (hf z (fun a ha => hz a (old a ha)))
    apply hflip _ j i l (hi.imp_right And.symm) (hl.imp_right And.symm)
    rintro a (rfl | rfl)
    · exact hz R new false
    · exact hz R new true
  · intro z hz
    apply global_insert C u x w y hcw z (hg z (fun a ha => hz a (old a ha)))
    rintro i j (rfl | rfl) (rfl | rfl)
    · exact hz R new false false
    · exact hz R new false true
    · exact hz R new true false
    · exact hz R new true true

end

section

theorem test_of_cell {X V F : Type} (v : X → V) (f : X → F)
    (u : X → Bool) (h : ∀ x y, (v x, f x) = (v y, f y) → u x = u y) :
    ∃ z : V → F → Bool, ∀ x, z (v x) (f x) = u x := by
  classical
  refine ⟨fun i j => decide (∃ a, (v a, f a) = (i, j) ∧ u a = true), ?_⟩
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨a, h₁, h₂⟩ => (h a x h₁).symm.trans h₂, fun g => ⟨x, rfl, g⟩⟩

theorem list_tally {X : Type} (L : List X) (h : X → ℕ) :
    (L.map h).sum = ∑ i, h (L.get i) := by
  have h1 := congrArg (fun a : List X => (a.map h).sum) (List.ofFn_get L).symm
  exact h1.trans (by rw [List.map_ofFn, List.sum_ofFn]; rfl)

theorem count_equiv {X Y : Type} [Fintype X] [Fintype Y] (E : X ≃ Y)
    (p : Y → Prop) [DecidablePred p] :
    (univ.filter fun x => p x).card = ∑ a, if p (E a) then 1 else 0 := by
  rw [card_filter]
  exact (E.sum_comp fun a => if p a then (1 : ℕ) else 0).symm

theorem cell_count {V F : Type} [DecidableEq V] [DecidableEq F] (a : Bool → V)
    (b : Bool → F) (i : V) (j : F) :
    (∑ s : Bool, ∑ t : Bool, if (a s, b t) = (i, j) then 1 else 0 : ℕ) =
    ((if a false = i then 1 else 0) + (if a true = i then 1 else 0)) *
    ((if b false = j then 1 else 0) + (if b true = j then 1 else 0)) := by
  simp only [Fintype.sum_bool, Prod.mk.injEq]
  by_cases h : a false = i <;> by_cases g : a true = i <;>
    by_cases l : b false = j <;> by_cases r : b true = j <;> simp [h, g, l, r]

theorem list_bridge (e n m : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e)
    (A : (Bool → Fin n) → (Fin n) → ℕ) (B : (Bool → Fin m) → (Fin m) → ℕ)
    (hA : ∀ a i, A a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
    (hB : ∀ a i, B a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
    (input : ∃ (L : List ((Bool → Fin n) × (Bool → Fin m))) (C : Fin n → Fin m → Prop),
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b)) :
    ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
      Function.Involutive p ∧ Function.Involutive q ∧
      (∀ x, p x ≠ x ∧ q x ≠ x ∧ p (q x) = q (p x) ∧ p (q x) ≠ x) ∧
      (∀ x, v (p x) = v x ∧ f (q x) = f x) ∧
      (∀ i, (univ.filter fun x => v x = i).card = 2 * d i) ∧
      (∀ j, (univ.filter fun x => f x = j).card = 2 * t j) ∧
      (∀ c : Fin n × Fin m, Even (univ.filter fun x => (v x, f x) = c).card) ∧
      (∀ u : Flag e → Bool, (∀ x y, (v x, f x) = (v y, f y) → u x = u y) →
        ((∀ x, u (p x) = u x) → ∀ x y, v x = v y → u x = u y) ∧
        ((∀ x, u (q x) = u x) → ∀ x y, f x = f y → u x = u y)) ∧
      (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
        (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) := by
  classical
  obtain ⟨L, C, hd, ht, hpar, hc, hv, hf, hg⟩ := input
  have le : L.length = e := by
    have hs : (∑ i, d i) = ∑ _k : Fin L.length, (2 : ℕ) := by
      simp_rw [← hd, list_tally]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp [hA, sum_add_distrib]
    simp at hs
    omega
  let X := Fin L.length × Bool × Bool
  let E : X ≃ Flag e := Fintype.equivOfCardEq (by
    simp [OMA.S_arxiv_2008_00573.Flag, X, le]; ring)
  let p : Flag e → Flag e := fun a => E ((E.symm a).1, (E.symm a).2.1, !(E.symm a).2.2)
  let q : Flag e → Flag e := fun a => E ((E.symm a).1, !(E.symm a).2.1, (E.symm a).2.2)
  let v : Flag e → Fin n := fun a => (L.get (E.symm a).1).1 (E.symm a).2.1
  let f : Flag e → Fin m := fun a => (L.get (E.symm a).1).2 (E.symm a).2.2
  have cov (a) : C (v a) (f a) := hc _ (L.get_mem _) _ _
  refine ⟨p, q, v, f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; simp [p]
  · intro a; simp [q]
  · intro a
    refine ⟨?_, ?_, by simp [p, q], ?_⟩
    · intro h; have k := congrArg (fun z => (E.symm z).2.2) h; simp [p] at k
    · intro h; have k := congrArg (fun z => (E.symm z).2.1) h; simp [q] at k
    · intro h; have k := congrArg (fun z => (E.symm z).2.1) h; simp [p, q] at k
  · intro a; simp [p, q, v, f]
  · intro i
    rw [count_equiv E (fun a => v a = i), ← hd, list_tally, mul_sum, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp only [v, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_bool, hA]
    omega
  · intro j
    rw [count_equiv E (fun a => f a = j), ← ht, list_tally, mul_sum, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp only [f, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_bool, hB]
    omega
  · rintro ⟨i, j⟩
    rw [count_equiv E, Fintype.sum_prod_type]
    convert hpar i j using 1
    rw [list_tally]
    apply sum_congr rfl
    intro k _
    rw [hA, hB, Fintype.sum_prod_type]
    simp only [v, f, Equiv.symm_apply_apply]
    exact cell_count _ _ _ _
  · intro u hh
    obtain ⟨z, hz⟩ := test_of_cell v f u hh
    refine ⟨?_, ?_⟩
    · intro hu a b h
      rw [← hz a, ← hz b]
      have g : ∀ r ∈ L, ∀ c, z (r.1 c) (r.2 false) = z (r.1 c) (r.2 true) := by
        intro r hr c
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
        have hh' := (hz (p (E (k, c, true)))).trans ((hu _).trans (hz _).symm)
        simpa [p, v, f] using hh'
      have ha := cov a
      rw [h] at ha ⊢
      exact hv z g _ _ _ ha (cov b)
    · intro hu a b h
      rw [← hz a, ← hz b]
      have g : ∀ r ∈ L, ∀ c, z (r.1 false) (r.2 c) = z (r.1 true) (r.2 c) := by
        intro r hr c
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
        have hh' := (hz (q (E (k, true, c)))).trans ((hu _).trans (hz _).symm)
        simpa [q, v, f] using hh'
      have ha := cov a
      rw [h] at ha ⊢
      exact hf z g _ _ _ ha (cov b)
  · intro u h₁ h₂ a b
    obtain ⟨z, hz⟩ := test_of_cell v f u (fun i j h => h₁ i j (congrArg Prod.fst h))
    rw [← hz a, ← hz b]
    refine hg z ?_ _ _ _ _ (cov a) (cov b)
    intro r hr i j
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    have hh := (hz (E (k, i, j))).trans (((h₁ _ (E (k, i, false)) (by simp [v])).trans
      (h₂ _ (E (k, false, false)) (by simp [f]))).trans (hz _).symm)
    simpa [v, f] using hh

end

theorem select_marks (e n m : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hn : 0 < n) (hm : 0 < m) (sd : ∑ i, d i = 2 * e) (st : ∑ j, t j = 2 * e)
    (h : 5 * (n + m) ≤ e ∨ (∃ x y, 4 ≤ d x + t y ∧ (∀ i, i ≠ x → 7 ≤ d i) ∧ ∀ j, j ≠ y → 7 ≤ t j)) :
    ∃ x y, 4 ≤ d x + t y ∧
      (10 * (n + m) ≤ 2 * e ∨ ((∀ i, i ≠ x → 7 ≤ d i) ∧ ∀ j, j ≠ y → 7 ≤ t j)) := by
  rcases h with h | ⟨x, y, hx, hi, hj⟩
  · have hi : ∃ i, 2 ≤ d i := by
      by_contra! g
      have hu := sum_le_card_nsmul univ (fun i => d i) 1 (fun i _ => by have := g i; omega)
      simp only [card_univ, Fintype.card_fin, smul_eq_mul] at hu
      omega
    have hj : ∃ j, 2 ≤ t j := by
      by_contra! g
      have hu := sum_le_card_nsmul univ (fun j => t j) 1 (fun j _ => by have := g j; omega)
      simp only [card_univ, Fintype.card_fin, smul_eq_mul] at hu
      omega
    obtain ⟨x, hx⟩ := hi
    obtain ⟨y, hy⟩ := hj
    exact ⟨x, y, by omega, .inl (by omega)⟩
  exact ⟨x, y, hx, .inr ⟨hi, hj⟩⟩

theorem solve_dense : OMA.R_arxiv_2008_00573_R3_H1_R1.H3 := by
  intro e n m hn2 hnm d t hd ht sd st _ _ h
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  let A := fun (a : Bool → Fin n) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
  let B := fun (a : Bool → Fin m) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
  refine list_bridge e n m d t sd A B (fun _ _ => rfl) (fun _ _ => rfl) ?_
  let Q := fun (d : Fin n → ℕ) (t : Fin m → ℕ) (S : Fin n → Fin m → Prop) =>
    ∃ (L : List ((Bool → Fin n) × (Bool → Fin m))) (C : (Fin n) → (Fin m) → Prop),
      (∀ i j, S i j → C i j) ∧ (∀ i j, C i j → 0 < d i ∧ 0 < t j) ∧
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b)
  let P := fun d t x y => ∃ S, Q d t S ∧ S x y
  have add := @extend_blocks (Fin n) (Fin m) _ _ A B (fun _ _ => rfl) (fun _ _ => rfl) Q (fun _ _ _ => Iff.rfl)
  have seed := one_block A B (fun _ _ => rfl) (fun _ _ => rfl) Q (fun _ _ _ => Iff.rfl)
  have root : ∀ d t x y, P d t x y ↔ ∃ S, Q d t S ∧ S x y := fun _ _ _ _ => Iff.rfl
  obtain ⟨x, y, hr, hb⟩ := select_marks e n m d t hn hm sd st h
  have hi := card_erase_add_one (mem_univ x)
  have hj := card_erase_add_one (mem_univ y)
  simp only [card_univ, Fintype.card_fin] at hi hj
  have result : P d t x y := by
    refine budget_induction P (start_map P Q root @add seed) (attach_row P Q root @add)
      (attach_duals P Q root @add) (attach_square P Q root @add) (attach_dual_square P Q root @add)
      _ (univ.erase x) (univ.erase y) d t x y rfl (notMem_erase _ _) (notMem_erase _ _)
      (fun i h g => (g (mem_erase.mpr ⟨h, mem_univ _⟩)).elim)
      (fun j h g => (g (mem_erase.mpr ⟨h, mem_univ _⟩)).elim)
      (fun i _ => hd i) (fun j _ => ht j) (hd x) (ht y) (by omega)
      (2 * e) ?_ ?_ (even_two_mul _) ?_
    · rw [add_sum_erase _ _ (mem_univ x), sd]
    · rw [add_sum_erase _ _ (mem_univ y), st]
    · rcases hb with g | ⟨g, k⟩
      · exact .inl (by omega)
      exact .inr ⟨fun i a => g i (mem_erase.mp a).1, fun j a => k j (mem_erase.mp a).1⟩
  obtain ⟨S, ⟨L, C, _, _, hd', ht', he', hc', hv', hf', hg'⟩, _⟩ := result
  exact ⟨L, C, hd', ht', he', hc', hv', hf', hg'⟩

end OMA.P_arxiv_2008_00573_R3_H1_R1_H3

theorem OMA.solution : OMA.R_arxiv_2008_00573_R3_H1_R1.H3 :=
  OMA.P_arxiv_2008_00573_R3_H1_R1_H3.solve_dense
