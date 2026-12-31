import OMAReductions.R_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063_R1
import Mathlib

-- Credit: @GusEllerm

namespace DeckCollisionH2

open OMA.S_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063 Finset

private def d0 (i : Fin 67) : ℤ := ((u i).toNat : ℤ) - (v i).toNat

private def s0 (i : Fin 67) : ℤ := ((u i).toNat : ℤ) + (v i).toNat - 1

private def wMat (b : Fin 8) (i j : Fin 67) : ℤ :=
  if i < j then
    ((i.val.choose 0 * (j.val - i.val - 1).choose (b.val - 0 - 1) *
      (67 - j.val - 1).choose (8 - b.val - 1) : ℕ) : ℤ)
  else 0

private def coeff (b : Fin 8) (k : Fin 67) : ℤ :=
  ∑ i : Fin 67, (wMat b i k * d0 i + wMat b k i * d0 i)

private lemma sum_eq_dot (b : Fin 8) (s : Fin 67 → ℤ) :
    (∑ i : Fin 67, ∑ j : Fin 67, wMat b i j * (d0 i * s j + s i * d0 j)) =
      ∑ k : Fin 67, coeff b k * s k := by
  have h1 : ∀ i j : Fin 67, wMat b i j * (d0 i * s j + s i * d0 j) =
      wMat b i j * d0 i * s j + wMat b i j * d0 j * s i := fun i j => by ring
  simp_rw [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => wMat b i j * d0 i * s j)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold coeff
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private structure Entry where
  idx : Fin 67
  c2 : ℤ
  c4 : ℤ
  t : ℤ
  b2 : ℕ
  b4 : ℕ

private def tailEntries : List Entry :=
  [ ⟨⟨6, by decide⟩, -11171898, 488820, -1, 39170993, 3782630⟩,
    ⟨⟨7, by decide⟩, -11193242, 440350, 1, 27999095, 3293810⟩,
    ⟨⟨11, by decide⟩, 6074857, 42720, 1, 16805853, 2853460⟩,
    ⟨⟨3, by decide⟩, 2747871, 311744, 1, 10730996, 2810740⟩,
    ⟨⟨9, by decide⟩, -2162670, 247964, -1, 7983125, 2498996⟩,
    ⟨⟨24, by decide⟩, 1818972, -262676, 1, 5820455, 2251032⟩,
    ⟨⟨21, by decide⟩, -343539, -274250, 1, 4001483, 1988356⟩,
    ⟨⟨20, by decide⟩, -336544, -252840, 1, 3657944, 1714106⟩,
    ⟨⟨19, by decide⟩, -329549, -232642, -1, 3321400, 1461266⟩,
    ⟨⟨18, by decide⟩, -322554, -213656, -1, 2991851, 1228624⟩,
    ⟨⟨17, by decide⟩, -315559, -195882, 1, 2669297, 1014968⟩,
    ⟨⟨16, by decide⟩, -308564, -179320, -1, 2353738, 819086⟩,
    ⟨⟨27, by decide⟩, 385371, -158096, -1, 2045174, 639766⟩,
    ⟨⟨15, by decide⟩, -301569, -163970, 1, 1659803, 481670⟩,
    ⟨⟨14, by decide⟩, -294574, -149832, 1, 1358234, 317700⟩,
    ⟨⟨30, by decide⟩, -550578, -35900, 1, 1063660, 167868⟩,
    ⟨⟨36, by decide⟩, -270006, 38560, 1, 513082, 131968⟩,
    ⟨⟨33, by decide⟩, 120738, 31540, 1, 243076, 93408⟩,
    ⟨⟨39, by decide⟩, -46122, 17086, -1, 122338, 61868⟩,
    ⟨⟨42, by decide⟩, 70560, -6944, 1, 76216, 44782⟩,
    ⟨⟨45, by decide⟩, 825, -10130, 1, 5656, 37838⟩,
    ⟨⟨46, by decide⟩, 526, -7840, 1, 4831, 27708⟩,
    ⟨⟨47, by decide⟩, 227, -5898, -1, 4305, 19868⟩,
    ⟨⟨48, by decide⟩, -72, -4304, -1, 4078, 13970⟩,
    ⟨⟨49, by decide⟩, -371, -3058, 1, 4006, 9666⟩,
    ⟨⟨50, by decide⟩, -670, -2160, -1, 3635, 6608⟩,
    ⟨⟨51, by decide⟩, -969, -1610, 1, 2965, 4448⟩,
    ⟨⟨52, by decide⟩, -1268, -1408, 1, 1996, 2838⟩,
    ⟨⟨55, by decide⟩, 574, -910, 1, 728, 1430⟩,
    ⟨⟨57, by decide⟩, 126, -404, -1, 154, 520⟩,
    ⟨⟨60, by decide⟩, -6, 60, -1, 28, 116⟩,
    ⟨⟨61, by decide⟩, -1, 50, 1, 22, 56⟩,
    ⟨⟨63, by decide⟩, 0, 6, 1, 21, 6⟩,
    ⟨⟨59, by decide⟩, -21, 0, 1, 21, 0⟩ ]

private def headEntry : Entry :=
  ⟨⟨5, by decide⟩, -11183063, 459730, 1, 50354056, 4242360⟩

private def allEntries : List Entry := headEntry :: tailEntries

private def freeIdxs : List (Fin 67) := allEntries.map Entry.idx

private def dot2 (L : List Entry) (s : Fin 67 → ℤ) : ℤ :=
  (L.map fun e => e.c2 * s e.idx).sum

private def dot4 (L : List Entry) (s : Fin 67 → ℤ) : ℤ :=
  (L.map fun e => e.c4 * s e.idx).sum

private def sufSum2 : List Entry → ℕ
  | [] => 0
  | e :: rest => e.c2.natAbs + sufSum2 rest

private def sufSum4 : List Entry → ℕ
  | [] => 0
  | e :: rest => e.c4.natAbs + sufSum4 rest

private def sufValid : List Entry → Bool
  | [] => true
  | e :: rest => decide (e.b2 = e.c2.natAbs + sufSum2 rest) &&
                 decide (e.b4 = e.c4.natAbs + sufSum4 rest) &&
                 sufValid rest

private def checkBB : List Entry → ℤ → ℤ → Bool → Bool
  | [], s2, s4, matched => (s2 != 0 || s4 != 0) || matched
  | e :: rest, s2, s4, matched =>
    if s2.natAbs > e.b2 || s4.natAbs > e.b4 then true
    else
      checkBB rest (s2 + e.c2) (s4 + e.c4) (matched && decide (e.t == 1)) &&
      checkBB rest (s2 - e.c2) (s4 - e.c4) (matched && decide (e.t == -1))

private lemma abs_dot2_le : ∀ (L : List Entry) (s : Fin 67 → ℤ),
    (∀ e ∈ L, s e.idx = 1 ∨ s e.idx = -1) → (dot2 L s).natAbs ≤ sufSum2 L
  | [], _, _ => by simp [dot2, sufSum2]
  | e :: rest, s, hs => by
    simp only [dot2, List.map_cons, List.sum_cons, sufSum2]
    have hhead : (e.c2 * s e.idx).natAbs = e.c2.natAbs := by
      rcases hs e (by simp) with h | h <;> simp [h]
    have htail := abs_dot2_le rest s (fun x hx => hs x (by simp [hx]))
    have htri := Int.natAbs_add_le (e.c2 * s e.idx) (dot2 rest s)
    dsimp only [dot2] at htri htail
    omega

private lemma abs_dot4_le : ∀ (L : List Entry) (s : Fin 67 → ℤ),
    (∀ e ∈ L, s e.idx = 1 ∨ s e.idx = -1) → (dot4 L s).natAbs ≤ sufSum4 L
  | [], _, _ => by simp [dot4, sufSum4]
  | e :: rest, s, hs => by
    simp only [dot4, List.map_cons, List.sum_cons, sufSum4]
    have hhead : (e.c4 * s e.idx).natAbs = e.c4.natAbs := by
      rcases hs e (by simp) with h | h <;> simp [h]
    have htail := abs_dot4_le rest s (fun x hx => hs x (by simp [hx]))
    have htri := Int.natAbs_add_le (e.c4 * s e.idx) (dot4 rest s)
    dsimp only [dot4] at htri htail
    omega

private lemma checkBB_sound : ∀ (L : List Entry) (s : Fin 67 → ℤ) (s2 s4 : ℤ) (matched : Bool),
    sufValid L = true →
    checkBB L s2 s4 matched = true →
    (∀ e ∈ L, s e.idx = 1 ∨ s e.idx = -1) →
    s2 + dot2 L s = 0 →
    s4 + dot4 L s = 0 →
    matched = true ∧ ∀ e ∈ L, s e.idx = e.t
  | [], _, s2, s4, matched, _, hchk, _, h2, h4 => by
    simp only [dot2, dot4, List.map_nil, List.sum_nil, add_zero] at h2 h4
    subst h2; subst h4
    simp only [checkBB, bne_self_eq_false, Bool.or_self, Bool.false_or] at hchk
    exact ⟨hchk, by simp⟩
  | e :: rest, s, s2, s4, matched, hsuf, hchk, hpm, h2, h4 => by
    simp only [sufValid, Bool.and_eq_true, decide_eq_true_eq] at hsuf
    rcases hsuf with ⟨⟨hb2, hb4⟩, hsuf_rest⟩
    have hle2 : s2.natAbs ≤ e.b2 := by
      have hneg : s2 = -dot2 (e :: rest) s := by omega
      rw [hneg, Int.natAbs_neg, hb2]
      exact abs_dot2_le (e :: rest) s hpm
    have hle4 : s4.natAbs ≤ e.b4 := by
      have hneg : s4 = -dot4 (e :: rest) s := by omega
      rw [hneg, Int.natAbs_neg, hb4]
      exact abs_dot4_le (e :: rest) s hpm
    unfold checkBB at hchk
    have hcond : (decide (s2.natAbs > e.b2) || decide (s4.natAbs > e.b4)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      exact ⟨hle2, hle4⟩
    rw [if_neg (by rw [hcond]; decide)] at hchk
    rw [Bool.and_eq_true] at hchk
    simp only [dot2, dot4, List.map_cons, List.sum_cons] at h2 h4
    have hpm_rest : ∀ x ∈ rest, s x.idx = 1 ∨ s x.idx = -1 := fun x hx => hpm x (by simp [hx])
    rcases hpm e (by simp) with h1 | h1
    · have h2' : (s2 + e.c2) + dot2 rest s = 0 := by dsimp [dot2]; rw [h1, mul_one] at h2; omega
      have h4' : (s4 + e.c4) + dot4 rest s = 0 := by dsimp [dot4]; rw [h1, mul_one] at h4; omega
      obtain ⟨hm, hrest⟩ := checkBB_sound rest s (s2 + e.c2) (s4 + e.c4)
        (matched && decide (e.t == 1)) hsuf_rest hchk.1 hpm_rest h2' h4'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      refine ⟨hm.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h1.trans hm.2.symm
      · exact hrest x hx'
    · have h2' : (s2 - e.c2) + dot2 rest s = 0 := by dsimp [dot2]; rw [h1, mul_neg_one] at h2; omega
      have h4' : (s4 - e.c4) + dot4 rest s = 0 := by dsimp [dot4]; rw [h1, mul_neg_one] at h4; omega
      obtain ⟨hm, hrest⟩ := checkBB_sound rest s (s2 - e.c2) (s4 - e.c4)
        (matched && decide (e.t == -1)) hsuf_rest hchk.2 hpm_rest h2' h4'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      refine ⟨hm.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h1.trans hm.2.symm
      · exact hrest x hx'

private theorem entries_nodup : freeIdxs.Nodup := by decide +kernel
private theorem entries_free : ∀ i : Fin 67, (i ∈ freeIdxs ↔ d0 i = 0) := by decide +kernel
private theorem entries_d0_abs : ∀ i : Fin 67, d0 i = 0 ∨ |d0 i| = 1 := by decide +kernel
private theorem entries_s0_zero : ∀ i : Fin 67, i ∉ freeIdxs → s0 i = 0 := by decide +kernel
private theorem entries_match_c2 : allEntries.all (fun e => decide (e.c2 = coeff 2 e.idx)) = true := by decide +kernel
private theorem entries_match_c4 : allEntries.all (fun e => decide (e.c4 = coeff 4 e.idx)) = true := by decide +kernel
private theorem entries_match_s0 : allEntries.all (fun e => decide (e.t = s0 e.idx)) = true := by decide +kernel
private theorem tail_suf_valid : sufValid tailEntries = true := by decide +kernel
private theorem bb_verified : checkBB tailEntries headEntry.c2 headEntry.c4 true = true := by decide +kernel

private lemma sum_eq_dot_entries (b : Fin 8) (f : Entry → ℤ)
    (hf : ∀ e ∈ allEntries, f e = coeff b e.idx)
    (s : Fin 67 → ℤ) (hs0 : ∀ i : Fin 67, i ∉ freeIdxs → s i = 0) :
    (∑ k : Fin 67, coeff b k * s k) = (allEntries.map fun e => f e * s e.idx).sum := by
  have hsub : ∑ k : Fin 67, coeff b k * s k = ∑ k ∈ freeIdxs.toFinset, coeff b k * s k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    rw [List.mem_toFinset] at hk
    rw [hs0 k hk, mul_zero]
  rw [hsub, List.sum_toFinset _ entries_nodup]
  dsimp only [freeIdxs]
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun e he => by simp [hf e he]

private lemma solve_positive (s : Fin 67 → ℤ)
    (habs : ∀ i : Fin 67, |d0 i| + |s i| = 1)
    (h2 : (∑ k : Fin 67, coeff 2 k * s k) = 0)
    (h4 : (∑ k : Fin 67, coeff 4 k * s k) = 0)
    (hhead : s headEntry.idx = 1) :
    ∀ i : Fin 67, s i = s0 i := by
  have hs0_zero : ∀ i : Fin 67, i ∉ freeIdxs → s i = 0 := by
    intro i hi
    have hdne : d0 i ≠ 0 := fun hd => hi ((entries_free i).mpr hd)
    have hd1 : |d0 i| = 1 := (entries_d0_abs i).resolve_left hdne
    have hsi := habs i
    have : |s i| = 0 := by omega
    exact abs_eq_zero.mp this
  have hpm_all : ∀ e ∈ allEntries, s e.idx = 1 ∨ s e.idx = -1 := by
    intro e he
    have hd0 : d0 e.idx = 0 := (entries_free e.idx).mp (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hsi := habs e.idx
    rw [hd0, abs_zero, zero_add] at hsi
    exact abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hsi
  have hc2 : ∀ e ∈ allEntries, e.c2 = coeff 2 e.idx := fun e he =>
    of_decide_eq_true (List.all_eq_true.mp entries_match_c2 e he)
  have hc4 : ∀ e ∈ allEntries, e.c4 = coeff 4 e.idx := fun e he =>
    of_decide_eq_true (List.all_eq_true.mp entries_match_c4 e he)
  have ht0 : ∀ e ∈ allEntries, e.t = s0 e.idx := fun e he =>
    of_decide_eq_true (List.all_eq_true.mp entries_match_s0 e he)
  have hd2 : headEntry.c2 + dot2 tailEntries s = 0 := by
    have := sum_eq_dot_entries 2 Entry.c2 hc2 s hs0_zero
    rw [h2] at this
    change 0 = (headEntry.c2 * s headEntry.idx) + dot2 tailEntries s at this
    rw [hhead, mul_one] at this
    exact this.symm
  have hd4 : headEntry.c4 + dot4 tailEntries s = 0 := by
    have := sum_eq_dot_entries 4 Entry.c4 hc4 s hs0_zero
    rw [h4] at this
    change 0 = (headEntry.c4 * s headEntry.idx) + dot4 tailEntries s at this
    rw [hhead, mul_one] at this
    exact this.symm
  have htail := (checkBB_sound tailEntries s headEntry.c2 headEntry.c4 true tail_suf_valid
    bb_verified (fun e he => hpm_all e (List.mem_cons_of_mem _ he)) hd2 hd4).2
  intro i
  by_cases hi : i ∈ freeIdxs
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
    rcases List.mem_cons.mp he with rfl | he'
    · rw [hhead, ← ht0 headEntry (List.mem_cons_self ..)]
      rfl
    · rw [htail e he', ht0 e (List.mem_cons_of_mem _ he')]
  · rw [hs0_zero i hi, entries_s0_zero i hi]

theorem h2_proof :
    ∀ d s : Fin 67 → ℤ,
      ((∀ i, d i = ((u i).toNat : ℤ) - (v i).toNat) ∨
       (∀ i, d i = ((v i).toNat : ℤ) - (u i).toNat)) →
      (∀ i, |d i| + |s i| = 1) →
      (∀ a b : Fin 8, a = 0 → (b = 2 ∨ b = 4) →
        (∑ i : Fin 67, ∑ j : Fin 67, if i < j then
          ((i.val.choose a.val * (j.val - i.val - 1).choose (b.val - a.val - 1) *
            (67 - j.val - 1).choose (8 - b.val - 1) : ℕ) : ℤ) *
              (d i * s j + s i * d j) else 0) = 0) →
      (∀ i, s i = ((u i).toNat : ℤ) + (v i).toNat - 1) ∨
      (∀ i, s i = 1 - ((u i).toNat : ℤ) - (v i).toNat) := by
  intro d s hd habs hmom
  have hd_abs : ∀ i : Fin 67, |d0 i| + |s i| = 1 := by
    intro i
    rcases hd with h | h
    · have hi : d i = d0 i := h i
      rw [← hi]; exact habs i
    · have hi : d i = -d0 i := by dsimp [d0]; linarith [h i]
      have h' := habs i
      rw [hi, abs_neg] at h'
      exact h'
  have hdot : ∀ b : Fin 8, b = 2 ∨ b = 4 → (∑ k : Fin 67, coeff b k * s k) = 0 := by
    intro b hb
    have h0 := hmom 0 b rfl hb
    have hrewrite : (∑ i : Fin 67, ∑ j : Fin 67, wMat b i j * (d i * s j + s i * d j)) = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold wMat
      split_ifs
      · simp only [Fin.val_zero]
      · simp
    rw [← sum_eq_dot b s]
    rcases hd with h | h
    · rw [← hrewrite]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi : d i = d0 i := h i
      have hj : d j = d0 j := h j
      rw [hi, hj]
    · have hneg : (∑ i : Fin 67, ∑ j : Fin 67, wMat b i j * (d i * s j + s i * d j)) =
          -(∑ i : Fin 67, ∑ j : Fin 67, wMat b i j * (d0 i * s j + s i * d0 j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hi : d i = -d0 i := by dsimp [d0]; linarith [h i]
        have hj : d j = -d0 j := by dsimp [d0]; linarith [h j]
        rw [hi, hj]; ring
      linarith
  have h2 := hdot 2 (Or.inl rfl)
  have h4 := hdot 4 (Or.inr rfl)
  have hhead_pm : s headEntry.idx = 1 ∨ s headEntry.idx = -1 := by
    have hd0 : d0 headEntry.idx = 0 := (entries_free headEntry.idx).mp (List.mem_cons_self ..)
    have hsi := hd_abs headEntry.idx
    rw [hd0, abs_zero, zero_add] at hsi
    exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hsi
  rcases hhead_pm with h1 | h1
  · left
    exact solve_positive s hd_abs h2 h4 h1
  · right
    have hneg_abs : ∀ i : Fin 67, |d0 i| + |-s i| = 1 := fun i => by rw [abs_neg]; exact hd_abs i
    have hneg2 : (∑ k : Fin 67, coeff 2 k * (-s k)) = 0 := by
      have : (∑ k : Fin 67, coeff 2 k * (-s k)) = -(∑ k : Fin 67, coeff 2 k * s k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hneg4 : (∑ k : Fin 67, coeff 4 k * (-s k)) = 0 := by
      have : (∑ k : Fin 67, coeff 4 k * (-s k)) = -(∑ k : Fin 67, coeff 4 k * s k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hsol := solve_positive (fun i => -s i) hneg_abs hneg2 hneg4 (by simp [h1])
    intro i
    have hi := hsol i
    dsimp [s0] at hi
    linarith

end DeckCollisionH2

theorem OMA.solution : OMA.R_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063_R1.H2 := DeckCollisionH2.h2_proof
