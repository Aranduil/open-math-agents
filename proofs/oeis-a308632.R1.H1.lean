import OMAReductions.R_oeis_a308632_R1

-- Step oeis-a308632.R1.H1
-- Credit: @charlesbreeze
-- Credit: @thatoneguy006 for the small-board reduction.
-- Source: https://lefttosolve.com/r/187360
-- Credit: Sudharsan Rajendiran and Dmitry Kamenetsky for the statement and conjecture.
-- Source: https://oeis.org/A308632
-- This finite search and its soundness proof were written by GPT-6.

open Finset OMA.S_oeis_a308632

namespace PeaceableSmall

/-!
A square is numbered by its row and column. Each table row records a possible
white square and a mask of the black squares that can coexist with it. We only
need the masks to overestimate the legal black squares. Selecting a white
square intersects the current mask with its table entry. We stop a branch as
soon as the remaining mask has fewer bits than the required black army.
-/

abbrev Sq (n : ℕ) := Fin n × Fin n

def idx {n : ℕ} (p : Sq n) := p.1.val * n + p.2.val

lemma idx_lt {n : ℕ} (p : Sq n) : idx p < n*n := by
  calc
    idx p < (p.1.val + 1) * n := by unfold idx; rw [Nat.add_mul, one_mul]; omega
    _ ≤ n * n := Nat.mul_le_mul_right n p.1.isLt

lemma idx_inj (n : ℕ) : Function.Injective (@idx n) := by
  intro p q h
  have h₁ : ∀ a b : Sq n, idx a = idx b → a.1.val ≤ b.1.val := by
    intro a b e
    by_contra! hlt
    have hc : (b.1.val + 1) * n ≤ a.1.val * n := Nat.mul_le_mul_right n hlt
    rw [Nat.add_mul, one_mul] at hc
    unfold idx at e
    omega
  have hfst := Nat.le_antisymm (h₁ p q h) (h₁ q p h.symm)
  apply Prod.ext (Fin.ext hfst)
  unfold idx at h
  rw [hfst] at h
  exact Fin.ext (Nat.add_left_cancel h)

def enough : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, w => w != 0 && enough k (w &&& (w - 1))

lemma keep_higher {w i j : ℕ} (h : w.testBit i) (hij : i < j)
    (hj : w.testBit j) : (w &&& (w-1)).testBit j := by
  have hmod : w % 2 ^ j ≠ 0 := by
    have ht : (w % 2 ^ j).testBit i := by simp [Nat.testBit_mod_two_pow, hij, h]
    intro h0
    simp [h0] at ht
  have hp : 0 < 2 ^ j := Nat.two_pow_pos _
  have ha := Nat.mod_add_div w (2^j)
  rw [Nat.mul_comm] at ha
  have hb := Nat.mod_lt w hp
  have he : (w - 1) / 2 ^ j = w / 2 ^ j := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, one_mul]; omega
  rw [Nat.testBit_and, hj, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, he,
    ← Nat.testBit_eq_decide_div_mod_eq]
  exact hj

lemma enough_of_support {k w : ℕ} {s : Finset ℕ} (hc : k ≤ s.card)
    (hs : ∀ i ∈ s, w.testBit i) : enough k w = true := by
  induction k generalizing w s with
  | zero => rfl
  | succ k ih =>
    have hn : s.Nonempty := Finset.card_pos.mp (by omega)
    let i := s.min' hn
    have hi : i ∈ s := min'_mem s hn
    have hw : w ≠ 0 := by
      have h := hs i hi
      intro e
      simp [e] at h
    rw [enough, Bool.and_eq_true]
    refine ⟨by simp [hw], ih (s := s.erase i) ?_ ?_⟩
    · rw [card_erase_of_mem hi]; omega
    · intro j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      exact keep_higher (hs i hi) (lt_of_le_of_ne (min'_le s j hj) (Ne.symm hne)) (hs j hj)

def search (t : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], d, w => decide (0 < d) || !(enough t w)
  | m :: ms, d, w =>
    match d with
    | 0 => !(enough t w)
    | k+1 => (!(enough t (w &&& m)) || search t ms k (w &&& m)) &&
      search t ms (k+1) w

def valid {n : ℕ} (l : List (Sq n × ℕ)) : Prop :=
  ∀ e ∈ l, ∀ q : Sq n, ¬OnLine e.1 q → e.2.testBit (idx q)

lemma impossible {n t : ℕ} (B : Finset (Sq n)) (hb : t ≤ B.card)
    (l : List (Sq n × ℕ)) (hv : valid l) (W : Finset (Sq n))
    (hW : ∀ p ∈ W, p ∈ l.map Prod.fst)
    (peace : ∀ p ∈ W, ∀ q ∈ B, ¬OnLine p q)
    (d w : ℕ) (hd : W.card = d) (bits : ∀ q ∈ B, w.testBit (idx q))
    (h : search t (l.map Prod.snd) d w) : False := by
  have rich : ∀ z : ℕ, (∀ q ∈ B, z.testBit (idx q)) → enough t z = true := by
    intro z hz
    refine enough_of_support (s := B.image idx) ?_ ?_
    · rwa [card_image_of_injective _ (idx_inj n)]
    · intro i hi
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hi
      exact hz q hq
  induction l generalizing W d w with
  | nil =>
    have h0 : W = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using hW p hp
    subst W
    subst d
    simp [search, rich w bits] at h
  | cons e l ih =>
    have hv' : valid l := fun a ha => hv a (List.mem_cons_of_mem _ ha)
    cases d with
    | zero => simp [search, rich w bits] at h
    | succ k =>
      rw [List.map_cons, search, Bool.and_eq_true] at h
      by_cases he : e.1 ∈ W
      · have hbits : ∀ q ∈ B, (w &&& e.2).testBit (idx q) := by
          intro q hq
          rw [Nat.testBit_and, bits q hq, hv e List.mem_cons_self q (peace e.1 he q hq)]
          rfl
        refine ih hv' (W.erase e.1) ?_ ?_ k (w &&& e.2) ?_ hbits ?_
        · intro p hp
          obtain ⟨hne, hmem⟩ := mem_erase.mp hp
          exact (List.mem_cons.mp (hW p hmem)).resolve_left hne
        · exact fun p hp => peace p (mem_of_mem_erase hp)
        · rw [card_erase_of_mem he, hd, Nat.succ_sub_one]
        · simpa only [rich _ hbits, Bool.not_true, Bool.false_or] using h.1
      · refine ih hv' W ?_ peace _ w hd bits h.2
        intro p hp
        exact (List.mem_cons.mp (hW p hp)).resolve_left (by rintro rfl; contradiction)

lemma cutoff {n d t : ℕ} (l : List (Sq n × ℕ))
    (hdr : ∀ p : Sq n, p ∈ l.map Prod.fst) (hv : valid l)
    (h : search t (l.map Prod.snd) d (2 ^ (n*n) - 1)) :
    ¬Coexist n d t := by
  rintro ⟨W, B, hw, hb, hp⟩
  refine impossible B (le_of_eq hb.symm) l hv W (fun p _ => hdr p) hp d _ hw ?_ h
  intro q _
  simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using idx_lt q

lemma bound {n d : ℕ} (ok : Coexist n d d) (bad : ¬Coexist n d (d+3)) :
    a n ≤ A250000 n + 2 := by
  have bound₁ : BddAbove {m : ℕ | Coexist n m m} := by
    refine ⟨Fintype.card (Sq n), ?_⟩
    rintro m ⟨W, _, hw, _, _⟩
    exact hw.symm.le.trans W.card_le_univ
  have hd : d ≤ A250000 n := le_csSup bound₁ ok
  unfold a
  split
  · omega
  refine csSup_le' ?_
  rintro k ⟨W,B,hw,hb,hp⟩
  by_contra! hk
  obtain ⟨W',hW,hw'⟩ := exists_subset_card_eq (show d ≤ W.card by omega)
  obtain ⟨B',hB,hb'⟩ := exists_subset_card_eq (show d + 3 ≤ B.card by omega)
  exact bad ⟨W',B',hw',hb',fun p h q g => hp p (hW h) q (hB g)⟩

lemma tiny {n : ℕ} (none : ¬Coexist n 1 1) : a n ≤ A250000 n + 2 := by
  have z : A250000 n ≤ 0 := by
    refine csSup_le' ?_
    rintro m ⟨W,B,hw,hb,hp⟩
    by_contra! h
    obtain ⟨p, hp'⟩ := card_pos.mp (show 0 < W.card by omega)
    obtain ⟨q, hq'⟩ := card_pos.mp (show 0 < B.card by omega)
    exact none ⟨{p}, {q}, card_singleton _, card_singleton _, by intro x hx y hy; rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact hp p hp' q hq'⟩
  simp [a, Nat.eq_zero_of_le_zero z]

def maskOK {n : ℕ} (e : Sq n × ℕ) (q : Sq n) : Bool :=
  decide (e.1.1 = q.1 ∨ e.1.2 = q.2 ∨
    e.1.1.val + q.2.val = q.1.val + e.1.2.val ∨
    e.1.1.val + e.1.2.val = q.1.val + q.2.val) || e.2.testBit (idx q)

lemma valid_of_test {n : ℕ} {l : List (Sq n × ℕ)}
    (h : ∀ q : Sq n, l.all (fun e => maskOK e q) = true) : valid l := by
  intro e he q hq
  have hp := List.all_eq_true.mp (h q) e he
  rw [maskOK, Bool.or_eq_true, decide_eq_true_eq] at hp
  exact hp.resolve_left (by simp only [OnLine, Fin.ext_iff] at *; omega)

private def board1 : List (Sq 1 × ℕ) := [
    ((0, 0), 0x0)]

private lemma case1 : a 1 ≤ A250000 1 + 2 := by
  apply tiny
  apply cutoff board1
  · decide +kernel
  · apply valid_of_test
    decide +kernel
  · decide +kernel

private def board2 : List (Sq 2 × ℕ) := [
    ((0, 1), 0x0),
    ((1, 0), 0x0),
    ((0, 0), 0x0),
    ((1, 1), 0x0)]

private lemma case2 : a 2 ≤ A250000 2 + 2 := by
  apply tiny
  apply cutoff board2
  · decide +kernel
  · apply valid_of_test
    decide +kernel
  · decide +kernel

private def board3 : List (Sq 3 × ℕ) := [
    ((0, 2), 0x88),
    ((1, 1), 0x0),
    ((2, 0), 0x22),
    ((0, 1), 0x140),
    ((1, 0), 0x104),
    ((1, 2), 0x41),
    ((2, 1), 0x5),
    ((0, 0), 0xa0),
    ((2, 2), 0xa)]

private lemma case3 : a 3 ≤ A250000 3 + 2 := by
  apply bound (d := 1)
  · refine ⟨{(0, 0)}, {(1, 2)}, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · unfold OnLine
      decide +kernel
  apply cutoff board3
  · decide +kernel
  · apply valid_of_test
    decide +kernel
  · decide +kernel

private def board4 : List (Sq 4 × ℕ) := [
    ((0, 3), 0x6530),
    ((1, 2), 0xa101),
    ((2, 1), 0x8085),
    ((3, 0), 0xca6),
    ((0, 2), 0xba10),
    ((1, 1), 0x5808),
    ((1, 3), 0x5303),
    ((2, 0), 0xc0ca),
    ((2, 2), 0x101a),
    ((3, 1), 0x85d),
    ((0, 1), 0xd580),
    ((1, 0), 0xac0c),
    ((2, 3), 0x3035),
    ((3, 2), 0x1ab),
    ((0, 0), 0x6ac0),
    ((3, 3), 0x356)]

private lemma case4 : a 4 ≤ A250000 4 + 2 := by
  apply bound (d := 2)
  · refine ⟨{(0, 0), (0, 1)}, {(1, 3), (3, 2)}, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · unfold OnLine
      decide +kernel
  apply cutoff board4
  · decide +kernel
  · apply valid_of_test
    decide +kernel
  · decide +kernel

private def board5 : List (Sq 5 × ℕ) := [
    ((0, 4), 0xe6ace0),
    ((1, 3), 0x16a8c03),
    ((2, 2), 0xa8822a),
    ((3, 1), 0x18062ad),
    ((4, 0), 0xe6ace),
    ((0, 3), 0x17b5460),
    ((1, 2), 0x1b54411),
    ((1, 4), 0xd59c07),
    ((2, 1), 0x15c0315),
    ((2, 3), 0x1518075),
    ((3, 0), 0x1c07356),
    ((3, 2), 0x110455b),
    ((4, 1), 0xc55bd),
    ((0, 2), 0x1bdaa20),
    ((1, 1), 0xdae018),
    ((2, 0), 0x1ae039a),
    ((2, 4), 0xb380eb),
    ((3, 3), 0x300eb6),
    ((4, 2), 0x8ab7b),
    ((0, 1), 0x1d6d700),
    ((1, 0), 0x16d701c),
    ((3, 4), 0x701d6d),
    ((4, 3), 0x1d6d7),
    ((0, 0), 0xeb6b80),
    ((4, 4), 0x3adae)]

private lemma case5 : a 5 ≤ A250000 5 + 2 := by
  apply bound (d := 3)
  · refine ⟨{(0, 0), (0, 1), (0, 3)}, {(2, 4), (3, 2), (4, 2)}, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · unfold OnLine
      decide +kernel
  apply cutoff board5
  · decide +kernel
  · apply valid_of_test
    decide +kernel
  · decide +kernel

private def board6 : List (Sq 6 × ℕ) := [
    ((0, 5), 0x79d6d73c0),
    ((1, 4), 0xbadac7007),
    ((2, 3), 0xd958c08d5),
    ((3, 2), 0xab1031a9b),
    ((4, 1), 0xe00e35b5d),
    ((5, 0), 0x3ceb6b9e),
    ((0, 4), 0xbeeb6b1c0),
    ((1, 3), 0xdf6563023),
    ((1, 5), 0x75b5cf00f),
    ((2, 2), 0x6eac40c6a),
    ((2, 4), 0xb6b1c01eb),
    ((3, 1), 0xd78038d6d),
    ((3, 3), 0x563023576),
    ((4, 0), 0xf00f3adae),
    ((4, 2), 0xc40c6a6fb),
    ((5, 1), 0x38d6d77d),
    ((0, 3), 0xdf7d958c0),
    ((1, 2), 0xedbab1031),
    ((2, 1), 0xb75e00e35),
    ((2, 5), 0x6d73c03d7),
    ((3, 0), 0xebc03ceb6),
    ((3, 4), 0xac7007aed),
    ((4, 3), 0x8c08d5db7),
    ((5, 2), 0x31a9befb),
    ((0, 2), 0xefb6eac40),
    ((1, 1), 0x76dd78038),
    ((2, 0), 0xdbaf00f3a),
    ((3, 5), 0x5cf00f5db),
    ((4, 4), 0x1c01ebb6e),
    ((5, 3), 0x23576df7),
    ((0, 1), 0xf5db75e00),
    ((1, 0), 0xbb6ebc03c),
    ((4, 5), 0x3c03d76dd),
    ((5, 4), 0x7aedbaf),
    ((0, 0), 0x7aedbaf00),
    ((5, 5), 0xf5db75e)]

private lemma case6 : a 6 ≤ A250000 6 + 2 := by
  apply bound (d := 5)
  · refine ⟨{(0, 0), (0, 1), (0, 2), (2, 2), (3, 0)}, {(1, 4), (1, 5), (4, 3), (5, 3), (5, 4)}, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · unfold OnLine
      decide +kernel
  apply cutoff board6
  · decide +kernel
  · apply valid_of_test
    decide +kernel
  · decide +kernel

private def board7 : List (Sq 7 × ℕ) := [
    ((0, 6), 0xf9ebb6ebcf80),
    ((1, 5), 0x17aedbae3c00f),
    ((2, 4), 0x1bb6ab8e023ab),
    ((3, 3), 0xdaae3018eab6),
    ((4, 2), 0x1ab880e3aadbb),
    ((5, 1), 0x1e0078ebb6ebd),
    ((6, 0), 0x3e7aedbaf3e),
    ((0, 5), 0x17ef5db75c780),
    ((1, 4), 0x1bf76d571c047),
    ((1, 6), 0xf5db75e7c01f),
    ((2, 3), 0x1ddb55c6031d5),
    ((2, 5), 0x176dd71e007d7),
    ((3, 2), 0x16f57101c755b),
    ((3, 4), 0x1b55c7011d5ed),
    ((4, 1), 0x1d7c00f1d76dd),
    ((4, 3), 0x157180c755b77),
    ((5, 0), 0x1f007cf5db75e),
    ((5, 2), 0x1c4071d56ddfb),
    ((6, 1), 0x3c75db75efd),
    ((0, 4), 0x1bf7eedaae380),
    ((1, 3), 0x1dfbb6ab8c063),
    ((2, 2), 0xeedeae2038ea),
    ((2, 6), 0xedbaf3e00faf),
    ((3, 1), 0x1b7af801e3aed),
    ((3, 5), 0x16eb8f003ebdb),
    ((4, 0), 0x1ebe00f9ebb6e),
    ((4, 4), 0xae3808eaf6ee),
    ((5, 3), 0x18c063aadbbf7),
    ((6, 2), 0x38eab6efdfb),
    ((0, 3), 0x1dfbf76d57180),
    ((1, 2), 0x1edddbd5c4071),
    ((2, 1), 0x1776f5f003c75),
    ((3, 0), 0x1dbd7c01f3d76),
    ((3, 6), 0xdd79f007d7b7),
    ((4, 5), 0x15c7801f5eddd),
    ((5, 4), 0x11c04757b776f),
    ((6, 3), 0x31d56ddfbf7),
    ((0, 2), 0x1efdbbb7ab880),
    ((1, 1), 0xf6eedebe0078),
    ((2, 0), 0x1bbb7af803e7a),
    ((4, 6), 0xbcf803ebdbbb),
    ((5, 5), 0x3c00faf6eede),
    ((6, 4), 0x23abdbbb7ef),
    ((0, 1), 0x1f5edddbd7c00),
    ((1, 0), 0x17b776f5f007c),
    ((5, 6), 0x7c01f5edddbd),
    ((6, 5), 0x7d7b776f5f),
    ((0, 0), 0xfaf6eedebe00),
    ((6, 6), 0xfaf6eedebe)]


-- Check disjoint ranges of possible first white squares independently.
-- Each branch still searches the complete suffix of the board.
private def leads : ℕ → List ℕ → Bool
  | 0, _ => true
  | _, [] => true
  | j+1, m :: ms => search 10 ms 6 ((2^(7*7)-1) &&& m) && leads j ms

private lemma join_search (j : ℕ) (l : List ℕ)
    (ha : leads j l)
    (hb : search 10 (l.drop j) 7 (2^(7*7)-1)) :
    search 10 l 7 (2^(7*7)-1) := by
  induction j generalizing l with
  | zero => exact hb
  | succ j ih =>
    cases l with
    | nil => rfl
    | cons m ms =>
      rw [leads, Bool.and_eq_true] at ha
      change ((!enough 10 ((2^(7*7)-1) &&& m) ||
        search 10 ms 6 ((2^(7*7)-1) &&& m)) && search 10 ms 7 (2^(7*7)-1)) = true
      rw [Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨Or.inr ha.1, ih ms ha.2 hb⟩

private def order7 := board7.map Prod.snd

private lemma group1 : leads 1 (order7.drop 0) := by decide +kernel
private lemma group2 : leads 1 (order7.drop 1) := by decide +kernel
private lemma group3 : leads 2 (order7.drop 2) := by decide +kernel
private lemma group4 : leads 1 (order7.drop 4) := by decide +kernel
private lemma group5 : leads 2 (order7.drop 5) := by decide +kernel
private lemma group6 : leads 1 (order7.drop 7) := by decide +kernel
private lemma group7 : leads 2 (order7.drop 8) := by decide +kernel
private lemma group8 : leads 2 (order7.drop 10) := by decide +kernel
private lemma group9 : leads 2 (order7.drop 12) := by decide +kernel
private lemma group10 : leads 3 (order7.drop 14) := by decide +kernel
private lemma group11 : leads 4 (order7.drop 17) := by decide +kernel
private lemma group12 : leads 7 (order7.drop 21) := by decide +kernel

private lemma case7 : a 7 ≤ A250000 7 + 2 := by
  apply bound (d := 7)
  · refine ⟨{(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (4, 0), (4, 1)}, {(2, 5), (2, 6), (3, 6), (5, 3), (5, 4), (6, 4), (6, 5)}, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · unfold OnLine
      decide +kernel
  apply cutoff board7
  · decide +kernel
  · apply valid_of_test
    decide +kernel
  · refine join_search 1 (order7.drop 0) group1 ?_
    refine join_search 1 (order7.drop 1) group2 ?_
    refine join_search 2 (order7.drop 2) group3 ?_
    refine join_search 1 (order7.drop 4) group4 ?_
    refine join_search 2 (order7.drop 5) group5 ?_
    refine join_search 1 (order7.drop 7) group6 ?_
    refine join_search 2 (order7.drop 8) group7 ?_
    refine join_search 2 (order7.drop 10) group8 ?_
    refine join_search 2 (order7.drop 12) group9 ?_
    refine join_search 3 (order7.drop 14) group10 ?_
    refine join_search 4 (order7.drop 17) group11 ?_
    refine join_search 7 (order7.drop 21) group12 ?_
    decide +kernel

end PeaceableSmall

open PeaceableSmall in
theorem OMA.solution : OMA.R_oeis_a308632_R1.H1 := by
  intro n hn h7
  interval_cases n
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
