import OMAReductions.R_oeis_a304174_R1_H1_R1_H1_R1

open OMA.S_oeis_a304174

private def verifySeg : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, y, h => (x == y) && (h == 0)
  | k + 1, x, y, h =>
    if x == 1 then false
    else if x % 2 == 0 then
      match h with
      | 0 => false
      | h' + 1 => verifySeg k (x / 2) y h'
    else verifySeg k (3 * x + 1) y h

private lemma halvings_succ (x k : ℕ) :
    halvings x (k + 1) = (if x % 2 = 0 then 1 else 0) + halvings (T x) k := by
  unfold halvings
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]
  rw [add_comm]
  rfl

private lemma halvings_add (x k₁ k₂ : ℕ) :
    halvings x (k₁ + k₂) = halvings x k₁ + halvings (T^[k₁] x) k₂ := by
  induction k₁ generalizing x with
  | zero => simp [halvings]; rfl
  | succ k₁ ih =>
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega, halvings_succ, halvings_succ,
      ih (T x), Function.iterate_succ_apply]
    omega

private lemma verifySeg_spec : ∀ k x y h, verifySeg k x y h = true →
    T^[k] x = y ∧ (∀ j < k, T^[j] x ≠ 1) ∧ h = halvings x k
  | 0, x, y, h, hv => by
    simp only [verifySeg, Bool.and_eq_true, beq_iff_eq] at hv
    exact ⟨by simp [hv.1], fun j hj => by omega, by simp [halvings, hv.2]⟩
  | k + 1, x, y, h, hv => by
    unfold verifySeg at hv
    by_cases hx : x = 1
    · simp [hx] at hv
    · by_cases hev : x % 2 = 0
      · simp only [beq_iff_eq, hx, ↓reduceIte, hev] at hv
        cases h with
        | zero => simp at hv
        | succ h' =>
          have hTx : T x = x / 2 := by simp [T, hev]
          obtain ⟨hend, hne, hh⟩ := verifySeg_spec k (x / 2) y h' hv
          refine ⟨?_, ?_, ?_⟩
          · rw [Function.iterate_succ_apply, hTx]; exact hend
          · intro j hj
            rcases j with _ | j
            · simpa using hx
            · rw [Function.iterate_succ_apply, hTx]; exact hne j (by omega)
          · rw [halvings_succ, hTx, if_pos hev, ← hh]; omega
      · simp only [beq_iff_eq, hx, ↓reduceIte, hev] at hv
        have hTx : T x = 3 * x + 1 := by simp [T, hev]
        obtain ⟨hend, hne, hh⟩ := verifySeg_spec k (3 * x + 1) y h hv
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply, hTx]; exact hend
        · intro j hj
          rcases j with _ | j
          · simpa using hx
          · rw [Function.iterate_succ_apply, hTx]; exact hne j (by omega)
        · rw [halvings_succ, hTx, if_neg hev, ← hh]; omega

private def verifyChain : ℕ → List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | x, [], t, h => (x == 1) && (t == 0) && (h == 0)
  | x, (k, y, h1) :: rest, t, h =>
    verifySeg k x y h1 && Nat.ble k t && Nat.ble h1 h && verifyChain y rest (t - k) (h - h1)

private lemma verifyChain_spec : ∀ segs x t h, verifyChain x segs t h = true →
    T^[t] x = 1 ∧ (∀ j < t, T^[j] x ≠ 1) ∧ h = halvings x t
  | [], x, t, h, hv => by
    simp only [verifyChain, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨hx, ht⟩, hh⟩
    subst ht; subst hh
    exact ⟨by simp [hx], fun j hj => by omega, by simp [halvings]⟩
  | (k, y, h1) :: rest, x, t, h, hv => by
    simp only [verifyChain, Bool.and_eq_true, Nat.ble_eq] at hv
    rcases hv with ⟨⟨⟨hseg, hkt⟩, hh1⟩, hrest⟩
    obtain ⟨hy, hne1, hh1eq⟩ := verifySeg_spec k x y h1 hseg
    obtain ⟨hend, hne2, hh2eq⟩ := verifyChain_spec rest y (t - k) (h - h1) hrest
    have ht : t = k + (t - k) := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [ht, add_comm, Function.iterate_add_apply, hy]; exact hend
    · intro j hj
      by_cases hjk : j < k
      · exact hne1 j hjk
      · have hj' : j = (j - k) + k := by omega
        rw [hj', Function.iterate_add_apply, hy]
        exact hne2 (j - k) (by omega)
    · rw [ht, halvings_add, hy, ← hh1eq, ← hh2eq]; omega

private lemma first_hit_eq {n t₁ t₂ : ℕ}
    (h1 : T^[t₁] n = 1) (hn1 : ∀ j < t₁, T^[j] n ≠ 1)
    (h2 : T^[t₂] n = 1) (hn2 : ∀ j < t₂, T^[j] n ≠ 1) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd h1 (hn2 t₁ hlt)
  · rfl
  · exact absurd h2 (hn1 t₂ hgt)

private def checkRow (row t h : ℕ) (segs : List (ℕ × ℕ × ℕ)) : Bool :=
  verifyChain (18 * row + 5) segs t h &&
    Nat.ble (2 ^ (h + 1) * (3 ^ 32 * 993))
      (2 ^ 61 * (3 ^ (t - h + 1) * (12 * row + 3)))

private inductive BTree where
  | leaf (row t h : ℕ) (segs : List (ℕ × ℕ × ℕ)) : BTree
  | node (pivot : ℕ) (l r : BTree) : BTree

private def BTree.check : BTree → ℕ → ℕ → Bool
  | BTree.leaf row t h segs, lo, hi => (lo == row) && (hi == row + 1) && checkRow row t h segs
  | BTree.node piv l r, lo, hi => l.check lo piv && r.check piv hi

private lemma BTree.check_spec : ∀ (tr : BTree) lo hi row,
    tr.check lo hi = true → lo ≤ row ∧ row < hi → ∃ t h segs, checkRow row t h segs = true
  | BTree.leaf r t h segs, lo, hi, row, hc, ⟨hlo, hhi⟩ => by
    simp only [BTree.check, Bool.and_eq_true, beq_iff_eq] at hc
    have : row = r := by omega
    subst this
    exact ⟨t, h, segs, hc.2⟩
  | BTree.node piv l r, lo, hi, row, hc, ⟨hlo, hhi⟩ => by
    simp only [BTree.check, Bool.and_eq_true] at hc
    by_cases hp : row < piv
    · exact BTree.check_spec l lo piv row hc.1 ⟨hlo, hp⟩
    · exact BTree.check_spec r piv hi row hc.2 ⟨by omega, hhi⟩

private def tree : BTree :=
  BTree.node 75 (BTree.node 37 (BTree.node 18 (BTree.node 9 (BTree.node 4 (BTree.node 2 (BTree.node 1 (BTree.leaf 0 5 4 [(5, 1, 4)]) (BTree.leaf 1 15 11 [(15, 1, 11)])) (BTree.node 3 (BTree.leaf 2 109 69 [(20, 412, 11), (20, 668, 12), (20, 1079, 12), (20, 1732, 12), (20, 80, 14), (9, 1, 8)]) (BTree.leaf 3 32 22 [(20, 17, 13), (12, 1, 9)]))) (BTree.node 6 (BTree.node 5 (BTree.leaf 4 22 16 [(20, 4, 14), (2, 1, 2)]) (BTree.leaf 5 105 67 [(20, 155, 12), (20, 251, 12), (20, 2429, 11), (20, 650, 13), (20, 5, 15), (5, 1, 4)])) (BTree.node 7 (BTree.leaf 6 12 10 [(12, 1, 10)]) (BTree.node 8 (BTree.leaf 7 28 20 [(20, 40, 13), (8, 1, 7)]) (BTree.leaf 8 23 17 [(20, 8, 14), (3, 1, 3)]))))) (BTree.node 13 (BTree.node 11 (BTree.node 10 (BTree.leaf 9 67 44 [(20, 1619, 11), (20, 433, 13), (20, 20, 14), (7, 1, 6)]) (BTree.leaf 10 44 30 [(20, 304, 12), (20, 16, 14), (4, 1, 4)])) (BTree.node 12 (BTree.leaf 11 39 27 [(20, 56, 13), (19, 1, 14)]) (BTree.leaf 12 114 73 [(20, 364, 12), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]))) (BTree.node 15 (BTree.node 14 (BTree.leaf 13 52 35 [(20, 2308, 11), (20, 106, 14), (12, 1, 10)]) (BTree.leaf 14 122 78 [(20, 71, 13), (20, 700, 11), (20, 1132, 12), (20, 1822, 12), (20, 488, 13), (20, 4, 15), (2, 1, 2)])) (BTree.node 16 (BTree.leaf 15 91 59 [(20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)]) (BTree.node 17 (BTree.leaf 16 117 75 [(20, 484, 12), (20, 790, 12), (20, 1276, 12), (20, 2051, 12), (20, 92, 14), (17, 1, 13)]) (BTree.leaf 17 86 56 [(20, 502, 12), (20, 4858, 11), (20, 1300, 13), (20, 10, 15), (6, 1, 5)])))))) (BTree.node 27 (BTree.node 22 (BTree.node 20 (BTree.node 19 (BTree.leaf 18 50 34 [(20, 89, 13), (20, 26, 13), (10, 1, 8)]) (BTree.leaf 19 125 80 [(20, 94, 13), (20, 155, 12), (20, 251, 12), (20, 2429, 11), (20, 650, 13), (20, 5, 15), (5, 1, 4)])) (BTree.node 21 (BTree.leaf 20 94 61 [(20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]) (BTree.leaf 21 45 31 [(20, 616, 12), (20, 5, 15), (5, 1, 4)]))) (BTree.node 24 (BTree.node 23 (BTree.leaf 22 19 15 [(19, 1, 15)]) (BTree.leaf 23 40 28 [(20, 19, 14), (20, 1, 14)])) (BTree.node 25 (BTree.leaf 24 115 74 [(20, 121, 13), (20, 1186, 11), (20, 319, 13), (20, 3077, 11), (20, 23, 15), (15, 1, 11)]) (BTree.node 26 (BTree.leaf 25 40 28 [(20, 122, 13), (20, 1, 15)]) (BTree.leaf 26 35 25 [(20, 22, 14), (15, 1, 11)]))))) (BTree.node 32 (BTree.node 29 (BTree.node 28 (BTree.leaf 27 141 90 [(20, 4738, 11), (20, 214, 14), (20, 350, 12), (20, 566, 12), (20, 911, 12), (20, 244, 13), (20, 2, 15), (1, 1, 1)]) (BTree.leaf 28 48 33 [(20, 820, 12), (20, 40, 14), (8, 1, 7)])) (BTree.node 30 (BTree.leaf 29 79 52 [(20, 850, 12), (20, 1367, 12), (20, 61, 14), (19, 1, 14)]) (BTree.node 31 (BTree.leaf 30 43 30 [(20, 148, 13), (20, 8, 14), (3, 1, 3)]) (BTree.leaf 31 43 30 [(20, 152, 13), (20, 8, 14), (3, 1, 3)])))) (BTree.node 34 (BTree.node 33 (BTree.leaf 32 118 76 [(20, 161, 13), (20, 263, 12), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)]) (BTree.leaf 33 118 76 [(20, 970, 12), (20, 263, 13), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)])) (BTree.node 35 (BTree.leaf 34 131 84 [(20, 992, 12), (20, 274, 13), (20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)]) (BTree.node 36 (BTree.leaf 35 30 22 [(20, 1024, 12), (10, 1, 10)]) (BTree.leaf 36 25 19 [(20, 5, 15), (5, 1, 4)]))))))) (BTree.node 56 (BTree.node 46 (BTree.node 41 (BTree.node 39 (BTree.node 38 (BTree.leaf 37 95 62 [(20, 6460, 11), (20, 1727, 13), (20, 2768, 12), (20, 22, 15), (15, 1, 11)]) (BTree.leaf 38 126 81 [(20, 188, 13), (20, 310, 12), (20, 502, 12), (20, 4858, 11), (20, 1300, 13), (20, 10, 15), (6, 1, 5)])) (BTree.node 40 (BTree.leaf 39 126 81 [(20, 190, 13), (20, 310, 12), (20, 502, 12), (20, 4858, 11), (20, 1300, 13), (20, 10, 15), (6, 1, 5)]) (BTree.leaf 40 20 16 [(20, 1, 16)]))) (BTree.node 43 (BTree.node 42 (BTree.leaf 41 95 62 [(20, 7154, 11), (20, 1912, 13), (20, 3077, 12), (20, 23, 15), (15, 1, 11)]) (BTree.leaf 42 33 24 [(20, 34, 14), (13, 1, 10)])) (BTree.node 44 (BTree.leaf 43 59 40 [(20, 209, 13), (20, 58, 13), (19, 1, 14)]) (BTree.node 45 (BTree.leaf 44 121 78 [(20, 215, 13), (20, 350, 12), (20, 566, 12), (20, 911, 12), (20, 244, 13), (20, 2, 15), (1, 1, 1)]) (BTree.leaf 45 134 86 [(20, 218, 13), (20, 364, 12), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]))))) (BTree.node 51 (BTree.node 48 (BTree.node 47 (BTree.leaf 46 28 21 [(20, 40, 14), (8, 1, 7)]) (BTree.leaf 47 59 40 [(20, 1367, 12), (20, 61, 14), (19, 1, 14)])) (BTree.node 49 (BTree.leaf 48 28 21 [(20, 40, 14), (8, 1, 7)]) (BTree.node 50 (BTree.leaf 49 54 37 [(20, 238, 13), (20, 11, 14), (14, 1, 10)]) (BTree.leaf 50 67 45 [(20, 1453, 12), (20, 65, 14), (20, 20, 13), (7, 1, 6)])))) (BTree.node 53 (BTree.node 52 (BTree.leaf 51 67 45 [(20, 247, 13), (20, 67, 13), (20, 20, 13), (7, 1, 6)]) (BTree.leaf 52 129 83 [(20, 253, 13), (20, 412, 12), (20, 668, 12), (20, 1079, 12), (20, 1732, 12), (20, 80, 14), (9, 1, 8)])) (BTree.node 54 (BTree.leaf 53 129 83 [(20, 9227, 11), (20, 412, 14), (20, 668, 12), (20, 1079, 12), (20, 1732, 12), (20, 80, 14), (9, 1, 8)]) (BTree.node 55 (BTree.leaf 54 98 64 [(20, 263, 13), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)]) (BTree.leaf 55 23 18 [(20, 8, 15), (3, 1, 3)])))))) (BTree.node 65 (BTree.node 60 (BTree.node 58 (BTree.node 57 (BTree.leaf 56 111 72 [(20, 274, 13), (20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)]) (BTree.leaf 57 36 26 [(20, 46, 14), (16, 1, 12)])) (BTree.node 59 (BTree.leaf 58 62 42 [(20, 281, 13), (20, 76, 13), (20, 4, 14), (2, 1, 2)]) (BTree.leaf 59 62 42 [(20, 287, 13), (20, 77, 13), (20, 4, 14), (2, 1, 2)]))) (BTree.node 62 (BTree.node 61 (BTree.leaf 60 44 31 [(20, 49, 14), (20, 16, 13), (4, 1, 4)]) (BTree.leaf 61 44 31 [(20, 296, 13), (20, 16, 14), (4, 1, 4)])) (BTree.node 63 (BTree.leaf 62 44 31 [(20, 50, 14), (20, 16, 13), (4, 1, 4)]) (BTree.node 64 (BTree.leaf 63 57 39 [(20, 1834, 12), (20, 14, 15), (17, 1, 12)]) (BTree.leaf 64 31 23 [(20, 53, 14), (11, 1, 9)]))))) (BTree.node 70 (BTree.node 67 (BTree.node 66 (BTree.leaf 65 119 77 [(20, 322, 13), (20, 526, 12), (20, 850, 12), (20, 1367, 12), (20, 61, 14), (19, 1, 14)]) (BTree.leaf 66 101 66 [(20, 11482, 11), (20, 3068, 13), (20, 29524, 11), (20, 37, 16), (20, 2, 14), (1, 1, 1)])) (BTree.node 68 (BTree.leaf 67 70 47 [(20, 11662, 11), (20, 520, 14), (20, 26, 14), (10, 1, 8)]) (BTree.node 69 (BTree.leaf 68 39 28 [(20, 56, 14), (19, 1, 14)]) (BTree.leaf 69 132 85 [(20, 2000, 12), (20, 91, 14), (20, 890, 11), (20, 1438, 12), (20, 2308, 12), (20, 106, 14), (12, 1, 10)])))) (BTree.node 72 (BTree.node 71 (BTree.leaf 70 39 28 [(20, 58, 14), (19, 1, 14)]) (BTree.leaf 71 52 36 [(20, 344, 13), (20, 17, 14), (12, 1, 9)])) (BTree.node 73 (BTree.leaf 72 26 20 [(20, 10, 15), (6, 1, 5)]) (BTree.node 74 (BTree.leaf 73 145 93 [(20, 353, 13), (20, 95, 13), (20, 155, 12), (20, 251, 12), (20, 2429, 11), (20, 650, 13), (20, 5, 15), (5, 1, 4)]) (BTree.leaf 74 44 31 [(20, 2146, 12), (20, 16, 15), (4, 1, 4)])))))))) (BTree.node 113 (BTree.node 94 (BTree.node 84 (BTree.node 79 (BTree.node 77 (BTree.node 76 (BTree.leaf 75 114 74 [(20, 364, 13), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]) (BTree.leaf 76 127 82 [(20, 62, 14), (20, 103, 12), (20, 167, 12), (20, 1619, 11), (20, 433, 13), (20, 20, 14), (7, 1, 6)])) (BTree.node 78 (BTree.leaf 77 114 74 [(20, 2231, 12), (20, 3577, 12), (20, 956, 13), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]) (BTree.leaf 78 83 55 [(20, 2266, 12), (20, 3644, 12), (20, 976, 13), (20, 8, 15), (3, 1, 3)]))) (BTree.node 81 (BTree.node 80 (BTree.leaf 79 26 20 [(20, 64, 14), (6, 1, 6)]) (BTree.leaf 80 47 33 [(20, 65, 14), (20, 20, 13), (7, 1, 6)])) (BTree.node 82 (BTree.leaf 81 140 90 [(20, 2348, 12), (20, 107, 14), (20, 175, 12), (20, 283, 12), (20, 2734, 11), (20, 122, 14), (20, 1, 15)]) (BTree.node 83 (BTree.leaf 82 34 25 [(20, 11, 15), (14, 1, 10)]) (BTree.leaf 83 47 33 [(20, 67, 14), (20, 20, 13), (7, 1, 6)]))))) (BTree.node 89 (BTree.node 86 (BTree.node 85 (BTree.leaf 84 60 41 [(20, 407, 13), (20, 112, 13), (20, 1, 15)]) (BTree.leaf 85 60 41 [(20, 14762, 11), (20, 112, 15), (20, 1, 15)])) (BTree.node 87 (BTree.leaf 86 122 79 [(20, 71, 14), (20, 700, 11), (20, 1132, 12), (20, 1822, 12), (20, 488, 13), (20, 4, 15), (2, 1, 2)]) (BTree.node 88 (BTree.leaf 87 122 79 [(20, 71, 14), (20, 700, 11), (20, 1132, 12), (20, 1822, 12), (20, 488, 13), (20, 4, 15), (2, 1, 2)]) (BTree.leaf 88 29 22 [(20, 13, 15), (9, 1, 7)])))) (BTree.node 91 (BTree.node 90 (BTree.leaf 89 166 106 [(20, 2578, 12), (20, 4138, 12), (20, 188, 14), (20, 310, 12), (20, 502, 12), (20, 4858, 11), (20, 1300, 13), (20, 10, 15), (6, 1, 5)]) (BTree.leaf 90 135 87 [(20, 436, 13), (20, 121, 13), (20, 1186, 11), (20, 319, 13), (20, 3077, 11), (20, 23, 15), (15, 1, 11)])) (BTree.node 92 (BTree.leaf 91 73 49 [(20, 2636, 12), (20, 118, 14), (20, 34, 13), (13, 1, 10)]) (BTree.node 93 (BTree.leaf 92 135 87 [(20, 2666, 12), (20, 121, 14), (20, 1186, 11), (20, 319, 13), (20, 3077, 11), (20, 23, 15), (15, 1, 11)]) (BTree.leaf 93 86 57 [(20, 2693, 12), (20, 722, 13), (20, 196, 13), (20, 10, 14), (6, 1, 5)])))))) (BTree.node 103 (BTree.node 98 (BTree.node 96 (BTree.node 95 (BTree.leaf 94 34 25 [(20, 454, 13), (14, 1, 12)]) (BTree.leaf 95 29 22 [(20, 13, 15), (9, 1, 7)])) (BTree.node 97 (BTree.leaf 96 29 22 [(20, 80, 14), (9, 1, 8)]) (BTree.leaf 97 29 22 [(20, 13, 15), (9, 1, 7)]))) (BTree.node 100 (BTree.node 99 (BTree.leaf 98 55 38 [(20, 2837, 12), (20, 22, 15), (15, 1, 11)]) (BTree.leaf 99 47 33 [(20, 2866, 12), (20, 128, 14), (7, 1, 7)])) (BTree.node 101 (BTree.leaf 100 55 38 [(20, 2914, 12), (20, 22, 15), (15, 1, 11)]) (BTree.node 102 (BTree.leaf 101 161 103 [(20, 487, 13), (20, 4696, 11), (20, 214, 14), (20, 350, 12), (20, 566, 12), (20, 911, 12), (20, 244, 13), (20, 2, 15), (1, 1, 1)]) (BTree.leaf 102 130 84 [(20, 83, 14), (20, 137, 12), (20, 1336, 11), (20, 2158, 12), (20, 577, 13), (20, 160, 13), (10, 1, 9)]))))) (BTree.node 108 (BTree.node 105 (BTree.node 104 (BTree.leaf 103 130 84 [(20, 83, 14), (20, 137, 12), (20, 1336, 11), (20, 2158, 12), (20, 577, 13), (20, 160, 13), (10, 1, 9)]) (BTree.leaf 104 24 19 [(20, 16, 15), (4, 1, 4)])) (BTree.node 106 (BTree.leaf 105 174 111 [(20, 109348, 10), (20, 811, 15), (20, 218, 13), (20, 364, 12), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]) (BTree.node 107 (BTree.leaf 106 81 54 [(20, 3068, 12), (20, 29524, 11), (20, 37, 16), (20, 2, 14), (1, 1, 1)]) (BTree.leaf 107 143 92 [(20, 3098, 12), (20, 142, 14), (20, 233, 12), (20, 377, 12), (20, 3644, 11), (20, 976, 13), (20, 8, 15), (3, 1, 3)])))) (BTree.node 110 (BTree.node 109 (BTree.leaf 108 143 92 [(20, 3130, 12), (20, 142, 14), (20, 233, 12), (20, 377, 12), (20, 3644, 11), (20, 976, 13), (20, 8, 15), (3, 1, 3)]) (BTree.leaf 109 99 65 [(20, 526, 13), (20, 850, 12), (20, 1367, 12), (20, 61, 14), (19, 1, 14)])) (BTree.node 111 (BTree.leaf 110 50 35 [(20, 89, 14), (20, 26, 13), (10, 1, 8)]) (BTree.node 112 (BTree.leaf 111 143 92 [(20, 19276, 11), (20, 143, 15), (20, 233, 12), (20, 377, 12), (20, 3644, 11), (20, 976, 13), (20, 8, 15), (3, 1, 3)]) (BTree.leaf 112 63 43 [(20, 542, 13), (20, 148, 13), (20, 8, 14), (3, 1, 3)]))))))) (BTree.node 132 (BTree.node 122 (BTree.node 117 (BTree.node 115 (BTree.node 114 (BTree.leaf 113 63 43 [(20, 545, 13), (20, 148, 13), (20, 8, 14), (3, 1, 3)]) (BTree.leaf 114 112 73 [(20, 550, 13), (20, 890, 12), (20, 1438, 12), (20, 2308, 12), (20, 106, 14), (12, 1, 10)])) (BTree.node 116 (BTree.leaf 115 94 62 [(20, 3326, 12), (20, 31985, 11), (20, 1424, 14), (20, 11, 15), (14, 1, 10)]) (BTree.leaf 116 125 81 [(20, 94, 14), (20, 155, 12), (20, 251, 12), (20, 2429, 11), (20, 650, 13), (20, 5, 15), (5, 1, 4)]))) (BTree.node 119 (BTree.node 118 (BTree.leaf 117 169 108 [(20, 20302, 11), (20, 32525, 12), (20, 8687, 13), (20, 83501, 11), (20, 22295, 13), (20, 35720, 12), (20, 268, 15), (20, 13, 14), (9, 1, 7)]) (BTree.leaf 118 125 81 [(20, 95, 14), (20, 155, 12), (20, 251, 12), (20, 2429, 11), (20, 650, 13), (20, 5, 15), (5, 1, 4)])) (BTree.node 120 (BTree.leaf 119 24 19 [(20, 16, 15), (4, 1, 4)]) (BTree.node 121 (BTree.leaf 120 45 32 [(20, 98, 14), (20, 5, 14), (5, 1, 4)]) (BTree.leaf 121 138 89 [(20, 584, 13), (20, 161, 13), (20, 263, 12), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)]))))) (BTree.node 127 (BTree.node 124 (BTree.node 123 (BTree.leaf 122 138 89 [(20, 589, 13), (20, 161, 13), (20, 263, 12), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)]) (BTree.leaf 123 94 62 [(20, 3562, 12), (20, 958, 13), (20, 9232, 11), (20, 70, 15), (14, 1, 11)])) (BTree.node 125 (BTree.leaf 124 89 59 [(20, 3590, 12), (20, 962, 13), (20, 43, 14), (20, 13, 13), (9, 1, 7)]) (BTree.node 126 (BTree.leaf 125 138 89 [(20, 21688, 11), (20, 970, 14), (20, 263, 13), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)]) (BTree.leaf 126 138 89 [(20, 21869, 11), (20, 5840, 13), (20, 263, 14), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)])))) (BTree.node 129 (BTree.node 128 (BTree.leaf 127 151 97 [(20, 3676, 12), (20, 166, 14), (20, 274, 12), (20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)]) (BTree.leaf 128 32 24 [(20, 106, 14), (12, 1, 10)])) (BTree.node 130 (BTree.leaf 129 151 97 [(20, 623, 13), (20, 1000, 12), (20, 274, 13), (20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)]) (BTree.node 131 (BTree.leaf 130 151 97 [(20, 3760, 12), (20, 1012, 13), (20, 274, 13), (20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)]) (BTree.leaf 131 58 40 [(20, 634, 13), (20, 29, 14), (18, 1, 13)])))))) (BTree.node 141 (BTree.node 136 (BTree.node 134 (BTree.node 133 (BTree.leaf 132 76 51 [(20, 638, 13), (20, 6154, 11), (20, 46, 15), (16, 1, 12)]) (BTree.leaf 133 71 48 [(20, 641, 13), (20, 172, 13), (20, 52, 13), (11, 1, 9)])) (BTree.node 135 (BTree.leaf 134 19 16 [(19, 1, 16)]) (BTree.leaf 135 133 86 [(20, 109, 14), (20, 182, 12), (20, 1780, 11), (20, 479, 13), (20, 4616, 11), (20, 35, 15), (13, 1, 10)]))) (BTree.node 138 (BTree.node 137 (BTree.leaf 136 40 29 [(20, 112, 14), (20, 1, 15)]) (BTree.leaf 137 133 86 [(20, 110, 14), (20, 182, 12), (20, 1780, 11), (20, 479, 13), (20, 4616, 11), (20, 35, 15), (13, 1, 10)])) (BTree.node 139 (BTree.leaf 138 40 29 [(20, 112, 14), (20, 1, 15)]) (BTree.node 140 (BTree.leaf 139 40 29 [(20, 112, 14), (20, 1, 15)]) (BTree.leaf 140 40 29 [(20, 19, 15), (20, 1, 14)]))))) (BTree.node 146 (BTree.node 143 (BTree.node 142 (BTree.leaf 141 177 113 [(20, 24452, 11), (20, 39184, 12), (20, 292, 15), (20, 484, 12), (20, 790, 12), (20, 1276, 12), (20, 2051, 12), (20, 92, 14), (17, 1, 13)]) (BTree.leaf 142 146 94 [(20, 685, 13), (20, 31, 14), (20, 310, 11), (20, 502, 12), (20, 4858, 11), (20, 1300, 13), (20, 10, 15), (6, 1, 5)])) (BTree.node 144 (BTree.leaf 143 146 94 [(20, 4138, 12), (20, 188, 14), (20, 310, 12), (20, 502, 12), (20, 4858, 11), (20, 1300, 13), (20, 10, 15), (6, 1, 5)]) (BTree.node 145 (BTree.leaf 144 146 94 [(20, 695, 13), (20, 31, 14), (20, 310, 11), (20, 502, 12), (20, 4858, 11), (20, 1300, 13), (20, 10, 15), (6, 1, 5)]) (BTree.leaf 145 177 113 [(20, 25150, 11), (20, 6715, 13), (20, 299, 14), (20, 485, 12), (20, 790, 12), (20, 1276, 12), (20, 2051, 12), (20, 92, 14), (17, 1, 13)])))) (BTree.node 148 (BTree.node 147 (BTree.leaf 146 40 29 [(20, 704, 13), (20, 1, 16)]) (BTree.leaf 147 146 94 [(20, 4249, 12), (20, 1136, 13), (20, 310, 13), (20, 502, 12), (20, 4858, 11), (20, 1300, 13), (20, 10, 15), (6, 1, 5)])) (BTree.node 149 (BTree.leaf 148 146 94 [(20, 4283, 12), (20, 1144, 13), (20, 310, 13), (20, 502, 12), (20, 4858, 11), (20, 1300, 13), (20, 10, 15), (6, 1, 5)]) (BTree.node 150 (BTree.leaf 149 97 64 [(20, 25834, 11), (20, 1151, 14), (20, 11072, 11), (20, 14, 16), (17, 1, 12)]) (BTree.leaf 150 40 29 [(20, 724, 13), (20, 1, 16)]))))))))

private lemma tree_ok : tree.check 0 151 = true := by decide

theorem OMA.solution : OMA.R_oeis_a304174_R1_H1_R1_H1_R1.H1 := by
  intro row tail hrow htail hstep
  obtain ⟨t, h, segs, hchk⟩ := BTree.check_spec tree 0 151 row tree_ok ⟨Nat.zero_le _, by omega⟩
  simp only [checkRow, Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨hend, hne, hh⟩ := verifyChain_spec segs (18 * row + 5) t h hchk.1
  have ht : tail = t := first_hit_eq htail hstep hend hne
  subst ht
  rw [← hh, div_le_div_iff₀ (by positivity) (by positivity)]
  have hq : ((2 ^ (h + 1) * (3 ^ 32 * 993) : ℕ) : ℚ) ≤
      ((2 ^ 61 * (3 ^ (tail - h + 1) * (12 * row + 3)) : ℕ) : ℚ) := by
    exact_mod_cast hchk.2
  push_cast at hq
  linarith
