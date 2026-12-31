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
  BTree.node 226 (BTree.node 188 (BTree.node 169 (BTree.node 160 (BTree.node 155 (BTree.node 153 (BTree.node 152 (BTree.leaf 151 53 37 [(20, 4373, 12), (20, 34, 15), (13, 1, 10)]) (BTree.leaf 152 128 83 [(20, 124, 14), (20, 206, 12), (20, 334, 12), (20, 3238, 11), (20, 866, 13), (20, 40, 14), (8, 1, 7)])) (BTree.node 154 (BTree.leaf 153 159 102 [(20, 4426, 12), (20, 7108, 12), (20, 322, 14), (20, 526, 12), (20, 850, 12), (20, 1367, 12), (20, 61, 14), (19, 1, 14)]) (BTree.leaf 154 128 83 [(20, 125, 14), (20, 206, 12), (20, 334, 12), (20, 3238, 11), (20, 866, 13), (20, 40, 14), (8, 1, 7)]))) (BTree.node 157 (BTree.node 156 (BTree.leaf 155 66 45 [(20, 4481, 12), (20, 200, 14), (20, 10, 14), (6, 1, 5)]) (BTree.leaf 156 172 110 [(20, 4511, 12), (20, 43366, 11), (20, 11582, 13), (20, 111334, 11), (20, 29726, 13), (20, 47626, 12), (20, 59, 16), (20, 17, 13), (12, 1, 9)])) (BTree.node 158 (BTree.leaf 157 35 26 [(20, 22, 15), (15, 1, 11)]) (BTree.node 159 (BTree.leaf 158 66 45 [(20, 127, 14), (20, 205, 12), (20, 10, 14), (6, 1, 5)]) (BTree.leaf 159 27 21 [(20, 128, 14), (7, 1, 7)]))))) (BTree.node 164 (BTree.node 162 (BTree.node 161 (BTree.leaf 160 48 34 [(20, 130, 14), (20, 40, 13), (8, 1, 7)]) (BTree.leaf 161 141 91 [(20, 776, 13), (20, 214, 13), (20, 350, 12), (20, 566, 12), (20, 911, 12), (20, 244, 13), (20, 2, 15), (1, 1, 1)])) (BTree.node 163 (BTree.leaf 162 79 53 [(20, 4684, 12), (20, 209, 14), (20, 58, 13), (19, 1, 14)]) (BTree.leaf 163 79 53 [(20, 4711, 12), (20, 1258, 13), (20, 58, 14), (19, 1, 14)]))) (BTree.node 166 (BTree.node 165 (BTree.leaf 164 22 18 [(20, 4, 16), (2, 1, 2)]) (BTree.leaf 165 48 34 [(20, 4768, 12), (20, 40, 15), (8, 1, 7)])) (BTree.node 167 (BTree.leaf 166 48 34 [(20, 808, 13), (20, 40, 14), (8, 1, 7)]) (BTree.node 168 (BTree.leaf 167 40 29 [(20, 805, 13), (20, 1, 16)]) (BTree.leaf 168 110 72 [(20, 137, 14), (20, 1336, 11), (20, 2158, 12), (20, 577, 13), (20, 160, 13), (10, 1, 9)])))))) (BTree.node 178 (BTree.node 173 (BTree.node 171 (BTree.node 170 (BTree.leaf 169 61 42 [(20, 814, 13), (20, 37, 14), (20, 2, 14), (1, 1, 1)]) (BTree.leaf 170 154 99 [(20, 29482, 11), (20, 220, 15), (20, 364, 12), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)])) (BTree.node 172 (BTree.leaf 171 35 26 [(20, 23, 15), (15, 1, 11)]) (BTree.leaf 172 154 99 [(20, 830, 13), (20, 1333, 12), (20, 364, 13), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]))) (BTree.node 175 (BTree.node 174 (BTree.leaf 173 48 34 [(20, 833, 13), (20, 40, 14), (8, 1, 7)]) (BTree.leaf 174 35 26 [(20, 140, 14), (15, 1, 12)])) (BTree.node 176 (BTree.leaf 175 92 61 [(20, 30346, 11), (20, 1352, 14), (20, 2186, 12), (20, 17, 15), (12, 1, 9)]) (BTree.node 177 (BTree.leaf 176 79 53 [(20, 850, 13), (20, 1367, 12), (20, 61, 14), (19, 1, 14)]) (BTree.leaf 177 74 50 [(20, 854, 13), (20, 1376, 12), (20, 11, 15), (14, 1, 10)]))))) (BTree.node 183 (BTree.node 180 (BTree.node 179 (BTree.leaf 178 74 50 [(20, 30860, 11), (20, 1376, 14), (20, 11, 15), (14, 1, 10)]) (BTree.leaf 179 105 69 [(20, 31030, 11), (20, 49709, 12), (20, 13274, 13), (20, 592, 14), (20, 5, 15), (5, 1, 4)])) (BTree.node 181 (BTree.leaf 180 136 88 [(20, 145, 14), (20, 242, 12), (20, 395, 12), (20, 638, 12), (20, 6154, 11), (20, 46, 15), (16, 1, 12)]) (BTree.node 182 (BTree.leaf 181 74 50 [(20, 31372, 11), (20, 1397, 14), (20, 11, 15), (14, 1, 10)]) (BTree.leaf 182 74 50 [(20, 5264, 12), (20, 236, 14), (20, 11, 14), (14, 1, 10)])))) (BTree.node 185 (BTree.node 184 (BTree.leaf 183 30 23 [(20, 26, 15), (10, 1, 8)]) (BTree.leaf 184 92 61 [(20, 890, 13), (20, 1438, 12), (20, 2308, 12), (20, 106, 14), (12, 1, 10)])) (BTree.node 186 (BTree.leaf 185 180 115 [(20, 32074, 11), (20, 51394, 12), (20, 2287, 14), (20, 21991, 11), (20, 35228, 12), (20, 9406, 13), (20, 2512, 13), (20, 19, 15), (20, 1, 14)]) (BTree.node 187 (BTree.leaf 186 43 31 [(20, 896, 13), (20, 8, 15), (3, 1, 3)]) (BTree.leaf 187 74 50 [(20, 901, 13), (20, 1457, 12), (20, 11, 15), (14, 1, 10)]))))))) (BTree.node 207 (BTree.node 197 (BTree.node 192 (BTree.node 190 (BTree.node 189 (BTree.leaf 188 35 26 [(20, 151, 14), (15, 1, 12)]) (BTree.leaf 189 61 42 [(20, 910, 13), (20, 244, 13), (20, 2, 15), (1, 1, 1)])) (BTree.node 191 (BTree.leaf 190 56 39 [(20, 916, 13), (20, 7, 15), (16, 1, 11)]) (BTree.leaf 191 56 39 [(20, 922, 13), (20, 7, 15), (16, 1, 11)]))) (BTree.node 194 (BTree.node 193 (BTree.leaf 192 149 96 [(20, 5560, 12), (20, 248, 14), (20, 412, 12), (20, 668, 12), (20, 1079, 12), (20, 1732, 12), (20, 80, 14), (9, 1, 8)]) (BTree.leaf 193 56 39 [(20, 931, 13), (20, 7, 15), (16, 1, 11)])) (BTree.node 195 (BTree.leaf 194 105 69 [(20, 934, 13), (20, 251, 13), (20, 2429, 11), (20, 650, 13), (20, 5, 15), (5, 1, 4)]) (BTree.node 196 (BTree.leaf 195 149 96 [(20, 940, 13), (20, 253, 13), (20, 412, 12), (20, 668, 12), (20, 1079, 12), (20, 1732, 12), (20, 80, 14), (9, 1, 8)]) (BTree.leaf 196 30 23 [(20, 160, 14), (10, 1, 9)]))))) (BTree.node 202 (BTree.node 199 (BTree.node 198 (BTree.leaf 197 87 58 [(20, 5690, 12), (20, 254, 14), (20, 410, 12), (20, 20, 14), (7, 1, 6)]) (BTree.leaf 198 74 50 [(20, 958, 13), (20, 9232, 11), (20, 70, 15), (14, 1, 11)])) (BTree.node 200 (BTree.leaf 199 118 77 [(20, 161, 14), (20, 263, 12), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)]) (BTree.node 201 (BTree.leaf 200 56 39 [(20, 971, 13), (20, 44, 14), (16, 1, 12)]) (BTree.leaf 201 118 77 [(20, 970, 13), (20, 263, 13), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)])))) (BTree.node 204 (BTree.node 203 (BTree.leaf 202 118 77 [(20, 973, 13), (20, 263, 13), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)]) (BTree.leaf 203 131 85 [(20, 164, 14), (20, 274, 12), (20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)])) (BTree.node 205 (BTree.leaf 204 131 85 [(20, 166, 14), (20, 274, 12), (20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)]) (BTree.node 206 (BTree.leaf 205 206 131 [(20, 5921, 12), (20, 1583, 13), (20, 15227, 11), (20, 24394, 12), (20, 39094, 12), (20, 62626, 12), (20, 100330, 12), (20, 4465, 14), (20, 202, 14), (20, 10, 14), (6, 1, 5)]) (BTree.leaf 206 69 47 [(20, 5953, 12), (20, 268, 14), (20, 13, 14), (9, 1, 7)])))))) (BTree.node 216 (BTree.node 211 (BTree.node 209 (BTree.node 208 (BTree.leaf 207 69 47 [(20, 998, 13), (20, 269, 13), (20, 13, 14), (9, 1, 7)]) (BTree.leaf 208 175 112 [(20, 6014, 12), (20, 57820, 11), (20, 15442, 13), (20, 148444, 11), (20, 39634, 13), (20, 10583, 13), (20, 472, 14), (20, 22, 14), (15, 1, 11)])) (BTree.node 210 (BTree.leaf 209 87 58 [(20, 6038, 12), (20, 1618, 13), (20, 433, 13), (20, 20, 14), (7, 1, 6)]) (BTree.leaf 210 131 85 [(20, 1012, 13), (20, 274, 13), (20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)]))) (BTree.node 213 (BTree.node 212 (BTree.leaf 211 82 55 [(20, 6095, 12), (20, 1628, 13), (20, 74, 14), (20, 4, 14), (2, 1, 2)]) (BTree.leaf 212 30 23 [(20, 1024, 13), (10, 1, 10)])) (BTree.node 214 (BTree.leaf 213 113 74 [(20, 221434, 10), (20, 354706, 12), (20, 15784, 14), (20, 118, 15), (20, 34, 13), (13, 1, 10)]) (BTree.node 215 (BTree.leaf 214 51 36 [(20, 172, 14), (20, 52, 13), (11, 1, 9)]) (BTree.leaf 215 51 36 [(20, 173, 14), (20, 52, 13), (11, 1, 9)]))))) (BTree.node 221 (BTree.node 218 (BTree.node 217 (BTree.leaf 216 100 66 [(20, 175, 14), (20, 283, 12), (20, 2734, 11), (20, 122, 14), (20, 1, 15)]) (BTree.leaf 217 82 55 [(20, 6268, 12), (20, 10048, 12), (20, 76, 15), (20, 4, 14), (2, 1, 2)])) (BTree.node 219 (BTree.leaf 218 100 66 [(20, 1052, 13), (20, 283, 13), (20, 2734, 11), (20, 122, 14), (20, 1, 15)]) (BTree.node 220 (BTree.leaf 219 188 120 [(20, 1055, 13), (20, 10151, 11), (20, 97576, 11), (20, 26062, 13), (20, 250504, 11), (20, 66886, 13), (20, 17860, 13), (20, 134, 15), (20, 40, 13), (8, 1, 7)]) (BTree.leaf 220 100 66 [(20, 6358, 12), (20, 10192, 12), (20, 2734, 13), (20, 122, 14), (20, 1, 15)])))) (BTree.node 223 (BTree.node 222 (BTree.leaf 221 51 36 [(20, 1064, 13), (20, 52, 14), (11, 1, 9)]) (BTree.leaf 222 43 31 [(20, 1070, 13), (20, 8, 15), (3, 1, 3)])) (BTree.node 224 (BTree.leaf 223 25 20 [(20, 5, 16), (5, 1, 4)]) (BTree.node 225 (BTree.leaf 224 113 74 [(20, 182, 14), (20, 1780, 11), (20, 479, 13), (20, 4616, 11), (20, 35, 15), (13, 1, 10)]) (BTree.leaf 225 157 101 [(20, 6500, 12), (20, 290, 14), (20, 484, 12), (20, 790, 12), (20, 1276, 12), (20, 2051, 12), (20, 92, 14), (17, 1, 13)])))))))) (BTree.node 263 (BTree.node 244 (BTree.node 235 (BTree.node 230 (BTree.node 228 (BTree.node 227 (BTree.leaf 226 95 63 [(20, 6527, 12), (20, 10457, 12), (20, 2794, 13), (20, 22, 15), (15, 1, 11)]) (BTree.leaf 227 126 82 [(20, 6556, 12), (20, 10510, 12), (20, 16846, 12), (20, 4498, 13), (20, 202, 14), (20, 10, 14), (6, 1, 5)])) (BTree.node 229 (BTree.leaf 228 38 28 [(20, 184, 14), (18, 1, 14)]) (BTree.leaf 229 170 109 [(20, 39676, 11), (20, 63560, 12), (20, 16973, 13), (20, 4535, 13), (20, 7270, 12), (20, 11662, 12), (20, 520, 14), (20, 26, 14), (10, 1, 8)]))) (BTree.node 232 (BTree.node 231 (BTree.leaf 230 38 28 [(20, 1109, 13), (18, 1, 15)]) (BTree.leaf 231 64 44 [(20, 1114, 13), (20, 304, 13), (20, 16, 14), (4, 1, 4)])) (BTree.node 233 (BTree.leaf 232 33 25 [(20, 34, 15), (13, 1, 10)]) (BTree.node 234 (BTree.leaf 233 64 44 [(20, 6728, 12), (20, 50, 15), (20, 16, 13), (4, 1, 4)]) (BTree.leaf 234 56 39 [(20, 40552, 11), (20, 1808, 14), (16, 1, 14)]))))) (BTree.node 239 (BTree.node 237 (BTree.node 236 (BTree.leaf 235 56 39 [(20, 6790, 12), (20, 1816, 13), (16, 1, 14)]) (BTree.leaf 236 77 52 [(20, 1138, 13), (20, 1834, 12), (20, 14, 15), (17, 1, 12)])) (BTree.node 238 (BTree.leaf 237 170 109 [(20, 6844, 12), (20, 1829, 13), (20, 82, 14), (20, 137, 12), (20, 1336, 11), (20, 2158, 12), (20, 577, 13), (20, 160, 13), (10, 1, 9)]) (BTree.leaf 238 77 52 [(20, 1147, 13), (20, 307, 13), (20, 14, 14), (17, 1, 12)]))) (BTree.node 241 (BTree.node 240 (BTree.leaf 239 77 52 [(20, 1151, 13), (20, 11072, 11), (20, 14, 16), (17, 1, 12)]) (BTree.leaf 240 139 90 [(20, 193, 14), (20, 322, 12), (20, 526, 12), (20, 850, 12), (20, 1367, 12), (20, 61, 14), (19, 1, 14)])) (BTree.node 242 (BTree.leaf 241 51 36 [(20, 6964, 12), (20, 53, 15), (11, 1, 9)]) (BTree.node 243 (BTree.leaf 242 139 90 [(20, 1165, 13), (20, 322, 13), (20, 526, 12), (20, 850, 12), (20, 1367, 12), (20, 61, 14), (19, 1, 14)]) (BTree.leaf 243 214 136 [(20, 42100, 11), (20, 1874, 14), (20, 3007, 12), (20, 28910, 11), (20, 7721, 13), (20, 74222, 11), (20, 19817, 13), (20, 31750, 12), (20, 236, 15), (20, 11, 14), (14, 1, 10)])))))) (BTree.node 253 (BTree.node 248 (BTree.node 246 (BTree.node 245 (BTree.leaf 244 33 25 [(20, 34, 15), (13, 1, 10)]) (BTree.leaf 245 170 109 [(20, 42443, 11), (20, 11333, 13), (20, 506, 14), (20, 137, 13), (20, 1336, 11), (20, 2158, 12), (20, 577, 13), (20, 160, 13), (10, 1, 9)])) (BTree.node 247 (BTree.leaf 246 139 90 [(20, 7108, 12), (20, 322, 14), (20, 526, 12), (20, 850, 12), (20, 1367, 12), (20, 61, 14), (19, 1, 14)]) (BTree.leaf 247 139 90 [(20, 199, 14), (20, 323, 12), (20, 526, 12), (20, 850, 12), (20, 1367, 12), (20, 61, 14), (19, 1, 14)]))) (BTree.node 250 (BTree.node 249 (BTree.leaf 248 46 33 [(20, 202, 14), (20, 10, 14), (6, 1, 5)]) (BTree.leaf 249 46 33 [(20, 200, 14), (20, 10, 14), (6, 1, 5)])) (BTree.node 251 (BTree.leaf 250 38 28 [(20, 1205, 13), (18, 1, 15)]) (BTree.node 252 (BTree.leaf 251 90 60 [(20, 7249, 12), (20, 1937, 13), (20, 520, 13), (20, 26, 14), (10, 1, 8)]) (BTree.leaf 252 64 44 [(20, 7280, 12), (20, 325, 14), (20, 16, 14), (4, 1, 4)]))))) (BTree.node 258 (BTree.node 255 (BTree.node 254 (BTree.leaf 253 152 98 [(20, 7306, 12), (20, 328, 14), (20, 91, 13), (20, 890, 11), (20, 1438, 12), (20, 2308, 12), (20, 106, 14), (12, 1, 10)]) (BTree.leaf 254 152 98 [(20, 1223, 13), (20, 328, 13), (20, 91, 13), (20, 890, 11), (20, 1438, 12), (20, 2308, 12), (20, 106, 14), (12, 1, 10)])) (BTree.node 256 (BTree.leaf 255 59 41 [(20, 1228, 13), (20, 56, 14), (19, 1, 14)]) (BTree.node 257 (BTree.leaf 256 152 98 [(20, 1235, 13), (20, 1984, 12), (20, 91, 14), (20, 890, 11), (20, 1438, 12), (20, 2308, 12), (20, 106, 14), (12, 1, 10)]) (BTree.leaf 257 108 71 [(20, 1240, 13), (20, 334, 13), (20, 3238, 11), (20, 866, 13), (20, 40, 14), (8, 1, 7)])))) (BTree.node 260 (BTree.node 259 (BTree.leaf 258 134 87 [(20, 44698, 11), (20, 11938, 13), (20, 3190, 13), (20, 854, 13), (20, 1376, 12), (20, 11, 15), (14, 1, 10)]) (BTree.leaf 259 33 25 [(20, 208, 14), (13, 1, 11)])) (BTree.node 261 (BTree.leaf 260 59 41 [(20, 209, 14), (20, 58, 13), (19, 1, 14)]) (BTree.node 262 (BTree.leaf 261 59 41 [(20, 1256, 13), (20, 58, 14), (19, 1, 14)]) (BTree.leaf 262 121 79 [(20, 214, 14), (20, 350, 12), (20, 566, 12), (20, 911, 12), (20, 244, 13), (20, 2, 15), (1, 1, 1)]))))))) (BTree.node 282 (BTree.node 272 (BTree.node 267 (BTree.node 265 (BTree.node 264 (BTree.leaf 263 121 79 [(20, 214, 14), (20, 350, 12), (20, 566, 12), (20, 911, 12), (20, 244, 13), (20, 2, 15), (1, 1, 1)]) (BTree.leaf 264 77 52 [(20, 1276, 13), (20, 2051, 12), (20, 92, 14), (17, 1, 13)])) (BTree.node 266 (BTree.leaf 265 59 41 [(20, 7651, 12), (20, 58, 15), (19, 1, 14)]) (BTree.leaf 266 72 49 [(20, 1282, 13), (20, 344, 13), (20, 17, 14), (12, 1, 9)]))) (BTree.node 269 (BTree.node 268 (BTree.leaf 267 46 33 [(20, 1286, 13), (20, 10, 15), (6, 1, 5)]) (BTree.leaf 268 72 49 [(20, 1291, 13), (20, 346, 13), (20, 17, 14), (12, 1, 9)])) (BTree.node 270 (BTree.leaf 269 165 106 [(20, 46595, 11), (20, 2074, 14), (20, 94, 14), (20, 155, 12), (20, 251, 12), (20, 2429, 11), (20, 650, 13), (20, 5, 15), (5, 1, 4)]) (BTree.node 271 (BTree.leaf 270 46 33 [(20, 217, 14), (20, 10, 14), (6, 1, 5)]) (BTree.leaf 271 72 49 [(20, 7828, 12), (20, 2096, 13), (20, 17, 15), (12, 1, 9)]))))) (BTree.node 277 (BTree.node 274 (BTree.node 273 (BTree.leaf 272 134 87 [(20, 220, 14), (20, 364, 12), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]) (BTree.leaf 273 103 68 [(20, 7883, 12), (20, 12635, 12), (20, 3374, 13), (20, 152, 14), (20, 8, 14), (3, 1, 3)])) (BTree.node 275 (BTree.leaf 274 134 87 [(20, 220, 14), (20, 364, 12), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]) (BTree.node 276 (BTree.leaf 275 72 49 [(20, 7940, 12), (20, 59, 15), (20, 17, 13), (12, 1, 9)]) (BTree.leaf 276 72 49 [(20, 1330, 13), (20, 358, 13), (20, 17, 14), (12, 1, 9)])))) (BTree.node 279 (BTree.node 278 (BTree.leaf 277 72 49 [(20, 47978, 11), (20, 356, 15), (20, 17, 14), (12, 1, 9)]) (BTree.leaf 278 90 60 [(20, 1340, 13), (20, 2158, 12), (20, 577, 13), (20, 160, 13), (10, 1, 9)])) (BTree.node 280 (BTree.leaf 279 134 87 [(20, 1348, 13), (20, 364, 13), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]) (BTree.node 281 (BTree.leaf 280 41 30 [(20, 38, 15), (20, 2, 14), (1, 1, 1)]) (BTree.leaf 281 134 87 [(20, 8113, 12), (20, 364, 14), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)])))))) (BTree.node 291 (BTree.node 286 (BTree.node 284 (BTree.node 283 (BTree.leaf 282 41 30 [(20, 38, 15), (20, 2, 14), (1, 1, 1)]) (BTree.leaf 283 116 76 [(20, 8171, 12), (20, 78550, 11), (20, 20972, 13), (20, 5602, 13), (20, 7, 16), (16, 1, 11)])) (BTree.node 285 (BTree.leaf 284 134 87 [(20, 8201, 12), (20, 365, 14), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]) (BTree.leaf 285 147 95 [(20, 1372, 13), (20, 62, 14), (20, 103, 12), (20, 167, 12), (20, 1619, 11), (20, 433, 13), (20, 20, 14), (7, 1, 6)]))) (BTree.node 288 (BTree.node 287 (BTree.leaf 286 147 95 [(20, 8261, 12), (20, 62, 15), (20, 103, 12), (20, 167, 12), (20, 1619, 11), (20, 433, 13), (20, 20, 14), (7, 1, 6)]) (BTree.leaf 287 54 38 [(20, 1384, 13), (20, 11, 15), (14, 1, 10)])) (BTree.node 289 (BTree.leaf 288 103 68 [(20, 233, 14), (20, 377, 12), (20, 3644, 11), (20, 976, 13), (20, 8, 15), (3, 1, 3)]) (BTree.node 290 (BTree.leaf 289 103 68 [(20, 233, 14), (20, 377, 12), (20, 3644, 11), (20, 976, 13), (20, 8, 15), (3, 1, 3)]) (BTree.leaf 290 85 57 [(20, 8374, 12), (20, 80512, 11), (20, 101, 16), (20, 5, 14), (5, 1, 4)]))))) (BTree.node 296 (BTree.node 293 (BTree.node 292 (BTree.leaf 291 54 38 [(20, 8404, 12), (20, 11, 16), (14, 1, 10)]) (BTree.leaf 292 54 38 [(20, 236, 14), (20, 11, 14), (14, 1, 10)])) (BTree.node 294 (BTree.leaf 293 77 52 [(20, 50746, 11), (20, 13552, 13), (20, 604, 14), (17, 1, 14)]) (BTree.node 295 (BTree.leaf 294 98 65 [(20, 1417, 13), (20, 379, 13), (20, 611, 12), (20, 28, 14), (18, 1, 13)]) (BTree.leaf 295 54 38 [(20, 1421, 13), (20, 11, 15), (14, 1, 10)])))) (BTree.node 298 (BTree.node 297 (BTree.leaf 296 116 76 [(20, 242, 14), (20, 395, 12), (20, 638, 12), (20, 6154, 11), (20, 46, 15), (16, 1, 12)]) (BTree.leaf 297 191 122 [(20, 51442, 11), (20, 82408, 12), (20, 3670, 14), (20, 164, 14), (20, 274, 12), (20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)])) (BTree.node 299 (BTree.leaf 298 72 49 [(20, 239, 14), (20, 2308, 11), (20, 106, 14), (12, 1, 10)]) (BTree.node 300 (BTree.leaf 299 147 95 [(20, 8638, 12), (20, 13841, 12), (20, 103, 15), (20, 167, 12), (20, 1619, 11), (20, 433, 13), (20, 20, 14), (7, 1, 6)]) (BTree.leaf 300 160 103 [(20, 8666, 12), (20, 2320, 13), (20, 107, 14), (20, 175, 12), (20, 283, 12), (20, 2734, 11), (20, 122, 14), (20, 1, 15)]))))))))

private lemma tree_ok : tree.check 151 301 = true := by decide

theorem OMA.solution : OMA.R_oeis_a304174_R1_H1_R1_H1_R1.H2 := by
  intro row tail hlo hhi htail hstep
  obtain ⟨t, h, segs, hchk⟩ := BTree.check_spec tree 151 301 row tree_ok ⟨by omega, by omega⟩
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
