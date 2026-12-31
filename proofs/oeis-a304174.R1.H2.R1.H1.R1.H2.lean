import OMAReductions.R_oeis_a304174_R1_H2_R1_H1_R1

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
  verifyChain (9 * row + 7) segs t h &&
    Nat.ble (2 ^ (h + 2) * (3 ^ 32 * 993))
      (2 ^ 61 * (3 ^ (t - h + 1) * (12 * row + 9)))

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
  BTree.node 226 (BTree.node 188 (BTree.node 169 (BTree.node 160 (BTree.node 155 (BTree.node 153 (BTree.node 152 (BTree.leaf 151 39 28 [(20, 61, 14), (19, 1, 14)]) (BTree.leaf 152 39 28 [(20, 368, 13), (19, 1, 15)])) (BTree.node 154 (BTree.leaf 153 34 25 [(20, 11, 15), (14, 1, 10)]) (BTree.leaf 154 34 25 [(20, 11, 15), (14, 1, 10)]))) (BTree.node 157 (BTree.node 156 (BTree.leaf 155 83 55 [(20, 377, 13), (20, 3644, 11), (20, 976, 13), (20, 8, 15), (3, 1, 3)]) (BTree.leaf 156 34 25 [(20, 11, 15), (14, 1, 10)])) (BTree.node 158 (BTree.leaf 157 34 25 [(20, 11, 15), (14, 1, 10)]) (BTree.node 159 (BTree.leaf 158 34 25 [(20, 11, 15), (14, 1, 10)]) (BTree.leaf 159 52 36 [(20, 2308, 12), (20, 106, 14), (12, 1, 10)]))))) (BTree.node 164 (BTree.node 162 (BTree.node 161 (BTree.leaf 160 52 36 [(20, 2321, 12), (20, 106, 14), (12, 1, 10)]) (BTree.leaf 161 96 63 [(20, 395, 13), (20, 638, 12), (20, 6154, 11), (20, 46, 15), (16, 1, 12)])) (BTree.node 163 (BTree.leaf 162 34 25 [(20, 11, 15), (14, 1, 10)]) (BTree.leaf 163 140 90 [(20, 2369, 12), (20, 107, 14), (20, 175, 12), (20, 283, 12), (20, 2734, 11), (20, 122, 14), (20, 1, 15)]))) (BTree.node 166 (BTree.node 165 (BTree.leaf 164 140 90 [(20, 398, 13), (20, 646, 12), (20, 175, 13), (20, 283, 12), (20, 2734, 11), (20, 122, 14), (20, 1, 15)]) (BTree.leaf 165 21 17 [(20, 2, 16), (1, 1, 1)])) (BTree.node 167 (BTree.leaf 166 47 33 [(20, 404, 13), (20, 20, 14), (7, 1, 6)]) (BTree.node 168 (BTree.leaf 167 65 44 [(20, 2429, 12), (20, 650, 13), (20, 5, 15), (5, 1, 4)]) (BTree.leaf 168 153 98 [(20, 2435, 12), (20, 109, 14), (20, 182, 12), (20, 1780, 11), (20, 479, 13), (20, 4616, 11), (20, 35, 15), (13, 1, 10)])))))) (BTree.node 178 (BTree.node 173 (BTree.node 171 (BTree.node 170 (BTree.leaf 169 47 33 [(20, 410, 13), (20, 20, 14), (7, 1, 6)]) (BTree.leaf 170 153 98 [(20, 2470, 12), (20, 661, 13), (20, 182, 13), (20, 1780, 11), (20, 479, 13), (20, 4616, 11), (20, 35, 15), (13, 1, 10)])) (BTree.node 172 (BTree.leaf 171 122 79 [(20, 71, 14), (20, 700, 11), (20, 1132, 12), (20, 1822, 12), (20, 488, 13), (20, 4, 15), (2, 1, 2)]) (BTree.leaf 172 34 25 [(20, 416, 13), (14, 1, 12)]))) (BTree.node 175 (BTree.node 174 (BTree.leaf 173 122 79 [(20, 71, 14), (20, 700, 11), (20, 1132, 12), (20, 1822, 12), (20, 488, 13), (20, 4, 15), (2, 1, 2)]) (BTree.leaf 174 60 41 [(20, 422, 13), (20, 19, 14), (20, 1, 14)])) (BTree.node 176 (BTree.leaf 175 78 52 [(20, 425, 13), (20, 4102, 11), (20, 184, 14), (18, 1, 14)]) (BTree.node 177 (BTree.leaf 176 104 68 [(20, 15308, 11), (20, 4090, 13), (20, 39364, 11), (20, 49, 16), (20, 16, 13), (4, 1, 4)]) (BTree.leaf 177 29 22 [(20, 13, 15), (9, 1, 7)]))))) (BTree.node 183 (BTree.node 180 (BTree.node 179 (BTree.leaf 178 73 49 [(20, 2582, 12), (20, 692, 13), (20, 34, 14), (13, 1, 10)]) (BTree.leaf 179 47 33 [(20, 433, 13), (20, 20, 14), (7, 1, 6)])) (BTree.node 181 (BTree.leaf 180 73 49 [(20, 2609, 12), (20, 4192, 12), (20, 34, 15), (13, 1, 10)]) (BTree.node 182 (BTree.leaf 181 42 30 [(20, 74, 14), (20, 4, 14), (2, 1, 2)]) (BTree.leaf 182 135 87 [(20, 2644, 12), (20, 121, 14), (20, 1186, 11), (20, 319, 13), (20, 3077, 11), (20, 23, 15), (15, 1, 11)])))) (BTree.node 185 (BTree.node 184 (BTree.leaf 183 42 30 [(20, 74, 14), (20, 4, 14), (2, 1, 2)]) (BTree.leaf 184 73 49 [(20, 95956, 10), (20, 712, 15), (20, 34, 14), (13, 1, 10)])) (BTree.node 186 (BTree.leaf 185 42 30 [(20, 76, 14), (20, 4, 14), (2, 1, 2)]) (BTree.node 187 (BTree.leaf 186 42 30 [(20, 76, 14), (20, 4, 14), (2, 1, 2)]) (BTree.leaf 187 42 30 [(20, 76, 14), (20, 4, 14), (2, 1, 2)]))))))) (BTree.node 207 (BTree.node 197 (BTree.node 192 (BTree.node 190 (BTree.node 189 (BTree.leaf 188 60 41 [(20, 2734, 12), (20, 122, 14), (20, 1, 15)]) (BTree.leaf 189 55 38 [(20, 2752, 12), (20, 22, 15), (15, 1, 11)])) (BTree.node 191 (BTree.leaf 190 104 68 [(20, 466, 13), (20, 754, 12), (20, 7288, 11), (20, 325, 14), (20, 16, 14), (4, 1, 4)]) (BTree.leaf 191 42 30 [(20, 77, 14), (20, 4, 14), (2, 1, 2)]))) (BTree.node 194 (BTree.node 193 (BTree.leaf 192 104 68 [(20, 466, 13), (20, 754, 12), (20, 7288, 11), (20, 325, 14), (20, 16, 14), (4, 1, 4)]) (BTree.leaf 193 117 76 [(20, 484, 13), (20, 790, 12), (20, 1276, 12), (20, 2051, 12), (20, 92, 14), (17, 1, 13)])) (BTree.node 195 (BTree.leaf 194 55 38 [(20, 472, 13), (20, 22, 14), (15, 1, 11)]) (BTree.node 196 (BTree.leaf 195 117 76 [(20, 484, 13), (20, 790, 12), (20, 1276, 12), (20, 2051, 12), (20, 92, 14), (17, 1, 13)]) (BTree.leaf 196 55 38 [(20, 2842, 12), (20, 22, 15), (15, 1, 11)]))))) (BTree.node 202 (BTree.node 199 (BTree.node 198 (BTree.leaf 197 73 49 [(20, 479, 13), (20, 4616, 11), (20, 35, 15), (13, 1, 10)]) (BTree.leaf 198 99 65 [(20, 17224, 11), (20, 767, 14), (20, 7381, 11), (20, 56, 15), (19, 1, 14)])) (BTree.node 200 (BTree.leaf 199 117 76 [(20, 485, 13), (20, 790, 12), (20, 1276, 12), (20, 2051, 12), (20, 92, 14), (17, 1, 13)]) (BTree.node 201 (BTree.leaf 200 117 76 [(20, 485, 13), (20, 790, 12), (20, 1276, 12), (20, 2051, 12), (20, 92, 14), (17, 1, 13)]) (BTree.leaf 201 16 14 [(16, 1, 14)])))) (BTree.node 204 (BTree.node 203 (BTree.leaf 202 42 30 [(20, 490, 13), (20, 4, 15), (2, 1, 2)]) (BTree.leaf 203 37 27 [(20, 14, 15), (17, 1, 12)])) (BTree.node 205 (BTree.leaf 204 130 84 [(20, 83, 14), (20, 137, 12), (20, 1336, 11), (20, 2158, 12), (20, 577, 13), (20, 160, 13), (10, 1, 9)]) (BTree.node 206 (BTree.leaf 205 130 84 [(20, 496, 13), (20, 137, 13), (20, 1336, 11), (20, 2158, 12), (20, 577, 13), (20, 160, 13), (10, 1, 9)]) (BTree.leaf 206 37 27 [(20, 14, 15), (17, 1, 12)])))))) (BTree.node 216 (BTree.node 211 (BTree.node 209 (BTree.node 208 (BTree.leaf 207 130 84 [(20, 500, 13), (20, 137, 13), (20, 1336, 11), (20, 2158, 12), (20, 577, 13), (20, 160, 13), (10, 1, 9)]) (BTree.leaf 208 86 57 [(20, 503, 13), (20, 4858, 11), (20, 1300, 13), (20, 10, 15), (6, 1, 5)])) (BTree.node 210 (BTree.leaf 209 37 27 [(20, 88, 14), (17, 1, 13)]) (BTree.leaf 210 68 46 [(20, 508, 13), (20, 820, 12), (20, 40, 14), (8, 1, 7)]))) (BTree.node 213 (BTree.node 212 (BTree.leaf 211 29 22 [(20, 512, 13), (9, 1, 9)]) (BTree.leaf 212 174 111 [(20, 3071, 12), (20, 177146, 10), (20, 283763, 12), (20, 75757, 13), (20, 3371, 14), (20, 901, 13), (20, 1457, 12), (20, 11, 15), (14, 1, 10)])) (BTree.node 214 (BTree.leaf 213 50 35 [(20, 86, 14), (20, 26, 13), (10, 1, 8)]) (BTree.node 215 (BTree.leaf 214 24 19 [(20, 16, 15), (4, 1, 4)]) (BTree.leaf 215 37 27 [(20, 88, 14), (17, 1, 13)]))))) (BTree.node 221 (BTree.node 218 (BTree.node 217 (BTree.leaf 216 174 111 [(20, 3127, 12), (20, 5012, 12), (20, 1348, 13), (20, 364, 13), (20, 593, 12), (20, 958, 12), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]) (BTree.leaf 217 24 19 [(20, 16, 15), (4, 1, 4)])) (BTree.node 219 (BTree.leaf 218 24 19 [(20, 16, 15), (4, 1, 4)]) (BTree.node 220 (BTree.leaf 219 50 35 [(20, 89, 14), (20, 26, 13), (10, 1, 8)]) (BTree.leaf 220 94 62 [(20, 3190, 12), (20, 854, 13), (20, 1376, 12), (20, 11, 15), (14, 1, 10)])))) (BTree.node 223 (BTree.node 222 (BTree.leaf 221 50 35 [(20, 538, 13), (20, 26, 14), (10, 1, 8)]) (BTree.leaf 222 112 73 [(20, 91, 14), (20, 890, 11), (20, 1438, 12), (20, 2308, 12), (20, 106, 14), (12, 1, 10)])) (BTree.node 224 (BTree.leaf 223 94 62 [(20, 3230, 12), (20, 5182, 12), (20, 1384, 13), (20, 11, 15), (14, 1, 10)]) (BTree.node 225 (BTree.leaf 224 156 100 [(20, 3244, 12), (20, 145, 14), (20, 242, 12), (20, 395, 12), (20, 638, 12), (20, 6154, 11), (20, 46, 15), (16, 1, 12)]) (BTree.leaf 225 50 35 [(20, 3280, 12), (20, 26, 15), (10, 1, 8)])))))))) (BTree.node 263 (BTree.node 244 (BTree.node 235 (BTree.node 230 (BTree.node 228 (BTree.node 227 (BTree.leaf 226 63 43 [(20, 3274, 12), (20, 148, 14), (20, 8, 14), (3, 1, 3)]) (BTree.leaf 227 37 27 [(20, 92, 14), (17, 1, 13)])) (BTree.node 229 (BTree.leaf 228 37 27 [(20, 92, 14), (17, 1, 13)]) (BTree.leaf 229 125 81 [(20, 94, 14), (20, 155, 12), (20, 251, 12), (20, 2429, 11), (20, 650, 13), (20, 5, 15), (5, 1, 4)]))) (BTree.node 232 (BTree.node 231 (BTree.leaf 230 63 43 [(20, 557, 13), (20, 152, 13), (20, 8, 14), (3, 1, 3)]) (BTree.leaf 231 125 81 [(20, 94, 14), (20, 155, 12), (20, 251, 12), (20, 2429, 11), (20, 650, 13), (20, 5, 15), (5, 1, 4)])) (BTree.node 233 (BTree.leaf 232 107 70 [(20, 3358, 12), (20, 5386, 12), (20, 1444, 13), (20, 65, 14), (20, 20, 13), (7, 1, 6)]) (BTree.node 234 (BTree.leaf 233 81 54 [(20, 566, 13), (20, 911, 12), (20, 244, 13), (20, 2, 15), (1, 1, 1)]) (BTree.leaf 234 81 54 [(20, 3400, 12), (20, 911, 13), (20, 244, 13), (20, 2, 15), (1, 1, 1)]))))) (BTree.node 239 (BTree.node 237 (BTree.node 236 (BTree.leaf 235 125 81 [(20, 95, 14), (20, 155, 12), (20, 251, 12), (20, 2429, 11), (20, 650, 13), (20, 5, 15), (5, 1, 4)]) (BTree.leaf 236 76 51 [(20, 3418, 12), (20, 917, 13), (20, 7, 15), (16, 1, 11)])) (BTree.node 238 (BTree.leaf 237 24 19 [(20, 16, 15), (4, 1, 4)]) (BTree.leaf 238 24 19 [(20, 16, 15), (4, 1, 4)]))) (BTree.node 241 (BTree.node 240 (BTree.leaf 239 50 35 [(20, 577, 13), (20, 160, 13), (10, 1, 9)]) (BTree.leaf 240 138 89 [(20, 580, 13), (20, 161, 13), (20, 263, 12), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)])) (BTree.node 242 (BTree.leaf 241 19 16 [(19, 1, 16)]) (BTree.node 243 (BTree.leaf 242 107 70 [(20, 3503, 12), (20, 5615, 12), (20, 8996, 12), (20, 67, 15), (20, 20, 13), (7, 1, 6)]) (BTree.leaf 243 138 89 [(20, 587, 13), (20, 161, 13), (20, 263, 12), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)])))))) (BTree.node 253 (BTree.node 248 (BTree.node 246 (BTree.node 245 (BTree.leaf 244 50 35 [(20, 3532, 12), (20, 160, 14), (10, 1, 9)]) (BTree.leaf 245 138 89 [(20, 3554, 12), (20, 161, 14), (20, 263, 12), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)])) (BTree.node 247 (BTree.leaf 246 32 24 [(20, 17, 15), (12, 1, 9)]) (BTree.leaf 247 94 62 [(20, 3577, 12), (20, 956, 13), (20, 9232, 11), (20, 70, 15), (14, 1, 11)]))) (BTree.node 250 (BTree.node 249 (BTree.leaf 248 138 89 [(20, 598, 13), (20, 970, 12), (20, 263, 13), (20, 425, 12), (20, 4102, 11), (20, 184, 14), (18, 1, 14)]) (BTree.leaf 249 45 32 [(20, 101, 14), (20, 5, 14), (5, 1, 4)])) (BTree.node 251 (BTree.leaf 250 37 27 [(20, 604, 13), (17, 1, 14)]) (BTree.node 252 (BTree.leaf 251 63 43 [(20, 3644, 12), (20, 976, 13), (20, 8, 15), (3, 1, 3)]) (BTree.leaf 252 19 16 [(19, 1, 16)]))))) (BTree.node 258 (BTree.node 255 (BTree.node 254 (BTree.leaf 253 32 24 [(20, 17, 15), (12, 1, 9)]) (BTree.leaf 254 107 70 [(20, 103, 14), (20, 167, 12), (20, 1619, 11), (20, 433, 13), (20, 20, 14), (7, 1, 6)])) (BTree.node 256 (BTree.leaf 255 58 40 [(20, 22144, 11), (20, 28, 16), (18, 1, 13)]) (BTree.node 257 (BTree.leaf 256 151 97 [(20, 3706, 12), (20, 992, 13), (20, 274, 13), (20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)]) (BTree.leaf 257 120 78 [(20, 107, 14), (20, 175, 12), (20, 283, 12), (20, 2734, 11), (20, 122, 14), (20, 1, 15)])))) (BTree.node 260 (BTree.node 259 (BTree.leaf 258 151 97 [(20, 623, 13), (20, 1000, 12), (20, 274, 13), (20, 445, 12), (20, 719, 12), (20, 1154, 12), (20, 53, 14), (11, 1, 9)]) (BTree.leaf 259 58 40 [(20, 628, 13), (20, 29, 14), (18, 1, 13)])) (BTree.node 261 (BTree.leaf 260 107 70 [(20, 3766, 12), (20, 6038, 12), (20, 1618, 13), (20, 433, 13), (20, 20, 14), (7, 1, 6)]) (BTree.node 262 (BTree.leaf 261 120 78 [(20, 107, 14), (20, 175, 12), (20, 283, 12), (20, 2734, 11), (20, 122, 14), (20, 1, 15)]) (BTree.leaf 262 58 40 [(20, 634, 13), (20, 29, 14), (18, 1, 13)]))))))) (BTree.node 282 (BTree.node 272 (BTree.node 267 (BTree.node 265 (BTree.node 264 (BTree.leaf 263 76 51 [(20, 638, 13), (20, 6154, 11), (20, 46, 15), (16, 1, 12)]) (BTree.leaf 264 50 35 [(20, 3820, 12), (20, 1024, 13), (10, 1, 10)])) (BTree.node 266 (BTree.leaf 265 120 78 [(20, 646, 13), (20, 175, 13), (20, 283, 12), (20, 2734, 11), (20, 122, 14), (20, 1, 15)]) (BTree.leaf 266 164 105 [(20, 3851, 12), (20, 1030, 13), (20, 47, 14), (20, 466, 11), (20, 754, 12), (20, 7288, 11), (20, 325, 14), (20, 16, 14), (4, 1, 4)]))) (BTree.node 269 (BTree.node 268 (BTree.leaf 267 19 16 [(19, 1, 16)]) (BTree.leaf 268 58 40 [(20, 3886, 12), (20, 29, 15), (18, 1, 13)])) (BTree.node 270 (BTree.leaf 269 45 32 [(20, 650, 13), (20, 5, 15), (5, 1, 4)]) (BTree.node 271 (BTree.leaf 270 133 86 [(20, 109, 14), (20, 182, 12), (20, 1780, 11), (20, 479, 13), (20, 4616, 11), (20, 35, 15), (13, 1, 10)]) (BTree.leaf 271 133 86 [(20, 109, 14), (20, 182, 12), (20, 1780, 11), (20, 479, 13), (20, 4616, 11), (20, 35, 15), (13, 1, 10)]))))) (BTree.node 277 (BTree.node 274 (BTree.node 273 (BTree.leaf 272 133 86 [(20, 110, 14), (20, 182, 12), (20, 1780, 11), (20, 479, 13), (20, 4616, 11), (20, 35, 15), (13, 1, 10)]) (BTree.leaf 273 27 21 [(20, 20, 15), (7, 1, 6)])) (BTree.node 275 (BTree.leaf 274 120 78 [(20, 3964, 12), (20, 6358, 12), (20, 10192, 12), (20, 2734, 13), (20, 122, 14), (20, 1, 15)]) (BTree.node 276 (BTree.leaf 275 40 29 [(20, 112, 14), (20, 1, 15)]) (BTree.leaf 276 102 67 [(20, 3995, 12), (20, 1067, 13), (20, 287, 13), (20, 77, 13), (20, 4, 14), (2, 1, 2)])))) (BTree.node 279 (BTree.node 278 (BTree.leaf 277 27 21 [(20, 20, 15), (7, 1, 6)]) (BTree.leaf 278 133 86 [(20, 674, 13), (20, 182, 13), (20, 1780, 11), (20, 479, 13), (20, 4616, 11), (20, 35, 15), (13, 1, 10)])) (BTree.node 280 (BTree.leaf 279 84 56 [(20, 4040, 12), (20, 1084, 13), (20, 49, 14), (20, 16, 13), (4, 1, 4)]) (BTree.node 281 (BTree.leaf 280 177 113 [(20, 24299, 11), (20, 6488, 13), (20, 290, 14), (20, 484, 12), (20, 790, 12), (20, 1276, 12), (20, 2051, 12), (20, 92, 14), (17, 1, 13)]) (BTree.leaf 281 40 29 [(20, 19, 15), (20, 1, 14)])))))) (BTree.node 291 (BTree.node 286 (BTree.node 284 (BTree.node 283 (BTree.leaf 282 40 29 [(20, 19, 15), (20, 1, 14)]) (BTree.leaf 283 58 40 [(20, 4102, 12), (20, 184, 14), (18, 1, 14)])) (BTree.node 285 (BTree.leaf 284 53 37 [(20, 688, 13), (20, 34, 14), (13, 1, 10)]) (BTree.leaf 285 27 21 [(20, 20, 15), (7, 1, 6)]))) (BTree.node 288 (BTree.node 287 (BTree.leaf 286 102 67 [(20, 700, 13), (20, 1132, 12), (20, 1822, 12), (20, 488, 13), (20, 4, 15), (2, 1, 2)]) (BTree.leaf 287 40 29 [(20, 116, 14), (20, 1, 15)])) (BTree.node 289 (BTree.leaf 288 146 94 [(20, 695, 13), (20, 31, 14), (20, 310, 11), (20, 502, 12), (20, 4858, 11), (20, 1300, 13), (20, 10, 15), (6, 1, 5)]) (BTree.node 290 (BTree.leaf 289 27 21 [(20, 20, 15), (7, 1, 6)]) (BTree.leaf 290 84 56 [(20, 4198, 12), (20, 1124, 13), (20, 304, 13), (20, 16, 14), (4, 1, 4)]))))) (BTree.node 296 (BTree.node 293 (BTree.node 292 (BTree.leaf 291 27 21 [(20, 20, 15), (7, 1, 6)]) (BTree.leaf 292 53 37 [(20, 118, 14), (20, 34, 13), (13, 1, 10)])) (BTree.node 294 (BTree.leaf 293 115 75 [(20, 121, 14), (20, 1186, 11), (20, 319, 13), (20, 3077, 11), (20, 23, 15), (15, 1, 11)]) (BTree.node 295 (BTree.leaf 294 27 21 [(20, 20, 15), (7, 1, 6)]) (BTree.leaf 295 53 37 [(20, 119, 14), (20, 34, 13), (13, 1, 10)])))) (BTree.node 298 (BTree.node 297 (BTree.leaf 296 45 32 [(20, 25684, 11), (20, 32, 16), (5, 1, 5)]) (BTree.leaf 297 71 48 [(20, 719, 13), (20, 1154, 12), (20, 53, 14), (11, 1, 9)])) (BTree.node 299 (BTree.leaf 298 71 48 [(20, 4313, 12), (20, 1154, 13), (20, 53, 14), (11, 1, 9)]) (BTree.node 300 (BTree.leaf 299 115 75 [(20, 728, 13), (20, 1186, 12), (20, 319, 13), (20, 3077, 11), (20, 23, 15), (15, 1, 11)]) (BTree.leaf 300 40 29 [(20, 724, 13), (20, 1, 16)]))))))))

private lemma tree_ok : tree.check 151 301 = true := by decide

theorem OMA.solution : OMA.R_oeis_a304174_R1_H2_R1_H1_R1.H2 := by
  intro row tail hlo hhi htail hstep
  obtain ⟨t, h, segs, hchk⟩ := BTree.check_spec tree 151 301 row tree_ok ⟨by omega, by omega⟩
  simp only [checkRow, Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨hend, hne, hh⟩ := verifyChain_spec segs (9 * row + 7) t h hchk.1
  have ht : tail = t := first_hit_eq htail hstep hend hne
  subst ht
  rw [← hh, div_le_div_iff₀ (by positivity) (by positivity)]
  have hq : ((2 ^ (h + 2) * (3 ^ 32 * 993) : ℕ) : ℚ) ≤
      ((2 ^ 61 * (3 ^ (tail - h + 1) * (12 * row + 9)) : ℕ) : ℚ) := by
    exact_mod_cast hchk.2
  push_cast at hq
  linarith
