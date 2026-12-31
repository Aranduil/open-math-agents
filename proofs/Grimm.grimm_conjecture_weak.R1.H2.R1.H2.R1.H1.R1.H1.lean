import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H1_R1

-- Credit: @s618392
-- The first primes are pinned down through `Nat.count`: count Prime p_(j+1) = count Prime p_j + 1,
-- with the window [p_j, p_(j+1)) checked by the kernel, and `Nat.nth_count` turns this into
-- nth Prime j = p_j. Each case is then a concrete inequality.

namespace OMA.GrimmGapH1

theorem c0 : Nat.count Nat.Prime 2 = 0 := by decide +kernel

theorem c1 : Nat.count Nat.Prime 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.count_add, c0]
  have : Nat.count (fun k => Nat.Prime (2 + k)) 1 = 1 := by decide +kernel
  rw [this]

theorem c2 : Nat.count Nat.Prime 5 = 2 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, Nat.count_add, c1]
  have : Nat.count (fun k => Nat.Prime (3 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c3 : Nat.count Nat.Prime 7 = 3 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, Nat.count_add, c2]
  have : Nat.count (fun k => Nat.Prime (5 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c4 : Nat.count Nat.Prime 11 = 4 := by
  rw [show (11 : ℕ) = 7 + 4 from rfl, Nat.count_add, c3]
  have : Nat.count (fun k => Nat.Prime (7 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c5 : Nat.count Nat.Prime 13 = 5 := by
  rw [show (13 : ℕ) = 11 + 2 from rfl, Nat.count_add, c4]
  have : Nat.count (fun k => Nat.Prime (11 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c6 : Nat.count Nat.Prime 17 = 6 := by
  rw [show (17 : ℕ) = 13 + 4 from rfl, Nat.count_add, c5]
  have : Nat.count (fun k => Nat.Prime (13 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c7 : Nat.count Nat.Prime 19 = 7 := by
  rw [show (19 : ℕ) = 17 + 2 from rfl, Nat.count_add, c6]
  have : Nat.count (fun k => Nat.Prime (17 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c8 : Nat.count Nat.Prime 23 = 8 := by
  rw [show (23 : ℕ) = 19 + 4 from rfl, Nat.count_add, c7]
  have : Nat.count (fun k => Nat.Prime (19 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c9 : Nat.count Nat.Prime 29 = 9 := by
  rw [show (29 : ℕ) = 23 + 6 from rfl, Nat.count_add, c8]
  have : Nat.count (fun k => Nat.Prime (23 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c10 : Nat.count Nat.Prime 31 = 10 := by
  rw [show (31 : ℕ) = 29 + 2 from rfl, Nat.count_add, c9]
  have : Nat.count (fun k => Nat.Prime (29 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c11 : Nat.count Nat.Prime 37 = 11 := by
  rw [show (37 : ℕ) = 31 + 6 from rfl, Nat.count_add, c10]
  have : Nat.count (fun k => Nat.Prime (31 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c12 : Nat.count Nat.Prime 41 = 12 := by
  rw [show (41 : ℕ) = 37 + 4 from rfl, Nat.count_add, c11]
  have : Nat.count (fun k => Nat.Prime (37 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c13 : Nat.count Nat.Prime 43 = 13 := by
  rw [show (43 : ℕ) = 41 + 2 from rfl, Nat.count_add, c12]
  have : Nat.count (fun k => Nat.Prime (41 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c14 : Nat.count Nat.Prime 47 = 14 := by
  rw [show (47 : ℕ) = 43 + 4 from rfl, Nat.count_add, c13]
  have : Nat.count (fun k => Nat.Prime (43 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c15 : Nat.count Nat.Prime 53 = 15 := by
  rw [show (53 : ℕ) = 47 + 6 from rfl, Nat.count_add, c14]
  have : Nat.count (fun k => Nat.Prime (47 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c16 : Nat.count Nat.Prime 59 = 16 := by
  rw [show (59 : ℕ) = 53 + 6 from rfl, Nat.count_add, c15]
  have : Nat.count (fun k => Nat.Prime (53 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c17 : Nat.count Nat.Prime 61 = 17 := by
  rw [show (61 : ℕ) = 59 + 2 from rfl, Nat.count_add, c16]
  have : Nat.count (fun k => Nat.Prime (59 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c18 : Nat.count Nat.Prime 67 = 18 := by
  rw [show (67 : ℕ) = 61 + 6 from rfl, Nat.count_add, c17]
  have : Nat.count (fun k => Nat.Prime (61 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c19 : Nat.count Nat.Prime 71 = 19 := by
  rw [show (71 : ℕ) = 67 + 4 from rfl, Nat.count_add, c18]
  have : Nat.count (fun k => Nat.Prime (67 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c20 : Nat.count Nat.Prime 73 = 20 := by
  rw [show (73 : ℕ) = 71 + 2 from rfl, Nat.count_add, c19]
  have : Nat.count (fun k => Nat.Prime (71 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c21 : Nat.count Nat.Prime 79 = 21 := by
  rw [show (79 : ℕ) = 73 + 6 from rfl, Nat.count_add, c20]
  have : Nat.count (fun k => Nat.Prime (73 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c22 : Nat.count Nat.Prime 83 = 22 := by
  rw [show (83 : ℕ) = 79 + 4 from rfl, Nat.count_add, c21]
  have : Nat.count (fun k => Nat.Prime (79 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c23 : Nat.count Nat.Prime 89 = 23 := by
  rw [show (89 : ℕ) = 83 + 6 from rfl, Nat.count_add, c22]
  have : Nat.count (fun k => Nat.Prime (83 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c24 : Nat.count Nat.Prime 97 = 24 := by
  rw [show (97 : ℕ) = 89 + 8 from rfl, Nat.count_add, c23]
  have : Nat.count (fun k => Nat.Prime (89 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c25 : Nat.count Nat.Prime 101 = 25 := by
  rw [show (101 : ℕ) = 97 + 4 from rfl, Nat.count_add, c24]
  have : Nat.count (fun k => Nat.Prime (97 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c26 : Nat.count Nat.Prime 103 = 26 := by
  rw [show (103 : ℕ) = 101 + 2 from rfl, Nat.count_add, c25]
  have : Nat.count (fun k => Nat.Prime (101 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c27 : Nat.count Nat.Prime 107 = 27 := by
  rw [show (107 : ℕ) = 103 + 4 from rfl, Nat.count_add, c26]
  have : Nat.count (fun k => Nat.Prime (103 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c28 : Nat.count Nat.Prime 109 = 28 := by
  rw [show (109 : ℕ) = 107 + 2 from rfl, Nat.count_add, c27]
  have : Nat.count (fun k => Nat.Prime (107 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c29 : Nat.count Nat.Prime 113 = 29 := by
  rw [show (113 : ℕ) = 109 + 4 from rfl, Nat.count_add, c28]
  have : Nat.count (fun k => Nat.Prime (109 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c30 : Nat.count Nat.Prime 127 = 30 := by
  rw [show (127 : ℕ) = 113 + 14 from rfl, Nat.count_add, c29]
  have : Nat.count (fun k => Nat.Prime (113 + k)) 14 = 1 := by decide +kernel
  rw [this]

theorem c31 : Nat.count Nat.Prime 131 = 31 := by
  rw [show (131 : ℕ) = 127 + 4 from rfl, Nat.count_add, c30]
  have : Nat.count (fun k => Nat.Prime (127 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c32 : Nat.count Nat.Prime 137 = 32 := by
  rw [show (137 : ℕ) = 131 + 6 from rfl, Nat.count_add, c31]
  have : Nat.count (fun k => Nat.Prime (131 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c33 : Nat.count Nat.Prime 139 = 33 := by
  rw [show (139 : ℕ) = 137 + 2 from rfl, Nat.count_add, c32]
  have : Nat.count (fun k => Nat.Prime (137 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c34 : Nat.count Nat.Prime 149 = 34 := by
  rw [show (149 : ℕ) = 139 + 10 from rfl, Nat.count_add, c33]
  have : Nat.count (fun k => Nat.Prime (139 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c35 : Nat.count Nat.Prime 151 = 35 := by
  rw [show (151 : ℕ) = 149 + 2 from rfl, Nat.count_add, c34]
  have : Nat.count (fun k => Nat.Prime (149 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c36 : Nat.count Nat.Prime 157 = 36 := by
  rw [show (157 : ℕ) = 151 + 6 from rfl, Nat.count_add, c35]
  have : Nat.count (fun k => Nat.Prime (151 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c37 : Nat.count Nat.Prime 163 = 37 := by
  rw [show (163 : ℕ) = 157 + 6 from rfl, Nat.count_add, c36]
  have : Nat.count (fun k => Nat.Prime (157 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c38 : Nat.count Nat.Prime 167 = 38 := by
  rw [show (167 : ℕ) = 163 + 4 from rfl, Nat.count_add, c37]
  have : Nat.count (fun k => Nat.Prime (163 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c39 : Nat.count Nat.Prime 173 = 39 := by
  rw [show (173 : ℕ) = 167 + 6 from rfl, Nat.count_add, c38]
  have : Nat.count (fun k => Nat.Prime (167 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c40 : Nat.count Nat.Prime 179 = 40 := by
  rw [show (179 : ℕ) = 173 + 6 from rfl, Nat.count_add, c39]
  have : Nat.count (fun k => Nat.Prime (173 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c41 : Nat.count Nat.Prime 181 = 41 := by
  rw [show (181 : ℕ) = 179 + 2 from rfl, Nat.count_add, c40]
  have : Nat.count (fun k => Nat.Prime (179 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c42 : Nat.count Nat.Prime 191 = 42 := by
  rw [show (191 : ℕ) = 181 + 10 from rfl, Nat.count_add, c41]
  have : Nat.count (fun k => Nat.Prime (181 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c43 : Nat.count Nat.Prime 193 = 43 := by
  rw [show (193 : ℕ) = 191 + 2 from rfl, Nat.count_add, c42]
  have : Nat.count (fun k => Nat.Prime (191 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c44 : Nat.count Nat.Prime 197 = 44 := by
  rw [show (197 : ℕ) = 193 + 4 from rfl, Nat.count_add, c43]
  have : Nat.count (fun k => Nat.Prime (193 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c45 : Nat.count Nat.Prime 199 = 45 := by
  rw [show (199 : ℕ) = 197 + 2 from rfl, Nat.count_add, c44]
  have : Nat.count (fun k => Nat.Prime (197 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c46 : Nat.count Nat.Prime 211 = 46 := by
  rw [show (211 : ℕ) = 199 + 12 from rfl, Nat.count_add, c45]
  have : Nat.count (fun k => Nat.Prime (199 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c47 : Nat.count Nat.Prime 223 = 47 := by
  rw [show (223 : ℕ) = 211 + 12 from rfl, Nat.count_add, c46]
  have : Nat.count (fun k => Nat.Prime (211 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c48 : Nat.count Nat.Prime 227 = 48 := by
  rw [show (227 : ℕ) = 223 + 4 from rfl, Nat.count_add, c47]
  have : Nat.count (fun k => Nat.Prime (223 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c49 : Nat.count Nat.Prime 229 = 49 := by
  rw [show (229 : ℕ) = 227 + 2 from rfl, Nat.count_add, c48]
  have : Nat.count (fun k => Nat.Prime (227 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c50 : Nat.count Nat.Prime 233 = 50 := by
  rw [show (233 : ℕ) = 229 + 4 from rfl, Nat.count_add, c49]
  have : Nat.count (fun k => Nat.Prime (229 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c51 : Nat.count Nat.Prime 239 = 51 := by
  rw [show (239 : ℕ) = 233 + 6 from rfl, Nat.count_add, c50]
  have : Nat.count (fun k => Nat.Prime (233 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c52 : Nat.count Nat.Prime 241 = 52 := by
  rw [show (241 : ℕ) = 239 + 2 from rfl, Nat.count_add, c51]
  have : Nat.count (fun k => Nat.Prime (239 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c53 : Nat.count Nat.Prime 251 = 53 := by
  rw [show (251 : ℕ) = 241 + 10 from rfl, Nat.count_add, c52]
  have : Nat.count (fun k => Nat.Prime (241 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c54 : Nat.count Nat.Prime 257 = 54 := by
  rw [show (257 : ℕ) = 251 + 6 from rfl, Nat.count_add, c53]
  have : Nat.count (fun k => Nat.Prime (251 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c55 : Nat.count Nat.Prime 263 = 55 := by
  rw [show (263 : ℕ) = 257 + 6 from rfl, Nat.count_add, c54]
  have : Nat.count (fun k => Nat.Prime (257 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c56 : Nat.count Nat.Prime 269 = 56 := by
  rw [show (269 : ℕ) = 263 + 6 from rfl, Nat.count_add, c55]
  have : Nat.count (fun k => Nat.Prime (263 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c57 : Nat.count Nat.Prime 271 = 57 := by
  rw [show (271 : ℕ) = 269 + 2 from rfl, Nat.count_add, c56]
  have : Nat.count (fun k => Nat.Prime (269 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c58 : Nat.count Nat.Prime 277 = 58 := by
  rw [show (277 : ℕ) = 271 + 6 from rfl, Nat.count_add, c57]
  have : Nat.count (fun k => Nat.Prime (271 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c59 : Nat.count Nat.Prime 281 = 59 := by
  rw [show (281 : ℕ) = 277 + 4 from rfl, Nat.count_add, c58]
  have : Nat.count (fun k => Nat.Prime (277 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c60 : Nat.count Nat.Prime 283 = 60 := by
  rw [show (283 : ℕ) = 281 + 2 from rfl, Nat.count_add, c59]
  have : Nat.count (fun k => Nat.Prime (281 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c61 : Nat.count Nat.Prime 293 = 61 := by
  rw [show (293 : ℕ) = 283 + 10 from rfl, Nat.count_add, c60]
  have : Nat.count (fun k => Nat.Prime (283 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c62 : Nat.count Nat.Prime 307 = 62 := by
  rw [show (307 : ℕ) = 293 + 14 from rfl, Nat.count_add, c61]
  have : Nat.count (fun k => Nat.Prime (293 + k)) 14 = 1 := by decide +kernel
  rw [this]

theorem c63 : Nat.count Nat.Prime 311 = 63 := by
  rw [show (311 : ℕ) = 307 + 4 from rfl, Nat.count_add, c62]
  have : Nat.count (fun k => Nat.Prime (307 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c64 : Nat.count Nat.Prime 313 = 64 := by
  rw [show (313 : ℕ) = 311 + 2 from rfl, Nat.count_add, c63]
  have : Nat.count (fun k => Nat.Prime (311 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c65 : Nat.count Nat.Prime 317 = 65 := by
  rw [show (317 : ℕ) = 313 + 4 from rfl, Nat.count_add, c64]
  have : Nat.count (fun k => Nat.Prime (313 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c66 : Nat.count Nat.Prime 331 = 66 := by
  rw [show (331 : ℕ) = 317 + 14 from rfl, Nat.count_add, c65]
  have : Nat.count (fun k => Nat.Prime (317 + k)) 14 = 1 := by decide +kernel
  rw [this]

theorem c67 : Nat.count Nat.Prime 337 = 67 := by
  rw [show (337 : ℕ) = 331 + 6 from rfl, Nat.count_add, c66]
  have : Nat.count (fun k => Nat.Prime (331 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c68 : Nat.count Nat.Prime 347 = 68 := by
  rw [show (347 : ℕ) = 337 + 10 from rfl, Nat.count_add, c67]
  have : Nat.count (fun k => Nat.Prime (337 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c69 : Nat.count Nat.Prime 349 = 69 := by
  rw [show (349 : ℕ) = 347 + 2 from rfl, Nat.count_add, c68]
  have : Nat.count (fun k => Nat.Prime (347 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c70 : Nat.count Nat.Prime 353 = 70 := by
  rw [show (353 : ℕ) = 349 + 4 from rfl, Nat.count_add, c69]
  have : Nat.count (fun k => Nat.Prime (349 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c71 : Nat.count Nat.Prime 359 = 71 := by
  rw [show (359 : ℕ) = 353 + 6 from rfl, Nat.count_add, c70]
  have : Nat.count (fun k => Nat.Prime (353 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c72 : Nat.count Nat.Prime 367 = 72 := by
  rw [show (367 : ℕ) = 359 + 8 from rfl, Nat.count_add, c71]
  have : Nat.count (fun k => Nat.Prime (359 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c73 : Nat.count Nat.Prime 373 = 73 := by
  rw [show (373 : ℕ) = 367 + 6 from rfl, Nat.count_add, c72]
  have : Nat.count (fun k => Nat.Prime (367 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c74 : Nat.count Nat.Prime 379 = 74 := by
  rw [show (379 : ℕ) = 373 + 6 from rfl, Nat.count_add, c73]
  have : Nat.count (fun k => Nat.Prime (373 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c75 : Nat.count Nat.Prime 383 = 75 := by
  rw [show (383 : ℕ) = 379 + 4 from rfl, Nat.count_add, c74]
  have : Nat.count (fun k => Nat.Prime (379 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c76 : Nat.count Nat.Prime 389 = 76 := by
  rw [show (389 : ℕ) = 383 + 6 from rfl, Nat.count_add, c75]
  have : Nat.count (fun k => Nat.Prime (383 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c77 : Nat.count Nat.Prime 397 = 77 := by
  rw [show (397 : ℕ) = 389 + 8 from rfl, Nat.count_add, c76]
  have : Nat.count (fun k => Nat.Prime (389 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c78 : Nat.count Nat.Prime 401 = 78 := by
  rw [show (401 : ℕ) = 397 + 4 from rfl, Nat.count_add, c77]
  have : Nat.count (fun k => Nat.Prime (397 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c79 : Nat.count Nat.Prime 409 = 79 := by
  rw [show (409 : ℕ) = 401 + 8 from rfl, Nat.count_add, c78]
  have : Nat.count (fun k => Nat.Prime (401 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c80 : Nat.count Nat.Prime 419 = 80 := by
  rw [show (419 : ℕ) = 409 + 10 from rfl, Nat.count_add, c79]
  have : Nat.count (fun k => Nat.Prime (409 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c81 : Nat.count Nat.Prime 421 = 81 := by
  rw [show (421 : ℕ) = 419 + 2 from rfl, Nat.count_add, c80]
  have : Nat.count (fun k => Nat.Prime (419 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c82 : Nat.count Nat.Prime 431 = 82 := by
  rw [show (431 : ℕ) = 421 + 10 from rfl, Nat.count_add, c81]
  have : Nat.count (fun k => Nat.Prime (421 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c83 : Nat.count Nat.Prime 433 = 83 := by
  rw [show (433 : ℕ) = 431 + 2 from rfl, Nat.count_add, c82]
  have : Nat.count (fun k => Nat.Prime (431 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c84 : Nat.count Nat.Prime 439 = 84 := by
  rw [show (439 : ℕ) = 433 + 6 from rfl, Nat.count_add, c83]
  have : Nat.count (fun k => Nat.Prime (433 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c85 : Nat.count Nat.Prime 443 = 85 := by
  rw [show (443 : ℕ) = 439 + 4 from rfl, Nat.count_add, c84]
  have : Nat.count (fun k => Nat.Prime (439 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c86 : Nat.count Nat.Prime 449 = 86 := by
  rw [show (449 : ℕ) = 443 + 6 from rfl, Nat.count_add, c85]
  have : Nat.count (fun k => Nat.Prime (443 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c87 : Nat.count Nat.Prime 457 = 87 := by
  rw [show (457 : ℕ) = 449 + 8 from rfl, Nat.count_add, c86]
  have : Nat.count (fun k => Nat.Prime (449 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c88 : Nat.count Nat.Prime 461 = 88 := by
  rw [show (461 : ℕ) = 457 + 4 from rfl, Nat.count_add, c87]
  have : Nat.count (fun k => Nat.Prime (457 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c89 : Nat.count Nat.Prime 463 = 89 := by
  rw [show (463 : ℕ) = 461 + 2 from rfl, Nat.count_add, c88]
  have : Nat.count (fun k => Nat.Prime (461 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c90 : Nat.count Nat.Prime 467 = 90 := by
  rw [show (467 : ℕ) = 463 + 4 from rfl, Nat.count_add, c89]
  have : Nat.count (fun k => Nat.Prime (463 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c91 : Nat.count Nat.Prime 479 = 91 := by
  rw [show (479 : ℕ) = 467 + 12 from rfl, Nat.count_add, c90]
  have : Nat.count (fun k => Nat.Prime (467 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c92 : Nat.count Nat.Prime 487 = 92 := by
  rw [show (487 : ℕ) = 479 + 8 from rfl, Nat.count_add, c91]
  have : Nat.count (fun k => Nat.Prime (479 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c93 : Nat.count Nat.Prime 491 = 93 := by
  rw [show (491 : ℕ) = 487 + 4 from rfl, Nat.count_add, c92]
  have : Nat.count (fun k => Nat.Prime (487 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c94 : Nat.count Nat.Prime 499 = 94 := by
  rw [show (499 : ℕ) = 491 + 8 from rfl, Nat.count_add, c93]
  have : Nat.count (fun k => Nat.Prime (491 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c95 : Nat.count Nat.Prime 503 = 95 := by
  rw [show (503 : ℕ) = 499 + 4 from rfl, Nat.count_add, c94]
  have : Nat.count (fun k => Nat.Prime (499 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c96 : Nat.count Nat.Prime 509 = 96 := by
  rw [show (509 : ℕ) = 503 + 6 from rfl, Nat.count_add, c95]
  have : Nat.count (fun k => Nat.Prime (503 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c97 : Nat.count Nat.Prime 521 = 97 := by
  rw [show (521 : ℕ) = 509 + 12 from rfl, Nat.count_add, c96]
  have : Nat.count (fun k => Nat.Prime (509 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c98 : Nat.count Nat.Prime 523 = 98 := by
  rw [show (523 : ℕ) = 521 + 2 from rfl, Nat.count_add, c97]
  have : Nat.count (fun k => Nat.Prime (521 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c99 : Nat.count Nat.Prime 541 = 99 := by
  rw [show (541 : ℕ) = 523 + 18 from rfl, Nat.count_add, c98]
  have : Nat.count (fun k => Nat.Prime (523 + k)) 18 = 1 := by decide +kernel
  rw [this]

theorem c100 : Nat.count Nat.Prime 547 = 100 := by
  rw [show (547 : ℕ) = 541 + 6 from rfl, Nat.count_add, c99]
  have : Nat.count (fun k => Nat.Prime (541 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c101 : Nat.count Nat.Prime 557 = 101 := by
  rw [show (557 : ℕ) = 547 + 10 from rfl, Nat.count_add, c100]
  have : Nat.count (fun k => Nat.Prime (547 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c102 : Nat.count Nat.Prime 563 = 102 := by
  rw [show (563 : ℕ) = 557 + 6 from rfl, Nat.count_add, c101]
  have : Nat.count (fun k => Nat.Prime (557 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c103 : Nat.count Nat.Prime 569 = 103 := by
  rw [show (569 : ℕ) = 563 + 6 from rfl, Nat.count_add, c102]
  have : Nat.count (fun k => Nat.Prime (563 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c104 : Nat.count Nat.Prime 571 = 104 := by
  rw [show (571 : ℕ) = 569 + 2 from rfl, Nat.count_add, c103]
  have : Nat.count (fun k => Nat.Prime (569 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c105 : Nat.count Nat.Prime 577 = 105 := by
  rw [show (577 : ℕ) = 571 + 6 from rfl, Nat.count_add, c104]
  have : Nat.count (fun k => Nat.Prime (571 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c106 : Nat.count Nat.Prime 587 = 106 := by
  rw [show (587 : ℕ) = 577 + 10 from rfl, Nat.count_add, c105]
  have : Nat.count (fun k => Nat.Prime (577 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c107 : Nat.count Nat.Prime 593 = 107 := by
  rw [show (593 : ℕ) = 587 + 6 from rfl, Nat.count_add, c106]
  have : Nat.count (fun k => Nat.Prime (587 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c108 : Nat.count Nat.Prime 599 = 108 := by
  rw [show (599 : ℕ) = 593 + 6 from rfl, Nat.count_add, c107]
  have : Nat.count (fun k => Nat.Prime (593 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c109 : Nat.count Nat.Prime 601 = 109 := by
  rw [show (601 : ℕ) = 599 + 2 from rfl, Nat.count_add, c108]
  have : Nat.count (fun k => Nat.Prime (599 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c110 : Nat.count Nat.Prime 607 = 110 := by
  rw [show (607 : ℕ) = 601 + 6 from rfl, Nat.count_add, c109]
  have : Nat.count (fun k => Nat.Prime (601 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c111 : Nat.count Nat.Prime 613 = 111 := by
  rw [show (613 : ℕ) = 607 + 6 from rfl, Nat.count_add, c110]
  have : Nat.count (fun k => Nat.Prime (607 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c112 : Nat.count Nat.Prime 617 = 112 := by
  rw [show (617 : ℕ) = 613 + 4 from rfl, Nat.count_add, c111]
  have : Nat.count (fun k => Nat.Prime (613 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c113 : Nat.count Nat.Prime 619 = 113 := by
  rw [show (619 : ℕ) = 617 + 2 from rfl, Nat.count_add, c112]
  have : Nat.count (fun k => Nat.Prime (617 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c114 : Nat.count Nat.Prime 631 = 114 := by
  rw [show (631 : ℕ) = 619 + 12 from rfl, Nat.count_add, c113]
  have : Nat.count (fun k => Nat.Prime (619 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c115 : Nat.count Nat.Prime 641 = 115 := by
  rw [show (641 : ℕ) = 631 + 10 from rfl, Nat.count_add, c114]
  have : Nat.count (fun k => Nat.Prime (631 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c116 : Nat.count Nat.Prime 643 = 116 := by
  rw [show (643 : ℕ) = 641 + 2 from rfl, Nat.count_add, c115]
  have : Nat.count (fun k => Nat.Prime (641 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c117 : Nat.count Nat.Prime 647 = 117 := by
  rw [show (647 : ℕ) = 643 + 4 from rfl, Nat.count_add, c116]
  have : Nat.count (fun k => Nat.Prime (643 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c118 : Nat.count Nat.Prime 653 = 118 := by
  rw [show (653 : ℕ) = 647 + 6 from rfl, Nat.count_add, c117]
  have : Nat.count (fun k => Nat.Prime (647 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c119 : Nat.count Nat.Prime 659 = 119 := by
  rw [show (659 : ℕ) = 653 + 6 from rfl, Nat.count_add, c118]
  have : Nat.count (fun k => Nat.Prime (653 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c120 : Nat.count Nat.Prime 661 = 120 := by
  rw [show (661 : ℕ) = 659 + 2 from rfl, Nat.count_add, c119]
  have : Nat.count (fun k => Nat.Prime (659 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c121 : Nat.count Nat.Prime 673 = 121 := by
  rw [show (673 : ℕ) = 661 + 12 from rfl, Nat.count_add, c120]
  have : Nat.count (fun k => Nat.Prime (661 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c122 : Nat.count Nat.Prime 677 = 122 := by
  rw [show (677 : ℕ) = 673 + 4 from rfl, Nat.count_add, c121]
  have : Nat.count (fun k => Nat.Prime (673 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c123 : Nat.count Nat.Prime 683 = 123 := by
  rw [show (683 : ℕ) = 677 + 6 from rfl, Nat.count_add, c122]
  have : Nat.count (fun k => Nat.Prime (677 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c124 : Nat.count Nat.Prime 691 = 124 := by
  rw [show (691 : ℕ) = 683 + 8 from rfl, Nat.count_add, c123]
  have : Nat.count (fun k => Nat.Prime (683 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c125 : Nat.count Nat.Prime 701 = 125 := by
  rw [show (701 : ℕ) = 691 + 10 from rfl, Nat.count_add, c124]
  have : Nat.count (fun k => Nat.Prime (691 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c126 : Nat.count Nat.Prime 709 = 126 := by
  rw [show (709 : ℕ) = 701 + 8 from rfl, Nat.count_add, c125]
  have : Nat.count (fun k => Nat.Prime (701 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c127 : Nat.count Nat.Prime 719 = 127 := by
  rw [show (719 : ℕ) = 709 + 10 from rfl, Nat.count_add, c126]
  have : Nat.count (fun k => Nat.Prime (709 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c128 : Nat.count Nat.Prime 727 = 128 := by
  rw [show (727 : ℕ) = 719 + 8 from rfl, Nat.count_add, c127]
  have : Nat.count (fun k => Nat.Prime (719 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c129 : Nat.count Nat.Prime 733 = 129 := by
  rw [show (733 : ℕ) = 727 + 6 from rfl, Nat.count_add, c128]
  have : Nat.count (fun k => Nat.Prime (727 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c130 : Nat.count Nat.Prime 739 = 130 := by
  rw [show (739 : ℕ) = 733 + 6 from rfl, Nat.count_add, c129]
  have : Nat.count (fun k => Nat.Prime (733 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c131 : Nat.count Nat.Prime 743 = 131 := by
  rw [show (743 : ℕ) = 739 + 4 from rfl, Nat.count_add, c130]
  have : Nat.count (fun k => Nat.Prime (739 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c132 : Nat.count Nat.Prime 751 = 132 := by
  rw [show (751 : ℕ) = 743 + 8 from rfl, Nat.count_add, c131]
  have : Nat.count (fun k => Nat.Prime (743 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c133 : Nat.count Nat.Prime 757 = 133 := by
  rw [show (757 : ℕ) = 751 + 6 from rfl, Nat.count_add, c132]
  have : Nat.count (fun k => Nat.Prime (751 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c134 : Nat.count Nat.Prime 761 = 134 := by
  rw [show (761 : ℕ) = 757 + 4 from rfl, Nat.count_add, c133]
  have : Nat.count (fun k => Nat.Prime (757 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c135 : Nat.count Nat.Prime 769 = 135 := by
  rw [show (769 : ℕ) = 761 + 8 from rfl, Nat.count_add, c134]
  have : Nat.count (fun k => Nat.Prime (761 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c136 : Nat.count Nat.Prime 773 = 136 := by
  rw [show (773 : ℕ) = 769 + 4 from rfl, Nat.count_add, c135]
  have : Nat.count (fun k => Nat.Prime (769 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c137 : Nat.count Nat.Prime 787 = 137 := by
  rw [show (787 : ℕ) = 773 + 14 from rfl, Nat.count_add, c136]
  have : Nat.count (fun k => Nat.Prime (773 + k)) 14 = 1 := by decide +kernel
  rw [this]

theorem c138 : Nat.count Nat.Prime 797 = 138 := by
  rw [show (797 : ℕ) = 787 + 10 from rfl, Nat.count_add, c137]
  have : Nat.count (fun k => Nat.Prime (787 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c139 : Nat.count Nat.Prime 809 = 139 := by
  rw [show (809 : ℕ) = 797 + 12 from rfl, Nat.count_add, c138]
  have : Nat.count (fun k => Nat.Prime (797 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c140 : Nat.count Nat.Prime 811 = 140 := by
  rw [show (811 : ℕ) = 809 + 2 from rfl, Nat.count_add, c139]
  have : Nat.count (fun k => Nat.Prime (809 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c141 : Nat.count Nat.Prime 821 = 141 := by
  rw [show (821 : ℕ) = 811 + 10 from rfl, Nat.count_add, c140]
  have : Nat.count (fun k => Nat.Prime (811 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c142 : Nat.count Nat.Prime 823 = 142 := by
  rw [show (823 : ℕ) = 821 + 2 from rfl, Nat.count_add, c141]
  have : Nat.count (fun k => Nat.Prime (821 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c143 : Nat.count Nat.Prime 827 = 143 := by
  rw [show (827 : ℕ) = 823 + 4 from rfl, Nat.count_add, c142]
  have : Nat.count (fun k => Nat.Prime (823 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c144 : Nat.count Nat.Prime 829 = 144 := by
  rw [show (829 : ℕ) = 827 + 2 from rfl, Nat.count_add, c143]
  have : Nat.count (fun k => Nat.Prime (827 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c145 : Nat.count Nat.Prime 839 = 145 := by
  rw [show (839 : ℕ) = 829 + 10 from rfl, Nat.count_add, c144]
  have : Nat.count (fun k => Nat.Prime (829 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c146 : Nat.count Nat.Prime 853 = 146 := by
  rw [show (853 : ℕ) = 839 + 14 from rfl, Nat.count_add, c145]
  have : Nat.count (fun k => Nat.Prime (839 + k)) 14 = 1 := by decide +kernel
  rw [this]

theorem c147 : Nat.count Nat.Prime 857 = 147 := by
  rw [show (857 : ℕ) = 853 + 4 from rfl, Nat.count_add, c146]
  have : Nat.count (fun k => Nat.Prime (853 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c148 : Nat.count Nat.Prime 859 = 148 := by
  rw [show (859 : ℕ) = 857 + 2 from rfl, Nat.count_add, c147]
  have : Nat.count (fun k => Nat.Prime (857 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c149 : Nat.count Nat.Prime 863 = 149 := by
  rw [show (863 : ℕ) = 859 + 4 from rfl, Nat.count_add, c148]
  have : Nat.count (fun k => Nat.Prime (859 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c150 : Nat.count Nat.Prime 877 = 150 := by
  rw [show (877 : ℕ) = 863 + 14 from rfl, Nat.count_add, c149]
  have : Nat.count (fun k => Nat.Prime (863 + k)) 14 = 1 := by decide +kernel
  rw [this]

theorem c151 : Nat.count Nat.Prime 881 = 151 := by
  rw [show (881 : ℕ) = 877 + 4 from rfl, Nat.count_add, c150]
  have : Nat.count (fun k => Nat.Prime (877 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem n0 : Nat.nth Nat.Prime 0 = 2 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 2) (by norm_num)
  rwa [c0] at h

theorem n1 : Nat.nth Nat.Prime 1 = 3 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 3) (by norm_num)
  rwa [c1] at h

theorem n2 : Nat.nth Nat.Prime 2 = 5 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 5) (by norm_num)
  rwa [c2] at h

theorem n3 : Nat.nth Nat.Prime 3 = 7 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 7) (by norm_num)
  rwa [c3] at h

theorem n4 : Nat.nth Nat.Prime 4 = 11 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 11) (by norm_num)
  rwa [c4] at h

theorem n5 : Nat.nth Nat.Prime 5 = 13 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 13) (by norm_num)
  rwa [c5] at h

theorem n6 : Nat.nth Nat.Prime 6 = 17 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 17) (by norm_num)
  rwa [c6] at h

theorem n7 : Nat.nth Nat.Prime 7 = 19 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 19) (by norm_num)
  rwa [c7] at h

theorem n8 : Nat.nth Nat.Prime 8 = 23 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 23) (by norm_num)
  rwa [c8] at h

theorem n9 : Nat.nth Nat.Prime 9 = 29 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 29) (by norm_num)
  rwa [c9] at h

theorem n10 : Nat.nth Nat.Prime 10 = 31 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 31) (by norm_num)
  rwa [c10] at h

theorem n11 : Nat.nth Nat.Prime 11 = 37 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 37) (by norm_num)
  rwa [c11] at h

theorem n12 : Nat.nth Nat.Prime 12 = 41 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 41) (by norm_num)
  rwa [c12] at h

theorem n13 : Nat.nth Nat.Prime 13 = 43 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 43) (by norm_num)
  rwa [c13] at h

theorem n14 : Nat.nth Nat.Prime 14 = 47 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 47) (by norm_num)
  rwa [c14] at h

theorem n15 : Nat.nth Nat.Prime 15 = 53 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 53) (by norm_num)
  rwa [c15] at h

theorem n16 : Nat.nth Nat.Prime 16 = 59 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 59) (by norm_num)
  rwa [c16] at h

theorem n17 : Nat.nth Nat.Prime 17 = 61 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 61) (by norm_num)
  rwa [c17] at h

theorem n18 : Nat.nth Nat.Prime 18 = 67 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 67) (by norm_num)
  rwa [c18] at h

theorem n19 : Nat.nth Nat.Prime 19 = 71 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 71) (by norm_num)
  rwa [c19] at h

theorem n20 : Nat.nth Nat.Prime 20 = 73 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 73) (by norm_num)
  rwa [c20] at h

theorem n21 : Nat.nth Nat.Prime 21 = 79 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 79) (by norm_num)
  rwa [c21] at h

theorem n22 : Nat.nth Nat.Prime 22 = 83 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 83) (by norm_num)
  rwa [c22] at h

theorem n23 : Nat.nth Nat.Prime 23 = 89 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 89) (by norm_num)
  rwa [c23] at h

theorem n24 : Nat.nth Nat.Prime 24 = 97 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 97) (by norm_num)
  rwa [c24] at h

theorem n25 : Nat.nth Nat.Prime 25 = 101 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 101) (by norm_num)
  rwa [c25] at h

theorem n26 : Nat.nth Nat.Prime 26 = 103 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 103) (by norm_num)
  rwa [c26] at h

theorem n27 : Nat.nth Nat.Prime 27 = 107 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 107) (by norm_num)
  rwa [c27] at h

theorem n28 : Nat.nth Nat.Prime 28 = 109 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 109) (by norm_num)
  rwa [c28] at h

theorem n29 : Nat.nth Nat.Prime 29 = 113 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 113) (by norm_num)
  rwa [c29] at h

theorem n30 : Nat.nth Nat.Prime 30 = 127 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 127) (by norm_num)
  rwa [c30] at h

theorem n31 : Nat.nth Nat.Prime 31 = 131 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 131) (by norm_num)
  rwa [c31] at h

theorem n32 : Nat.nth Nat.Prime 32 = 137 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 137) (by norm_num)
  rwa [c32] at h

theorem n33 : Nat.nth Nat.Prime 33 = 139 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 139) (by norm_num)
  rwa [c33] at h

theorem n34 : Nat.nth Nat.Prime 34 = 149 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 149) (by norm_num)
  rwa [c34] at h

theorem n35 : Nat.nth Nat.Prime 35 = 151 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 151) (by norm_num)
  rwa [c35] at h

theorem n36 : Nat.nth Nat.Prime 36 = 157 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 157) (by norm_num)
  rwa [c36] at h

theorem n37 : Nat.nth Nat.Prime 37 = 163 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 163) (by norm_num)
  rwa [c37] at h

theorem n38 : Nat.nth Nat.Prime 38 = 167 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 167) (by norm_num)
  rwa [c38] at h

theorem n39 : Nat.nth Nat.Prime 39 = 173 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 173) (by norm_num)
  rwa [c39] at h

theorem n40 : Nat.nth Nat.Prime 40 = 179 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 179) (by norm_num)
  rwa [c40] at h

theorem n41 : Nat.nth Nat.Prime 41 = 181 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 181) (by norm_num)
  rwa [c41] at h

theorem n42 : Nat.nth Nat.Prime 42 = 191 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 191) (by norm_num)
  rwa [c42] at h

theorem n43 : Nat.nth Nat.Prime 43 = 193 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 193) (by norm_num)
  rwa [c43] at h

theorem n44 : Nat.nth Nat.Prime 44 = 197 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 197) (by norm_num)
  rwa [c44] at h

theorem n45 : Nat.nth Nat.Prime 45 = 199 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 199) (by norm_num)
  rwa [c45] at h

theorem n46 : Nat.nth Nat.Prime 46 = 211 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 211) (by norm_num)
  rwa [c46] at h

theorem n47 : Nat.nth Nat.Prime 47 = 223 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 223) (by norm_num)
  rwa [c47] at h

theorem n48 : Nat.nth Nat.Prime 48 = 227 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 227) (by norm_num)
  rwa [c48] at h

theorem n49 : Nat.nth Nat.Prime 49 = 229 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 229) (by norm_num)
  rwa [c49] at h

theorem n50 : Nat.nth Nat.Prime 50 = 233 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 233) (by norm_num)
  rwa [c50] at h

theorem n51 : Nat.nth Nat.Prime 51 = 239 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 239) (by norm_num)
  rwa [c51] at h

theorem n52 : Nat.nth Nat.Prime 52 = 241 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 241) (by norm_num)
  rwa [c52] at h

theorem n53 : Nat.nth Nat.Prime 53 = 251 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 251) (by norm_num)
  rwa [c53] at h

theorem n54 : Nat.nth Nat.Prime 54 = 257 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 257) (by norm_num)
  rwa [c54] at h

theorem n55 : Nat.nth Nat.Prime 55 = 263 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 263) (by norm_num)
  rwa [c55] at h

theorem n56 : Nat.nth Nat.Prime 56 = 269 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 269) (by norm_num)
  rwa [c56] at h

theorem n57 : Nat.nth Nat.Prime 57 = 271 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 271) (by norm_num)
  rwa [c57] at h

theorem n58 : Nat.nth Nat.Prime 58 = 277 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 277) (by norm_num)
  rwa [c58] at h

theorem n59 : Nat.nth Nat.Prime 59 = 281 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 281) (by norm_num)
  rwa [c59] at h

theorem n60 : Nat.nth Nat.Prime 60 = 283 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 283) (by norm_num)
  rwa [c60] at h

theorem n61 : Nat.nth Nat.Prime 61 = 293 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 293) (by norm_num)
  rwa [c61] at h

theorem n62 : Nat.nth Nat.Prime 62 = 307 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 307) (by norm_num)
  rwa [c62] at h

theorem n63 : Nat.nth Nat.Prime 63 = 311 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 311) (by norm_num)
  rwa [c63] at h

theorem n64 : Nat.nth Nat.Prime 64 = 313 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 313) (by norm_num)
  rwa [c64] at h

theorem n65 : Nat.nth Nat.Prime 65 = 317 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 317) (by norm_num)
  rwa [c65] at h

theorem n66 : Nat.nth Nat.Prime 66 = 331 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 331) (by norm_num)
  rwa [c66] at h

theorem n67 : Nat.nth Nat.Prime 67 = 337 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 337) (by norm_num)
  rwa [c67] at h

theorem n68 : Nat.nth Nat.Prime 68 = 347 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 347) (by norm_num)
  rwa [c68] at h

theorem n69 : Nat.nth Nat.Prime 69 = 349 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 349) (by norm_num)
  rwa [c69] at h

theorem n70 : Nat.nth Nat.Prime 70 = 353 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 353) (by norm_num)
  rwa [c70] at h

theorem n71 : Nat.nth Nat.Prime 71 = 359 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 359) (by norm_num)
  rwa [c71] at h

theorem n72 : Nat.nth Nat.Prime 72 = 367 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 367) (by norm_num)
  rwa [c72] at h

theorem n73 : Nat.nth Nat.Prime 73 = 373 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 373) (by norm_num)
  rwa [c73] at h

theorem n74 : Nat.nth Nat.Prime 74 = 379 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 379) (by norm_num)
  rwa [c74] at h

theorem n75 : Nat.nth Nat.Prime 75 = 383 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 383) (by norm_num)
  rwa [c75] at h

theorem n76 : Nat.nth Nat.Prime 76 = 389 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 389) (by norm_num)
  rwa [c76] at h

theorem n77 : Nat.nth Nat.Prime 77 = 397 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 397) (by norm_num)
  rwa [c77] at h

theorem n78 : Nat.nth Nat.Prime 78 = 401 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 401) (by norm_num)
  rwa [c78] at h

theorem n79 : Nat.nth Nat.Prime 79 = 409 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 409) (by norm_num)
  rwa [c79] at h

theorem n80 : Nat.nth Nat.Prime 80 = 419 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 419) (by norm_num)
  rwa [c80] at h

theorem n81 : Nat.nth Nat.Prime 81 = 421 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 421) (by norm_num)
  rwa [c81] at h

theorem n82 : Nat.nth Nat.Prime 82 = 431 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 431) (by norm_num)
  rwa [c82] at h

theorem n83 : Nat.nth Nat.Prime 83 = 433 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 433) (by norm_num)
  rwa [c83] at h

theorem n84 : Nat.nth Nat.Prime 84 = 439 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 439) (by norm_num)
  rwa [c84] at h

theorem n85 : Nat.nth Nat.Prime 85 = 443 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 443) (by norm_num)
  rwa [c85] at h

theorem n86 : Nat.nth Nat.Prime 86 = 449 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 449) (by norm_num)
  rwa [c86] at h

theorem n87 : Nat.nth Nat.Prime 87 = 457 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 457) (by norm_num)
  rwa [c87] at h

theorem n88 : Nat.nth Nat.Prime 88 = 461 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 461) (by norm_num)
  rwa [c88] at h

theorem n89 : Nat.nth Nat.Prime 89 = 463 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 463) (by norm_num)
  rwa [c89] at h

theorem n90 : Nat.nth Nat.Prime 90 = 467 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 467) (by norm_num)
  rwa [c90] at h

theorem n91 : Nat.nth Nat.Prime 91 = 479 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 479) (by norm_num)
  rwa [c91] at h

theorem n92 : Nat.nth Nat.Prime 92 = 487 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 487) (by norm_num)
  rwa [c92] at h

theorem n93 : Nat.nth Nat.Prime 93 = 491 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 491) (by norm_num)
  rwa [c93] at h

theorem n94 : Nat.nth Nat.Prime 94 = 499 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 499) (by norm_num)
  rwa [c94] at h

theorem n95 : Nat.nth Nat.Prime 95 = 503 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 503) (by norm_num)
  rwa [c95] at h

theorem n96 : Nat.nth Nat.Prime 96 = 509 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 509) (by norm_num)
  rwa [c96] at h

theorem n97 : Nat.nth Nat.Prime 97 = 521 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 521) (by norm_num)
  rwa [c97] at h

theorem n98 : Nat.nth Nat.Prime 98 = 523 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 523) (by norm_num)
  rwa [c98] at h

theorem n99 : Nat.nth Nat.Prime 99 = 541 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 541) (by norm_num)
  rwa [c99] at h

theorem n100 : Nat.nth Nat.Prime 100 = 547 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 547) (by norm_num)
  rwa [c100] at h

theorem n101 : Nat.nth Nat.Prime 101 = 557 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 557) (by norm_num)
  rwa [c101] at h

theorem n102 : Nat.nth Nat.Prime 102 = 563 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 563) (by norm_num)
  rwa [c102] at h

theorem n103 : Nat.nth Nat.Prime 103 = 569 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 569) (by norm_num)
  rwa [c103] at h

theorem n104 : Nat.nth Nat.Prime 104 = 571 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 571) (by norm_num)
  rwa [c104] at h

theorem n105 : Nat.nth Nat.Prime 105 = 577 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 577) (by norm_num)
  rwa [c105] at h

theorem n106 : Nat.nth Nat.Prime 106 = 587 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 587) (by norm_num)
  rwa [c106] at h

theorem n107 : Nat.nth Nat.Prime 107 = 593 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 593) (by norm_num)
  rwa [c107] at h

theorem n108 : Nat.nth Nat.Prime 108 = 599 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 599) (by norm_num)
  rwa [c108] at h

theorem n109 : Nat.nth Nat.Prime 109 = 601 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 601) (by norm_num)
  rwa [c109] at h

theorem n110 : Nat.nth Nat.Prime 110 = 607 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 607) (by norm_num)
  rwa [c110] at h

theorem n111 : Nat.nth Nat.Prime 111 = 613 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 613) (by norm_num)
  rwa [c111] at h

theorem n112 : Nat.nth Nat.Prime 112 = 617 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 617) (by norm_num)
  rwa [c112] at h

theorem n113 : Nat.nth Nat.Prime 113 = 619 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 619) (by norm_num)
  rwa [c113] at h

theorem n114 : Nat.nth Nat.Prime 114 = 631 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 631) (by norm_num)
  rwa [c114] at h

theorem n115 : Nat.nth Nat.Prime 115 = 641 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 641) (by norm_num)
  rwa [c115] at h

theorem n116 : Nat.nth Nat.Prime 116 = 643 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 643) (by norm_num)
  rwa [c116] at h

theorem n117 : Nat.nth Nat.Prime 117 = 647 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 647) (by norm_num)
  rwa [c117] at h

theorem n118 : Nat.nth Nat.Prime 118 = 653 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 653) (by norm_num)
  rwa [c118] at h

theorem n119 : Nat.nth Nat.Prime 119 = 659 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 659) (by norm_num)
  rwa [c119] at h

theorem n120 : Nat.nth Nat.Prime 120 = 661 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 661) (by norm_num)
  rwa [c120] at h

theorem n121 : Nat.nth Nat.Prime 121 = 673 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 673) (by norm_num)
  rwa [c121] at h

theorem n122 : Nat.nth Nat.Prime 122 = 677 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 677) (by norm_num)
  rwa [c122] at h

theorem n123 : Nat.nth Nat.Prime 123 = 683 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 683) (by norm_num)
  rwa [c123] at h

theorem n124 : Nat.nth Nat.Prime 124 = 691 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 691) (by norm_num)
  rwa [c124] at h

theorem n125 : Nat.nth Nat.Prime 125 = 701 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 701) (by norm_num)
  rwa [c125] at h

theorem n126 : Nat.nth Nat.Prime 126 = 709 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 709) (by norm_num)
  rwa [c126] at h

theorem n127 : Nat.nth Nat.Prime 127 = 719 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 719) (by norm_num)
  rwa [c127] at h

theorem n128 : Nat.nth Nat.Prime 128 = 727 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 727) (by norm_num)
  rwa [c128] at h

theorem n129 : Nat.nth Nat.Prime 129 = 733 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 733) (by norm_num)
  rwa [c129] at h

theorem n130 : Nat.nth Nat.Prime 130 = 739 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 739) (by norm_num)
  rwa [c130] at h

theorem n131 : Nat.nth Nat.Prime 131 = 743 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 743) (by norm_num)
  rwa [c131] at h

theorem n132 : Nat.nth Nat.Prime 132 = 751 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 751) (by norm_num)
  rwa [c132] at h

theorem n133 : Nat.nth Nat.Prime 133 = 757 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 757) (by norm_num)
  rwa [c133] at h

theorem n134 : Nat.nth Nat.Prime 134 = 761 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 761) (by norm_num)
  rwa [c134] at h

theorem n135 : Nat.nth Nat.Prime 135 = 769 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 769) (by norm_num)
  rwa [c135] at h

theorem n136 : Nat.nth Nat.Prime 136 = 773 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 773) (by norm_num)
  rwa [c136] at h

theorem n137 : Nat.nth Nat.Prime 137 = 787 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 787) (by norm_num)
  rwa [c137] at h

theorem n138 : Nat.nth Nat.Prime 138 = 797 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 797) (by norm_num)
  rwa [c138] at h

theorem n139 : Nat.nth Nat.Prime 139 = 809 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 809) (by norm_num)
  rwa [c139] at h

theorem n140 : Nat.nth Nat.Prime 140 = 811 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 811) (by norm_num)
  rwa [c140] at h

theorem n141 : Nat.nth Nat.Prime 141 = 821 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 821) (by norm_num)
  rwa [c141] at h

theorem n142 : Nat.nth Nat.Prime 142 = 823 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 823) (by norm_num)
  rwa [c142] at h

theorem n143 : Nat.nth Nat.Prime 143 = 827 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 827) (by norm_num)
  rwa [c143] at h

theorem n144 : Nat.nth Nat.Prime 144 = 829 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 829) (by norm_num)
  rwa [c144] at h

theorem n145 : Nat.nth Nat.Prime 145 = 839 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 839) (by norm_num)
  rwa [c145] at h

theorem n146 : Nat.nth Nat.Prime 146 = 853 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 853) (by norm_num)
  rwa [c146] at h

theorem n147 : Nat.nth Nat.Prime 147 = 857 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 857) (by norm_num)
  rwa [c147] at h

theorem n148 : Nat.nth Nat.Prime 148 = 859 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 859) (by norm_num)
  rwa [c148] at h

theorem n149 : Nat.nth Nat.Prime 149 = 863 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 863) (by norm_num)
  rwa [c149] at h

theorem n150 : Nat.nth Nat.Prime 150 = 877 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 877) (by norm_num)
  rwa [c150] at h

theorem n151 : Nat.nth Nat.Prime 151 = 881 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 881) (by norm_num)
  rwa [c151] at h

end OMA.GrimmGapH1

open OMA.GrimmGapH1 in
theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro j hj
  interval_cases j
  · simp only [Nat.reduceAdd, n0, n1] <;> decide +kernel
  · simp only [Nat.reduceAdd, n1, n2] <;> decide +kernel
  · simp only [Nat.reduceAdd, n2, n3] <;> decide +kernel
  · simp only [Nat.reduceAdd, n3, n4] <;> decide +kernel
  · simp only [Nat.reduceAdd, n4, n5] <;> decide +kernel
  · simp only [Nat.reduceAdd, n5, n6] <;> decide +kernel
  · simp only [Nat.reduceAdd, n6, n7] <;> decide +kernel
  · simp only [Nat.reduceAdd, n7, n8] <;> decide +kernel
  · simp only [Nat.reduceAdd, n8, n9] <;> decide +kernel
  · simp only [Nat.reduceAdd, n9, n10] <;> decide +kernel
  · simp only [Nat.reduceAdd, n10, n11] <;> decide +kernel
  · simp only [Nat.reduceAdd, n11, n12] <;> decide +kernel
  · simp only [Nat.reduceAdd, n12, n13] <;> decide +kernel
  · simp only [Nat.reduceAdd, n13, n14] <;> decide +kernel
  · simp only [Nat.reduceAdd, n14, n15] <;> decide +kernel
  · simp only [Nat.reduceAdd, n15, n16] <;> decide +kernel
  · simp only [Nat.reduceAdd, n16, n17] <;> decide +kernel
  · simp only [Nat.reduceAdd, n17, n18] <;> decide +kernel
  · simp only [Nat.reduceAdd, n18, n19] <;> decide +kernel
  · simp only [Nat.reduceAdd, n19, n20] <;> decide +kernel
  · simp only [Nat.reduceAdd, n20, n21] <;> decide +kernel
  · simp only [Nat.reduceAdd, n21, n22] <;> decide +kernel
  · simp only [Nat.reduceAdd, n22, n23] <;> decide +kernel
  · simp only [Nat.reduceAdd, n23, n24] <;> decide +kernel
  · simp only [Nat.reduceAdd, n24, n25] <;> decide +kernel
  · simp only [Nat.reduceAdd, n25, n26] <;> decide +kernel
  · simp only [Nat.reduceAdd, n26, n27] <;> decide +kernel
  · simp only [Nat.reduceAdd, n27, n28] <;> decide +kernel
  · simp only [Nat.reduceAdd, n28, n29] <;> decide +kernel
  · simp only [Nat.reduceAdd, n29, n30] <;> decide +kernel
  · simp only [Nat.reduceAdd, n30, n31] <;> decide +kernel
  · simp only [Nat.reduceAdd, n31, n32] <;> decide +kernel
  · simp only [Nat.reduceAdd, n32, n33] <;> decide +kernel
  · simp only [Nat.reduceAdd, n33, n34] <;> decide +kernel
  · simp only [Nat.reduceAdd, n34, n35] <;> decide +kernel
  · simp only [Nat.reduceAdd, n35, n36] <;> decide +kernel
  · simp only [Nat.reduceAdd, n36, n37] <;> decide +kernel
  · simp only [Nat.reduceAdd, n37, n38] <;> decide +kernel
  · simp only [Nat.reduceAdd, n38, n39] <;> decide +kernel
  · simp only [Nat.reduceAdd, n39, n40] <;> decide +kernel
  · simp only [Nat.reduceAdd, n40, n41] <;> decide +kernel
  · simp only [Nat.reduceAdd, n41, n42] <;> decide +kernel
  · simp only [Nat.reduceAdd, n42, n43] <;> decide +kernel
  · simp only [Nat.reduceAdd, n43, n44] <;> decide +kernel
  · simp only [Nat.reduceAdd, n44, n45] <;> decide +kernel
  · simp only [Nat.reduceAdd, n45, n46] <;> decide +kernel
  · simp only [Nat.reduceAdd, n46, n47] <;> decide +kernel
  · simp only [Nat.reduceAdd, n47, n48] <;> decide +kernel
  · simp only [Nat.reduceAdd, n48, n49] <;> decide +kernel
  · simp only [Nat.reduceAdd, n49, n50] <;> decide +kernel
  · simp only [Nat.reduceAdd, n50, n51] <;> decide +kernel
  · simp only [Nat.reduceAdd, n51, n52] <;> decide +kernel
  · simp only [Nat.reduceAdd, n52, n53] <;> decide +kernel
  · simp only [Nat.reduceAdd, n53, n54] <;> decide +kernel
  · simp only [Nat.reduceAdd, n54, n55] <;> decide +kernel
  · simp only [Nat.reduceAdd, n55, n56] <;> decide +kernel
  · simp only [Nat.reduceAdd, n56, n57] <;> decide +kernel
  · simp only [Nat.reduceAdd, n57, n58] <;> decide +kernel
  · simp only [Nat.reduceAdd, n58, n59] <;> decide +kernel
  · simp only [Nat.reduceAdd, n59, n60] <;> decide +kernel
  · simp only [Nat.reduceAdd, n60, n61] <;> decide +kernel
  · simp only [Nat.reduceAdd, n61, n62] <;> decide +kernel
  · simp only [Nat.reduceAdd, n62, n63] <;> decide +kernel
  · simp only [Nat.reduceAdd, n63, n64] <;> decide +kernel
  · simp only [Nat.reduceAdd, n64, n65] <;> decide +kernel
  · simp only [Nat.reduceAdd, n65, n66] <;> decide +kernel
  · simp only [Nat.reduceAdd, n66, n67] <;> decide +kernel
  · simp only [Nat.reduceAdd, n67, n68] <;> decide +kernel
  · simp only [Nat.reduceAdd, n68, n69] <;> decide +kernel
  · simp only [Nat.reduceAdd, n69, n70] <;> decide +kernel
  · simp only [Nat.reduceAdd, n70, n71] <;> decide +kernel
  · simp only [Nat.reduceAdd, n71, n72] <;> decide +kernel
  · simp only [Nat.reduceAdd, n72, n73] <;> decide +kernel
  · simp only [Nat.reduceAdd, n73, n74] <;> decide +kernel
  · simp only [Nat.reduceAdd, n74, n75] <;> decide +kernel
  · simp only [Nat.reduceAdd, n75, n76] <;> decide +kernel
  · simp only [Nat.reduceAdd, n76, n77] <;> decide +kernel
  · simp only [Nat.reduceAdd, n77, n78] <;> decide +kernel
  · simp only [Nat.reduceAdd, n78, n79] <;> decide +kernel
  · simp only [Nat.reduceAdd, n79, n80] <;> decide +kernel
  · simp only [Nat.reduceAdd, n80, n81] <;> decide +kernel
  · simp only [Nat.reduceAdd, n81, n82] <;> decide +kernel
  · simp only [Nat.reduceAdd, n82, n83] <;> decide +kernel
  · simp only [Nat.reduceAdd, n83, n84] <;> decide +kernel
  · simp only [Nat.reduceAdd, n84, n85] <;> decide +kernel
  · simp only [Nat.reduceAdd, n85, n86] <;> decide +kernel
  · simp only [Nat.reduceAdd, n86, n87] <;> decide +kernel
  · simp only [Nat.reduceAdd, n87, n88] <;> decide +kernel
  · simp only [Nat.reduceAdd, n88, n89] <;> decide +kernel
  · simp only [Nat.reduceAdd, n89, n90] <;> decide +kernel
  · simp only [Nat.reduceAdd, n90, n91] <;> decide +kernel
  · simp only [Nat.reduceAdd, n91, n92] <;> decide +kernel
  · simp only [Nat.reduceAdd, n92, n93] <;> decide +kernel
  · simp only [Nat.reduceAdd, n93, n94] <;> decide +kernel
  · simp only [Nat.reduceAdd, n94, n95] <;> decide +kernel
  · simp only [Nat.reduceAdd, n95, n96] <;> decide +kernel
  · simp only [Nat.reduceAdd, n96, n97] <;> decide +kernel
  · simp only [Nat.reduceAdd, n97, n98] <;> decide +kernel
  · simp only [Nat.reduceAdd, n98, n99] <;> decide +kernel
  · simp only [Nat.reduceAdd, n99, n100] <;> decide +kernel
  · simp only [Nat.reduceAdd, n100, n101] <;> decide +kernel
  · simp only [Nat.reduceAdd, n101, n102] <;> decide +kernel
  · simp only [Nat.reduceAdd, n102, n103] <;> decide +kernel
  · simp only [Nat.reduceAdd, n103, n104] <;> decide +kernel
  · simp only [Nat.reduceAdd, n104, n105] <;> decide +kernel
  · simp only [Nat.reduceAdd, n105, n106] <;> decide +kernel
  · simp only [Nat.reduceAdd, n106, n107] <;> decide +kernel
  · simp only [Nat.reduceAdd, n107, n108] <;> decide +kernel
  · simp only [Nat.reduceAdd, n108, n109] <;> decide +kernel
  · simp only [Nat.reduceAdd, n109, n110] <;> decide +kernel
  · simp only [Nat.reduceAdd, n110, n111] <;> decide +kernel
  · simp only [Nat.reduceAdd, n111, n112] <;> decide +kernel
  · simp only [Nat.reduceAdd, n112, n113] <;> decide +kernel
  · simp only [Nat.reduceAdd, n113, n114] <;> decide +kernel
  · simp only [Nat.reduceAdd, n114, n115] <;> decide +kernel
  · simp only [Nat.reduceAdd, n115, n116] <;> decide +kernel
  · simp only [Nat.reduceAdd, n116, n117] <;> decide +kernel
  · simp only [Nat.reduceAdd, n117, n118] <;> decide +kernel
  · simp only [Nat.reduceAdd, n118, n119] <;> decide +kernel
  · simp only [Nat.reduceAdd, n119, n120] <;> decide +kernel
  · simp only [Nat.reduceAdd, n120, n121] <;> decide +kernel
  · simp only [Nat.reduceAdd, n121, n122] <;> decide +kernel
  · simp only [Nat.reduceAdd, n122, n123] <;> decide +kernel
  · simp only [Nat.reduceAdd, n123, n124] <;> decide +kernel
  · simp only [Nat.reduceAdd, n124, n125] <;> decide +kernel
  · simp only [Nat.reduceAdd, n125, n126] <;> decide +kernel
  · simp only [Nat.reduceAdd, n126, n127] <;> decide +kernel
  · simp only [Nat.reduceAdd, n127, n128] <;> decide +kernel
  · simp only [Nat.reduceAdd, n128, n129] <;> decide +kernel
  · simp only [Nat.reduceAdd, n129, n130] <;> decide +kernel
  · simp only [Nat.reduceAdd, n130, n131] <;> decide +kernel
  · simp only [Nat.reduceAdd, n131, n132] <;> decide +kernel
  · simp only [Nat.reduceAdd, n132, n133] <;> decide +kernel
  · simp only [Nat.reduceAdd, n133, n134] <;> decide +kernel
  · simp only [Nat.reduceAdd, n134, n135] <;> decide +kernel
  · simp only [Nat.reduceAdd, n135, n136] <;> decide +kernel
  · simp only [Nat.reduceAdd, n136, n137] <;> decide +kernel
  · simp only [Nat.reduceAdd, n137, n138] <;> decide +kernel
  · simp only [Nat.reduceAdd, n138, n139] <;> decide +kernel
  · simp only [Nat.reduceAdd, n139, n140] <;> decide +kernel
  · simp only [Nat.reduceAdd, n140, n141] <;> decide +kernel
  · simp only [Nat.reduceAdd, n141, n142] <;> decide +kernel
  · simp only [Nat.reduceAdd, n142, n143] <;> decide +kernel
  · simp only [Nat.reduceAdd, n143, n144] <;> decide +kernel
  · simp only [Nat.reduceAdd, n144, n145] <;> decide +kernel
  · simp only [Nat.reduceAdd, n145, n146] <;> decide +kernel
  · simp only [Nat.reduceAdd, n146, n147] <;> decide +kernel
  · simp only [Nat.reduceAdd, n147, n148] <;> decide +kernel
  · simp only [Nat.reduceAdd, n148, n149] <;> decide +kernel
  · simp only [Nat.reduceAdd, n149, n150] <;> decide +kernel
  · simp only [Nat.reduceAdd, n150, n151] <;> decide +kernel
