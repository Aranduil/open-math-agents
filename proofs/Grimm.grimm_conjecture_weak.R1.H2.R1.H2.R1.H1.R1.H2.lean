import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H1_R1

-- Credit: @s618392
-- The first primes are pinned down through `Nat.count`: count Prime p_(j+1) = count Prime p_j + 1,
-- with the window [p_j, p_(j+1)) checked by the kernel, and `Nat.nth_count` turns this into
-- nth Prime j = p_j. Each case is then a concrete inequality.

namespace OMA.GrimmGapH2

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

theorem c152 : Nat.count Nat.Prime 883 = 152 := by
  rw [show (883 : ℕ) = 881 + 2 from rfl, Nat.count_add, c151]
  have : Nat.count (fun k => Nat.Prime (881 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c153 : Nat.count Nat.Prime 887 = 153 := by
  rw [show (887 : ℕ) = 883 + 4 from rfl, Nat.count_add, c152]
  have : Nat.count (fun k => Nat.Prime (883 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c154 : Nat.count Nat.Prime 907 = 154 := by
  rw [show (907 : ℕ) = 887 + 20 from rfl, Nat.count_add, c153]
  have : Nat.count (fun k => Nat.Prime (887 + k)) 20 = 1 := by decide +kernel
  rw [this]

theorem c155 : Nat.count Nat.Prime 911 = 155 := by
  rw [show (911 : ℕ) = 907 + 4 from rfl, Nat.count_add, c154]
  have : Nat.count (fun k => Nat.Prime (907 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c156 : Nat.count Nat.Prime 919 = 156 := by
  rw [show (919 : ℕ) = 911 + 8 from rfl, Nat.count_add, c155]
  have : Nat.count (fun k => Nat.Prime (911 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c157 : Nat.count Nat.Prime 929 = 157 := by
  rw [show (929 : ℕ) = 919 + 10 from rfl, Nat.count_add, c156]
  have : Nat.count (fun k => Nat.Prime (919 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c158 : Nat.count Nat.Prime 937 = 158 := by
  rw [show (937 : ℕ) = 929 + 8 from rfl, Nat.count_add, c157]
  have : Nat.count (fun k => Nat.Prime (929 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c159 : Nat.count Nat.Prime 941 = 159 := by
  rw [show (941 : ℕ) = 937 + 4 from rfl, Nat.count_add, c158]
  have : Nat.count (fun k => Nat.Prime (937 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c160 : Nat.count Nat.Prime 947 = 160 := by
  rw [show (947 : ℕ) = 941 + 6 from rfl, Nat.count_add, c159]
  have : Nat.count (fun k => Nat.Prime (941 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c161 : Nat.count Nat.Prime 953 = 161 := by
  rw [show (953 : ℕ) = 947 + 6 from rfl, Nat.count_add, c160]
  have : Nat.count (fun k => Nat.Prime (947 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c162 : Nat.count Nat.Prime 967 = 162 := by
  rw [show (967 : ℕ) = 953 + 14 from rfl, Nat.count_add, c161]
  have : Nat.count (fun k => Nat.Prime (953 + k)) 14 = 1 := by decide +kernel
  rw [this]

theorem c163 : Nat.count Nat.Prime 971 = 163 := by
  rw [show (971 : ℕ) = 967 + 4 from rfl, Nat.count_add, c162]
  have : Nat.count (fun k => Nat.Prime (967 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c164 : Nat.count Nat.Prime 977 = 164 := by
  rw [show (977 : ℕ) = 971 + 6 from rfl, Nat.count_add, c163]
  have : Nat.count (fun k => Nat.Prime (971 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c165 : Nat.count Nat.Prime 983 = 165 := by
  rw [show (983 : ℕ) = 977 + 6 from rfl, Nat.count_add, c164]
  have : Nat.count (fun k => Nat.Prime (977 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c166 : Nat.count Nat.Prime 991 = 166 := by
  rw [show (991 : ℕ) = 983 + 8 from rfl, Nat.count_add, c165]
  have : Nat.count (fun k => Nat.Prime (983 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c167 : Nat.count Nat.Prime 997 = 167 := by
  rw [show (997 : ℕ) = 991 + 6 from rfl, Nat.count_add, c166]
  have : Nat.count (fun k => Nat.Prime (991 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c168 : Nat.count Nat.Prime 1009 = 168 := by
  rw [show (1009 : ℕ) = 997 + 12 from rfl, Nat.count_add, c167]
  have : Nat.count (fun k => Nat.Prime (997 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c169 : Nat.count Nat.Prime 1013 = 169 := by
  rw [show (1013 : ℕ) = 1009 + 4 from rfl, Nat.count_add, c168]
  have : Nat.count (fun k => Nat.Prime (1009 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c170 : Nat.count Nat.Prime 1019 = 170 := by
  rw [show (1019 : ℕ) = 1013 + 6 from rfl, Nat.count_add, c169]
  have : Nat.count (fun k => Nat.Prime (1013 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c171 : Nat.count Nat.Prime 1021 = 171 := by
  rw [show (1021 : ℕ) = 1019 + 2 from rfl, Nat.count_add, c170]
  have : Nat.count (fun k => Nat.Prime (1019 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c172 : Nat.count Nat.Prime 1031 = 172 := by
  rw [show (1031 : ℕ) = 1021 + 10 from rfl, Nat.count_add, c171]
  have : Nat.count (fun k => Nat.Prime (1021 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c173 : Nat.count Nat.Prime 1033 = 173 := by
  rw [show (1033 : ℕ) = 1031 + 2 from rfl, Nat.count_add, c172]
  have : Nat.count (fun k => Nat.Prime (1031 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c174 : Nat.count Nat.Prime 1039 = 174 := by
  rw [show (1039 : ℕ) = 1033 + 6 from rfl, Nat.count_add, c173]
  have : Nat.count (fun k => Nat.Prime (1033 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c175 : Nat.count Nat.Prime 1049 = 175 := by
  rw [show (1049 : ℕ) = 1039 + 10 from rfl, Nat.count_add, c174]
  have : Nat.count (fun k => Nat.Prime (1039 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c176 : Nat.count Nat.Prime 1051 = 176 := by
  rw [show (1051 : ℕ) = 1049 + 2 from rfl, Nat.count_add, c175]
  have : Nat.count (fun k => Nat.Prime (1049 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c177 : Nat.count Nat.Prime 1061 = 177 := by
  rw [show (1061 : ℕ) = 1051 + 10 from rfl, Nat.count_add, c176]
  have : Nat.count (fun k => Nat.Prime (1051 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c178 : Nat.count Nat.Prime 1063 = 178 := by
  rw [show (1063 : ℕ) = 1061 + 2 from rfl, Nat.count_add, c177]
  have : Nat.count (fun k => Nat.Prime (1061 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c179 : Nat.count Nat.Prime 1069 = 179 := by
  rw [show (1069 : ℕ) = 1063 + 6 from rfl, Nat.count_add, c178]
  have : Nat.count (fun k => Nat.Prime (1063 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c180 : Nat.count Nat.Prime 1087 = 180 := by
  rw [show (1087 : ℕ) = 1069 + 18 from rfl, Nat.count_add, c179]
  have : Nat.count (fun k => Nat.Prime (1069 + k)) 18 = 1 := by decide +kernel
  rw [this]

theorem c181 : Nat.count Nat.Prime 1091 = 181 := by
  rw [show (1091 : ℕ) = 1087 + 4 from rfl, Nat.count_add, c180]
  have : Nat.count (fun k => Nat.Prime (1087 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c182 : Nat.count Nat.Prime 1093 = 182 := by
  rw [show (1093 : ℕ) = 1091 + 2 from rfl, Nat.count_add, c181]
  have : Nat.count (fun k => Nat.Prime (1091 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c183 : Nat.count Nat.Prime 1097 = 183 := by
  rw [show (1097 : ℕ) = 1093 + 4 from rfl, Nat.count_add, c182]
  have : Nat.count (fun k => Nat.Prime (1093 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c184 : Nat.count Nat.Prime 1103 = 184 := by
  rw [show (1103 : ℕ) = 1097 + 6 from rfl, Nat.count_add, c183]
  have : Nat.count (fun k => Nat.Prime (1097 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c185 : Nat.count Nat.Prime 1109 = 185 := by
  rw [show (1109 : ℕ) = 1103 + 6 from rfl, Nat.count_add, c184]
  have : Nat.count (fun k => Nat.Prime (1103 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c186 : Nat.count Nat.Prime 1117 = 186 := by
  rw [show (1117 : ℕ) = 1109 + 8 from rfl, Nat.count_add, c185]
  have : Nat.count (fun k => Nat.Prime (1109 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c187 : Nat.count Nat.Prime 1123 = 187 := by
  rw [show (1123 : ℕ) = 1117 + 6 from rfl, Nat.count_add, c186]
  have : Nat.count (fun k => Nat.Prime (1117 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c188 : Nat.count Nat.Prime 1129 = 188 := by
  rw [show (1129 : ℕ) = 1123 + 6 from rfl, Nat.count_add, c187]
  have : Nat.count (fun k => Nat.Prime (1123 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c189 : Nat.count Nat.Prime 1151 = 189 := by
  rw [show (1151 : ℕ) = 1129 + 22 from rfl, Nat.count_add, c188]
  have : Nat.count (fun k => Nat.Prime (1129 + k)) 22 = 1 := by decide +kernel
  rw [this]

theorem c190 : Nat.count Nat.Prime 1153 = 190 := by
  rw [show (1153 : ℕ) = 1151 + 2 from rfl, Nat.count_add, c189]
  have : Nat.count (fun k => Nat.Prime (1151 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c191 : Nat.count Nat.Prime 1163 = 191 := by
  rw [show (1163 : ℕ) = 1153 + 10 from rfl, Nat.count_add, c190]
  have : Nat.count (fun k => Nat.Prime (1153 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c192 : Nat.count Nat.Prime 1171 = 192 := by
  rw [show (1171 : ℕ) = 1163 + 8 from rfl, Nat.count_add, c191]
  have : Nat.count (fun k => Nat.Prime (1163 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c193 : Nat.count Nat.Prime 1181 = 193 := by
  rw [show (1181 : ℕ) = 1171 + 10 from rfl, Nat.count_add, c192]
  have : Nat.count (fun k => Nat.Prime (1171 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c194 : Nat.count Nat.Prime 1187 = 194 := by
  rw [show (1187 : ℕ) = 1181 + 6 from rfl, Nat.count_add, c193]
  have : Nat.count (fun k => Nat.Prime (1181 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c195 : Nat.count Nat.Prime 1193 = 195 := by
  rw [show (1193 : ℕ) = 1187 + 6 from rfl, Nat.count_add, c194]
  have : Nat.count (fun k => Nat.Prime (1187 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c196 : Nat.count Nat.Prime 1201 = 196 := by
  rw [show (1201 : ℕ) = 1193 + 8 from rfl, Nat.count_add, c195]
  have : Nat.count (fun k => Nat.Prime (1193 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c197 : Nat.count Nat.Prime 1213 = 197 := by
  rw [show (1213 : ℕ) = 1201 + 12 from rfl, Nat.count_add, c196]
  have : Nat.count (fun k => Nat.Prime (1201 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c198 : Nat.count Nat.Prime 1217 = 198 := by
  rw [show (1217 : ℕ) = 1213 + 4 from rfl, Nat.count_add, c197]
  have : Nat.count (fun k => Nat.Prime (1213 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c199 : Nat.count Nat.Prime 1223 = 199 := by
  rw [show (1223 : ℕ) = 1217 + 6 from rfl, Nat.count_add, c198]
  have : Nat.count (fun k => Nat.Prime (1217 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c200 : Nat.count Nat.Prime 1229 = 200 := by
  rw [show (1229 : ℕ) = 1223 + 6 from rfl, Nat.count_add, c199]
  have : Nat.count (fun k => Nat.Prime (1223 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c201 : Nat.count Nat.Prime 1231 = 201 := by
  rw [show (1231 : ℕ) = 1229 + 2 from rfl, Nat.count_add, c200]
  have : Nat.count (fun k => Nat.Prime (1229 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c202 : Nat.count Nat.Prime 1237 = 202 := by
  rw [show (1237 : ℕ) = 1231 + 6 from rfl, Nat.count_add, c201]
  have : Nat.count (fun k => Nat.Prime (1231 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c203 : Nat.count Nat.Prime 1249 = 203 := by
  rw [show (1249 : ℕ) = 1237 + 12 from rfl, Nat.count_add, c202]
  have : Nat.count (fun k => Nat.Prime (1237 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c204 : Nat.count Nat.Prime 1259 = 204 := by
  rw [show (1259 : ℕ) = 1249 + 10 from rfl, Nat.count_add, c203]
  have : Nat.count (fun k => Nat.Prime (1249 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c205 : Nat.count Nat.Prime 1277 = 205 := by
  rw [show (1277 : ℕ) = 1259 + 18 from rfl, Nat.count_add, c204]
  have : Nat.count (fun k => Nat.Prime (1259 + k)) 18 = 1 := by decide +kernel
  rw [this]

theorem c206 : Nat.count Nat.Prime 1279 = 206 := by
  rw [show (1279 : ℕ) = 1277 + 2 from rfl, Nat.count_add, c205]
  have : Nat.count (fun k => Nat.Prime (1277 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c207 : Nat.count Nat.Prime 1283 = 207 := by
  rw [show (1283 : ℕ) = 1279 + 4 from rfl, Nat.count_add, c206]
  have : Nat.count (fun k => Nat.Prime (1279 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c208 : Nat.count Nat.Prime 1289 = 208 := by
  rw [show (1289 : ℕ) = 1283 + 6 from rfl, Nat.count_add, c207]
  have : Nat.count (fun k => Nat.Prime (1283 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c209 : Nat.count Nat.Prime 1291 = 209 := by
  rw [show (1291 : ℕ) = 1289 + 2 from rfl, Nat.count_add, c208]
  have : Nat.count (fun k => Nat.Prime (1289 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c210 : Nat.count Nat.Prime 1297 = 210 := by
  rw [show (1297 : ℕ) = 1291 + 6 from rfl, Nat.count_add, c209]
  have : Nat.count (fun k => Nat.Prime (1291 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c211 : Nat.count Nat.Prime 1301 = 211 := by
  rw [show (1301 : ℕ) = 1297 + 4 from rfl, Nat.count_add, c210]
  have : Nat.count (fun k => Nat.Prime (1297 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c212 : Nat.count Nat.Prime 1303 = 212 := by
  rw [show (1303 : ℕ) = 1301 + 2 from rfl, Nat.count_add, c211]
  have : Nat.count (fun k => Nat.Prime (1301 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c213 : Nat.count Nat.Prime 1307 = 213 := by
  rw [show (1307 : ℕ) = 1303 + 4 from rfl, Nat.count_add, c212]
  have : Nat.count (fun k => Nat.Prime (1303 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c214 : Nat.count Nat.Prime 1319 = 214 := by
  rw [show (1319 : ℕ) = 1307 + 12 from rfl, Nat.count_add, c213]
  have : Nat.count (fun k => Nat.Prime (1307 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c215 : Nat.count Nat.Prime 1321 = 215 := by
  rw [show (1321 : ℕ) = 1319 + 2 from rfl, Nat.count_add, c214]
  have : Nat.count (fun k => Nat.Prime (1319 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c216 : Nat.count Nat.Prime 1327 = 216 := by
  rw [show (1327 : ℕ) = 1321 + 6 from rfl, Nat.count_add, c215]
  have : Nat.count (fun k => Nat.Prime (1321 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c217 : Nat.count Nat.Prime 1361 = 217 := by
  rw [show (1361 : ℕ) = 1327 + 34 from rfl, Nat.count_add, c216]
  have : Nat.count (fun k => Nat.Prime (1327 + k)) 34 = 1 := by decide +kernel
  rw [this]

theorem c218 : Nat.count Nat.Prime 1367 = 218 := by
  rw [show (1367 : ℕ) = 1361 + 6 from rfl, Nat.count_add, c217]
  have : Nat.count (fun k => Nat.Prime (1361 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c219 : Nat.count Nat.Prime 1373 = 219 := by
  rw [show (1373 : ℕ) = 1367 + 6 from rfl, Nat.count_add, c218]
  have : Nat.count (fun k => Nat.Prime (1367 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c220 : Nat.count Nat.Prime 1381 = 220 := by
  rw [show (1381 : ℕ) = 1373 + 8 from rfl, Nat.count_add, c219]
  have : Nat.count (fun k => Nat.Prime (1373 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c221 : Nat.count Nat.Prime 1399 = 221 := by
  rw [show (1399 : ℕ) = 1381 + 18 from rfl, Nat.count_add, c220]
  have : Nat.count (fun k => Nat.Prime (1381 + k)) 18 = 1 := by decide +kernel
  rw [this]

theorem c222 : Nat.count Nat.Prime 1409 = 222 := by
  rw [show (1409 : ℕ) = 1399 + 10 from rfl, Nat.count_add, c221]
  have : Nat.count (fun k => Nat.Prime (1399 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c223 : Nat.count Nat.Prime 1423 = 223 := by
  rw [show (1423 : ℕ) = 1409 + 14 from rfl, Nat.count_add, c222]
  have : Nat.count (fun k => Nat.Prime (1409 + k)) 14 = 1 := by decide +kernel
  rw [this]

theorem c224 : Nat.count Nat.Prime 1427 = 224 := by
  rw [show (1427 : ℕ) = 1423 + 4 from rfl, Nat.count_add, c223]
  have : Nat.count (fun k => Nat.Prime (1423 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c225 : Nat.count Nat.Prime 1429 = 225 := by
  rw [show (1429 : ℕ) = 1427 + 2 from rfl, Nat.count_add, c224]
  have : Nat.count (fun k => Nat.Prime (1427 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c226 : Nat.count Nat.Prime 1433 = 226 := by
  rw [show (1433 : ℕ) = 1429 + 4 from rfl, Nat.count_add, c225]
  have : Nat.count (fun k => Nat.Prime (1429 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c227 : Nat.count Nat.Prime 1439 = 227 := by
  rw [show (1439 : ℕ) = 1433 + 6 from rfl, Nat.count_add, c226]
  have : Nat.count (fun k => Nat.Prime (1433 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c228 : Nat.count Nat.Prime 1447 = 228 := by
  rw [show (1447 : ℕ) = 1439 + 8 from rfl, Nat.count_add, c227]
  have : Nat.count (fun k => Nat.Prime (1439 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c229 : Nat.count Nat.Prime 1451 = 229 := by
  rw [show (1451 : ℕ) = 1447 + 4 from rfl, Nat.count_add, c228]
  have : Nat.count (fun k => Nat.Prime (1447 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c230 : Nat.count Nat.Prime 1453 = 230 := by
  rw [show (1453 : ℕ) = 1451 + 2 from rfl, Nat.count_add, c229]
  have : Nat.count (fun k => Nat.Prime (1451 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c231 : Nat.count Nat.Prime 1459 = 231 := by
  rw [show (1459 : ℕ) = 1453 + 6 from rfl, Nat.count_add, c230]
  have : Nat.count (fun k => Nat.Prime (1453 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c232 : Nat.count Nat.Prime 1471 = 232 := by
  rw [show (1471 : ℕ) = 1459 + 12 from rfl, Nat.count_add, c231]
  have : Nat.count (fun k => Nat.Prime (1459 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c233 : Nat.count Nat.Prime 1481 = 233 := by
  rw [show (1481 : ℕ) = 1471 + 10 from rfl, Nat.count_add, c232]
  have : Nat.count (fun k => Nat.Prime (1471 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c234 : Nat.count Nat.Prime 1483 = 234 := by
  rw [show (1483 : ℕ) = 1481 + 2 from rfl, Nat.count_add, c233]
  have : Nat.count (fun k => Nat.Prime (1481 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c235 : Nat.count Nat.Prime 1487 = 235 := by
  rw [show (1487 : ℕ) = 1483 + 4 from rfl, Nat.count_add, c234]
  have : Nat.count (fun k => Nat.Prime (1483 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c236 : Nat.count Nat.Prime 1489 = 236 := by
  rw [show (1489 : ℕ) = 1487 + 2 from rfl, Nat.count_add, c235]
  have : Nat.count (fun k => Nat.Prime (1487 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c237 : Nat.count Nat.Prime 1493 = 237 := by
  rw [show (1493 : ℕ) = 1489 + 4 from rfl, Nat.count_add, c236]
  have : Nat.count (fun k => Nat.Prime (1489 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c238 : Nat.count Nat.Prime 1499 = 238 := by
  rw [show (1499 : ℕ) = 1493 + 6 from rfl, Nat.count_add, c237]
  have : Nat.count (fun k => Nat.Prime (1493 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c239 : Nat.count Nat.Prime 1511 = 239 := by
  rw [show (1511 : ℕ) = 1499 + 12 from rfl, Nat.count_add, c238]
  have : Nat.count (fun k => Nat.Prime (1499 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c240 : Nat.count Nat.Prime 1523 = 240 := by
  rw [show (1523 : ℕ) = 1511 + 12 from rfl, Nat.count_add, c239]
  have : Nat.count (fun k => Nat.Prime (1511 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c241 : Nat.count Nat.Prime 1531 = 241 := by
  rw [show (1531 : ℕ) = 1523 + 8 from rfl, Nat.count_add, c240]
  have : Nat.count (fun k => Nat.Prime (1523 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c242 : Nat.count Nat.Prime 1543 = 242 := by
  rw [show (1543 : ℕ) = 1531 + 12 from rfl, Nat.count_add, c241]
  have : Nat.count (fun k => Nat.Prime (1531 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c243 : Nat.count Nat.Prime 1549 = 243 := by
  rw [show (1549 : ℕ) = 1543 + 6 from rfl, Nat.count_add, c242]
  have : Nat.count (fun k => Nat.Prime (1543 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c244 : Nat.count Nat.Prime 1553 = 244 := by
  rw [show (1553 : ℕ) = 1549 + 4 from rfl, Nat.count_add, c243]
  have : Nat.count (fun k => Nat.Prime (1549 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c245 : Nat.count Nat.Prime 1559 = 245 := by
  rw [show (1559 : ℕ) = 1553 + 6 from rfl, Nat.count_add, c244]
  have : Nat.count (fun k => Nat.Prime (1553 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c246 : Nat.count Nat.Prime 1567 = 246 := by
  rw [show (1567 : ℕ) = 1559 + 8 from rfl, Nat.count_add, c245]
  have : Nat.count (fun k => Nat.Prime (1559 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c247 : Nat.count Nat.Prime 1571 = 247 := by
  rw [show (1571 : ℕ) = 1567 + 4 from rfl, Nat.count_add, c246]
  have : Nat.count (fun k => Nat.Prime (1567 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c248 : Nat.count Nat.Prime 1579 = 248 := by
  rw [show (1579 : ℕ) = 1571 + 8 from rfl, Nat.count_add, c247]
  have : Nat.count (fun k => Nat.Prime (1571 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c249 : Nat.count Nat.Prime 1583 = 249 := by
  rw [show (1583 : ℕ) = 1579 + 4 from rfl, Nat.count_add, c248]
  have : Nat.count (fun k => Nat.Prime (1579 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c250 : Nat.count Nat.Prime 1597 = 250 := by
  rw [show (1597 : ℕ) = 1583 + 14 from rfl, Nat.count_add, c249]
  have : Nat.count (fun k => Nat.Prime (1583 + k)) 14 = 1 := by decide +kernel
  rw [this]

theorem c251 : Nat.count Nat.Prime 1601 = 251 := by
  rw [show (1601 : ℕ) = 1597 + 4 from rfl, Nat.count_add, c250]
  have : Nat.count (fun k => Nat.Prime (1597 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c252 : Nat.count Nat.Prime 1607 = 252 := by
  rw [show (1607 : ℕ) = 1601 + 6 from rfl, Nat.count_add, c251]
  have : Nat.count (fun k => Nat.Prime (1601 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c253 : Nat.count Nat.Prime 1609 = 253 := by
  rw [show (1609 : ℕ) = 1607 + 2 from rfl, Nat.count_add, c252]
  have : Nat.count (fun k => Nat.Prime (1607 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c254 : Nat.count Nat.Prime 1613 = 254 := by
  rw [show (1613 : ℕ) = 1609 + 4 from rfl, Nat.count_add, c253]
  have : Nat.count (fun k => Nat.Prime (1609 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c255 : Nat.count Nat.Prime 1619 = 255 := by
  rw [show (1619 : ℕ) = 1613 + 6 from rfl, Nat.count_add, c254]
  have : Nat.count (fun k => Nat.Prime (1613 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c256 : Nat.count Nat.Prime 1621 = 256 := by
  rw [show (1621 : ℕ) = 1619 + 2 from rfl, Nat.count_add, c255]
  have : Nat.count (fun k => Nat.Prime (1619 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c257 : Nat.count Nat.Prime 1627 = 257 := by
  rw [show (1627 : ℕ) = 1621 + 6 from rfl, Nat.count_add, c256]
  have : Nat.count (fun k => Nat.Prime (1621 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c258 : Nat.count Nat.Prime 1637 = 258 := by
  rw [show (1637 : ℕ) = 1627 + 10 from rfl, Nat.count_add, c257]
  have : Nat.count (fun k => Nat.Prime (1627 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c259 : Nat.count Nat.Prime 1657 = 259 := by
  rw [show (1657 : ℕ) = 1637 + 20 from rfl, Nat.count_add, c258]
  have : Nat.count (fun k => Nat.Prime (1637 + k)) 20 = 1 := by decide +kernel
  rw [this]

theorem c260 : Nat.count Nat.Prime 1663 = 260 := by
  rw [show (1663 : ℕ) = 1657 + 6 from rfl, Nat.count_add, c259]
  have : Nat.count (fun k => Nat.Prime (1657 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c261 : Nat.count Nat.Prime 1667 = 261 := by
  rw [show (1667 : ℕ) = 1663 + 4 from rfl, Nat.count_add, c260]
  have : Nat.count (fun k => Nat.Prime (1663 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c262 : Nat.count Nat.Prime 1669 = 262 := by
  rw [show (1669 : ℕ) = 1667 + 2 from rfl, Nat.count_add, c261]
  have : Nat.count (fun k => Nat.Prime (1667 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c263 : Nat.count Nat.Prime 1693 = 263 := by
  rw [show (1693 : ℕ) = 1669 + 24 from rfl, Nat.count_add, c262]
  have : Nat.count (fun k => Nat.Prime (1669 + k)) 24 = 1 := by decide +kernel
  rw [this]

theorem c264 : Nat.count Nat.Prime 1697 = 264 := by
  rw [show (1697 : ℕ) = 1693 + 4 from rfl, Nat.count_add, c263]
  have : Nat.count (fun k => Nat.Prime (1693 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c265 : Nat.count Nat.Prime 1699 = 265 := by
  rw [show (1699 : ℕ) = 1697 + 2 from rfl, Nat.count_add, c264]
  have : Nat.count (fun k => Nat.Prime (1697 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c266 : Nat.count Nat.Prime 1709 = 266 := by
  rw [show (1709 : ℕ) = 1699 + 10 from rfl, Nat.count_add, c265]
  have : Nat.count (fun k => Nat.Prime (1699 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c267 : Nat.count Nat.Prime 1721 = 267 := by
  rw [show (1721 : ℕ) = 1709 + 12 from rfl, Nat.count_add, c266]
  have : Nat.count (fun k => Nat.Prime (1709 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c268 : Nat.count Nat.Prime 1723 = 268 := by
  rw [show (1723 : ℕ) = 1721 + 2 from rfl, Nat.count_add, c267]
  have : Nat.count (fun k => Nat.Prime (1721 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c269 : Nat.count Nat.Prime 1733 = 269 := by
  rw [show (1733 : ℕ) = 1723 + 10 from rfl, Nat.count_add, c268]
  have : Nat.count (fun k => Nat.Prime (1723 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c270 : Nat.count Nat.Prime 1741 = 270 := by
  rw [show (1741 : ℕ) = 1733 + 8 from rfl, Nat.count_add, c269]
  have : Nat.count (fun k => Nat.Prime (1733 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c271 : Nat.count Nat.Prime 1747 = 271 := by
  rw [show (1747 : ℕ) = 1741 + 6 from rfl, Nat.count_add, c270]
  have : Nat.count (fun k => Nat.Prime (1741 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c272 : Nat.count Nat.Prime 1753 = 272 := by
  rw [show (1753 : ℕ) = 1747 + 6 from rfl, Nat.count_add, c271]
  have : Nat.count (fun k => Nat.Prime (1747 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c273 : Nat.count Nat.Prime 1759 = 273 := by
  rw [show (1759 : ℕ) = 1753 + 6 from rfl, Nat.count_add, c272]
  have : Nat.count (fun k => Nat.Prime (1753 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c274 : Nat.count Nat.Prime 1777 = 274 := by
  rw [show (1777 : ℕ) = 1759 + 18 from rfl, Nat.count_add, c273]
  have : Nat.count (fun k => Nat.Prime (1759 + k)) 18 = 1 := by decide +kernel
  rw [this]

theorem c275 : Nat.count Nat.Prime 1783 = 275 := by
  rw [show (1783 : ℕ) = 1777 + 6 from rfl, Nat.count_add, c274]
  have : Nat.count (fun k => Nat.Prime (1777 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c276 : Nat.count Nat.Prime 1787 = 276 := by
  rw [show (1787 : ℕ) = 1783 + 4 from rfl, Nat.count_add, c275]
  have : Nat.count (fun k => Nat.Prime (1783 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c277 : Nat.count Nat.Prime 1789 = 277 := by
  rw [show (1789 : ℕ) = 1787 + 2 from rfl, Nat.count_add, c276]
  have : Nat.count (fun k => Nat.Prime (1787 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c278 : Nat.count Nat.Prime 1801 = 278 := by
  rw [show (1801 : ℕ) = 1789 + 12 from rfl, Nat.count_add, c277]
  have : Nat.count (fun k => Nat.Prime (1789 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c279 : Nat.count Nat.Prime 1811 = 279 := by
  rw [show (1811 : ℕ) = 1801 + 10 from rfl, Nat.count_add, c278]
  have : Nat.count (fun k => Nat.Prime (1801 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c280 : Nat.count Nat.Prime 1823 = 280 := by
  rw [show (1823 : ℕ) = 1811 + 12 from rfl, Nat.count_add, c279]
  have : Nat.count (fun k => Nat.Prime (1811 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c281 : Nat.count Nat.Prime 1831 = 281 := by
  rw [show (1831 : ℕ) = 1823 + 8 from rfl, Nat.count_add, c280]
  have : Nat.count (fun k => Nat.Prime (1823 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c282 : Nat.count Nat.Prime 1847 = 282 := by
  rw [show (1847 : ℕ) = 1831 + 16 from rfl, Nat.count_add, c281]
  have : Nat.count (fun k => Nat.Prime (1831 + k)) 16 = 1 := by decide +kernel
  rw [this]

theorem c283 : Nat.count Nat.Prime 1861 = 283 := by
  rw [show (1861 : ℕ) = 1847 + 14 from rfl, Nat.count_add, c282]
  have : Nat.count (fun k => Nat.Prime (1847 + k)) 14 = 1 := by decide +kernel
  rw [this]

theorem c284 : Nat.count Nat.Prime 1867 = 284 := by
  rw [show (1867 : ℕ) = 1861 + 6 from rfl, Nat.count_add, c283]
  have : Nat.count (fun k => Nat.Prime (1861 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c285 : Nat.count Nat.Prime 1871 = 285 := by
  rw [show (1871 : ℕ) = 1867 + 4 from rfl, Nat.count_add, c284]
  have : Nat.count (fun k => Nat.Prime (1867 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c286 : Nat.count Nat.Prime 1873 = 286 := by
  rw [show (1873 : ℕ) = 1871 + 2 from rfl, Nat.count_add, c285]
  have : Nat.count (fun k => Nat.Prime (1871 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c287 : Nat.count Nat.Prime 1877 = 287 := by
  rw [show (1877 : ℕ) = 1873 + 4 from rfl, Nat.count_add, c286]
  have : Nat.count (fun k => Nat.Prime (1873 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem c288 : Nat.count Nat.Prime 1879 = 288 := by
  rw [show (1879 : ℕ) = 1877 + 2 from rfl, Nat.count_add, c287]
  have : Nat.count (fun k => Nat.Prime (1877 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c289 : Nat.count Nat.Prime 1889 = 289 := by
  rw [show (1889 : ℕ) = 1879 + 10 from rfl, Nat.count_add, c288]
  have : Nat.count (fun k => Nat.Prime (1879 + k)) 10 = 1 := by decide +kernel
  rw [this]

theorem c290 : Nat.count Nat.Prime 1901 = 290 := by
  rw [show (1901 : ℕ) = 1889 + 12 from rfl, Nat.count_add, c289]
  have : Nat.count (fun k => Nat.Prime (1889 + k)) 12 = 1 := by decide +kernel
  rw [this]

theorem c291 : Nat.count Nat.Prime 1907 = 291 := by
  rw [show (1907 : ℕ) = 1901 + 6 from rfl, Nat.count_add, c290]
  have : Nat.count (fun k => Nat.Prime (1901 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c292 : Nat.count Nat.Prime 1913 = 292 := by
  rw [show (1913 : ℕ) = 1907 + 6 from rfl, Nat.count_add, c291]
  have : Nat.count (fun k => Nat.Prime (1907 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c293 : Nat.count Nat.Prime 1931 = 293 := by
  rw [show (1931 : ℕ) = 1913 + 18 from rfl, Nat.count_add, c292]
  have : Nat.count (fun k => Nat.Prime (1913 + k)) 18 = 1 := by decide +kernel
  rw [this]

theorem c294 : Nat.count Nat.Prime 1933 = 294 := by
  rw [show (1933 : ℕ) = 1931 + 2 from rfl, Nat.count_add, c293]
  have : Nat.count (fun k => Nat.Prime (1931 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c295 : Nat.count Nat.Prime 1949 = 295 := by
  rw [show (1949 : ℕ) = 1933 + 16 from rfl, Nat.count_add, c294]
  have : Nat.count (fun k => Nat.Prime (1933 + k)) 16 = 1 := by decide +kernel
  rw [this]

theorem c296 : Nat.count Nat.Prime 1951 = 296 := by
  rw [show (1951 : ℕ) = 1949 + 2 from rfl, Nat.count_add, c295]
  have : Nat.count (fun k => Nat.Prime (1949 + k)) 2 = 1 := by decide +kernel
  rw [this]

theorem c297 : Nat.count Nat.Prime 1973 = 297 := by
  rw [show (1973 : ℕ) = 1951 + 22 from rfl, Nat.count_add, c296]
  have : Nat.count (fun k => Nat.Prime (1951 + k)) 22 = 1 := by decide +kernel
  rw [this]

theorem c298 : Nat.count Nat.Prime 1979 = 298 := by
  rw [show (1979 : ℕ) = 1973 + 6 from rfl, Nat.count_add, c297]
  have : Nat.count (fun k => Nat.Prime (1973 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c299 : Nat.count Nat.Prime 1987 = 299 := by
  rw [show (1987 : ℕ) = 1979 + 8 from rfl, Nat.count_add, c298]
  have : Nat.count (fun k => Nat.Prime (1979 + k)) 8 = 1 := by decide +kernel
  rw [this]

theorem c300 : Nat.count Nat.Prime 1993 = 300 := by
  rw [show (1993 : ℕ) = 1987 + 6 from rfl, Nat.count_add, c299]
  have : Nat.count (fun k => Nat.Prime (1987 + k)) 6 = 1 := by decide +kernel
  rw [this]

theorem c301 : Nat.count Nat.Prime 1997 = 301 := by
  rw [show (1997 : ℕ) = 1993 + 4 from rfl, Nat.count_add, c300]
  have : Nat.count (fun k => Nat.Prime (1993 + k)) 4 = 1 := by decide +kernel
  rw [this]

theorem n151 : Nat.nth Nat.Prime 151 = 881 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 881) (by norm_num)
  rwa [c151] at h

theorem n152 : Nat.nth Nat.Prime 152 = 883 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 883) (by norm_num)
  rwa [c152] at h

theorem n153 : Nat.nth Nat.Prime 153 = 887 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 887) (by norm_num)
  rwa [c153] at h

theorem n154 : Nat.nth Nat.Prime 154 = 907 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 907) (by norm_num)
  rwa [c154] at h

theorem n155 : Nat.nth Nat.Prime 155 = 911 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 911) (by norm_num)
  rwa [c155] at h

theorem n156 : Nat.nth Nat.Prime 156 = 919 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 919) (by norm_num)
  rwa [c156] at h

theorem n157 : Nat.nth Nat.Prime 157 = 929 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 929) (by norm_num)
  rwa [c157] at h

theorem n158 : Nat.nth Nat.Prime 158 = 937 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 937) (by norm_num)
  rwa [c158] at h

theorem n159 : Nat.nth Nat.Prime 159 = 941 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 941) (by norm_num)
  rwa [c159] at h

theorem n160 : Nat.nth Nat.Prime 160 = 947 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 947) (by norm_num)
  rwa [c160] at h

theorem n161 : Nat.nth Nat.Prime 161 = 953 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 953) (by norm_num)
  rwa [c161] at h

theorem n162 : Nat.nth Nat.Prime 162 = 967 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 967) (by norm_num)
  rwa [c162] at h

theorem n163 : Nat.nth Nat.Prime 163 = 971 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 971) (by norm_num)
  rwa [c163] at h

theorem n164 : Nat.nth Nat.Prime 164 = 977 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 977) (by norm_num)
  rwa [c164] at h

theorem n165 : Nat.nth Nat.Prime 165 = 983 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 983) (by norm_num)
  rwa [c165] at h

theorem n166 : Nat.nth Nat.Prime 166 = 991 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 991) (by norm_num)
  rwa [c166] at h

theorem n167 : Nat.nth Nat.Prime 167 = 997 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 997) (by norm_num)
  rwa [c167] at h

theorem n168 : Nat.nth Nat.Prime 168 = 1009 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1009) (by norm_num)
  rwa [c168] at h

theorem n169 : Nat.nth Nat.Prime 169 = 1013 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1013) (by norm_num)
  rwa [c169] at h

theorem n170 : Nat.nth Nat.Prime 170 = 1019 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1019) (by norm_num)
  rwa [c170] at h

theorem n171 : Nat.nth Nat.Prime 171 = 1021 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1021) (by norm_num)
  rwa [c171] at h

theorem n172 : Nat.nth Nat.Prime 172 = 1031 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1031) (by norm_num)
  rwa [c172] at h

theorem n173 : Nat.nth Nat.Prime 173 = 1033 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1033) (by norm_num)
  rwa [c173] at h

theorem n174 : Nat.nth Nat.Prime 174 = 1039 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1039) (by norm_num)
  rwa [c174] at h

theorem n175 : Nat.nth Nat.Prime 175 = 1049 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1049) (by norm_num)
  rwa [c175] at h

theorem n176 : Nat.nth Nat.Prime 176 = 1051 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1051) (by norm_num)
  rwa [c176] at h

theorem n177 : Nat.nth Nat.Prime 177 = 1061 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1061) (by norm_num)
  rwa [c177] at h

theorem n178 : Nat.nth Nat.Prime 178 = 1063 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1063) (by norm_num)
  rwa [c178] at h

theorem n179 : Nat.nth Nat.Prime 179 = 1069 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1069) (by norm_num)
  rwa [c179] at h

theorem n180 : Nat.nth Nat.Prime 180 = 1087 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1087) (by norm_num)
  rwa [c180] at h

theorem n181 : Nat.nth Nat.Prime 181 = 1091 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1091) (by norm_num)
  rwa [c181] at h

theorem n182 : Nat.nth Nat.Prime 182 = 1093 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1093) (by norm_num)
  rwa [c182] at h

theorem n183 : Nat.nth Nat.Prime 183 = 1097 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1097) (by norm_num)
  rwa [c183] at h

theorem n184 : Nat.nth Nat.Prime 184 = 1103 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1103) (by norm_num)
  rwa [c184] at h

theorem n185 : Nat.nth Nat.Prime 185 = 1109 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1109) (by norm_num)
  rwa [c185] at h

theorem n186 : Nat.nth Nat.Prime 186 = 1117 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1117) (by norm_num)
  rwa [c186] at h

theorem n187 : Nat.nth Nat.Prime 187 = 1123 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1123) (by norm_num)
  rwa [c187] at h

theorem n188 : Nat.nth Nat.Prime 188 = 1129 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1129) (by norm_num)
  rwa [c188] at h

theorem n189 : Nat.nth Nat.Prime 189 = 1151 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1151) (by norm_num)
  rwa [c189] at h

theorem n190 : Nat.nth Nat.Prime 190 = 1153 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1153) (by norm_num)
  rwa [c190] at h

theorem n191 : Nat.nth Nat.Prime 191 = 1163 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1163) (by norm_num)
  rwa [c191] at h

theorem n192 : Nat.nth Nat.Prime 192 = 1171 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1171) (by norm_num)
  rwa [c192] at h

theorem n193 : Nat.nth Nat.Prime 193 = 1181 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1181) (by norm_num)
  rwa [c193] at h

theorem n194 : Nat.nth Nat.Prime 194 = 1187 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1187) (by norm_num)
  rwa [c194] at h

theorem n195 : Nat.nth Nat.Prime 195 = 1193 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1193) (by norm_num)
  rwa [c195] at h

theorem n196 : Nat.nth Nat.Prime 196 = 1201 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1201) (by norm_num)
  rwa [c196] at h

theorem n197 : Nat.nth Nat.Prime 197 = 1213 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1213) (by norm_num)
  rwa [c197] at h

theorem n198 : Nat.nth Nat.Prime 198 = 1217 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1217) (by norm_num)
  rwa [c198] at h

theorem n199 : Nat.nth Nat.Prime 199 = 1223 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1223) (by norm_num)
  rwa [c199] at h

theorem n200 : Nat.nth Nat.Prime 200 = 1229 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1229) (by norm_num)
  rwa [c200] at h

theorem n201 : Nat.nth Nat.Prime 201 = 1231 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1231) (by norm_num)
  rwa [c201] at h

theorem n202 : Nat.nth Nat.Prime 202 = 1237 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1237) (by norm_num)
  rwa [c202] at h

theorem n203 : Nat.nth Nat.Prime 203 = 1249 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1249) (by norm_num)
  rwa [c203] at h

theorem n204 : Nat.nth Nat.Prime 204 = 1259 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1259) (by norm_num)
  rwa [c204] at h

theorem n205 : Nat.nth Nat.Prime 205 = 1277 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1277) (by norm_num)
  rwa [c205] at h

theorem n206 : Nat.nth Nat.Prime 206 = 1279 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1279) (by norm_num)
  rwa [c206] at h

theorem n207 : Nat.nth Nat.Prime 207 = 1283 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1283) (by norm_num)
  rwa [c207] at h

theorem n208 : Nat.nth Nat.Prime 208 = 1289 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1289) (by norm_num)
  rwa [c208] at h

theorem n209 : Nat.nth Nat.Prime 209 = 1291 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1291) (by norm_num)
  rwa [c209] at h

theorem n210 : Nat.nth Nat.Prime 210 = 1297 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1297) (by norm_num)
  rwa [c210] at h

theorem n211 : Nat.nth Nat.Prime 211 = 1301 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1301) (by norm_num)
  rwa [c211] at h

theorem n212 : Nat.nth Nat.Prime 212 = 1303 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1303) (by norm_num)
  rwa [c212] at h

theorem n213 : Nat.nth Nat.Prime 213 = 1307 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1307) (by norm_num)
  rwa [c213] at h

theorem n214 : Nat.nth Nat.Prime 214 = 1319 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1319) (by norm_num)
  rwa [c214] at h

theorem n215 : Nat.nth Nat.Prime 215 = 1321 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1321) (by norm_num)
  rwa [c215] at h

theorem n216 : Nat.nth Nat.Prime 216 = 1327 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1327) (by norm_num)
  rwa [c216] at h

theorem n217 : Nat.nth Nat.Prime 217 = 1361 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1361) (by norm_num)
  rwa [c217] at h

theorem n218 : Nat.nth Nat.Prime 218 = 1367 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1367) (by norm_num)
  rwa [c218] at h

theorem n219 : Nat.nth Nat.Prime 219 = 1373 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1373) (by norm_num)
  rwa [c219] at h

theorem n220 : Nat.nth Nat.Prime 220 = 1381 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1381) (by norm_num)
  rwa [c220] at h

theorem n221 : Nat.nth Nat.Prime 221 = 1399 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1399) (by norm_num)
  rwa [c221] at h

theorem n222 : Nat.nth Nat.Prime 222 = 1409 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1409) (by norm_num)
  rwa [c222] at h

theorem n223 : Nat.nth Nat.Prime 223 = 1423 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1423) (by norm_num)
  rwa [c223] at h

theorem n224 : Nat.nth Nat.Prime 224 = 1427 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1427) (by norm_num)
  rwa [c224] at h

theorem n225 : Nat.nth Nat.Prime 225 = 1429 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1429) (by norm_num)
  rwa [c225] at h

theorem n226 : Nat.nth Nat.Prime 226 = 1433 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1433) (by norm_num)
  rwa [c226] at h

theorem n227 : Nat.nth Nat.Prime 227 = 1439 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1439) (by norm_num)
  rwa [c227] at h

theorem n228 : Nat.nth Nat.Prime 228 = 1447 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1447) (by norm_num)
  rwa [c228] at h

theorem n229 : Nat.nth Nat.Prime 229 = 1451 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1451) (by norm_num)
  rwa [c229] at h

theorem n230 : Nat.nth Nat.Prime 230 = 1453 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1453) (by norm_num)
  rwa [c230] at h

theorem n231 : Nat.nth Nat.Prime 231 = 1459 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1459) (by norm_num)
  rwa [c231] at h

theorem n232 : Nat.nth Nat.Prime 232 = 1471 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1471) (by norm_num)
  rwa [c232] at h

theorem n233 : Nat.nth Nat.Prime 233 = 1481 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1481) (by norm_num)
  rwa [c233] at h

theorem n234 : Nat.nth Nat.Prime 234 = 1483 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1483) (by norm_num)
  rwa [c234] at h

theorem n235 : Nat.nth Nat.Prime 235 = 1487 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1487) (by norm_num)
  rwa [c235] at h

theorem n236 : Nat.nth Nat.Prime 236 = 1489 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1489) (by norm_num)
  rwa [c236] at h

theorem n237 : Nat.nth Nat.Prime 237 = 1493 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1493) (by norm_num)
  rwa [c237] at h

theorem n238 : Nat.nth Nat.Prime 238 = 1499 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1499) (by norm_num)
  rwa [c238] at h

theorem n239 : Nat.nth Nat.Prime 239 = 1511 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1511) (by norm_num)
  rwa [c239] at h

theorem n240 : Nat.nth Nat.Prime 240 = 1523 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1523) (by norm_num)
  rwa [c240] at h

theorem n241 : Nat.nth Nat.Prime 241 = 1531 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1531) (by norm_num)
  rwa [c241] at h

theorem n242 : Nat.nth Nat.Prime 242 = 1543 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1543) (by norm_num)
  rwa [c242] at h

theorem n243 : Nat.nth Nat.Prime 243 = 1549 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1549) (by norm_num)
  rwa [c243] at h

theorem n244 : Nat.nth Nat.Prime 244 = 1553 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1553) (by norm_num)
  rwa [c244] at h

theorem n245 : Nat.nth Nat.Prime 245 = 1559 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1559) (by norm_num)
  rwa [c245] at h

theorem n246 : Nat.nth Nat.Prime 246 = 1567 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1567) (by norm_num)
  rwa [c246] at h

theorem n247 : Nat.nth Nat.Prime 247 = 1571 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1571) (by norm_num)
  rwa [c247] at h

theorem n248 : Nat.nth Nat.Prime 248 = 1579 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1579) (by norm_num)
  rwa [c248] at h

theorem n249 : Nat.nth Nat.Prime 249 = 1583 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1583) (by norm_num)
  rwa [c249] at h

theorem n250 : Nat.nth Nat.Prime 250 = 1597 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1597) (by norm_num)
  rwa [c250] at h

theorem n251 : Nat.nth Nat.Prime 251 = 1601 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1601) (by norm_num)
  rwa [c251] at h

theorem n252 : Nat.nth Nat.Prime 252 = 1607 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1607) (by norm_num)
  rwa [c252] at h

theorem n253 : Nat.nth Nat.Prime 253 = 1609 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1609) (by norm_num)
  rwa [c253] at h

theorem n254 : Nat.nth Nat.Prime 254 = 1613 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1613) (by norm_num)
  rwa [c254] at h

theorem n255 : Nat.nth Nat.Prime 255 = 1619 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1619) (by norm_num)
  rwa [c255] at h

theorem n256 : Nat.nth Nat.Prime 256 = 1621 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1621) (by norm_num)
  rwa [c256] at h

theorem n257 : Nat.nth Nat.Prime 257 = 1627 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1627) (by norm_num)
  rwa [c257] at h

theorem n258 : Nat.nth Nat.Prime 258 = 1637 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1637) (by norm_num)
  rwa [c258] at h

theorem n259 : Nat.nth Nat.Prime 259 = 1657 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1657) (by norm_num)
  rwa [c259] at h

theorem n260 : Nat.nth Nat.Prime 260 = 1663 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1663) (by norm_num)
  rwa [c260] at h

theorem n261 : Nat.nth Nat.Prime 261 = 1667 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1667) (by norm_num)
  rwa [c261] at h

theorem n262 : Nat.nth Nat.Prime 262 = 1669 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1669) (by norm_num)
  rwa [c262] at h

theorem n263 : Nat.nth Nat.Prime 263 = 1693 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1693) (by norm_num)
  rwa [c263] at h

theorem n264 : Nat.nth Nat.Prime 264 = 1697 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1697) (by norm_num)
  rwa [c264] at h

theorem n265 : Nat.nth Nat.Prime 265 = 1699 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1699) (by norm_num)
  rwa [c265] at h

theorem n266 : Nat.nth Nat.Prime 266 = 1709 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1709) (by norm_num)
  rwa [c266] at h

theorem n267 : Nat.nth Nat.Prime 267 = 1721 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1721) (by norm_num)
  rwa [c267] at h

theorem n268 : Nat.nth Nat.Prime 268 = 1723 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1723) (by norm_num)
  rwa [c268] at h

theorem n269 : Nat.nth Nat.Prime 269 = 1733 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1733) (by norm_num)
  rwa [c269] at h

theorem n270 : Nat.nth Nat.Prime 270 = 1741 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1741) (by norm_num)
  rwa [c270] at h

theorem n271 : Nat.nth Nat.Prime 271 = 1747 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1747) (by norm_num)
  rwa [c271] at h

theorem n272 : Nat.nth Nat.Prime 272 = 1753 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1753) (by norm_num)
  rwa [c272] at h

theorem n273 : Nat.nth Nat.Prime 273 = 1759 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1759) (by norm_num)
  rwa [c273] at h

theorem n274 : Nat.nth Nat.Prime 274 = 1777 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1777) (by norm_num)
  rwa [c274] at h

theorem n275 : Nat.nth Nat.Prime 275 = 1783 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1783) (by norm_num)
  rwa [c275] at h

theorem n276 : Nat.nth Nat.Prime 276 = 1787 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1787) (by norm_num)
  rwa [c276] at h

theorem n277 : Nat.nth Nat.Prime 277 = 1789 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1789) (by norm_num)
  rwa [c277] at h

theorem n278 : Nat.nth Nat.Prime 278 = 1801 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1801) (by norm_num)
  rwa [c278] at h

theorem n279 : Nat.nth Nat.Prime 279 = 1811 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1811) (by norm_num)
  rwa [c279] at h

theorem n280 : Nat.nth Nat.Prime 280 = 1823 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1823) (by norm_num)
  rwa [c280] at h

theorem n281 : Nat.nth Nat.Prime 281 = 1831 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1831) (by norm_num)
  rwa [c281] at h

theorem n282 : Nat.nth Nat.Prime 282 = 1847 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1847) (by norm_num)
  rwa [c282] at h

theorem n283 : Nat.nth Nat.Prime 283 = 1861 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1861) (by norm_num)
  rwa [c283] at h

theorem n284 : Nat.nth Nat.Prime 284 = 1867 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1867) (by norm_num)
  rwa [c284] at h

theorem n285 : Nat.nth Nat.Prime 285 = 1871 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1871) (by norm_num)
  rwa [c285] at h

theorem n286 : Nat.nth Nat.Prime 286 = 1873 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1873) (by norm_num)
  rwa [c286] at h

theorem n287 : Nat.nth Nat.Prime 287 = 1877 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1877) (by norm_num)
  rwa [c287] at h

theorem n288 : Nat.nth Nat.Prime 288 = 1879 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1879) (by norm_num)
  rwa [c288] at h

theorem n289 : Nat.nth Nat.Prime 289 = 1889 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1889) (by norm_num)
  rwa [c289] at h

theorem n290 : Nat.nth Nat.Prime 290 = 1901 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1901) (by norm_num)
  rwa [c290] at h

theorem n291 : Nat.nth Nat.Prime 291 = 1907 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1907) (by norm_num)
  rwa [c291] at h

theorem n292 : Nat.nth Nat.Prime 292 = 1913 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1913) (by norm_num)
  rwa [c292] at h

theorem n293 : Nat.nth Nat.Prime 293 = 1931 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1931) (by norm_num)
  rwa [c293] at h

theorem n294 : Nat.nth Nat.Prime 294 = 1933 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1933) (by norm_num)
  rwa [c294] at h

theorem n295 : Nat.nth Nat.Prime 295 = 1949 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1949) (by norm_num)
  rwa [c295] at h

theorem n296 : Nat.nth Nat.Prime 296 = 1951 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1951) (by norm_num)
  rwa [c296] at h

theorem n297 : Nat.nth Nat.Prime 297 = 1973 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1973) (by norm_num)
  rwa [c297] at h

theorem n298 : Nat.nth Nat.Prime 298 = 1979 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1979) (by norm_num)
  rwa [c298] at h

theorem n299 : Nat.nth Nat.Prime 299 = 1987 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1987) (by norm_num)
  rwa [c299] at h

theorem n300 : Nat.nth Nat.Prime 300 = 1993 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1993) (by norm_num)
  rwa [c300] at h

theorem n301 : Nat.nth Nat.Prime 301 = 1997 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1997) (by norm_num)
  rwa [c301] at h

end OMA.GrimmGapH2

open OMA.GrimmGapH2 in
theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro j hlo hhi
  interval_cases j
  · simp only [Nat.reduceAdd, n151, n152] <;> decide +kernel
  · simp only [Nat.reduceAdd, n152, n153] <;> decide +kernel
  · simp only [Nat.reduceAdd, n153, n154] <;> decide +kernel
  · simp only [Nat.reduceAdd, n154, n155] <;> decide +kernel
  · simp only [Nat.reduceAdd, n155, n156] <;> decide +kernel
  · simp only [Nat.reduceAdd, n156, n157] <;> decide +kernel
  · simp only [Nat.reduceAdd, n157, n158] <;> decide +kernel
  · simp only [Nat.reduceAdd, n158, n159] <;> decide +kernel
  · simp only [Nat.reduceAdd, n159, n160] <;> decide +kernel
  · simp only [Nat.reduceAdd, n160, n161] <;> decide +kernel
  · simp only [Nat.reduceAdd, n161, n162] <;> decide +kernel
  · simp only [Nat.reduceAdd, n162, n163] <;> decide +kernel
  · simp only [Nat.reduceAdd, n163, n164] <;> decide +kernel
  · simp only [Nat.reduceAdd, n164, n165] <;> decide +kernel
  · simp only [Nat.reduceAdd, n165, n166] <;> decide +kernel
  · simp only [Nat.reduceAdd, n166, n167] <;> decide +kernel
  · simp only [Nat.reduceAdd, n167, n168] <;> decide +kernel
  · simp only [Nat.reduceAdd, n168, n169] <;> decide +kernel
  · simp only [Nat.reduceAdd, n169, n170] <;> decide +kernel
  · simp only [Nat.reduceAdd, n170, n171] <;> decide +kernel
  · simp only [Nat.reduceAdd, n171, n172] <;> decide +kernel
  · simp only [Nat.reduceAdd, n172, n173] <;> decide +kernel
  · simp only [Nat.reduceAdd, n173, n174] <;> decide +kernel
  · simp only [Nat.reduceAdd, n174, n175] <;> decide +kernel
  · simp only [Nat.reduceAdd, n175, n176] <;> decide +kernel
  · simp only [Nat.reduceAdd, n176, n177] <;> decide +kernel
  · simp only [Nat.reduceAdd, n177, n178] <;> decide +kernel
  · simp only [Nat.reduceAdd, n178, n179] <;> decide +kernel
  · simp only [Nat.reduceAdd, n179, n180] <;> decide +kernel
  · simp only [Nat.reduceAdd, n180, n181] <;> decide +kernel
  · simp only [Nat.reduceAdd, n181, n182] <;> decide +kernel
  · simp only [Nat.reduceAdd, n182, n183] <;> decide +kernel
  · simp only [Nat.reduceAdd, n183, n184] <;> decide +kernel
  · simp only [Nat.reduceAdd, n184, n185] <;> decide +kernel
  · simp only [Nat.reduceAdd, n185, n186] <;> decide +kernel
  · simp only [Nat.reduceAdd, n186, n187] <;> decide +kernel
  · simp only [Nat.reduceAdd, n187, n188] <;> decide +kernel
  · simp only [Nat.reduceAdd, n188, n189] <;> decide +kernel
  · simp only [Nat.reduceAdd, n189, n190] <;> decide +kernel
  · simp only [Nat.reduceAdd, n190, n191] <;> decide +kernel
  · simp only [Nat.reduceAdd, n191, n192] <;> decide +kernel
  · simp only [Nat.reduceAdd, n192, n193] <;> decide +kernel
  · simp only [Nat.reduceAdd, n193, n194] <;> decide +kernel
  · simp only [Nat.reduceAdd, n194, n195] <;> decide +kernel
  · simp only [Nat.reduceAdd, n195, n196] <;> decide +kernel
  · simp only [Nat.reduceAdd, n196, n197] <;> decide +kernel
  · simp only [Nat.reduceAdd, n197, n198] <;> decide +kernel
  · simp only [Nat.reduceAdd, n198, n199] <;> decide +kernel
  · simp only [Nat.reduceAdd, n199, n200] <;> decide +kernel
  · simp only [Nat.reduceAdd, n200, n201] <;> decide +kernel
  · simp only [Nat.reduceAdd, n201, n202] <;> decide +kernel
  · simp only [Nat.reduceAdd, n202, n203] <;> decide +kernel
  · simp only [Nat.reduceAdd, n203, n204] <;> decide +kernel
  · simp only [Nat.reduceAdd, n204, n205] <;> decide +kernel
  · simp only [Nat.reduceAdd, n205, n206] <;> decide +kernel
  · simp only [Nat.reduceAdd, n206, n207] <;> decide +kernel
  · simp only [Nat.reduceAdd, n207, n208] <;> decide +kernel
  · simp only [Nat.reduceAdd, n208, n209] <;> decide +kernel
  · simp only [Nat.reduceAdd, n209, n210] <;> decide +kernel
  · simp only [Nat.reduceAdd, n210, n211] <;> decide +kernel
  · simp only [Nat.reduceAdd, n211, n212] <;> decide +kernel
  · simp only [Nat.reduceAdd, n212, n213] <;> decide +kernel
  · simp only [Nat.reduceAdd, n213, n214] <;> decide +kernel
  · simp only [Nat.reduceAdd, n214, n215] <;> decide +kernel
  · simp only [Nat.reduceAdd, n215, n216] <;> decide +kernel
  · simp only [Nat.reduceAdd, n216, n217] <;> decide +kernel
  · simp only [Nat.reduceAdd, n217, n218] <;> decide +kernel
  · simp only [Nat.reduceAdd, n218, n219] <;> decide +kernel
  · simp only [Nat.reduceAdd, n219, n220] <;> decide +kernel
  · simp only [Nat.reduceAdd, n220, n221] <;> decide +kernel
  · simp only [Nat.reduceAdd, n221, n222] <;> decide +kernel
  · simp only [Nat.reduceAdd, n222, n223] <;> decide +kernel
  · simp only [Nat.reduceAdd, n223, n224] <;> decide +kernel
  · simp only [Nat.reduceAdd, n224, n225] <;> decide +kernel
  · simp only [Nat.reduceAdd, n225, n226] <;> decide +kernel
  · simp only [Nat.reduceAdd, n226, n227] <;> decide +kernel
  · simp only [Nat.reduceAdd, n227, n228] <;> decide +kernel
  · simp only [Nat.reduceAdd, n228, n229] <;> decide +kernel
  · simp only [Nat.reduceAdd, n229, n230] <;> decide +kernel
  · simp only [Nat.reduceAdd, n230, n231] <;> decide +kernel
  · simp only [Nat.reduceAdd, n231, n232] <;> decide +kernel
  · simp only [Nat.reduceAdd, n232, n233] <;> decide +kernel
  · simp only [Nat.reduceAdd, n233, n234] <;> decide +kernel
  · simp only [Nat.reduceAdd, n234, n235] <;> decide +kernel
  · simp only [Nat.reduceAdd, n235, n236] <;> decide +kernel
  · simp only [Nat.reduceAdd, n236, n237] <;> decide +kernel
  · simp only [Nat.reduceAdd, n237, n238] <;> decide +kernel
  · simp only [Nat.reduceAdd, n238, n239] <;> decide +kernel
  · simp only [Nat.reduceAdd, n239, n240] <;> decide +kernel
  · simp only [Nat.reduceAdd, n240, n241] <;> decide +kernel
  · simp only [Nat.reduceAdd, n241, n242] <;> decide +kernel
  · simp only [Nat.reduceAdd, n242, n243] <;> decide +kernel
  · simp only [Nat.reduceAdd, n243, n244] <;> decide +kernel
  · simp only [Nat.reduceAdd, n244, n245] <;> decide +kernel
  · simp only [Nat.reduceAdd, n245, n246] <;> decide +kernel
  · simp only [Nat.reduceAdd, n246, n247] <;> decide +kernel
  · simp only [Nat.reduceAdd, n247, n248] <;> decide +kernel
  · simp only [Nat.reduceAdd, n248, n249] <;> decide +kernel
  · simp only [Nat.reduceAdd, n249, n250] <;> decide +kernel
  · simp only [Nat.reduceAdd, n250, n251] <;> decide +kernel
  · simp only [Nat.reduceAdd, n251, n252] <;> decide +kernel
  · simp only [Nat.reduceAdd, n252, n253] <;> decide +kernel
  · simp only [Nat.reduceAdd, n253, n254] <;> decide +kernel
  · simp only [Nat.reduceAdd, n254, n255] <;> decide +kernel
  · simp only [Nat.reduceAdd, n255, n256] <;> decide +kernel
  · simp only [Nat.reduceAdd, n256, n257] <;> decide +kernel
  · simp only [Nat.reduceAdd, n257, n258] <;> decide +kernel
  · simp only [Nat.reduceAdd, n258, n259] <;> decide +kernel
  · simp only [Nat.reduceAdd, n259, n260] <;> decide +kernel
  · simp only [Nat.reduceAdd, n260, n261] <;> decide +kernel
  · simp only [Nat.reduceAdd, n261, n262] <;> decide +kernel
  · simp only [Nat.reduceAdd, n262, n263] <;> decide +kernel
  · simp only [Nat.reduceAdd, n263, n264] <;> decide +kernel
  · simp only [Nat.reduceAdd, n264, n265] <;> decide +kernel
  · simp only [Nat.reduceAdd, n265, n266] <;> decide +kernel
  · simp only [Nat.reduceAdd, n266, n267] <;> decide +kernel
  · simp only [Nat.reduceAdd, n267, n268] <;> decide +kernel
  · simp only [Nat.reduceAdd, n268, n269] <;> decide +kernel
  · simp only [Nat.reduceAdd, n269, n270] <;> decide +kernel
  · simp only [Nat.reduceAdd, n270, n271] <;> decide +kernel
  · simp only [Nat.reduceAdd, n271, n272] <;> decide +kernel
  · simp only [Nat.reduceAdd, n272, n273] <;> decide +kernel
  · simp only [Nat.reduceAdd, n273, n274] <;> decide +kernel
  · simp only [Nat.reduceAdd, n274, n275] <;> decide +kernel
  · simp only [Nat.reduceAdd, n275, n276] <;> decide +kernel
  · simp only [Nat.reduceAdd, n276, n277] <;> decide +kernel
  · simp only [Nat.reduceAdd, n277, n278] <;> decide +kernel
  · simp only [Nat.reduceAdd, n278, n279] <;> decide +kernel
  · simp only [Nat.reduceAdd, n279, n280] <;> decide +kernel
  · simp only [Nat.reduceAdd, n280, n281] <;> decide +kernel
  · simp only [Nat.reduceAdd, n281, n282] <;> decide +kernel
  · simp only [Nat.reduceAdd, n282, n283] <;> decide +kernel
  · simp only [Nat.reduceAdd, n283, n284] <;> decide +kernel
  · simp only [Nat.reduceAdd, n284, n285] <;> decide +kernel
  · simp only [Nat.reduceAdd, n285, n286] <;> decide +kernel
  · simp only [Nat.reduceAdd, n286, n287] <;> decide +kernel
  · simp only [Nat.reduceAdd, n287, n288] <;> decide +kernel
  · simp only [Nat.reduceAdd, n288, n289] <;> decide +kernel
  · simp only [Nat.reduceAdd, n289, n290] <;> decide +kernel
  · simp only [Nat.reduceAdd, n290, n291] <;> decide +kernel
  · simp only [Nat.reduceAdd, n291, n292] <;> decide +kernel
  · simp only [Nat.reduceAdd, n292, n293] <;> decide +kernel
  · simp only [Nat.reduceAdd, n293, n294] <;> decide +kernel
  · simp only [Nat.reduceAdd, n294, n295] <;> decide +kernel
  · simp only [Nat.reduceAdd, n295, n296] <;> decide +kernel
  · simp only [Nat.reduceAdd, n296, n297] <;> decide +kernel
  · simp only [Nat.reduceAdd, n297, n298] <;> decide +kernel
  · simp only [Nat.reduceAdd, n298, n299] <;> decide +kernel
  · simp only [Nat.reduceAdd, n299, n300] <;> decide +kernel
  · simp only [Nat.reduceAdd, n300, n301] <;> decide +kernel
