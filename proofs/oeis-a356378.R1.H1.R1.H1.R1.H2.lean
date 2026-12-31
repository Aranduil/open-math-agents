import OMAReductions.R_oeis_a356378_R1_H1_R1_H1_R1

-- Step oeis-a356378.R1.H1.R1.H1.R1.H2
-- Credit: @charlesbreeze
-- Credit: @jarrettbranch (statement), @thehalvo (R1)
-- Source: https://oeis.org/A356378
-- Credit: @walterreade (R1.H1.R1 and R1.H1.R1.H1.R1)
-- Source: https://lefttosolve.com/r/146495
-- Source: https://lefttosolve.com/r/170259
-- Credit: Gemini Neon (checkpoint method and initial Lean lemmas)
-- Credit: GPT-6 (block evaluator and earlier certificate infrastructure)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/410509
-- Credit: GPT-6 (new checkpoints for both starts at each n from 151 to 300 and verification)

-- Each input has a particular time at which the column meets the diagonal.
-- Check long trajectories in bounded blocks and compose the equalities.

namespace A356378Cert

def iterStep : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, m, x => iterStep k (m + 2) ((2 * x + 1) % m)

lemma iterStep_add (k₁ k₂ m x : ℕ) :
    iterStep (k₁ + k₂) m x = iterStep k₂ (m + 2 * k₁) (iterStep k₁ m x) := by
  induction k₁ generalizing m x with
  | zero => simp [iterStep]
  | succ k ih =>
    rw [Nat.succ_add, iterStep, ih]
    congr 1
    omega

lemma iterStep_eq_state {n : ℕ} {x : ℕ → ℕ}
    (hstep : ∀ j, x (j + 1) = (2 * x j + 1) % (2 * (n + j) + 3)) :
    ∀ (k j : ℕ), iterStep k (2 * (n + j) + 3) (x j) = x (j + k)
  | 0, j => by simp [iterStep]
  | k + 1, j => by
    rw [iterStep, ← hstep j]
    have hm : 2 * (n + j) + 3 + 2 = 2 * (n + (j + 1)) + 3 := by omega
    rw [hm, iterStep_eq_state hstep k (j + 1)]
    congr 1
    omega

-- This is the literal expansion of 32 successive recurrence steps.
def blocks : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k + 1, m, x => blocks k (Nat.add m 64)
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      x) 1) m)) 1) (Nat.add m 2))) 1) (Nat.add m 4))) 1) (Nat.add m 6))) 1) (Nat.add m 8))
      ) 1) (Nat.add m 10))) 1) (Nat.add m 12))) 1) (Nat.add m 14))) 1) (Nat.add m 16))
      ) 1) (Nat.add m 18))) 1) (Nat.add m 20))) 1) (Nat.add m 22))) 1) (Nat.add m 24))
      ) 1) (Nat.add m 26))) 1) (Nat.add m 28))) 1) (Nat.add m 30))) 1) (Nat.add m 32))
      ) 1) (Nat.add m 34))) 1) (Nat.add m 36))) 1) (Nat.add m 38))) 1) (Nat.add m 40))
      ) 1) (Nat.add m 42))) 1) (Nat.add m 44))) 1) (Nat.add m 46))) 1) (Nat.add m 48))
      ) 1) (Nat.add m 50))) 1) (Nat.add m 52))) 1) (Nat.add m 54))) 1) (Nat.add m 56))
      ) 1) (Nat.add m 58))) 1) (Nat.add m 60))) 1) (Nat.add m 62))

theorem blocks_eq (k m a : ℕ) : blocks k m a = iterStep (k * 32) m a := by
  induction k generalizing m a with
  | zero => rfl
  | succ k ih =>
    rw [blocks, ih, Nat.succ_mul, Nat.add_comm (k * 32), iterStep_add]
    rfl

structure Segment (k m a b : ℕ) : Prop where
  eq : blocks k m a = b

theorem chain {i j m a b c : ℕ} (h : Segment i m a b)
    (h' : Segment j (m + 64 * i) b c) : Segment (i + j) m a c := by
  constructor
  rw [blocks_eq, Nat.add_mul, iterStep_add, ← blocks_eq, ← blocks_eq, h.eq]
  rw [show 2 * (i * 32) = 64 * i by omega]
  exact h'.eq

def Hit (n a : ℕ) : Prop := ∃ k, iterStep k (2 * n + 3) a = n + k

theorem cert {n a k r b : ℕ} (h : Segment k (2 * n + 3) a b)
    (hr : iterStep r (2 * n + 3 + 64 * k) b = n + (k * 32 + r)) : Hit n a := by
  refine ⟨k * 32 + r, ?_⟩
  rw [iterStep_add, ← blocks_eq, h.eq]
  rwa [show 2 * (k * 32) = 64 * k by omega]

theorem transfer {n : ℕ} {x : ℕ → ℕ} (h : Hit n (x 0))
    (hs : ∀ j, x (j + 1) = (2 * x j + 1) % (2 * (n + j) + 3)) :
    ∃ j, x j = n + j := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, (show iterStep k (2 * n + 3) (x 0) = x k by
    simpa using iterStep_eq_state hs k 0).symm.trans hk⟩

private def Row (n : ℕ) : Prop :=
  Hit n (2 * n) ∧ (0 < n → Hit n (2 * n - 2))

private def Cover (l u : ℕ) : Prop :=
  ∀ n, l ≤ n → n ≤ u → Row n

private theorem single {i : ℕ} (h : Row i) : Cover i i :=
  fun _ hl hu => (le_antisymm hl hu) ▸ h

private theorem join {i j k : ℕ} (h : Cover i j) (h' : Cover (j + 1) k) :
    Cover i k := by
  intro n hl hu
  by_cases hn : n ≤ j
  · exact h n hl hn
  · exact h' n (Nat.lt_of_not_le hn) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem allRows : Cover 151 300 := by
  have at_151_302 : Hit 151 302 :=
    cert (k := 155) (r := 2) (b := 6390)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_151_300 : Hit 151 300 :=
    cert (k := 9) (r := 29) (b := 804)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_152_304 : Hit 152 304 :=
    cert (k := 132) (r := 2) (b := 3283)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_152_302 : Hit 152 302 :=
    cert (k := 8) (r := 20) (b := 442)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_153_306 : Hit 153 306 :=
    cert (k := 0) (r := 31) (b := 306)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_153_304 : Hit 153 304 := by
    have at_153_304_seg0 : Segment 3125 309 304 140727 := by constructor; decide +kernel
    have at_153_304_seg1 : Segment 3125 200309 140727 386516 := by constructor; decide +kernel
    have at_153_304_seg2 : Segment 3125 400309 386516 58720 := by constructor; decide +kernel
    have at_153_304_seg3 : Segment 3125 600309 58720 79782 := by constructor; decide +kernel
    have at_153_304_seg4 : Segment 3125 800309 79782 262292 := by constructor; decide +kernel
    have at_153_304_seg5 : Segment 3125 1000309 262292 1010091 := by constructor; decide +kernel
    have at_153_304_seg6 : Segment 3125 1200309 1010091 452289 := by constructor; decide +kernel
    have at_153_304_seg7 : Segment 3011 1400309 452289 185421 := by constructor; decide +kernel
    have at_153_304_seg0_total : Segment 24886 309 304 185421 :=
      (chain (chain (chain at_153_304_seg0 at_153_304_seg1) (chain at_153_304_seg2 at_153_304_seg3)) (chain (chain at_153_304_seg4 at_153_304_seg5) (chain at_153_304_seg6 at_153_304_seg7)))
    exact cert (k := 24886) (r := 27) (b := 185421)
      at_153_304_seg0_total
      (by decide +kernel)
  have at_154_308 : Hit 154 308 :=
    cert (k := 79) (r := 18) (b := 473)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_154_306 : Hit 154 306 :=
    cert (k := 2) (r := 15) (b := 385)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_155_310 : Hit 155 310 :=
    cert (k := 0) (r := 13) (b := 310)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_155_308 : Hit 155 308 :=
    cert (k := 4) (r := 5) (b := 62)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_156_312 : Hit 156 312 :=
    cert (k := 153) (r := 21) (b := 381)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_156_310 : Hit 156 310 :=
    cert (k := 21) (r := 22) (b := 809)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_157_314 : Hit 157 314 :=
    cert (k := 106) (r := 10) (b := 4386)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_157_312 : Hit 157 312 :=
    cert (k := 49) (r := 27) (b := 3239)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_158_316 : Hit 158 316 :=
    cert (k := 20) (r := 1) (b := 399)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_158_314 : Hit 158 314 :=
    cert (k := 6) (r := 18) (b := 234)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_159_318 : Hit 159 318 :=
    cert (k := 78) (r := 6) (b := 3528)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_159_316 : Hit 159 316 :=
    cert (k := 5) (r := 27) (b := 178)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_160_320 : Hit 160 320 :=
    cert (k := 0) (r := 16) (b := 320)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_160_318 : Hit 160 318 :=
    cert (k := 24) (r := 19) (b := 356)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_161_322 : Hit 161 322 :=
    cert (k := 27) (r := 1) (b := 1539)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_161_320 : Hit 161 320 :=
    cert (k := 2) (r := 3) (b := 425)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_162_324 : Hit 162 324 :=
    cert (k := 0) (r := 7) (b := 324)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_162_322 : Hit 162 322 :=
    cert (k := 1) (r := 6) (b := 364)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_163_326 : Hit 163 326 :=
    cert (k := 8) (r := 13) (b := 577)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_163_324 : Hit 163 324 :=
    cert (k := 3) (r := 0) (b := 259)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_164_328 : Hit 164 328 :=
    cert (k := 147) (r := 25) (b := 9489)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_164_326 : Hit 164 326 :=
    cert (k := 105) (r := 18) (b := 512)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_165_330 : Hit 165 330 := by
    have at_165_330_seg0 : Segment 3125 333 330 157272 := by constructor; decide +kernel
    have at_165_330_seg1 : Segment 889 200333 157272 98973 := by constructor; decide +kernel
    have at_165_330_seg0_total : Segment 4014 333 330 98973 :=
      (chain at_165_330_seg0 at_165_330_seg1)
    exact cert (k := 4014) (r := 8) (b := 98973)
      at_165_330_seg0_total
      (by decide +kernel)
  have at_165_328 : Hit 165 328 :=
    cert (k := 79) (r := 11) (b := 5104)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_166_332 : Hit 166 332 := by
    have at_166_332_seg0 : Segment 3125 335 332 143671 := by constructor; decide +kernel
    have at_166_332_seg1 : Segment 3125 200335 143671 303228 := by constructor; decide +kernel
    have at_166_332_seg2 : Segment 3125 400335 303228 248942 := by constructor; decide +kernel
    have at_166_332_seg3 : Segment 3125 600335 248942 212242 := by constructor; decide +kernel
    have at_166_332_seg4 : Segment 3125 800335 212242 908207 := by constructor; decide +kernel
    have at_166_332_seg5 : Segment 3125 1000335 908207 993851 := by constructor; decide +kernel
    have at_166_332_seg6 : Segment 3125 1200335 993851 822198 := by constructor; decide +kernel
    have at_166_332_seg7 : Segment 3125 1400335 822198 1059058 := by constructor; decide +kernel
    have at_166_332_seg8 : Segment 3125 1600335 1059058 1456292 := by constructor; decide +kernel
    have at_166_332_seg9 : Segment 977 1800335 1456292 6764 := by constructor; decide +kernel
    have at_166_332_seg0_total : Segment 25000 335 332 1059058 :=
      (chain (chain (chain at_166_332_seg0 at_166_332_seg1) (chain at_166_332_seg2 at_166_332_seg3)) (chain (chain at_166_332_seg4 at_166_332_seg5) (chain at_166_332_seg6 at_166_332_seg7)))
    have at_166_332_seg8_total : Segment 4102 1600335 1059058 6764 :=
      (chain at_166_332_seg8 at_166_332_seg9)
    exact cert (k := 29102) (r := 22) (b := 6764)
      (chain at_166_332_seg0_total at_166_332_seg8_total)
      (by decide +kernel)
  have at_166_330 : Hit 166 330 :=
    cert (k := 34) (r := 11) (b := 1636)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_167_334 : Hit 167 334 :=
    cert (k := 5) (r := 15) (b := 415)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_167_332 : Hit 167 332 :=
    cert (k := 1) (r := 24) (b := 371)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_168_336 : Hit 168 336 :=
    cert (k := 348) (r := 9) (b := 16539)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_168_334 : Hit 168 334 :=
    cert (k := 25) (r := 18) (b := 527)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_169_338 : Hit 169 338 :=
    cert (k := 116) (r := 8) (b := 3595)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_169_336 : Hit 169 336 :=
    cert (k := 2) (r := 9) (b := 287)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_170_340 : Hit 170 340 :=
    cert (k := 13) (r := 15) (b := 415)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_170_338 : Hit 170 338 :=
    cert (k := 11) (r := 2) (b := 916)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_171_342 : Hit 171 342 :=
    cert (k := 32) (r := 23) (b := 778)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_171_340 : Hit 171 340 :=
    cert (k := 332) (r := 14) (b := 12924)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_172_344 : Hit 172 344 :=
    cert (k := 19) (r := 30) (b := 1469)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_172_342 : Hit 172 342 :=
    cert (k := 762) (r := 1) (b := 12278)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_173_346 : Hit 173 346 :=
    cert (k := 2) (r := 4) (b := 194)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_173_344 : Hit 173 344 :=
    cert (k := 1) (r := 0) (b := 205)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_174_348 : Hit 174 348 :=
    cert (k := 0) (r := 18) (b := 348)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_174_346 : Hit 174 346 :=
    cert (k := 14) (r := 17) (b := 135)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_175_350 : Hit 175 350 :=
    cert (k := 1) (r := 30) (b := 211)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_175_348 : Hit 175 348 :=
    cert (k := 59) (r := 20) (b := 1162)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_176_352 : Hit 176 352 :=
    cert (k := 11) (r := 12) (b := 522)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_176_350 : Hit 176 350 :=
    cert (k := 2) (r := 3) (b := 271)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_177_354 : Hit 177 354 :=
    cert (k := 3) (r := 30) (b := 275)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_177_352 : Hit 177 352 :=
    cert (k := 4) (r := 2) (b := 76)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_178_356 : Hit 178 356 :=
    cert (k := 77) (r := 11) (b := 4674)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_178_354 : Hit 178 354 :=
    cert (k := 292) (r := 22) (b := 5148)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_179_358 : Hit 179 358 :=
    cert (k := 15) (r := 23) (b := 1177)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_179_356 : Hit 179 356 :=
    cert (k := 48) (r := 1) (b := 2574)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_180_360 : Hit 180 360 :=
    cert (k := 3) (r := 25) (b := 403)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_180_358 : Hit 180 358 :=
    cert (k := 9) (r := 22) (b := 695)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_181_362 : Hit 181 362 :=
    cert (k := 25) (r := 14) (b := 1219)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_181_360 : Hit 181 360 :=
    cert (k := 18) (r := 11) (b := 1330)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_182_364 : Hit 182 364 :=
    cert (k := 19) (r := 25) (b := 1505)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_182_362 : Hit 182 362 :=
    cert (k := 145) (r := 0) (b := 4822)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_183_366 : Hit 183 366 :=
    cert (k := 14) (r := 2) (b := 790)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_183_364 : Hit 183 364 :=
    cert (k := 0) (r := 5) (b := 364)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_184_368 : Hit 184 368 :=
    cert (k := 15) (r := 12) (b := 975)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_184_366 : Hit 184 366 :=
    cert (k := 12) (r := 26) (b := 696)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_185_370 : Hit 185 370 :=
    cert (k := 16) (r := 26) (b := 838)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_185_368 : Hit 185 368 :=
    cert (k := 65) (r := 19) (b := 2589)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_186_372 : Hit 186 372 :=
    cert (k := 0) (r := 31) (b := 372)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_186_370 : Hit 186 370 := by
    have at_186_370_seg0 : Segment 3125 375 370 21092 := by constructor; decide +kernel
    have at_186_370_seg1 : Segment 3125 200375 21092 86700 := by constructor; decide +kernel
    have at_186_370_seg2 : Segment 3125 400375 86700 189999 := by constructor; decide +kernel
    have at_186_370_seg3 : Segment 3125 600375 189999 691157 := by constructor; decide +kernel
    have at_186_370_seg4 : Segment 3125 800375 691157 299854 := by constructor; decide +kernel
    have at_186_370_seg5 : Segment 3125 1000375 299854 909414 := by constructor; decide +kernel
    have at_186_370_seg6 : Segment 3125 1200375 909414 1248495 := by constructor; decide +kernel
    have at_186_370_seg7 : Segment 3125 1400375 1248495 1444811 := by constructor; decide +kernel
    have at_186_370_seg8 : Segment 3125 1600375 1444811 338712 := by constructor; decide +kernel
    have at_186_370_seg9 : Segment 3125 1800375 338712 367647 := by constructor; decide +kernel
    have at_186_370_seg10 : Segment 3125 2000375 367647 333643 := by constructor; decide +kernel
    have at_186_370_seg11 : Segment 3125 2200375 333643 1539580 := by constructor; decide +kernel
    have at_186_370_seg12 : Segment 3125 2400375 1539580 2514478 := by constructor; decide +kernel
    have at_186_370_seg13 : Segment 3125 2600375 2514478 2514347 := by constructor; decide +kernel
    have at_186_370_seg14 : Segment 3125 2800375 2514347 2375003 := by constructor; decide +kernel
    have at_186_370_seg15 : Segment 3125 3000375 2375003 3195249 := by constructor; decide +kernel
    have at_186_370_seg16 : Segment 3125 3200375 3195249 2861194 := by constructor; decide +kernel
    have at_186_370_seg17 : Segment 3125 3400375 2861194 1691228 := by constructor; decide +kernel
    have at_186_370_seg18 : Segment 3125 3600375 1691228 2833045 := by constructor; decide +kernel
    have at_186_370_seg19 : Segment 3125 3800375 2833045 829954 := by constructor; decide +kernel
    have at_186_370_seg20 : Segment 354 4000375 829954 3520152 := by constructor; decide +kernel
    have at_186_370_seg0_total : Segment 25000 375 370 1444811 :=
      (chain (chain (chain at_186_370_seg0 at_186_370_seg1) (chain at_186_370_seg2 at_186_370_seg3)) (chain (chain at_186_370_seg4 at_186_370_seg5) (chain at_186_370_seg6 at_186_370_seg7)))
    have at_186_370_seg8_total : Segment 25000 1600375 1444811 3195249 :=
      (chain (chain (chain at_186_370_seg8 at_186_370_seg9) (chain at_186_370_seg10 at_186_370_seg11)) (chain (chain at_186_370_seg12 at_186_370_seg13) (chain at_186_370_seg14 at_186_370_seg15)))
    have at_186_370_seg16_total : Segment 12854 3200375 3195249 3520152 :=
      (chain (chain at_186_370_seg16 at_186_370_seg17) (chain at_186_370_seg18 (chain at_186_370_seg19 at_186_370_seg20)))
    exact cert (k := 62854) (r := 2) (b := 3520152)
      (chain at_186_370_seg0_total (chain at_186_370_seg8_total at_186_370_seg16_total))
      (by decide +kernel)
  have at_187_374 : Hit 187 374 :=
    cert (k := 19) (r := 11) (b := 1542)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_187_372 : Hit 187 372 :=
    cert (k := 19) (r := 30) (b := 30)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_188_376 : Hit 188 376 :=
    cert (k := 8) (r := 18) (b := 750)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_188_374 : Hit 188 374 :=
    cert (k := 1) (r := 29) (b := 53)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_189_378 : Hit 189 378 :=
    cert (k := 7) (r := 6) (b := 680)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_189_376 : Hit 189 376 :=
    cert (k := 45) (r := 3) (b := 1427)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_190_380 : Hit 190 380 :=
    cert (k := 7) (r := 9) (b := 507)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_190_378 : Hit 190 378 :=
    cert (k := 1) (r := 2) (b := 391)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_191_382 : Hit 191 382 :=
    cert (k := 63) (r := 2) (b := 2760)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_191_380 : Hit 191 380 := by
    have at_191_380_seg0 : Segment 3125 385 380 41217 := by constructor; decide +kernel
    have at_191_380_seg1 : Segment 3125 200385 41217 367104 := by constructor; decide +kernel
    have at_191_380_seg2 : Segment 710 400385 367104 334368 := by constructor; decide +kernel
    have at_191_380_seg0_total : Segment 6960 385 380 334368 :=
      (chain at_191_380_seg0 (chain at_191_380_seg1 at_191_380_seg2))
    exact cert (k := 6960) (r := 1) (b := 334368)
      at_191_380_seg0_total
      (by decide +kernel)
  have at_192_384 : Hit 192 384 :=
    cert (k := 59) (r := 16) (b := 3406)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_192_382 : Hit 192 382 :=
    cert (k := 1) (r := 27) (b := 173)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_193_386 : Hit 193 386 :=
    cert (k := 123) (r := 1) (b := 6195)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_193_384 : Hit 193 384 :=
    cert (k := 1) (r := 14) (b := 405)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_194_388 : Hit 194 388 :=
    cert (k := 6) (r := 3) (b := 242)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_194_386 : Hit 194 386 :=
    cert (k := 94) (r := 15) (b := 2858)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_195_390 : Hit 195 390 :=
    cert (k := 2) (r := 23) (b := 84)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_195_388 : Hit 195 388 :=
    cert (k := 299) (r := 17) (b := 18272)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_196_392 : Hit 196 392 :=
    cert (k := 0) (r := 25) (b := 392)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_196_390 : Hit 196 390 :=
    cert (k := 26) (r := 30) (b := 1655)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_197_394 : Hit 197 394 :=
    cert (k := 6) (r := 16) (b := 279)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_197_392 : Hit 197 392 :=
    cert (k := 31) (r := 21) (b := 1057)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_198_396 : Hit 198 396 :=
    cert (k := 0) (r := 28) (b := 396)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_198_394 : Hit 198 394 :=
    cert (k := 21) (r := 27) (b := 336)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_199_398 : Hit 199 398 :=
    cert (k := 78) (r := 22) (b := 2103)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_199_396 : Hit 199 396 :=
    cert (k := 13) (r := 29) (b := 526)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_200_400 : Hit 200 400 :=
    cert (k := 1496) (r := 9) (b := 64317)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_200_398 : Hit 200 398 :=
    cert (k := 2176) (r := 21) (b := 138757)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_201_402 : Hit 201 402 :=
    cert (k := 62) (r := 5) (b := 2938)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_201_400 : Hit 201 400 := by
    have at_201_400_seg0 : Segment 3125 405 400 38655 := by constructor; decide +kernel
    have at_201_400_seg1 : Segment 3125 200405 38655 174464 := by constructor; decide +kernel
    have at_201_400_seg2 : Segment 3125 400405 174464 201787 := by constructor; decide +kernel
    have at_201_400_seg3 : Segment 3125 600405 201787 8234 := by constructor; decide +kernel
    have at_201_400_seg4 : Segment 3125 800405 8234 198073 := by constructor; decide +kernel
    have at_201_400_seg5 : Segment 3125 1000405 198073 480663 := by constructor; decide +kernel
    have at_201_400_seg6 : Segment 3125 1200405 480663 748746 := by constructor; decide +kernel
    have at_201_400_seg7 : Segment 3125 1400405 748746 400855 := by constructor; decide +kernel
    have at_201_400_seg8 : Segment 3125 1600405 400855 313192 := by constructor; decide +kernel
    have at_201_400_seg9 : Segment 3125 1800405 313192 1668809 := by constructor; decide +kernel
    have at_201_400_seg10 : Segment 3125 2000405 1668809 521818 := by constructor; decide +kernel
    have at_201_400_seg11 : Segment 3125 2200405 521818 324947 := by constructor; decide +kernel
    have at_201_400_seg12 : Segment 3125 2400405 324947 374345 := by constructor; decide +kernel
    have at_201_400_seg13 : Segment 3125 2600405 374345 2796096 := by constructor; decide +kernel
    have at_201_400_seg14 : Segment 3125 2800405 2796096 2271530 := by constructor; decide +kernel
    have at_201_400_seg15 : Segment 3125 3000405 2271530 660581 := by constructor; decide +kernel
    have at_201_400_seg16 : Segment 3125 3200405 660581 2002880 := by constructor; decide +kernel
    have at_201_400_seg17 : Segment 2611 3400405 2002880 1783753 := by constructor; decide +kernel
    have at_201_400_seg0_total : Segment 25000 405 400 400855 :=
      (chain (chain (chain at_201_400_seg0 at_201_400_seg1) (chain at_201_400_seg2 at_201_400_seg3)) (chain (chain at_201_400_seg4 at_201_400_seg5) (chain at_201_400_seg6 at_201_400_seg7)))
    have at_201_400_seg8_total : Segment 25000 1600405 400855 660581 :=
      (chain (chain (chain at_201_400_seg8 at_201_400_seg9) (chain at_201_400_seg10 at_201_400_seg11)) (chain (chain at_201_400_seg12 at_201_400_seg13) (chain at_201_400_seg14 at_201_400_seg15)))
    have at_201_400_seg16_total : Segment 5736 3200405 660581 1783753 :=
      (chain at_201_400_seg16 at_201_400_seg17)
    exact cert (k := 55736) (r := 0) (b := 1783753)
      (chain at_201_400_seg0_total (chain at_201_400_seg8_total at_201_400_seg16_total))
      (by decide +kernel)
  have at_202_404 : Hit 202 404 :=
    cert (k := 6) (r := 1) (b := 197)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_202_402 : Hit 202 402 :=
    cert (k := 375) (r := 4) (b := 8390)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_203_406 : Hit 203 406 :=
    cert (k := 82) (r := 20) (b := 712)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_203_404 : Hit 203 404 :=
    cert (k := 13) (r := 29) (b := 632)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_204_408 : Hit 204 408 :=
    cert (k := 1) (r := 12) (b := 391)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_204_406 : Hit 204 406 :=
    cert (k := 12) (r := 31) (b := 858)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_205_410 : Hit 205 410 :=
    cert (k := 70) (r := 10) (b := 805)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_205_408 : Hit 205 408 :=
    cert (k := 23) (r := 24) (b := 680)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_206_412 : Hit 206 412 :=
    cert (k := 457) (r := 8) (b := 8980)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_206_410 : Hit 206 410 :=
    cert (k := 5) (r := 20) (b := 458)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_207_414 : Hit 207 414 :=
    cert (k := 2) (r := 15) (b := 71)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_207_412 : Hit 207 412 :=
    cert (k := 19) (r := 20) (b := 1399)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_208_416 : Hit 208 416 :=
    cert (k := 3) (r := 15) (b := 354)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_208_414 : Hit 208 414 :=
    cert (k := 19) (r := 18) (b := 1284)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_209_418 : Hit 209 418 :=
    cert (k := 94) (r := 1) (b := 4827)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_209_416 : Hit 209 416 :=
    cert (k := 38) (r := 30) (b := 775)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_210_420 : Hit 210 420 :=
    cert (k := 138) (r := 9) (b := 5721)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_210_418 : Hit 210 418 :=
    cert (k := 30) (r := 23) (b := 1385)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_211_422 : Hit 211 422 :=
    cert (k := 103) (r := 27) (b := 3277)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_211_420 : Hit 211 420 :=
    cert (k := 0) (r := 8) (b := 420)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_212_424 : Hit 212 424 :=
    cert (k := 150) (r := 17) (b := 5398)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_212_422 : Hit 212 422 :=
    cert (k := 1) (r := 1) (b := 122)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_213_426 : Hit 213 426 :=
    cert (k := 23) (r := 5) (b := 1039)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_213_424 : Hit 213 424 :=
    cert (k := 5) (r := 29) (b := 125)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_214_428 : Hit 214 428 :=
    cert (k := 4) (r := 8) (b := 14)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_214_426 : Hit 214 426 :=
    cert (k := 270) (r := 3) (b := 14390)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_215_430 : Hit 215 430 :=
    cert (k := 46) (r := 28) (b := 1164)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_215_428 : Hit 215 428 :=
    cert (k := 7) (r := 15) (b := 276)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_216_432 : Hit 216 432 :=
    cert (k := 21) (r := 20) (b := 547)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_216_430 : Hit 216 430 :=
    cert (k := 47) (r := 21) (b := 2645)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_217_434 : Hit 217 434 :=
    cert (k := 2) (r := 11) (b := 510)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_217_432 : Hit 217 432 :=
    cert (k := 57) (r := 25) (b := 1329)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_218_436 : Hit 218 436 :=
    cert (k := 34) (r := 0) (b := 1306)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_218_434 : Hit 218 434 :=
    cert (k := 4) (r := 13) (b := 586)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_219_438 : Hit 219 438 :=
    cert (k := 2) (r := 2) (b := 355)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_219_436 : Hit 219 436 :=
    cert (k := 6) (r := 31) (b := 788)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_220_440 : Hit 220 440 :=
    cert (k := 18) (r := 1) (b := 398)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_220_438 : Hit 220 438 := by
    have at_220_438_seg0 : Segment 3125 443 438 91558 := by constructor; decide +kernel
    have at_220_438_seg1 : Segment 3125 200443 91558 259771 := by constructor; decide +kernel
    have at_220_438_seg2 : Segment 3125 400443 259771 207248 := by constructor; decide +kernel
    have at_220_438_seg3 : Segment 854 600443 207248 40943 := by constructor; decide +kernel
    have at_220_438_seg0_total : Segment 10229 443 438 40943 :=
      (chain (chain at_220_438_seg0 at_220_438_seg1) (chain at_220_438_seg2 at_220_438_seg3))
    exact cert (k := 10229) (r := 3) (b := 40943)
      at_220_438_seg0_total
      (by decide +kernel)
  have at_221_442 : Hit 221 442 :=
    cert (k := 4) (r := 27) (b := 431)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_221_440 : Hit 221 440 :=
    cert (k := 78) (r := 5) (b := 1614)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_222_444 : Hit 222 444 :=
    cert (k := 5) (r := 19) (b := 633)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_222_442 : Hit 222 442 :=
    cert (k := 1216) (r := 14) (b := 41502)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_223_446 : Hit 223 446 :=
    cert (k := 10) (r := 9) (b := 58)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_223_444 : Hit 223 444 :=
    cert (k := 38) (r := 13) (b := 872)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_224_448 : Hit 224 448 :=
    cert (k := 9) (r := 4) (b := 482)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_224_446 : Hit 224 446 :=
    cert (k := 7) (r := 2) (b := 337)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_225_450 : Hit 225 450 :=
    cert (k := 104) (r := 25) (b := 4030)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_225_448 : Hit 225 448 :=
    cert (k := 619) (r := 19) (b := 32603)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_226_452 : Hit 226 452 :=
    cert (k := 1250) (r := 12) (b := 54478)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_226_450 : Hit 226 450 :=
    cert (k := 3) (r := 27) (b := 110)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_227_454 : Hit 227 454 :=
    cert (k := 154) (r := 7) (b := 120)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_227_452 : Hit 227 452 :=
    cert (k := 22) (r := 7) (b := 21)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_228_456 : Hit 228 456 :=
    cert (k := 79) (r := 3) (b := 344)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_228_454 : Hit 228 454 :=
    cert (k := 6) (r := 18) (b := 222)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_229_458 : Hit 229 458 :=
    cert (k := 8) (r := 13) (b := 433)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_229_456 : Hit 229 456 :=
    cert (k := 693) (r := 5) (b := 2100)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_230_460 : Hit 230 460 :=
    cert (k := 4) (r := 8) (b := 60)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_230_458 : Hit 230 458 :=
    cert (k := 9) (r := 4) (b := 97)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_231_462 : Hit 231 462 :=
    cert (k := 34) (r := 26) (b := 631)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_231_460 : Hit 231 460 :=
    cert (k := 0) (r := 22) (b := 460)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_232_464 : Hit 232 464 :=
    cert (k := 77) (r := 2) (b := 2023)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_232_462 : Hit 232 462 :=
    cert (k := 9) (r := 31) (b := 746)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_233_466 : Hit 233 466 :=
    cert (k := 72) (r := 18) (b := 274)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_233_464 : Hit 233 464 :=
    cert (k := 28) (r := 16) (b := 1030)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_234_468 : Hit 234 468 :=
    cert (k := 19) (r := 21) (b := 1405)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_234_466 : Hit 234 466 :=
    cert (k := 20) (r := 12) (b := 1292)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_235_470 : Hit 235 470 :=
    cert (k := 31) (r := 7) (b := 1718)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_235_468 : Hit 235 468 :=
    cert (k := 625) (r := 4) (b := 1264)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_236_472 : Hit 236 472 :=
    cert (k := 124) (r := 20) (b := 7408)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_236_470 : Hit 236 470 := by
    have at_236_470_seg0 : Segment 3125 475 470 166107 := by constructor; decide +kernel
    have at_236_470_seg1 : Segment 3125 200475 166107 209295 := by constructor; decide +kernel
    have at_236_470_seg2 : Segment 3125 400475 209295 586030 := by constructor; decide +kernel
    have at_236_470_seg3 : Segment 3125 600475 586030 494589 := by constructor; decide +kernel
    have at_236_470_seg4 : Segment 3125 800475 494589 330543 := by constructor; decide +kernel
    have at_236_470_seg5 : Segment 3125 1000475 330543 1048788 := by constructor; decide +kernel
    have at_236_470_seg6 : Segment 3125 1200475 1048788 219391 := by constructor; decide +kernel
    have at_236_470_seg7 : Segment 3125 1400475 219391 104173 := by constructor; decide +kernel
    have at_236_470_seg8 : Segment 3125 1600475 104173 415044 := by constructor; decide +kernel
    have at_236_470_seg9 : Segment 3125 1800475 415044 360191 := by constructor; decide +kernel
    have at_236_470_seg10 : Segment 3125 2000475 360191 1789950 := by constructor; decide +kernel
    have at_236_470_seg11 : Segment 3125 2200475 1789950 766366 := by constructor; decide +kernel
    have at_236_470_seg12 : Segment 3125 2400475 766366 2418639 := by constructor; decide +kernel
    have at_236_470_seg13 : Segment 3125 2600475 2418639 57425 := by constructor; decide +kernel
    have at_236_470_seg14 : Segment 3125 2800475 57425 256160 := by constructor; decide +kernel
    have at_236_470_seg15 : Segment 3125 3000475 256160 1202154 := by constructor; decide +kernel
    have at_236_470_seg16 : Segment 3125 3200475 1202154 975961 := by constructor; decide +kernel
    have at_236_470_seg17 : Segment 3125 3400475 975961 3387938 := by constructor; decide +kernel
    have at_236_470_seg18 : Segment 3125 3600475 3387938 1160612 := by constructor; decide +kernel
    have at_236_470_seg19 : Segment 3125 3800475 1160612 493850 := by constructor; decide +kernel
    have at_236_470_seg20 : Segment 3125 4000475 493850 1684165 := by constructor; decide +kernel
    have at_236_470_seg21 : Segment 3125 4200475 1684165 1890229 := by constructor; decide +kernel
    have at_236_470_seg22 : Segment 3125 4400475 1890229 4282857 := by constructor; decide +kernel
    have at_236_470_seg23 : Segment 3125 4600475 4282857 4783505 := by constructor; decide +kernel
    have at_236_470_seg24 : Segment 3125 4800475 4783505 3143868 := by constructor; decide +kernel
    have at_236_470_seg25 : Segment 3125 5000475 3143868 1427781 := by constructor; decide +kernel
    have at_236_470_seg26 : Segment 3125 5200475 1427781 4986413 := by constructor; decide +kernel
    have at_236_470_seg27 : Segment 3125 5400475 4986413 5084409 := by constructor; decide +kernel
    have at_236_470_seg28 : Segment 3125 5600475 5084409 5249252 := by constructor; decide +kernel
    have at_236_470_seg29 : Segment 3125 5800475 5249252 2825818 := by constructor; decide +kernel
    have at_236_470_seg30 : Segment 3125 6000475 2825818 2831747 := by constructor; decide +kernel
    have at_236_470_seg31 : Segment 3125 6200475 2831747 809673 := by constructor; decide +kernel
    have at_236_470_seg32 : Segment 3125 6400475 809673 3269001 := by constructor; decide +kernel
    have at_236_470_seg33 : Segment 3125 6600475 3269001 3038112 := by constructor; decide +kernel
    have at_236_470_seg34 : Segment 3125 6800475 3038112 395152 := by constructor; decide +kernel
    have at_236_470_seg35 : Segment 3125 7000475 395152 1261217 := by constructor; decide +kernel
    have at_236_470_seg36 : Segment 3125 7200475 1261217 7296313 := by constructor; decide +kernel
    have at_236_470_seg37 : Segment 3125 7400475 7296313 5213023 := by constructor; decide +kernel
    have at_236_470_seg38 : Segment 3125 7600475 5213023 1932875 := by constructor; decide +kernel
    have at_236_470_seg39 : Segment 3125 7800475 1932875 5754043 := by constructor; decide +kernel
    have at_236_470_seg40 : Segment 3125 8000475 5754043 7661677 := by constructor; decide +kernel
    have at_236_470_seg41 : Segment 3125 8200475 7661677 3463649 := by constructor; decide +kernel
    have at_236_470_seg42 : Segment 3125 8400475 3463649 7856753 := by constructor; decide +kernel
    have at_236_470_seg43 : Segment 3125 8600475 7856753 8032525 := by constructor; decide +kernel
    have at_236_470_seg44 : Segment 3125 8800475 8032525 1183455 := by constructor; decide +kernel
    have at_236_470_seg45 : Segment 3125 9000475 1183455 41708 := by constructor; decide +kernel
    have at_236_470_seg46 : Segment 319 9200475 41708 2017070 := by constructor; decide +kernel
    have at_236_470_seg0_total : Segment 25000 475 470 104173 :=
      (chain (chain (chain at_236_470_seg0 at_236_470_seg1) (chain at_236_470_seg2 at_236_470_seg3)) (chain (chain at_236_470_seg4 at_236_470_seg5) (chain at_236_470_seg6 at_236_470_seg7)))
    have at_236_470_seg8_total : Segment 25000 1600475 104173 1202154 :=
      (chain (chain (chain at_236_470_seg8 at_236_470_seg9) (chain at_236_470_seg10 at_236_470_seg11)) (chain (chain at_236_470_seg12 at_236_470_seg13) (chain at_236_470_seg14 at_236_470_seg15)))
    have at_236_470_seg16_total : Segment 25000 3200475 1202154 4783505 :=
      (chain (chain (chain at_236_470_seg16 at_236_470_seg17) (chain at_236_470_seg18 at_236_470_seg19)) (chain (chain at_236_470_seg20 at_236_470_seg21) (chain at_236_470_seg22 at_236_470_seg23)))
    have at_236_470_seg24_total : Segment 25000 4800475 4783505 809673 :=
      (chain (chain (chain at_236_470_seg24 at_236_470_seg25) (chain at_236_470_seg26 at_236_470_seg27)) (chain (chain at_236_470_seg28 at_236_470_seg29) (chain at_236_470_seg30 at_236_470_seg31)))
    have at_236_470_seg32_total : Segment 25000 6400475 809673 5754043 :=
      (chain (chain (chain at_236_470_seg32 at_236_470_seg33) (chain at_236_470_seg34 at_236_470_seg35)) (chain (chain at_236_470_seg36 at_236_470_seg37) (chain at_236_470_seg38 at_236_470_seg39)))
    have at_236_470_seg40_total : Segment 19069 8000475 5754043 2017070 :=
      (chain (chain at_236_470_seg40 (chain at_236_470_seg41 at_236_470_seg42)) (chain (chain at_236_470_seg43 at_236_470_seg44) (chain at_236_470_seg45 at_236_470_seg46)))
    exact cert (k := 144069) (r := 4) (b := 2017070)
      (chain (chain at_236_470_seg0_total (chain at_236_470_seg8_total at_236_470_seg16_total)) (chain at_236_470_seg24_total (chain at_236_470_seg32_total at_236_470_seg40_total)))
      (by decide +kernel)
  have at_237_474 : Hit 237 474 :=
    cert (k := 5) (r := 1) (b := 597)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_237_472 : Hit 237 472 :=
    cert (k := 145) (r := 24) (b := 2120)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_238_476 : Hit 238 476 :=
    cert (k := 44) (r := 1) (b := 823)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_238_474 : Hit 238 474 :=
    cert (k := 4) (r := 4) (b := 436)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_239_478 : Hit 239 478 :=
    cert (k := 46) (r := 6) (b := 3131)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_239_476 : Hit 239 476 :=
    cert (k := 2) (r := 8) (b := 324)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_240_480 : Hit 240 480 :=
    cert (k := 1244) (r := 9) (b := 22293)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_240_478 : Hit 240 478 :=
    cert (k := 184) (r := 8) (b := 2083)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_241_482 : Hit 241 482 :=
    cert (k := 9) (r := 14) (b := 446)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_241_480 : Hit 241 480 :=
    cert (k := 1) (r := 3) (b := 515)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_242_484 : Hit 242 484 :=
    cert (k := 19) (r := 3) (b := 532)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_242_482 : Hit 242 482 :=
    cert (k := 74) (r := 4) (b := 4407)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_243_486 : Hit 243 486 :=
    cert (k := 1) (r := 29) (b := 511)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_243_484 : Hit 243 484 :=
    cert (k := 6) (r := 18) (b := 192)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_244_488 : Hit 244 488 :=
    cert (k := 13) (r := 0) (b := 660)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_244_486 : Hit 244 486 :=
    cert (k := 22) (r := 22) (b := 1734)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_245_490 : Hit 245 490 :=
    cert (k := 757) (r := 12) (b := 1224)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_245_488 : Hit 245 488 :=
    cert (k := 1672) (r := 31) (b := 3066)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_246_492 : Hit 246 492 :=
    cert (k := 0) (r := 6) (b := 492)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_246_490 : Hit 246 490 :=
    cert (k := 17) (r := 30) (b := 254)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_247_494 : Hit 247 494 :=
    cert (k := 3) (r := 28) (b := 164)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_247_492 : Hit 247 492 := by
    have at_247_492_seg0 : Segment 3125 497 492 123846 := by constructor; decide +kernel
    have at_247_492_seg1 : Segment 2077 200497 123846 192112 := by constructor; decide +kernel
    have at_247_492_seg0_total : Segment 5202 497 492 192112 :=
      (chain at_247_492_seg0 at_247_492_seg1)
    exact cert (k := 5202) (r := 26) (b := 192112)
      at_247_492_seg0_total
      (by decide +kernel)
  have at_248_496 : Hit 248 496 :=
    cert (k := 794) (r := 13) (b := 13696)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_248_494 : Hit 248 494 :=
    cert (k := 8) (r := 7) (b := 3)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_249_498 : Hit 249 498 :=
    cert (k := 55) (r := 3) (b := 3770)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_249_496 : Hit 249 496 :=
    cert (k := 2110) (r := 16) (b := 24021)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_250_500 : Hit 250 500 :=
    cert (k := 319) (r := 14) (b := 17277)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_250_498 : Hit 250 498 :=
    cert (k := 58) (r := 22) (b := 3959)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_251_502 : Hit 251 502 :=
    cert (k := 5) (r := 7) (b := 680)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_251_500 : Hit 251 500 :=
    cert (k := 430) (r := 31) (b := 16893)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_252_504 : Hit 252 504 :=
    cert (k := 14) (r := 24) (b := 675)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_252_502 : Hit 252 502 :=
    cert (k := 249) (r := 27) (b := 1941)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_253_506 : Hit 253 506 := by
    have at_253_506_seg0 : Segment 3125 509 506 114215 := by constructor; decide +kernel
    have at_253_506_seg1 : Segment 3125 200509 114215 221054 := by constructor; decide +kernel
    have at_253_506_seg2 : Segment 3125 400509 221054 282749 := by constructor; decide +kernel
    have at_253_506_seg3 : Segment 3125 600509 282749 218239 := by constructor; decide +kernel
    have at_253_506_seg4 : Segment 3125 800509 218239 658230 := by constructor; decide +kernel
    have at_253_506_seg5 : Segment 3125 1000509 658230 140487 := by constructor; decide +kernel
    have at_253_506_seg6 : Segment 3125 1200509 140487 170874 := by constructor; decide +kernel
    have at_253_506_seg7 : Segment 3125 1400509 170874 809798 := by constructor; decide +kernel
    have at_253_506_seg8 : Segment 3125 1600509 809798 1457224 := by constructor; decide +kernel
    have at_253_506_seg9 : Segment 3125 1800509 1457224 1194378 := by constructor; decide +kernel
    have at_253_506_seg10 : Segment 3125 2000509 1194378 1037960 := by constructor; decide +kernel
    have at_253_506_seg11 : Segment 3125 2200509 1037960 1311934 := by constructor; decide +kernel
    have at_253_506_seg12 : Segment 3125 2400509 1311934 1220944 := by constructor; decide +kernel
    have at_253_506_seg13 : Segment 3125 2600509 1220944 1713245 := by constructor; decide +kernel
    have at_253_506_seg14 : Segment 3125 2800509 1713245 1209892 := by constructor; decide +kernel
    have at_253_506_seg15 : Segment 3125 3000509 1209892 2389857 := by constructor; decide +kernel
    have at_253_506_seg16 : Segment 3125 3200509 2389857 1439838 := by constructor; decide +kernel
    have at_253_506_seg17 : Segment 3125 3400509 1439838 1123738 := by constructor; decide +kernel
    have at_253_506_seg18 : Segment 3125 3600509 1123738 503460 := by constructor; decide +kernel
    have at_253_506_seg19 : Segment 3125 3800509 503460 1578417 := by constructor; decide +kernel
    have at_253_506_seg20 : Segment 3125 4000509 1578417 1020695 := by constructor; decide +kernel
    have at_253_506_seg21 : Segment 3125 4200509 1020695 3694337 := by constructor; decide +kernel
    have at_253_506_seg22 : Segment 3125 4400509 3694337 1140618 := by constructor; decide +kernel
    have at_253_506_seg23 : Segment 3125 4600509 1140618 1145947 := by constructor; decide +kernel
    have at_253_506_seg24 : Segment 3125 4800509 1145947 4580748 := by constructor; decide +kernel
    have at_253_506_seg25 : Segment 3125 5000509 4580748 1136119 := by constructor; decide +kernel
    have at_253_506_seg26 : Segment 3125 5200509 1136119 3167618 := by constructor; decide +kernel
    have at_253_506_seg27 : Segment 3125 5400509 3167618 3791783 := by constructor; decide +kernel
    have at_253_506_seg28 : Segment 3125 5600509 3791783 4483840 := by constructor; decide +kernel
    have at_253_506_seg29 : Segment 3125 5800509 4483840 758470 := by constructor; decide +kernel
    have at_253_506_seg30 : Segment 3125 6000509 758470 3908138 := by constructor; decide +kernel
    have at_253_506_seg31 : Segment 3125 6200509 3908138 3914665 := by constructor; decide +kernel
    have at_253_506_seg32 : Segment 3125 6400509 3914665 2510962 := by constructor; decide +kernel
    have at_253_506_seg33 : Segment 3125 6600509 2510962 554556 := by constructor; decide +kernel
    have at_253_506_seg34 : Segment 3125 6800509 554556 4368610 := by constructor; decide +kernel
    have at_253_506_seg35 : Segment 3125 7000509 4368610 618254 := by constructor; decide +kernel
    have at_253_506_seg36 : Segment 3125 7200509 618254 3374111 := by constructor; decide +kernel
    have at_253_506_seg37 : Segment 3125 7400509 3374111 836215 := by constructor; decide +kernel
    have at_253_506_seg38 : Segment 3125 7600509 836215 6857638 := by constructor; decide +kernel
    have at_253_506_seg39 : Segment 3125 7800509 6857638 3720570 := by constructor; decide +kernel
    have at_253_506_seg40 : Segment 3125 8000509 3720570 7659186 := by constructor; decide +kernel
    have at_253_506_seg41 : Segment 3125 8200509 7659186 3145021 := by constructor; decide +kernel
    have at_253_506_seg42 : Segment 3125 8400509 3145021 1171783 := by constructor; decide +kernel
    have at_253_506_seg43 : Segment 3125 8600509 1171783 6087093 := by constructor; decide +kernel
    have at_253_506_seg44 : Segment 3125 8800509 6087093 2445617 := by constructor; decide +kernel
    have at_253_506_seg45 : Segment 3125 9000509 2445617 7100783 := by constructor; decide +kernel
    have at_253_506_seg46 : Segment 3125 9200509 7100783 4611383 := by constructor; decide +kernel
    have at_253_506_seg47 : Segment 3125 9400509 4611383 5848682 := by constructor; decide +kernel
    have at_253_506_seg48 : Segment 3125 9600509 5848682 3959749 := by constructor; decide +kernel
    have at_253_506_seg49 : Segment 3125 9800509 3959749 7238797 := by constructor; decide +kernel
    have at_253_506_seg50 : Segment 3125 10000509 7238797 484885 := by constructor; decide +kernel
    have at_253_506_seg51 : Segment 3125 10200509 484885 5237267 := by constructor; decide +kernel
    have at_253_506_seg52 : Segment 3125 10400509 5237267 3897647 := by constructor; decide +kernel
    have at_253_506_seg53 : Segment 3125 10600509 3897647 573464 := by constructor; decide +kernel
    have at_253_506_seg54 : Segment 3125 10800509 573464 3250357 := by constructor; decide +kernel
    have at_253_506_seg55 : Segment 3125 11000509 3250357 7664566 := by constructor; decide +kernel
    have at_253_506_seg56 : Segment 3125 11200509 7664566 11257184 := by constructor; decide +kernel
    have at_253_506_seg57 : Segment 3125 11400509 11257184 10153403 := by constructor; decide +kernel
    have at_253_506_seg58 : Segment 3125 11600509 10153403 3589910 := by constructor; decide +kernel
    have at_253_506_seg59 : Segment 3125 11800509 3589910 5335677 := by constructor; decide +kernel
    have at_253_506_seg60 : Segment 3125 12000509 5335677 10499819 := by constructor; decide +kernel
    have at_253_506_seg61 : Segment 3125 12200509 10499819 1473971 := by constructor; decide +kernel
    have at_253_506_seg62 : Segment 3125 12400509 1473971 5148601 := by constructor; decide +kernel
    have at_253_506_seg63 : Segment 3125 12600509 5148601 6089293 := by constructor; decide +kernel
    have at_253_506_seg64 : Segment 3125 12800509 6089293 7417511 := by constructor; decide +kernel
    have at_253_506_seg65 : Segment 3125 13000509 7417511 8836682 := by constructor; decide +kernel
    have at_253_506_seg66 : Segment 3125 13200509 8836682 9256435 := by constructor; decide +kernel
    have at_253_506_seg67 : Segment 3125 13400509 9256435 13046117 := by constructor; decide +kernel
    have at_253_506_seg68 : Segment 3125 13600509 13046117 1195275 := by constructor; decide +kernel
    have at_253_506_seg69 : Segment 3125 13800509 1195275 13059302 := by constructor; decide +kernel
    have at_253_506_seg70 : Segment 3125 14000509 13059302 10275704 := by constructor; decide +kernel
    have at_253_506_seg71 : Segment 3125 14200509 10275704 9818639 := by constructor; decide +kernel
    have at_253_506_seg72 : Segment 3125 14400509 9818639 604210 := by constructor; decide +kernel
    have at_253_506_seg73 : Segment 3125 14600509 604210 11955652 := by constructor; decide +kernel
    have at_253_506_seg74 : Segment 3125 14800509 11955652 9368205 := by constructor; decide +kernel
    have at_253_506_seg75 : Segment 3125 15000509 9368205 3290670 := by constructor; decide +kernel
    have at_253_506_seg76 : Segment 3125 15200509 3290670 9584812 := by constructor; decide +kernel
    have at_253_506_seg77 : Segment 3125 15400509 9584812 10590955 := by constructor; decide +kernel
    have at_253_506_seg78 : Segment 3125 15600509 10590955 9660385 := by constructor; decide +kernel
    have at_253_506_seg79 : Segment 3125 15800509 9660385 11007604 := by constructor; decide +kernel
    have at_253_506_seg80 : Segment 3125 16000509 11007604 6031852 := by constructor; decide +kernel
    have at_253_506_seg81 : Segment 3125 16200509 6031852 1487868 := by constructor; decide +kernel
    have at_253_506_seg82 : Segment 3125 16400509 1487868 5545715 := by constructor; decide +kernel
    have at_253_506_seg83 : Segment 3125 16600509 5545715 10748973 := by constructor; decide +kernel
    have at_253_506_seg84 : Segment 3125 16800509 10748973 11183754 := by constructor; decide +kernel
    have at_253_506_seg85 : Segment 3125 17000509 11183754 3530191 := by constructor; decide +kernel
    have at_253_506_seg86 : Segment 3125 17200509 3530191 657759 := by constructor; decide +kernel
    have at_253_506_seg87 : Segment 3125 17400509 657759 11107584 := by constructor; decide +kernel
    have at_253_506_seg88 : Segment 3125 17600509 11107584 9353693 := by constructor; decide +kernel
    have at_253_506_seg89 : Segment 3125 17800509 9353693 8826333 := by constructor; decide +kernel
    have at_253_506_seg90 : Segment 3125 18000509 8826333 5398778 := by constructor; decide +kernel
    have at_253_506_seg91 : Segment 3125 18200509 5398778 4751827 := by constructor; decide +kernel
    have at_253_506_seg92 : Segment 3125 18400509 4751827 11714933 := by constructor; decide +kernel
    have at_253_506_seg93 : Segment 3125 18600509 11714933 1114401 := by constructor; decide +kernel
    have at_253_506_seg94 : Segment 3125 18800509 1114401 16238413 := by constructor; decide +kernel
    have at_253_506_seg95 : Segment 3125 19000509 16238413 9057170 := by constructor; decide +kernel
    have at_253_506_seg96 : Segment 3125 19200509 9057170 1253002 := by constructor; decide +kernel
    have at_253_506_seg97 : Segment 3125 19400509 1253002 6587357 := by constructor; decide +kernel
    have at_253_506_seg98 : Segment 3125 19600509 6587357 2744402 := by constructor; decide +kernel
    have at_253_506_seg99 : Segment 3125 19800509 2744402 2744400 := by constructor; decide +kernel
    have at_253_506_seg100 : Segment 3125 20000509 2744400 3339991 := by constructor; decide +kernel
    have at_253_506_seg101 : Segment 3125 20200509 3339991 591096 := by constructor; decide +kernel
    have at_253_506_seg102 : Segment 3125 20400509 591096 17573329 := by constructor; decide +kernel
    have at_253_506_seg103 : Segment 3125 20600509 17573329 7853769 := by constructor; decide +kernel
    have at_253_506_seg104 : Segment 3125 20800509 7853769 6253858 := by constructor; decide +kernel
    have at_253_506_seg105 : Segment 3125 21000509 6253858 1057009 := by constructor; decide +kernel
    have at_253_506_seg106 : Segment 3125 21200509 1057009 15151857 := by constructor; decide +kernel
    have at_253_506_seg107 : Segment 3125 21400509 15151857 1605566 := by constructor; decide +kernel
    have at_253_506_seg108 : Segment 3125 21600509 1605566 9778265 := by constructor; decide +kernel
    have at_253_506_seg109 : Segment 3125 21800509 9778265 17010606 := by constructor; decide +kernel
    have at_253_506_seg110 : Segment 3125 22000509 17010606 1757989 := by constructor; decide +kernel
    have at_253_506_seg111 : Segment 3125 22200509 1757989 11998335 := by constructor; decide +kernel
    have at_253_506_seg112 : Segment 3125 22400509 11998335 8594410 := by constructor; decide +kernel
    have at_253_506_seg113 : Segment 3125 22600509 8594410 8126650 := by constructor; decide +kernel
    have at_253_506_seg114 : Segment 3125 22800509 8126650 7398234 := by constructor; decide +kernel
    have at_253_506_seg115 : Segment 3125 23000509 7398234 13062691 := by constructor; decide +kernel
    have at_253_506_seg116 : Segment 3125 23200509 13062691 20330100 := by constructor; decide +kernel
    have at_253_506_seg117 : Segment 3125 23400509 20330100 10024607 := by constructor; decide +kernel
    have at_253_506_seg118 : Segment 3125 23600509 10024607 1851052 := by constructor; decide +kernel
    have at_253_506_seg119 : Segment 3125 23800509 1851052 16689980 := by constructor; decide +kernel
    have at_253_506_seg120 : Segment 3125 24000509 16689980 23193152 := by constructor; decide +kernel
    have at_253_506_seg121 : Segment 3125 24200509 23193152 274691 := by constructor; decide +kernel
    have at_253_506_seg122 : Segment 3125 24400509 274691 6603004 := by constructor; decide +kernel
    have at_253_506_seg123 : Segment 3125 24600509 6603004 8882370 := by constructor; decide +kernel
    have at_253_506_seg124 : Segment 3125 24800509 8882370 21770526 := by constructor; decide +kernel
    have at_253_506_seg125 : Segment 3125 25000509 21770526 14302947 := by constructor; decide +kernel
    have at_253_506_seg126 : Segment 3125 25200509 14302947 24622068 := by constructor; decide +kernel
    have at_253_506_seg127 : Segment 3125 25400509 24622068 535847 := by constructor; decide +kernel
    have at_253_506_seg128 : Segment 3125 25600509 535847 8762092 := by constructor; decide +kernel
    have at_253_506_seg129 : Segment 3125 25800509 8762092 6226487 := by constructor; decide +kernel
    have at_253_506_seg130 : Segment 3125 26000509 6226487 25033318 := by constructor; decide +kernel
    have at_253_506_seg131 : Segment 3125 26200509 25033318 2792916 := by constructor; decide +kernel
    have at_253_506_seg132 : Segment 3125 26400509 2792916 17098727 := by constructor; decide +kernel
    have at_253_506_seg133 : Segment 3125 26600509 17098727 13347989 := by constructor; decide +kernel
    have at_253_506_seg134 : Segment 3125 26800509 13347989 16383524 := by constructor; decide +kernel
    have at_253_506_seg135 : Segment 3125 27000509 16383524 12013406 := by constructor; decide +kernel
    have at_253_506_seg136 : Segment 3125 27200509 12013406 17471397 := by constructor; decide +kernel
    have at_253_506_seg137 : Segment 3125 27400509 17471397 19572056 := by constructor; decide +kernel
    have at_253_506_seg138 : Segment 3125 27600509 19572056 15132607 := by constructor; decide +kernel
    have at_253_506_seg139 : Segment 3125 27800509 15132607 18006033 := by constructor; decide +kernel
    have at_253_506_seg140 : Segment 3125 28000509 18006033 19967448 := by constructor; decide +kernel
    have at_253_506_seg141 : Segment 3125 28200509 19967448 1169804 := by constructor; decide +kernel
    have at_253_506_seg142 : Segment 3125 28400509 1169804 20461434 := by constructor; decide +kernel
    have at_253_506_seg143 : Segment 3125 28600509 20461434 6909407 := by constructor; decide +kernel
    have at_253_506_seg144 : Segment 3125 28800509 6909407 225337 := by constructor; decide +kernel
    have at_253_506_seg145 : Segment 3125 29000509 225337 5708413 := by constructor; decide +kernel
    have at_253_506_seg146 : Segment 3125 29200509 5708413 3946501 := by constructor; decide +kernel
    have at_253_506_seg147 : Segment 3125 29400509 3946501 19525162 := by constructor; decide +kernel
    have at_253_506_seg148 : Segment 3125 29600509 19525162 22001814 := by constructor; decide +kernel
    have at_253_506_seg149 : Segment 3125 29800509 22001814 8629483 := by constructor; decide +kernel
    have at_253_506_seg150 : Segment 3125 30000509 8629483 16226351 := by constructor; decide +kernel
    have at_253_506_seg151 : Segment 3125 30200509 16226351 683944 := by constructor; decide +kernel
    have at_253_506_seg152 : Segment 3125 30400509 683944 494026 := by constructor; decide +kernel
    have at_253_506_seg153 : Segment 3125 30600509 494026 21110576 := by constructor; decide +kernel
    have at_253_506_seg154 : Segment 3125 30800509 21110576 285210 := by constructor; decide +kernel
    have at_253_506_seg155 : Segment 3125 31000509 285210 8514097 := by constructor; decide +kernel
    have at_253_506_seg156 : Segment 3125 31200509 8514097 6971375 := by constructor; decide +kernel
    have at_253_506_seg157 : Segment 3125 31400509 6971375 20789919 := by constructor; decide +kernel
    have at_253_506_seg158 : Segment 3125 31600509 20789919 10750206 := by constructor; decide +kernel
    have at_253_506_seg159 : Segment 3125 31800509 10750206 13490959 := by constructor; decide +kernel
    have at_253_506_seg160 : Segment 3125 32000509 13490959 24768005 := by constructor; decide +kernel
    have at_253_506_seg161 : Segment 3125 32200509 24768005 9460855 := by constructor; decide +kernel
    have at_253_506_seg162 : Segment 3125 32400509 9460855 14059129 := by constructor; decide +kernel
    have at_253_506_seg163 : Segment 3125 32600509 14059129 1208300 := by constructor; decide +kernel
    have at_253_506_seg164 : Segment 3125 32800509 1208300 6539443 := by constructor; decide +kernel
    have at_253_506_seg165 : Segment 3125 33000509 6539443 5908162 := by constructor; decide +kernel
    have at_253_506_seg166 : Segment 3125 33200509 5908162 32476956 := by constructor; decide +kernel
    have at_253_506_seg167 : Segment 3125 33400509 32476956 20980046 := by constructor; decide +kernel
    have at_253_506_seg168 : Segment 3125 33600509 20980046 29561229 := by constructor; decide +kernel
    have at_253_506_seg169 : Segment 3125 33800509 29561229 21430057 := by constructor; decide +kernel
    have at_253_506_seg170 : Segment 3125 34000509 21430057 27544132 := by constructor; decide +kernel
    have at_253_506_seg171 : Segment 3125 34200509 27544132 31134864 := by constructor; decide +kernel
    have at_253_506_seg172 : Segment 3125 34400509 31134864 20796652 := by constructor; decide +kernel
    have at_253_506_seg173 : Segment 3125 34600509 20796652 25920142 := by constructor; decide +kernel
    have at_253_506_seg174 : Segment 3125 34800509 25920142 34825955 := by constructor; decide +kernel
    have at_253_506_seg175 : Segment 3125 35000509 34825955 5285417 := by constructor; decide +kernel
    have at_253_506_seg176 : Segment 3125 35200509 5285417 11717660 := by constructor; decide +kernel
    have at_253_506_seg177 : Segment 3125 35400509 11717660 30526763 := by constructor; decide +kernel
    have at_253_506_seg178 : Segment 3125 35600509 30526763 33338792 := by constructor; decide +kernel
    have at_253_506_seg179 : Segment 3125 35800509 33338792 27698854 := by constructor; decide +kernel
    have at_253_506_seg180 : Segment 3125 36000509 27698854 1926419 := by constructor; decide +kernel
    have at_253_506_seg181 : Segment 3125 36200509 1926419 24295801 := by constructor; decide +kernel
    have at_253_506_seg182 : Segment 3125 36400509 24295801 8201088 := by constructor; decide +kernel
    have at_253_506_seg183 : Segment 3125 36600509 8201088 1335190 := by constructor; decide +kernel
    have at_253_506_seg184 : Segment 3125 36800509 1335190 18892563 := by constructor; decide +kernel
    have at_253_506_seg185 : Segment 3125 37000509 18892563 15956004 := by constructor; decide +kernel
    have at_253_506_seg186 : Segment 3125 37200509 15956004 630129 := by constructor; decide +kernel
    have at_253_506_seg187 : Segment 3125 37400509 630129 20233771 := by constructor; decide +kernel
    have at_253_506_seg188 : Segment 3125 37600509 20233771 34124959 := by constructor; decide +kernel
    have at_253_506_seg189 : Segment 3125 37800509 34124959 7954979 := by constructor; decide +kernel
    have at_253_506_seg190 : Segment 3125 38000509 7954979 13329788 := by constructor; decide +kernel
    have at_253_506_seg191 : Segment 3125 38200509 13329788 6286535 := by constructor; decide +kernel
    have at_253_506_seg192 : Segment 3125 38400509 6286535 16263027 := by constructor; decide +kernel
    have at_253_506_seg193 : Segment 3125 38600509 16263027 17523572 := by constructor; decide +kernel
    have at_253_506_seg194 : Segment 3125 38800509 17523572 25259552 := by constructor; decide +kernel
    have at_253_506_seg195 : Segment 3125 39000509 25259552 35381163 := by constructor; decide +kernel
    have at_253_506_seg196 : Segment 2990 39200509 35381163 35651998 := by constructor; decide +kernel
    have at_253_506_seg0_total : Segment 25000 509 506 809798 :=
      (chain (chain (chain at_253_506_seg0 at_253_506_seg1) (chain at_253_506_seg2 at_253_506_seg3)) (chain (chain at_253_506_seg4 at_253_506_seg5) (chain at_253_506_seg6 at_253_506_seg7)))
    have at_253_506_seg8_total : Segment 25000 1600509 809798 2389857 :=
      (chain (chain (chain at_253_506_seg8 at_253_506_seg9) (chain at_253_506_seg10 at_253_506_seg11)) (chain (chain at_253_506_seg12 at_253_506_seg13) (chain at_253_506_seg14 at_253_506_seg15)))
    have at_253_506_seg16_total : Segment 25000 3200509 2389857 1145947 :=
      (chain (chain (chain at_253_506_seg16 at_253_506_seg17) (chain at_253_506_seg18 at_253_506_seg19)) (chain (chain at_253_506_seg20 at_253_506_seg21) (chain at_253_506_seg22 at_253_506_seg23)))
    have at_253_506_seg24_total : Segment 25000 4800509 1145947 3914665 :=
      (chain (chain (chain at_253_506_seg24 at_253_506_seg25) (chain at_253_506_seg26 at_253_506_seg27)) (chain (chain at_253_506_seg28 at_253_506_seg29) (chain at_253_506_seg30 at_253_506_seg31)))
    have at_253_506_seg32_total : Segment 25000 6400509 3914665 3720570 :=
      (chain (chain (chain at_253_506_seg32 at_253_506_seg33) (chain at_253_506_seg34 at_253_506_seg35)) (chain (chain at_253_506_seg36 at_253_506_seg37) (chain at_253_506_seg38 at_253_506_seg39)))
    have at_253_506_seg40_total : Segment 25000 8000509 3720570 5848682 :=
      (chain (chain (chain at_253_506_seg40 at_253_506_seg41) (chain at_253_506_seg42 at_253_506_seg43)) (chain (chain at_253_506_seg44 at_253_506_seg45) (chain at_253_506_seg46 at_253_506_seg47)))
    have at_253_506_seg48_total : Segment 25000 9600509 5848682 7664566 :=
      (chain (chain (chain at_253_506_seg48 at_253_506_seg49) (chain at_253_506_seg50 at_253_506_seg51)) (chain (chain at_253_506_seg52 at_253_506_seg53) (chain at_253_506_seg54 at_253_506_seg55)))
    have at_253_506_seg56_total : Segment 25000 11200509 7664566 6089293 :=
      (chain (chain (chain at_253_506_seg56 at_253_506_seg57) (chain at_253_506_seg58 at_253_506_seg59)) (chain (chain at_253_506_seg60 at_253_506_seg61) (chain at_253_506_seg62 at_253_506_seg63)))
    have at_253_506_seg64_total : Segment 25000 12800509 6089293 9818639 :=
      (chain (chain (chain at_253_506_seg64 at_253_506_seg65) (chain at_253_506_seg66 at_253_506_seg67)) (chain (chain at_253_506_seg68 at_253_506_seg69) (chain at_253_506_seg70 at_253_506_seg71)))
    have at_253_506_seg72_total : Segment 25000 14400509 9818639 11007604 :=
      (chain (chain (chain at_253_506_seg72 at_253_506_seg73) (chain at_253_506_seg74 at_253_506_seg75)) (chain (chain at_253_506_seg76 at_253_506_seg77) (chain at_253_506_seg78 at_253_506_seg79)))
    have at_253_506_seg80_total : Segment 25000 16000509 11007604 11107584 :=
      (chain (chain (chain at_253_506_seg80 at_253_506_seg81) (chain at_253_506_seg82 at_253_506_seg83)) (chain (chain at_253_506_seg84 at_253_506_seg85) (chain at_253_506_seg86 at_253_506_seg87)))
    have at_253_506_seg88_total : Segment 25000 17600509 11107584 9057170 :=
      (chain (chain (chain at_253_506_seg88 at_253_506_seg89) (chain at_253_506_seg90 at_253_506_seg91)) (chain (chain at_253_506_seg92 at_253_506_seg93) (chain at_253_506_seg94 at_253_506_seg95)))
    have at_253_506_seg96_total : Segment 25000 19200509 9057170 7853769 :=
      (chain (chain (chain at_253_506_seg96 at_253_506_seg97) (chain at_253_506_seg98 at_253_506_seg99)) (chain (chain at_253_506_seg100 at_253_506_seg101) (chain at_253_506_seg102 at_253_506_seg103)))
    have at_253_506_seg104_total : Segment 25000 20800509 7853769 11998335 :=
      (chain (chain (chain at_253_506_seg104 at_253_506_seg105) (chain at_253_506_seg106 at_253_506_seg107)) (chain (chain at_253_506_seg108 at_253_506_seg109) (chain at_253_506_seg110 at_253_506_seg111)))
    have at_253_506_seg112_total : Segment 25000 22400509 11998335 16689980 :=
      (chain (chain (chain at_253_506_seg112 at_253_506_seg113) (chain at_253_506_seg114 at_253_506_seg115)) (chain (chain at_253_506_seg116 at_253_506_seg117) (chain at_253_506_seg118 at_253_506_seg119)))
    have at_253_506_seg120_total : Segment 25000 24000509 16689980 535847 :=
      (chain (chain (chain at_253_506_seg120 at_253_506_seg121) (chain at_253_506_seg122 at_253_506_seg123)) (chain (chain at_253_506_seg124 at_253_506_seg125) (chain at_253_506_seg126 at_253_506_seg127)))
    have at_253_506_seg128_total : Segment 25000 25600509 535847 12013406 :=
      (chain (chain (chain at_253_506_seg128 at_253_506_seg129) (chain at_253_506_seg130 at_253_506_seg131)) (chain (chain at_253_506_seg132 at_253_506_seg133) (chain at_253_506_seg134 at_253_506_seg135)))
    have at_253_506_seg136_total : Segment 25000 27200509 12013406 6909407 :=
      (chain (chain (chain at_253_506_seg136 at_253_506_seg137) (chain at_253_506_seg138 at_253_506_seg139)) (chain (chain at_253_506_seg140 at_253_506_seg141) (chain at_253_506_seg142 at_253_506_seg143)))
    have at_253_506_seg144_total : Segment 25000 28800509 6909407 683944 :=
      (chain (chain (chain at_253_506_seg144 at_253_506_seg145) (chain at_253_506_seg146 at_253_506_seg147)) (chain (chain at_253_506_seg148 at_253_506_seg149) (chain at_253_506_seg150 at_253_506_seg151)))
    have at_253_506_seg152_total : Segment 25000 30400509 683944 13490959 :=
      (chain (chain (chain at_253_506_seg152 at_253_506_seg153) (chain at_253_506_seg154 at_253_506_seg155)) (chain (chain at_253_506_seg156 at_253_506_seg157) (chain at_253_506_seg158 at_253_506_seg159)))
    have at_253_506_seg160_total : Segment 25000 32000509 13490959 20980046 :=
      (chain (chain (chain at_253_506_seg160 at_253_506_seg161) (chain at_253_506_seg162 at_253_506_seg163)) (chain (chain at_253_506_seg164 at_253_506_seg165) (chain at_253_506_seg166 at_253_506_seg167)))
    have at_253_506_seg168_total : Segment 25000 33600509 20980046 5285417 :=
      (chain (chain (chain at_253_506_seg168 at_253_506_seg169) (chain at_253_506_seg170 at_253_506_seg171)) (chain (chain at_253_506_seg172 at_253_506_seg173) (chain at_253_506_seg174 at_253_506_seg175)))
    have at_253_506_seg176_total : Segment 25000 35200509 5285417 1335190 :=
      (chain (chain (chain at_253_506_seg176 at_253_506_seg177) (chain at_253_506_seg178 at_253_506_seg179)) (chain (chain at_253_506_seg180 at_253_506_seg181) (chain at_253_506_seg182 at_253_506_seg183)))
    have at_253_506_seg184_total : Segment 25000 36800509 1335190 6286535 :=
      (chain (chain (chain at_253_506_seg184 at_253_506_seg185) (chain at_253_506_seg186 at_253_506_seg187)) (chain (chain at_253_506_seg188 at_253_506_seg189) (chain at_253_506_seg190 at_253_506_seg191)))
    have at_253_506_seg192_total : Segment 15490 38400509 6286535 35651998 :=
      (chain (chain at_253_506_seg192 at_253_506_seg193) (chain at_253_506_seg194 (chain at_253_506_seg195 at_253_506_seg196)))
    exact cert (k := 615490) (r := 14) (b := 35651998)
      (chain (chain (chain (chain at_253_506_seg0_total (chain at_253_506_seg8_total at_253_506_seg16_total)) (chain at_253_506_seg24_total (chain at_253_506_seg32_total at_253_506_seg40_total))) (chain (chain at_253_506_seg48_total (chain at_253_506_seg56_total at_253_506_seg64_total)) (chain at_253_506_seg72_total (chain at_253_506_seg80_total at_253_506_seg88_total)))) (chain (chain (chain at_253_506_seg96_total (chain at_253_506_seg104_total at_253_506_seg112_total)) (chain at_253_506_seg120_total (chain at_253_506_seg128_total at_253_506_seg136_total))) (chain (chain at_253_506_seg144_total (chain at_253_506_seg152_total at_253_506_seg160_total)) (chain (chain at_253_506_seg168_total at_253_506_seg176_total) (chain at_253_506_seg184_total at_253_506_seg192_total)))))
      (by decide +kernel)
  have at_253_504 : Hit 253 504 :=
    cert (k := 6) (r := 6) (b := 286)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_254_508 : Hit 254 508 :=
    cert (k := 3) (r := 1) (b := 175)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_254_506 : Hit 254 506 :=
    cert (k := 1) (r := 20) (b := 128)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_255_510 : Hit 255 510 :=
    cert (k := 18) (r := 0) (b := 831)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_255_508 : Hit 255 508 :=
    cert (k := 99) (r := 8) (b := 6649)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_256_512 : Hit 256 512 :=
    cert (k := 2) (r := 13) (b := 191)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_256_510 : Hit 256 510 :=
    cert (k := 6) (r := 23) (b := 330)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_257_514 : Hit 257 514 :=
    cert (k := 1671) (r := 29) (b := 26316)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_257_512 : Hit 257 512 :=
    cert (k := 720) (r := 4) (b := 30579)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_258_516 : Hit 258 516 :=
    cert (k := 87) (r := 19) (b := 1122)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_258_514 : Hit 258 514 :=
    cert (k := 108) (r := 27) (b := 4513)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_259_518 : Hit 259 518 :=
    cert (k := 32) (r := 26) (b := 1917)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_259_516 : Hit 259 516 :=
    cert (k := 8) (r := 3) (b := 710)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_260_520 : Hit 260 520 :=
    cert (k := 46) (r := 18) (b := 2097)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_260_518 : Hit 260 518 :=
    cert (k := 4) (r := 15) (b := 767)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_261_522 : Hit 261 522 := by
    have at_261_522_seg0 : Segment 3125 525 522 141116 := by constructor; decide +kernel
    have at_261_522_seg1 : Segment 3125 200525 141116 22478 := by constructor; decide +kernel
    have at_261_522_seg2 : Segment 3125 400525 22478 254947 := by constructor; decide +kernel
    have at_261_522_seg3 : Segment 137 600525 254947 118751 := by constructor; decide +kernel
    have at_261_522_seg0_total : Segment 9512 525 522 118751 :=
      (chain (chain at_261_522_seg0 at_261_522_seg1) (chain at_261_522_seg2 at_261_522_seg3))
    exact cert (k := 9512) (r := 22) (b := 118751)
      at_261_522_seg0_total
      (by decide +kernel)
  have at_261_520 : Hit 261 520 :=
    cert (k := 11) (r := 3) (b := 538)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_262_524 : Hit 262 524 :=
    cert (k := 92) (r := 8) (b := 2945)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_262_522 : Hit 262 522 :=
    cert (k := 272) (r := 0) (b := 8966)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_263_526 : Hit 263 526 :=
    cert (k := 13) (r := 7) (b := 909)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_263_524 : Hit 263 524 :=
    cert (k := 10) (r := 0) (b := 583)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_264_528 : Hit 264 528 :=
    cert (k := 67) (r := 15) (b := 2063)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_264_526 : Hit 264 526 :=
    cert (k := 16) (r := 31) (b := 347)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_265_530 : Hit 265 530 :=
    cert (k := 1134) (r := 27) (b := 21981)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_265_528 : Hit 265 528 :=
    cert (k := 7) (r := 12) (b := 704)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_266_532 : Hit 266 532 :=
    cert (k := 7) (r := 19) (b := 554)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_266_530 : Hit 266 530 :=
    cert (k := 212) (r := 17) (b := 543)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_267_534 : Hit 267 534 := by
    have at_267_534_seg0 : Segment 3125 537 534 182620 := by constructor; decide +kernel
    have at_267_534_seg1 : Segment 854 200537 182620 155508 := by constructor; decide +kernel
    have at_267_534_seg0_total : Segment 3979 537 534 155508 :=
      (chain at_267_534_seg0 at_267_534_seg1)
    exact cert (k := 3979) (r := 5) (b := 155508)
      at_267_534_seg0_total
      (by decide +kernel)
  have at_267_532 : Hit 267 532 :=
    cert (k := 1) (r := 11) (b := 41)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_268_536 : Hit 268 536 :=
    cert (k := 11) (r := 5) (b := 874)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_268_534 : Hit 268 534 :=
    cert (k := 4) (r := 8) (b := 520)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_269_538 : Hit 269 538 :=
    cert (k := 9) (r := 6) (b := 78)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_269_536 : Hit 269 536 := by
    have at_269_536_seg0 : Segment 3125 541 536 112630 := by constructor; decide +kernel
    have at_269_536_seg1 : Segment 3125 200541 112630 148477 := by constructor; decide +kernel
    have at_269_536_seg2 : Segment 3125 400541 148477 445270 := by constructor; decide +kernel
    have at_269_536_seg3 : Segment 3125 600541 445270 579491 := by constructor; decide +kernel
    have at_269_536_seg4 : Segment 1625 800541 579491 720806 := by constructor; decide +kernel
    have at_269_536_seg0_total : Segment 14125 541 536 720806 :=
      (chain (chain at_269_536_seg0 at_269_536_seg1) (chain at_269_536_seg2 (chain at_269_536_seg3 at_269_536_seg4)))
    exact cert (k := 14125) (r := 5) (b := 720806)
      at_269_536_seg0_total
      (by decide +kernel)
  have at_270_540 : Hit 270 540 :=
    cert (k := 5) (r := 29) (b := 184)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_270_538 : Hit 270 538 :=
    cert (k := 33) (r := 30) (b := 1851)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_271_542 : Hit 271 542 :=
    cert (k := 2) (r := 4) (b := 189)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_271_540 : Hit 271 540 :=
    cert (k := 4) (r := 18) (b := 725)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_272_544 : Hit 272 544 :=
    cert (k := 1) (r := 24) (b := 114)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_272_542 : Hit 272 542 :=
    cert (k := 49) (r := 13) (b := 1921)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_273_546 : Hit 273 546 :=
    cert (k := 4) (r := 20) (b := 114)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_273_544 : Hit 273 544 :=
    cert (k := 6) (r := 27) (b := 505)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_274_548 : Hit 274 548 :=
    cert (k := 84) (r := 22) (b := 707)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_274_546 : Hit 274 546 :=
    cert (k := 230) (r := 19) (b := 8104)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_275_550 : Hit 275 550 :=
    cert (k := 38) (r := 11) (b := 194)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_275_548 : Hit 275 548 :=
    cert (k := 14) (r := 21) (b := 184)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_276_552 : Hit 276 552 := by
    have at_276_552_seg0 : Segment 3125 555 552 7728 := by constructor; decide +kernel
    have at_276_552_seg1 : Segment 3125 200555 7728 12416 := by constructor; decide +kernel
    have at_276_552_seg2 : Segment 2995 400555 12416 556071 := by constructor; decide +kernel
    have at_276_552_seg0_total : Segment 9245 555 552 556071 :=
      (chain at_276_552_seg0 (chain at_276_552_seg1 at_276_552_seg2))
    exact cert (k := 9245) (r := 30) (b := 556071)
      at_276_552_seg0_total
      (by decide +kernel)
  have at_276_550 : Hit 276 550 :=
    cert (k := 26) (r := 17) (b := 1683)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_277_554 : Hit 277 554 :=
    cert (k := 99) (r := 15) (b := 4003)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_277_552 : Hit 277 552 :=
    cert (k := 62) (r := 6) (b := 4278)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_278_556 : Hit 278 556 :=
    cert (k := 127) (r := 8) (b := 7788)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_278_554 : Hit 278 554 :=
    cert (k := 38) (r := 3) (b := 2430)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_279_558 : Hit 279 558 :=
    cert (k := 71) (r := 23) (b := 2079)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_279_556 : Hit 279 556 :=
    cert (k := 214) (r := 27) (b := 5195)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_280_560 : Hit 280 560 :=
    cert (k := 9) (r := 25) (b := 708)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_280_558 : Hit 280 558 :=
    cert (k := 38) (r := 9) (b := 974)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_281_562 : Hit 281 562 :=
    cert (k := 281) (r := 10) (b := 6168)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_281_560 : Hit 281 560 :=
    cert (k := 13) (r := 15) (b := 1102)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_282_564 : Hit 282 564 :=
    cert (k := 178) (r := 29) (b := 8392)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_282_562 : Hit 282 562 :=
    cert (k := 147) (r := 25) (b := 8465)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_283_566 : Hit 283 566 :=
    cert (k := 329) (r := 7) (b := 12417)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_283_564 : Hit 283 564 :=
    cert (k := 17) (r := 1) (b := 1242)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_284_568 : Hit 284 568 :=
    cert (k := 10) (r := 2) (b := 454)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_284_566 : Hit 284 566 := by
    have at_284_566_seg0 : Segment 3125 571 566 24744 := by constructor; decide +kernel
    have at_284_566_seg1 : Segment 3125 200571 24744 390141 := by constructor; decide +kernel
    have at_284_566_seg2 : Segment 3125 400571 390141 118134 := by constructor; decide +kernel
    have at_284_566_seg3 : Segment 3125 600571 118134 242358 := by constructor; decide +kernel
    have at_284_566_seg4 : Segment 3125 800571 242358 406051 := by constructor; decide +kernel
    have at_284_566_seg5 : Segment 3125 1000571 406051 926333 := by constructor; decide +kernel
    have at_284_566_seg6 : Segment 3125 1200571 926333 641396 := by constructor; decide +kernel
    have at_284_566_seg7 : Segment 3125 1400571 641396 678996 := by constructor; decide +kernel
    have at_284_566_seg8 : Segment 3125 1600571 678996 1074944 := by constructor; decide +kernel
    have at_284_566_seg9 : Segment 3125 1800571 1074944 1510984 := by constructor; decide +kernel
    have at_284_566_seg10 : Segment 3125 2000571 1510984 1204 := by constructor; decide +kernel
    have at_284_566_seg11 : Segment 3125 2200571 1204 914586 := by constructor; decide +kernel
    have at_284_566_seg12 : Segment 3125 2400571 914586 1958336 := by constructor; decide +kernel
    have at_284_566_seg13 : Segment 3125 2600571 1958336 442127 := by constructor; decide +kernel
    have at_284_566_seg14 : Segment 3125 2800571 442127 586252 := by constructor; decide +kernel
    have at_284_566_seg15 : Segment 3125 3000571 586252 2016468 := by constructor; decide +kernel
    have at_284_566_seg16 : Segment 3125 3200571 2016468 2660097 := by constructor; decide +kernel
    have at_284_566_seg17 : Segment 3125 3400571 2660097 1713736 := by constructor; decide +kernel
    have at_284_566_seg18 : Segment 3125 3600571 1713736 962928 := by constructor; decide +kernel
    have at_284_566_seg19 : Segment 3125 3800571 962928 2221925 := by constructor; decide +kernel
    have at_284_566_seg20 : Segment 3125 4000571 2221925 1349658 := by constructor; decide +kernel
    have at_284_566_seg21 : Segment 3125 4200571 1349658 2604325 := by constructor; decide +kernel
    have at_284_566_seg22 : Segment 3125 4400571 2604325 2529971 := by constructor; decide +kernel
    have at_284_566_seg23 : Segment 3125 4600571 2529971 2730647 := by constructor; decide +kernel
    have at_284_566_seg24 : Segment 3125 4800571 2730647 3200354 := by constructor; decide +kernel
    have at_284_566_seg25 : Segment 3125 5000571 3200354 3698685 := by constructor; decide +kernel
    have at_284_566_seg26 : Segment 3125 5200571 3698685 582057 := by constructor; decide +kernel
    have at_284_566_seg27 : Segment 3125 5400571 582057 83702 := by constructor; decide +kernel
    have at_284_566_seg28 : Segment 3125 5600571 83702 2111898 := by constructor; decide +kernel
    have at_284_566_seg29 : Segment 3125 5800571 2111898 831550 := by constructor; decide +kernel
    have at_284_566_seg30 : Segment 3125 6000571 831550 4975408 := by constructor; decide +kernel
    have at_284_566_seg31 : Segment 3125 6200571 4975408 5679901 := by constructor; decide +kernel
    have at_284_566_seg32 : Segment 3125 6400571 5679901 3378160 := by constructor; decide +kernel
    have at_284_566_seg33 : Segment 3125 6600571 3378160 1358131 := by constructor; decide +kernel
    have at_284_566_seg34 : Segment 3125 6800571 1358131 5424029 := by constructor; decide +kernel
    have at_284_566_seg35 : Segment 3125 7000571 5424029 6846501 := by constructor; decide +kernel
    have at_284_566_seg36 : Segment 3125 7200571 6846501 1775077 := by constructor; decide +kernel
    have at_284_566_seg37 : Segment 3125 7400571 1775077 1657581 := by constructor; decide +kernel
    have at_284_566_seg38 : Segment 3125 7600571 1657581 2286427 := by constructor; decide +kernel
    have at_284_566_seg39 : Segment 3125 7800571 2286427 1383981 := by constructor; decide +kernel
    have at_284_566_seg40 : Segment 3125 8000571 1383981 5704723 := by constructor; decide +kernel
    have at_284_566_seg41 : Segment 3125 8200571 5704723 5144624 := by constructor; decide +kernel
    have at_284_566_seg42 : Segment 3125 8400571 5144624 7366398 := by constructor; decide +kernel
    have at_284_566_seg43 : Segment 3125 8600571 7366398 3833723 := by constructor; decide +kernel
    have at_284_566_seg44 : Segment 3125 8800571 3833723 3012094 := by constructor; decide +kernel
    have at_284_566_seg45 : Segment 3125 9000571 3012094 8845508 := by constructor; decide +kernel
    have at_284_566_seg46 : Segment 3125 9200571 8845508 2650251 := by constructor; decide +kernel
    have at_284_566_seg47 : Segment 3125 9400571 2650251 4551290 := by constructor; decide +kernel
    have at_284_566_seg48 : Segment 3125 9600571 4551290 1420487 := by constructor; decide +kernel
    have at_284_566_seg49 : Segment 3125 9800571 1420487 7121746 := by constructor; decide +kernel
    have at_284_566_seg50 : Segment 3125 10000571 7121746 9694764 := by constructor; decide +kernel
    have at_284_566_seg51 : Segment 3125 10200571 9694764 8057537 := by constructor; decide +kernel
    have at_284_566_seg52 : Segment 3125 10400571 8057537 6556642 := by constructor; decide +kernel
    have at_284_566_seg53 : Segment 3125 10600571 6556642 9035280 := by constructor; decide +kernel
    have at_284_566_seg54 : Segment 3125 10800571 9035280 7122090 := by constructor; decide +kernel
    have at_284_566_seg55 : Segment 3125 11000571 7122090 3365335 := by constructor; decide +kernel
    have at_284_566_seg56 : Segment 3125 11200571 3365335 8948519 := by constructor; decide +kernel
    have at_284_566_seg57 : Segment 3125 11400571 8948519 576241 := by constructor; decide +kernel
    have at_284_566_seg58 : Segment 3125 11600571 576241 9758947 := by constructor; decide +kernel
    have at_284_566_seg59 : Segment 3125 11800571 9758947 2037551 := by constructor; decide +kernel
    have at_284_566_seg60 : Segment 3125 12000571 2037551 6259553 := by constructor; decide +kernel
    have at_284_566_seg61 : Segment 3125 12200571 6259553 3111341 := by constructor; decide +kernel
    have at_284_566_seg62 : Segment 3125 12400571 3111341 10095131 := by constructor; decide +kernel
    have at_284_566_seg63 : Segment 3125 12600571 10095131 6302408 := by constructor; decide +kernel
    have at_284_566_seg64 : Segment 3125 12800571 6302408 12739182 := by constructor; decide +kernel
    have at_284_566_seg65 : Segment 3125 13000571 12739182 12119335 := by constructor; decide +kernel
    have at_284_566_seg66 : Segment 3125 13200571 12119335 5769664 := by constructor; decide +kernel
    have at_284_566_seg67 : Segment 3125 13400571 5769664 9795884 := by constructor; decide +kernel
    have at_284_566_seg68 : Segment 3125 13600571 9795884 10582586 := by constructor; decide +kernel
    have at_284_566_seg69 : Segment 3125 13800571 10582586 5717467 := by constructor; decide +kernel
    have at_284_566_seg70 : Segment 3125 14000571 5717467 10681710 := by constructor; decide +kernel
    have at_284_566_seg71 : Segment 3125 14200571 10681710 8620073 := by constructor; decide +kernel
    have at_284_566_seg72 : Segment 3125 14400571 8620073 1367909 := by constructor; decide +kernel
    have at_284_566_seg73 : Segment 3125 14600571 1367909 8559045 := by constructor; decide +kernel
    have at_284_566_seg74 : Segment 3125 14800571 8559045 7597581 := by constructor; decide +kernel
    have at_284_566_seg75 : Segment 3125 15000571 7597581 9877120 := by constructor; decide +kernel
    have at_284_566_seg76 : Segment 3125 15200571 9877120 13905447 := by constructor; decide +kernel
    have at_284_566_seg77 : Segment 3125 15400571 13905447 7585864 := by constructor; decide +kernel
    have at_284_566_seg78 : Segment 3125 15600571 7585864 8113806 := by constructor; decide +kernel
    have at_284_566_seg79 : Segment 3125 15800571 8113806 11168004 := by constructor; decide +kernel
    have at_284_566_seg80 : Segment 3125 16000571 11168004 7623268 := by constructor; decide +kernel
    have at_284_566_seg81 : Segment 3125 16200571 7623268 9553310 := by constructor; decide +kernel
    have at_284_566_seg82 : Segment 3125 16400571 9553310 12607970 := by constructor; decide +kernel
    have at_284_566_seg83 : Segment 3125 16600571 12607970 9036709 := by constructor; decide +kernel
    have at_284_566_seg84 : Segment 3125 16800571 9036709 13478358 := by constructor; decide +kernel
    have at_284_566_seg85 : Segment 3125 17000571 13478358 5100752 := by constructor; decide +kernel
    have at_284_566_seg86 : Segment 3125 17200571 5100752 13929096 := by constructor; decide +kernel
    have at_284_566_seg87 : Segment 3125 17400571 13929096 6036881 := by constructor; decide +kernel
    have at_284_566_seg88 : Segment 3125 17600571 6036881 12249846 := by constructor; decide +kernel
    have at_284_566_seg89 : Segment 3125 17800571 12249846 14460981 := by constructor; decide +kernel
    have at_284_566_seg90 : Segment 3125 18000571 14460981 12848366 := by constructor; decide +kernel
    have at_284_566_seg91 : Segment 3125 18200571 12848366 14471737 := by constructor; decide +kernel
    have at_284_566_seg92 : Segment 3125 18400571 14471737 14807071 := by constructor; decide +kernel
    have at_284_566_seg93 : Segment 3125 18600571 14807071 5221965 := by constructor; decide +kernel
    have at_284_566_seg94 : Segment 3125 18800571 5221965 16756341 := by constructor; decide +kernel
    have at_284_566_seg95 : Segment 3125 19000571 16756341 15407107 := by constructor; decide +kernel
    have at_284_566_seg96 : Segment 3125 19200571 15407107 847116 := by constructor; decide +kernel
    have at_284_566_seg97 : Segment 3125 19400571 847116 6598915 := by constructor; decide +kernel
    have at_284_566_seg98 : Segment 3125 19600571 6598915 15297406 := by constructor; decide +kernel
    have at_284_566_seg99 : Segment 3125 19800571 15297406 10223288 := by constructor; decide +kernel
    have at_284_566_seg100 : Segment 3125 20000571 10223288 5103501 := by constructor; decide +kernel
    have at_284_566_seg101 : Segment 3125 20200571 5103501 17617865 := by constructor; decide +kernel
    have at_284_566_seg102 : Segment 3125 20400571 17617865 3333073 := by constructor; decide +kernel
    have at_284_566_seg103 : Segment 3125 20600571 3333073 3886955 := by constructor; decide +kernel
    have at_284_566_seg104 : Segment 3125 20800571 3886955 11375537 := by constructor; decide +kernel
    have at_284_566_seg105 : Segment 3125 21000571 11375537 547185 := by constructor; decide +kernel
    have at_284_566_seg106 : Segment 3125 21200571 547185 5111609 := by constructor; decide +kernel
    have at_284_566_seg107 : Segment 3125 21400571 5111609 17676117 := by constructor; decide +kernel
    have at_284_566_seg108 : Segment 3125 21600571 17676117 12704041 := by constructor; decide +kernel
    have at_284_566_seg109 : Segment 3125 21800571 12704041 6093345 := by constructor; decide +kernel
    have at_284_566_seg110 : Segment 3125 22000571 6093345 16032285 := by constructor; decide +kernel
    have at_284_566_seg111 : Segment 3125 22200571 16032285 974985 := by constructor; decide +kernel
    have at_284_566_seg112 : Segment 3125 22400571 974985 5776966 := by constructor; decide +kernel
    have at_284_566_seg113 : Segment 3125 22600571 5776966 2003720 := by constructor; decide +kernel
    have at_284_566_seg114 : Segment 3125 22800571 2003720 14624545 := by constructor; decide +kernel
    have at_284_566_seg115 : Segment 3125 23000571 14624545 6709043 := by constructor; decide +kernel
    have at_284_566_seg116 : Segment 3125 23200571 6709043 22024331 := by constructor; decide +kernel
    have at_284_566_seg117 : Segment 3125 23400571 22024331 22915060 := by constructor; decide +kernel
    have at_284_566_seg118 : Segment 3125 23600571 22915060 15750165 := by constructor; decide +kernel
    have at_284_566_seg119 : Segment 3125 23800571 15750165 7751531 := by constructor; decide +kernel
    have at_284_566_seg120 : Segment 3125 24000571 7751531 18553143 := by constructor; decide +kernel
    have at_284_566_seg121 : Segment 3125 24200571 18553143 4594651 := by constructor; decide +kernel
    have at_284_566_seg122 : Segment 3125 24400571 4594651 12480205 := by constructor; decide +kernel
    have at_284_566_seg123 : Segment 3125 24600571 12480205 22120831 := by constructor; decide +kernel
    have at_284_566_seg124 : Segment 3125 24800571 22120831 17411944 := by constructor; decide +kernel
    have at_284_566_seg125 : Segment 3125 25000571 17411944 12142466 := by constructor; decide +kernel
    have at_284_566_seg126 : Segment 3125 25200571 12142466 24397649 := by constructor; decide +kernel
    have at_284_566_seg127 : Segment 3125 25400571 24397649 1169367 := by constructor; decide +kernel
    have at_284_566_seg128 : Segment 3125 25600571 1169367 23195553 := by constructor; decide +kernel
    have at_284_566_seg129 : Segment 3125 25800571 23195553 21605372 := by constructor; decide +kernel
    have at_284_566_seg130 : Segment 3125 26000571 21605372 3558004 := by constructor; decide +kernel
    have at_284_566_seg131 : Segment 3125 26200571 3558004 6010077 := by constructor; decide +kernel
    have at_284_566_seg132 : Segment 3125 26400571 6010077 2378067 := by constructor; decide +kernel
    have at_284_566_seg133 : Segment 3125 26600571 2378067 23776935 := by constructor; decide +kernel
    have at_284_566_seg134 : Segment 3125 26800571 23776935 1184275 := by constructor; decide +kernel
    have at_284_566_seg135 : Segment 3125 27000571 1184275 10429666 := by constructor; decide +kernel
    have at_284_566_seg136 : Segment 3125 27200571 10429666 14076172 := by constructor; decide +kernel
    have at_284_566_seg137 : Segment 3125 27400571 14076172 7821276 := by constructor; decide +kernel
    have at_284_566_seg138 : Segment 3125 27600571 7821276 7186968 := by constructor; decide +kernel
    have at_284_566_seg139 : Segment 3125 27800571 7186968 26046532 := by constructor; decide +kernel
    have at_284_566_seg140 : Segment 3125 28000571 26046532 6300216 := by constructor; decide +kernel
    have at_284_566_seg141 : Segment 3125 28200571 6300216 21221213 := by constructor; decide +kernel
    have at_284_566_seg142 : Segment 3125 28400571 21221213 17259384 := by constructor; decide +kernel
    have at_284_566_seg143 : Segment 3125 28600571 17259384 6380676 := by constructor; decide +kernel
    have at_284_566_seg144 : Segment 3125 28800571 6380676 23141206 := by constructor; decide +kernel
    have at_284_566_seg145 : Segment 3125 29000571 23141206 8828778 := by constructor; decide +kernel
    have at_284_566_seg146 : Segment 3125 29200571 8828778 19599209 := by constructor; decide +kernel
    have at_284_566_seg147 : Segment 3125 29400571 19599209 2728469 := by constructor; decide +kernel
    have at_284_566_seg148 : Segment 3125 29600571 2728469 20774581 := by constructor; decide +kernel
    have at_284_566_seg149 : Segment 3125 29800571 20774581 27684691 := by constructor; decide +kernel
    have at_284_566_seg150 : Segment 3125 30000571 27684691 15674254 := by constructor; decide +kernel
    have at_284_566_seg151 : Segment 3125 30200571 15674254 19598940 := by constructor; decide +kernel
    have at_284_566_seg152 : Segment 3125 30400571 19598940 14148347 := by constructor; decide +kernel
    have at_284_566_seg153 : Segment 3125 30600571 14148347 18766863 := by constructor; decide +kernel
    have at_284_566_seg154 : Segment 3125 30800571 18766863 25911039 := by constructor; decide +kernel
    have at_284_566_seg155 : Segment 3125 31000571 25911039 2009405 := by constructor; decide +kernel
    have at_284_566_seg156 : Segment 3125 31200571 2009405 8283196 := by constructor; decide +kernel
    have at_284_566_seg157 : Segment 3125 31400571 8283196 21787807 := by constructor; decide +kernel
    have at_284_566_seg158 : Segment 3125 31600571 21787807 13140005 := by constructor; decide +kernel
    have at_284_566_seg159 : Segment 3125 31800571 13140005 1741278 := by constructor; decide +kernel
    have at_284_566_seg160 : Segment 3125 32000571 1741278 14286245 := by constructor; decide +kernel
    have at_284_566_seg161 : Segment 3125 32200571 14286245 9504964 := by constructor; decide +kernel
    have at_284_566_seg162 : Segment 3125 32400571 9504964 27377393 := by constructor; decide +kernel
    have at_284_566_seg163 : Segment 3125 32600571 27377393 17339491 := by constructor; decide +kernel
    have at_284_566_seg164 : Segment 3125 32800571 17339491 13080724 := by constructor; decide +kernel
    have at_284_566_seg165 : Segment 3125 33000571 13080724 24167952 := by constructor; decide +kernel
    have at_284_566_seg166 : Segment 3125 33200571 24167952 23613081 := by constructor; decide +kernel
    have at_284_566_seg167 : Segment 3125 33400571 23613081 5010089 := by constructor; decide +kernel
    have at_284_566_seg168 : Segment 3125 33600571 5010089 29853319 := by constructor; decide +kernel
    have at_284_566_seg169 : Segment 3125 33800571 29853319 24842995 := by constructor; decide +kernel
    have at_284_566_seg170 : Segment 3125 34000571 24842995 31677330 := by constructor; decide +kernel
    have at_284_566_seg171 : Segment 3125 34200571 31677330 13064420 := by constructor; decide +kernel
    have at_284_566_seg172 : Segment 3125 34400571 13064420 13862191 := by constructor; decide +kernel
    have at_284_566_seg173 : Segment 3125 34600571 13862191 1484777 := by constructor; decide +kernel
    have at_284_566_seg174 : Segment 3125 34800571 1484777 29452345 := by constructor; decide +kernel
    have at_284_566_seg175 : Segment 3125 35000571 29452345 24754610 := by constructor; decide +kernel
    have at_284_566_seg176 : Segment 3125 35200571 24754610 9446727 := by constructor; decide +kernel
    have at_284_566_seg177 : Segment 3125 35400571 9446727 1738618 := by constructor; decide +kernel
    have at_284_566_seg178 : Segment 3125 35600571 1738618 3216823 := by constructor; decide +kernel
    have at_284_566_seg179 : Segment 3125 35800571 3216823 10776724 := by constructor; decide +kernel
    have at_284_566_seg180 : Segment 3125 36000571 10776724 30360968 := by constructor; decide +kernel
    have at_284_566_seg181 : Segment 3125 36200571 30360968 34214823 := by constructor; decide +kernel
    have at_284_566_seg182 : Segment 3125 36400571 34214823 26061820 := by constructor; decide +kernel
    have at_284_566_seg183 : Segment 3125 36600571 26061820 26869650 := by constructor; decide +kernel
    have at_284_566_seg184 : Segment 3125 36800571 26869650 5292386 := by constructor; decide +kernel
    have at_284_566_seg185 : Segment 3125 37000571 5292386 5258991 := by constructor; decide +kernel
    have at_284_566_seg186 : Segment 3125 37200571 5258991 17143276 := by constructor; decide +kernel
    have at_284_566_seg187 : Segment 3125 37400571 17143276 31709813 := by constructor; decide +kernel
    have at_284_566_seg188 : Segment 3125 37600571 31709813 27463045 := by constructor; decide +kernel
    have at_284_566_seg189 : Segment 3125 37800571 27463045 17537501 := by constructor; decide +kernel
    have at_284_566_seg190 : Segment 3125 38000571 17537501 3877128 := by constructor; decide +kernel
    have at_284_566_seg191 : Segment 3125 38200571 3877128 30234633 := by constructor; decide +kernel
    have at_284_566_seg192 : Segment 3125 38400571 30234633 19284337 := by constructor; decide +kernel
    have at_284_566_seg193 : Segment 3125 38600571 19284337 14748985 := by constructor; decide +kernel
    have at_284_566_seg194 : Segment 3125 38800571 14748985 22789298 := by constructor; decide +kernel
    have at_284_566_seg195 : Segment 3125 39000571 22789298 20977482 := by constructor; decide +kernel
    have at_284_566_seg196 : Segment 3125 39200571 20977482 22575802 := by constructor; decide +kernel
    have at_284_566_seg197 : Segment 3125 39400571 22575802 19620472 := by constructor; decide +kernel
    have at_284_566_seg198 : Segment 3125 39600571 19620472 18869973 := by constructor; decide +kernel
    have at_284_566_seg199 : Segment 3125 39800571 18869973 31799730 := by constructor; decide +kernel
    have at_284_566_seg200 : Segment 3125 40000571 31799730 33167711 := by constructor; decide +kernel
    have at_284_566_seg201 : Segment 3125 40200571 33167711 34743735 := by constructor; decide +kernel
    have at_284_566_seg202 : Segment 3125 40400571 34743735 17840800 := by constructor; decide +kernel
    have at_284_566_seg203 : Segment 3125 40600571 17840800 18287949 := by constructor; decide +kernel
    have at_284_566_seg204 : Segment 3125 40800571 18287949 22985467 := by constructor; decide +kernel
    have at_284_566_seg205 : Segment 3125 41000571 22985467 15397151 := by constructor; decide +kernel
    have at_284_566_seg206 : Segment 3125 41200571 15397151 2148264 := by constructor; decide +kernel
    have at_284_566_seg207 : Segment 3125 41400571 2148264 14834726 := by constructor; decide +kernel
    have at_284_566_seg208 : Segment 3125 41600571 14834726 25081697 := by constructor; decide +kernel
    have at_284_566_seg209 : Segment 3125 41800571 25081697 19583311 := by constructor; decide +kernel
    have at_284_566_seg210 : Segment 3125 42000571 19583311 26271486 := by constructor; decide +kernel
    have at_284_566_seg211 : Segment 3125 42200571 26271486 2851380 := by constructor; decide +kernel
    have at_284_566_seg212 : Segment 3125 42400571 2851380 17698977 := by constructor; decide +kernel
    have at_284_566_seg213 : Segment 3125 42600571 17698977 2994707 := by constructor; decide +kernel
    have at_284_566_seg214 : Segment 3125 42800571 2994707 21400624 := by constructor; decide +kernel
    have at_284_566_seg215 : Segment 3125 43000571 21400624 25953167 := by constructor; decide +kernel
    have at_284_566_seg216 : Segment 3125 43200571 25953167 22466299 := by constructor; decide +kernel
    have at_284_566_seg217 : Segment 3125 43400571 22466299 41073727 := by constructor; decide +kernel
    have at_284_566_seg218 : Segment 3125 43600571 41073727 22269355 := by constructor; decide +kernel
    have at_284_566_seg219 : Segment 3125 43800571 22269355 17396533 := by constructor; decide +kernel
    have at_284_566_seg220 : Segment 3125 44000571 17396533 3257493 := by constructor; decide +kernel
    have at_284_566_seg221 : Segment 3125 44200571 3257493 15530987 := by constructor; decide +kernel
    have at_284_566_seg222 : Segment 3125 44400571 15530987 39976904 := by constructor; decide +kernel
    have at_284_566_seg223 : Segment 3125 44600571 39976904 9199747 := by constructor; decide +kernel
    have at_284_566_seg224 : Segment 3125 44800571 9199747 44684340 := by constructor; decide +kernel
    have at_284_566_seg225 : Segment 3125 45000571 44684340 39465452 := by constructor; decide +kernel
    have at_284_566_seg226 : Segment 3125 45200571 39465452 44619616 := by constructor; decide +kernel
    have at_284_566_seg227 : Segment 3125 45400571 44619616 20624109 := by constructor; decide +kernel
    have at_284_566_seg228 : Segment 3125 45600571 20624109 18765658 := by constructor; decide +kernel
    have at_284_566_seg229 : Segment 3125 45800571 18765658 434341 := by constructor; decide +kernel
    have at_284_566_seg230 : Segment 3125 46000571 434341 38013808 := by constructor; decide +kernel
    have at_284_566_seg231 : Segment 2900 46200571 38013808 6749550 := by constructor; decide +kernel
    have at_284_566_seg0_total : Segment 25000 571 566 678996 :=
      (chain (chain (chain at_284_566_seg0 at_284_566_seg1) (chain at_284_566_seg2 at_284_566_seg3)) (chain (chain at_284_566_seg4 at_284_566_seg5) (chain at_284_566_seg6 at_284_566_seg7)))
    have at_284_566_seg8_total : Segment 25000 1600571 678996 2016468 :=
      (chain (chain (chain at_284_566_seg8 at_284_566_seg9) (chain at_284_566_seg10 at_284_566_seg11)) (chain (chain at_284_566_seg12 at_284_566_seg13) (chain at_284_566_seg14 at_284_566_seg15)))
    have at_284_566_seg16_total : Segment 25000 3200571 2016468 2730647 :=
      (chain (chain (chain at_284_566_seg16 at_284_566_seg17) (chain at_284_566_seg18 at_284_566_seg19)) (chain (chain at_284_566_seg20 at_284_566_seg21) (chain at_284_566_seg22 at_284_566_seg23)))
    have at_284_566_seg24_total : Segment 25000 4800571 2730647 5679901 :=
      (chain (chain (chain at_284_566_seg24 at_284_566_seg25) (chain at_284_566_seg26 at_284_566_seg27)) (chain (chain at_284_566_seg28 at_284_566_seg29) (chain at_284_566_seg30 at_284_566_seg31)))
    have at_284_566_seg32_total : Segment 25000 6400571 5679901 1383981 :=
      (chain (chain (chain at_284_566_seg32 at_284_566_seg33) (chain at_284_566_seg34 at_284_566_seg35)) (chain (chain at_284_566_seg36 at_284_566_seg37) (chain at_284_566_seg38 at_284_566_seg39)))
    have at_284_566_seg40_total : Segment 25000 8000571 1383981 4551290 :=
      (chain (chain (chain at_284_566_seg40 at_284_566_seg41) (chain at_284_566_seg42 at_284_566_seg43)) (chain (chain at_284_566_seg44 at_284_566_seg45) (chain at_284_566_seg46 at_284_566_seg47)))
    have at_284_566_seg48_total : Segment 25000 9600571 4551290 3365335 :=
      (chain (chain (chain at_284_566_seg48 at_284_566_seg49) (chain at_284_566_seg50 at_284_566_seg51)) (chain (chain at_284_566_seg52 at_284_566_seg53) (chain at_284_566_seg54 at_284_566_seg55)))
    have at_284_566_seg56_total : Segment 25000 11200571 3365335 6302408 :=
      (chain (chain (chain at_284_566_seg56 at_284_566_seg57) (chain at_284_566_seg58 at_284_566_seg59)) (chain (chain at_284_566_seg60 at_284_566_seg61) (chain at_284_566_seg62 at_284_566_seg63)))
    have at_284_566_seg64_total : Segment 25000 12800571 6302408 8620073 :=
      (chain (chain (chain at_284_566_seg64 at_284_566_seg65) (chain at_284_566_seg66 at_284_566_seg67)) (chain (chain at_284_566_seg68 at_284_566_seg69) (chain at_284_566_seg70 at_284_566_seg71)))
    have at_284_566_seg72_total : Segment 25000 14400571 8620073 11168004 :=
      (chain (chain (chain at_284_566_seg72 at_284_566_seg73) (chain at_284_566_seg74 at_284_566_seg75)) (chain (chain at_284_566_seg76 at_284_566_seg77) (chain at_284_566_seg78 at_284_566_seg79)))
    have at_284_566_seg80_total : Segment 25000 16000571 11168004 6036881 :=
      (chain (chain (chain at_284_566_seg80 at_284_566_seg81) (chain at_284_566_seg82 at_284_566_seg83)) (chain (chain at_284_566_seg84 at_284_566_seg85) (chain at_284_566_seg86 at_284_566_seg87)))
    have at_284_566_seg88_total : Segment 25000 17600571 6036881 15407107 :=
      (chain (chain (chain at_284_566_seg88 at_284_566_seg89) (chain at_284_566_seg90 at_284_566_seg91)) (chain (chain at_284_566_seg92 at_284_566_seg93) (chain at_284_566_seg94 at_284_566_seg95)))
    have at_284_566_seg96_total : Segment 25000 19200571 15407107 3886955 :=
      (chain (chain (chain at_284_566_seg96 at_284_566_seg97) (chain at_284_566_seg98 at_284_566_seg99)) (chain (chain at_284_566_seg100 at_284_566_seg101) (chain at_284_566_seg102 at_284_566_seg103)))
    have at_284_566_seg104_total : Segment 25000 20800571 3886955 974985 :=
      (chain (chain (chain at_284_566_seg104 at_284_566_seg105) (chain at_284_566_seg106 at_284_566_seg107)) (chain (chain at_284_566_seg108 at_284_566_seg109) (chain at_284_566_seg110 at_284_566_seg111)))
    have at_284_566_seg112_total : Segment 25000 22400571 974985 7751531 :=
      (chain (chain (chain at_284_566_seg112 at_284_566_seg113) (chain at_284_566_seg114 at_284_566_seg115)) (chain (chain at_284_566_seg116 at_284_566_seg117) (chain at_284_566_seg118 at_284_566_seg119)))
    have at_284_566_seg120_total : Segment 25000 24000571 7751531 1169367 :=
      (chain (chain (chain at_284_566_seg120 at_284_566_seg121) (chain at_284_566_seg122 at_284_566_seg123)) (chain (chain at_284_566_seg124 at_284_566_seg125) (chain at_284_566_seg126 at_284_566_seg127)))
    have at_284_566_seg128_total : Segment 25000 25600571 1169367 10429666 :=
      (chain (chain (chain at_284_566_seg128 at_284_566_seg129) (chain at_284_566_seg130 at_284_566_seg131)) (chain (chain at_284_566_seg132 at_284_566_seg133) (chain at_284_566_seg134 at_284_566_seg135)))
    have at_284_566_seg136_total : Segment 25000 27200571 10429666 6380676 :=
      (chain (chain (chain at_284_566_seg136 at_284_566_seg137) (chain at_284_566_seg138 at_284_566_seg139)) (chain (chain at_284_566_seg140 at_284_566_seg141) (chain at_284_566_seg142 at_284_566_seg143)))
    have at_284_566_seg144_total : Segment 25000 28800571 6380676 19598940 :=
      (chain (chain (chain at_284_566_seg144 at_284_566_seg145) (chain at_284_566_seg146 at_284_566_seg147)) (chain (chain at_284_566_seg148 at_284_566_seg149) (chain at_284_566_seg150 at_284_566_seg151)))
    have at_284_566_seg152_total : Segment 25000 30400571 19598940 1741278 :=
      (chain (chain (chain at_284_566_seg152 at_284_566_seg153) (chain at_284_566_seg154 at_284_566_seg155)) (chain (chain at_284_566_seg156 at_284_566_seg157) (chain at_284_566_seg158 at_284_566_seg159)))
    have at_284_566_seg160_total : Segment 25000 32000571 1741278 5010089 :=
      (chain (chain (chain at_284_566_seg160 at_284_566_seg161) (chain at_284_566_seg162 at_284_566_seg163)) (chain (chain at_284_566_seg164 at_284_566_seg165) (chain at_284_566_seg166 at_284_566_seg167)))
    have at_284_566_seg168_total : Segment 25000 33600571 5010089 24754610 :=
      (chain (chain (chain at_284_566_seg168 at_284_566_seg169) (chain at_284_566_seg170 at_284_566_seg171)) (chain (chain at_284_566_seg172 at_284_566_seg173) (chain at_284_566_seg174 at_284_566_seg175)))
    have at_284_566_seg176_total : Segment 25000 35200571 24754610 26869650 :=
      (chain (chain (chain at_284_566_seg176 at_284_566_seg177) (chain at_284_566_seg178 at_284_566_seg179)) (chain (chain at_284_566_seg180 at_284_566_seg181) (chain at_284_566_seg182 at_284_566_seg183)))
    have at_284_566_seg184_total : Segment 25000 36800571 26869650 30234633 :=
      (chain (chain (chain at_284_566_seg184 at_284_566_seg185) (chain at_284_566_seg186 at_284_566_seg187)) (chain (chain at_284_566_seg188 at_284_566_seg189) (chain at_284_566_seg190 at_284_566_seg191)))
    have at_284_566_seg192_total : Segment 25000 38400571 30234633 31799730 :=
      (chain (chain (chain at_284_566_seg192 at_284_566_seg193) (chain at_284_566_seg194 at_284_566_seg195)) (chain (chain at_284_566_seg196 at_284_566_seg197) (chain at_284_566_seg198 at_284_566_seg199)))
    have at_284_566_seg200_total : Segment 25000 40000571 31799730 14834726 :=
      (chain (chain (chain at_284_566_seg200 at_284_566_seg201) (chain at_284_566_seg202 at_284_566_seg203)) (chain (chain at_284_566_seg204 at_284_566_seg205) (chain at_284_566_seg206 at_284_566_seg207)))
    have at_284_566_seg208_total : Segment 25000 41600571 14834726 25953167 :=
      (chain (chain (chain at_284_566_seg208 at_284_566_seg209) (chain at_284_566_seg210 at_284_566_seg211)) (chain (chain at_284_566_seg212 at_284_566_seg213) (chain at_284_566_seg214 at_284_566_seg215)))
    have at_284_566_seg216_total : Segment 25000 43200571 25953167 9199747 :=
      (chain (chain (chain at_284_566_seg216 at_284_566_seg217) (chain at_284_566_seg218 at_284_566_seg219)) (chain (chain at_284_566_seg220 at_284_566_seg221) (chain at_284_566_seg222 at_284_566_seg223)))
    have at_284_566_seg224_total : Segment 24775 44800571 9199747 6749550 :=
      (chain (chain (chain at_284_566_seg224 at_284_566_seg225) (chain at_284_566_seg226 at_284_566_seg227)) (chain (chain at_284_566_seg228 at_284_566_seg229) (chain at_284_566_seg230 at_284_566_seg231)))
    exact cert (k := 724775) (r := 9) (b := 6749550)
      (chain (chain (chain (chain at_284_566_seg0_total (chain at_284_566_seg8_total at_284_566_seg16_total)) (chain (chain at_284_566_seg24_total at_284_566_seg32_total) (chain at_284_566_seg40_total at_284_566_seg48_total))) (chain (chain at_284_566_seg56_total (chain at_284_566_seg64_total at_284_566_seg72_total)) (chain (chain at_284_566_seg80_total at_284_566_seg88_total) (chain at_284_566_seg96_total at_284_566_seg104_total)))) (chain (chain (chain at_284_566_seg112_total (chain at_284_566_seg120_total at_284_566_seg128_total)) (chain (chain at_284_566_seg136_total at_284_566_seg144_total) (chain at_284_566_seg152_total at_284_566_seg160_total))) (chain (chain (chain at_284_566_seg168_total at_284_566_seg176_total) (chain at_284_566_seg184_total at_284_566_seg192_total)) (chain (chain at_284_566_seg200_total at_284_566_seg208_total) (chain at_284_566_seg216_total at_284_566_seg224_total)))))
      (by decide +kernel)
  have at_285_570 : Hit 285 570 :=
    cert (k := 8) (r := 26) (b := 705)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_285_568 : Hit 285 568 :=
    cert (k := 6) (r := 23) (b := 698)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_286_572 : Hit 286 572 :=
    cert (k := 3) (r := 5) (b := 491)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_286_570 : Hit 286 570 :=
    cert (k := 8) (r := 12) (b := 170)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_287_574 : Hit 287 574 :=
    cert (k := 17) (r := 25) (b := 27)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_287_572 : Hit 287 572 :=
    cert (k := 46) (r := 8) (b := 1658)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_288_576 : Hit 288 576 :=
    cert (k := 1090) (r := 28) (b := 8036)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_288_574 : Hit 288 574 :=
    cert (k := 4) (r := 30) (b := 290)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_289_578 : Hit 289 578 :=
    cert (k := 142) (r := 11) (b := 9592)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_289_576 : Hit 289 576 :=
    cert (k := 116) (r := 7) (b := 1720)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_290_580 : Hit 290 580 :=
    cert (k := 98) (r := 19) (b := 468)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_290_578 : Hit 290 578 :=
    cert (k := 211) (r := 2) (b := 12326)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_291_582 : Hit 291 582 := by
    have at_291_582_seg0 : Segment 3125 585 582 11603 := by constructor; decide +kernel
    have at_291_582_seg1 : Segment 3125 200585 11603 340181 := by constructor; decide +kernel
    have at_291_582_seg2 : Segment 2821 400585 340181 37529 := by constructor; decide +kernel
    have at_291_582_seg0_total : Segment 9071 585 582 37529 :=
      (chain at_291_582_seg0 (chain at_291_582_seg1 at_291_582_seg2))
    exact cert (k := 9071) (r := 27) (b := 37529)
      at_291_582_seg0_total
      (by decide +kernel)
  have at_291_580 : Hit 291 580 :=
    cert (k := 6) (r := 13) (b := 915)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_292_584 : Hit 292 584 :=
    cert (k := 347) (r := 7) (b := 7925)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_292_582 : Hit 292 582 :=
    cert (k := 50) (r := 28) (b := 2134)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_293_586 : Hit 293 586 :=
    cert (k := 2) (r := 10) (b := 482)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_293_584 : Hit 293 584 :=
    cert (k := 126) (r := 27) (b := 5430)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_294_588 : Hit 294 588 :=
    cert (k := 229) (r := 28) (b := 2461)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_294_586 : Hit 294 586 :=
    cert (k := 0) (r := 15) (b := 586)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_295_590 : Hit 295 590 :=
    cert (k := 57) (r := 22) (b := 671)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_295_588 : Hit 295 588 :=
    cert (k := 149) (r := 2) (b := 6330)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_296_592 : Hit 296 592 :=
    cert (k := 188) (r := 26) (b := 7797)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_296_590 : Hit 296 590 :=
    cert (k := 1172) (r := 1) (b := 18900)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_297_594 : Hit 297 594 :=
    cert (k := 135) (r := 23) (b := 8046)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_297_592 : Hit 297 592 :=
    cert (k := 5) (r := 19) (b := 40)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_298_596 : Hit 298 596 :=
    cert (k := 324) (r := 25) (b := 16712)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_298_594 : Hit 298 594 :=
    cert (k := 12) (r := 17) (b := 809)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_299_598 : Hit 299 598 :=
    cert (k := 35) (r := 5) (b := 1731)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_299_596 : Hit 299 596 :=
    cert (k := 47) (r := 3) (b := 2481)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_300_600 : Hit 300 600 :=
    cert (k := 14) (r := 13) (b := 471)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_300_598 : Hit 300 598 :=
    cert (k := 1305) (r := 26) (b := 23334)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have row_151 : Cover 151 151 :=
    single ⟨at_151_302, fun _ => at_151_300⟩
  have row_152 : Cover 152 152 :=
    single ⟨at_152_304, fun _ => at_152_302⟩
  have row_153 : Cover 153 153 :=
    single ⟨at_153_306, fun _ => at_153_304⟩
  have row_154 : Cover 154 154 :=
    single ⟨at_154_308, fun _ => at_154_306⟩
  have row_155 : Cover 155 155 :=
    single ⟨at_155_310, fun _ => at_155_308⟩
  have row_156 : Cover 156 156 :=
    single ⟨at_156_312, fun _ => at_156_310⟩
  have row_157 : Cover 157 157 :=
    single ⟨at_157_314, fun _ => at_157_312⟩
  have row_158 : Cover 158 158 :=
    single ⟨at_158_316, fun _ => at_158_314⟩
  have row_159 : Cover 159 159 :=
    single ⟨at_159_318, fun _ => at_159_316⟩
  have row_160 : Cover 160 160 :=
    single ⟨at_160_320, fun _ => at_160_318⟩
  have row_161 : Cover 161 161 :=
    single ⟨at_161_322, fun _ => at_161_320⟩
  have row_162 : Cover 162 162 :=
    single ⟨at_162_324, fun _ => at_162_322⟩
  have row_163 : Cover 163 163 :=
    single ⟨at_163_326, fun _ => at_163_324⟩
  have row_164 : Cover 164 164 :=
    single ⟨at_164_328, fun _ => at_164_326⟩
  have row_165 : Cover 165 165 :=
    single ⟨at_165_330, fun _ => at_165_328⟩
  have row_166 : Cover 166 166 :=
    single ⟨at_166_332, fun _ => at_166_330⟩
  have row_167 : Cover 167 167 :=
    single ⟨at_167_334, fun _ => at_167_332⟩
  have row_168 : Cover 168 168 :=
    single ⟨at_168_336, fun _ => at_168_334⟩
  have row_169 : Cover 169 169 :=
    single ⟨at_169_338, fun _ => at_169_336⟩
  have row_170 : Cover 170 170 :=
    single ⟨at_170_340, fun _ => at_170_338⟩
  have row_171 : Cover 171 171 :=
    single ⟨at_171_342, fun _ => at_171_340⟩
  have row_172 : Cover 172 172 :=
    single ⟨at_172_344, fun _ => at_172_342⟩
  have row_173 : Cover 173 173 :=
    single ⟨at_173_346, fun _ => at_173_344⟩
  have row_174 : Cover 174 174 :=
    single ⟨at_174_348, fun _ => at_174_346⟩
  have row_175 : Cover 175 175 :=
    single ⟨at_175_350, fun _ => at_175_348⟩
  have row_176 : Cover 176 176 :=
    single ⟨at_176_352, fun _ => at_176_350⟩
  have row_177 : Cover 177 177 :=
    single ⟨at_177_354, fun _ => at_177_352⟩
  have row_178 : Cover 178 178 :=
    single ⟨at_178_356, fun _ => at_178_354⟩
  have row_179 : Cover 179 179 :=
    single ⟨at_179_358, fun _ => at_179_356⟩
  have row_180 : Cover 180 180 :=
    single ⟨at_180_360, fun _ => at_180_358⟩
  have row_181 : Cover 181 181 :=
    single ⟨at_181_362, fun _ => at_181_360⟩
  have row_182 : Cover 182 182 :=
    single ⟨at_182_364, fun _ => at_182_362⟩
  have row_183 : Cover 183 183 :=
    single ⟨at_183_366, fun _ => at_183_364⟩
  have row_184 : Cover 184 184 :=
    single ⟨at_184_368, fun _ => at_184_366⟩
  have row_185 : Cover 185 185 :=
    single ⟨at_185_370, fun _ => at_185_368⟩
  have row_186 : Cover 186 186 :=
    single ⟨at_186_372, fun _ => at_186_370⟩
  have row_187 : Cover 187 187 :=
    single ⟨at_187_374, fun _ => at_187_372⟩
  have row_188 : Cover 188 188 :=
    single ⟨at_188_376, fun _ => at_188_374⟩
  have row_189 : Cover 189 189 :=
    single ⟨at_189_378, fun _ => at_189_376⟩
  have row_190 : Cover 190 190 :=
    single ⟨at_190_380, fun _ => at_190_378⟩
  have row_191 : Cover 191 191 :=
    single ⟨at_191_382, fun _ => at_191_380⟩
  have row_192 : Cover 192 192 :=
    single ⟨at_192_384, fun _ => at_192_382⟩
  have row_193 : Cover 193 193 :=
    single ⟨at_193_386, fun _ => at_193_384⟩
  have row_194 : Cover 194 194 :=
    single ⟨at_194_388, fun _ => at_194_386⟩
  have row_195 : Cover 195 195 :=
    single ⟨at_195_390, fun _ => at_195_388⟩
  have row_196 : Cover 196 196 :=
    single ⟨at_196_392, fun _ => at_196_390⟩
  have row_197 : Cover 197 197 :=
    single ⟨at_197_394, fun _ => at_197_392⟩
  have row_198 : Cover 198 198 :=
    single ⟨at_198_396, fun _ => at_198_394⟩
  have row_199 : Cover 199 199 :=
    single ⟨at_199_398, fun _ => at_199_396⟩
  have row_200 : Cover 200 200 :=
    single ⟨at_200_400, fun _ => at_200_398⟩
  have row_201 : Cover 201 201 :=
    single ⟨at_201_402, fun _ => at_201_400⟩
  have row_202 : Cover 202 202 :=
    single ⟨at_202_404, fun _ => at_202_402⟩
  have row_203 : Cover 203 203 :=
    single ⟨at_203_406, fun _ => at_203_404⟩
  have row_204 : Cover 204 204 :=
    single ⟨at_204_408, fun _ => at_204_406⟩
  have row_205 : Cover 205 205 :=
    single ⟨at_205_410, fun _ => at_205_408⟩
  have row_206 : Cover 206 206 :=
    single ⟨at_206_412, fun _ => at_206_410⟩
  have row_207 : Cover 207 207 :=
    single ⟨at_207_414, fun _ => at_207_412⟩
  have row_208 : Cover 208 208 :=
    single ⟨at_208_416, fun _ => at_208_414⟩
  have row_209 : Cover 209 209 :=
    single ⟨at_209_418, fun _ => at_209_416⟩
  have row_210 : Cover 210 210 :=
    single ⟨at_210_420, fun _ => at_210_418⟩
  have row_211 : Cover 211 211 :=
    single ⟨at_211_422, fun _ => at_211_420⟩
  have row_212 : Cover 212 212 :=
    single ⟨at_212_424, fun _ => at_212_422⟩
  have row_213 : Cover 213 213 :=
    single ⟨at_213_426, fun _ => at_213_424⟩
  have row_214 : Cover 214 214 :=
    single ⟨at_214_428, fun _ => at_214_426⟩
  have row_215 : Cover 215 215 :=
    single ⟨at_215_430, fun _ => at_215_428⟩
  have row_216 : Cover 216 216 :=
    single ⟨at_216_432, fun _ => at_216_430⟩
  have row_217 : Cover 217 217 :=
    single ⟨at_217_434, fun _ => at_217_432⟩
  have row_218 : Cover 218 218 :=
    single ⟨at_218_436, fun _ => at_218_434⟩
  have row_219 : Cover 219 219 :=
    single ⟨at_219_438, fun _ => at_219_436⟩
  have row_220 : Cover 220 220 :=
    single ⟨at_220_440, fun _ => at_220_438⟩
  have row_221 : Cover 221 221 :=
    single ⟨at_221_442, fun _ => at_221_440⟩
  have row_222 : Cover 222 222 :=
    single ⟨at_222_444, fun _ => at_222_442⟩
  have row_223 : Cover 223 223 :=
    single ⟨at_223_446, fun _ => at_223_444⟩
  have row_224 : Cover 224 224 :=
    single ⟨at_224_448, fun _ => at_224_446⟩
  have row_225 : Cover 225 225 :=
    single ⟨at_225_450, fun _ => at_225_448⟩
  have row_226 : Cover 226 226 :=
    single ⟨at_226_452, fun _ => at_226_450⟩
  have row_227 : Cover 227 227 :=
    single ⟨at_227_454, fun _ => at_227_452⟩
  have row_228 : Cover 228 228 :=
    single ⟨at_228_456, fun _ => at_228_454⟩
  have row_229 : Cover 229 229 :=
    single ⟨at_229_458, fun _ => at_229_456⟩
  have row_230 : Cover 230 230 :=
    single ⟨at_230_460, fun _ => at_230_458⟩
  have row_231 : Cover 231 231 :=
    single ⟨at_231_462, fun _ => at_231_460⟩
  have row_232 : Cover 232 232 :=
    single ⟨at_232_464, fun _ => at_232_462⟩
  have row_233 : Cover 233 233 :=
    single ⟨at_233_466, fun _ => at_233_464⟩
  have row_234 : Cover 234 234 :=
    single ⟨at_234_468, fun _ => at_234_466⟩
  have row_235 : Cover 235 235 :=
    single ⟨at_235_470, fun _ => at_235_468⟩
  have row_236 : Cover 236 236 :=
    single ⟨at_236_472, fun _ => at_236_470⟩
  have row_237 : Cover 237 237 :=
    single ⟨at_237_474, fun _ => at_237_472⟩
  have row_238 : Cover 238 238 :=
    single ⟨at_238_476, fun _ => at_238_474⟩
  have row_239 : Cover 239 239 :=
    single ⟨at_239_478, fun _ => at_239_476⟩
  have row_240 : Cover 240 240 :=
    single ⟨at_240_480, fun _ => at_240_478⟩
  have row_241 : Cover 241 241 :=
    single ⟨at_241_482, fun _ => at_241_480⟩
  have row_242 : Cover 242 242 :=
    single ⟨at_242_484, fun _ => at_242_482⟩
  have row_243 : Cover 243 243 :=
    single ⟨at_243_486, fun _ => at_243_484⟩
  have row_244 : Cover 244 244 :=
    single ⟨at_244_488, fun _ => at_244_486⟩
  have row_245 : Cover 245 245 :=
    single ⟨at_245_490, fun _ => at_245_488⟩
  have row_246 : Cover 246 246 :=
    single ⟨at_246_492, fun _ => at_246_490⟩
  have row_247 : Cover 247 247 :=
    single ⟨at_247_494, fun _ => at_247_492⟩
  have row_248 : Cover 248 248 :=
    single ⟨at_248_496, fun _ => at_248_494⟩
  have row_249 : Cover 249 249 :=
    single ⟨at_249_498, fun _ => at_249_496⟩
  have row_250 : Cover 250 250 :=
    single ⟨at_250_500, fun _ => at_250_498⟩
  have row_251 : Cover 251 251 :=
    single ⟨at_251_502, fun _ => at_251_500⟩
  have row_252 : Cover 252 252 :=
    single ⟨at_252_504, fun _ => at_252_502⟩
  have row_253 : Cover 253 253 :=
    single ⟨at_253_506, fun _ => at_253_504⟩
  have row_254 : Cover 254 254 :=
    single ⟨at_254_508, fun _ => at_254_506⟩
  have row_255 : Cover 255 255 :=
    single ⟨at_255_510, fun _ => at_255_508⟩
  have row_256 : Cover 256 256 :=
    single ⟨at_256_512, fun _ => at_256_510⟩
  have row_257 : Cover 257 257 :=
    single ⟨at_257_514, fun _ => at_257_512⟩
  have row_258 : Cover 258 258 :=
    single ⟨at_258_516, fun _ => at_258_514⟩
  have row_259 : Cover 259 259 :=
    single ⟨at_259_518, fun _ => at_259_516⟩
  have row_260 : Cover 260 260 :=
    single ⟨at_260_520, fun _ => at_260_518⟩
  have row_261 : Cover 261 261 :=
    single ⟨at_261_522, fun _ => at_261_520⟩
  have row_262 : Cover 262 262 :=
    single ⟨at_262_524, fun _ => at_262_522⟩
  have row_263 : Cover 263 263 :=
    single ⟨at_263_526, fun _ => at_263_524⟩
  have row_264 : Cover 264 264 :=
    single ⟨at_264_528, fun _ => at_264_526⟩
  have row_265 : Cover 265 265 :=
    single ⟨at_265_530, fun _ => at_265_528⟩
  have row_266 : Cover 266 266 :=
    single ⟨at_266_532, fun _ => at_266_530⟩
  have row_267 : Cover 267 267 :=
    single ⟨at_267_534, fun _ => at_267_532⟩
  have row_268 : Cover 268 268 :=
    single ⟨at_268_536, fun _ => at_268_534⟩
  have row_269 : Cover 269 269 :=
    single ⟨at_269_538, fun _ => at_269_536⟩
  have row_270 : Cover 270 270 :=
    single ⟨at_270_540, fun _ => at_270_538⟩
  have row_271 : Cover 271 271 :=
    single ⟨at_271_542, fun _ => at_271_540⟩
  have row_272 : Cover 272 272 :=
    single ⟨at_272_544, fun _ => at_272_542⟩
  have row_273 : Cover 273 273 :=
    single ⟨at_273_546, fun _ => at_273_544⟩
  have row_274 : Cover 274 274 :=
    single ⟨at_274_548, fun _ => at_274_546⟩
  have row_275 : Cover 275 275 :=
    single ⟨at_275_550, fun _ => at_275_548⟩
  have row_276 : Cover 276 276 :=
    single ⟨at_276_552, fun _ => at_276_550⟩
  have row_277 : Cover 277 277 :=
    single ⟨at_277_554, fun _ => at_277_552⟩
  have row_278 : Cover 278 278 :=
    single ⟨at_278_556, fun _ => at_278_554⟩
  have row_279 : Cover 279 279 :=
    single ⟨at_279_558, fun _ => at_279_556⟩
  have row_280 : Cover 280 280 :=
    single ⟨at_280_560, fun _ => at_280_558⟩
  have row_281 : Cover 281 281 :=
    single ⟨at_281_562, fun _ => at_281_560⟩
  have row_282 : Cover 282 282 :=
    single ⟨at_282_564, fun _ => at_282_562⟩
  have row_283 : Cover 283 283 :=
    single ⟨at_283_566, fun _ => at_283_564⟩
  have row_284 : Cover 284 284 :=
    single ⟨at_284_568, fun _ => at_284_566⟩
  have row_285 : Cover 285 285 :=
    single ⟨at_285_570, fun _ => at_285_568⟩
  have row_286 : Cover 286 286 :=
    single ⟨at_286_572, fun _ => at_286_570⟩
  have row_287 : Cover 287 287 :=
    single ⟨at_287_574, fun _ => at_287_572⟩
  have row_288 : Cover 288 288 :=
    single ⟨at_288_576, fun _ => at_288_574⟩
  have row_289 : Cover 289 289 :=
    single ⟨at_289_578, fun _ => at_289_576⟩
  have row_290 : Cover 290 290 :=
    single ⟨at_290_580, fun _ => at_290_578⟩
  have row_291 : Cover 291 291 :=
    single ⟨at_291_582, fun _ => at_291_580⟩
  have row_292 : Cover 292 292 :=
    single ⟨at_292_584, fun _ => at_292_582⟩
  have row_293 : Cover 293 293 :=
    single ⟨at_293_586, fun _ => at_293_584⟩
  have row_294 : Cover 294 294 :=
    single ⟨at_294_588, fun _ => at_294_586⟩
  have row_295 : Cover 295 295 :=
    single ⟨at_295_590, fun _ => at_295_588⟩
  have row_296 : Cover 296 296 :=
    single ⟨at_296_592, fun _ => at_296_590⟩
  have row_297 : Cover 297 297 :=
    single ⟨at_297_594, fun _ => at_297_592⟩
  have row_298 : Cover 298 298 :=
    single ⟨at_298_596, fun _ => at_298_594⟩
  have row_299 : Cover 299 299 :=
    single ⟨at_299_598, fun _ => at_299_596⟩
  have row_300 : Cover 300 300 :=
    single ⟨at_300_600, fun _ => at_300_598⟩
  have range_151 : Cover 151 160 :=
    (join (join (join row_151 row_152) (join row_153 (join row_154 row_155))) (join (join row_156 row_157) (join row_158 (join row_159 row_160))))
  have range_161 : Cover 161 170 :=
    (join (join (join row_161 row_162) (join row_163 (join row_164 row_165))) (join (join row_166 row_167) (join row_168 (join row_169 row_170))))
  have range_171 : Cover 171 180 :=
    (join (join (join row_171 row_172) (join row_173 (join row_174 row_175))) (join (join row_176 row_177) (join row_178 (join row_179 row_180))))
  have range_181 : Cover 181 190 :=
    (join (join (join row_181 row_182) (join row_183 (join row_184 row_185))) (join (join row_186 row_187) (join row_188 (join row_189 row_190))))
  have range_191 : Cover 191 200 :=
    (join (join (join row_191 row_192) (join row_193 (join row_194 row_195))) (join (join row_196 row_197) (join row_198 (join row_199 row_200))))
  have range_201 : Cover 201 210 :=
    (join (join (join row_201 row_202) (join row_203 (join row_204 row_205))) (join (join row_206 row_207) (join row_208 (join row_209 row_210))))
  have range_211 : Cover 211 220 :=
    (join (join (join row_211 row_212) (join row_213 (join row_214 row_215))) (join (join row_216 row_217) (join row_218 (join row_219 row_220))))
  have range_221 : Cover 221 230 :=
    (join (join (join row_221 row_222) (join row_223 (join row_224 row_225))) (join (join row_226 row_227) (join row_228 (join row_229 row_230))))
  have range_231 : Cover 231 240 :=
    (join (join (join row_231 row_232) (join row_233 (join row_234 row_235))) (join (join row_236 row_237) (join row_238 (join row_239 row_240))))
  have range_241 : Cover 241 250 :=
    (join (join (join row_241 row_242) (join row_243 (join row_244 row_245))) (join (join row_246 row_247) (join row_248 (join row_249 row_250))))
  have range_251 : Cover 251 260 :=
    (join (join (join row_251 row_252) (join row_253 (join row_254 row_255))) (join (join row_256 row_257) (join row_258 (join row_259 row_260))))
  have range_261 : Cover 261 270 :=
    (join (join (join row_261 row_262) (join row_263 (join row_264 row_265))) (join (join row_266 row_267) (join row_268 (join row_269 row_270))))
  have range_271 : Cover 271 280 :=
    (join (join (join row_271 row_272) (join row_273 (join row_274 row_275))) (join (join row_276 row_277) (join row_278 (join row_279 row_280))))
  have range_281 : Cover 281 290 :=
    (join (join (join row_281 row_282) (join row_283 (join row_284 row_285))) (join (join row_286 row_287) (join row_288 (join row_289 row_290))))
  have range_291 : Cover 291 300 :=
    (join (join (join row_291 row_292) (join row_293 (join row_294 row_295))) (join (join row_296 row_297) (join row_298 (join row_299 row_300))))
  exact (join (join (join range_151 (join range_161 range_171)) (join (join range_181 range_191) (join range_201 range_211))) (join (join (join range_221 range_231) (join range_241 range_251)) (join (join range_261 range_271) (join range_281 range_291))))

end A356378Cert

open A356378Cert

theorem OMA.solution : OMA.R_oeis_a356378_R1_H1_R1_H1_R1.H2 := by
  intro n hl hn x hx hs
  have row := allRows n (by omega) hn
  refine transfer ?_ hs
  rcases hx with h | h
  · rw [h]
    exact row.1
  · rw [show x 0 = 2 * n - 2 by omega]
    exact row.2 (by omega)
