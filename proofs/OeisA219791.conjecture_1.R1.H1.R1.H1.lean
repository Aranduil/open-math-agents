import OMAReductions.R_OeisA219791_conjecture_1_R1_H1_R1
import Mathlib
set_option maxRecDepth 200000 in
section

-- OeisA219791.conjecture_1.R1.H1.R1.H1: finite range n <= 500, an explicit x with (x(n-x))^2+1 prime for each n.
namespace OMA.P_A219791

theorem wit (n x : ℕ) (hx1 : 1 ≤ x := by norm_num) (hx2 : x ≤ n / 2 := by norm_num) (hp : Nat.Prime ((x * (n - x)) ^ 2 + 1) := by norm_num) :
    0 < OeisA219791.a n := by
  unfold OeisA219791.a
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, hp⟩⟩

theorem blk0 (n : ℕ) (hlo : 0 < n) (hhi : n ≤ 25) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact absurd rfl h1
  · exact wit 2 1
  · exact wit 3 1
  · exact wit 4 2
  · exact wit 5 1
  · exact absurd rfl h6
  · exact wit 7 1
  · exact wit 8 4
  · exact wit 9 2
  · exact wit 10 2
  · exact wit 11 1
  · exact wit 12 2
  · exact wit 13 4
  · exact wit 14 2
  · exact wit 15 1
  · exact absurd rfl h16
  · exact wit 17 1
  · exact wit 18 4
  · exact wit 19 7
  · exact wit 20 2
  · exact wit 21 1
  · exact wit 22 2
  · exact wit 23 5
  · exact absurd rfl h24
  · exact wit 25 1

theorem blk25 (n : ℕ) (hlo : 25 < n) (hhi : n ≤ 50) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 26 6
  · exact wit 27 1
  · exact wit 28 8
  · exact wit 29 2
  · exact wit 30 2
  · exact wit 31 3
  · exact wit 32 6
  · exact wit 33 3
  · exact wit 34 4
  · exact wit 35 2
  · exact wit 36 6
  · exact wit 37 1
  · exact wit 38 8
  · exact wit 39 2
  · exact wit 40 6
  · exact wit 41 1
  · exact wit 42 20
  · exact wit 43 3
  · exact wit 44 2
  · exact wit 45 3
  · exact wit 46 6
  · exact wit 47 2
  · exact wit 48 4
  · exact wit 49 2
  · exact wit 50 4

theorem blk50 (n : ℕ) (hlo : 50 < n) (hhi : n ≤ 75) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 51 5
  · exact wit 52 10
  · exact wit 53 3
  · exact wit 54 10
  · exact wit 55 1
  · exact wit 56 6
  · exact wit 57 1
  · exact wit 58 8
  · exact wit 59 5
  · exact wit 60 2
  · exact wit 61 5
  · exact wit 62 2
  · exact wit 63 3
  · exact wit 64 2
  · exact wit 65 2
  · exact wit 66 8
  · exact wit 67 1
  · exact wit 68 4
  · exact wit 69 2
  · exact wit 70 4
  · exact wit 71 3
  · exact wit 72 6
  · exact wit 73 3
  · exact wit 74 4
  · exact wit 75 1

theorem blk75 (n : ℕ) (hlo : 75 < n) (hhi : n ≤ 100) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 76 6
  · exact wit 77 2
  · exact wit 78 10
  · exact wit 79 4
  · exact wit 80 2
  · exact wit 81 8
  · exact wit 82 2
  · exact wit 83 3
  · exact wit 84 10
  · exact wit 85 1
  · exact wit 86 10
  · exact wit 87 2
  · exact wit 88 10
  · exact wit 89 4
  · exact wit 90 2
  · exact wit 91 1
  · exact wit 92 2
  · exact wit 93 3
  · exact wit 94 2
  · exact wit 95 1
  · exact wit 96 8
  · exact wit 97 11
  · exact wit 98 14
  · exact wit 99 5
  · exact wit 100 4

theorem blk100 (n : ℕ) (hlo : 100 < n) (hhi : n ≤ 125) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 101 6
  · exact wit 102 6
  · exact wit 103 3
  · exact wit 104 2
  · exact wit 105 2
  · exact wit 106 8
  · exact wit 107 2
  · exact wit 108 14
  · exact wit 109 4
  · exact wit 110 8
  · exact wit 111 1
  · exact wit 112 6
  · exact wit 113 4
  · exact wit 114 2
  · exact wit 115 4
  · exact wit 116 8
  · exact wit 117 1
  · exact wit 118 10
  · exact wit 119 5
  · exact wit 120 2
  · exact wit 121 1
  · exact wit 122 2
  · exact wit 123 8
  · exact wit 124 10
  · exact wit 125 1

theorem blk125 (n : ℕ) (hlo : 125 < n) (hhi : n ≤ 150) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 126 20
  · exact wit 127 1
  · exact wit 128 4
  · exact wit 129 9
  · exact wit 130 2
  · exact wit 131 1
  · exact wit 132 2
  · exact wit 133 20
  · exact wit 134 2
  · exact wit 135 1
  · exact wit 136 6
  · exact wit 137 2
  · exact wit 138 4
  · exact wit 139 10
  · exact wit 140 4
  · exact wit 141 5
  · exact wit 142 2
  · exact wit 143 3
  · exact wit 144 2
  · exact wit 145 5
  · exact wit 146 16
  · exact wit 147 1
  · exact wit 148 4
  · exact wit 149 12
  · exact wit 150 4

theorem blk150 (n : ℕ) (hlo : 150 < n) (hhi : n ≤ 175) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 151 1
  · exact wit 152 2
  · exact wit 153 5
  · exact wit 154 10
  · exact wit 155 2
  · exact wit 156 8
  · exact wit 157 1
  · exact wit 158 20
  · exact wit 159 2
  · exact wit 160 16
  · exact wit 161 1
  · exact wit 162 6
  · exact wit 163 4
  · exact wit 164 12
  · exact wit 165 2
  · exact wit 166 6
  · exact wit 167 6
  · exact wit 168 10
  · exact wit 169 9
  · exact wit 170 16
  · exact wit 171 1
  · exact wit 172 2
  · exact wit 173 8
  · exact wit 174 4
  · exact wit 175 7

theorem blk175 (n : ℕ) (hlo : 175 < n) (hhi : n ≤ 200) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 176 10
  · exact wit 177 1
  · exact wit 178 4
  · exact wit 179 4
  · exact wit 180 4
  · exact wit 181 1
  · exact wit 182 20
  · exact wit 183 4
  · exact wit 184 12
  · exact wit 185 1
  · exact wit 186 6
  · exact wit 187 5
  · exact wit 188 8
  · exact wit 189 4
  · exact wit 190 8
  · exact wit 191 5
  · exact wit 192 32
  · exact wit 193 3
  · exact wit 194 2
  · exact wit 195 2
  · exact wit 196 6
  · exact wit 197 5
  · exact wit 198 14
  · exact wit 199 4
  · exact wit 200 2

theorem blk200 (n : ℕ) (hlo : 200 < n) (hhi : n ≤ 225) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 201 3
  · exact wit 202 2
  · exact wit 203 13
  · exact wit 204 10
  · exact wit 205 1
  · exact wit 206 36
  · exact wit 207 1
  · exact wit 208 4
  · exact wit 209 10
  · exact wit 210 8
  · exact wit 211 1
  · exact wit 212 2
  · exact wit 213 8
  · exact wit 214 32
  · exact wit 215 3
  · exact wit 216 8
  · exact wit 217 2
  · exact wit 218 10
  · exact wit 219 4
  · exact wit 220 2
  · exact wit 221 3
  · exact wit 222 2
  · exact wit 223 13
  · exact wit 224 2
  · exact wit 225 1

theorem blk225 (n : ℕ) (hlo : 225 < n) (hhi : n ≤ 250) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 226 6
  · exact wit 227 20
  · exact wit 228 40
  · exact wit 229 9
  · exact wit 230 24
  · exact wit 231 1
  · exact wit 232 30
  · exact wit 233 3
  · exact wit 234 2
  · exact wit 235 2
  · exact wit 236 8
  · exact wit 237 1
  · exact wit 238 4
  · exact wit 239 2
  · exact wit 240 12
  · exact wit 241 1
  · exact wit 242 6
  · exact wit 243 9
  · exact wit 244 4
  · exact wit 245 6
  · exact wit 246 6
  · exact wit 247 2
  · exact wit 248 8
  · exact wit 249 14
  · exact wit 250 2

theorem blk250 (n : ℕ) (hlo : 250 < n) (hhi : n ≤ 275) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 251 1
  · exact wit 252 10
  · exact wit 253 3
  · exact wit 254 14
  · exact wit 255 4
  · exact wit 256 10
  · exact wit 257 1
  · exact wit 258 40
  · exact wit 259 12
  · exact wit 260 6
  · exact wit 261 1
  · exact wit 262 40
  · exact wit 263 3
  · exact wit 264 24
  · exact wit 265 1
  · exact wit 266 8
  · exact wit 267 6
  · exact wit 268 8
  · exact wit 269 4
  · exact wit 270 2
  · exact wit 271 1
  · exact wit 272 22
  · exact wit 273 5
  · exact wit 274 2
  · exact wit 275 3

theorem blk275 (n : ℕ) (hlo : 275 < n) (hhi : n ≤ 300) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 276 18
  · exact wit 277 11
  · exact wit 278 4
  · exact wit 279 9
  · exact wit 280 2
  · exact wit 281 1
  · exact wit 282 12
  · exact wit 283 10
  · exact wit 284 24
  · exact wit 285 1
  · exact wit 286 8
  · exact wit 287 2
  · exact wit 288 10
  · exact wit 289 4
  · exact wit 290 2
  · exact wit 291 3
  · exact wit 292 6
  · exact wit 293 4
  · exact wit 294 2
  · exact wit 295 10
  · exact wit 296 8
  · exact wit 297 5
  · exact wit 298 4
  · exact wit 299 2
  · exact wit 300 4

theorem blk300 (n : ℕ) (hlo : 300 < n) (hhi : n ≤ 325) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 301 1
  · exact wit 302 12
  · exact wit 303 8
  · exact wit 304 12
  · exact wit 305 3
  · exact wit 306 10
  · exact wit 307 1
  · exact wit 308 20
  · exact wit 309 9
  · exact wit 310 6
  · exact wit 311 25
  · exact wit 312 16
  · exact wit 313 3
  · exact wit 314 12
  · exact wit 315 1
  · exact wit 316 6
  · exact wit 317 12
  · exact wit 318 20
  · exact wit 319 2
  · exact wit 320 2
  · exact wit 321 5
  · exact wit 322 30
  · exact wit 323 3
  · exact wit 324 2
  · exact wit 325 2

theorem blk325 (n : ℕ) (hlo : 325 < n) (hhi : n ≤ 350) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 326 6
  · exact wit 327 1
  · exact wit 328 30
  · exact wit 329 2
  · exact wit 330 8
  · exact wit 331 11
  · exact wit 332 10
  · exact wit 333 4
  · exact wit 334 4
  · exact wit 335 4
  · exact wit 336 6
  · exact wit 337 5
  · exact wit 338 10
  · exact wit 339 2
  · exact wit 340 20
  · exact wit 341 1
  · exact wit 342 2
  · exact wit 343 14
  · exact wit 344 10
  · exact wit 345 2
  · exact wit 346 10
  · exact wit 347 2
  · exact wit 348 4
  · exact wit 349 10
  · exact wit 350 2

theorem blk350 (n : ℕ) (hlo : 350 < n) (hhi : n ≤ 375) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 351 1
  · exact wit 352 2
  · exact wit 353 8
  · exact wit 354 2
  · exact wit 355 6
  · exact wit 356 36
  · exact wit 357 6
  · exact wit 358 4
  · exact wit 359 2
  · exact wit 360 2
  · exact wit 361 8
  · exact wit 362 6
  · exact wit 363 3
  · exact wit 364 4
  · exact wit 365 6
  · exact wit 366 8
  · exact wit 367 12
  · exact wit 368 4
  · exact wit 369 4
  · exact wit 370 8
  · exact wit 371 15
  · exact wit 372 2
  · exact wit 373 15
  · exact wit 374 22
  · exact wit 375 5

theorem blk375 (n : ℕ) (hlo : 375 < n) (hhi : n ≤ 400) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 376 8
  · exact wit 377 2
  · exact wit 378 8
  · exact wit 379 5
  · exact wit 380 4
  · exact wit 381 11
  · exact wit 382 2
  · exact wit 383 3
  · exact wit 384 2
  · exact wit 385 1
  · exact wit 386 28
  · exact wit 387 1
  · exact wit 388 14
  · exact wit 389 5
  · exact wit 390 6
  · exact wit 391 6
  · exact wit 392 2
  · exact wit 393 4
  · exact wit 394 2
  · exact wit 395 3
  · exact wit 396 20
  · exact wit 397 1
  · exact wit 398 4
  · exact wit 399 4
  · exact wit 400 8

theorem blk400 (n : ℕ) (hlo : 400 < n) (hhi : n ≤ 425) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 401 1
  · exact wit 402 16
  · exact wit 403 5
  · exact wit 404 12
  · exact wit 405 12
  · exact wit 406 8
  · exact wit 407 1
  · exact wit 408 4
  · exact wit 409 19
  · exact wit 410 2
  · exact wit 411 6
  · exact wit 412 50
  · exact wit 413 8
  · exact wit 414 4
  · exact wit 415 2
  · exact wit 416 6
  · exact wit 417 10
  · exact wit 418 8
  · exact wit 419 4
  · exact wit 420 4
  · exact wit 421 1
  · exact wit 422 6
  · exact wit 423 4
  · exact wit 424 10
  · exact wit 425 4

theorem blk425 (n : ℕ) (hlo : 425 < n) (hhi : n ≤ 450) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 426 36
  · exact wit 427 10
  · exact wit 428 8
  · exact wit 429 4
  · exact wit 430 12
  · exact wit 431 1
  · exact wit 432 2
  · exact wit 433 3
  · exact wit 434 2
  · exact wit 435 10
  · exact wit 436 10
  · exact wit 437 1
  · exact wit 438 4
  · exact wit 439 9
  · exact wit 440 6
  · exact wit 441 1
  · exact wit 442 22
  · exact wit 443 3
  · exact wit 444 10
  · exact wit 445 1
  · exact wit 446 8
  · exact wit 447 2
  · exact wit 448 8
  · exact wit 449 7
  · exact wit 450 4

theorem blk450 (n : ℕ) (hlo : 450 < n) (hhi : n ≤ 475) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 451 10
  · exact wit 452 6
  · exact wit 453 3
  · exact wit 454 12
  · exact wit 455 2
  · exact wit 456 6
  · exact wit 457 2
  · exact wit 458 4
  · exact wit 459 39
  · exact wit 460 4
  · exact wit 461 3
  · exact wit 462 2
  · exact wit 463 9
  · exact wit 464 10
  · exact wit 465 1
  · exact wit 466 6
  · exact wit 467 1
  · exact wit 468 18
  · exact wit 469 4
  · exact wit 470 2
  · exact wit 471 1
  · exact wit 472 22
  · exact wit 473 3
  · exact wit 474 32
  · exact wit 475 1

theorem blk475 (n : ℕ) (hlo : 475 < n) (hhi : n ≤ 500) (h1 : n ≠ 1) (h6 : n ≠ 6) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    0 < OeisA219791.a n := by
  interval_cases n
  · exact wit 476 20
  · exact wit 477 2
  · exact wit 478 24
  · exact wit 479 7
  · exact wit 480 8
  · exact wit 481 3
  · exact wit 482 2
  · exact wit 483 3
  · exact wit 484 4
  · exact wit 485 2
  · exact wit 486 16
  · exact wit 487 7
  · exact wit 488 10
  · exact wit 489 4
  · exact wit 490 26
  · exact wit 491 1
  · exact wit 492 6
  · exact wit 493 13
  · exact wit 494 22
  · exact wit 495 2
  · exact wit 496 20
  · exact wit 497 1
  · exact wit 498 14
  · exact wit 499 4
  · exact wit 500 6

end OMA.P_A219791

open OMA.P_A219791 in
theorem OMA.solution : OMA.R_OeisA219791_conjecture_1_R1_H1_R1.H1 := by
  intro n hn h1 h6 h16 h24 h500
  by_cases c0 : n ≤ 25
  · exact blk0 n (by omega) c0 h1 h6 h16 h24
  by_cases c25 : n ≤ 50
  · exact blk25 n (by omega) c25 h1 h6 h16 h24
  by_cases c50 : n ≤ 75
  · exact blk50 n (by omega) c50 h1 h6 h16 h24
  by_cases c75 : n ≤ 100
  · exact blk75 n (by omega) c75 h1 h6 h16 h24
  by_cases c100 : n ≤ 125
  · exact blk100 n (by omega) c100 h1 h6 h16 h24
  by_cases c125 : n ≤ 150
  · exact blk125 n (by omega) c125 h1 h6 h16 h24
  by_cases c150 : n ≤ 175
  · exact blk150 n (by omega) c150 h1 h6 h16 h24
  by_cases c175 : n ≤ 200
  · exact blk175 n (by omega) c175 h1 h6 h16 h24
  by_cases c200 : n ≤ 225
  · exact blk200 n (by omega) c200 h1 h6 h16 h24
  by_cases c225 : n ≤ 250
  · exact blk225 n (by omega) c225 h1 h6 h16 h24
  by_cases c250 : n ≤ 275
  · exact blk250 n (by omega) c250 h1 h6 h16 h24
  by_cases c275 : n ≤ 300
  · exact blk275 n (by omega) c275 h1 h6 h16 h24
  by_cases c300 : n ≤ 325
  · exact blk300 n (by omega) c300 h1 h6 h16 h24
  by_cases c325 : n ≤ 350
  · exact blk325 n (by omega) c325 h1 h6 h16 h24
  by_cases c350 : n ≤ 375
  · exact blk350 n (by omega) c350 h1 h6 h16 h24
  by_cases c375 : n ≤ 400
  · exact blk375 n (by omega) c375 h1 h6 h16 h24
  by_cases c400 : n ≤ 425
  · exact blk400 n (by omega) c400 h1 h6 h16 h24
  by_cases c425 : n ≤ 450
  · exact blk425 n (by omega) c425 h1 h6 h16 h24
  by_cases c450 : n ≤ 475
  · exact blk450 n (by omega) c450 h1 h6 h16 h24
  by_cases c475 : n ≤ 500
  · exact blk475 n (by omega) c475 h1 h6 h16 h24
  omega
