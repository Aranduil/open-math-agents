import OMAStatements.S_arxiv_1909_01306_c2
import Mathlib

/-!
Proof for arxiv-1909.01306-c2: 1/2 < V(a,n)/n < 3/4 for 2 ≤ a ≤ n - 2, gcd(a,n) = 1.

Route. The interior points of P_{a,n}, one per row, form the points of the lattice
L = {(y, r) : n ∣ r + a y} in the open square (0,n)²; visible means primitive in L.
A short primitive vector U = (m, ±b) of L with m² ≤ n (Dirichlet's approximation theorem)
and a second basis vector cut the square into lines parallel to U. On each line the
visible points are the integers coprime to the line index k in an interval of length
u·W(k), u = n/(mb), so their number is the length times φ(k)/k up to an error E(k)
(Möbius inversion: E(k) ≤ τ(k); for k ≤ 128 a finite block check gives a sharper E(k)).
Summing gives |V - n·A(m,b)| ≤ err(m,b), with A an explicit average of φ(k)/k.
* m ≥ 300: analytic bounds on A (block sums of μ(d)/d) and on Σ τ(k) close both sides.
* m < 300: a certificate over all shapes (m, b, sign) checks n·A ∓ err against n/2 and
  3n/4 for n above a threshold thr(m,b,sign) ≤ 1025, and the pairs with n below it
  are checked directly (n ≤ 1024); four shapes are treated exactly.
-/



-- Defs version 2 (2026-12-30 09:30 UTC): 12 thresholds raised by 1 (Lane A finding).
namespace OMA.P1909

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

/-- `f k = φ(|k|)/|k|`, with `f 0 = 0`. -/
def fq (k : ℤ) : ℚ := if k = 0 then 0 else (Nat.totient k.natAbs : ℚ) / k.natAbs

/-- Number of integers `j` with `α < j < β` and `gcd(j, k) = 1`. -/
def cnt (k : ℤ) (α β : ℚ) : ℕ :=
  ((Finset.Ioo ⌊α⌋ ⌈β⌉).filter (fun j : ℤ => (α < j ∧ (j : ℚ) < β) ∧ Int.gcd j k = 1)).card

/-- A valid per-line error bound. -/
def GoodE (E : ℕ → ℚ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ α β : ℚ, α ≤ β → |(cnt k α β : ℚ) - (β - α) * fq k| ≤ E k

/-- Main term for a short vector `(m, b)` (`pos = true`) or `(m, -b)` (`pos = false`). -/
def A (m b : ℕ) (pos : Bool) : ℚ :=
  if pos then (∑ i ∈ range b, ∑ k ∈ Ico (-(i : ℤ)) ((m : ℤ) - i), fq k) / (m * b)
  else (∑ i ∈ range b, ∑ k ∈ Ioc (i : ℤ) ((m : ℤ) + i), fq k) / (m * b)

/-- Total error for the shape. -/
def err (E : ℕ → ℚ) (m b : ℕ) (pos : Bool) : ℚ :=
  if pos then 1 + ∑ k ∈ Ico 1 m, E k + ∑ k ∈ Ico 1 b, E k
  else ∑ k ∈ Ico 1 (m + b), E k

/-- Points `(j, k)` with `gcd(j,k) = 1` and `j U + k W` in the open square `(0,n)²`. -/
def C (n : ℕ) (u₁ u₂ w₁ w₂ : ℤ) : ℕ :=
  (((Finset.Icc (-(n:ℤ)*n*n) (n*n*n)) ×ˢ (Finset.Icc (-(n:ℤ)*n*n) (n*n*n))).filter
    (fun p : ℤ × ℤ => Int.gcd p.1 p.2 = 1 ∧ 0 < p.1 * u₁ + p.2 * w₁ ∧ p.1 * u₁ + p.2 * w₁ < n ∧
      0 < p.1 * u₂ + p.2 * w₂ ∧ p.1 * u₂ + p.2 * w₂ < n)).card


/-- The four shapes whose main term is `1/2` or `3/4`. -/
def tight (m b : ℕ) (pos : Bool) : Prop :=
  (m = 2 ∧ b = 1) ∨ (pos = true ∧ m = 2 ∧ b = 2) ∨ (pos = true ∧ m = 3 ∧ b = 1)

/-- Shapes `(m, b, pos, t)` that need a direct check for `n < t` (all others: none). -/
def thrList : List (ℕ × ℕ × Bool × ℕ) := [
  (2, 2, false, 41), (3, 1, false, 121), (3, 2, true, 49), (3, 2, false, 40), (3, 3, true, 91), (3, 3, false, 57),
  (4, 1, true, 105), (4, 1, false, 53), (4, 2, true, 65), (4, 2, false, 55), (4, 3, true, 66), (4, 3, false, 61),
  (4, 4, true, 93), (4, 4, false, 75), (5, 1, true, 161), (5, 1, false, 105), (5, 2, true, 77), (5, 2, false, 59),
  (5, 3, true, 83), (5, 3, false, 74), (5, 4, true, 87), (5, 4, false, 83), (5, 5, true, 112), (5, 5, false, 93),
  (6, 1, true, 90), (6, 1, false, 63), (6, 2, true, 85), (6, 2, false, 74), (6, 3, true, 90), (6, 3, false, 85),
  (6, 4, true, 100), (6, 4, false, 98), (6, 5, true, 108), (6, 5, false, 117), (6, 6, true, 129), (6, 6, false, 133),
  (7, 1, true, 193), (7, 1, false, 107), (7, 2, true, 103), (7, 2, false, 83), (7, 3, true, 112), (7, 3, false, 91),
  (7, 4, true, 118), (7, 4, false, 114), (7, 5, true, 129), (7, 5, false, 124), (7, 6, true, 136), (7, 6, false, 145),
  (7, 7, true, 162), (7, 7, false, 153), (8, 1, true, 122), (8, 1, false, 95), (8, 2, true, 121), (8, 2, false, 92),
  (8, 3, true, 119), (8, 3, false, 115), (8, 4, true, 131), (8, 4, false, 129), (8, 5, true, 140), (8, 5, false, 144),
  (8, 6, true, 152), (8, 6, false, 160), (8, 7, true, 165), (8, 7, false, 172), (8, 8, true, 187), (8, 8, false, 194),
  (9, 1, true, 151), (9, 1, false, 110), (9, 2, true, 119), (9, 2, false, 114), (9, 3, true, 135), (9, 3, false, 126),
  (9, 4, true, 138), (9, 4, false, 146), (9, 5, true, 151), (9, 5, false, 155), (9, 6, true, 160), (9, 6, false, 176),
  (9, 7, true, 177), (9, 7, false, 191), (9, 8, true, 188), (9, 8, false, 208), (9, 9, true, 204), (9, 9, false, 221),
  (10, 1, true, 150), (10, 1, false, 106), (10, 2, true, 135), (10, 2, false, 126), (10, 3, true, 137), (10, 3, false, 146),
  (10, 4, true, 153), (10, 4, false, 158), (10, 5, true, 159), (10, 5, false, 173), (10, 6, true, 172), (10, 6, false, 196),
  (10, 7, true, 187), (10, 7, false, 207), (10, 8, true, 201), (10, 8, false, 223), (10, 9, true, 208), (10, 9, false, 238),
  (10, 10, true, 226), (10, 10, false, 252), (11, 1, true, 212), (11, 1, false, 146), (11, 2, true, 161), (11, 2, false, 136),
  (11, 3, true, 164), (11, 3, false, 149), (11, 4, true, 168), (11, 4, false, 169), (11, 5, true, 183), (11, 5, false, 187),
  (11, 6, true, 190), (11, 6, false, 206), (11, 7, true, 207), (11, 7, false, 216), (11, 8, true, 219), (11, 8, false, 234),
  (11, 9, true, 228), (11, 9, false, 247), (11, 10, true, 238), (11, 10, false, 263), (11, 11, true, 262), (11, 11, false, 282),
  (12, 1, true, 167), (12, 2, true, 171), (12, 2, false, 151), (12, 3, true, 174), (12, 3, false, 170), (12, 4, true, 183),
  (12, 4, false, 193), (12, 5, true, 191), (12, 5, false, 207), (12, 6, true, 206), (12, 6, false, 224), (12, 7, true, 219),
  (12, 7, false, 235), (12, 8, true, 233), (12, 8, false, 250), (12, 9, true, 242), (12, 9, false, 265), (12, 10, true, 253),
  (12, 10, false, 288), (12, 11, true, 270), (12, 11, false, 305), (12, 12, true, 289), (12, 12, false, 323), (13, 1, true, 230),
  (13, 1, false, 172), (13, 2, true, 181), (13, 3, true, 195), (13, 3, false, 184), (13, 4, true, 200), (13, 4, false, 204),
  (13, 5, true, 210), (13, 5, false, 216), (13, 6, true, 218), (13, 6, false, 236), (13, 7, true, 237), (13, 7, false, 244),
  (13, 8, true, 247), (13, 8, false, 262), (13, 9, true, 258), (13, 9, false, 284), (13, 10, true, 268), (13, 10, false, 306),
  (13, 11, true, 286), (13, 11, false, 317), (13, 12, true, 298), (13, 12, false, 335), (13, 13, true, 318), (13, 13, false, 345),
  (14, 3, false, 209), (14, 4, true, 212), (14, 4, false, 223), (14, 5, true, 221), (14, 5, false, 237), (14, 6, true, 233),
  (14, 6, false, 252), (14, 7, true, 246), (14, 7, false, 263), (14, 8, true, 263), (14, 8, false, 288), (14, 9, true, 270),
  (14, 9, false, 309), (14, 10, true, 282), (14, 10, false, 324), (14, 11, true, 299), (14, 11, false, 335), (14, 12, true, 314),
  (14, 12, false, 351), (14, 13, true, 327), (14, 13, false, 367), (14, 14, true, 346), (14, 14, false, 383), (15, 1, true, 235),
  (15, 4, false, 240), (15, 5, true, 239), (15, 5, false, 248), (15, 6, true, 248), (15, 6, false, 267), (15, 7, true, 264),
  (15, 7, false, 285), (15, 8, true, 275), (15, 8, false, 309), (15, 9, true, 288), (15, 9, false, 323), (15, 10, true, 297),
  (15, 10, false, 339), (15, 11, true, 316), (15, 11, false, 349), (15, 12, true, 329), (15, 12, false, 370), (15, 13, true, 344),
  (15, 13, false, 380), (15, 14, true, 357), (15, 14, false, 402), (15, 15, true, 377), (15, 15, false, 417), (16, 1, true, 267),
  (16, 5, false, 261), (16, 6, true, 269), (16, 6, false, 287), (16, 7, true, 283), (16, 7, false, 305), (16, 8, true, 296),
  (16, 8, false, 321), (16, 9, true, 303), (16, 9, false, 336), (16, 10, true, 318), (16, 10, false, 350), (16, 11, true, 333),
  (16, 11, false, 366), (16, 12, true, 348), (16, 12, false, 381), (16, 13, true, 362), (16, 13, false, 398), (16, 14, true, 377),
  (16, 14, false, 416), (16, 15, true, 391), (16, 15, false, 436), (16, 16, true, 414), (16, 16, false, 449), (17, 1, true, 296),
  (17, 6, false, 304), (17, 7, true, 297), (17, 7, false, 314), (17, 8, true, 309), (17, 8, false, 332), (17, 9, true, 318),
  (17, 9, false, 345), (17, 10, true, 327), (17, 10, false, 365), (17, 11, true, 347), (17, 11, false, 375), (17, 12, true, 359),
  (17, 12, false, 397), (17, 13, true, 375), (17, 13, false, 409), (17, 14, true, 388), (17, 14, false, 433), (17, 15, true, 404),
  (17, 15, false, 448), (17, 16, true, 421), (17, 16, false, 455), (17, 17, true, 437), (17, 17, false, 472), (18, 7, false, 333),
  (18, 8, false, 348), (18, 9, true, 332), (18, 9, false, 367), (18, 10, true, 344), (18, 10, false, 381), (18, 11, true, 359),
  (18, 11, false, 397), (18, 12, true, 376), (18, 12, false, 414), (18, 13, true, 389), (18, 13, false, 432), (18, 14, true, 404),
  (18, 14, false, 450), (18, 15, true, 419), (18, 15, false, 458), (18, 16, true, 438), (18, 16, false, 477), (18, 17, true, 448),
  (18, 17, false, 493), (18, 18, true, 467), (18, 18, false, 518), (19, 8, false, 364), (19, 9, false, 377), (19, 10, false, 398),
  (19, 11, true, 375), (19, 11, false, 409), (19, 12, true, 388), (19, 12, false, 432), (19, 13, true, 405), (19, 13, false, 445),
  (19, 14, true, 417), (19, 14, false, 456), (19, 15, true, 434), (19, 15, false, 476), (19, 16, true, 451), (19, 16, false, 494),
  (19, 17, true, 463), (19, 17, false, 514), (19, 18, true, 477), (19, 18, false, 532), (19, 19, true, 495), (19, 19, false, 547),
  (20, 9, false, 401), (20, 10, false, 416), (20, 11, false, 434), (20, 12, true, 404), (20, 12, false, 451), (20, 13, true, 416),
  (20, 13, false, 457), (20, 14, true, 433), (20, 14, false, 480), (20, 15, true, 447), (20, 15, false, 498), (20, 16, true, 466),
  (20, 16, false, 520), (20, 17, true, 477), (20, 17, false, 533), (20, 18, true, 493), (20, 18, false, 552), (20, 19, true, 506),
  (20, 19, false, 568), (20, 20, true, 524), (20, 20, false, 594), (21, 11, false, 448), (21, 12, false, 459), (21, 13, false, 477),
  (21, 14, true, 446), (21, 14, false, 498), (21, 15, true, 463), (21, 15, false, 521), (21, 16, true, 480), (21, 16, false, 536),
  (21, 17, true, 492), (21, 17, false, 550), (21, 18, true, 507), (21, 18, false, 570), (21, 19, true, 521), (21, 19, false, 591),
  (21, 20, true, 535), (21, 20, false, 612), (21, 21, true, 554), (21, 21, false, 628), (22, 13, false, 495), (22, 14, false, 520),
  (22, 15, false, 537), (22, 16, true, 503), (22, 16, false, 552), (22, 17, true, 513), (22, 17, false, 567), (22, 18, true, 529),
  (22, 18, false, 592), (22, 19, true, 543), (22, 19, false, 609), (22, 20, true, 558), (22, 20, false, 628), (22, 21, true, 572),
  (22, 21, false, 651), (22, 22, true, 596), (22, 22, false, 666), (23, 14, false, 534), (23, 15, false, 550), (23, 16, false, 567),
  (23, 17, true, 534), (23, 17, false, 588), (23, 18, true, 548), (23, 18, false, 608), (23, 19, true, 562), (23, 19, false, 622),
  (23, 20, true, 577), (23, 20, false, 649), (23, 21, true, 591), (23, 21, false, 664), (23, 22, true, 612), (23, 22, false, 680),
  (23, 23, true, 634), (23, 23, false, 696), (24, 16, false, 593), (24, 17, false, 608), (24, 18, false, 626), (24, 19, true, 577),
  (24, 19, false, 648), (24, 20, true, 593), (24, 20, false, 666), (24, 21, true, 607), (24, 21, false, 683), (24, 22, true, 629),
  (24, 22, false, 700), (24, 23, true, 646), (24, 23, false, 718), (24, 24, true, 666), (24, 24, false, 735), (25, 18, false, 648),
  (25, 19, false, 662), (25, 20, false, 681), (25, 21, false, 699), (25, 22, true, 642), (25, 22, false, 719), (25, 23, true, 661),
  (25, 23, false, 732), (25, 24, true, 676), (25, 24, false, 747), (25, 25, true, 692), (25, 25, false, 760), (26, 19, false, 680),
  (26, 20, false, 700), (26, 21, false, 720), (26, 22, false, 735), (26, 23, false, 746), (26, 24, true, 691), (26, 24, false, 762),
  (26, 25, true, 703), (26, 25, false, 776), (26, 26, true, 720), (26, 26, false, 800), (27, 21, false, 735), (27, 22, false, 748),
  (27, 23, false, 760), (27, 24, false, 777), (27, 25, false, 798), (27, 26, true, 735), (27, 26, false, 818), (27, 27, true, 755),
  (27, 27, false, 833), (28, 24, false, 799), (28, 25, false, 817), (28, 26, false, 834), (28, 27, false, 846), (28, 28, false, 872),
  (29, 26, false, 845), (29, 27, false, 871), (29, 28, false, 888), (29, 29, false, 910), (30, 28, false, 914), (30, 29, false, 932),
  (30, 30, false, 950), (31, 30, false, 968), (31, 31, false, 983), (32, 32, false, 1025)]

/-- Direct-check threshold of a shape (0 when none is needed). -/
def thr (m b : ℕ) (pos : Bool) : ℕ :=
  ((thrList.find? (fun t => t.1 = m ∧ t.2.1 = b ∧ t.2.2.1 = pos)).map (fun t => t.2.2.2)).getD 0

/-- Mixed error bound: a table for `k ≤ K`, the number of divisors beyond. -/
def Emix (t : ℕ → ℚ) (K : ℕ) (k : ℕ) : ℚ := if k ≤ K then t k else (Nat.divisors k).card

/-- Finite check of a candidate bound `e` for one `k`: every block of `L ≤ k` consecutive integers
starting at `s < k`. -/
def blockOK (k : ℕ) (e : ℚ) : Prop :=
  ∀ s < k, ∀ L ≤ k,
    let c : ℚ := ((Finset.Ico s (s + L)).filter (fun j => Nat.gcd j k = 1)).card
    (1 ≤ L → c - (L - 1) * fq k ≤ e) ∧ ((L + 1) * fq k - c ≤ e)

/-- Row form of `V`. -/
def Vrow (a n : ℕ) : ℕ :=
  ((Finset.Ioo 0 n).filter (fun y => Nat.gcd ((a * y + n - 1) / n) y = 1)).card

/-- What the certificate lane proves (with its own table `etab`, checked by `blockOK`). -/
def CertProp (etab : ℕ → ℚ) : Prop :=
  ∀ m b : ℕ, 2 ≤ m → m < 300 → 1 ≤ b → b ≤ m → ∀ pos : Bool, ¬ tight m b pos →
    ∀ n : ℕ, m * m ≤ n → thr m b pos ≤ n →
      (n : ℚ) < 2 * (n * A m b pos - err (Emix etab 128) m b pos) ∧
      4 * (n * A m b pos + err (Emix etab 128) m b pos) < 3 * n

/-- What the direct-check lane proves. `(y, r)` is a vector of the lattice
`{(y, r) : r ≡ -a y (mod n)}`; `pos` is the sign of `r`. -/
def DirectProp : Prop :=
  ∀ n : ℕ, n ≤ 1024 → ∀ a : ℕ, 2 ≤ a → a + 2 ≤ n → Nat.Coprime a n →
    ∀ y : ℕ, 1 ≤ y → ∀ r : ℤ, r ≠ 0 → (n : ℤ) ∣ r + a * y →
      max y r.natAbs * max y r.natAbs ≤ n →
      n < thr (max y r.natAbs) (min y r.natAbs) (decide (0 < r)) →
      n < 2 * Vrow a n ∧ 4 * Vrow a n < 3 * n

-- from L1.lean




lemma card_Ioo_bounds (x y : ℚ) (h : x ≤ y) :
    y - x - 1 ≤ ((Ioo ⌊x⌋ ⌈y⌉).card : ℚ) ∧ ((Ioo ⌊x⌋ ⌈y⌉).card : ℚ) ≤ y - x + 1 := by
  rw [Int.card_Ioo]
  have h1 := Int.floor_le x
  have h2 := Int.le_ceil y
  have h3 := Int.lt_floor_add_one x
  have h4 := Int.ceil_lt_add_one y
  constructor
  · have : ((⌈y⌉ - ⌊x⌋ - 1 : ℤ) : ℚ) ≤ ((⌈y⌉ - ⌊x⌋ - 1).toNat : ℤ) := by exact_mod_cast Int.self_le_toNat _
    push_cast at this ⊢
    have e : (((⌈y⌉ - ⌊x⌋ - 1).toNat : ℕ) : ℚ) = (((⌈y⌉ - ⌊x⌋ - 1).toNat : ℤ) : ℚ) := by norm_cast
    rw [e]; linarith
  · have hpos : 0 ≤ ⌈y⌉ - ⌊x⌋ - 1 + 1 := by
      have : (⌊x⌋ : ℚ) ≤ ⌈y⌉ := by linarith
      have : ⌊x⌋ ≤ ⌈y⌉ := by exact_mod_cast this
      omega
    rcases le_or_gt 0 (⌈y⌉ - ⌊x⌋ - 1) with h0 | h0
    · have e : (((⌈y⌉ - ⌊x⌋ - 1).toNat : ℕ) : ℚ) = ((⌈y⌉ - ⌊x⌋ - 1 : ℤ) : ℚ) := by
        rw [← Int.toNat_of_nonneg h0]; norm_cast
      rw [e]; push_cast; linarith
    · have : (⌈y⌉ - ⌊x⌋ - 1).toNat = 0 := by omega
      rw [this]; push_cast; linarith

lemma mult_card (d : ℕ) (hd : 0 < d) (α β : ℚ) :
    ((Ioo ⌊α⌋ ⌈β⌉).filter (fun j : ℤ => (α < j ∧ (j : ℚ) < β) ∧ (d : ℤ) ∣ j)).card =
      (Ioo ⌊α / d⌋ ⌈β / d⌉).card := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  symm
  apply Finset.card_bij (fun t _ => (d : ℤ) * t)
  · intro t ht
    simp only [mem_Ioo, Int.floor_lt, Int.lt_ceil] at ht
    simp only [mem_filter, mem_Ioo, Int.floor_lt, Int.lt_ceil]
    push_cast
    have h1 : α < d * t := by rw [div_lt_iff₀ hd'] at ht; linarith [ht.1]
    have h2 : (d : ℚ) * t < β := by have := ht.2; rw [lt_div_iff₀ hd'] at this; linarith
    exact ⟨⟨h1, h2⟩, ⟨h1, h2⟩, dvd_mul_right _ _⟩
  · intro t₁ _ t₂ _ h
    have : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact mul_left_cancel₀ this h
  · intro j hj
    simp only [mem_filter, mem_Ioo, Int.floor_lt, Int.lt_ceil] at hj
    obtain ⟨_, ⟨h1, h2⟩, t, rfl⟩ := hj
    refine ⟨t, ?_, rfl⟩
    simp only [mem_Ioo, Int.floor_lt, Int.lt_ceil]
    push_cast at h1 h2
    constructor
    · rw [div_lt_iff₀ hd']; linarith
    · rw [lt_div_iff₀ hd']; linarith

lemma coprime_ind (k : ℕ) (hk : 1 ≤ k) (j : ℤ) :
    (if Int.gcd j k = 1 then (1 : ℤ) else 0) =
      ∑ d ∈ k.divisors, if (d : ℤ) ∣ j then μ d else 0 := by
  have hg : 0 < Int.gcd j k := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (by omega : k ≠ 0))
  have key : ∑ d ∈ (Int.gcd j k).divisors, μ d = if Int.gcd j k = 1 then 1 else 0 := by
    have := congrArg (fun f : ArithmeticFunction ℤ => f (Int.gcd j k)) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply, one_apply] at this
    rw [this]
  rw [← key, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Nat.mem_divisors, mem_filter]
  constructor
  · rintro ⟨hd, -⟩
    have h1 : d ∣ k := hd.trans (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (a := j) (b := k)))
    refine ⟨⟨h1, by omega⟩, ?_⟩
    have := Int.gcd_dvd_left (a := j) (b := k)
    exact (Int.natCast_dvd_natCast.mpr hd).trans this
  · rintro ⟨⟨h1, -⟩, h2⟩
    refine ⟨?_, hg.ne'⟩
    exact Int.dvd_gcd h2 (Int.natCast_dvd_natCast.mpr h1)

lemma totient_moebius (k : ℕ) (hk : 1 ≤ k) :
    (Nat.totient k : ℤ) = ∑ d ∈ k.divisors, μ d * ((k / d : ℕ) : ℤ) := by
  have hI : Finset.Ioc 0 k = Finset.Ico 1 (1 + k) := by
    ext x; simp only [mem_Ioc, mem_Ico]; omega
  rw [← Nat.filter_coprime_Ico_eq_totient k 1, ← hI, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have : ∀ x ∈ Ioc 0 k, (if k.Coprime x then (1 : ℤ) else 0) =
      ∑ d ∈ k.divisors, if (d : ℤ) ∣ (x : ℤ) then μ d else 0 := by
    intro x _
    rw [← coprime_ind k hk x, Int.gcd_natCast_natCast, Nat.gcd_comm]
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.Ioc_filter_dvd_card_eq_div k d]
  simp only [Int.natCast_dvd_natCast, nsmul_eq_mul, mul_comm]

lemma fq_eq (k : ℕ) (hk : 1 ≤ k) : fq k = ∑ d ∈ k.divisors, (μ d : ℚ) / d := by
  have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp only [fq, hk0, if_false, Int.natAbs_natCast]
  have h := totient_moebius k hk
  have h' : (Nat.totient k : ℚ) = ∑ d ∈ k.divisors, (μ d : ℚ) * ((k / d : ℕ) : ℚ) := by
    rw [show (Nat.totient k : ℚ) = ((Nat.totient k : ℤ) : ℚ) by norm_cast, h]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [h', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℚ) ≠ 0 := by
    have : d ≠ 0 := Nat.pos_of_mem_divisors hd |>.ne'
    exact_mod_cast this
  have hk0' : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [Nat.cast_div hdk hd0]
  field_simp

lemma cnt_eq_sum (k : ℕ) (hk : 1 ≤ k) (α β : ℚ) :
    (cnt k α β : ℤ) = ∑ d ∈ k.divisors, μ d *
      ((Ioo ⌊α⌋ ⌈β⌉).filter (fun j : ℤ => (α < j ∧ (j : ℚ) < β) ∧ (d : ℤ) ∣ j)).card := by
  unfold cnt
  rw [← Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_congr rfl (fun j _ => coprime_ind k hk j), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, mul_comm]

lemma cnt_bound (k : ℕ) (hk : 1 ≤ k) (α β : ℚ) (h : α ≤ β) :
    |(cnt k α β : ℚ) - (β - α) * fq k| ≤ (k.divisors.card : ℚ) := by
  have h1 : (cnt k α β : ℚ) = ∑ d ∈ k.divisors, (μ d : ℚ) * (Ioo ⌊α / d⌋ ⌈β / d⌉).card := by
    have := congrArg (fun z : ℤ => (z : ℚ)) (cnt_eq_sum k hk α β)
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro d hd
    rw [mult_card d (Nat.pos_of_mem_divisors hd)]
  rw [h1, fq_eq k hk, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ k.divisors, ((μ d : ℚ) * (Ioo ⌊α / d⌋ ⌈β / d⌉).card - (β - α) * ((μ d : ℚ) / d))|
      ≤ ∑ d ∈ k.divisors, |(μ d : ℚ) * (Ioo ⌊α / d⌋ ⌈β / d⌉).card - (β - α) * ((μ d : ℚ) / d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ k.divisors, (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
        have hb := card_Ioo_bounds (α / d) (β / d) (div_le_div_of_nonneg_right h hd0.le)
        have e : (μ d : ℚ) * (Ioo ⌊α / d⌋ ⌈β / d⌉).card - (β - α) * ((μ d : ℚ) / d) =
            (μ d : ℚ) * ((Ioo ⌊α / d⌋ ⌈β / d⌉).card - (β / d - α / d)) := by ring
        rw [e, abs_mul]
        have hm : |(μ d : ℚ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        have hc : |((Ioo ⌊α / d⌋ ⌈β / d⌉).card : ℚ) - (β / d - α / d)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
        calc |(μ d : ℚ)| * |((Ioo ⌊α / d⌋ ⌈β / d⌉).card : ℚ) - (β / d - α / d)| ≤ 1 * 1 :=
              mul_le_mul hm hc (abs_nonneg _) zero_le_one
          _ = 1 := by ring
    _ = (k.divisors.card : ℚ) := by simp

-- from L2.lean



def cN (k s L : ℕ) : ℕ := ((Ico s (s + L)).filter (fun j => Nat.gcd j k = 1)).card

lemma cN_add (k s L L' : ℕ) : cN k s (L + L') = cN k s L + cN k (s + L) L' := by
  unfold cN
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    congr 1; ring_nf
  · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma cN_k (k s : ℕ) : cN k s k = Nat.totient k := by
  rw [← Nat.filter_coprime_Ico_eq_totient k s]
  unfold cN
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [Nat.coprime_comm]

lemma cN_periodic (k s L q : ℕ) : cN k s (L + q * k) = cN k s L + q * Nat.totient k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show L + (q + 1) * k = (L + q * k) + k by ring, cN_add, ih, cN_k]; ring

lemma cN_shift (k s L t : ℕ) : cN k (s + k * t) L = cN k s L := by
  unfold cN
  symm
  apply Finset.card_bij (fun x _ => x + k * t)
  · intro x hx
    simp only [mem_filter, mem_Ico] at hx ⊢
    refine ⟨by omega, ?_⟩
    rw [Nat.gcd_comm, Nat.gcd_add_mul_left_right, Nat.gcd_comm]; exact hx.2
  · intro x _ y _ h; omega
  · intro y hy
    simp only [mem_filter, mem_Ico] at hy
    refine ⟨y - k * t, ?_, by omega⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨by omega, ?_⟩
    have : y = (y - k * t) + k * t := by omega
    rw [this, Nat.gcd_comm, Nat.gcd_add_mul_left_right, Nat.gcd_comm] at hy
    exact hy.2

/-- Integer-start version. -/
lemma cZ_eq (k : ℕ) (hk : 1 ≤ k) (s0 : ℤ) (L : ℕ) :
    ((Ico s0 (s0 + L)).filter (fun j : ℤ => Int.gcd j k = 1)).card = cN k (s0 % k).toNat L := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hr : 0 ≤ s0 % k := Int.emod_nonneg _ hk'.ne'
  set r := s0 % k with hrdef
  have hq : s0 = r + k * (s0 / k) := by rw [hrdef]; linarith [Int.mul_ediv_add_emod s0 (k : ℤ)]
  unfold cN
  symm
  apply Finset.card_bij (fun (x : ℕ) _ => ((x : ℤ) + k * (s0 / k)))
  · intro x hx
    simp only [mem_filter, mem_Ico] at hx ⊢
    have hx1 : r.toNat ≤ x := hx.1.1
    have hx2 : x < r.toNat + L := hx.1.2
    have e : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.gcd_comm, Int.gcd_add_mul_left_right, Int.gcd_comm, Int.gcd_natCast_natCast]
    exact hx.2
  · intro x _ y _ h; exact_mod_cast (by linarith : (x : ℤ) = y)
  · intro y hy
    simp only [mem_filter, mem_Ico] at hy
    have e : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
    refine ⟨(y - k * (s0 / k)).toNat, ?_, by omega⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have h2 := hy.2
    have : y = ((y - k * (s0 / k)).toNat : ℤ) + k * (s0 / k) := by omega
    rw [this, Int.gcd_comm, Int.gcd_add_mul_left_right, Int.gcd_comm, Int.gcd_natCast_natCast] at h2
    exact h2



lemma fq_nat (k : ℕ) (hk : 1 ≤ k) : (Nat.totient k : ℚ) = k * fq k ∧ 0 ≤ fq k := by
  have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp only [fq, hk0, if_false, Int.natAbs_natCast]
  refine ⟨by field_simp, by positivity⟩

lemma good_of_block (k : ℕ) (hk : 1 ≤ k) (e : ℚ) (h : blockOK k e) (α β : ℚ) (hab : α ≤ β) :
    |(cnt k α β : ℚ) - (β - α) * fq k| ≤ e := by
  obtain ⟨hφ, hf⟩ := fq_nat k hk
  have hfl := Int.floor_le α
  have hfl2 := Int.lt_floor_add_one α
  have hce := Int.le_ceil β
  have hce2 := Int.ceil_lt_add_one β
  have hle : ⌊α⌋ ≤ ⌈β⌉ := by
    have : (⌊α⌋ : ℚ) ≤ ⌈β⌉ := by linarith
    exact_mod_cast this
  set L : ℕ := (⌈β⌉ - ⌊α⌋ - 1).toNat with hL
  have hLe1 : (⌈β⌉ : ℤ) ≤ ⌊α⌋ + 1 + L := by omega
  have hLe2 : L = 0 ∨ (⌈β⌉ : ℤ) = ⌊α⌋ + 1 + L := by omega
  have hcnt : cnt k α β = cN k ((⌊α⌋ + 1) % k).toNat L := by
    rw [← cZ_eq k hk]
    unfold cnt
    congr 1
    ext j
    simp only [mem_filter, mem_Ioo, mem_Ico, Int.floor_lt, Int.lt_ceil]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩
      have h1' : ⌊α⌋ < j := Int.floor_lt.mpr h1
      have h2' : j < ⌈β⌉ := Int.lt_ceil.mpr h2
      exact ⟨⟨by omega, by omega⟩, by exact_mod_cast h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h1' : α < j := Int.floor_lt.mp (by omega)
      have h2' : (j : ℚ) < β := Int.lt_ceil.mp (by omega)
      exact ⟨⟨h1', h2'⟩, ⟨h1', h2'⟩, by exact_mod_cast h3⟩
  set s := ((⌊α⌋ + 1) % k).toNat with hs
  have hsk : s < k := by
    have : (⌊α⌋ + 1) % (k : ℤ) < k := Int.emod_lt_of_pos _ (by exact_mod_cast hk)
    omega
  have hT1 : (β - α) ≤ L + 1 := by
    have : ((⌈β⌉ : ℤ) : ℚ) ≤ ⌊α⌋ + 1 + L := by exact_mod_cast hLe1
    linarith
  have hT2 : (L : ℚ) - 1 ≤ β - α := by
    rcases hLe2 with h0 | h0
    · rw [h0]; push_cast; linarith
    · have : ((⌈β⌉ : ℤ) : ℚ) = ⌊α⌋ + 1 + L := by exact_mod_cast h0
      linarith
  rw [hcnt, abs_le]
  have he0 : 0 ≤ e := by
    have := (h 0 (by omega) 0 (by omega)).2
    simp only [Nat.cast_zero, zero_add, Finset.Ico_self, Finset.filter_empty, Finset.card_empty] at this
    linarith
  constructor
  · -- lower: (β-α) f - c ≤ e
    have key := (h s hsk (L % k) (Nat.mod_lt _ (by omega)).le).2
    have hp := cN_periodic k s (L % k) (L / k)
    rw [Nat.mod_add_div' L k] at hp
    have hp' : (cN k s L : ℚ) = cN k s (L % k) + (L / k : ℕ) * (k * fq k) := by
      rw [hp, ← hφ]; push_cast; ring
    have hLq : (L : ℚ) = (L % k : ℕ) + (L / k : ℕ) * k := by
      have := Nat.mod_add_div' L k; exact_mod_cast this.symm
    have : (β - α) * fq k ≤ (L + 1) * fq k := mul_le_mul_of_nonneg_right hT1 hf
    change ((L % k : ℕ) + 1 : ℚ) * fq k - (cN k s (L % k) : ℚ) ≤ e at key
    nlinarith
  · -- upper: c - (β-α) f ≤ e
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · have : cN k s L = 0 := by simp [cN, h0]
      rw [this]; push_cast
      nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ β - α) hf]
    · set L1 := (L - 1) % k + 1 with hL1
      have hL1k : L1 ≤ k := by have := Nat.mod_lt (L - 1) (by omega : k > 0); omega
      have key := (h s hsk L1 hL1k).1 (by omega)
      have hLsplit : L = L1 + (L - 1) / k * k := by
        have := Nat.mod_add_div' (L - 1) k; omega
      have hp := cN_periodic k s L1 ((L - 1) / k)
      rw [← hLsplit] at hp
      have hp' : (cN k s L : ℚ) = cN k s L1 + ((L - 1) / k : ℕ) * (k * fq k) := by
        rw [hp, ← hφ]; push_cast; ring
      have hLq : (L : ℚ) = (L1 : ℕ) + ((L - 1) / k : ℕ) * k := by exact_mod_cast hLsplit
      have : ((L : ℚ) - 1) * fq k ≤ (β - α) * fq k := mul_le_mul_of_nonneg_right hT2 hf
      change (cN k s L1 : ℚ) - ((L1 : ℚ) - 1) * fq k ≤ e at key
      nlinarith

-- from L3.lean



lemma fq_neg (k : ℤ) : fq (-k) = fq k := by simp [fq, Int.natAbs_neg]

/-- Weight identity for the positive main term. -/
lemma blockP (m b : ℕ) (hbm : b ≤ m) (g : ℤ → ℚ) :
    ∑ i ∈ range b, ∑ k ∈ Ico (-(i : ℤ)) ((m : ℤ) - i), g k =
      ∑ k ∈ Ioo (-(b : ℤ)) m, ((min (b : ℤ) (m - k) - max 0 (-k) : ℤ) : ℚ) * g k := by
  rw [Finset.sum_comm' (t' := Ioo (-(b : ℤ)) m)
    (s' := fun k => (range b).filter (fun i : ℕ => -(i : ℤ) ≤ k ∧ k < m - i))]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    simp only [mem_Ioo] at hk
    have : ((range b).filter (fun i : ℕ => -(i : ℤ) ≤ k ∧ k < m - i)) =
        Finset.Ico (max 0 (-k)).toNat (min (b : ℤ) (m - k)).toNat := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
    have e : (((min (b : ℤ) (m - k)).toNat - (max 0 (-k)).toNat : ℕ) : ℤ) =
        min (b : ℤ) (m - k) - max 0 (-k) := by omega
    rw [this, Nat.card_Ico]; exact_mod_cast e
  · intro i k
    simp only [mem_range, mem_Ico, mem_Ioo, mem_filter]
    omega

/-- Weight identity for the negative main term. -/
lemma blockN (m b : ℕ) (hbm : b ≤ m) (g : ℤ → ℚ) :
    ∑ i ∈ range b, ∑ k ∈ Ioc (i : ℤ) ((m : ℤ) + i), g k =
      ∑ k ∈ Ioo (0 : ℤ) (m + b), ((min (b : ℤ) k - max 0 (k - m) : ℤ) : ℚ) * g k := by
  rw [Finset.sum_comm' (t' := Ioo (0 : ℤ) (m + b))
    (s' := fun k => (range b).filter (fun i : ℕ => (i : ℤ) < k ∧ k ≤ m + i))]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    simp only [mem_Ioo] at hk
    have : ((range b).filter (fun i : ℕ => (i : ℤ) < k ∧ k ≤ m + i)) =
        Finset.Ico (max 0 (k - m)).toNat (min (b : ℤ) k).toNat := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
    have e : (((min (b : ℤ) k).toNat - (max 0 (k - m)).toNat : ℕ) : ℤ) =
        min (b : ℤ) k - max 0 (k - m) := by omega
    rw [this, Nat.card_Ico]; exact_mod_cast e
  · intro i k
    simp only [mem_range, mem_Ioc, mem_Ioo, mem_filter]
    omega



lemma cnt_natAbs (k : ℤ) (α β : ℚ) : cnt k α β = cnt (k.natAbs : ℤ) α β := by
  unfold cnt; congr 1

lemma fq_natAbs (k : ℤ) : fq k = fq (k.natAbs : ℤ) := by
  unfold fq
  rcases eq_or_ne k 0 with h | h
  · simp [h]
  · have : (k.natAbs : ℤ) ≠ 0 := by omega
    simp [h, this, Int.natAbs_abs]

lemma good_int (E : ℕ → ℚ) (hE : GoodE E) (k : ℤ) (hk : k ≠ 0) (α β : ℚ) (h : α ≤ β) :
    |(cnt k α β : ℚ) - (β - α) * fq k| ≤ E k.natAbs := by
  rw [cnt_natAbs, fq_natAbs]
  exact hE _ (by omega) α β h

lemma cnt_zero_le (β : ℚ) : cnt 0 0 β ≤ 1 := by
  unfold cnt
  calc _ ≤ ({1} : Finset ℤ).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [mem_filter, Int.gcd_zero_right] at hj
        have h1 : (0 : ℚ) < j := hj.2.1.1
        have h2 : (0 : ℤ) < j := by exact_mod_cast h1
        simp only [mem_singleton]; omega
    _ = 1 := by simp

/-- Sum over a finset of `ℤ` of the form `Ioo 0 m` as a sum over `Ico 1 m` of `ℕ`. -/
lemma sum_Ioo_nat (m : ℕ) (g : ℕ → ℚ) :
    ∑ k ∈ Ioo (0 : ℤ) m, g k.natAbs = ∑ k ∈ Ico 1 m, g k := by
  apply Finset.sum_bij (fun k _ => k.natAbs)
  · intro k hk; simp only [mem_Ioo] at hk; simp only [mem_Ico]; omega
  · intro x hx y hy h; simp only [mem_Ioo] at hx hy; omega
  · intro k hk; simp only [mem_Ico] at hk; exact ⟨k, by simp only [mem_Ioo]; omega, by simp⟩
  · intro _ _; rfl

lemma sum_Ioo_neg (b : ℕ) (g : ℕ → ℚ) :
    ∑ k ∈ Ioo (-(b : ℤ)) 0, g k.natAbs = ∑ k ∈ Ico 1 b, g k := by
  apply Finset.sum_bij (fun k _ => k.natAbs)
  · intro k hk; simp only [mem_Ioo] at hk; simp only [mem_Ico]; omega
  · intro x hx y hy h; simp only [mem_Ioo] at hx hy; omega
  · intro k hk; simp only [mem_Ico] at hk; exact ⟨-(k : ℤ), by simp only [mem_Ioo]; omega, by simp⟩
  · intro _ _; rfl

/-- Generic assembly: a union of lines indexed by a finset `R`. -/
lemma ncard_lines (R : Finset ℤ) (α β : ℤ → ℚ) (P : ℤ × ℤ → Prop)
    (hP : ∀ p, P p ↔ p.2 ∈ R ∧ (α p.2 < p.1 ∧ (p.1 : ℚ) < β p.2) ∧ Int.gcd p.1 p.2 = 1) :
    {p | P p}.ncard = ∑ k ∈ R, cnt k (α k) (β k) := by
  classical
  let F : Finset (ℤ × ℤ) := R.biUnion (fun k =>
    ((Ioo ⌊α k⌋ ⌈β k⌉).filter (fun j : ℤ => (α k < j ∧ (j : ℚ) < β k) ∧ Int.gcd j k = 1)).map
      ⟨fun j => (j, k), fun x y h => by simpa using h⟩)
  have hS : {p | P p} = (F : Set (ℤ × ℤ)) := by
    ext ⟨j, k⟩
    simp only [Set.mem_setOf_eq, hP, F, coe_biUnion, coe_map, coe_filter, Set.mem_iUnion,
      Set.mem_image, Set.mem_setOf_eq, mem_coe, Function.Embedding.coeFn_mk, Prod.mk.injEq, mem_Ioo,
      exists_prop]
    constructor
    · rintro ⟨hk, ⟨h1, h2⟩, h3⟩
      exact ⟨k, hk, j, ⟨⟨Int.floor_lt.mpr h1, Int.lt_ceil.mpr h2⟩, ⟨h1, h2⟩, h3⟩, rfl⟩
    · rintro ⟨k', hk', j', ⟨-, ⟨h1, h2⟩, h3⟩, he⟩
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hk', ⟨h1, h2⟩, h3⟩
  rw [hS, Set.ncard_coe_finset, Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro k _; rw [Finset.card_map]; rfl
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h⟩ := hp2
    exact hxy (Prod.mk.inj h).2.symm



lemma minmax_shift (L x y z : ℚ) : min (L + x) (L + y) - max L (L + z) = min x y - max 0 z := by
  have : max L (L + z) = L + max 0 z := by rw [← max_add_add_left]; simp
  rw [min_add_add_left, this]; ring

lemma scale_mm (u x y z : ℚ) (hu : 0 ≤ u) :
    min (x * u) (y * u) - max 0 (z * u) = u * (min x y - max 0 z) := by
  rw [← min_mul_of_nonneg _ _ hu]
  have : max 0 (z * u) = max 0 z * u := by
    rw [max_mul_of_nonneg _ _ hu]; simp
  rw [this]; ring

lemma err_split (E : ℕ → ℚ) (m b : ℕ) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    ∑ k ∈ Ioo (-(b : ℤ)) m, (if k = 0 then (1 : ℚ) else E k.natAbs) = err E m b true := by
  simp only [err, if_true]
  rw [show Ioo (-(b : ℤ)) m = Ioo (-(b : ℤ)) 0 ∪ (insert 0 (Ioo 0 (m : ℤ))) from by
    ext k; simp only [mem_Ioo, mem_union, mem_insert]; omega]
  rw [sum_union (by rw [disjoint_left]; intro k; simp only [mem_Ioo, mem_insert]; omega),
    sum_insert (by simp)]
  rw [if_pos rfl]
  rw [Finset.sum_congr rfl (fun k hk => if_neg (by simp only [mem_Ioo] at hk; omega) :
      ∀ k ∈ Ioo (-(b : ℤ)) 0, (if k = 0 then (1 : ℚ) else E k.natAbs) = E k.natAbs)]
  rw [Finset.sum_congr rfl (fun k hk => if_neg (by simp only [mem_Ioo] at hk; omega) :
      ∀ k ∈ Ioo (0 : ℤ) m, (if k = 0 then (1 : ℚ) else E k.natAbs) = E k.natAbs)]
  rw [sum_Ioo_nat, sum_Ioo_neg]; ring

lemma err_splitN (E : ℕ → ℚ) (m b : ℕ) :
    ∑ k ∈ Ioo (0 : ℤ) (m + b), E k.natAbs = err E m b false := by
  simp only [err]
  have := sum_Ioo_nat (m + b) E
  push_cast at this
  simpa using this

theorem sliceP (E : ℕ → ℚ) (hE : GoodE E) (n m b : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) (hbm : b ≤ m)
    (w₁ w₂ : ℤ) (hdet : (m : ℤ) * w₂ - b * w₁ = n) :
    |(({p : ℤ × ℤ | Int.gcd p.1 p.2 = 1 ∧ 0 < p.1 * m + p.2 * w₁ ∧ p.1 * m + p.2 * w₁ < n ∧
        0 < p.1 * b + p.2 * w₂ ∧ p.1 * b + p.2 * w₂ < n}.ncard : ℕ) : ℚ) - n * A m b true|
      ≤ err E m b true := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hbq : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  have hnq : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdetq : (m : ℚ) * w₂ - b * w₁ = n := by exact_mod_cast hdet
  set u : ℚ := n / (m * b) with hu
  have hu0 : 0 ≤ u := by positivity
  let α : ℤ → ℚ := fun k => max (-(k * w₁ : ℚ) / m) (-(k * w₂ : ℚ) / b)
  let β : ℤ → ℚ := fun k => min ((n - k * w₁ : ℚ) / m) ((n - k * w₂ : ℚ) / b)
  let W : ℤ → ℤ := fun k => min (b : ℤ) (m - k) - max 0 (-k)
  have hwidth : ∀ k : ℤ, β k - α k = u * W k := by
    intro k
    set L : ℚ := -(k * w₁ : ℚ) / m
    have e1 : (n - k * w₁ : ℚ) / m = L + b * u := by
      simp only [L, hu]; field_simp; ring
    have e2 : -(k * w₂ : ℚ) / b = L + (-k) * u := by
      simp only [L, hu]; field_simp
      linear_combination (-(k : ℚ)) * hdetq
    have e3 : (n - k * w₂ : ℚ) / b = L + (m - k) * u := by
      simp only [L, hu]; field_simp
      linear_combination (-(k : ℚ)) * hdetq
    show min ((n - k * w₁ : ℚ) / m) ((n - k * w₂ : ℚ) / b) -
      max (-(k * w₁ : ℚ) / m) (-(k * w₂ : ℚ) / b) = u * W k
    rw [e1, e2, e3, minmax_shift, scale_mm _ _ _ _ hu0]
    simp only [W]; push_cast; ring
  have hmem : ∀ j k : ℤ, (0 < j * m + k * w₁ ∧ j * m + k * w₁ < n ∧
      0 < j * b + k * w₂ ∧ j * b + k * w₂ < n) ↔ (α k < j ∧ (j : ℚ) < β k) := by
    intro j k
    simp only [α, β, max_lt_iff, lt_min_iff]
    rw [div_lt_iff₀ hmq, div_lt_iff₀ hbq, lt_div_iff₀ hmq, lt_div_iff₀ hbq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have h1' : (0 : ℚ) < j * m + k * w₁ := by exact_mod_cast h1
      have h2' : (j * m + k * w₁ : ℚ) < n := by exact_mod_cast h2
      have h3' : (0 : ℚ) < j * b + k * w₂ := by exact_mod_cast h3
      have h4' : (j * b + k * w₂ : ℚ) < n := by exact_mod_cast h4
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : (0 : ℚ) < j * m + k * w₁ := by linarith
        exact_mod_cast this
      · have : (j * m + k * w₁ : ℚ) < n := by linarith
        exact_mod_cast this
      · have : (0 : ℚ) < j * b + k * w₂ := by linarith
        exact_mod_cast this
      · have : (j * b + k * w₂ : ℚ) < n := by linarith
        exact_mod_cast this
  have hW : ∀ k ∈ Ioo (-(b : ℤ)) m, 1 ≤ W k := by
    intro k hk; simp only [mem_Ioo] at hk; simp only [W]; omega
  have hcount : ({p : ℤ × ℤ | Int.gcd p.1 p.2 = 1 ∧ 0 < p.1 * m + p.2 * w₁ ∧ p.1 * m + p.2 * w₁ < n ∧
      0 < p.1 * b + p.2 * w₂ ∧ p.1 * b + p.2 * w₂ < n}.ncard) =
      ∑ k ∈ Ioo (-(b : ℤ)) m, cnt k (α k) (β k) := by
    apply ncard_lines
    rintro ⟨j, k⟩
    simp only
    rw [← hmem]
    constructor
    · rintro ⟨hg, h⟩
      refine ⟨?_, h, hg⟩
      have hab := (hmem j k).mp h
      have hpos : 0 < β k - α k := by linarith [hab.1, hab.2]
      rw [hwidth] at hpos
      have : (0 : ℚ) < W k := by
        by_contra hc; push_neg at hc; nlinarith
      have : 0 < W k := by exact_mod_cast this
      simp only [W] at this
      simp only [mem_Ioo]; omega
    · rintro ⟨-, h, hg⟩; exact ⟨hg, h⟩
  have hmain : (n : ℚ) * A m b true = ∑ k ∈ Ioo (-(b : ℤ)) m, (β k - α k) * fq k := by
    simp only [A, if_true]
    rw [blockP m b hbm]
    simp only [hwidth]
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro k _
    simp only [hu, W]; field_simp
  rw [hcount, hmain, Nat.cast_sum, ← Finset.sum_sub_distrib, ← err_split E m b hb (by omega)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  have hab : α k ≤ β k := by
    have := hwidth k
    have h1 : (1 : ℚ) ≤ W k := by exact_mod_cast hW k hk
    nlinarith
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_pos rfl]
    have ha0 : α 0 = 0 := by simp [α]
    rw [ha0]
    have hf : fq 0 = 0 := by simp [fq]
    rw [hf, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    exact_mod_cast cnt_zero_le _
  · rw [if_neg hk0]
    exact good_int E hE k hk0 _ _ hab

theorem sliceN (E : ℕ → ℚ) (hE : GoodE E) (n m b : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) (hbm : b ≤ m)
    (w₁ w₂ : ℤ) (hdet : (m : ℤ) * w₂ + b * w₁ = n) :
    |(({p : ℤ × ℤ | Int.gcd p.1 p.2 = 1 ∧ 0 < p.1 * m + p.2 * w₁ ∧ p.1 * m + p.2 * w₁ < n ∧
        0 < p.1 * (-(b : ℤ)) + p.2 * w₂ ∧ p.1 * (-(b : ℤ)) + p.2 * w₂ < n}.ncard : ℕ) : ℚ) - n * A m b false|
      ≤ err E m b false := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hbq : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  have hnq : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdetq : (m : ℚ) * w₂ + b * w₁ = n := by exact_mod_cast hdet
  set u : ℚ := n / (m * b) with hu
  have hu0 : 0 ≤ u := by positivity
  let α : ℤ → ℚ := fun k => max (-(k * w₁ : ℚ) / m) ((k * w₂ - n : ℚ) / b)
  let β : ℤ → ℚ := fun k => min ((n - k * w₁ : ℚ) / m) ((k * w₂ : ℚ) / b)
  let W : ℤ → ℤ := fun k => min (b : ℤ) k - max 0 (k - m)
  have hwidth : ∀ k : ℤ, β k - α k = u * W k := by
    intro k
    set L : ℚ := -(k * w₁ : ℚ) / m
    have e1 : (n - k * w₁ : ℚ) / m = L + b * u := by
      simp only [L, hu]; field_simp; ring
    have e2 : (k * w₂ - n : ℚ) / b = L + (k - m) * u := by
      simp only [L, hu]; field_simp
      linear_combination (k : ℚ) * hdetq
    have e3 : (k * w₂ : ℚ) / b = L + k * u := by
      simp only [L, hu]; field_simp
      linear_combination (k : ℚ) * hdetq
    show min ((n - k * w₁ : ℚ) / m) ((k * w₂ : ℚ) / b) -
      max (-(k * w₁ : ℚ) / m) ((k * w₂ - n : ℚ) / b) = u * W k
    rw [e1, e2, e3, minmax_shift, scale_mm _ _ _ _ hu0]
    simp only [W]; push_cast; ring
  have hmem : ∀ j k : ℤ, (0 < j * m + k * w₁ ∧ j * m + k * w₁ < n ∧
      0 < j * (-(b : ℤ)) + k * w₂ ∧ j * (-(b : ℤ)) + k * w₂ < n) ↔ (α k < j ∧ (j : ℚ) < β k) := by
    intro j k
    simp only [α, β, max_lt_iff, lt_min_iff]
    rw [div_lt_iff₀ hmq, div_lt_iff₀ hbq, lt_div_iff₀ hmq, lt_div_iff₀ hbq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have h1' : (0 : ℚ) < j * m + k * w₁ := by exact_mod_cast h1
      have h2' : (j * m + k * w₁ : ℚ) < n := by exact_mod_cast h2
      have h3' : (0 : ℚ) < j * (-(b : ℚ)) + k * w₂ := by exact_mod_cast h3
      have h4' : (j * (-(b : ℚ)) + k * w₂ : ℚ) < n := by exact_mod_cast h4
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : (0 : ℚ) < j * m + k * w₁ := by linarith
        exact_mod_cast this
      · have : (j * m + k * w₁ : ℚ) < n := by linarith
        exact_mod_cast this
      · have : (0 : ℚ) < j * (-(b : ℚ)) + k * w₂ := by linarith
        exact_mod_cast this
      · have : (j * (-(b : ℚ)) + k * w₂ : ℚ) < n := by linarith
        exact_mod_cast this
  have hW : ∀ k ∈ Ioo (0 : ℤ) (m + b), 1 ≤ W k := by
    intro k hk; simp only [mem_Ioo] at hk; simp only [W]; omega
  have hcount : ({p : ℤ × ℤ | Int.gcd p.1 p.2 = 1 ∧ 0 < p.1 * m + p.2 * w₁ ∧ p.1 * m + p.2 * w₁ < n ∧
      0 < p.1 * (-(b : ℤ)) + p.2 * w₂ ∧ p.1 * (-(b : ℤ)) + p.2 * w₂ < n}.ncard) =
      ∑ k ∈ Ioo (0 : ℤ) (m + b), cnt k (α k) (β k) := by
    apply ncard_lines
    rintro ⟨j, k⟩
    simp only
    rw [← hmem]
    constructor
    · rintro ⟨hg, h⟩
      refine ⟨?_, h, hg⟩
      have hab := (hmem j k).mp h
      have hpos : 0 < β k - α k := by linarith [hab.1, hab.2]
      rw [hwidth] at hpos
      have : (0 : ℚ) < W k := by
        by_contra hc; push_neg at hc; nlinarith
      have : 0 < W k := by exact_mod_cast this
      simp only [W] at this
      simp only [mem_Ioo]; omega
    · rintro ⟨-, h, hg⟩; exact ⟨hg, h⟩
  have hmain : (n : ℚ) * A m b false = ∑ k ∈ Ioo (0 : ℤ) (m + b), (β k - α k) * fq k := by
    simp only [A, Bool.false_eq_true, if_false]
    rw [blockN m b hbm]
    simp only [hwidth]
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro k _
    simp only [hu, W]; field_simp
  rw [hcount, hmain, Nat.cast_sum, ← Finset.sum_sub_distrib, ← err_splitN E m b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  have hab : α k ≤ β k := by
    have := hwidth k
    have h1 : (1 : ℚ) ≤ W k := by exact_mod_cast hW k hk
    nlinarith
  have hk0 : k ≠ 0 := by simp only [mem_Ioo] at hk; omega
  exact good_int E hE k hk0 _ _ hab

-- from L4.lean and slicing in general position



def LC (n : ℕ) (u₁ u₂ W₁ W₂ : ℤ) : ℕ :=
  {p : ℤ × ℤ | Int.gcd p.1 p.2 = 1 ∧ 0 < p.1 * u₁ + p.2 * W₁ ∧ p.1 * u₁ + p.2 * W₁ < n ∧
    0 < p.1 * u₂ + p.2 * W₂ ∧ p.1 * u₂ + p.2 * W₂ < n}.ncard

lemma ncard_equiv (e : ℤ × ℤ ≃ ℤ × ℤ) (P : ℤ × ℤ → Prop) :
    {p | P (e p)}.ncard = {p | P p}.ncard := by
  have : {p | P (e p)} = e ⁻¹' {p | P p} := rfl
  rw [this, Set.ncard_preimage_of_injective_subset_range e.injective (by simp)]

lemma gcd_unimod (q₁ q₂ w₁ w₂ J K : ℤ) (h : q₁ * w₂ - q₂ * w₁ = 1) :
    Int.gcd (J * q₁ + K * w₁) (J * q₂ + K * w₂) = Int.gcd J K := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · have : J = (J * q₁ + K * w₁) * w₂ - (J * q₂ + K * w₂) * w₁ := by linear_combination (-J) * h
      have hd := dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left (J * q₁ + K * w₁) (J * q₂ + K * w₂)) w₂)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right (J * q₁ + K * w₁) (J * q₂ + K * w₂)) w₁)
      rwa [← this] at hd
    · have : K = q₁ * (J * q₂ + K * w₂) - q₂ * (J * q₁ + K * w₁) := by linear_combination (-K) * h
      have hd := dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right (J * q₁ + K * w₁) (J * q₂ + K * w₂)) q₁)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left (J * q₁ + K * w₁) (J * q₂ + K * w₂)) q₂)
      rwa [← this] at hd
  · apply Int.dvd_gcd
    · exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _) (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
    · exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _) (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

/-- The visible points as lattice points in original coordinates. -/
def Tset (a n : ℕ) : Set (ℤ × ℤ) :=
  {p | Int.gcd p.1 p.2 = 1 ∧ 0 < p.2 ∧ p.2 < n ∧ 0 < (n : ℤ) * p.1 - a * p.2 ∧
    (n : ℤ) * p.1 - a * p.2 < n}

lemma Vrow_T (a n : ℕ) (hn : 2 ≤ n) (hc : Nat.Coprime a n) : Vrow a n = (Tset a n).ncard := by
  have hn0 : 0 < n := by omega
  let f : ℕ → ℤ × ℤ := fun y => ((((a * y + n - 1) / n : ℕ) : ℤ), (y : ℤ))
  have hf : Function.Injective f := by
    intro y y' h; simp only [f, Prod.mk.injEq, Nat.cast_inj] at h; exact h.2
  have hT : Tset a n = (((Finset.Ioo 0 n).filter
      (fun y => Nat.gcd ((a * y + n - 1) / n) y = 1)).image f : Set (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [Tset, Set.mem_setOf_eq, coe_image, coe_filter, mem_Ioo, Set.mem_image,
      Set.mem_setOf_eq, f, Prod.mk.injEq]
    constructor
    · rintro ⟨hg, hy0, hyn, h1, h2⟩
      obtain ⟨y', rfl⟩ := Int.eq_ofNat_of_zero_le hy0.le
      have hx0 : 0 ≤ x := by
        by_contra hx; push_neg at hx
        have : (n : ℤ) * x ≤ 0 := by nlinarith
        have : (0 : ℤ) ≤ a * y' := by positivity
        linarith
      obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le hx0
      have h1' : a * y' < x' * n := by
        have : ((a * y' : ℕ) : ℤ) < ((x' * n : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      have h2' : x' * n < a * y' + n := by
        have : ((x' * n : ℕ) : ℤ) < ((a * y' + n : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      have hdiv : (a * y' + n - 1) / n = x' := by
        apply Nat.div_eq_of_lt_le
        · omega
        · rw [add_mul, one_mul]; omega
      refine ⟨y', ⟨⟨by exact_mod_cast hy0, by exact_mod_cast hyn⟩, ?_⟩, by rw [hdiv], rfl⟩
      rw [hdiv]; rwa [Int.gcd_natCast_natCast] at hg
    · rintro ⟨y', ⟨⟨hy0, hyn⟩, hg⟩, rfl, rfl⟩
      set x' := (a * y' + n - 1) / n with hx'
      have lo : x' * n ≤ a * y' + n - 1 := Nat.div_mul_le_self _ _
      have hi : a * y' + n - 1 < x' * n + n := Nat.lt_div_mul_add hn0
      have hne : x' * n ≠ a * y' := by
        intro h
        have : n ∣ a * y' := ⟨x', by rw [← h, mul_comm]⟩
        have := (Nat.Coprime.dvd_of_dvd_mul_left hc.symm this)
        exact absurd (Nat.le_of_dvd hy0 this) (by omega)
      have h1 : a * y' < x' * n := by omega
      have h2 : x' * n < a * y' + n := by omega
      refine ⟨by rw [Int.gcd_natCast_natCast]; exact hg, by exact_mod_cast hy0, by exact_mod_cast hyn,
        ?_, ?_⟩
      · have : ((a * y' : ℕ) : ℤ) < (x' * n : ℕ) := by exact_mod_cast h1
        push_cast at this; linarith
      · have : ((x' * n : ℕ) : ℤ) < (a * y' + n : ℕ) := by exact_mod_cast h2
        push_cast at this; linarith
  rw [hT, Set.ncard_coe_finset, card_image_of_injective _ hf]; rfl

lemma T_LC (a n : ℕ) (q₁ q₂ w₁ w₂ : ℤ) (h : q₁ * w₂ - q₂ * w₁ = 1) :
    (Tset a n).ncard = LC n q₂ (n * q₁ - a * q₂) w₂ (n * w₁ - a * w₂) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 * q₁ + p.2 * w₁, p.1 * q₂ + p.2 * w₂)
      invFun := fun x => (x.1 * w₂ - x.2 * w₁, q₁ * x.2 - q₂ * x.1)
      left_inv := by
        rintro ⟨J, K⟩; simp only [Prod.mk.injEq]
        constructor
        · linear_combination J * h
        · linear_combination K * h
      right_inv := by
        rintro ⟨x, y⟩; simp only [Prod.mk.injEq]
        constructor
        · linear_combination x * h
        · linear_combination y * h }
  unfold LC
  have := ncard_equiv e (fun p => p ∈ Tset a n)
  rw [show Tset a n = {p | p ∈ Tset a n} from rfl, ← this]
  congr 1; ext ⟨J, K⟩
  simp only [Tset, Set.mem_setOf_eq, e, Equiv.coe_fn_mk]
  rw [gcd_unimod q₁ q₂ w₁ w₂ J K h]
  have e1 : J * q₂ + K * w₂ = J * q₂ + K * w₂ := rfl
  have e2 : (n : ℤ) * (J * q₁ + K * w₁) - a * (J * q₂ + K * w₂) =
      J * (n * q₁ - a * q₂) + K * (n * w₁ - a * w₂) := by ring
  rw [e2]

lemma LC_swap (n : ℕ) (u₁ u₂ W₁ W₂ : ℤ) : LC n u₂ u₁ W₂ W₁ = LC n u₁ u₂ W₁ W₂ := by
  unfold LC; congr 1; ext p; simp only [Set.mem_setOf_eq]; tauto

lemma LC_negJ (n : ℕ) (u₁ u₂ W₁ W₂ : ℤ) : LC n (-u₁) (-u₂) W₁ W₂ = LC n u₁ u₂ W₁ W₂ := by
  unfold LC
  have := ncard_equiv (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ))
    (fun p : ℤ × ℤ => Int.gcd p.1 p.2 = 1 ∧ 0 < p.1 * u₁ + p.2 * W₁ ∧ p.1 * u₁ + p.2 * W₁ < n ∧
      0 < p.1 * u₂ + p.2 * W₂ ∧ p.1 * u₂ + p.2 * W₂ < n)
  rw [← this]; congr 1; ext ⟨J, K⟩
  simp only [Set.mem_setOf_eq, Equiv.prodCongr_apply, Equiv.neg_apply, Equiv.refl_apply,
    Prod.map, Int.neg_gcd, neg_mul, mul_neg]

lemma LC_negK (n : ℕ) (u₁ u₂ W₁ W₂ : ℤ) : LC n u₁ u₂ (-W₁) (-W₂) = LC n u₁ u₂ W₁ W₂ := by
  unfold LC
  have := ncard_equiv (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ))
    (fun p : ℤ × ℤ => Int.gcd p.1 p.2 = 1 ∧ 0 < p.1 * u₁ + p.2 * W₁ ∧ p.1 * u₁ + p.2 * W₁ < n ∧
      0 < p.1 * u₂ + p.2 * W₂ ∧ p.1 * u₂ + p.2 * W₂ < n)
  rw [← this]; congr 1; ext ⟨J, K⟩
  simp only [Set.mem_setOf_eq, Equiv.prodCongr_apply, Equiv.neg_apply, Equiv.refl_apply,
    Prod.map, Int.gcd_neg, neg_mul, mul_neg]

lemma slice_base (E : ℕ → ℚ) (hE : GoodE E) (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (u₂ W₁ W₂ : ℤ)
    (h2 : u₂ ≠ 0) (hle : u₂.natAbs ≤ m) (hdet : (m : ℤ) * W₂ - u₂ * W₁ = n) :
    |(LC n m u₂ W₁ W₂ : ℚ) - n * A m u₂.natAbs (decide (0 < (m : ℤ) * u₂))|
      ≤ err E m u₂.natAbs (decide (0 < (m : ℤ) * u₂)) := by
  rcases lt_or_gt_of_ne h2 with hneg | hpos
  · obtain ⟨b, hb⟩ : ∃ b : ℕ, u₂ = -(b : ℤ) := ⟨u₂.natAbs, by omega⟩
    subst hb
    have hb1 : 1 ≤ b := by omega
    have hbm : b ≤ m := by simpa using hle
    have hd : decide (0 < (m : ℤ) * -(b : ℤ)) = false := by
      simp only [decide_eq_false_iff_not, not_lt]
      have : (0 : ℤ) ≤ m * b := by positivity
      linarith [mul_neg (m : ℤ) b]
    rw [hd, Int.natAbs_neg, Int.natAbs_natCast]
    exact sliceN E hE n m b hn hb1 hbm W₁ W₂ (by linarith)
  · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
    have hb1 : 1 ≤ b := by omega
    have hbm : b ≤ m := by simpa using hle
    have hd : decide (0 < (m : ℤ) * (b : ℤ)) = true := by
      simp only [decide_eq_true_eq]; exact mul_pos (by omega) (by omega)
    rw [hd, Int.natAbs_natCast]
    exact sliceP E hE n m b hn hb1 hbm W₁ W₂ hdet

lemma slice_s2 (E : ℕ → ℚ) (hE : GoodE E) (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (u₂ W₁ W₂ : ℤ)
    (h2 : u₂ ≠ 0) (hle : u₂.natAbs ≤ m)
    (hdet : (m : ℤ) * W₂ - u₂ * W₁ = n ∨ (m : ℤ) * W₂ - u₂ * W₁ = -n) :
    |(LC n m u₂ W₁ W₂ : ℚ) - n * A m u₂.natAbs (decide (0 < (m : ℤ) * u₂))|
      ≤ err E m u₂.natAbs (decide (0 < (m : ℤ) * u₂)) := by
  rcases hdet with h | h
  · exact slice_base E hE n hn m u₂ W₁ W₂ h2 hle h
  · rw [← LC_negK]
    exact slice_base E hE n hn m u₂ (-W₁) (-W₂) h2 hle (by linarith [mul_neg (m : ℤ) W₂, mul_neg u₂ W₁])

lemma slice_s3 (E : ℕ → ℚ) (hE : GoodE E) (n : ℕ) (hn : 1 ≤ n) (u₁ u₂ W₁ W₂ : ℤ)
    (h1 : u₁ ≠ 0) (h2 : u₂ ≠ 0) (hle : u₂.natAbs ≤ u₁.natAbs)
    (hdet : u₁ * W₂ - u₂ * W₁ = n ∨ u₁ * W₂ - u₂ * W₁ = -n) :
    |(LC n u₁ u₂ W₁ W₂ : ℚ) - n * A u₁.natAbs u₂.natAbs (decide (0 < u₁ * u₂))|
      ≤ err E u₁.natAbs u₂.natAbs (decide (0 < u₁ * u₂)) := by
  rcases lt_or_gt_of_ne h1 with hneg | hpos
  · rw [← LC_negJ n u₁ u₂ W₁ W₂]
    have e1 : (-u₁) = ((-u₁).natAbs : ℤ) := by omega
    have key := slice_s2 E hE n hn (-u₁).natAbs (-u₂) W₁ W₂ (by omega) (by omega)
      (by rw [← e1]; rcases hdet with h | h
          · right; linarith [neg_mul u₁ W₂, neg_mul u₂ W₁]
          · left; linarith [neg_mul u₁ W₂, neg_mul u₂ W₁])
    rw [← e1, Int.natAbs_neg, Int.natAbs_neg, neg_mul_neg] at key
    exact key
  · have e1 : u₁ = (u₁.natAbs : ℤ) := by omega
    have key := slice_s2 E hE n hn u₁.natAbs u₂ W₁ W₂ h2 hle (by rw [← e1]; exact hdet)
    rw [← e1] at key
    exact key

theorem slice_gen (E : ℕ → ℚ) (hE : GoodE E) (n : ℕ) (hn : 1 ≤ n) (u₁ u₂ W₁ W₂ : ℤ)
    (h1 : u₁ ≠ 0) (h2 : u₂ ≠ 0) (hdet : u₁ * W₂ - u₂ * W₁ = n ∨ u₁ * W₂ - u₂ * W₁ = -n) :
    |(LC n u₁ u₂ W₁ W₂ : ℚ) - n * A (max u₁.natAbs u₂.natAbs) (min u₁.natAbs u₂.natAbs)
        (decide (0 < u₁ * u₂))|
      ≤ err E (max u₁.natAbs u₂.natAbs) (min u₁.natAbs u₂.natAbs) (decide (0 < u₁ * u₂)) := by
  rcases le_total u₂.natAbs u₁.natAbs with hle | hle
  · rw [max_eq_left hle, min_eq_right hle]
    exact slice_s3 E hE n hn u₁ u₂ W₁ W₂ h1 h2 hle hdet
  · rw [max_eq_right hle, min_eq_left hle, ← LC_swap n u₁ u₂ W₁ W₂, mul_comm u₁ u₂]
    exact slice_s3 E hE n hn u₂ u₁ W₂ W₁ h2 h1 hle (by
      rcases hdet with h | h
      · right; linarith
      · left; linarith)

-- Assembly
def TailProp : Prop :=
  ∀ m b : ℕ, 300 ≤ m → 1 ≤ b → b ≤ m → ∀ pos : Bool, ∀ n : ℕ, m * m ≤ n →
    (n : ℚ) < 2 * (n * A m b pos - err (fun k => ((Nat.divisors k).card : ℚ)) m b pos) ∧
    4 * (n * A m b pos + err (fun k => ((Nat.divisors k).card : ℚ)) m b pos) < 3 * n

def TightProp : Prop :=
  ∀ a n : ℕ, 2 ≤ a → a + 2 ≤ n → Nat.Coprime a n →
    ∀ y : ℕ, 1 ≤ y → ∀ r : ℤ, r ≠ 0 → (n : ℤ) ∣ r + a * y →
    max y r.natAbs * max y r.natAbs ≤ n →
    tight (max y r.natAbs) (min y r.natAbs) (decide (0 < r)) →
    n < 2 * Vrow a n ∧ 4 * Vrow a n < 3 * n

def ShortProp : Prop :=
  ∀ a n : ℕ, 2 ≤ a → a + 2 ≤ n → Nat.Coprime a n →
    ∃ q₁ q₂ : ℤ, Int.gcd q₁ q₂ = 1 ∧ 1 ≤ q₂ ∧ (n : ℤ) * q₁ - a * q₂ ≠ 0 ∧
      max q₂.natAbs ((n : ℤ) * q₁ - a * q₂).natAbs * max q₂.natAbs ((n : ℤ) * q₁ - a * q₂).natAbs ≤ n ∧
      2 ≤ max q₂.natAbs ((n : ℤ) * q₁ - a * q₂).natAbs

lemma goodTau : GoodE (fun k => ((Nat.divisors k).card : ℚ)) := by
  intro k hk α β h; exact cnt_bound k hk α β h

lemma goodMix (etab : ℕ → ℚ) (hE : ∀ k, 1 ≤ k → k ≤ 128 → blockOK k (etab k)) :
    GoodE (Emix etab 128) := by
  intro k hk α β h
  unfold Emix
  split_ifs with hk'
  · exact good_of_block k hk _ (hE k hk hk') α β h
  · exact cnt_bound k hk α β h

set_option maxRecDepth 20000 in
lemma thrList_all : thrList.all (fun t => Nat.ble t.2.2.2 1025) = true := by rfl

lemma thrList_le : ∀ t ∈ thrList, t.2.2.2 ≤ 1025 := by
  intro t ht
  have := List.all_eq_true.mp thrList_all t ht
  exact Nat.le_of_ble_eq_true this

lemma thr_le (m b : ℕ) (pos : Bool) : thr m b pos ≤ 1025 := by
  unfold thr
  cases h : thrList.find? (fun t => t.1 = m ∧ t.2.1 = b ∧ t.2.2.1 = pos) with
  | none => simp
  | some t => simpa using thrList_le t (List.mem_of_find?_eq_some h)

lemma from_bounds (V n : ℕ) (M e : ℚ) (hV : |(V : ℚ) - M| ≤ e)
    (h : (n : ℚ) < 2 * (M - e) ∧ 4 * (M + e) < 3 * n) : n < 2 * V ∧ 4 * V < 3 * n := by
  obtain ⟨h1, h2⟩ := abs_le.mp hV
  constructor
  · have : (n : ℚ) < 2 * V := by linarith [h.1]
    exact_mod_cast this
  · have : (4 * V : ℚ) < 3 * n := by linarith [h.2]
    exact_mod_cast this

theorem assemble_props (etab : ℕ → ℚ) (hE : ∀ k, 1 ≤ k → k ≤ 128 → blockOK k (etab k))
    (hC : CertProp etab) (hD : DirectProp) (hT : TailProp) (hTi : TightProp) (hS : ShortProp) :
    ∀ a n : ℕ, 2 ≤ a → a + 2 ≤ n → Nat.Coprime a n → n < 2 * Vrow a n ∧ 4 * Vrow a n < 3 * n := by
  intro a n ha han hc
  obtain ⟨q₁, q₂, hg, hq2, hr0, hsq, hm2⟩ := hS a n ha han hc
  set r : ℤ := (n : ℤ) * q₁ - a * q₂ with hr
  obtain ⟨y, hy⟩ : ∃ y : ℕ, q₂ = (y : ℤ) := ⟨q₂.natAbs, by omega⟩
  subst hy
  have hy1 : 1 ≤ y := by omega
  simp only [Int.natAbs_natCast] at hsq hm2
  -- Bezout
  have hb := Int.gcd_eq_gcd_ab q₁ (y : ℤ)
  rw [hg] at hb
  set w₂ := Int.gcdA q₁ (y : ℤ)
  set w₁ := -Int.gcdB q₁ (y : ℤ)
  have hdet1 : q₁ * w₂ - (y : ℤ) * w₁ = 1 := by simp only [w₁, w₂]; push_cast at hb; linarith
  have hV : Vrow a n = LC n y r w₂ (n * w₁ - a * w₂) := by
    rw [Vrow_T a n (by omega) hc, T_LC a n q₁ y w₁ w₂ hdet1]
  have hdetU : (y : ℤ) * (n * w₁ - a * w₂) - r * w₂ = -n := by
    simp only [hr]; linear_combination (-(n : ℤ)) * hdet1
  have hpos : decide (0 < (y : ℤ) * r) = decide (0 < r) := by
    have : (0 : ℤ) < y := by omega
    simp only [decide_eq_decide]; exact ⟨fun h => pos_of_mul_pos_right h this.le, fun h => mul_pos this h⟩
  have hdvd : (n : ℤ) ∣ r + a * y := ⟨q₁, by simp only [hr]; ring⟩
  set m := max y r.natAbs with hm
  set b := min y r.natAbs with hbdef
  have hb1 : 1 ≤ b := by simp only [hbdef]; omega
  have hbm : b ≤ m := by simp only [hbdef, hm]; omega
  have hn1 : 1 ≤ n := by omega
  have hgen : ∀ E, GoodE E → |(Vrow a n : ℚ) - n * A m b (decide (0 < r))| ≤ err E m b (decide (0 < r)) := by
    intro E hEE
    have := slice_gen E hEE n hn1 y r w₂ (n * w₁ - a * w₂) (by omega) hr0 (Or.inr hdetU)
    rw [Int.natAbs_natCast, hpos] at this
    rw [hV]; exact this
  by_cases ht : tight m b (decide (0 < r))
  · exact hTi a n ha han hc y hy1 r hr0 hdvd hsq ht
  by_cases h300 : 300 ≤ m
  · exact from_bounds _ n _ _ (hgen _ goodTau) (hT m b h300 hb1 hbm _ n hsq)
  push_neg at h300
  by_cases hth : thr m b (decide (0 < r)) ≤ n
  · exact from_bounds _ n _ _ (hgen _ (goodMix etab hE))
      (hC m b hm2 h300 hb1 hbm _ ht n hsq hth)
  · push_neg at hth
    have := thr_le m b (decide (0 < r))
    exact hD n (by omega) a ha han hc y hy1 r hr0 hdvd hsq hth

end

end OMA.P1909


-- lane 3: Tight

/-! Exact values of `Vrow` on the tight shapes of arXiv 1909.01306 (lane 3 part of the core). -/

namespace OMA.P1909

open Finset

/-- Row indicator of `Vrow`. -/
def rowT (a n y : ℕ) : ℕ := if 0 < y ∧ Nat.gcd ((a * y + n - 1) / n) y = 1 then 1 else 0

lemma vrow_T (a n : ℕ) : Vrow a n = ∑ y ∈ range n, rowT a n y := by
  unfold Vrow rowT
  rw [← card_filter]
  congr 1; ext y; simp only [mem_filter, mem_Ioo, mem_range]; tauto

lemma rowT_of {a n y x : ℕ} (hq : (a * y + n - 1) / n = x) :
    rowT a n y = if 0 < y ∧ Nat.gcd x y = 1 then 1 else 0 := by
  unfold rowT; rw [hq]

lemma sum_pairs_T (f : ℕ → ℕ) (N : ℕ) :
    ∑ y ∈ range (2 * N), f y = ∑ s ∈ range N, (f (2 * s) + f (2 * s + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

lemma sum_triples_T (f : ℕ → ℕ) (N : ℕ) :
    ∑ y ∈ range (3 * N), f y = ∑ s ∈ range N, (f (3 * s) + f (3 * s + 1) + f (3 * s + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      ih, sum_range_succ]
    ring

lemma cntOdd_T (c N : ℕ) :
    ∑ i ∈ range N, (if (c + i) % 2 = 1 then 1 else 0) = (c + N) / 2 - c / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; split_ifs <;> omega

lemma cntOne_T (N : ℕ) : ∑ y ∈ range N, (if y = 1 then 1 else 0) = if 2 ≤ N then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; split_ifs <;> omega

lemma cntEvenPos_T (N : ℕ) :
    ∑ s ∈ range N, (if 0 < s ∧ s % 2 = 0 then 1 else 0) = (N + 1) / 2 - 1 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; split_ifs <;> omega

lemma cntEven_T (N : ℕ) : ∑ s ∈ range N, (if s % 2 = 0 then 1 else 0) = (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; split_ifs <;> omega

/-! ### gcd facts -/

lemma gS_T (s : ℕ) : Nat.gcd s (s + 1) = 1 := by
  rw [show s + 1 = 1 + s by ring, Nat.gcd_add_self_right]; simp

lemma g1_T (s : ℕ) : Nat.gcd (s + 1) (2 * s + 1) = 1 := by
  rw [show 2 * s + 1 = s + (s + 1) by ring, Nat.gcd_add_self_right, Nat.gcd_comm, gS_T]

lemma g2_T (s : ℕ) : Nat.gcd s (2 * s + 1) = 1 := by
  rw [show 2 * s + 1 = 1 + 2 * s by ring, Nat.gcd_add_mul_right_right]; simp

lemma g3_T (s : ℕ) : Nat.gcd (s + 1) (2 * s) = 1 ↔ s % 2 = 0 := by
  show Nat.Coprime _ _ ↔ _
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.Coprime, Nat.gcd_comm, gS_T, Nat.odd_iff]
  omega

lemma g4_T (s : ℕ) : Nat.gcd (s + 1) (3 * s + 1) = 1 ↔ s % 2 = 0 := by
  rw [show 3 * s + 1 = 2 * s + (s + 1) by ring, Nat.gcd_add_self_right, g3_T]

lemma g5_T (s : ℕ) : Nat.gcd (s + 1) (3 * s + 2) = 1 := by
  rw [show 3 * s + 2 = 2 * s + 1 + (s + 1) by ring, Nat.gcd_add_self_right, g1_T]

lemma g6_T (s : ℕ) : Nat.gcd (2 * s) (3 * s) = s := by
  rw [Nat.gcd_mul_right]; norm_num

lemma g7_T (s : ℕ) : Nat.gcd (2 * s + 1) (3 * s + 1) = 1 := by
  rw [show 3 * s + 1 = s + (2 * s + 1) by ring, Nat.gcd_add_self_right, Nat.gcd_comm, g2_T]

lemma g8_T (s : ℕ) : Nat.gcd (2 * s + 2) (3 * s + 2) = 1 ↔ s % 2 = 1 := by
  rw [show 3 * s + 2 = s + (2 * s + 2) by ring, Nat.gcd_add_self_right, Nat.gcd_comm,
    show 2 * s + 2 = 2 + 2 * s by ring, Nat.gcd_add_mul_right_right]
  show Nat.Coprime _ _ ↔ _
  rw [Nat.coprime_two_right, Nat.odd_iff]

lemma g10_T (z : ℕ) : Nat.gcd z (z + 2) = 1 ↔ z % 2 = 1 := by
  rw [show z + 2 = 2 + z by ring, Nat.gcd_add_self_right]
  show Nat.Coprime _ _ ↔ _
  rw [Nat.coprime_two_right, Nat.odd_iff]

lemma g11_T (y : ℕ) : Nat.gcd 2 y = 1 ↔ y % 2 = 1 := by
  show Nat.Coprime _ _ ↔ _
  rw [Nat.coprime_two_left, Nat.odd_iff]

/-! ### The families -/

/-- `n = 2a + 1`. -/
theorem vA_T (a : ℕ) (ha : 2 ≤ a) : Vrow a (2 * a + 1) = a + 1 := by
  rw [vrow_T, sum_range_succ, sum_pairs_T]
  have e : ∀ s ∈ range a, rowT a (2 * a + 1) (2 * s) + rowT a (2 * a + 1) (2 * s + 1) =
      (if s = 1 then 1 else 0) + 1 := by
    intro s hs; rw [mem_range] at hs
    rw [rowT_of (x := s) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega),
      rowT_of (x := s + 1) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [Nat.gcd_mul_left_right, g1_T, and_true]
    split_ifs <;> omega
  rw [sum_congr rfl e, rowT_of (x := a) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega), sum_add_distrib, cntOne_T]
  simp only [Nat.gcd_mul_left_right, and_true]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  split_ifs <;> omega

/-- `a = t + 1`, `n = 2t + 1`. -/
theorem vB_T (t : ℕ) (ht : 2 ≤ t) : Vrow (t + 1) (2 * t + 1) = t + t / 2 := by
  rw [vrow_T, sum_range_succ, sum_pairs_T]
  have h2 : ∀ s, 0 < s → s ≤ t → rowT (t + 1) (2 * t + 1) (2 * s) = if s % 2 = 0 then 1 else 0 := by
    intro s hs1 hs2
    rw [rowT_of (x := s + 1) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [g3_T, and_true]
    split_ifs <;> omega
  have e : ∀ s ∈ range t, rowT (t + 1) (2 * t + 1) (2 * s) + rowT (t + 1) (2 * t + 1) (2 * s + 1) =
      (if 0 < s ∧ s % 2 = 0 then 1 else 0) + 1 := by
    intro s hs; rw [mem_range] at hs
    rw [rowT_of (x := s + 1) (y := 2 * s + 1) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [g1_T, and_true]
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; simp [rowT]
    · rw [h2 s h0 hs.le]; split_ifs <;> omega
  rw [sum_congr rfl e, h2 t (by omega) le_rfl, sum_add_distrib, cntEvenPos_T]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  split_ifs <;> omega

/-- `a = 2u + 1`, `n = 4u + 4`. -/
theorem vC_T (u : ℕ) (hu : 1 ≤ u) : Vrow (2 * u + 1) (4 * u + 4) = 2 * u + 3 := by
  rw [vrow_T, show 4 * u + 4 = 2 * (2 * u + 2) by ring, sum_pairs_T]
  have e : ∀ s ∈ range (2 * u + 2), rowT (2 * u + 1) (2 * (2 * u + 2)) (2 * s) +
      rowT (2 * u + 1) (2 * (2 * u + 2)) (2 * s + 1) = (if s = 1 then 1 else 0) + 1 := by
    intro s hs; rw [mem_range] at hs
    rw [rowT_of (x := s) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [Nat.gcd_mul_left_right, and_true]
    by_cases hsu : s ≤ u
    · rw [rowT_of (x := s + 1) (y := 2 * s + 1) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
      simp only [g1_T, and_true]
      split_ifs <;> omega
    · rw [rowT_of (x := s) (y := 2 * s + 1) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
      simp only [g2_T, and_true]
      split_ifs <;> omega
  rw [sum_congr rfl e, sum_add_distrib, cntOne_T]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  split_ifs <;> omega

/-- `a = t`, `n = 3t + 1`. -/
theorem vD_T (t : ℕ) (ht : 2 ≤ t) : Vrow t (3 * t + 1) = 1 + t + (t + 1) / 2 := by
  rw [vrow_T, sum_range_succ, sum_triples_T]
  have e : ∀ s ∈ range t, rowT t (3 * t + 1) (3 * s) + rowT t (3 * t + 1) (3 * s + 1) +
      rowT t (3 * t + 1) (3 * s + 2) = (if s = 1 then 1 else 0) + (if s % 2 = 0 then 1 else 0) + 1 := by
    intro s hs; rw [mem_range] at hs
    rw [rowT_of (x := s) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega),
      rowT_of (x := s + 1) (y := 3 * s + 1) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega),
      rowT_of (x := s + 1) (y := 3 * s + 2) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [Nat.gcd_mul_left_right, g4_T, g5_T, and_true]
    split_ifs <;> omega
  rw [sum_congr rfl e, rowT_of (x := t) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega), sum_add_distrib, sum_add_distrib, cntOne_T, cntEven_T]
  simp only [Nat.gcd_mul_left_right, and_true]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  split_ifs <;> omega

/-- `a = 2t + 1`, `n = 3t + 2`. -/
theorem vE_T (t : ℕ) (ht : 1 ≤ t) : Vrow (2 * t + 1) (3 * t + 2) = t + 2 + t / 2 := by
  rw [vrow_T, show 3 * t + 2 = 3 * t + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_triples_T]
  have e : ∀ s ∈ range t, rowT (2 * t + 1) (3 * t + 1 + 1) (3 * s) +
      rowT (2 * t + 1) (3 * t + 1 + 1) (3 * s + 1) + rowT (2 * t + 1) (3 * t + 1 + 1) (3 * s + 2) =
      (if s = 1 then 1 else 0) + 1 + (if s % 2 = 1 then 1 else 0) := by
    intro s hs; rw [mem_range] at hs
    rw [rowT_of (x := 2 * s) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega),
      rowT_of (x := 2 * s + 1) (y := 3 * s + 1) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega),
      rowT_of (x := 2 * s + 2) (y := 3 * s + 2) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [g6_T, g7_T, g8_T, and_true]
    split_ifs <;> omega
  rw [sum_congr rfl e, rowT_of (x := 2 * t) (y := 3 * t) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega), rowT_of (x := 2 * t + 1) (y := 3 * t + 1) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega), sum_add_distrib, sum_add_distrib, cntOne_T]
  simp only [g6_T, g7_T, and_true]
  have hodd := cntOdd_T 0 t
  simp only [zero_add] at hodd
  rw [hodd]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  split_ifs <;> omega

lemma cntPos_T (N : ℕ) : ∑ y ∈ range N, (if 0 < y then 1 else 0) = N - 1 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; split_ifs <;> omega

/-- `a = 2`, `n = 2t + 1`. -/
theorem vF_T (t : ℕ) (ht : 2 ≤ t) : Vrow 2 (2 * t + 1) = t + t / 2 := by
  rw [vrow_T, show 2 * t + 1 = t + 1 + t by ring, sum_range_add]
  have e1 : ∀ y ∈ range (t + 1), rowT 2 (t + 1 + t) y = if 0 < y then 1 else 0 := by
    intro y hy; rw [mem_range] at hy
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0; simp [rowT]
    · rw [rowT_of (x := 1) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
      simp only [Nat.gcd_one_left, and_true]
  have e2 : ∀ i ∈ range t, rowT 2 (t + 1 + t) (t + 1 + i) = if (t + 1 + i) % 2 = 1 then 1 else 0 := by
    intro i hi; rw [mem_range] at hi
    rw [rowT_of (x := 2) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [g11_T, and_true]
    split_ifs <;> omega
  rw [sum_congr rfl e1, sum_congr rfl e2, cntPos_T, cntOdd_T]
  omega

/-- `a = 2u + 1`, `n = 2u + 3`. -/
theorem vG_T (u : ℕ) (hu : 1 ≤ u) : Vrow (2 * u + 1) (2 * u + 3) = u + 2 := by
  rw [vrow_T, show 2 * u + 3 = u + 2 + (u + 1) by ring, sum_range_add]
  have e1 : ∀ y ∈ range (u + 2), rowT (2 * u + 1) (u + 2 + (u + 1)) y = if y = 1 then 1 else 0 := by
    intro y hy; rw [mem_range] at hy
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0; simp [rowT]
    · rw [rowT_of (x := y) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
      simp only [Nat.gcd_self]
      split_ifs <;> omega
  have e2 : ∀ i ∈ range (u + 1), rowT (2 * u + 1) (u + 2 + (u + 1)) (u + 2 + i) = 1 := by
    intro i hi; rw [mem_range] at hi
    rw [show u + 2 + i = u + 1 + i + 1 by ring,
      rowT_of (x := u + 1 + i) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [gS_T, and_true]
    split_ifs <;> omega
  rw [sum_congr rfl e1, sum_congr rfl e2, cntOne_T]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  split_ifs <;> omega

/-- `a = 3v + 1`, `n = 3v + 4`. -/
theorem vH1_T (v : ℕ) (hv : 1 ≤ v) : Vrow (3 * v + 1) (3 * v + 4) = 1 + (v + 1) + (v + 2) / 2 := by
  rw [vrow_T, show 3 * v + 4 = v + 2 + (v + 1) + (v + 1) by ring, sum_range_add, sum_range_add]
  have e1 : ∀ y ∈ range (v + 2), rowT (3 * v + 1) (v + 2 + (v + 1) + (v + 1)) y =
      if y = 1 then 1 else 0 := by
    intro y hy; rw [mem_range] at hy
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0; simp [rowT]
    · rw [rowT_of (x := y) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
      simp only [Nat.gcd_self]
      split_ifs <;> omega
  have e2 : ∀ i ∈ range (v + 1), rowT (3 * v + 1) (v + 2 + (v + 1) + (v + 1)) (v + 2 + i) = 1 := by
    intro i hi; rw [mem_range] at hi
    rw [show v + 2 + i = v + 1 + i + 1 by ring,
      rowT_of (x := v + 1 + i) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [gS_T, and_true]
    split_ifs <;> omega
  have e3 : ∀ i ∈ range (v + 1), rowT (3 * v + 1) (v + 2 + (v + 1) + (v + 1)) (v + 2 + (v + 1) + i) =
      if (v + 2 + (v + 1) + i) % 2 = 1 then 1 else 0 := by
    intro i hi; rw [mem_range] at hi
    rw [show v + 2 + (v + 1) + i = 2 * v + 1 + i + 2 by ring,
      rowT_of (x := 2 * v + 1 + i) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [g10_T]
    split_ifs <;> omega
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, cntOne_T, cntOdd_T]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  split_ifs <;> omega

/-- `a = 3v + 2`, `n = 3v + 5`. -/
theorem vH2_T (v : ℕ) : Vrow (3 * v + 2) (3 * v + 5) = v + 3 + (v + 1) / 2 := by
  rw [vrow_T, show 3 * v + 5 = v + 2 + (v + 2) + (v + 1) by ring, sum_range_add, sum_range_add]
  have e1 : ∀ y ∈ range (v + 2), rowT (3 * v + 2) (v + 2 + (v + 2) + (v + 1)) y =
      if y = 1 then 1 else 0 := by
    intro y hy; rw [mem_range] at hy
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0; simp [rowT]
    · rw [rowT_of (x := y) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
      simp only [Nat.gcd_self]
      split_ifs <;> omega
  have e2 : ∀ i ∈ range (v + 2), rowT (3 * v + 2) (v + 2 + (v + 2) + (v + 1)) (v + 2 + i) = 1 := by
    intro i hi; rw [mem_range] at hi
    rw [show v + 2 + i = v + 1 + i + 1 by ring,
      rowT_of (x := v + 1 + i) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [gS_T, and_true]
    split_ifs <;> omega
  have e3 : ∀ i ∈ range (v + 1), rowT (3 * v + 2) (v + 2 + (v + 2) + (v + 1)) (v + 2 + (v + 2) + i) =
      if (v + 2 + (v + 2) + i) % 2 = 1 then 1 else 0 := by
    intro i hi; rw [mem_range] at hi
    rw [show v + 2 + (v + 2) + i = 2 * v + 2 + i + 2 by ring,
      rowT_of (x := 2 * v + 2 + i) (by apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega)]
    simp only [g10_T]
    split_ifs <;> omega
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, cntOne_T, cntOdd_T]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  split_ifs <;> omega

/-- Both bounds of the conjecture on every tight shape and its swaps. -/
theorem tight_T (a n : ℕ) (ha : 2 ≤ a) (hn : a + 2 ≤ n) (hc : Nat.Coprime a n)
    (h : 2 * a + 1 = n ∨ 2 * a = n + 1 ∨ 2 * a + 2 = n ∨ 3 * a + 1 = n ∨ 3 * a + 1 = 2 * n ∨
      a = 2 ∨ a + 2 = n ∨ a + 3 = n) :
    n < 2 * Vrow a n ∧ 4 * Vrow a n < 3 * n := by
  have nd : ∀ p, 2 ≤ p → p ∣ a → p ∣ n → False := fun p hp h1 h2 => by
    have h3 := Nat.dvd_gcd h1 h2; rw [hc.gcd_eq_one] at h3; have := Nat.le_of_dvd one_pos h3; omega
  rcases h with h | h | h | h | h | h | h | h
  · subst h; rw [vA_T a ha]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
    obtain rfl : n = 2 * t + 1 := by omega
    rw [vB_T t (by omega)]; omega
  · have h2 : a % 2 = 1 := by
      by_contra h3; exact nd 2 le_rfl (by omega) (by omega)
    obtain ⟨u, rfl⟩ : ∃ u, a = 2 * u + 1 := ⟨a / 2, by omega⟩
    obtain rfl : n = 4 * u + 4 := by omega
    rw [vC_T u (by omega)]; omega
  · subst h; rw [vD_T a ha]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, a = 2 * t + 1 := ⟨a / 2, by omega⟩
    obtain rfl : n = 3 * t + 2 := by omega
    rw [vE_T t (by omega)]; omega
  · subst h
    have h2 : n % 2 = 1 := by
      by_contra h3; exact nd 2 le_rfl (by norm_num) (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
    rw [vF_T t (by omega)]; omega
  · have h2 : n % 2 = 1 := by
      by_contra h3; exact nd 2 le_rfl (by omega) (by omega)
    obtain ⟨u, rfl⟩ : ∃ u, a = 2 * u + 1 := ⟨a / 2, by omega⟩
    obtain rfl : n = 2 * u + 3 := by omega
    rw [vG_T u (by omega)]; omega
  · have h3 : n % 3 ≠ 0 := by
      intro h4; exact nd 3 (by norm_num) (by omega) (by omega)
    rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with h4 | h4
    · obtain ⟨v, rfl⟩ : ∃ v, a = 3 * v + 1 := ⟨a / 3, by omega⟩
      obtain rfl : n = 3 * v + 4 := by omega
      rw [vH1_T v (by omega)]; omega
    · obtain ⟨v, rfl⟩ : ∃ v, a = 3 * v + 2 := ⟨a / 3, by omega⟩
      obtain rfl : n = 3 * v + 5 := by omega
      rw [vH2_T v]; omega

end OMA.P1909

-- lane 3: Tight2

/-! The tight shapes in the form the core uses. -/

namespace OMA.P1909

lemma k_one_T {n x k : ℤ} (hn : 0 < n) (h : x = n * k) (h1 : 0 < x) (h2 : x < 2 * n) : k = 1 := by
  have : 0 < k := by
    by_contra hk; push Not at hk; nlinarith
  have : k < 2 := by
    by_contra hk; push Not at hk; nlinarith
  omega

lemma k_12_T {n x k : ℤ} (hn : 0 < n) (h : x = n * k) (h1 : 0 < x) (h2 : x < 3 * n) :
    k = 1 ∨ k = 2 := by
  have : 0 < k := by
    by_contra hk; push Not at hk; nlinarith
  have : k < 3 := by
    by_contra hk; push Not at hk; nlinarith
  omega

/-- The tight shapes, from a lattice vector `(y, r)`. -/
theorem tightV : ∀ a n : ℕ, 2 ≤ a → a + 2 ≤ n → Nat.Coprime a n →
    ∀ y : ℕ, 1 ≤ y → ∀ r : ℤ, r ≠ 0 → (n : ℤ) ∣ r + a * y →
    max y r.natAbs * max y r.natAbs ≤ n →
    tight (max y r.natAbs) (min y r.natAbs) (decide (0 < r)) →
    n < 2 * Vrow a n ∧ 4 * Vrow a n < 3 * n := by
  intro a n ha hn hc y hy r hr hdvd _ ht
  apply tight_T a n ha hn hc
  obtain ⟨k, hk⟩ := hdvd
  have hn0 : (0 : ℤ) < n := by omega
  rcases Int.natAbs_eq r with hr' | hr'
  · -- r > 0
    have hrp : 0 < r := by omega
    have hpos : decide (0 < r) = true := by simp [hrp]
    rw [hpos] at ht
    set s := r.natAbs with hs
    unfold tight at ht
    rcases ht with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · rcases (by omega : (y = 2 ∧ s = 1) ∨ (y = 1 ∧ s = 2)) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · subst e1; rw [e2] at hr'; rw [hr'] at hk; push_cast at hk
        have := k_one_T hn0 hk (by omega) (by omega); subst this; omega
      · subst e1; rw [e2] at hr'; rw [hr'] at hk; push_cast at hk
        have := k_one_T hn0 hk (by omega) (by omega); subst this; omega
    · have e1 : y = 2 := by omega
      have e2 : s = 2 := by omega
      subst e1; rw [e2] at hr'; rw [hr'] at hk; push_cast at hk
      have := k_one_T hn0 hk (by omega) (by omega); subst this; omega
    · rcases (by omega : (y = 3 ∧ s = 1) ∨ (y = 1 ∧ s = 3)) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · subst e1; rw [e2] at hr'; rw [hr'] at hk; push_cast at hk
        rcases k_12_T hn0 hk (by omega) (by omega) with h3 | h3 <;> subst h3 <;> omega
      · subst e1; rw [e2] at hr'; rw [hr'] at hk; push_cast at hk
        have := k_one_T hn0 hk (by omega) (by omega); subst this; omega
  · -- r < 0
    have hrn : ¬ 0 < r := by omega
    have hneg : decide (0 < r) = false := by simp [hrn]
    rw [hneg] at ht
    set s := r.natAbs with hs
    unfold tight at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · rcases (by omega : (y = 2 ∧ s = 1) ∨ (y = 1 ∧ s = 2)) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · subst e1; rw [e2] at hr'; rw [hr'] at hk; push_cast at hk
        have := k_one_T hn0 hk (by omega) (by omega); subst this; omega
      · subst e1; rw [e2] at hr'; rw [hr'] at hk; push_cast at hk
        rcases (by omega : a = 2 ∨ 2 < a) with h3 | h3
        · omega
        · have := k_one_T hn0 hk (by omega) (by omega); subst this; omega
    · exact absurd h0 (by simp)
    · exact absurd h0 (by simp)

end OMA.P1909

-- lane 3: Row

/-! `V` of the statement is the row count `Vrow`. -/

namespace OMA.P1909

open Finset

lemma quot_bounds_T {a n y : ℕ} (hc : Nat.Coprime a n) (hy0 : 0 < y) (hyn : y < n) :
    a * y < n * ((a * y + n - 1) / n) ∧ n * ((a * y + n - 1) / n) < a * y + n := by
  have h1 := Nat.div_add_mod (a * y + n - 1) n
  have h2 := Nat.mod_lt (a * y + n - 1) (show 0 < n by omega)
  set q := (a * y + n - 1) / n
  have hne : n * q ≠ a * y := by
    intro h
    have hd : n ∣ y * a := ⟨q, by rw [mul_comm y a, ← h]⟩
    have := Nat.le_of_dvd hy0 ((Nat.Coprime.symm hc).dvd_of_dvd_mul_right hd)
    omega
  constructor <;> omega

theorem V_eq_Vrow : ∀ a n : ℕ, 1 ≤ a → a < n → Nat.Coprime a n →
    OMA.S_arxiv_1909_01306_c2.V a n = Vrow a n := by
  intro a n ha han hc
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set f : ℕ → ℤ × ℤ := fun y => ((((a * y + n - 1) / n : ℕ) : ℤ), (y : ℤ)) with hf
  have inj : Function.Injective f := by
    intro y₁ y₂ h
    simp only [hf, Prod.mk.injEq] at h
    exact_mod_cast h.2
  have hset : {p : ℤ × ℤ | p ∈ OMA.S_arxiv_1909_01306_c2.interiorPoints a n ∧ Int.gcd p.1 p.2 = 1} =
      ↑(((Ioo 0 n).filter (fun y => Nat.gcd ((a * y + n - 1) / n) y = 1)).image f) := by
    ext p
    simp only [Set.mem_setOf_eq, coe_image, Set.mem_image, mem_coe, mem_filter, mem_Ioo,
      OMA.S_arxiv_1909_01306_c2.interiorPoints]
    constructor
    · rintro ⟨⟨t₁, t₂, h1, h2, h3, h4, e1, e2⟩, hg⟩
      simp only [mul_one, mul_zero, zero_add] at e1 e2
      have hp2a : (0 : ℝ) < p.2 := by rw [e2]; positivity
      have hp2b : (p.2 : ℝ) < n := by rw [e2]; nlinarith
      have hp2a' : 0 < p.2 := by exact_mod_cast hp2a
      have hp2b' : p.2 < n := by exact_mod_cast hp2b
      have key : (n : ℝ) * p.1 - a * p.2 = n * t₁ := by rw [e1, e2]; ring
      have k1 : (a : ℝ) * p.2 < n * p.1 := by nlinarith
      have k2 : (n : ℝ) * p.1 < a * p.2 + n := by nlinarith
      have k1' : (a : ℤ) * p.2 < n * p.1 := by exact_mod_cast k1
      have k2' : (n : ℤ) * p.1 < a * p.2 + n := by exact_mod_cast k2
      have hp1 : 0 < p.1 := by
        by_contra h; push Not at h
        have : (n : ℤ) * p.1 ≤ 0 := by nlinarith
        nlinarith
      obtain ⟨y, hy⟩ : ∃ y : ℕ, p.2 = y := ⟨p.2.toNat, by omega⟩
      obtain ⟨x, hx⟩ : ∃ x : ℕ, p.1 = x := ⟨p.1.toNat, by omega⟩
      rw [hx, hy] at k1' k2'
      have k1n : a * y < n * x := by exact_mod_cast k1'
      have k2n : n * x < a * y + n := by exact_mod_cast k2'
      have hq : (a * y + n - 1) / n = x := by
        apply Nat.div_eq_of_lt_le
        · rw [mul_comm x n]; omega
        · rw [add_mul, one_mul, mul_comm x n]; omega
      refine ⟨y, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · rw [hq]; rw [hx, hy, Int.gcd_natCast_natCast] at hg; exact hg
      · simp only [hf, hq]; ext <;> simp [hx, hy]
    · rintro ⟨y, ⟨⟨hy0, hyn⟩, hg⟩, rfl⟩
      obtain ⟨b1, b2⟩ := quot_bounds_T hc hy0 hyn
      set q := (a * y + n - 1) / n
      have b1R : (a : ℝ) * y < n * q := by exact_mod_cast b1
      have b2R : (n : ℝ) * q < a * y + n := by exact_mod_cast b2
      refine ⟨⟨((n : ℝ) * q - a * y) / n, (y : ℝ) / n, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · apply div_pos _ hnR; linarith
      · rw [div_lt_one hnR]; linarith
      · apply div_pos _ hnR; exact_mod_cast hy0
      · rw [div_lt_one hnR]; exact_mod_cast hyn
      · show (((q : ℕ) : ℤ) : ℝ) = ((n : ℝ) * q - a * y) / n * 1 + (y : ℝ) / n * a
        rw [Int.cast_natCast]; field_simp; ring
      · show (((y : ℕ) : ℤ) : ℝ) = ((n : ℝ) * q - a * y) / n * 0 + (y : ℝ) / n * n
        rw [Int.cast_natCast]; field_simp; ring
      · simp only [hf, Int.gcd_natCast_natCast]; exact hg
  unfold OMA.S_arxiv_1909_01306_c2.V
  rw [hset, Set.ncard_coe_finset, card_image_of_injective _ inj]
  rfl

end OMA.P1909

-- lane 3: Short

/-! A short primitive vector of the lattice `{(y, r) : n ∣ r + a y}` (lane 3 part of the core). -/

namespace OMA.P1909

theorem short_vec : ∀ a n : ℕ, 2 ≤ a → a + 2 ≤ n → Nat.Coprime a n →
    ∃ q₁ q₂ : ℤ, Int.gcd q₁ q₂ = 1 ∧ 1 ≤ q₂ ∧ (n : ℤ) * q₁ - a * q₂ ≠ 0 ∧
      max q₂.natAbs ((n : ℤ) * q₁ - a * q₂).natAbs * max q₂.natAbs ((n : ℤ) * q₁ - a * q₂).natAbs ≤ n ∧
      2 ≤ max q₂.natAbs ((n : ℤ) * q₁ - a * q₂).natAbs := by
  intro a n ha hn hc
  set s := Nat.sqrt n with hs
  have hs1 := Nat.sqrt_le' n
  have hs2 := Nat.lt_succ_sqrt' n
  rw [← hs] at hs1 hs2
  have hs2' : 2 ≤ s := by
    by_contra h; push Not at h
    have : s + 1 ≤ 2 := by omega
    have : (s + 1) ^ 2 ≤ 4 := by nlinarith
    rw [Nat.succ_eq_add_one] at hs2; omega
  have hsn : s < n := by nlinarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨j, k, hk0, hks, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ((a : ℝ) / n) (n := s) (by omega)
  -- |n j - a k| ≤ s
  have h1 : |(k : ℝ) * a - n * j| ≤ n * (1 / ((s : ℝ) + 1)) := by
    rw [show (k : ℝ) * a - n * j = n * (k * (a / n) - j) by field_simp, abs_mul, abs_of_pos hnR]
    exact mul_le_mul_of_nonneg_left hjk hnR.le
  have h2 : (n : ℝ) * (1 / ((s : ℝ) + 1)) < s + 1 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    have : ((n : ℕ) : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hs2
    push_cast at this; nlinarith
  have h3 : |(n : ℤ) * j - a * k| < s + 1 := by
    have hr : ((|(n : ℤ) * j - a * k| : ℤ) : ℝ) < (s : ℝ) + 1 := by
      push_cast; rw [abs_sub_comm, mul_comm (a : ℝ) (k : ℝ)]; linarith
    exact_mod_cast hr
  rw [abs_lt] at h3
  -- divide by the gcd
  set g := Int.gcd j k with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right j hk0.ne'
  obtain ⟨q₁, hq₁⟩ := Int.gcd_dvd_left j k
  obtain ⟨q₂, hq₂⟩ := Int.gcd_dvd_right j k
  rw [← hg] at hq₁ hq₂
  have hgR : (0 : ℤ) < g := by exact_mod_cast hg0
  have hq₂pos : 1 ≤ q₂ := by
    by_contra h; push Not at h
    have : (g : ℤ) * q₂ ≤ 0 := by nlinarith
    omega
  have hq₂k : q₂ ≤ k := by
    have : (1 : ℤ) ≤ g := by omega
    nlinarith
  have hcop : Int.gcd q₁ q₂ = 1 := by
    have := Int.gcd_div_gcd_div_gcd (i := j) (j := k) (by omega)
    rw [← hg] at this
    rwa [hq₁, hq₂, Int.mul_ediv_cancel_left _ hgR.ne', Int.mul_ediv_cancel_left _ hgR.ne'] at this
  have hD : (n : ℤ) * j - a * k = g * ((n : ℤ) * q₁ - a * q₂) := by rw [hq₁, hq₂]; ring
  set r := (n : ℤ) * q₁ - a * q₂ with hr
  have hrs : -((s : ℤ) + 1) < r ∧ r < s + 1 := by
    constructor
    · by_contra h; push Not at h
      have : (g : ℤ) * r ≤ r := by nlinarith
      omega
    · by_contra h; push Not at h
      have : r ≤ (g : ℤ) * r := by nlinarith
      omega
  have hr0 : r ≠ 0 := by
    intro h0
    obtain ⟨Q, rfl⟩ : ∃ Q : ℕ, q₂ = Q := ⟨q₂.toNat, by omega⟩
    have h4 : ((n : ℕ) : ℤ) ∣ ((a * Q : ℕ) : ℤ) := ⟨q₁, by push_cast; linarith⟩
    rw [Int.natCast_dvd_natCast] at h4
    have h5 := (Nat.Coprime.symm hc).dvd_of_dvd_mul_left h4
    have h6 := Nat.le_of_dvd (by omega) h5
    omega
  refine ⟨q₁, q₂, hcop, hq₂pos, hr0, ?_, ?_⟩
  · have e1 : q₂.natAbs ≤ s := by omega
    have e2 : r.natAbs ≤ s := by omega
    have : max q₂.natAbs r.natAbs ≤ s := max_le e1 e2
    calc max q₂.natAbs r.natAbs * max q₂.natAbs r.natAbs ≤ s * s := Nat.mul_le_mul this this
      _ ≤ n := by nlinarith
  · by_contra h; push Not at h
    have e1 : q₂ = 1 := by omega
    have e2 : r = 1 ∨ r = -1 := by omega
    rw [e1] at hr
    rcases (by omega : q₁ ≤ 0 ∨ 1 ≤ q₁) with h7 | h7
    · have : (n : ℤ) * q₁ ≤ 0 := by nlinarith
      omega
    · have : (n : ℤ) ≤ n * q₁ := by nlinarith
      omega

end OMA.P1909

/-! ## Lane 5: the analytic tail, m ≥ 300 (route §3) -/

namespace OMA.P1909

open Finset ArithmeticFunction

noncomputable section




/-- `μ` as a rational number. -/
def muQ_L5 (d : ℕ) : ℚ := ((moebius d : ℤ) : ℚ)

lemma abs_muQ_le_L5 (d : ℕ) : |muQ_L5 d| ≤ 1 := by
  unfold muQ_L5
  have := abs_moebius_le_one (n := d)
  exact_mod_cast this

lemma totient_div_eq_L5 (n : ℕ) (hn : 0 < n) :
    (Nat.totient n : ℚ) / n = ∑ d ∈ n.divisors, muQ_L5 d / d := by
  have key := (sum_eq_iff_sum_mul_moebius_eq (R := ℚ) (f := fun i => (Nat.totient i : ℚ))
    (g := fun i => (i : ℚ))).1 (fun n _ => by exact_mod_cast Nat.sum_totient n) n hn
  rw [← key, Nat.sum_divisorsAntidiagonal (f := fun a b => ((moebius a : ℤ) : ℚ) * (b : ℚ)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℚ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd; positivity
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_div hdn hd0]
  unfold muQ_L5
  field_simp

lemma fq_eq_L5 (k : ℤ) (hk : k ≠ 0) : fq k = ∑ d ∈ k.natAbs.divisors, muQ_L5 d / d := by
  unfold fq
  rw [if_neg hk]
  exact totient_div_eq_L5 _ (Int.natAbs_pos.2 hk)

/-- Multiples of `d` among `m` consecutive integers. -/
lemma count_dvd_L5 (d : ℕ) (hd : 1 ≤ d) (s : ℤ) (m : ℕ) :
    |(((Ico s (s + m)).filter (fun x => (d : ℤ) ∣ x)).card : ℚ) - m / d| ≤ 1 := by
  have hr : (0 : ℤ) < d := by exact_mod_cast hd
  have h := Int.Ico_filter_dvd_card s (s + m) hr
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  set u : ℚ := ((s + m : ℤ) : ℚ) / ((d : ℤ) : ℚ)
  set v : ℚ := ((s : ℤ) : ℚ) / ((d : ℤ) : ℚ)
  have huv : u - v = m / d := by
    simp only [u, v]; push_cast; field_simp; ring
  have h1 := Int.le_ceil u
  have h2 := Int.ceil_lt_add_one u
  have h3 := Int.le_ceil v
  have h4 := Int.ceil_lt_add_one v
  have hmono : ⌈v⌉ ≤ ⌈u⌉ := Int.ceil_mono (by
    have : (0 : ℚ) ≤ m / d := by positivity
    linarith)
  have hc : (((Ico s (s + m)).filter (fun x => (d : ℤ) ∣ x)).card : ℤ) = ⌈u⌉ - ⌈v⌉ := by
    rw [h]; simp only [u, v]; exact max_eq_left (by simpa [u, v] using sub_nonneg.2 hmono)
  have hcq : (((Ico s (s + m)).filter (fun x => (d : ℤ) ∣ x)).card : ℚ) = (⌈u⌉ : ℚ) - ⌈v⌉ := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hc
    push_cast at this; exact this
  rw [hcq, abs_le]
  constructor <;> linarith

def Hs_L5 (X : ℕ) : ℚ := ∑ d ∈ Icc 1 X, (1 : ℚ) / d
def Ss_L5 (X : ℕ) : ℚ := ∑ d ∈ Icc 1 X, muQ_L5 d / (d : ℚ) ^ 2

lemma Hs_nonneg_L5 (X : ℕ) : 0 ≤ Hs_L5 X := Finset.sum_nonneg fun d _ => by positivity

lemma Hs_mono_L5 {X Y : ℕ} (h : X ≤ Y) : Hs_L5 X ≤ Hs_L5 Y :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) fun d _ _ => by positivity

/-- Block sums of `fq` over `m` consecutive integers of absolute value at most `X`. -/
lemma block_L5 (s : ℤ) (m X : ℕ) (hW : ∀ k ∈ Ico s (s + m), k.natAbs ≤ X) :
    |∑ k ∈ Ico s (s + m), fq k - m * Ss_L5 X| ≤ 2 * Hs_L5 X := by
  classical
  set W := Ico s (s + (m : ℤ))
  -- rewrite each fq k as a sum over d ∈ Icc 1 X
  have hk : ∀ k ∈ W, fq k = ∑ d ∈ Icc 1 X, (if (d : ℤ) ∣ k ∧ k ≠ 0 then muQ_L5 d / d else 0) := by
    intro k hkW
    by_cases h0 : k = 0
    · simp [fq, h0]
    · rw [fq_eq_L5 k h0]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, ne_eq, h0, not_false_eq_true,
        and_true]
      constructor
      · rintro ⟨hd, -⟩
        have hpos := Nat.pos_of_dvd_of_pos hd (Int.natAbs_pos.2 h0)
        refine ⟨⟨hpos, le_trans (Nat.le_of_dvd (Int.natAbs_pos.2 h0) hd) (hW k hkW)⟩, ?_⟩
        exact Int.natCast_dvd.2 hd
      · rintro ⟨-, hd⟩
        exact ⟨Int.natCast_dvd.1 hd, Int.natAbs_ne_zero.2 h0⟩
  rw [Finset.sum_congr rfl hk, Finset.sum_comm]
  -- inner sums become counts
  have hc : ∀ d ∈ Icc 1 X, ∑ k ∈ W, (if (d : ℤ) ∣ k ∧ k ≠ 0 then muQ_L5 d / d else 0) =
      muQ_L5 d / d * ((W.filter (fun k => (d : ℤ) ∣ k ∧ k ≠ 0)).card : ℚ) := by
    intro d _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hc]
  have hS : (m : ℚ) * Ss_L5 X = ∑ d ∈ Icc 1 X, muQ_L5 d / d * ((m : ℚ) / d) := by
    unfold Ss_L5; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hS, ← Finset.sum_sub_distrib]
  unfold Hs_L5; rw [Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => ?_)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd1
  -- count with k ≠ 0 differs from the plain count by at most one
  set c := (W.filter (fun k => (d : ℤ) ∣ k)).card
  set c' := (W.filter (fun k => (d : ℤ) ∣ k ∧ k ≠ 0)).card
  have hc'le : c' ≤ c := Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩)
  have hcle : c ≤ c' + 1 := by
    have : W.filter (fun k => (d : ℤ) ∣ k) ⊆ insert 0 (W.filter (fun k => (d : ℤ) ∣ k ∧ k ≠ 0)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
      by_cases h0 : x = 0
      · exact Or.inl h0
      · exact Or.inr ⟨hx.1, hx.2, h0⟩
    exact le_trans (Finset.card_le_card this) (Finset.card_insert_le _ _)
  have hcnt := count_dvd_L5 d hd1 s m
  have hcq : |(c : ℚ) - m / d| ≤ 1 := hcnt
  have h2 : |(c' : ℚ) - m / d| ≤ 2 := by
    have a1 : (c' : ℚ) ≤ c := by exact_mod_cast hc'le
    have a2 : (c : ℚ) ≤ c' + 1 := by exact_mod_cast hcle
    rw [abs_le] at hcq ⊢; constructor <;> linarith [hcq.1, hcq.2]
  rw [← mul_sub, abs_mul]
  have hmu : |muQ_L5 d / d| ≤ 1 / d := by
    rw [abs_div, abs_of_pos hdq]
    exact div_le_div_of_nonneg_right (abs_muQ_le_L5 d) hdq.le
  calc |muQ_L5 d / d| * |(c' : ℚ) - m / d| ≤ (1 / d) * 2 :=
        mul_le_mul hmu h2 (abs_nonneg _) (by positivity)
    _ = 2 * (1 / d) := by ring

lemma inner_L5 (m b : ℕ) (pos : Bool) (hb : b ≤ m) (i : ℕ) (hi : i < b) :
    |(if pos then ∑ k ∈ Ico (-(i : ℤ)) ((m : ℤ) - i), fq k else ∑ k ∈ Ioc (i : ℤ) ((m : ℤ) + i), fq k)
      - m * Ss_L5 (2 * m)| ≤ 2 * Hs_L5 (2 * m) := by
  cases pos
  · simp only [Bool.false_eq_true, if_false]
    have hset : Ioc (i : ℤ) ((m : ℤ) + i) = Ico ((i : ℤ) + 1) (((i : ℤ) + 1) + m) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hset]
    apply block_L5
    intro k hk; simp only [Finset.mem_Ico] at hk; omega
  · simp only [if_true]
    have hset : Ico (-(i : ℤ)) ((m : ℤ) - i) = Ico (-(i : ℤ)) (-(i : ℤ) + m) := by
      congr 1; ring
    rw [hset]
    apply block_L5
    intro k hk; simp only [Finset.mem_Ico] at hk; omega

lemma A_L5 (m b : ℕ) (pos : Bool) (hm : 1 ≤ m) (hb1 : 1 ≤ b) (hb : b ≤ m) :
    |(m : ℚ) * A m b pos - m * Ss_L5 (2 * m)| ≤ 2 * Hs_L5 (2 * m) := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb1
  set F : ℕ → ℚ := fun i => if pos then ∑ k ∈ Ico (-(i : ℤ)) ((m : ℤ) - i), fq k
    else ∑ k ∈ Ioc (i : ℤ) ((m : ℤ) + i), fq k
  have hA : A m b pos = (∑ i ∈ range b, F i) / (m * b) := by
    unfold A; cases pos <;> simp [F]
  have hsum : |∑ i ∈ range b, F i - b * (m * Ss_L5 (2 * m))| ≤ b * (2 * Hs_L5 (2 * m)) := by
    have : ∑ i ∈ range b, F i - b * (m * Ss_L5 (2 * m)) =
        ∑ i ∈ range b, (F i - m * Ss_L5 (2 * m)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [this]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have := Finset.sum_le_sum (s := range b) (fun i hi =>
      inner_L5 m b pos hb i (Finset.mem_range.1 hi))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, F] using this
  have : (m : ℚ) * A m b pos - m * Ss_L5 (2 * m) =
      (∑ i ∈ range b, F i - b * (m * Ss_L5 (2 * m))) / b := by
    rw [hA]; field_simp
  rw [this, abs_div, abs_of_pos hbq, div_le_iff₀ hbq]
  linarith

lemma tau_sum_L5 (N : ℕ) :
    ∑ k ∈ Ico 1 N, ((Nat.divisors k).card : ℚ) ≤ N * Hs_L5 N := by
  classical
  have h1 : ∀ k ∈ Ico 1 N, ((Nat.divisors k).card : ℚ) =
      ∑ d ∈ Icc 1 N, (if d ∣ k then (1 : ℚ) else 0) := by
    intro k hk
    have hk' := Finset.mem_Ico.1 hk
    rw [Finset.sum_boole]
    congr 2
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), le_trans (Nat.le_of_dvd (by omega) hd)
        (by omega)⟩, hd⟩
    · rintro ⟨-, hd⟩; exact ⟨hd, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  unfold Hs_L5; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
  rw [Finset.sum_boole]
  have hsub : (Ico 1 N).filter (fun k => d ∣ k) ⊆ (Ioc 0 N).filter (fun k => d ∣ k) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hx ⊢; omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at hcard
  have : (((Ico 1 N).filter (fun k => d ∣ k)).card : ℚ) ≤ ((N / d : ℕ) : ℚ) := by
    exact_mod_cast hcard
  refine le_trans this ?_
  rw [mul_one_div]
  exact Nat.cast_div_le

lemma err_L5 (m b : ℕ) (pos : Bool) (hb : b ≤ m) :
    err (fun k => ((Nat.divisors k).card : ℚ)) m b pos ≤ 1 + 2 * m * Hs_L5 (2 * m) := by
  have h2 := Hs_mono_L5 (show m ≤ 2 * m by omega)
  have h3 := Hs_mono_L5 (show b ≤ 2 * m by omega)
  have h0 := Hs_nonneg_L5 (2 * m)
  have hbq : (b : ℚ) ≤ m := by exact_mod_cast hb
  unfold err
  cases pos
  · simp only [Bool.false_eq_true, if_false]
    refine le_trans (tau_sum_L5 (m + b)) ?_
    have h4 := Hs_mono_L5 (show m + b ≤ 2 * m by omega)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) b, Hs_nonneg_L5 (m + b)]
  · simp only [if_true]
    have t1 := tau_sum_L5 m
    have t2 := tau_sum_L5 b
    nlinarith [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) b, Hs_nonneg_L5 m, Hs_nonneg_L5 b]

lemma err_nonneg_L5 (m b : ℕ) (pos : Bool) :
    0 ≤ err (fun k => ((Nat.divisors k).card : ℚ)) m b pos := by
  unfold err
  cases pos
  · simp only [Bool.false_eq_true, if_false]; exact Finset.sum_nonneg fun _ _ => by positivity
  · simp only [if_true]
    have := Finset.sum_nonneg (s := Ico 1 m) (f := fun k => ((Nat.divisors k).card : ℚ))
      fun _ _ => by positivity
    have := Finset.sum_nonneg (s := Ico 1 b) (f := fun k => ((Nat.divisors k).card : ℚ))
      fun _ _ => by positivity
    linarith

set_option maxRecDepth 100000 in
lemma Ss300_lo_L5 : (6078 : ℚ) / 10000 ≤ Ss_L5 300 := by
  unfold Ss_L5 muQ_L5; decide +kernel

set_option maxRecDepth 100000 in
lemma Ss300_hi_L5 : Ss_L5 300 ≤ (6080 : ℚ) / 10000 := by
  unfold Ss_L5 muQ_L5; decide +kernel

set_option maxRecDepth 100000 in
lemma Hs600_L5 : Hs_L5 600 ≤ (698 : ℚ) / 100 := by
  unfold Hs_L5; decide +kernel

lemma IccIoc_L5 {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : Icc a b ∪ Ioc b c = Icc a c := by
  ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega

lemma sq_tail_L5 (X : ℕ) (hX : 300 ≤ X) :
    ∑ d ∈ Ioc 300 X, (1 : ℚ) / (d : ℚ) ^ 2 ≤ 1 / 300 - 1 / X := by
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ X hX ih =>
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (show 300 ≤ X by omega) (show X ≤ X + 1 by omega),
      Finset.sum_union (Finset.disjoint_left.2 fun a h1 h2 => by
        simp only [Finset.mem_Ioc] at h1 h2; omega)]
    have : Ioc X (X + 1) = {X + 1} := by ext a; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [this, Finset.sum_singleton]
    have hXq : (300 : ℚ) ≤ X := by exact_mod_cast hX
    have key : (1 : ℚ) / ((X + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / X - 1 / (X + 1 : ℕ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

lemma Ss_close_L5 (X : ℕ) (hX : 300 ≤ X) : |Ss_L5 X - Ss_L5 300| ≤ 1 / 300 := by
  have hsplit : Ss_L5 X = Ss_L5 300 + ∑ d ∈ Ioc 300 X, muQ_L5 d / (d : ℚ) ^ 2 := by
    unfold Ss_L5
    rw [← IccIoc_L5 (show 1 ≤ 300 by norm_num) hX, Finset.sum_union
      (Finset.disjoint_left.2 fun a h1 h2 => by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega)]
  rw [hsplit, add_sub_cancel_left]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun d hd => ?_) (le_trans (sq_tail_L5 X hX) ?_)
  · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (d : ℚ) ^ 2)]
    exact div_le_div_of_nonneg_right (abs_muQ_le_L5 d) (by positivity)
  · have : (0 : ℚ) ≤ 1 / X := by positivity
    linarith

lemma Hs_le_L5 (X : ℕ) (hX : 600 ≤ X) : Hs_L5 X ≤ 698 / 100 + ((X : ℚ) - 600) / 601 := by
  have hsplit : Hs_L5 X = Hs_L5 600 + ∑ d ∈ Ioc 600 X, (1 : ℚ) / d := by
    unfold Hs_L5
    rw [← IccIoc_L5 (show 1 ≤ 600 by norm_num) hX, Finset.sum_union
      (Finset.disjoint_left.2 fun a h1 h2 => by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega)]
  have hb : ∑ d ∈ Ioc 600 X, (1 : ℚ) / d ≤ ∑ d ∈ Ioc 600 X, (1 : ℚ) / 601 :=
    Finset.sum_le_sum fun d hd => by
      have : (601 : ℚ) ≤ d := by
        have := (Finset.mem_Ioc.1 hd).1; exact_mod_cast this
      exact one_div_le_one_div_of_le (by norm_num) this
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hb
  have hc : ((X - 600 : ℕ) : ℚ) = (X : ℚ) - 600 := by
    rw [Nat.cast_sub hX]; norm_num
  rw [hc] at hb
  rw [hsplit]
  have := Hs600_L5
  linarith

theorem tail_L5 : ∀ m b : ℕ, 300 ≤ m → 1 ≤ b → b ≤ m → ∀ pos : Bool, ∀ n : ℕ, m * m ≤ n →
    (n : ℚ) < 2 * (n * A m b pos - err (fun k => ((Nat.divisors k).card : ℚ)) m b pos) ∧
    4 * (n * A m b pos + err (fun k => ((Nat.divisors k).card : ℚ)) m b pos) < 3 * n := by
  intro m b hm hb1 hb pos n hn
  have hA := A_L5 m b pos (by omega) hb1 hb
  have hE := err_L5 m b pos hb
  have hE0 := err_nonneg_L5 m b pos
  have hS := Ss_close_L5 (2 * m) (by omega)
  have hH := Hs_le_L5 (2 * m) (by omega)
  have hH0 := Hs_nonneg_L5 (2 * m)
  have hlo := Ss300_lo_L5
  have hhi := Ss300_hi_L5
  set a := A m b pos
  set e := err (fun k => ((Nat.divisors k).card : ℚ)) m b pos
  set s := Ss_L5 (2 * m)
  set h := Hs_L5 (2 * m)
  have ht : (300 : ℚ) ≤ m := by exact_mod_cast hm
  have hnq : (m : ℚ) * m ≤ n := by exact_mod_cast hn
  set t : ℚ := (m : ℚ)
  have hH' : h ≤ 698 / 100 + (2 * t - 600) / 601 := by
    have : ((2 * m : ℕ) : ℚ) = 2 * t := by push_cast; rfl
    rw [this] at hH; exact hH
  rw [abs_le] at hA hS
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hS1, hS2⟩ := hS
  -- bounds on t * a
  have ta_lo : t * s - 2 * h ≤ t * a := by linarith
  have ta_hi : t * a ≤ t * s + 2 * h := by linarith
  have s_lo : (6078 : ℚ) / 10000 - 1 / 300 ≤ s := by linarith
  have s_hi : s ≤ (6080 : ℚ) / 10000 + 1 / 300 := by linarith
  have htpos : 0 < t := by linarith
  -- polynomial facts in t
  have P1 : 8 * h * t + 2 < t * t * (2 * s - 1) := by
    have : 8 * h * t ≤ 8 * (698 / 100 + (2 * t - 600) / 601) * t := by nlinarith
    nlinarith
  have P2 : 16 * h * t + 4 < t * t * (3 - 4 * s) := by
    have : 16 * h * t ≤ 16 * (698 / 100 + (2 * t - 600) / 601) * t := by nlinarith
    nlinarith
  -- 2a - 1 ≥ 0 and 3 - 4a ≥ 0
  have k1 : 0 ≤ t * (2 * a - 1) := by nlinarith
  have k2 : 0 ≤ t * (3 - 4 * a) := by nlinarith
  have k1' : 0 ≤ 2 * a - 1 := by
    by_contra hc; rw [not_le] at hc; nlinarith
  have k2' : 0 ≤ 3 - 4 * a := by
    by_contra hc; rw [not_le] at hc; nlinarith
  constructor
  · -- n (2a - 1) ≥ t² (2a - 1) ≥ t²(2s-1) - 4ht > 8ht + 2 - 4ht ≥ 2 e
    have m1 : t * t * (2 * a - 1) ≤ n * (2 * a - 1) := mul_le_mul_of_nonneg_right hnq k1'
    have m2 : t * t * (2 * s - 1) - 4 * h * t ≤ t * t * (2 * a - 1) := by nlinarith
    nlinarith
  · have m1 : t * t * (3 - 4 * a) ≤ n * (3 - 4 * a) := mul_le_mul_of_nonneg_right hnq k2'
    have m2 : t * t * (3 - 4 * s) - 8 * h * t ≤ t * t * (3 - 4 * a) := by nlinarith
    nlinarith

end

end OMA.P1909

-- arxiv-1909.01306-c2, Lane B (direct check), to follow the shared Defs in the joined file

-- Lane B part Chk
namespace OMA.P1909

/-- one row: `1` when `gcd(⌈a y / n⌉, y) = 1`, with `c = n - 1` -/
def rwB (a n c y : ℕ) : ℕ := cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a y) c) n) y) 1) 1 0

/-- rows `1, ..., k` -/
def cnt0 (a n c : ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun j acc => Nat.add acc (rwB a n c (Nat.add j 1))) k

/-- rows `s + 1, ..., s + k` -/
def cntFrom (a n c s : ℕ) (k : ℕ) : ℕ :=
  Nat.rec 0 (fun j acc => Nat.add acc (rwB a n c (Nat.add (Nat.add s j) 1))) k

/-- 32 rows after `y`, added to `acc` -/
def body32 (a n c acc y : ℕ) : ℕ :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add acc (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 1)) c) n) (Nat.add y 1)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 2)) c) n) (Nat.add y 2)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 3)) c) n) (Nat.add y 3)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 4)) c) n) (Nat.add y 4)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 5)) c) n) (Nat.add y 5)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 6)) c) n) (Nat.add y 6)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 7)) c) n) (Nat.add y 7)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 8)) c) n) (Nat.add y 8)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 9)) c) n) (Nat.add y 9)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 10)) c) n) (Nat.add y 10)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 11)) c) n) (Nat.add y 11)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 12)) c) n) (Nat.add y 12)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 13)) c) n) (Nat.add y 13)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 14)) c) n) (Nat.add y 14)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 15)) c) n) (Nat.add y 15)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 16)) c) n) (Nat.add y 16)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 17)) c) n) (Nat.add y 17)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 18)) c) n) (Nat.add y 18)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 19)) c) n) (Nat.add y 19)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 20)) c) n) (Nat.add y 20)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 21)) c) n) (Nat.add y 21)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 22)) c) n) (Nat.add y 22)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 23)) c) n) (Nat.add y 23)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 24)) c) n) (Nat.add y 24)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 25)) c) n) (Nat.add y 25)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 26)) c) n) (Nat.add y 26)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 27)) c) n) (Nat.add y 27)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 28)) c) n) (Nat.add y 28)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 29)) c) n) (Nat.add y 29)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 30)) c) n) (Nat.add y 30)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 31)) c) n) (Nat.add y 31)) 1) 1 0))
      (cond (Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul a (Nat.add y 32)) c) n) (Nat.add y 32)) 1) 1 0))

/-- rows `1, ..., 32 q` -/
def cnt32 (a n c : ℕ) (q : ℕ) : ℕ := Nat.rec 0 (fun j acc => body32 a n c acc (Nat.mul 32 j)) q

def vFast (a n : ℕ) : ℕ :=
  Nat.add (cnt32 a n (n - 1) ((n - 1) / 32)) (cntFrom a n (n - 1) (32 * ((n - 1) / 32)) ((n - 1) % 32))

def okP (a n : ℕ) : Bool :=
  let v := vFast a n
  Nat.blt n (Nat.mul 2 v) && Nat.blt (Nat.mul 4 v) (Nat.mul 3 n)

/-- the pair test for `a = num / y` -/
def tryA (n y num : ℕ) : Bool :=
  cond (Nat.beq (Nat.mod num y) 0)
    (let a := Nat.div num y
     cond (Nat.ble 2 a && Nat.ble (Nat.add a 2) n && Nat.beq (Nat.gcd a n) 1) (okP a n) true)
    true

/-- all `k ≤ y`; `pos`: `r = ra`, else `r = -ra`; `a y = k n - r` -/
def chkV (n y ra : ℕ) (pos : Bool) : Bool :=
  (List.range (y + 1)).all (fun k =>
    cond pos (cond (Nat.ble ra (Nat.mul k n)) (tryA n y (Nat.sub (Nat.mul k n) ra)) true)
      (tryA n y (Nat.add (Nat.mul k n) ra)))

def chkShape (e : ℕ × ℕ × Bool × ℕ) : Bool :=
  (List.range' (e.1 * e.1) (min e.2.2.2 1025 - e.1 * e.1)).all (fun n =>
    chkV n e.1 e.2.1 e.2.2.1 && chkV n e.2.1 e.1 e.2.2.1)

end OMA.P1909

-- Lane B part Snd
namespace OMA.P1909

open Finset

lemma beq_spec (x y : ℕ) : Nat.beq x y = decide (x = y) := by
  cases h : Nat.beq x y
  · exact (decide_eq_false (Nat.ne_of_beq_eq_false h)).symm
  · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm

lemma rwB_eq (a n c y : ℕ) :
    rwB a n c y = if Nat.gcd ((a * y + c) / n) y = 1 then 1 else 0 := by
  change cond (Nat.beq (Nat.gcd ((a * y + c) / n) y) 1) 1 0 = _
  rw [beq_spec]
  by_cases h : Nat.gcd ((a * y + c) / n) y = 1
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

lemma cnt0_succ (a n c k : ℕ) : cnt0 a n c (k + 1) = cnt0 a n c k + rwB a n c (k + 1) := rfl

lemma cnt0_eq (a n c k : ℕ) :
    cnt0 a n c k = ((Ioc 0 k).filter (fun y => Nat.gcd ((a * y + c) / n) y = 1)).card := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cnt0_succ, ih, card_filter, card_filter, sum_Ioc_succ_top (Nat.zero_le k), rwB_eq]

lemma cnt32_eq (a n c q : ℕ) : cnt32 a n c q = cnt0 a n c (32 * q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h1 : cnt32 a n c (q + 1) = body32 a n c (cnt32 a n c q) (Nat.mul 32 q) := rfl
    have h2 : cnt0 a n c (32 * q + 32) = body32 a n c (cnt0 a n c (32 * q)) (Nat.mul 32 q) := rfl
    rw [h1, ih, show 32 * (q + 1) = 32 * q + 32 by ring, h2]

lemma cnt0_add (a n c s k : ℕ) : cnt0 a n c (s + k) = cnt0 a n c s + cntFrom a n c s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : cnt0 a n c (s + (k + 1)) = cnt0 a n c (s + k) + rwB a n c (s + k + 1) := rfl
    have h2 : cntFrom a n c s (k + 1) = cntFrom a n c s k + rwB a n c (s + k + 1) := rfl
    rw [h1, h2, ih]; ring

lemma vFast_eq (a n : ℕ) (hn : 1 ≤ n) : vFast a n = Vrow a n := by
  have h : vFast a n = cnt32 a n (n - 1) ((n - 1) / 32) +
      cntFrom a n (n - 1) (32 * ((n - 1) / 32)) ((n - 1) % 32) := rfl
  rw [h, cnt32_eq, ← cnt0_add, Nat.div_add_mod, cnt0_eq]
  unfold Vrow
  congr 1
  ext y
  simp only [mem_filter, mem_Ioc, mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, by omega⟩, ?_⟩
    rwa [show a * y + n - 1 = a * y + (n - 1) by omega]
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, by omega⟩, ?_⟩
    rwa [show a * y + n - 1 = a * y + (n - 1) by omega] at h3

lemma okP_spec {a n : ℕ} (hn : 1 ≤ n) (h : okP a n = true) :
    n < 2 * Vrow a n ∧ 4 * Vrow a n < 3 * n := by
  unfold okP at h
  rw [vFast_eq a n hn] at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq] at h
  exact h

lemma tryA_spec {n y num : ℕ} (h : tryA n y num = true) (hm : num % y = 0)
    (h2 : 2 ≤ num / y) (h3 : num / y + 2 ≤ n) (hg : Nat.gcd (num / y) n = 1) :
    okP (num / y) n = true := by
  unfold tryA at h
  rw [beq_spec, show Nat.mod num y = num % y from rfl, hm] at h
  simp only [decide_true, cond_true] at h
  have e2 : Nat.ble 2 (Nat.div num y) = true := Nat.ble_eq.mpr h2
  have e3 : Nat.ble (Nat.add (Nat.div num y) 2) n = true := Nat.ble_eq.mpr h3
  have e4 : Nat.beq (Nat.gcd (Nat.div num y) n) 1 = true := by
    rw [beq_spec]; exact decide_eq_true hg
  rw [e2, e3, e4] at h
  exact h

lemma chkV_spec {n y ra : ℕ} {pos : Bool} (h : chkV n y ra pos = true) (k : ℕ) (hk : k ≤ y) :
    (pos = true → ra ≤ k * n → tryA n y (k * n - ra) = true) ∧
    (pos = false → tryA n y (k * n + ra) = true) := by
  unfold chkV at h
  rw [List.all_eq_true] at h
  have hk' := h k (List.mem_range.mpr (by omega))
  constructor
  · intro hp hle
    rw [hp] at hk'
    have : Nat.ble ra (Nat.mul k n) = true := Nat.ble_eq.mpr hle
    simp only [cond_true] at hk'
    rw [this] at hk'
    exact hk'
  · intro hp
    rw [hp] at hk'
    exact hk'

lemma chkShape_spec {m b : ℕ} {pos : Bool} {t : ℕ} (h : chkShape (m, b, pos, t) = true)
    (n : ℕ) (h1 : m * m ≤ n) (h2 : n < t) (h3 : n ≤ 1024) :
    chkV n m b pos = true ∧ chkV n b m pos = true := by
  unfold chkShape at h
  rw [List.all_eq_true] at h
  have := h n (List.mem_range'_1.mpr ⟨h1, by simp only; omega⟩)
  simpa only [Bool.and_eq_true] using this

lemma thr_spec {m b : ℕ} {pos : Bool} {n : ℕ} (h : n < thr m b pos) :
    ∃ t, (m, b, pos, t) ∈ thrList ∧ n < t := by
  unfold thr at h
  cases hf : thrList.find? (fun t => t.1 = m ∧ t.2.1 = b ∧ t.2.2.1 = pos) with
  | none => rw [hf] at h; simp at h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.getD_some] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨e1, e2, e3, e4⟩ := e
    simp only at hp h
    obtain ⟨rfl, rfl, rfl⟩ := hp
    exact ⟨e4, hm, h⟩

theorem direct_of (hall : ∀ e ∈ thrList, chkShape e = true) : DirectProp := by
  intro n hn a ha2 han hcop y hy r hr hdvd hsq hthr
  have hn1 : 1 ≤ n := by omega
  obtain ⟨t, hmem, hnt⟩ := thr_spec hthr
  set M := max y r.natAbs with hM
  set B := min y r.natAbs with hB
  have hMn : M ≤ n := by
    have : 1 ≤ M := le_trans hy (le_max_left _ _)
    nlinarith
  have hsh := chkShape_spec (hall _ hmem) n hsq hnt hn
  have hV : chkV n y r.natAbs (decide (0 < r)) = true := by
    rcases le_total y r.natAbs with hle | hle
    · have e1 : M = r.natAbs := max_eq_right hle
      have e2 : B = y := min_eq_left hle
      rw [e1, e2] at hsh; exact hsh.2
    · have e1 : M = y := max_eq_left hle
      have e2 : B = r.natAbs := min_eq_right hle
      rw [e1, e2] at hsh; exact hsh.1
  obtain ⟨c, hc⟩ := hdvd
  have hra : (r.natAbs : ℤ) ≤ n := by
    have : r.natAbs ≤ M := le_max_right _ _
    exact_mod_cast le_trans this hMn
  have habs : |r| = (r.natAbs : ℤ) := Int.abs_eq_natAbs r
  have hrl : -(r.natAbs : ℤ) ≤ r := by rw [← habs]; exact neg_abs_le r
  have hru : r ≤ (r.natAbs : ℤ) := by rw [← habs]; exact le_abs_self r
  have hnpos : (0 : ℤ) < n := by exact_mod_cast hn1
  have hay : (a : ℤ) * y ≤ ((n : ℤ) - 2) * y := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); omega
  have hc0 : 0 ≤ c := by
    by_contra hneg; push Not at hneg
    have : (n : ℤ) * c ≤ -n := by nlinarith
    have : (2 : ℤ) * y ≤ (a : ℤ) * y := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast ha2
    nlinarith
  have hcy : c ≤ y := by
    by_contra hbig; push Not at hbig
    have : (n : ℤ) * (y + 1) ≤ n * c := by
      apply mul_le_mul_of_nonneg_left _ hnpos.le; omega
    nlinarith
  lift c to ℕ using hc0
  have hcy' : c ≤ y := by exact_mod_cast hcy
  have hspec := chkV_spec hV c hcy'
  have hya : 0 < y := hy
  have key : ∀ num : ℕ, num = a * y → tryA n y num = true → n < 2 * Vrow a n ∧ 4 * Vrow a n < 3 * n := by
    intro num hnum htry
    have hmod : num % y = 0 := by rw [hnum]; exact Nat.mul_mod_left a y
    have hdiv : num / y = a := by rw [hnum]; exact Nat.mul_div_cancel a hya
    have := tryA_spec htry hmod (by rw [hdiv]; exact ha2) (by rw [hdiv]; exact han)
      (by rw [hdiv]; exact hcop)
    rw [hdiv] at this
    exact okP_spec hn1 this
  by_cases hpos : 0 < r
  · have hp : decide (0 < r) = true := decide_eq_true hpos
    have hrn : (r.natAbs : ℤ) = r := by rw [← habs]; exact abs_of_pos hpos
    have hle : r.natAbs ≤ c * n := by
      have : (r.natAbs : ℤ) ≤ (c : ℤ) * n := by rw [hrn]; nlinarith
      exact_mod_cast this
    apply key (c * n - r.natAbs) _ ((hspec.1 hp) hle)
    have : ((c * n - r.natAbs : ℕ) : ℤ) = (a * y : ℕ) := by
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, hrn]; linarith
    exact_mod_cast this
  · have hp : decide (0 < r) = false := decide_eq_false hpos
    have hrn : (r.natAbs : ℤ) = -r := by rw [← habs]; exact abs_of_nonpos (by omega)
    apply key (c * n + r.natAbs) _ (hspec.2 hp)
    have : ((c * n + r.natAbs : ℕ) : ℤ) = (a * y : ℕ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hrn]; linarith
    exact_mod_cast this

end OMA.P1909

-- Lane B part Dsl
namespace OMA.P1909

set_option maxRecDepth 100000 in
/-- kernel check of shapes 0 to 173 of `thrList` -/
theorem dslice0 : ((thrList.drop 0).take 174).all chkShape = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- kernel check of shapes 174 to 252 of `thrList` -/
theorem dslice1 : ((thrList.drop 174).take 79).all chkShape = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- kernel check of shapes 253 to 308 of `thrList` -/
theorem dslice2 : ((thrList.drop 253).take 56).all chkShape = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- kernel check of shapes 309 to 358 of `thrList` -/
theorem dslice3 : ((thrList.drop 309).take 50).all chkShape = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- kernel check of shapes 359 to 399 of `thrList` -/
theorem dslice4 : ((thrList.drop 359).take 41).all chkShape = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- kernel check of shapes 400 to 447 of `thrList` -/
theorem dslice5 : (thrList.drop 400).all chkShape = true := by decide +kernel

end OMA.P1909

-- Lane B part Fin
namespace OMA.P1909

theorem chk_all : ∀ e ∈ thrList, chkShape e = true := by
  intro e he
  rw [← List.take_append_drop 174 (thrList), List.mem_append] at he
  rcases he with h0 | he
  · exact (List.all_eq_true.mp dslice0) e (by simpa using h0)
  rw [← List.take_append_drop 79 (List.drop 174 (thrList)), List.mem_append] at he
  rcases he with h1 | he
  · exact (List.all_eq_true.mp dslice1) e (by simpa [List.drop_drop] using h1)
  rw [← List.take_append_drop 56 (List.drop 79 (List.drop 174 (thrList))), List.mem_append] at he
  rcases he with h2 | he
  · exact (List.all_eq_true.mp dslice2) e (by simpa [List.drop_drop] using h2)
  rw [← List.take_append_drop 50 (List.drop 56 (List.drop 79 (List.drop 174 (thrList)))), List.mem_append] at he
  rcases he with h3 | he
  · exact (List.all_eq_true.mp dslice3) e (by simpa [List.drop_drop] using h3)
  rw [← List.take_append_drop 41 (List.drop 50 (List.drop 56 (List.drop 79 (List.drop 174 (thrList))))), List.mem_append] at he
  rcases he with h4 | he
  · exact (List.all_eq_true.mp dslice4) e (by simpa [List.drop_drop] using h4)
  exact (List.all_eq_true.mp dslice5) e (by simpa [List.drop_drop] using he)

/-- Lane B: the direct check. -/
theorem direct : DirectProp := direct_of chk_all

/-- The name the core expects. -/
theorem DIRECT : DirectProp := direct

end OMA.P1909

-- arxiv-1909.01306-c2, lane A (certificate: ETAB, ETAB_ok, CERT), to follow the shared Defs in the joined file

-- Lane A part A1

-- arxiv-1909.01306-c2, lane A (certificate), part 1: the table ETAB for k ≤ 128 and ETAB_ok
namespace OMA.P1909

open Finset

/-- Numerators of the exact sup E(k) = ENl[k-1] / k, k = 1..128 (computed from blockOK itself). -/
def ENl : List ℕ := [1, 2, 4, 4, 8, 8, 12, 8, 12, 16, 20, 16, 24, 24, 28, 16, 32, 24, 36, 32, 48, 40, 44, 32, 40, 48, 36, 48, 56, 56, 60, 32, 76, 64, 88, 48, 72, 72, 96, 64, 80, 96, 84, 80, 84, 88, 92, 64, 84, 80, 124, 96, 104, 72, 160, 96, 144, 112, 116, 112, 120, 120, 144, 64, 176, 152, 132, 128, 172, 176, 140, 96, 144, 144, 140, 144, 218, 192, 156, 128, 108, 160, 164, 192, 248, 168, 220, 160, 176, 168, 274, 176, 240, 184, 264, 128, 192, 168, 228, 160, 200, 248, 204, 192, 318, 208, 212, 144, 216, 320, 288, 192, 224, 288, 336, 224, 288, 232, 360, 224, 220, 240, 316, 240, 200, 288, 252, 128]

def ENf (k : ℕ) : ℕ := ENl.getD (k - 1) 0

/-- The certificate's error table: E(k) for k ≤ 128 (and 0 beyond, where Emix uses divisors). -/
noncomputable def ETAB (k : ℕ) : ℚ := if k ≤ 128 then (ENf k : ℚ) / k else 0

/-- number of j < t with p j -/
def cntA (p : ℕ → Bool) (t : ℕ) : ℕ := Nat.rec 0 (fun j acc => Nat.add acc (cond (p j) 1 0)) t

lemma cntA_eq (p : ℕ → Bool) (t : ℕ) : cntA p t = ((range t).filter (fun j => p j = true)).card := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : cntA p (t + 1) = cntA p t + cond (p t) 1 0 := rfl
    rw [h, ih, range_add_one, filter_insert]
    cases hp : p t
    · simp
    · rw [if_pos rfl, card_insert_of_notMem (by simp)]; rfl

/-- totient, kernel-friendly -/
def totA (k : ℕ) : ℕ := cntA (fun j => Nat.beq (Nat.gcd k j) 1) k

lemma totA_eq (k : ℕ) : totA k = Nat.totient k := by
  rw [totA, cntA_eq, Nat.totient]
  congr 1
  ext j
  simp [Nat.Coprime, Nat.beq_eq]

/-- one start s: lengths L, L+1, ... with c = number of units in [s, s+L) -/
def blkA (k ph N s : ℕ) (f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun L c => Nat.ble (Nat.mul (Nat.add L 1) ph) (Nat.add N (Nat.mul c k)))
    (fun _ r L c => Nat.ble (Nat.mul (Nat.add L 1) ph) (Nat.add N (Nat.mul c k)) &&
      (fun c' => Nat.ble (Nat.mul c' k) (Nat.add N (Nat.mul L ph)) && r (Nat.add L 1) c')
        (Nat.add c (cond (Nat.beq (Nat.gcd (Nat.add s L) k) 1) 1 0))) f

/-- all starts s < k -/
def allSA (k ph N : ℕ) : Bool := Nat.rec true (fun s r => r && blkA k ph N s k 0 0) k

/-- all k in (k0, k0 + t] -/
def allKA (k0 t : ℕ) : Bool :=
  Nat.rec true (fun j r => r && allSA (k0 + j + 1) (totA (k0 + j + 1)) (ENf (k0 + j + 1))) t

set_option maxRecDepth 100000 in
theorem blk_lo_A : allKA 0 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk_hi_A : allKA 64 64 = true := by decide +kernel

lemma allKA_spec {k0 t : ℕ} (h : allKA k0 t = true) :
    ∀ j < t, allSA (k0 + j + 1) (totA (k0 + j + 1)) (ENf (k0 + j + 1)) = true := by
  induction t with
  | zero => intro j hj; omega
  | succ t ih =>
    have e : allKA k0 (t + 1) = (allKA k0 t && allSA (k0 + t + 1) (totA (k0 + t + 1))
      (ENf (k0 + t + 1))) := rfl
    rw [e, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact ih h.1 j hj
    · subst hj; exact h.2

lemma allSA_spec {k ph N : ℕ} (h : allSA k ph N = true) : ∀ s < k, blkA k ph N s k 0 0 = true := by
  have key : ∀ t, Nat.rec (motive := fun _ => Bool) true (fun s r => r && blkA k ph N s k 0 0) t = true →
      ∀ s < t, blkA k ph N s k 0 0 = true := by
    intro t
    induction t with
    | zero => intro _ s hs; omega
    | succ t ih =>
      intro ht s hs
      have e : Nat.rec (motive := fun _ => Bool) true (fun s r => r && blkA k ph N s k 0 0) (t + 1) =
        (Nat.rec (motive := fun _ => Bool) true (fun s r => r && blkA k ph N s k 0 0) t &&
          blkA k ph N t k 0 0) := rfl
      rw [e, Bool.and_eq_true] at ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · exact ih ht.1 s hs
      · subst hs; exact ht.2
  exact key k h

/-- units of `k` in `[s, s + L)` -/
def cuA (k s L : ℕ) : ℕ := ((Ico s (s + L)).filter (fun j => Nat.gcd j k = 1)).card

lemma cuA_succ (k s L : ℕ) :
    cuA k s (L + 1) = cuA k s L + cond (Nat.beq (Nat.gcd (s + L) k) 1) 1 0 := by
  unfold cuA
  rw [show s + (L + 1) = s + L + 1 by omega, Nat.Ico_succ_right_eq_insert_Ico (by omega),
    filter_insert]
  by_cases hg : Nat.gcd (s + L) k = 1
  · have hb : Nat.beq (Nat.gcd (s + L) k) 1 = true := by rw [hg]; rfl
    rw [if_pos hg, card_insert_of_notMem (by simp), hb]; rfl
  · rw [if_neg hg]
    have : Nat.beq (Nat.gcd (s + L) k) 1 = false := by
      cases hb : Nat.beq (Nat.gcd (s + L) k) 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hg
    rw [this]; rfl

lemma blkA_spec (k ph N s : ℕ) : ∀ f L, blkA k ph N s f L (cuA k s L) = true →
    ∀ L', L ≤ L' → L' ≤ L + f → (L' + 1) * ph ≤ N + cuA k s L' * k ∧
      (L < L' → cuA k s L' * k ≤ N + (L' - 1) * ph) := by
  intro f
  induction f with
  | zero =>
    intro L h L' h1 h2
    have hL : L' = L := by omega
    subst hL
    exact ⟨Nat.le_of_ble_eq_true h, fun h => absurd h (lt_irrefl _)⟩
  | succ f ih =>
    intro L h L' h1 h2
    have e : blkA k ph N s (f + 1) L (cuA k s L) =
      (Nat.ble (Nat.mul (Nat.add L 1) ph) (Nat.add N (Nat.mul (cuA k s L) k)) &&
        (Nat.ble (Nat.mul (cuA k s L + cond (Nat.beq (Nat.gcd (s + L) k) 1) 1 0) k)
          (Nat.add N (Nat.mul L ph)) &&
          blkA k ph N s f (L + 1) (cuA k s L + cond (Nat.beq (Nat.gcd (s + L) k) 1) 1 0))) := rfl
    rw [e, ← cuA_succ, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h0, h3, h4⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with hL | hL
    · subst hL
      exact ⟨Nat.le_of_ble_eq_true h0, fun h => absurd h (lt_irrefl _)⟩
    · have := ih (L + 1) h4 L' hL (by omega)
      refine ⟨this.1, fun _ => ?_⟩
      rcases Nat.eq_or_lt_of_le (show L + 1 ≤ L' from hL) with hL' | hL'
      · subst hL'
        simpa using Nat.le_of_ble_eq_true h3
      · exact this.2 hL'

lemma fq_natCast (k : ℕ) : fq (k : ℤ) = (Nat.totient k : ℚ) / k := by
  unfold fq
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg (by exact_mod_cast hk), Int.natAbs_natCast]

lemma blockOK_of_nat {k N : ℕ} (hk : 1 ≤ k)
    (h : ∀ s < k, ∀ L ≤ k, (L + 1) * Nat.totient k ≤ N + cuA k s L * k ∧
      (1 ≤ L → cuA k s L * k ≤ N + (L - 1) * Nat.totient k)) :
    blockOK k ((N : ℚ) / k) := by
  intro s hs L hL
  obtain ⟨h1, h2⟩ := h s hs L hL
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  simp only
  rw [fq_natCast]
  change (1 ≤ L → (cuA k s L : ℚ) - ((L : ℚ) - 1) * ((Nat.totient k : ℚ) / k) ≤ N / k) ∧
    (((L : ℚ) + 1) * ((Nat.totient k : ℚ) / k) - (cuA k s L : ℚ) ≤ N / k)
  constructor
  · intro hL1
    have := h2 hL1
    have hc : ((cuA k s L * k : ℕ) : ℚ) ≤ ((N + (L - 1) * Nat.totient k : ℕ) : ℚ) := by
      exact_mod_cast this
    push_cast [Nat.cast_sub hL1] at hc
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hinv : (k : ℚ) * (k : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hkq.ne'
    nlinarith [inv_pos.mpr hkq]
  · have hc : (((L + 1) * Nat.totient k : ℕ) : ℚ) ≤ ((N + cuA k s L * k : ℕ) : ℚ) := by
      exact_mod_cast h1
    push_cast at hc
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hinv : (k : ℚ) * (k : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hkq.ne'
    nlinarith [inv_pos.mpr hkq]

theorem ETAB_ok : ∀ k, 1 ≤ k → k ≤ 128 → blockOK k (ETAB k) := by
  intro k hk1 hk2
  have hall : allSA k (totA k) (ENf k) = true := by
    rcases Nat.lt_or_ge k 65 with hk | hk
    · have := allKA_spec blk_lo_A (k - 1) (by omega)
      rwa [show 0 + (k - 1) + 1 = k by omega] at this
    · have := allKA_spec blk_hi_A (k - 65) (by omega)
      rwa [show 64 + (k - 65) + 1 = k by omega] at this
  unfold ETAB
  rw [if_pos hk2]
  apply blockOK_of_nat hk1
  intro s hs L hL
  have hb := allSA_spec hall s hs
  have hc0 : cuA k s 0 = 0 := by simp [cuA]
  have hb' : blkA k (totA k) (ENf k) s k 0 (cuA k s 0) = true := by rw [hc0]; exact hb
  have := blkA_spec k (totA k) (ENf k) s k 0 hb' L (Nat.zero_le _) (by omega)
  rw [totA_eq] at this
  exact ⟨this.1, fun h => this.2 (by omega)⟩

end OMA.P1909

-- Lane A part A2

-- arxiv-1909.01306-c2, lane A, part 2: integer-scaled prefix tables for the certificate
namespace OMA.P1909

open Finset

/-- scale -/
def SA : ℕ := 1099511627776

/-- `⌊S φ(k)/k⌋` -/
def flA (k : ℕ) : ℕ := Nat.div (Nat.mul SA (totA k)) k

/-- `⌊S φ(k)/k⌋ + 1`, and 0 at 0 -/
def fuA (k : ℕ) : ℕ := cond (Nat.beq k 0) 0 (Nat.add (flA k) 1)

/-- number of divisors, kernel-friendly -/
def tauA (k : ℕ) : ℕ := cntA (fun d => !(Nat.beq d 0) && Nat.beq (k % d) 0) (k + 1)

/-- upper bound for `S · Emix ETAB 128 k` -/
def EuA (k : ℕ) : ℕ :=
  cond (Nat.beq k 0) 0 (cond (Nat.ble k 128) (Nat.div (Nat.sub (Nat.add (Nat.mul SA (ENf k)) k) 1) k)
    (Nat.mul SA (tauA k)))

/-- table builder: entry t is `(Rl t, Ru t, Bp t)` -/
def genA (f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) :=
  Nat.rec (fun _ _ _ _ _ _ => [])
    (fun _ r t pl pu rl ru bb => (rl, ru, bb) ::
      r (Nat.add t 1) (Nat.add pl (flA (Nat.add t 1))) (Nat.add pu (fuA (Nat.add t 1)))
        (Nat.add rl pl) (Nat.add ru pu) (Nat.add bb (EuA t))) f

def TLA : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (0, 0, 0), (1099511627776, 1099511627777, 1099511627776), (2748779069440, 2748779069443, 2199023255552), (5131054262954, 5131054262960, 3665038759254), (8063085270356, 8063085270366, 4764550387030), (11874725579978, 11874725579993, 6523768991472), (16052869765525, 16052869765546, 7989784495174), (21173452489165, 21173452489193, 9874661571362), (26843791026693, 26843791026729, 10974173199138), (33247137316071, 33247137316116, 12440188702840), (40090288256559, 40090288256614, 14199407307282), (47932995222297, 47932995222363, 16198519357784), (56142206063960, 56142206064038, 17664534861486), (65366350715877, 65366350715968, 19694402481996), (75061714636840, 75061714636945, 21579279558184), (85343484759283, 85343484759403, 23631701263366), (96175010695614, 96175010695750, 24731212891142), (108041371105145, 108041371105298, 26800881837544), (120274235390601, 120274235390772, 28266897341246), (133548742270792, 133548742270982, 30350182530717), (147263053802093, 147263053802303, 32109401135159), (161605657692123, 161605657692354, 34622570570076), (176448039594778, 176448039595031, 36621682620578), (192342128271827, 192342128272103, 38725096169367), (208602720824801, 208602720825101, 40191111673069), (225742922679995, 225742922680320, 41950330277511), (243390591440316, 243390591440667, 43980197898021), (261771267952487, 261771267952865, 45446213401723), (280623163733704, 280623163734110, 47331090477911), (300536656948635, 300536656949070, 49454285345341), (320743353264306, 320743353264771, 51506707050523), (342014093090727, 342014093091223, 53634794072025), (363834588731036, 363834588731564, 54734305699801), (386321455054845, 386321455055406, 57266514297104), (409325738615254, 409325738615849, 59336183243506), (433083973006137, 433083973006767, 62100669621915), (457208711272945, 457208711273611, 63566685125617), (482403244637048, 482403244637751, 65706275320209), (508118599298518, 508118599299259, 67789560509680), (534510576500157, 534510576500937, 70496050670360), (561342358352906, 561342358353726, 72255269274802), (589246834476655, 589246834477516, 74400657816804), (617465456779768, 617465456780671, 76913827251721), (646758020672801, 646758020673747, 79061710431563), (676550362578459, 676550362579449, 81060822482065), (706929110685597, 706929110686632, 83113244187247), (737833712179932, 737833712181013, 85216657736036), (769814431437622, 769814431438750, 87368893262747), (802161654571237, 802161654572413, 88834908766449), (835451316242945, 835451316244170, 90719785842637), (869180782565763, 869180782567038, 92479004447079), (903600138537381, 903600138538707, 95152326836182), (938526961414126, 938526961415504, 97182194456692), (974532550416236, 974532550417667, 99339726707423), (1010904643294271, 1010904643295756, 100805742211125), (1048076380992506, 1048076380994046, 104004321491928), (1085719337959787, 1085719337961383, 105889198568116), (1124056723323558, 1124056723325211, 108666912154077), (1162924907404186, 1162924907405897, 110790107021507), (1202873967322288, 1202873967324058, 112951858696457), (1243116230341130, 1243116230342960, 115004280401639), (1284439980206964, 1284439980208855, 117167254095625), (1326295751828173, 1326295751830126, 119295341117127), (1368779815808111, 1368779815810127, 121808510552044), (1411813635601937, 1411813635604017, 122908022179820), (1455659402443966, 1455659402446111, 125885161356568), (1499838354627745, 1499838354629956, 128417369953871), (1545100407817989, 1545100407820267, 130583571966803), (1590879878244833, 1590879878247179, 132653240913205), (1637360486521273, 1637360486523688, 135394052507082), (1684218070212950, 1684218070215435, 138158538885491), (1732159679453138, 1732159679455694, 140326589982515), (1780467792569251, 1780467792571879, 141792605486217), (1829860355510019, 1829860355512720, 143961505135529), (1879787815999434, 1879787816002209, 146101095330121), (1930301682690329, 1930301682693179, 148153517035303), (1981336370678591, 1981336370681517, 150236802224774), (2033227820974210, 2033227820977213, 153349705274842), (2085457582539913, 2085457582542994, 156056195435522), (2138772937864685, 2138772937867845, 158227382953662), (2192528097840567, 2192528097843807, 159986601558104), (2247016265568299, 2247016265571620, 161452617061806), (2302040780431531, 2302040780434934, 163598005603808), (2358151559794493, 2358151559797979, 165770534603270), (2414576485336819, 2414576485340389, 168283704038187), (2471829278457705, 2471829278461360, 171491690905110), (2529619042373551, 2529619042377292, 173639574084952), (2588116537911873, 2588116537915701, 176419948316110), (2647113811462820, 2647113811466736, 178419060366612), (2707198242578309, 2707198242582314, 180593375495698), (2767575876794538, 2767575876798633, 182645797200880), (2828823454276699, 2828823454280885, 185956414629569), (2890596885146057, 2890596885150335, 188059828178358), (2953079678355915, 2953079678360286, 190897277540361), (3016100530447450, 3016100530451915, 193049513067072), (3079954696614773, 3079954696619333, 196104998011629), (3144175366658021, 3144175366662677, 197571013515331), (3209484213157624, 3209484213162377, 199747366428043), (3275264278926273, 3275264278931124, 201632243504231), (3341710715378422, 3341710715383372, 204164452101534), (3408596956481681, 3408596956486731, 205923670705976), (3476571822958975, 3476571822964126, 208100921454048), (3544891634260669, 3544891634265922, 210774243843151), (3614300282319966, 3614300282325322, 212951917358358), (3684216397284390, 3684216397289850, 214981784978868), (3754635146135797, 3754635146141362, 218311734480133), (3825593278049886, 3825593278055557, 220469266730864), (3897640645782145, 3897640645787923, 222647738367206), (3970054517390329, 3970054517396215, 224113753870908), (4043557813363648, 4043557813369643, 226292602601180), (4117460931747067, 4117460931753172, 229491181881983), (4192077246862016, 4192077246868232, 232343968808105), (4267164781246011, 4267164781252339, 234228845884293), (4343342097066385, 4343342097072826, 236408408757053), (4419866627085004, 4419866627091559, 239186122343014), (4497232522523138, 4497232522529808, 242398608490256), (4575129216678129, 4575129216684915, 244521803357686), (4653702533373289, 4653702533380192, 247228293518366), (4732816287987186, 4732816287994207, 249390045193316), (4812817043578112, 4812817043585252, 252716298857177), (4893111002269778, 4893111002277038, 254768720562359), (4974404516986694, 4974404516994075, 256767832612861), (5056238775127106, 5056238775134609, 258930806306847), (5138788162781518, 5138788162789144, 261755567887150), (5221869572191305, 5221869572199055, 263883654908652), (5305830590903312, 5305830590911187, 265642873513094), (5390105755794683, 5390105755802684, 268156042948011), (5475471774741957, 5475471774750085, 270337751059819), (5561387549503119, 5561387549511375, 271437262687595), (5648019285324228, 5648019285332613, 275835309198699), (5735056994669438, 5735056994677953, 284631402220907), (5823185822423891, 5823185822432537, 286830425476459), (5911647835520094, 5911647835528872, 300024565009771), (6001002685126069, 6001002685134980, 304422611520875), (6090899085235276, 6090899085244321, 308820658031979), (6181381891545963, 6181381891555143, 317616751054187), (6272382115093250, 6272382115102566, 326412844076395), (6364473824635993, 6364473824645446, 328611867331947), (6456916103103534, 6456916103113125, 337407960354155), (6550449983043255, 6550449983052985, 339606983609707), (6644360838398213, 6644360838408083, 352801123143019), (6738989105595407, 6738989105605418, 357199169654123), (6834159385566856, 6834159385577009, 361597216165227), (6930252332638536, 6930252332648832, 365995262676331), (7026711783586141, 7026711783596581, 382487937092971), (7124020512480717, 7124020512491302, 386885983604075), (7221871466287620, 7221871466298351, 391284030115179), (7320350712453252, 7320350712464130, 397881099881835), (7419364856167531, 7419364856178557, 404478169648491), (7519471132236916, 7519471132248091, 406677192904043), (7619870611407041, 7619870611418366, 419871332437355), (7721362320670983, 7721362320682459, 422070355692907), (7823374851232292, 7823374851243920, 430866448715115), (7926077271442401, 7926077271454182, 437463518481771), (8029208072806188, 8029208072818123, 446259611503979), (8133190108978575, 8133190108990665, 450657658015083), (8237510456421046, 8237510456433292, 463851797548395), (8342923312232517, 8342923312244920, 466050820803947), (8448878964923522, 8448878964936083, 470448867315051), (8555553795031437, 8555553795044157, 474846913826155), (8662668429790462, 8662668429803342, 488041053359467), (8770684527498967, 8770684527512008, 492439099870571), (8879067129083397, 8879067129096600, 503434216148331), (8988542496825493, 8988542496838859, 505633239403883), (9098554211703089, 9098554211716619, 512230309170539), (9209099023127485, 9209099023141180, 521026402192747), (9320186966801746, 9320186966815607, 525424448703851), (9432367838201820, 9432367838215848, 527623471959403), (9544862855781258, 9544862855795454, 545215658003819), (9658372807170950, 9658372807185315, 548514192887147), (9772296692349922, 9772296692364457, 557310285909355), (9886915005925384, 9886915005940090, 563907355676011), (10002070290295806, 10002070290310684, 570504425442667), (10118318730735461, 10118318730750512, 572703448698219), (10234921036986354, 10234921037001579, 581499541720427), (10352277294067721, 10352277294083121, 588096611487083), (10470133329161713, 10470133329177289, 599091727764843), (10588709948147354, 10588709948163107, 603489774275947), (10707830145915266, 10707830145931197, 607887820787051), (10828043712787893, 10828043712804003, 610086844042603), (10948550482761260, 10948550482777550, 629878053342571), (11070150689712525, 11070150689728996, 632077076598123), (11192185868296756, 11192185868313409, 640873169620331), (11314942038112315, 11314942038129151, 645271216131435), (11438224061315071, 11438224061332091, 654067309153643), (11562361920595663, 11562361920612868, 658465355664747), (11686854461046505, 11686854461063896, 667261448686955), (11812287760109347, 11812287760126925, 671659495198059), (11938259118053866, 11938259118071632, 678256564964715), (12064858768357114, 12064858768375069, 687052657986923), (12191875075698256, 12191875075716401, 695848751009131), (12319985138061792, 12319985138080128, 698047774264683), (12448461704301253, 12448461704319781, 713440937053547), (12578032085217050, 12578032085235771, 715639960309099), (12708146554361024, 12708146554379939, 720038006820203), (12838802321537133, 12838802321556243, 728834099842411), (12969929307982288, 12969929308001594, 738729704492395), (13102150224777920, 13102150224797423, 740928727747947), (13234704326915302, 13234704326935003, 754122867281259), (13368352415496400, 13368352415516300, 756321890536811), (13502440308728608, 13502440308748708, 769516030070123), (13637250269298459, 13637250269318760, 773914076581227), (13772604542555327, 13772604542575830, 778312123092331), (13908868756469664, 13908868756490370, 782710169603435), (14045477915208401, 14045477915229311, 795904309136747), (14182945229363938, 14182945229385053, 800302355647851), (14320956961898276, 14320956961919597, 804700402158955), (14459669832282210, 14459669832303738, 811297471925611), (14598890169571271, 14598890169593007, 822292588203371), (14739057454673727, 14739057454695672, 826690634714475), (14879476056719674, 14879476056741829, 844282820758891), (15020988959437815, 15020988959460181, 846481844014443), (15163041245218638, 15163041245241216, 853078913781099), (15305816214698468, 15305816214721259, 857476960292203), (15449135802087383, 15449135802110388, 861875006803307), (15593314542748234, 15593314542771454, 866273053314411), (15737859787285010, 15737859787308446, 883865239358827), (15883317069116715, 15883317069140368, 888263285869931), (16029319063130987, 16029319063154858, 892661332381035), (16176044023695029, 16176044023719119, 897059378892139), (16323168806669171, 16323168806693481, 910253518425451), (16471248821464729, 16471248821489260, 914651564936555), (16619685434626052, 16619685434650805, 923447657958763), (16769216628869734, 16769216628894710, 925646681214315), (16919219042382462, 16919219042407662, 938840820747627), (17069807862096670, 17069807862122095, 948736425397611), (17220941572529067, 17220941572554718, 953134471908715), (17373169950925681, 17373169950951559, 955333495164267), (17525745543520540, 17525745543546646, 968527634697579), (17679415846382355, 17679415846408690, 970726657953131), (17833506831953927, 17833506831980492, 979522750975339), (17988168992397070, 17988168992423866, 988318843997547), (18143361951557070, 18143361951584098, 997114937019755), (18299649703410821, 18299649703438082, 999313960275307), (18456275766534656, 18456275766562151, 1012508099808619), (18613762723869175, 18613762723896905, 1016906146319723), (18771790119122431, 18771790119150397, 1023503216086379), (18930541243548400, 18930541243576603, 1027901262597483), (19089735868462883, 19089735868491324, 1036697355619691), (19250025404538080, 19250025404566760, 1038896378875243), (19410608143714017, 19410608143742937, 1060886611430763), (19572285832228818, 19572285832257979, 1063085634686315), (19734463298756244, 19734463298785647, 1069682704452971), (19897373773035520, 19897373773065166, 1076279774219627), (20060824990738292, 20060824990768182, 1082876843986283), (20225030159271538, 20225030159301673, 1089473913752939), (20389592892561784, 20389592892592165, 1098270006775147), (20555117142093323, 20555117142123951, 1102668053286251), (20721173413380237, 20721173413411113, 1111464146308459), (20887953861000304, 20887953861031429, 1115862192819563), (21055174113271481, 21055174113302856, 1124658285841771), (21223489496646020, 21223489496677646, 1126857309097323), (21392119026199923, 21392119026231801, 1146648518397291), (21561704652821457, 21561704652853588, 1151046564908395), (21731835706470942, 21731835706503327, 1155444611419499), (21902518671839467, 21902518671872107, 1164240704441707), (22073751393021880, 22073751393054776, 1174136309091691), (22246079347576708, 22246079347609861, 1176335332347243), (22418765282661509, 22418765282694920, 1185131425369451), (22592368184972563, 22592368185006233, 1189529471880555), (22766377060807718, 22766377060841648, 1202723611413867), (22941093668265349, 22941093668299540, 1209320681180523), (23116355834927601, 23116355834962054, 1213718727691627), (23292713332565051, 23292713332599767, 1215917750947179), (23469404015544251, 23469404015579231, 1233509936991595), (23646957711423743, 23646957711458988, 1237907983502699), (23824957825558121, 23824957825593632, 1246704076524907), (24003682711402194, 24003682711437972, 1251102123036011), (24182949147749499, 24182949147785545, 1257699192802667), (24363311008320759, 24363311008357074, 1259898216058219), (24543966071992759, 24543966072029344, 1277490402102635), (24725716590054056, 24725716590090912, 1279689425358187), (24907984525351953, 24907984525389081, 1290684541635947), (25090832422827138, 25090832422864539, 1299480634658155), (25274226063300051, 25274226063337726, 1303878681169259), (25458419348593164, 25458419348631114, 1310475750935915), (25642963202811075, 25642963202849301, 1323669890469227), (25828602599300705, 25828602599339208, 1325868913724779), (26014787796526425, 26014787796565206, 1330266960235883), (26201682356092645, 26201682356131705, 1336864030002539), (26388953891074102, 26388953891113442, 1354456216046955), (26577321024830567, 26577321024870188, 1356655239302507), (26766046864508150, 26766046864548053, 1365451332324715), (26955868330613410, 26955868330653596, 1367650355580267), (27146231809492925, 27146231809533395, 1374247425346923), (27337150831089632, 27337150831130387, 1383043518369131), (27528531186236454, 27528531186277495, 1391839611391339), (27720830993615562, 27720830993656890, 1396237657902443), (27913497304870595, 27913497304912211, 1416028867202411), (28107198450598828, 28107198450640733, 1419327402085739), (28301324235300546, 28301324235342741, 1428123495107947), (28496175470973167, 28496175471015653, 1432521541619051), (28691568931558115, 28691568931600893, 1439118611385707), (28888058151171426, 28888058151214497, 1441317634641259), (29084861516964101, 29084861517007466, 1454511774174571), (29282529583426755, 29282529583470415, 1458909820685675), (29480732547438056, 29480732547482012, 1467705913707883), (29679601882132857, 29679601882177110, 1476502006730091), (29879017283005211, 29879017283049762, 1480900053241195), (30079403490130852, 30079403490175702, 1485298099752299), (30280082900357233, 30280082900402383, 1505089309052267), (30481682831946403, 30481682831991854, 1509487355563371), (30683828878582481, 30683828878628234, 1513885402074475), (30886700675467916, 30886700675513972, 1518283448585579), (31090093293650718, 31090093293697078, 1529278564863339), (31294351101311114, 31294351101357779, 1533676611374443), (31498953853795910, 31498953853842881, 1546870750907755), (31704652536437381, 31704652536484659, 1549069774163307), (31910779600232530, 31910779600280116, 1562263913696619), (32117632555199414, 32117632555247309, 1566661960207723), (32324911127570598, 32324911127618803, 1575458053229931), (32533285676162394, 32533285676210910, 1577657076485483), (32741998536024274, 32741998536073102, 1595249262529899), (32951807394697227, 32951807394746368, 1597448285785451), (33162162507554680, 33162162507604135, 1601846332296555), (33373020254299116, 33373020254348886, 1615040471829867), (33584420797923086, 33584420797973172, 1621637541596523), (33796917384683892, 33796917384734295, 1623836564852075), (34009773560153153, 34009773560203874, 1632632657874283), (34223594824198518, 34223594824249558, 1637030704385387), (34437855892894993, 34437855892946353, 1652423867174251), (34652843118803581, 34652843118855262, 1656821913685355), (34868281076186909, 34868281076238912, 1665618006707563), (35084699403071164, 35084699403123490, 1670016053218667), (35301484233831344, 35301484233883994, 1686508727635307), (35519081011639727, 35519081011692702, 1693105797401963), (35737224172526943, 35737224172580244, 1697503843913067), (35956093616324249, 35956093616377877, 1701901890424171), (36175499407257055, 36175499407311011, 1710697983446379), (36395827584844165, 36395827584898450, 1715096029957483), (36616422310704675, 36616422310759290, 1732688216001899), (36838113226405565, 36838113226460511, 1734887239257451), (37060347274356320, 37060347274411598, 1741484309024107), (37283294519038605, 37283294519094216, 1748081378790763), (37506788227583796, 37506788227639741, 1752479425301867), (37731148416934159, 37731148416990439, 1756877471812971), (37955822752463886, 37955822752520502, 1778867704368491), (38181593336975609, 38181593337032562, 1781066727624043), (38407871388392459, 38407871388449750, 1787663797390699), (38634875960766895, 38634875960824525, 1792061843901803), (38862294466930611, 38862294466988581, 1805255983435115), (39090680285376827, 39090680285435138, 1809654029946219), (39319413318021288, 39319413318079941, 1822848169479531), (39549088789203842, 39549088789262838, 1827246215990635), (39779301231181356, 39779301231240696, 1836042309012843), (40010074583438547, 40010074583498232, 1844838402035051), (40241394513730354, 40241394513790385, 1849236448546155), (40473810787028531, 40473810787088909, 1851435471801707), (40706580926137946, 40706580926198672, 1864629611335019), (40940447426412020, 40940447426473095, 1866828634590571), (41174690902101331, 41174690902162756, 1880022774123883), (41409611000330811, 41409611000392587, 1888818867146091), (41645030876572916, 41645030876635044, 1902013006679403), (41881547149678978, 41881547149741459, 1904212029934955), (42118423714730864, 42118423714793699, 1913008122957163), (42356167500221559, 42356167500284749, 1917406169468267), (42594454864494525, 42594454864558071, 1924003239234923), (42833333562752177, 42833333562816080, 1932799332257131), (43072758945562186, 43072758945626447, 1937197378768235), (43313280777293486, 43313280777358106, 1939396402023787), (43554095812125526, 43554095812190506, 1965784681090411), (43795952489552301, 43795952489617642, 1969083215973739), (44038355885468025, 44038355885533728, 1973481262484843), (44281425652067249, 44281425652133315, 1980078332251499), (44524930390299439, 44524930390365869, 1993272471784811), (44769302688391353, 44769302688458148, 1997670518295915), (45014035482098931, 45014035482166092, 2006466611318123), (45259864791489795, 45259864791557323, 2008665634573675), (45506219954267856, 45506219954335752, 2019660750851435), (45753290246559917, 45753290246628182, 2026257820618091), (46000788456890896, 46000788456959531, 2035053913640299), (46249211323900759, 46249211323969765, 2039451960151403), (46497988872080872, 46497988872150250, 2052646099684715), (46747862984136407, 46747862984206158, 2054845122940267), (46998207475497942, 46998207475568067, 2063641215962475), (47249138373060957, 47249138373131457, 2072437308984683), (47500607329505649, 47500607329576525, 2081233402006891), (47753056222043000, 47753056222114253, 2085631448517995), (48005819260759715, 48005819260831346, 2103223634562411), (48259678910018116, 48259678910090126, 2105422657817963), (48513955216314411, 48513955216386801, 2118616797351275), (48768958758647975, 48768958758720746, 2123014843862379), (49024509178492736, 49024509178565889, 2127412890373483), (49281156239177733, 49281156239251269, 2129611913629035), (49538169803738655, 49538169803812575, 2147204099673451), (49795868778145463, 49795868778219768, 2156000192695659), (50054114659890439, 50054114659965130, 2160398239206763), (50313076502695362, 50313076502770440, 2166995308973419), (50572582433728462, 50572582433803928, 2173592378740075), (50833185049881297, 50833185049957152, 2175791401995627), (51094058315050199, 51094058315126444, 2193383588040043), (51355921421889119, 51355921421965755, 2197781634551147), (51618255747997085, 51618255748074113, 2210975774084459), (51881317486377879, 51881317486455300, 2215373820595563), (52144926189933911, 52144926190011726, 2219771867106667), (52409403368497198, 52409403368575408, 2224169913617771), (52674213732402235, 52674213732480841, 2243961122917739), (52940120838384348, 52940120838463351, 2246160146173291), (53206574937588319, 53206574937667720, 2250558192684395), (53473624261132138, 53473624261211938, 2259354285706603), (53741113389327067, 53741113389407267, 2275846960123243), (54009699287225513, 54009699287306114, 2278045983378795), (54278646218792780, 54278646218873783, 2286842076401003), (54548575344369970, 54548575344451376, 2291240122912107), (54819048782634177, 54819048782715987, 2297837192678763), (55090108627099864, 55090108627182079, 2308832308956523), (55361623441894285, 55361623441976906, 2317628401978731), (55634110797686247, 55634110797769275, 2322026448489835), (55906943098302609, 55906943098386045, 2339618634534251), (56180872222254258, 56180872222338103, 2341817657789803), (56455230423914307, 56455230423998562, 2350613750812011), (56730316282904660, 56730316282989326, 2355011797323115), (57005946560273814, 57005946560358892, 2361608867089771), (57282503302646517, 57282503302732008, 2366006913600875), (57559410613944018, 57559410614029923, 2379201053134187), (57837186936841303, 57837186936927623, 2383599099645291), (58115470726643715, 58115470726730451, 2396793239178603), (58394482250760913, 58394482250848066, 2401191285689707), (58673967248784808, 58673967248872379, 2409987378711915), (58954549134303715, 58954549134391705, 2412186401967467), (59235382336766113, 59235382336854523, 2438574681034091), (59517312439189712, 59517312439278543, 2440773704289643), (59799789691949408, 59799789692038661, 2445171750800747), (60082984356551340, 60082984356641016, 2451768820567403), (60366718404215954, 60366718404306054, 2460564913589611), (60651280319459128, 60651280319549653, 2467161983356267), (60936203576551805, 60936203576642756, 2475958076378475), (61222053822370475, 61222053822461853, 2480356122889579), (61508448686098230, 61508448686190036, 2486953192656235), (61795458661226139, 61795458661318374, 2495749285678443), (62082898212990016, 62082898213082681, 2504545378700651), (62371434725310606, 62371434725403702, 2506744401956203), (62660337741507121, 62660337741600649, 2528734634511723), (62950337730043588, 62950337730137549, 2530933657767275), (63240793737227519, 63240793737321914, 2539729750789483), (63531815929709431, 63531815929804261, 2548525843811691), (63823382834373910, 63823382834469176, 2555122913578347), (64115946092824657, 64115946092920360, 2559520960089451), (64408870834550289, 64408870834646430, 2568317053111659), (64702892583321401, 64702892583417981, 2570516076367211), (64997314154502613, 64997314154599633, 2588108262411627), (65292364018042554, 65292364018140015, 2598003867061611), (65587891497493203, 65587891497591106, 2606799960083819), (65884516006604070, 65884516006702416, 2608998983339371), (66181497114080702, 66181497114179492, 2622193122872683), (66479347947608968, 66479347947708203, 2626591169383787), (66777746071678413, 66777746071778094, 2630989215894891), (67076872283984595, 67076872284084723, 2635387262405995), (67376469715559823, 67376469715660399, 2650780425194859), (67677164209961874, 67677164210062899, 2652979448450411), (67978151907464665, 67978151907566140, 2672770657750379), (68280114781577456, 68280114781679382, 2677168704261483), (68582622546408436, 68582622546510814, 2683765774028139), (68885858464635294, 68885858464738125, 2688163820539243), (69189641716844260, 69189641716947545, 2692561867050347), (69494120923665972, 69494120923769712, 2701357960072555), (69798947344685929, 69798947344790125, 2718950146116971), (70104870871400122, 70104870871504775, 2721149169372523), (70411341753247793, 70411341753352904, 2725547215883627), (70718502524744264, 70718502524849834, 2734343308905835), (71026083978950492, 71026083979056522, 2747537448439147), (71334762559726735, 71334762559833226, 2749736471694699), (71643726727938763, 71643726728045716, 2767328657739115), (71953788033023431, 71953788033130847, 2769527680994667), (72264380136824956, 72264380136932836, 2780522797272427), (72575539730498881, 72575539730607226, 2789318890294635), (72887246720519681, 72887246720628492, 2793716936805739), (73200050867753636, 73200050867862914, 2795915960061291), (73513193326257675, 73513193326367421, 2815707169361259), (73827264157052970, 73827264157163185, 2820105215872363), (74141765434953607, 74141765435064292, 2828901308894571), (74456995051766910, 74456995051878066, 2833299355405675), (74772765106498950, 74772765106610578, 2842095448427883), (75089511471767281, 75089511471879382, 2846493494938987), (75406619701621968, 75406619701734543, 2855289587961195), (75724561245552443, 75724561245665493, 2861886657727851), (76042946289971432, 76042946290084958, 2875080797261163), (76362050511807331, 76362050511921334, 2881677867027819), (76681702189223587, 76681702189338068, 2886075913538923), (77002451082836245, 77002451082951205, 2888274936794475), (77323493179549643, 77323493179665083, 2914663215861099), (77645522779429775, 77645522779545696, 2919061262372203), (77968099853979339, 77968099854095742, 2923459308883307), (78291277903828556, 78291277903945442, 2932255401905515), (78614955731690398, 78614955731807768, 2942151006555499), (78939504100717324, 78939504100835179, 2946549053066603), (79264418973620175, 79264418973738516, 2959743192599915), (79590431100426720, 79590431100545548, 2961942215855467), (79916983970656761, 79916983970776077, 2970738308877675), (80244265351658579, 80244265351778384, 2975136355388779), (80571923708075634, 80571923708195929, 2988330494922091), (80900679336789247, 80900679336910033, 2990529518177643), (81229792530259860, 81229792530381138, 3003723657710955), (81559904874256322, 81559904874378093, 3008121704222059), (81890497976373430, 81890497976495695, 3016917797244267), (82221624175037338, 82221624175160098, 3030111936777579), (82553282395456621, 82553282395579877, 3041107053055339), (82885869780631771, 82885869780755524, 3045505099566443), (83218819253973497, 83218819254097748, 3054301192588651), (83552866035512883, 83552866035637633, 3056500215844203), (83887352621703379, 83887352621828629, 3069694355377515), (84222567826377750, 84222567826503501, 3074092401888619), (84558330596603802, 84558330596730055, 3078490448399723), (84895190692549821, 84895190692676577, 3080689471655275), (85232364934675204, 85232364934802464, 3107077750721899), (85570410077099815, 85570410077227580, 3111475797233003), (85908933268058241, 85908933268186512, 3120271890255211), (86248133081556836, 86248133081685614, 3126868960021867), (86587878322083382, 86587878322212668, 3133466029788523), (86928720914096981, 86928720914226776, 3135665053044075), (87269839461970100, 87269839462100405, 3153257239088491), (87611887538264352, 87611887538395168, 3157655285599595), (87954485370372492, 87954485370503820, 3168650401877355), (88297777630877122, 88297777631008963, 3177446494899563), (88641617508067959, 88641617508200314, 3181844541410667), (88986328454664878, 88986328454797748, 3186242587921771), (89331397381791770, 89331397381925156, 3199436727455083), (89677444597794439, 89677444597928342, 3203834773966187), (90023950297410234, 90023950297544655, 3212630866988395), (90371184767738851, 90371184767873791, 3217028913499499), (90718825211591569, 90718825211727029, 3234621099543915), (91067563056685061, 91067563056821042, 3236820122799467), (91416654767589791, 91416654767726294, 3250014262332779), (91766843887805609, 91766843887942635, 3252213285588331), (92117578567226048, 92117578567363598, 3258810355354987), (92468815880533470, 92468815880671545, 3272004494888299), (92820600859328491, 92820600859467092, 3276402541399403), (93173387290839512, 93173387290978640, 3280800587910507), (93526506907692283, 93526506907831939, 3302790820466027), (93880678231319448, 93880678231459633, 3306089355349355), (94235281061396759, 94235281061537474, 3314885448371563), (94590604475365719, 94590604475506965, 3321482518138219), (94946374307589565, 94946374307731343, 3334676657671531), (95303134319140488, 95303134319282799, 3339074704182635), (95660256716546258, 95660256716689103, 3347870797204843), (96018250502606564, 96018250502749944, 3352268843715947), (96376785839170102, 96376785839314018, 3361064936738155), (96736050088470117, 96736050088614570, 3365462983249259), (97095862049882109, 97095862050027100, 3369861029760363), (97456530773601458, 97456530773746988, 3376458099527019), (97817492700421547, 97817492700567617, 3402846378593643), (98179552106500414, 98179552106647025, 3405045401849195), (98542159239773929, 98542159239921082, 3409443448360299), (98905495331032709, 98905495331180405, 3413841494871403), (99269348839528089, 99269348839676329, 3427035634404715), (99634073887515577, 99634073887664362, 3431433680915819), (99999088916591709, 99999088916741040, 3449025866960235), (100365201447219515, 100365201447369393, 3451224890215787), (100731859720845049, 100731859720995475, 3457821959982443), (101099238985701911, 101099238985852886, 3464419029749099), (101467018072968873, 101467018073120398, 3477613169282411), (101835802884120406, 101835802884272482, 3482011215793515), (102204938264196737, 102204938264349365, 3499603401837931), (102575004153209413, 102575004153362594, 3504001448349035), (102945617813357948, 102945617813511683, 3508399494860139), (103316802030891707, 103316802031045997, 3517195587882347), (103688532049161556, 103688532049316402, 3523792657649003), (104061359605070621, 104061359605226024, 3525991680904555), (104434541842149936, 104434541842305897, 3539185820437867), (104808715409927639, 104808715410084159, 3543583866948971), (105183265953120579, 105183265953277659, 3565574099504491), (105558443668721519, 105558443668879160, 3574370192526699), (105934169183709963, 105934169183868166, 3578768239037803), (106310992257374801, 106310992257533567, 3580967262293355), (106688174036960757, 106688174037120087, 3594161401826667), (107066227641695816, 107066227641855711, 3598559448337771), (107444829059644713, 107444829059805174, 3602957494848875), (107824058769952339, 107824058770113367, 3613952611126635), (108203830493034220, 108203830493195816, 3622748704148843), (108584699795386007, 108584699795548172, 3624947727404395), (108965846869096390, 108965846869259125, 3642539913448811), (109348091528845008, 109348091529008314, 3644738936704363), (109730797522143741, 109730797522307619, 3657933076237675), (110114232685457403, 110114232685621854, 3662331122748779), (110498127574887208, 110498127575052233, 3671127215770987), (110882863829736528, 110882863829902128, 3677724285537643), (111267966588461773, 111267966588627949, 3700814029720939), (111654166953248714, 111654166953415467, 3703013052976491), (112040884735272255, 112040884735439586, 3709610122743147), (112428331727080020, 112428331727247930, 3714008169254251), (112816203357861270, 112816203358029760, 3727202308787563), (113205006072499431, 113205006072668502, 3731600355298667), (113594171512623043, 113594171512792696, 3740396448320875), (113984317649224259, 113984317649394495, 3744794494831979), (114375006010737802, 114375006010908622, 3753590587854187), (114766235670283480, 114766235670454885, 3766784727387499), (115158013209343339, 115158013209515330, 3771182773898603), (115550888386927689, 115550888387100267, 3773381797154155), (115944077710691403, 115944077710864569, 3793173006454123), (116338275075675828, 116338275075849583, 3797571052965227), (116732904790995242, 116732904791169587, 3806367145987435), (117128263793214974, 117128263793389910, 3810765192498539), (117524157692983353, 117524157693158881, 3821760308776299), (117921149250228365, 117921149250404486, 3823959332031851), (118318473992815127, 118318473992991842, 3841551518076267), (118716508336183512, 118716508336360822, 3850347611098475), (119115088745729450, 119115088745907356, 3856944680865131), (119514398479571199, 119514398479749702, 3861342727376235), (119914193616539591, 119914193616718692, 3870138820398443), (120315086429557081, 120315086429736781, 3872337843653995)]

set_option maxRecDepth 100000 in
theorem TLA_eq : genA 601 0 0 0 0 0 0 = TLA := by decide +kernel

end OMA.P1909

-- Lane A part A3

-- arxiv-1909.01306-c2, lane A, part 3: the shape loop
namespace OMA.P1909

open Finset

/-- threshold lookup in the entries of one `m` -/
def thrA (tl : List (ℕ × ℕ × Bool × ℕ)) (b : ℕ) (pos : Bool) : ℕ :=
  ((tl.find? (fun t => Nat.beq t.2.1 b && (t.2.2.1 == pos))).map (fun t => t.2.2.2)).getD 0

def thrMA (m : ℕ) : List (ℕ × ℕ × Bool × ℕ) := thrList.filter (fun t => Nat.beq t.1 m)

def n0A (tl : List (ℕ × ℕ × Bool × ℕ)) (m b : ℕ) (pos : Bool) : ℕ :=
  cond (Nat.ble m 32) (max (m * m) (thrA tl b pos)) (Nat.mul m m)

def tightA (m b : ℕ) (pos : Bool) : Bool :=
  (Nat.beq m 2 && Nat.beq b 1) || (pos && Nat.beq m 2 && Nat.beq b 2) || (pos && Nat.beq m 3 && Nat.beq b 1)

/-- strict `x < y` -/
def ltA (x y : ℕ) : Bool := Nat.ble (Nat.add x 1) y

/-- the integer test for one shape; `em eb emb emd` are the table rows at `m, b, m + b, m - b` -/
def okA (S m b n0 : ℕ) (pos : Bool) (em eb emb emd : ℕ × ℕ × ℕ) : Bool :=
  cond pos
    (ltA (Nat.add (Nat.add (Nat.mul (Nat.mul 2 n0) emd.1) (Nat.mul (Nat.mul n0 S) (Nat.mul m b)))
        (Nat.mul (Nat.mul 2 (Nat.mul m b)) (Nat.add (Nat.add S em.2.2) eb.2.2)))
      (Nat.mul (Nat.mul 2 n0) (Nat.add eb.1 em.1)) &&
     ltA (Nat.add (Nat.mul (Nat.mul 4 n0) (Nat.add eb.2.1 em.2.1))
        (Nat.mul (Nat.mul 4 (Nat.mul m b)) (Nat.add (Nat.add S em.2.2) eb.2.2)))
      (Nat.add (Nat.mul (Nat.mul (Nat.mul 3 S) (Nat.mul m b)) n0) (Nat.mul (Nat.mul 4 n0) emd.2.1)))
    (ltA (Nat.add (Nat.add (Nat.mul (Nat.mul 2 n0) (Nat.add em.1 eb.1)) (Nat.mul (Nat.mul n0 S) (Nat.mul m b)))
        (Nat.mul (Nat.mul 2 (Nat.mul m b)) emb.2.2))
      (Nat.mul (Nat.mul 2 n0) emb.1) &&
     ltA (Nat.add (Nat.mul (Nat.mul 4 n0) emb.2.1) (Nat.mul (Nat.mul 4 (Nat.mul m b)) emb.2.2))
      (Nat.add (Nat.mul (Nat.mul (Nat.mul 3 S) (Nat.mul m b)) n0) (Nat.mul (Nat.mul 4 n0) (Nat.add em.2.1 eb.2.1))))

def shapeA (tl : List (ℕ × ℕ × Bool × ℕ)) (m b : ℕ) (em eb emb emd : ℕ × ℕ × ℕ) : Bool :=
  (tightA m b true || okA SA m b (n0A tl m b true) true em eb emb emd) &&
  (tightA m b false || okA SA m b (n0A tl m b false) false em eb emb emd)

def d0A : ℕ × ℕ × ℕ := (0, 0, 0)

/-- `b, b + 1, ...` for fixed `m`, the lists being the table from rows `b`, `m + b` and down from `m - b` -/
def loopBA (tl : List (ℕ × ℕ × Bool × ℕ)) (m : ℕ) (em : ℕ × ℕ × ℕ) (f : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) →
    List (ℕ × ℕ × ℕ) → Bool :=
  Nat.rec (fun _ _ _ _ => true)
    (fun _ r b l1 l2 l3 => shapeA tl m b em (l1.headD d0A) (l2.headD d0A) (l3.headD d0A) &&
      r (Nat.add b 1) l1.tail l2.tail l3.tail) f

def loopMA (T : List (ℕ × ℕ × ℕ)) (m0 f : ℕ) : Bool :=
  Nat.rec true (fun j r => r &&
    loopBA (thrMA (m0 + j)) (m0 + j) (T.getD (m0 + j) d0A) (m0 + j) 1 (T.drop 1) (T.drop (m0 + j + 1))
      (((T.take (m0 + j + 1)).reverse).drop 1)) f

set_option maxRecDepth 100000 in
theorem certA_1 : loopMA TLA 2 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem certA_2 : loopMA TLA 33 90 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem certA_3 : loopMA TLA 123 77 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem certA_4 : loopMA TLA 200 50 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem certA_5 : loopMA TLA 250 50 = true := by decide +kernel

end OMA.P1909

-- Lane A part A4

-- arxiv-1909.01306-c2, lane A, part 4: soundness of the table and the loops
namespace OMA.P1909

open Finset

def PlA (t : ℕ) : ℕ := ∑ k ∈ range (t + 1), flA k
def PuA (t : ℕ) : ℕ := ∑ k ∈ range (t + 1), fuA k
def RlA (t : ℕ) : ℕ := ∑ s ∈ range t, PlA s
def RuA (t : ℕ) : ℕ := ∑ s ∈ range t, PuA s
def BpA (t : ℕ) : ℕ := ∑ k ∈ range t, EuA k

lemma genA_succ (f t pl pu rl ru bb : ℕ) : genA (f + 1) t pl pu rl ru bb =
    (rl, ru, bb) :: genA f (t + 1) (pl + flA (t + 1)) (pu + fuA (t + 1)) (rl + pl) (ru + pu)
      (bb + EuA t) := rfl

lemma genA_getD : ∀ f t j, (genA f t (PlA t) (PuA t) (RlA t) (RuA t) (BpA t)).getD j d0A =
    if j < f then (RlA (t + j), RuA (t + j), BpA (t + j)) else d0A := by
  intro f
  induction f with
  | zero => intro t j; simp [genA]
  | succ f ih =>
    intro t j
    rw [genA_succ]
    have e1 : PlA t + flA (t + 1) = PlA (t + 1) := by simp [PlA, sum_range_succ _ (t + 1)]
    have e2 : PuA t + fuA (t + 1) = PuA (t + 1) := by simp [PuA, sum_range_succ _ (t + 1)]
    have e3 : RlA t + PlA t = RlA (t + 1) := by simp [RlA, sum_range_succ]
    have e4 : RuA t + PuA t = RuA (t + 1) := by simp [RuA, sum_range_succ]
    have e5 : BpA t + EuA t = BpA (t + 1) := by simp [BpA, sum_range_succ]
    rw [e1, e2, e3, e4, e5]
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getD_cons_succ, ih (t + 1) j]
      rw [show t + 1 + j = t + (j + 1) by omega]
      by_cases hj : j < f
      · rw [if_pos hj, if_pos (by omega)]
      · rw [if_neg hj, if_neg (by omega)]

lemma TLA_getD (i : ℕ) (hi : i < 601) : TLA.getD i d0A = (RlA i, RuA i, BpA i) := by
  have h0 : genA 601 0 0 0 0 0 0 = genA 601 0 (PlA 0) (PuA 0) (RlA 0) (RuA 0) (BpA 0) := by
    have a : PlA 0 = 0 := by
      show ∑ k ∈ range 1, flA k = 0
      rw [sum_range_one]; exact Nat.div_zero _
    have b : PuA 0 = 0 := by
      show ∑ k ∈ range 1, fuA k = 0
      rw [sum_range_one]; rfl
    simp [a, b, RlA, RuA, BpA]
  rw [← TLA_eq, h0, genA_getD, if_pos hi, Nat.zero_add]

set_option maxRecDepth 100000 in
lemma TLA_length : TLA.length = 601 := by decide +kernel

lemma headD_drop {α : Type*} (l : List α) (n : ℕ) (d : α) : (l.drop n).headD d = l.getD n d := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih => cases n with
    | zero => simp
    | succ n => simp

lemma getD_drop' {α : Type*} (l : List α) (m b : ℕ) (d : α) : (l.drop m).getD b d = l.getD (m + b) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

lemma loopBA_spec (tl : List (ℕ × ℕ × Bool × ℕ)) (m : ℕ) (em : ℕ × ℕ × ℕ)
    (T1 T2 T3 : List (ℕ × ℕ × ℕ)) : ∀ f b, loopBA tl m em f b (T1.drop b) (T2.drop b) (T3.drop b) = true →
    ∀ b', b ≤ b' → b' < b + f →
      shapeA tl m b' em (T1.getD b' d0A) (T2.getD b' d0A) (T3.getD b' d0A) = true := by
  intro f
  induction f with
  | zero => intro b _ b' h1 h2; omega
  | succ f ih =>
    intro b h b' h1 h2
    have e : loopBA tl m em (f + 1) b (T1.drop b) (T2.drop b) (T3.drop b) =
      (shapeA tl m b em ((T1.drop b).headD d0A) ((T2.drop b).headD d0A) ((T3.drop b).headD d0A) &&
        loopBA tl m em f (b + 1) (T1.drop b).tail (T2.drop b).tail (T3.drop b).tail) := rfl
    rw [e, Bool.and_eq_true, headD_drop, headD_drop, headD_drop, List.tail_drop, List.tail_drop,
      List.tail_drop] at h
    rcases Nat.eq_or_lt_of_le h1 with hb | hb
    · subst hb; exact h.1
    · exact ih (b + 1) h.2 b' hb (by omega)

lemma loopMA_spec (T : List (ℕ × ℕ × ℕ)) (m0 : ℕ) : ∀ f, loopMA T m0 f = true → ∀ m, m0 ≤ m → m < m0 + f →
    loopBA (thrMA m) m (T.getD m d0A) m 1 (T.drop 1) (T.drop (m + 1))
      (((T.take (m + 1)).reverse).drop 1) = true := by
  intro f
  induction f with
  | zero => intro _ m h1 h2; omega
  | succ f ih =>
    intro h m h1 h2
    have e : loopMA T m0 (f + 1) = (loopMA T m0 f &&
      loopBA (thrMA (m0 + f)) (m0 + f) (T.getD (m0 + f) d0A) (m0 + f) 1 (T.drop 1)
        (T.drop (m0 + f + 1)) (((T.take (m0 + f + 1)).reverse).drop 1)) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show m < m0 + f + 1 by omega) with hm | hm
    · exact ih h.1 m h1 hm
    · subst hm; exact h.2

lemma rev_getD (T : List (ℕ × ℕ × ℕ)) {m b : ℕ} (hb : b ≤ m) (hm : m < T.length) :
    ((T.take (m + 1)).reverse).getD b d0A = T.getD (m - b) d0A := by
  have hl : (T.take (m + 1)).length = m + 1 := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), hl,
    List.getElem?_take]
  rw [if_pos (by omega), show m + 1 - 1 - b = m - b by omega]

lemma shape_all (m b : ℕ) (h2 : 2 ≤ m) (h3 : m < 300) (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    shapeA (thrMA m) m b (RlA m, RuA m, BpA m) (RlA b, RuA b, BpA b) (RlA (m + b), RuA (m + b), BpA (m + b))
      (RlA (m - b), RuA (m - b), BpA (m - b)) = true := by
  have hL : loopBA (thrMA m) m (TLA.getD m d0A) m 1 (TLA.drop 1) (TLA.drop (m + 1))
      (((TLA.take (m + 1)).reverse).drop 1) = true := by
    rcases Nat.lt_or_ge m 33 with h | h
    · exact loopMA_spec TLA 2 31 certA_1 m h2 (by omega)
    rcases Nat.lt_or_ge m 123 with h' | h'
    · exact loopMA_spec TLA 33 90 certA_2 m h (by omega)
    rcases Nat.lt_or_ge m 200 with h'' | h''
    · exact loopMA_spec TLA 123 77 certA_3 m h' (by omega)
    rcases Nat.lt_or_ge m 250 with h''' | h'''
    · exact loopMA_spec TLA 200 50 certA_4 m h'' (by omega)
    · exact loopMA_spec TLA 250 50 certA_5 m h''' (by omega)
  have hT2 : TLA.drop (m + 1) = (TLA.drop m).drop 1 := by rw [List.drop_drop]
  rw [hT2] at hL
  have := loopBA_spec (thrMA m) m (TLA.getD m d0A) TLA (TLA.drop m) ((TLA.take (m + 1)).reverse) m 1 hL
    b hb1 (by omega)
  rw [getD_drop', rev_getD TLA hbm (by rw [TLA_length]; omega), TLA_getD m (by omega),
    TLA_getD b (by omega), TLA_getD (m + b) (by omega), TLA_getD (m - b) (by omega)] at this
  exact this

end OMA.P1909

-- Lane A part A5

-- arxiv-1909.01306-c2, lane A, part 5: from the integer test to CertProp
namespace OMA.P1909

open Finset

lemma thrA_eq (m b : ℕ) (pos : Bool) : thrA (thrMA m) b pos = thr m b pos := by
  unfold thrA thrMA thr
  rw [List.find?_filter]
  congr 2
  apply List.find?_congr
  intro x _
  simp

set_option maxRecDepth 100000 in
lemma thrList_m_le : ∀ t ∈ thrList, t.1 ≤ 32 := by decide +kernel

lemma thr_big {m : ℕ} (hm : 32 < m) (b : ℕ) (pos : Bool) : thr m b pos = 0 := by
  unfold thr
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro x hx
    have := thrList_m_le x hx
    simp only [decide_eq_true_eq, not_and]
    intro h; omega

lemma n0A_eq (m b : ℕ) (pos : Bool) : n0A (thrMA m) m b pos = max (m * m) (thr m b pos) := by
  unfold n0A
  by_cases hm : m ≤ 32
  · have : Nat.ble m 32 = true := Nat.ble_eq.mpr hm
    rw [this, thrA_eq]; rfl
  · have : Nat.ble m 32 = false := by
      cases h : Nat.ble m 32
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) hm
    rw [this, thr_big (by omega)]; simp

lemma beqA_spec (x y : ℕ) : Nat.beq x y = decide (x = y) := by
  cases h : Nat.beq x y
  · exact (decide_eq_false (Nat.ne_of_beq_eq_false h)).symm
  · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm

lemma tightA_false {m b : ℕ} {pos : Bool} (h : ¬ tight m b pos) : tightA m b pos = false := by
  unfold tight at h
  unfold tightA
  simp only [beqA_spec]
  cases pos <;> simp_all

end OMA.P1909

-- Lane A part A6

-- arxiv-1909.01306-c2, lane A, part 6: leading terms, error terms, and CERT
namespace OMA.P1909

open Finset

noncomputable def hqA (t : ℕ) : ℚ := (Nat.totient t : ℚ) / t

lemma fq_eq_hqA (k : ℤ) : fq k = hqA k.natAbs := by
  unfold fq hqA
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]

def PqA (h : ℕ → ℚ) (t : ℕ) : ℚ := ∑ k ∈ range (t + 1), h k
def RqA (h : ℕ → ℚ) (t : ℕ) : ℚ := ∑ s ∈ range t, PqA h s

lemma sum_Ico_intA (a : ℤ) (n : ℕ) (g : ℤ → ℚ) :
    ∑ k ∈ Ico a (a + n), g k = ∑ j ∈ range n, g (a + j) := by
  rw [← Finset.sum_image (s := range n) (g := fun j : ℕ => a + (j : ℤ)) (f := g)]
  · congr 1
    ext k
    simp only [mem_Ico, mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(k - a).toNat, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  · intro x _ y _ h; simpa using h

lemma inner_posA (h : ℕ → ℚ) (h0 : h 0 = 0) {i m : ℕ} (him : i < m) :
    ∑ k ∈ Ico (-(i : ℤ)) ((m : ℤ) - i), h k.natAbs = PqA h i + PqA h (m - 1 - i) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = i + 1 + t := ⟨m - 1 - i, by omega⟩
  have e : (((i + 1 + t : ℕ) : ℤ) - i) = -(i : ℤ) + ((i + 1 + t : ℕ) : ℕ) := by push_cast; ring
  rw [e, sum_Ico_intA, sum_range_add, show i + 1 + t - 1 - i = t by omega]
  congr 1
  · rw [PqA, ← sum_range_reflect (fun j => h j) (i + 1)]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    congr 1
    omega
  · rw [PqA, sum_range_succ', h0, add_zero]
    apply sum_congr rfl
    intro j _
    congr 1
    omega

lemma inner_negA (h : ℕ → ℚ) (i m : ℕ) :
    ∑ k ∈ Ioc (i : ℤ) ((m : ℤ) + i), h k.natAbs = PqA h (m + i) - PqA h i := by
  have e : Ioc (i : ℤ) ((m : ℤ) + i) = Ico ((i : ℤ) + 1) ((i : ℤ) + 1 + (m : ℕ)) := by
    ext k; simp only [mem_Ioc, mem_Ico]; omega
  rw [e, sum_Ico_intA, eq_sub_iff_add_eq, PqA, PqA, show m + i + 1 = (i + 1) + m by omega,
    sum_range_add (fun k => h k) (i + 1) m, add_comm]
  congr 1

lemma sum_posA (h : ℕ → ℚ) (h0 : h 0 = 0) {b m : ℕ} (hbm : b ≤ m) :
    ∑ i ∈ range b, ∑ k ∈ Ico (-(i : ℤ)) ((m : ℤ) - i), h k.natAbs =
      RqA h b + RqA h m - RqA h (m - b) := by
  rw [sum_congr rfl (fun i hi => inner_posA h h0 (by rw [mem_range] at hi; omega)), sum_add_distrib]
  have e2 : ∑ i ∈ range b, PqA h (m - 1 - i) = RqA h m - RqA h (m - b) := by
    obtain ⟨t, rfl⟩ : ∃ t, m = t + b := ⟨m - b, by omega⟩
    rw [RqA, RqA, sum_range_add, show t + b - b = t by omega, add_sub_cancel_left,
      ← sum_range_reflect (fun j => PqA h (t + j)) b]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    congr 1
    omega
  rw [e2]
  show RqA h b + (RqA h m - RqA h (m - b)) = _
  ring

lemma sum_negA (h : ℕ → ℚ) (b m : ℕ) :
    ∑ i ∈ range b, ∑ k ∈ Ioc (i : ℤ) ((m : ℤ) + i), h k.natAbs =
      RqA h (m + b) - RqA h m - RqA h b := by
  rw [sum_congr rfl (fun i _ => inner_negA h i m), sum_sub_distrib, RqA, RqA, RqA, sum_range_add]
  ring

lemma flA_le (t : ℕ) : (flA t : ℚ) ≤ SA * hqA t := by
  unfold flA hqA
  rw [← totA_eq]
  show ((SA * totA t / t : ℕ) : ℚ) ≤ _
  calc ((SA * totA t / t : ℕ) : ℚ) ≤ ((SA * totA t : ℕ) : ℚ) / t := Nat.cast_div_le
    _ = _ := by push_cast; ring

lemma fuA_ge (t : ℕ) : (SA : ℚ) * hqA t ≤ fuA t := by
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp [hqA]
  · have e : fuA t = flA t + 1 := by
      unfold fuA
      have : Nat.beq t 0 = false := by
        cases h : Nat.beq t 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      rw [this]; rfl
    rw [e]
    unfold flA hqA
    rw [← totA_eq]
    show (SA : ℚ) * ((totA t : ℚ) / t) ≤ ((SA * totA t / t + 1 : ℕ) : ℚ)
    have htq : (0 : ℚ) < t := by exact_mod_cast ht
    have key : SA * totA t < (SA * totA t / t + 1) * t := by
      have := Nat.lt_div_mul_add (a := SA * totA t) ht
      linarith
    have key' : ((SA * totA t : ℕ) : ℚ) < ((SA * totA t / t + 1 : ℕ) : ℚ) * t := by exact_mod_cast key
    rw [← mul_div_assoc, div_le_iff₀ htq]
    push_cast at key' ⊢
    linarith

lemma flA_zero : (flA 0 : ℚ) = 0 := by
  have : flA 0 = 0 := Nat.div_zero _
  rw [this]; simp
lemma fuA_zero : (fuA 0 : ℚ) = 0 := by
  have : fuA 0 = 0 := rfl
  rw [this]; simp

lemma RlA_cast (t : ℕ) : (RlA t : ℚ) = RqA (fun k => (flA k : ℚ)) t := by
  simp [RlA, PlA, RqA, PqA]
lemma RuA_cast (t : ℕ) : (RuA t : ℚ) = RqA (fun k => (fuA k : ℚ)) t := by
  simp [RuA, PuA, RqA, PqA]

/-- bounds for the leading term, `+` shapes -/
lemma mainA_pos {m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hbm : b ≤ m) :
    ((RlA b : ℚ) + RlA m - RlA (m - b)) ≤ SA * (m * b) * A m b true ∧
      (SA : ℚ) * (m * b) * A m b true ≤ (RuA b : ℚ) + RuA m - RuA (m - b) := by
  have hmb : ((m : ℚ) * b) ≠ 0 := by positivity
  have hA : (m : ℚ) * b * A m b true =
      ∑ i ∈ range b, ∑ k ∈ Ico (-(i : ℤ)) ((m : ℤ) - i), hqA k.natAbs := by
    rw [A, if_pos rfl, mul_div_cancel₀ _ hmb]
    simp only [fq_eq_hqA]
  have hS : (SA : ℚ) * (m * b) * A m b true =
      ∑ i ∈ range b, ∑ k ∈ Ico (-(i : ℤ)) ((m : ℤ) - i), (SA : ℚ) * hqA k.natAbs := by
    rw [mul_assoc, hA, mul_sum]
    simp only [mul_sum]
  rw [hS, RlA_cast, RlA_cast, RlA_cast, RuA_cast, RuA_cast, RuA_cast,
    ← sum_posA (fun k => (flA k : ℚ)) flA_zero hbm, ← sum_posA (fun k => (fuA k : ℚ)) fuA_zero hbm]
  constructor
  · exact sum_le_sum fun i _ => sum_le_sum fun k _ => flA_le _
  · exact sum_le_sum fun i _ => sum_le_sum fun k _ => fuA_ge _

/-- bounds for the leading term, `-` shapes -/
lemma mainA_neg {m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) :
    ((RlA (m + b) : ℚ) - RlA m - RlA b) ≤ SA * (m * b) * A m b false ∧
      (SA : ℚ) * (m * b) * A m b false ≤ (RuA (m + b) : ℚ) - RuA m - RuA b := by
  have hmb : ((m : ℚ) * b) ≠ 0 := by positivity
  have hA : (m : ℚ) * b * A m b false =
      ∑ i ∈ range b, ∑ k ∈ Ioc (i : ℤ) ((m : ℤ) + i), hqA k.natAbs := by
    rw [A, if_neg (by decide), mul_div_cancel₀ _ hmb]
    simp only [fq_eq_hqA]
  have hS : (SA : ℚ) * (m * b) * A m b false =
      ∑ i ∈ range b, ∑ k ∈ Ioc (i : ℤ) ((m : ℤ) + i), (SA : ℚ) * hqA k.natAbs := by
    rw [mul_assoc, hA, mul_sum]
    simp only [mul_sum]
  rw [hS, RlA_cast, RlA_cast, RlA_cast, RuA_cast, RuA_cast, RuA_cast,
    ← sum_negA (fun k => (flA k : ℚ)), ← sum_negA (fun k => (fuA k : ℚ))]
  constructor
  · exact sum_le_sum fun i _ => sum_le_sum fun k _ => flA_le _
  · exact sum_le_sum fun i _ => sum_le_sum fun k _ => fuA_ge _

end OMA.P1909

-- Lane A part A7

-- arxiv-1909.01306-c2, lane A, part 7: error terms and CERT
namespace OMA.P1909

open Finset

lemma tauA_eq (k : ℕ) : tauA k = (Nat.divisors k).card := by
  rw [tauA, cntA_eq]
  congr 1
  ext d
  simp only [mem_filter, mem_range, Nat.mem_divisors, Bool.and_eq_true, Bool.not_eq_true',
    beqA_spec, decide_eq_true_eq, decide_eq_false_iff_not, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h3, ?_⟩
    rintro rfl
    simp at h3; omega
  · rintro ⟨h1, h2⟩
    have hd : d ≠ 0 := by rintro rfl; simp at h1; exact h2 h1
    refine ⟨?_, hd, h1⟩
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h2) (Nat.dvd_of_mod_eq_zero h1)
    omega

lemma beq_false_of_pos {k : ℕ} (hk : 1 ≤ k) : Nat.beq k 0 = false := by
  cases h : Nat.beq k 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)

lemma EuA_small {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 128) : EuA k = (SA * ENf k + k - 1) / k := by
  unfold EuA
  rw [beq_false_of_pos hk, Nat.ble_eq_true_of_le hk2]
  rfl

lemma EuA_big {k : ℕ} (hk : 128 < k) : EuA k = SA * tauA k := by
  unfold EuA
  have : Nat.ble k 128 = false := by
    cases h : Nat.ble k 128
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
  rw [beq_false_of_pos (by omega), this]
  rfl

lemma Emix_le {k : ℕ} (hk : 1 ≤ k) : (SA : ℚ) * Emix ETAB 128 k ≤ EuA k := by
  unfold Emix
  by_cases hk2 : k ≤ 128
  · rw [if_pos hk2, ETAB, if_pos hk2, EuA_small hk hk2]
    have hkq : (0 : ℚ) < k := by exact_mod_cast hk
    set a := SA * ENf k with ha
    have key : a ≤ (a + k - 1) / k * k := by
      have h1 := Nat.div_add_mod (a + k - 1) k
      have h2 := Nat.mod_lt (a + k - 1) (show 0 < k by omega)
      rw [Nat.mul_comm] at h1
      omega
    have key' : (a : ℚ) ≤ (((a + k - 1) / k : ℕ) : ℚ) * k := by exact_mod_cast key
    rw [← mul_div_assoc, div_le_iff₀ hkq]
    have : (SA : ℚ) * (ENf k : ℚ) = (a : ℚ) := by rw [ha]; push_cast; ring
    rw [this]
    exact key'
  · rw [if_neg hk2, EuA_big (by omega), tauA_eq]
    push_cast
    exact le_refl _

lemma Emix_nonneg (k : ℕ) : 0 ≤ Emix ETAB 128 k := by
  unfold Emix ETAB
  split_ifs <;> positivity

lemma BpA_cast (t : ℕ) : (BpA t : ℚ) = ∑ k ∈ Ico 1 t, (EuA k : ℚ) := by
  rw [BpA]
  push_cast
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot ht]
    have : EuA 0 = 0 := rfl
    rw [this]; simp

lemma errsum_le (t : ℕ) : (SA : ℚ) * ∑ k ∈ Ico 1 t, Emix ETAB 128 k ≤ BpA t := by
  rw [BpA_cast, mul_sum]
  exact sum_le_sum fun k hk => Emix_le (by rw [mem_Ico] at hk; omega)

lemma errsum_nonneg (t : ℕ) : 0 ≤ ∑ k ∈ Ico 1 t, Emix ETAB 128 k :=
  sum_nonneg fun k _ => Emix_nonneg k

lemma okA_pos {S m b n0 r1 u1 e1 r2 u2 e2 r4 u4 e4 : ℕ} {E3 : ℕ × ℕ × ℕ}
    (h : okA S m b n0 true (r1, u1, e1) (r2, u2, e2) E3 (r4, u4, e4) = true) :
    2 * n0 * r4 + n0 * S * (m * b) + 2 * (m * b) * (S + e1 + e2) < 2 * n0 * (r2 + r1) ∧
    4 * n0 * (u2 + u1) + 4 * (m * b) * (S + e1 + e2) < 3 * S * (m * b) * n0 + 4 * n0 * u4 := by
  have h' : (ltA (Nat.add (Nat.add (Nat.mul (Nat.mul 2 n0) r4) (Nat.mul (Nat.mul n0 S) (Nat.mul m b)))
        (Nat.mul (Nat.mul 2 (Nat.mul m b)) (Nat.add (Nat.add S e1) e2)))
      (Nat.mul (Nat.mul 2 n0) (Nat.add r2 r1)) &&
     ltA (Nat.add (Nat.mul (Nat.mul 4 n0) (Nat.add u2 u1))
        (Nat.mul (Nat.mul 4 (Nat.mul m b)) (Nat.add (Nat.add S e1) e2)))
      (Nat.add (Nat.mul (Nat.mul (Nat.mul 3 S) (Nat.mul m b)) n0) (Nat.mul (Nat.mul 4 n0) u4))) = true := h
  rw [Bool.and_eq_true] at h'
  exact ⟨Nat.le_of_ble_eq_true h'.1, Nat.le_of_ble_eq_true h'.2⟩

lemma okA_neg {S m b n0 : ℕ} {E4 : ℕ × ℕ × ℕ} {r1 u1 e1 r2 u2 e2 r3 u3 e3 : ℕ}
    (h : okA S m b n0 false (r1, u1, e1) (r2, u2, e2) (r3, u3, e3) E4 = true) :
    2 * n0 * (r1 + r2) + n0 * S * (m * b) + 2 * (m * b) * e3 < 2 * n0 * r3 ∧
    4 * n0 * u3 + 4 * (m * b) * e3 < 3 * S * (m * b) * n0 + 4 * n0 * (u1 + u2) := by
  have h' : (ltA (Nat.add (Nat.add (Nat.mul (Nat.mul 2 n0) (Nat.add r1 r2)) (Nat.mul (Nat.mul n0 S) (Nat.mul m b)))
        (Nat.mul (Nat.mul 2 (Nat.mul m b)) e3))
      (Nat.mul (Nat.mul 2 n0) r3) &&
     ltA (Nat.add (Nat.mul (Nat.mul 4 n0) u3) (Nat.mul (Nat.mul 4 (Nat.mul m b)) e3))
      (Nat.add (Nat.mul (Nat.mul (Nat.mul 3 S) (Nat.mul m b)) n0) (Nat.mul (Nat.mul 4 n0) (Nat.add u1 u2)))) = true := h
  rw [Bool.and_eq_true] at h'
  exact ⟨Nat.le_of_ble_eq_true h'.1, Nat.le_of_ble_eq_true h'.2⟩

/-- the final step from bounds at `N0` to all `n ≥ N0` -/
lemma finishA {N0 n : ℕ} {S mb A err Lo Hi Eu : ℚ} (hS : 0 < S) (hmb : 0 < mb)
    (hLo : Lo ≤ S * mb * A) (hHi : S * mb * A ≤ Hi) (hE : S * err ≤ Eu) (herr : 0 ≤ err)
    (hN0 : 0 < N0) (hn : N0 ≤ n)
    (c1 : (N0 : ℚ) * S * mb + 2 * mb * Eu < 2 * N0 * Lo)
    (c2 : 4 * (N0 : ℚ) * Hi + 4 * mb * Eu < 3 * S * mb * N0) :
    (n : ℚ) < 2 * (n * A - err) ∧ 4 * (n * A + err) < 3 * n := by
  have hN0q : (0 : ℚ) < N0 := by exact_mod_cast hN0
  have hnq : (N0 : ℚ) ≤ n := by exact_mod_cast hn
  have hSmb : 0 < S * mb := mul_pos hS hmb
  have p1 := mul_le_mul_of_nonneg_left hLo (by positivity : (0 : ℚ) ≤ 2 * N0)
  have p2 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℚ) ≤ 2 * mb)
  have p3 := mul_le_mul_of_nonneg_left hHi (by positivity : (0 : ℚ) ≤ 4 * N0)
  have p4 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℚ) ≤ 4 * mb)
  have k1 : 0 < S * mb * (N0 * (2 * A - 1) - 2 * err) := by linarith
  have k2 : 0 < S * mb * (N0 * (3 - 4 * A) - 4 * err) := by linarith
  have k1' := (pos_iff_pos_of_mul_pos k1).mp hSmb
  have k2' := (pos_iff_pos_of_mul_pos k2).mp hSmb
  have a1 : 0 < 2 * A - 1 := by
    by_contra hc; replace hc := not_lt.mp hc
    have := mul_nonpos_of_nonneg_of_nonpos hN0q.le hc
    linarith
  have a2 : 0 < 3 - 4 * A := by
    by_contra hc; replace hc := not_lt.mp hc
    have := mul_nonpos_of_nonneg_of_nonpos hN0q.le hc
    linarith
  have q1 := mul_le_mul_of_nonneg_right hnq a1.le
  have q2 := mul_le_mul_of_nonneg_right hnq a2.le
  constructor <;> linarith

end OMA.P1909

-- Lane A part A8

namespace OMA.P1909

open Finset

theorem CERT : CertProp ETAB := by
  intro m b hm2 hm hb1 hbm pos ht n hn1 hn2
  have hs := shape_all m b hm2 hm hb1 hbm
  unfold shapeA at hs
  rw [Bool.and_eq_true] at hs
  have hN0 : max (m * m) (thr m b pos) ≤ n := max_le hn1 hn2
  have hN0pos : 0 < max (m * m) (thr m b pos) :=
    lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (le_max_left _ _)
  have hSq : (0 : ℚ) < SA := by
    have : 0 < SA := by unfold SA; norm_num
    exact_mod_cast this
  have hmbq : (0 : ℚ) < (m : ℚ) * b := by
    have : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
    positivity
  cases pos with
  | true =>
    have h1 := hs.1
    rw [tightA_false ht, Bool.false_or, n0A_eq] at h1
    obtain ⟨c1, c2⟩ := okA_pos h1
    obtain ⟨hLo, hHi⟩ := mainA_pos (m := m) (b := b) (by omega) hb1 hbm
    set N0 := max (m * m) (thr m b true)
    have hE : (SA : ℚ) * err (Emix ETAB 128) m b true ≤ (SA : ℚ) + BpA m + BpA b := by
      unfold err; rw [if_pos rfl]
      have := errsum_le m; have := errsum_le b
      linarith
    have herr : 0 ≤ err (Emix ETAB 128) m b true := by
      unfold err; rw [if_pos rfl]
      have := errsum_nonneg m; have := errsum_nonneg b
      linarith
    refine finishA hSq hmbq hLo hHi hE herr hN0pos hN0 ?_ ?_
    · have c1q : ((2 * N0 * RlA (m - b) + N0 * SA * (m * b) + 2 * (m * b) * (SA + BpA m + BpA b) : ℕ) : ℚ)
          < ((2 * N0 * (RlA b + RlA m) : ℕ) : ℚ) := by exact_mod_cast c1
      push_cast at c1q
      linarith
    · have c2q : ((4 * N0 * (RuA b + RuA m) + 4 * (m * b) * (SA + BpA m + BpA b) : ℕ) : ℚ)
          < ((3 * SA * (m * b) * N0 + 4 * N0 * RuA (m - b) : ℕ) : ℚ) := by exact_mod_cast c2
      push_cast at c2q
      linarith
  | false =>
    have h1 := hs.2
    rw [tightA_false ht, Bool.false_or, n0A_eq] at h1
    obtain ⟨c1, c2⟩ := okA_neg h1
    obtain ⟨hLo, hHi⟩ := mainA_neg (m := m) (b := b) (by omega) hb1
    set N0 := max (m * m) (thr m b false)
    have hE : (SA : ℚ) * err (Emix ETAB 128) m b false ≤ (BpA (m + b) : ℚ) := by
      unfold err; rw [if_neg (by decide)]
      exact errsum_le (m + b)
    have herr : 0 ≤ err (Emix ETAB 128) m b false := by
      unfold err; rw [if_neg (by decide)]
      exact errsum_nonneg _
    refine finishA hSq hmbq hLo hHi hE herr hN0pos hN0 ?_ ?_
    · have c1q : ((2 * N0 * (RlA m + RlA b) + N0 * SA * (m * b) + 2 * (m * b) * BpA (m + b) : ℕ) : ℚ)
          < ((2 * N0 * RlA (m + b) : ℕ) : ℚ) := by exact_mod_cast c1
      push_cast at c1q
      linarith
    · have c2q : ((4 * N0 * RuA (m + b) + 4 * (m * b) * BpA (m + b) : ℕ) : ℚ)
          < ((3 * SA * (m * b) * N0 + 4 * N0 * (RuA m + RuA b) : ℕ) : ℚ) := by exact_mod_cast c2
      push_cast at c2q
      linarith

end OMA.P1909

namespace OMA.P1909

theorem tail : TailProp := tail_L5

theorem final : ∀ a n : ℕ, 2 ≤ a → a + 2 ≤ n → Nat.Coprime a n →
    n < 2 * OMA.S_arxiv_1909_01306_c2.V a n ∧ 4 * OMA.S_arxiv_1909_01306_c2.V a n < 3 * n := by
  intro a n ha han hc
  rw [V_eq_Vrow a n (by omega) (by omega) hc]
  exact assemble_props ETAB ETAB_ok CERT DIRECT tail tightV short_vec a n ha han hc

end OMA.P1909


theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01306_c2.main := OMA.P1909.final
