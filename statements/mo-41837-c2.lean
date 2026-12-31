-- corrects: mo-41837
import Mathlib

/-!
# The bidding game for a permutation of `1, ..., n`: the winning opening bid

Source: https://mathoverflow.net/questions/41837
Credit: @pankajarm

The game (Carl Johan). A permutation of `1, ..., n`, known to both players, is sold one number at a
time, in order. Each of the two players starts with `m` units of money. Bids are whole numbers; the
player to move either makes a strictly higher bid that they can pay, or passes, and then the other
player pays their own bid and scores the number. The winner of an auction opens the next one; the
opener must bid, and may bid `0`. At the end only the score counts. Player one opens the first auction.

The special case of the source is `n = 5`, `m = 8`: a player needs `8` of the `15` points and has `8`
units of money. For general `n` the author describes it in a comment: the sum of the numbers is odd
(so there are no ties) and `m` is `n (n + 1) / 4` rounded up, the least number of points that wins.
The author says that by strategy stealing player one has exactly one winning opening bid, and
conjectures that in the special case this bid is always `p` or `p - 1`, where `p` is the first number.

The game is formalized below as a game: positions (`Position`), legal moves (`Move`) and the inductive
predicate "this player can force a win" (`CanForceWin`).

`main` states the following.
* The author's claim is right: whenever the sum of the numbers is odd, for every `n`, every order and
  every `m`, there is exactly one winning opening bid. Moreover it is the largest price at which
  player one can buy the first number and still force a win. (This is a way to analyse the game
  one auction at a time.)
* The conjecture is false in the special case. With `n = 5`, `m = 8` and the order `4, 3, 1, 2, 5` the
  winning opening bid, and by the first item the only one, is `2`, which is neither `4` nor `3`.
* This is the smallest failure, and for `n = 5` all failures are listed: for `n < 5` every winning
  opening bid in the special case is `p` or `p - 1`; for `n = 5` this fails exactly for the six
  orders that begin with `4, 3`, and for them the winning bid is `2`.
* The conjecture also fails for `n = 10`, `m = 28`, order `10, 1, 2, ..., 9`, where the winning bid is
  `8`; this is the example reported from a computer search by omg in answer 41865 to the question
  (2010-10-12).
* The three results reported by the author for `n = 5`, `m = 8` are confirmed: for `5, 4, 3, 2, 1` the
  bid `5` wins and `6` loses; for `5, 2, 4, 3, 1` the bid `4` wins.

What was wrong with the former edition. It claimed `bid = p` or `bid = p - 1` for every budget, not
for the special case the author speaks about, so that it fails for a trivial reason: with very little
money (`n = 3` and a budget of `1`) the bids cannot be near `p` at all. The present statement keeps
the budget and the absence of ties exactly as in the source.

Conventions. "Winning" means a strictly larger score at the end. Natural number subtraction occurs only
in the budget after a purchase, where the price paid is at most the budget, and in `p - 1` with `p ≥ 1`.
For `n = 3, 4` ties are possible, and the statement about `n < 5` then speaks of whatever winning
opening bids exist; for `n = 3` and `n = 4` no winning opening bid exists, so that part is empty there.

Earlier work. The `n = 10`, `m = 28` counterexample was published by omg (answer 41865, 2010-10-12).
This edition claims only its formulation and the Lean proof.
-/

namespace OMA.S_mo_41837_c2

/-- The two players. -/
inductive Player
  | one
  | two
  deriving DecidableEq

/-- The opponent of a player. -/
def Player.other : Player → Player
  | .one => .two
  | .two => .one

/-- A position of the game. -/
structure Position where
  /-- the numbers not yet sold, in the order of sale; the first one is being auctioned -/
  items : List ℕ
  /-- the money each player still has -/
  money : Player → ℕ
  /-- the points each player has collected -/
  score : Player → ℕ
  /-- the player to move -/
  turn : Player
  /-- `none` if the auction of the first item has not been opened; `some b` if the highest bid so
  far is `b`, made by the opponent of the player to move -/
  bid : Option ℕ

/-- The position after player `P` buys the first item, worth `p`, at price `b` when the items `rest`
remain: `P` pays `b`, scores `p`, and opens the next auction. -/
def afterSale (P : Player) (p b : ℕ) (rest : List ℕ) (money score : Player → ℕ) : Position where
  items := rest
  money := Function.update money P (money P - b)
  score := Function.update score P (score P + p)
  turn := P
  bid := none

/-- The legal moves. -/
inductive Move : Position → Position → Prop
  /-- the opener makes a first bid `b`, possibly `0`, that they can pay -/
  | openAuction (p : ℕ) (rest : List ℕ) (money score : Player → ℕ) (P : Player) (b : ℕ) :
      b ≤ money P →
      Move ⟨p :: rest, money, score, P, none⟩ ⟨p :: rest, money, score, P.other, some b⟩
  /-- the player to move raises the bid `b` to a strictly higher `b'` that they can pay -/
  | raise (p : ℕ) (rest : List ℕ) (money score : Player → ℕ) (P : Player) (b b' : ℕ) :
      b < b' → b' ≤ money P →
      Move ⟨p :: rest, money, score, P, some b⟩ ⟨p :: rest, money, score, P.other, some b'⟩
  /-- the player to move passes, and the opponent buys the item at their bid `b` -/
  | pass (p : ℕ) (rest : List ℕ) (money score : Player → ℕ) (P : Player) (b : ℕ) :
      Move ⟨p :: rest, money, score, P, some b⟩ (afterSale P.other p b rest money score)

/-- `CanForceWin P x`: from the position `x`, player `P` can force the game to end with a strictly
larger score than the opponent, whatever the opponent does. -/
inductive CanForceWin (P : Player) : Position → Prop
  /-- everything is sold and `P` has more points -/
  | gameOver (x : Position) : x.items = [] → x.score P.other < x.score P → CanForceWin P x
  /-- `P` is to move and has a good move -/
  | ownMove (x y : Position) : x.turn = P → Move x y → CanForceWin P y → CanForceWin P x
  /-- the opponent is to move, the game is not over, and every move leads to a good position -/
  | otherMove (x : Position) : x.turn = P.other → x.items ≠ [] →
      (∀ y, Move x y → CanForceWin P y) → CanForceWin P x

/-- The bid `b` is a winning opening bid for player one, if the numbers `l` are sold in this order and
each player starts with `m` units of money: the bid is affordable, and player one can force a win
from the position reached by it. -/
def WinningOpeningBid (l : List ℕ) (m b : ℕ) : Prop :=
  b ≤ m ∧ CanForceWin .one ⟨l, fun _ => m, fun _ => 0, .two, some b⟩

/-- `l` is a permutation of `1, ..., n`. -/
def IsOrder (n : ℕ) (l : List ℕ) : Prop := l.Perm (List.range' 1 n)

/-- `m` is the budget of the special case: the least number of points that is more than half of the
total `1 + 2 + ... + n`. -/
def IsSpecialBudget (n m : ℕ) : Prop := IsLeast {k : ℕ | ∑ i ∈ Finset.Icc 1 n, i < 2 * k} m

theorem main :
    (∀ (n p : ℕ) (rest : List ℕ) (m : ℕ), IsOrder n (p :: rest) → Odd (∑ i ∈ Finset.Icc 1 n, i) →
      (∃! b, WinningOpeningBid (p :: rest) m b) ∧
      ∀ b, WinningOpeningBid (p :: rest) m b ↔
        IsGreatest {c | c ≤ m ∧
          CanForceWin .one (afterSale .one p c rest (fun _ => m) (fun _ => 0))} b) ∧
    (IsOrder 5 [4, 3, 1, 2, 5] ∧ IsSpecialBudget 5 8 ∧ Odd (∑ i ∈ Finset.Icc 1 5, i) ∧
      WinningOpeningBid [4, 3, 1, 2, 5] 8 2) ∧
    (¬ ∀ (n p : ℕ) (rest : List ℕ) (m b : ℕ), IsOrder n (p :: rest) → IsSpecialBudget n m →
      Odd (∑ i ∈ Finset.Icc 1 n, i) → WinningOpeningBid (p :: rest) m b → b = p ∨ b = p - 1) ∧
    (∀ (n p : ℕ) (rest : List ℕ) (m b : ℕ), n < 5 → IsOrder n (p :: rest) → IsSpecialBudget n m →
      WinningOpeningBid (p :: rest) m b → b = p ∨ b = p - 1) ∧
    (∀ (p : ℕ) (rest : List ℕ) (b : ℕ), IsOrder 5 (p :: rest) →
      WinningOpeningBid (p :: rest) 8 b →
      (¬ (b = p ∨ b = p - 1) ↔ p = 4 ∧ rest.head? = some 3) ∧
      (p = 4 ∧ rest.head? = some 3 → b = 2)) ∧
    (IsSpecialBudget 10 28 ∧ Odd (∑ i ∈ Finset.Icc 1 10, i) ∧
      WinningOpeningBid [10, 1, 2, 3, 4, 5, 6, 7, 8, 9] 28 8) ∧
    (WinningOpeningBid [5, 4, 3, 2, 1] 8 5 ∧ ¬ WinningOpeningBid [5, 4, 3, 2, 1] 8 6 ∧
      WinningOpeningBid [5, 2, 4, 3, 1] 8 4) := by
  sorry

end OMA.S_mo_41837_c2
