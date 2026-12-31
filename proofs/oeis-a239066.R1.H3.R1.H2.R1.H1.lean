import OMAReductions.R_oeis_a239066_R1_H3_R1_H2_R1

/-!
Repeated outer entries in the degree-eight multigrade search.

The two halves have coordinates (a,b,x,y) and (L-i,L-s,L-z,L-w).
We sieve them by necessary divisors of the same positive constant. At a
partial assignment the available factors of any one of the ten products
already divide the constant, so their least common multiple is bounded.
The final check evaluates the interpolation formula from the reduction
of @kimihiro64 in both orientations.

The result here is H1, the case with at least one repeated outer entry.
The interpolation identity and the search bounds are hypotheses of H1.
The exact base table is recomputed in dataEq1 through dataEq13. Every
numerical range check uses kernel reduction. The proof of coverage uses
the inequalities in Good, the ordering of the entries, and divisibility
of the common constant. No minimality assumption enters the search.
-/

open Finset
namespace RepeatedEight
noncomputable section

/- The iterators use the primitive recursors so that a rejected branch
does not evaluate its descendants during kernel reduction. -/
def every {α : Type} (xs : List α) (f : α → Bool) : Bool :=
  List.rec true (fun a _ rest => Bool.rec false rest (f a)) xs

def collect {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) : List β :=
  List.rec [] (fun a _ rest => let b := f a
                               Bool.rec rest (b :: rest) (p b)) xs

def rangeB (lo hi : ℕ) (p : ℕ → Bool) : List ℕ :=
  Nat.rec [] (fun j rest => let t := Nat.add lo j
                            Bool.rec rest (t :: rest) (p t)) (Nat.sub hi lo)

def nonemptyB {α : Type} (xs : List α) : Bool :=
  List.rec false (fun _ _ _ => true) xs

def together (m u : ℕ) := Nat.div (Nat.mul m u) (Nat.gcd m u)

def testBound (m limit : ℕ) (more : Bool) : Bool :=
  Bool.rec true more (Nat.ble m limit)

def limit (L : ℕ) := Nat.div (Nat.pow L 9) 65536

def scale (L a b x : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.mul a b) (Nat.pow L 7))
    (Nat.mul (Nat.mul (Nat.sub x a) (Nat.sub x b)) (Nat.pow (Nat.sub L x) 7))

def capable (a b x : ℕ) : Bool :=
  let r := (x-a)*(x-b)
  decide (a*b*197^7 ≤ r*(197-x)^7 ∧
    r*(7*r)^7 ≤ (7*r+x*(2*x-a-b))^7*(a*b))

abbrev Seed := ℕ × ℕ × List ℕ

def initial (a : ℕ) : List Seed :=
  collect (rangeB a 55 (fun _ => true))
    (fun b => (a,b,rangeB (b+1) 150 (capable a b))) (fun s => nonemptyB s.2.2)

def rootYs (L a b : ℕ) : List ℕ :=
  let h := Nat.div (limit L) (Nat.mul (Nat.mul a b) L)
  rangeB (Nat.succ b) L (fun y =>
    Bool.rec false (scale L a b y) (Nat.ble (Nat.pow (Nat.succ y) 6) h))

def finalIneq (L a b x y : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.mul (Nat.mul a (Nat.sub x a)) (Nat.sub y a)) (Nat.pow (Nat.sub L a) 6))
    (Nat.mul (Nat.mul (Nat.mul b (Nat.sub x b)) (Nat.sub y b)) (Nat.pow (Nat.sub L b) 6))

abbrev Choices := List (ℕ × List ℕ)
abbrev Row := ℕ × ℕ × Choices

def chooseRow (L : ℕ) (s : Seed) : Row :=
  let a := s.1
  let b := s.2.1
  let ys := rootYs L a b
  (a,b,collect s.2.2 (fun x => (x, Bool.rec []
      (collect ys (fun y => y) (fun y =>
        Bool.rec false (Bool.rec (finalIneq L a b x y) true (Nat.beq a b)) (Nat.ble x y)))
      (scale L a b x))) (fun p => nonemptyB p.2))

def rows (L : ℕ) (ss : List Seed) : List Row :=
  collect ss (chooseRow L) (fun r => nonemptyB r.2.2)

/- For each a, list the possible b together with the candidate x values.
The inequality used by scale grows weaker as L increases to 197, by
scale_up. The other inequality in capable is independent of L. -/
def data1 : List Seed :=
  [(1,54,[76,75,74]),
   (1,53,[75,74,73,72,71,70,69]),
   (1,52,[73,72,71,70,69,68,67,66]),
   (1,51,[72,71,70,69,68,67,66,65,64]),
   (1,50,[71,70,69,68,67,66,65,64,63,62]),
   (1,49,[69,68,67,66,65,64,63,62,61,60]),
   (1,48,[68,67,66,65,64,63,62,61,60,59,58]),
   (1,47,[67,66,65,64,63,62,61,60,59,58,57,56]),
   (1,46,[66,65,64,63,62,61,60,59,58,57,56,55]),
   (1,45,[64,63,62,61,60,59,58,57,56,55,54,53]),
   (1,44,[63,62,61,60,59,58,57,56,55,54,53,52]),
   (1,43,[62,61,60,59,58,57,56,55,54,53,52,51,50]),
   (1,42,[61,60,59,58,57,56,55,54,53,52,51,50,49]),
   (1,41,[59,58,57,56,55,54,53,52,51,50,49,48]),
   (1,40,[58,57,56,55,54,53,52,51,50,49,48,47,46]),
   (1,39,[57,56,55,54,53,52,51,50,49,48,47,46,45]),
   (1,38,[55,54,53,52,51,50,49,48,47,46,45,44]),
   (1,37,[54,53,52,51,50,49,48,47,46,45,44,43,42]),
   (1,36,[53,52,51,50,49,48,47,46,45,44,43,42,41]),
   (1,35,[52,51,50,49,48,47,46,45,44,43,42,41,40]),
   (1,34,[50,49,48,47,46,45,44,43,42,41,40,39]),
   (1,33,[49,48,47,46,45,44,43,42,41,40,39,38,37]),
   (1,32,[48,47,46,45,44,43,42,41,40,39,38,37,36]),
   (1,31,[46,45,44,43,42,41,40,39,38,37,36,35]),
   (1,30,[45,44,43,42,41,40,39,38,37,36,35,34]),
   (1,29,[44,43,42,41,40,39,38,37,36,35,34,33]),
   (1,28,[42,41,40,39,38,37,36,35,34,33,32]),
   (1,27,[41,40,39,38,37,36,35,34,33,32,31,30]),
   (1,26,[40,39,38,37,36,35,34,33,32,31,30,29]),
   (1,25,[38,37,36,35,34,33,32,31,30,29,28]),
   (1,24,[37,36,35,34,33,32,31,30,29,28,27]),
   (1,23,[36,35,34,33,32,31,30,29,28,27,26]),
   (1,22,[34,33,32,31,30,29,28,27,26,25]),
   (1,21,[33,32,31,30,29,28,27,26,25,24]),
   (1,20,[32,31,30,29,28,27,26,25,24,23]),
   (1,19,[30,29,28,27,26,25,24,23,22]),
   (1,18,[29,28,27,26,25,24,23,22,21]),
   (1,17,[28,27,26,25,24,23,22,21,20,19]),
   (1,16,[26,25,24,23,22,21,20,19,18]),
   (1,15,[25,24,23,22,21,20,19,18,17]),
   (1,14,[24,23,22,21,20,19,18,17,16]),
   (1,13,[22,21,20,19,18,17,16,15]),
   (1,12,[21,20,19,18,17,16,15,14]),
   (1,11,[19,18,17,16,15,14,13]),
   (1,10,[18,17,16,15,14,13,12]),
   (1,9,[16,15,14,13,12,11]),
   (1,8,[15,14,13,12,11,10]),
   (1,7,[13,12,11,10,9]),
   (1,6,[12,11,10,9,8]),
   (1,5,[10,9,8,7]),
   (1,4,[9,8,7,6]),
   (1,3,[7,6,5]),
   (1,2,[5,4]),
   (1,1,[4,3])]

def data2 : List Seed :=
  [(2,42,[67,66,65,64,63,62]),
   (2,41,[65,64,63,62,61,60,59,58]),
   (2,40,[64,63,62,61,60,59,58,57,56,55]),
   (2,39,[63,62,61,60,59,58,57,56,55,54,53]),
   (2,38,[61,60,59,58,57,56,55,54,53,52,51]),
   (2,37,[60,59,58,57,56,55,54,53,52,51,50,49]),
   (2,36,[59,58,57,56,55,54,53,52,51,50,49,48,47]),
   (2,35,[57,56,55,54,53,52,51,50,49,48,47,46,45]),
   (2,34,[56,55,54,53,52,51,50,49,48,47,46,45,44]),
   (2,33,[54,53,52,51,50,49,48,47,46,45,44,43,42]),
   (2,32,[53,52,51,50,49,48,47,46,45,44,43,42,41]),
   (2,31,[52,51,50,49,48,47,46,45,44,43,42,41,40,39]),
   (2,30,[50,49,48,47,46,45,44,43,42,41,40,39,38]),
   (2,29,[49,48,47,46,45,44,43,42,41,40,39,38,37]),
   (2,28,[48,47,46,45,44,43,42,41,40,39,38,37,36,35]),
   (2,27,[46,45,44,43,42,41,40,39,38,37,36,35,34]),
   (2,26,[45,44,43,42,41,40,39,38,37,36,35,34,33,32]),
   (2,25,[43,42,41,40,39,38,37,36,35,34,33,32,31]),
   (2,24,[42,41,40,39,38,37,36,35,34,33,32,31,30]),
   (2,23,[40,39,38,37,36,35,34,33,32,31,30,29]),
   (2,22,[39,38,37,36,35,34,33,32,31,30,29,28,27]),
   (2,21,[38,37,36,35,34,33,32,31,30,29,28,27,26]),
   (2,20,[36,35,34,33,32,31,30,29,28,27,26,25]),
   (2,19,[35,34,33,32,31,30,29,28,27,26,25,24]),
   (2,18,[33,32,31,30,29,28,27,26,25,24,23]),
   (2,17,[32,31,30,29,28,27,26,25,24,23,22,21]),
   (2,16,[30,29,28,27,26,25,24,23,22,21,20]),
   (2,15,[29,28,27,26,25,24,23,22,21,20,19]),
   (2,14,[27,26,25,24,23,22,21,20,19,18]),
   (2,13,[26,25,24,23,22,21,20,19,18,17]),
   (2,12,[24,23,22,21,20,19,18,17,16]),
   (2,11,[23,22,21,20,19,18,17,16,15]),
   (2,10,[21,20,19,18,17,16,15,14,13]),
   (2,9,[20,19,18,17,16,15,14,13,12]),
   (2,8,[18,17,16,15,14,13,12,11]),
   (2,7,[17,16,15,14,13,12,11,10]),
   (2,6,[15,14,13,12,11,10,9]),
   (2,5,[13,12,11,10,9,8]),
   (2,4,[11,10,9,8,7]),
   (2,3,[10,9,8,7,6]),
   (2,2,[8,7,6,5])]

def data3 : List Seed :=
  [(3,36,[63,62,61]),
   (3,35,[62,61,60,59,58,57,56,55]),
   (3,34,[60,59,58,57,56,55,54,53,52]),
   (3,33,[59,58,57,56,55,54,53,52,51,50,49]),
   (3,32,[57,56,55,54,53,52,51,50,49,48,47]),
   (3,31,[56,55,54,53,52,51,50,49,48,47,46,45]),
   (3,30,[55,54,53,52,51,50,49,48,47,46,45,44,43]),
   (3,29,[53,52,51,50,49,48,47,46,45,44,43,42,41]),
   (3,28,[52,51,50,49,48,47,46,45,44,43,42,41,40,39]),
   (3,27,[50,49,48,47,46,45,44,43,42,41,40,39,38]),
   (3,26,[49,48,47,46,45,44,43,42,41,40,39,38,37,36]),
   (3,25,[47,46,45,44,43,42,41,40,39,38,37,36,35]),
   (3,24,[46,45,44,43,42,41,40,39,38,37,36,35,34,33]),
   (3,23,[44,43,42,41,40,39,38,37,36,35,34,33,32]),
   (3,22,[43,42,41,40,39,38,37,36,35,34,33,32,31,30]),
   (3,21,[41,40,39,38,37,36,35,34,33,32,31,30,29]),
   (3,20,[40,39,38,37,36,35,34,33,32,31,30,29,28]),
   (3,19,[38,37,36,35,34,33,32,31,30,29,28,27,26]),
   (3,18,[37,36,35,34,33,32,31,30,29,28,27,26,25]),
   (3,17,[35,34,33,32,31,30,29,28,27,26,25,24]),
   (3,16,[34,33,32,31,30,29,28,27,26,25,24,23,22]),
   (3,15,[32,31,30,29,28,27,26,25,24,23,22,21]),
   (3,14,[31,30,29,28,27,26,25,24,23,22,21,20]),
   (3,13,[29,28,27,26,25,24,23,22,21,20,19]),
   (3,12,[27,26,25,24,23,22,21,20,19,18,17]),
   (3,11,[26,25,24,23,22,21,20,19,18,17,16]),
   (3,10,[24,23,22,21,20,19,18,17,16,15]),
   (3,9,[23,22,21,20,19,18,17,16,15,14]),
   (3,8,[21,20,19,18,17,16,15,14,13]),
   (3,7,[19,18,17,16,15,14,13,12,11]),
   (3,6,[17,16,15,14,13,12,11,10]),
   (3,5,[16,15,14,13,12,11,10,9]),
   (3,4,[14,13,12,11,10,9,8]),
   (3,3,[12,11,10,9,8,7])]

def data4 : List Seed :=
  [(4,31,[60,59,58,57,56]),
   (4,30,[58,57,56,55,54,53,52,51]),
   (4,29,[57,56,55,54,53,52,51,50,49,48]),
   (4,28,[55,54,53,52,51,50,49,48,47,46,45]),
   (4,27,[54,53,52,51,50,49,48,47,46,45,44,43]),
   (4,26,[52,51,50,49,48,47,46,45,44,43,42,41]),
   (4,25,[51,50,49,48,47,46,45,44,43,42,41,40,39]),
   (4,24,[49,48,47,46,45,44,43,42,41,40,39,38,37]),
   (4,23,[48,47,46,45,44,43,42,41,40,39,38,37,36,35]),
   (4,22,[46,45,44,43,42,41,40,39,38,37,36,35,34,33]),
   (4,21,[45,44,43,42,41,40,39,38,37,36,35,34,33,32]),
   (4,20,[43,42,41,40,39,38,37,36,35,34,33,32,31,30]),
   (4,19,[42,41,40,39,38,37,36,35,34,33,32,31,30,29]),
   (4,18,[40,39,38,37,36,35,34,33,32,31,30,29,28,27]),
   (4,17,[38,37,36,35,34,33,32,31,30,29,28,27,26]),
   (4,16,[37,36,35,34,33,32,31,30,29,28,27,26,25,24]),
   (4,15,[35,34,33,32,31,30,29,28,27,26,25,24,23]),
   (4,14,[34,33,32,31,30,29,28,27,26,25,24,23,22]),
   (4,13,[32,31,30,29,28,27,26,25,24,23,22,21,20]),
   (4,12,[30,29,28,27,26,25,24,23,22,21,20,19]),
   (4,11,[29,28,27,26,25,24,23,22,21,20,19,18]),
   (4,10,[27,26,25,24,23,22,21,20,19,18,17]),
   (4,9,[25,24,23,22,21,20,19,18,17,16,15]),
   (4,8,[23,22,21,20,19,18,17,16,15,14]),
   (4,7,[22,21,20,19,18,17,16,15,14,13]),
   (4,6,[20,19,18,17,16,15,14,13,12]),
   (4,5,[18,17,16,15,14,13,12,11,10]),
   (4,4,[16,15,14,13,12,11,10,9])]

def data5 : List Seed :=
  [(5,27,[57,56,55,54,53,52,51]),
   (5,26,[56,55,54,53,52,51,50,49,48,47]),
   (5,25,[54,53,52,51,50,49,48,47,46,45,44]),
   (5,24,[52,51,50,49,48,47,46,45,44,43,42]),
   (5,23,[51,50,49,48,47,46,45,44,43,42,41,40,39]),
   (5,22,[49,48,47,46,45,44,43,42,41,40,39,38,37]),
   (5,21,[48,47,46,45,44,43,42,41,40,39,38,37,36,35]),
   (5,20,[46,45,44,43,42,41,40,39,38,37,36,35,34,33]),
   (5,19,[45,44,43,42,41,40,39,38,37,36,35,34,33,32]),
   (5,18,[43,42,41,40,39,38,37,36,35,34,33,32,31,30]),
   (5,17,[41,40,39,38,37,36,35,34,33,32,31,30,29,28]),
   (5,16,[40,39,38,37,36,35,34,33,32,31,30,29,28,27]),
   (5,15,[38,37,36,35,34,33,32,31,30,29,28,27,26,25]),
   (5,14,[36,35,34,33,32,31,30,29,28,27,26,25,24]),
   (5,13,[35,34,33,32,31,30,29,28,27,26,25,24,23,22]),
   (5,12,[33,32,31,30,29,28,27,26,25,24,23,22,21]),
   (5,11,[31,30,29,28,27,26,25,24,23,22,21,20,19]),
   (5,10,[29,28,27,26,25,24,23,22,21,20,19,18]),
   (5,9,[28,27,26,25,24,23,22,21,20,19,18,17]),
   (5,8,[26,25,24,23,22,21,20,19,18,17,16,15]),
   (5,7,[24,23,22,21,20,19,18,17,16,15,14]),
   (5,6,[22,21,20,19,18,17,16,15,14,13]),
   (5,5,[20,19,18,17,16,15,14,13,12])]

def data6 : List Seed :=
  [(6,24,[55,54,53,52,51,50,49]),
   (6,23,[54,53,52,51,50,49,48,47,46,45]),
   (6,22,[52,51,50,49,48,47,46,45,44,43,42]),
   (6,21,[51,50,49,48,47,46,45,44,43,42,41,40,39]),
   (6,20,[49,48,47,46,45,44,43,42,41,40,39,38,37]),
   (6,19,[47,46,45,44,43,42,41,40,39,38,37,36,35]),
   (6,18,[46,45,44,43,42,41,40,39,38,37,36,35,34,33]),
   (6,17,[44,43,42,41,40,39,38,37,36,35,34,33,32,31]),
   (6,16,[42,41,40,39,38,37,36,35,34,33,32,31,30,29]),
   (6,15,[41,40,39,38,37,36,35,34,33,32,31,30,29,28]),
   (6,14,[39,38,37,36,35,34,33,32,31,30,29,28,27,26]),
   (6,13,[37,36,35,34,33,32,31,30,29,28,27,26,25,24]),
   (6,12,[35,34,33,32,31,30,29,28,27,26,25,24,23]),
   (6,11,[34,33,32,31,30,29,28,27,26,25,24,23,22,21]),
   (6,10,[32,31,30,29,28,27,26,25,24,23,22,21,20]),
   (6,9,[30,29,28,27,26,25,24,23,22,21,20,19,18]),
   (6,8,[28,27,26,25,24,23,22,21,20,19,18,17]),
   (6,7,[26,25,24,23,22,21,20,19,18,17,16]),
   (6,6,[24,23,22,21,20,19,18,17,16,15,14])]

def data7 : List Seed :=
  [(7,22,[55,54,53,52,51,50]),
   (7,21,[53,52,51,50,49,48,47,46,45]),
   (7,20,[52,51,50,49,48,47,46,45,44,43,42]),
   (7,19,[50,49,48,47,46,45,44,43,42,41,40,39]),
   (7,18,[48,47,46,45,44,43,42,41,40,39,38,37,36]),
   (7,17,[47,46,45,44,43,42,41,40,39,38,37,36,35,34]),
   (7,16,[45,44,43,42,41,40,39,38,37,36,35,34,33,32]),
   (7,15,[43,42,41,40,39,38,37,36,35,34,33,32,31,30]),
   (7,14,[41,40,39,38,37,36,35,34,33,32,31,30,29,28]),
   (7,13,[39,38,37,36,35,34,33,32,31,30,29,28,27,26]),
   (7,12,[38,37,36,35,34,33,32,31,30,29,28,27,26,25]),
   (7,11,[36,35,34,33,32,31,30,29,28,27,26,25,24,23]),
   (7,10,[34,33,32,31,30,29,28,27,26,25,24,23,22]),
   (7,9,[32,31,30,29,28,27,26,25,24,23,22,21,20]),
   (7,8,[30,29,28,27,26,25,24,23,22,21,20,19,18]),
   (7,7,[28,27,26,25,24,23,22,21,20,19,18,17])]

def data8 : List Seed :=
  [(8,20,[54,53,52,51,50,49]),
   (8,19,[53,52,51,50,49,48,47,46,45,44]),
   (8,18,[51,50,49,48,47,46,45,44,43,42,41]),
   (8,17,[49,48,47,46,45,44,43,42,41,40,39,38]),
   (8,16,[47,46,45,44,43,42,41,40,39,38,37,36,35]),
   (8,15,[45,44,43,42,41,40,39,38,37,36,35,34,33]),
   (8,14,[44,43,42,41,40,39,38,37,36,35,34,33,32,31]),
   (8,13,[42,41,40,39,38,37,36,35,34,33,32,31,30,29]),
   (8,12,[40,39,38,37,36,35,34,33,32,31,30,29,28,27]),
   (8,11,[38,37,36,35,34,33,32,31,30,29,28,27,26,25]),
   (8,10,[36,35,34,33,32,31,30,29,28,27,26,25,24,23]),
   (8,9,[34,33,32,31,30,29,28,27,26,25,24,23,22]),
   (8,8,[32,31,30,29,28,27,26,25,24,23,22,21,20])]

def data9 : List Seed :=
  [(9,18,[53,52,51,50,49,48,47]),
   (9,17,[51,50,49,48,47,46,45,44,43,42]),
   (9,16,[50,49,48,47,46,45,44,43,42,41,40,39]),
   (9,15,[48,47,46,45,44,43,42,41,40,39,38,37,36]),
   (9,14,[46,45,44,43,42,41,40,39,38,37,36,35,34,33]),
   (9,13,[44,43,42,41,40,39,38,37,36,35,34,33,32,31]),
   (9,12,[42,41,40,39,38,37,36,35,34,33,32,31,30,29]),
   (9,11,[40,39,38,37,36,35,34,33,32,31,30,29,28,27]),
   (9,10,[38,37,36,35,34,33,32,31,30,29,28,27,26,25]),
   (9,9,[36,35,34,33,32,31,30,29,28,27,26,25,24,23])]

def data10 : List Seed :=
  [(10,17,[54,53,52,51,50]),
   (10,16,[52,51,50,49,48,47,46,45,44]),
   (10,15,[50,49,48,47,46,45,44,43,42,41,40]),
   (10,14,[48,47,46,45,44,43,42,41,40,39,38,37]),
   (10,13,[46,45,44,43,42,41,40,39,38,37,36,35,34]),
   (10,12,[44,43,42,41,40,39,38,37,36,35,34,33,32,31]),
   (10,11,[42,41,40,39,38,37,36,35,34,33,32,31,30,29]),
   (10,10,[40,39,38,37,36,35,34,33,32,31,30,29,28,27])]

def data11 : List Seed :=
  [(11,15,[52,51,50,49,48,47,46,45]),
   (11,14,[50,49,48,47,46,45,44,43,42,41]),
   (11,13,[48,47,46,45,44,43,42,41,40,39,38,37]),
   (11,12,[46,45,44,43,42,41,40,39,38,37,36,35,34]),
   (11,11,[44,43,42,41,40,39,38,37,36,35,34,33,32])]

def data12 : List Seed :=
  [(12,14,[52,51,50,49,48,47,46]),
   (12,13,[50,49,48,47,46,45,44,43,42,41]),
   (12,12,[48,47,46,45,44,43,42,41,40,39,38,37])]

def data13 : List Seed :=
  [(13,13,[52,51,50,49,48,47,46])]

def seeds : List Seed :=
  data1 ++ data2 ++ data3 ++ data4 ++ data5 ++ data6 ++ data7 ++ data8 ++ data9 ++ data10 ++ data11 ++ data12 ++ data13

/- Evaluate the same five scaled rows as in the definition of H1. -/
abbrev State := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def interpolation (L a b x y w z s i : ℕ) : State :=
    let step := fun (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (u : ℕ) =>
      let p := (a:ℤ)-u
      let q := (b:ℤ)-u
      let r := (w:ℤ)-u
      let d := (z:ℤ)-u
      let e := (L:ℤ)-u
      let h := t.2.1
      let j := p*t.2.2.1-h
      let k := p*q*t.2.2.2.1-j
      let l := p*q*r*t.2.2.2.2.1-k
      (t.1*p*q*r*d*e,h*q*r*d*e,j*r*d*e,k*d*e,l*e,p*q*r*d*t.2.2.2.2.2-l)
    ([0,x,y,s,i] : List ℕ).foldl step (1,1,0,0,0,0)

def conclusion (L a b _x y w z _s _i C : ℕ) (A : State) : Prop :=
    let V := fun t : ℤ => (t-a)*(t-b)*(t-w)*(t-z)*(t-L)
    let F := fun t : ℤ =>
      A.2.1 + (t-a)*(A.2.2.1 + (t-b)*(A.2.2.2.1 + (t-w)*(A.2.2.2.2.1 + (t-z)*A.2.2.2.2.2)))
    ((Ioo y w).filter fun t : ℕ => V t ∣ (C:ℤ) ∧ F t = 0).card ≤ 1

instance conclusionDec (L a b x y w z s i C : ℕ) (A : State) :
    Decidable (conclusion L a b x y w z s i C A) := by
  unfold conclusion
  infer_instance

def lastTest (L a b x y w z s i m : ℕ) : Bool :=
  let A := interpolation L a b x y w z s i
  let D := A.2.2.2.2.2
  let C := (A.1 / D).toNat
  if A.1 % ((m:ℤ) * D) = 0 then
    if 0 < C ∧ 65536*C ≤ L^9 then
      decide (conclusion L a b x y w z s i C A)
    else true
  else true

/- A fast necessary test for the final few tuples. Split every signed
entry into a difference of naturals. The 25 inputs are absolute gaps,
with signs determined by the ordering. The outputs are the product of
all gaps and the two parts of the denominator. The polynomial identities
in evaluateGrid and reverseGrid justify the early exit in both. -/
def magnitude (g00 g01 g02 g03 g04 g10 g11 g12 g13 g14 g20 g21 g22 g23 g24 g30 g31 g32 g33 g34 g40 g41 g42 g43 g44 : ℕ) : ℕ × ℕ × ℕ :=
  let r01 := Nat.mul g00 g01
  let r02 := Nat.mul r01 g02
  let r03 := Nat.mul r02 g03
  let r04 := Nat.mul r03 g04
  let t03 := Nat.mul g03 g04
  let t02 := Nat.mul g02 t03
  let t01 := Nat.mul g01 t02
  let r11 := Nat.mul g10 g11
  let r12 := Nat.mul r11 g12
  let r13 := Nat.mul r12 g13
  let r14 := Nat.mul r13 g14
  let t13 := Nat.mul g13 g14
  let t12 := Nat.mul g12 t13
  let t11 := Nat.mul g11 t12
  let w10n := Nat.mul t11 t01
  let k11p := Nat.mul g10 t02
  let w11p := Nat.mul t12 k11p
  let w11n := Nat.mul t12 t01
  let k12p := Nat.add (Nat.mul r11 t03) t01
  let w12p := Nat.mul t13 k12p
  let w12n := Nat.mul t13 k11p
  let k13n := Nat.add (Nat.mul r12 g04) k12p
  let w13p := Nat.mul g14 k11p
  let w13n := Nat.mul g14 k13n
  let k14p := Nat.add r13 k13n
  let r21 := Nat.mul g20 g21
  let r22 := Nat.mul r21 g22
  let r23 := Nat.mul r22 g23
  let r24 := Nat.mul r23 g24
  let t23 := Nat.mul g23 g24
  let t22 := Nat.mul g22 t23
  let t21 := Nat.mul g21 t22
  let w20p := Nat.mul t21 w10n
  let k21p := Nat.add (Nat.mul g20 w11n) w10n
  let k21n := Nat.mul g20 w11p
  let w21p := Nat.mul t22 k21p
  let w21n := Nat.mul t22 k21n
  let k22p := Nat.add (Nat.mul r21 w12p) k21n
  let k22n := Nat.add (Nat.mul r21 w12n) k21p
  let w22p := Nat.mul t23 k22p
  let w22n := Nat.mul t23 k22n
  let k23p := Nat.add (Nat.mul r22 w13p) k22n
  let k23n := Nat.add (Nat.mul r22 w13n) k22p
  let w23p := Nat.mul g24 k23p
  let w23n := Nat.mul g24 k23n
  let k24p := Nat.add (Nat.mul r23 k14p) k23n
  let k24n := Nat.add (Nat.mul r23 k11p) k23p
  let r31 := Nat.mul g30 g31
  let r32 := Nat.mul r31 g32
  let r33 := Nat.mul r32 g33
  let r34 := Nat.mul r33 g34
  let t33 := Nat.mul g33 g34
  let t32 := Nat.mul g32 t33
  let t31 := Nat.mul g31 t32
  let w30n := Nat.mul t31 w20p
  let k31p := Nat.mul g30 w21n
  let k31n := Nat.add (Nat.mul g30 w21p) w20p
  let w31p := Nat.mul t32 k31p
  let w31n := Nat.mul t32 k31n
  let k32p := Nat.add (Nat.mul r31 w22p) k31n
  let k32n := Nat.add (Nat.mul r31 w22n) k31p
  let w32p := Nat.mul t33 k32n
  let w32n := Nat.mul t33 k32p
  let k33p := Nat.add (Nat.mul r32 w23n) k32n
  let k33n := Nat.add (Nat.mul r32 w23p) k32p
  let w33p := Nat.mul g34 k33p
  let w33n := Nat.mul g34 k33n
  let k34p := Nat.add (Nat.mul r33 k24p) k33n
  let k34n := Nat.add (Nat.mul r33 k24n) k33p
  let r41 := Nat.mul g40 g41
  let r42 := Nat.mul r41 g42
  let r43 := Nat.mul r42 g43
  let r44 := Nat.mul r43 g44
  let k41p := Nat.add (Nat.mul g40 w31n) w30n
  let k41n := Nat.mul g40 w31p
  let k42p := Nat.add (Nat.mul r41 w32p) k41n
  let k42n := Nat.add (Nat.mul r41 w32n) k41p
  let k43p := Nat.add (Nat.mul r42 w33n) k42n
  let k43n := Nat.add (Nat.mul r42 w33p) k42p
  let k44p := Nat.add (Nat.mul r43 k34p) k43n
  let k44n := Nat.add (Nat.mul r43 k34n) k43p
  ((Nat.mul (Nat.mul (Nat.mul (Nat.mul r04 r14) r24) r34) r44), k44p, k44n)

def values (L a b x y w z s i : ℕ) : ℕ × ℕ × ℕ :=
  magnitude
    a b w z L
    (Nat.sub x a) (Nat.sub x b) (Nat.sub w x) (Nat.sub z x) (Nat.sub L x)
    (Nat.sub y a) (Nat.sub y b) (Nat.sub w y) (Nat.sub z y) (Nat.sub L y)
    (Nat.sub s a) (Nat.sub s b) (Nat.sub s w) (Nat.sub s z) (Nat.sub L s)
    (Nat.sub i a) (Nat.sub i b) (Nat.sub i w) (Nat.sub i z) (Nat.sub L i)

def distanceN (p q : ℕ) := Nat.add (Nat.sub p q) (Nat.sub q p)

def necessary (v : ℕ × ℕ × ℕ) (m : ℕ) : Bool :=
  Nat.beq (Nat.mod v.1 (Nat.mul m (distanceN v.2.1 v.2.2))) 0

def both (L a b x y w z s i m : ℕ) : Bool :=
  Bool.rec true
    (Bool.rec false (lastTest L (L-i) (L-s) (L-z) (L-w) (L-y) (L-x) (L-b) (L-a) m)
      (lastTest L a b x y w z s i m))
    (necessary (values L a b x y w z s i) m)

/- The names p03, p04, p05 denote successively longer products at
the root 0. The same convention applies at the other nine roots.
Every product divides C, even when some of its factors coincide. -/
def p03 (L a b : ℕ) : ℕ :=
  Nat.mul (Nat.mul L a) b

def p04 (L a b z : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul L a) b) z

def p05 (L a b w z : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul L a) b) z) w

def pL3 (L s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul L (Nat.sub L i)) (Nat.sub L s)

def pL4 (L x s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul L (Nat.sub L i)) (Nat.sub L s)) (Nat.sub L x)

def pL5 (L x y s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul L (Nat.sub L i)) (Nat.sub L s)) (Nat.sub L x)) (Nat.sub L y)

def pa3 (a s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul a (Nat.sub s a)) (Nat.sub i a)

def pa4 (a x s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul a (Nat.sub s a)) (Nat.sub i a)) (Nat.sub x a)

def pa5 (a x y s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul a (Nat.sub s a)) (Nat.sub i a)) (Nat.sub x a)) (Nat.sub y a)

def pb3 (b s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul b (Nat.sub s b)) (Nat.sub i b)

def pb4 (b x s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul b (Nat.sub s b)) (Nat.sub i b)) (Nat.sub x b)

def pb5 (b x y s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul b (Nat.sub s b)) (Nat.sub i b)) (Nat.sub x b)) (Nat.sub y b)

def pi3 (L a b i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.sub L i) (Nat.sub i a)) (Nat.sub i b)

def pi4 (L a b z i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.sub L i) (Nat.sub i a)) (Nat.sub i b)) (Nat.sub i z)

def pi5 (L a b w z i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.sub L i) (Nat.sub i a)) (Nat.sub i b)) (Nat.sub i z)) (Nat.sub i w)

def ps3 (L a b s : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.sub L s) (Nat.sub s a)) (Nat.sub s b)

def ps4 (L a b z s : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.sub L s) (Nat.sub s a)) (Nat.sub s b)) (Nat.sub s z)

def ps5 (L a b w z s : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.sub L s) (Nat.sub s a)) (Nat.sub s b)) (Nat.sub s z)) (Nat.sub s w)

def pw4 (x w s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul w (Nat.sub i w)) (Nat.sub s w)) (Nat.sub w x)

def pw5 (x y w s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul w (Nat.sub i w)) (Nat.sub s w)) (Nat.sub w x)) (Nat.sub w y)

def px3 (L a b x : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.sub L x) (Nat.sub x a)) (Nat.sub x b)

def px4 (L a b x z : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.sub L x) (Nat.sub x a)) (Nat.sub x b)) (Nat.sub z x)

def px5 (L a b x w z : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.sub L x) (Nat.sub x a)) (Nat.sub x b)) (Nat.sub z x)) (Nat.sub w x)

def py5 (L a b y w z : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.sub L y) (Nat.sub y a)) (Nat.sub y b)) (Nat.sub z y)) (Nat.sub w y)

def pz3 (z s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul z (Nat.sub i z)) (Nat.sub s z)

def pz4 (x z s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul z (Nat.sub i z)) (Nat.sub s z)) (Nat.sub z x)

def pz5 (x y z s i : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul z (Nat.sub i z)) (Nat.sub s z)) (Nat.sub z x)) (Nat.sub z y)

/- At each stage extend the accumulated least common multiple. Each
testBound discards a branch only when that multiple exceeds the upper
bound on C. The order of the tests is chosen to expose new factors early. -/
def stageY (L a b x y w z s i m : ℕ) (more : ℕ → Bool) : Bool :=
  let h1 := together m (py5 L a b y w z)
  testBound h1 (limit L) (
  let h2 := together h1 (pw5 x y w s i)
  testBound h2 (limit L) (
  let h3 := together (together h2 (pL5 L x y s i)) (pz5 x y z s i)
  testBound h3 (limit L) (
  let h4 := together (together h3 (pa5 a x y s i)) (pb5 b x y s i)
  testBound h4 (limit L) (
  more h4))))

def stageW (L a b x w z s i m : ℕ) (more : ℕ → Bool) : Bool :=
  let h1 := together m (pw4 x w s i)
  testBound h1 (limit L) (
  let h2 := together h1 (px5 L a b x w z)
  testBound h2 (limit L) (
  let h3 := together h2 (pi5 L a b w z i)
  testBound h3 (limit L) (
  let h4 := together (together h3 (ps5 L a b w z s)) (p05 L a b w z)
  testBound h4 (limit L) (
  more h4))))

def stageX (L a b x z s i m : ℕ) (more : ℕ → Bool) : Bool :=
  let h1 := together m (px4 L a b x z)
  testBound h1 (limit L) (
  let h2 := together h1 (pz4 x z s i)
  testBound h2 (limit L) (
  let h3 := together h2 (pa4 a x s i)
  testBound h3 (limit L) (
  let h4 := together (together h3 (pb4 b x s i)) (pL4 L x s i)
  testBound h4 (limit L) (
  more h4))))

def stageZ (L a b z s i m : ℕ) (more : ℕ → Bool) : Bool :=
  let h1 := together m (pz3 z s i)
  testBound h1 (limit L) (
  let h2 := together h1 (pi4 L a b z i)
  testBound h2 (limit L) (
  let h3 := together h2 (ps4 L a b z s)
  testBound h3 (limit L) (
  let h4 := together h3 (p04 L a b z)
  testBound h4 (limit L) (
  more h4))))

def stageStart (L a b s i m : ℕ) (more : ℕ → Bool) : Bool :=
  let h1 := together (together m (pi3 L a b i)) (ps3 L a b s)
  testBound h1 (limit L) (
  let h2 := together (together h1 (pa3 a s i)) (pb3 b s i)
  testBound h2 (limit L) (
  let h3 := together (together h2 (p03 L a b)) (pL3 L s i)
  testBound h3 (limit L) (
  more h3)))

def equalX (L a b x y s i m : ℕ) (more : ℕ → Bool) : Bool :=
  let h1 := together m (pL5 L x y s i)
  testBound h1 (limit L) (
  let h2 := together h1 (pa5 a x y s i)
  testBound h2 (limit L) (
  let h3 := together h2 (pb5 b x y s i)
  testBound h3 (limit L) (
  let h4 := together h3 (px3 L a b x)
  testBound h4 (limit L) (
  more h4))))

def equalZ (L a b x y z s i m : ℕ) (more : ℕ → Bool) : Bool :=
  let h1 := together m (pz5 x y z s i)
  testBound h1 (limit L) (
  let h2 := together h1 (px4 L a b x z)
  testBound h2 (limit L) (
  let h3 := together (together (together h2 (pi4 L a b z i)) (ps4 L a b z s)) (p04 L a b z)
  testBound h3 (limit L) (
  more h3)))

/- Choose the next right-hand entry by its distance v from L. Once
the last entries are chosen, test the gap and the remaining products. -/
def finish (L a b x z s i : ℕ) (ys vs : List ℕ) (m : ℕ) : Bool :=
  every vs fun v =>
    let w := Nat.sub L v
    stageW L a b x w z s i m fun h =>
    every ys fun y =>
      Bool.rec true
        (stageY L a b x y w z s i h (both L a b x y w z s i))
        (Nat.ble (Nat.add y 5) w)

def repeatedFirst (L a b s i : ℕ) (left right : Choices) (m : ℕ) : Bool :=
  every right fun r =>
    let z := Nat.sub L r.1
    stageZ L a b z s i m fun h =>
    every left fun l =>
      let x := l.1
      stageX L a b x z s i h (finish L a b x z s i l.2 r.2)

def repeatedSecond (L a b s i : ℕ) (left right : Choices) (m : ℕ) : Bool :=
  every left fun l =>
    let x := l.1
    Bool.rec true
      (equalX L a b x x s i m fun h =>
        every right fun r =>
          let z := Nat.sub L r.1
          equalZ L a b x x z s i h (finish L a b x z s i [x] r.2))
      (finalIneq L a b x x)

def tryRow (L : ℕ) (left right : Row) : Bool :=
  let a := left.1
  let b := left.2.1
  let i := Nat.sub L right.1
  let s := Nat.sub L right.2.1
  stageStart L a b s i 605404800 fun m =>
    Bool.rec
      (repeatedSecond L a b s i left.2.2 right.2.2 m)
      (repeatedFirst L a b s i left.2.2 right.2.2 m)
      (Nat.beq a b)

def scan (L : ℕ) (left right : List Row) : Bool :=
  every left (fun l => every right (tryRow L l))

/- All arithmetic conditions used for the common-multiple sieve. -/
structure Covers (L a b x y w z s i C : ℕ) : Prop where
  pos : 0 < C
  bound : C ≤ limit L
  multiple : 605404800 ∣ C
  p0 : p05 L a b w z ∣ C
  pL : pL5 L x y s i ∣ C
  pa : pa5 a x y s i ∣ C
  pb : pb5 b x y s i ∣ C
  pi : pi5 L a b w z i ∣ C
  ps : ps5 L a b w z s ∣ C
  px : px5 L a b x w z ∣ C
  py : py5 L a b y w z ∣ C
  pz : pz5 x y z s i ∣ C
  pw : pw5 x y w s i ∣ C

variable {L a b x y w z s i C m : ℕ}

theorem common {n : ℕ} (hm : m ∣ C) (hn : n ∣ C) : together m n ∣ C :=
  Nat.lcm_dvd hm hn

theorem chop {v k : ℕ} (h : k * v ∣ C) : k ∣ C :=
  dvd_trans (dvd_mul_right k v) h

theorem keep {n h : ℕ} {t : Bool} (hc : 0 < C) (bnd : C ≤ n)
    (v : h ∣ C) (q : testBound h n t = true) : t = true := by
  unfold testBound at q
  have he : Nat.ble h n = true := (Eq.mpr Nat.ble_eq) ((Nat.le_of_dvd hc v).trans bnd)
  rw [he] at q
  exact q

theorem stageY_ok (d : Covers L a b x y w z s i C) (hm : m ∣ C) {next : ℕ → Bool}
    (h : stageY L a b x y w z s i m next = true) : ∃ k, k ∣ C ∧ next k = true := by
  unfold stageY at h
  have d1 := common hm d.py
  have q1 := keep d.pos d.bound d1 h
  have d2 := common d1 d.pw
  have q2 := keep d.pos d.bound d2 q1
  have d3 := common (common d2 d.pL) d.pz
  have q3 := keep d.pos d.bound d3 q2
  have d4 := common (common d3 d.pa) d.pb
  have q4 := keep d.pos d.bound d4 q3
  exact ⟨_, d4, q4⟩

theorem stageW_ok (d : Covers L a b x y w z s i C) (hm : m ∣ C) {next : ℕ → Bool}
    (h : stageW L a b x w z s i m next = true) : ∃ k, k ∣ C ∧ next k = true := by
  unfold stageW at h
  have d1 := common hm (chop d.pw)
  have q1 := keep d.pos d.bound d1 h
  have d2 := common d1 d.px
  have q2 := keep d.pos d.bound d2 q1
  have d3 := common d2 d.pi
  have q3 := keep d.pos d.bound d3 q2
  have d4 := common (common d3 d.ps) d.p0
  have q4 := keep d.pos d.bound d4 q3
  exact ⟨_, d4, q4⟩

theorem stageX_ok (d : Covers L a b x y w z s i C) (hm : m ∣ C) {next : ℕ → Bool}
    (h : stageX L a b x z s i m next = true) : ∃ k, k ∣ C ∧ next k = true := by
  unfold stageX at h
  have d1 := common hm (chop d.px)
  have q1 := keep d.pos d.bound d1 h
  have d2 := common d1 (chop d.pz)
  have q2 := keep d.pos d.bound d2 q1
  have d3 := common d2 (chop d.pa)
  have q3 := keep d.pos d.bound d3 q2
  have d4 := common (common d3 (chop d.pb)) (chop d.pL)
  have q4 := keep d.pos d.bound d4 q3
  exact ⟨_, d4, q4⟩

theorem stageZ_ok (d : Covers L a b x y w z s i C) (hm : m ∣ C) {next : ℕ → Bool}
    (h : stageZ L a b z s i m next = true) : ∃ k, k ∣ C ∧ next k = true := by
  unfold stageZ at h
  have d1 := common hm (chop (chop d.pz))
  have q1 := keep d.pos d.bound d1 h
  have d2 := common d1 (chop d.pi)
  have q2 := keep d.pos d.bound d2 q1
  have d3 := common d2 (chop d.ps)
  have q3 := keep d.pos d.bound d3 q2
  have d4 := common d3 (chop d.p0)
  have q4 := keep d.pos d.bound d4 q3
  exact ⟨_, d4, q4⟩

theorem stageStart_ok (d : Covers L a b x y w z s i C) (hm : m ∣ C) {next : ℕ → Bool}
    (h : stageStart L a b s i m next = true) : ∃ k, k ∣ C ∧ next k = true := by
  unfold stageStart at h
  have d1 := common (common hm (chop (chop d.pi))) (chop (chop d.ps))
  have q1 := keep d.pos d.bound d1 h
  have d2 := common (common d1 (chop (chop d.pa))) (chop (chop d.pb))
  have q2 := keep d.pos d.bound d2 q1
  have d3 := common (common d2 (chop (chop d.p0))) (chop (chop d.pL))
  have q3 := keep d.pos d.bound d3 q2
  exact ⟨_, d3, q3⟩

theorem equalX_ok (d : Covers L a b x y w z s i C) (hm : m ∣ C) {next : ℕ → Bool}
    (h : equalX L a b x y s i m next = true) : ∃ k, k ∣ C ∧ next k = true := by
  unfold equalX at h
  have d1 := common hm d.pL
  have q1 := keep d.pos d.bound d1 h
  have d2 := common d1 d.pa
  have q2 := keep d.pos d.bound d2 q1
  have d3 := common d2 d.pb
  have q3 := keep d.pos d.bound d3 q2
  have d4 := common d3 (chop (chop d.px))
  have q4 := keep d.pos d.bound d4 q3
  exact ⟨_, d4, q4⟩

theorem equalZ_ok (d : Covers L a b x y w z s i C) (hm : m ∣ C) {next : ℕ → Bool}
    (h : equalZ L a b x y z s i m next = true) : ∃ k, k ∣ C ∧ next k = true := by
  unfold equalZ at h
  have d1 := common hm d.pz
  have q1 := keep d.pos d.bound d1 h
  have d2 := common d1 (chop d.px)
  have q2 := keep d.pos d.bound d2 q1
  have d3 := common (common (common d2 (chop d.pi)) (chop d.ps)) (chop d.p0)
  have q3 := keep d.pos d.bound d3 q2
  exact ⟨_, d3, q3⟩
theorem every_ok {α : Type} {xs : List α} {f : α → Bool} {u : α}
    (h : every xs f = true) (hu : u ∈ xs) : f u = true := by
  induction xs with
  | nil => simp at hu
  | cons a xs ih =>
    change Bool.rec (motive := fun _ => Bool) false (every xs f) (f a) = true at h
    cases ha : f a with
    | false => rw [ha] at h; contradiction
    | true =>
      rw [ha] at h
      rcases List.mem_cons.mp hu with rfl | hx
      · exact ha
      · exact ih h hx

theorem collect_mem {α β : Type} {xs : List α} {f : α → β} {p : β → Bool} {u : α}
    (hu : u ∈ xs) (hp : p (f u) = true) : f u ∈ collect xs f p := by
  induction xs with
  | nil => simp at hu
  | cons a xs ih =>
    change f u ∈ Bool.rec (motive := fun _ => List β) (collect xs f p)
      (f a :: collect xs f p) (p (f a))
    rcases List.mem_cons.mp hu with rfl | hx
    · rw [hp]; exact List.mem_cons_self
    · cases p (f a)
      · exact ih hx
      · exact List.mem_cons_of_mem _ (ih hx)

theorem range_mem {p : ℕ → Bool} {v lo hi : ℕ} (h : lo ≤ v) (h' : v < hi)
    (hp : p v = true) : v ∈ rangeB lo hi p := by
  unfold rangeB
  generalize he : Nat.sub hi lo = n
  have hv : v < lo + n := by change hi - lo = n at he; omega
  clear he h'
  induction n with
  | zero => omega
  | succ n ih =>
    let rest : List ℕ := Nat.rec [] (fun j rest => let t := Nat.add lo j
                                                  Bool.rec rest (t :: rest) (p t)) n
    change v ∈ Bool.rec (motive := fun _ => List ℕ) rest ((lo+n) :: rest) (p (lo+n))
    by_cases hx : v = lo+n
    · rw [← hx, hp]; exact List.mem_cons_self
    · have hy : v ∈ rest := ih (by omega)
      cases p (lo+n)
      · exact hy
      · exact List.mem_cons_of_mem _ hy

theorem nonemptyB_of_mem {α : Type} {xs : List α} {u : α} (h : u ∈ xs) :
    nonemptyB xs = true := by
  cases xs with
  | nil => simp at h
  | cons => rfl

theorem bool_if {p q : Bool}
    (h : Bool.rec (motive := fun _ => Bool) true q p = true) (hp : p = true) : q = true := by
  rw [hp] at h
  exact h

theorem back {t : ℕ} (h : t ≤ L) : Nat.sub L (L - t) = t := Nat.sub_sub_self h

theorem finish_ok (d : Covers L a b x y w z s i C) {ys vs : List ℕ}
    (hy : y ∈ ys) (hw : L-w ∈ vs) (hwL : w ≤ L) (gap : y+5 ≤ w)
    (hm : m ∣ C) (h : finish L a b x z s i ys vs m = true) :
    ∃ k, k ∣ C ∧ both L a b x y w z s i k = true := by
  have q := every_ok h hw
  change stageW L a b x (Nat.sub L (L-w)) z s i m _ = true at q
  rw [back hwL] at q
  obtain ⟨k,hk,r⟩ := stageW_ok d hm q
  have t := every_ok r hy
  apply stageY_ok d hk
  apply bool_if t
  exact Eq.mpr Nat.ble_eq gap

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem tryRow_ok (d : Covers L a b x y w z s i C)
    {ls rs : Choices} {ys vs : List ℕ} (hx : (x,ys) ∈ ls) (hu : (L-z,vs) ∈ rs)
    (hy : y ∈ ys) (hw : L-w ∈ vs)
    (hiL : i ≤ L) (hsL : s ≤ L) (hzL : z ≤ L) (hwL : w ≤ L)
    (gap : y + 5 ≤ w) (eq : a = b ∨ x = y) (last : finalIneq L a b x y = true)
    (h : tryRow L (a,b,ls) (L-i,L-s,rs) = true) :
    ∃ k, k ∣ C ∧ both L a b x y w z s i k = true := by
  unfold tryRow at h
  dsimp only at h
  change stageStart L a b (Nat.sub L (L-s)) (Nat.sub L (L-i)) 605404800 _ = true at h
  rw [back hiL,back hsL] at h
  obtain ⟨k,hk,r⟩ := stageStart_ok d d.multiple h
  by_cases hab : a = b
  · have hbe : Nat.beq a b = true := by subst b; exact Nat.beq_refl a
    rw [hbe] at r
    change repeatedFirst L a b s i ls rs k = true at r
    have q := every_ok r hu
    change stageZ L a b (Nat.sub L (L-z)) s i k _ = true at q
    rw [back hzL] at q
    obtain ⟨t,ht,v⟩ := stageZ_ok d hk q
    have vx := every_ok v hx
    obtain ⟨m,hm,g⟩ := stageX_ok d ht vx
    exact finish_ok d hy hw hwL gap hm g
  · have hbe : Nat.beq a b = false := by
      cases e : Nat.beq a b with
      | false => rfl
      | true => exact False.elim (hab (Nat.eq_of_beq_eq_true e))
    rw [hbe] at r
    change repeatedSecond L a b s i ls rs k = true at r
    obtain rfl := eq.resolve_left hab
    have rx := every_ok r hx
    have q := bool_if rx last
    obtain ⟨t,ht,v⟩ := equalX_ok d hk q
    have p := every_ok v hu
    change equalZ L a b x x (Nat.sub L (L-z)) s i t _ = true at p
    rw [back hzL] at p
    obtain ⟨m,hm,g⟩ := equalZ_ok d ht p
    exact finish_ok d List.mem_cons_self hw hwL gap hm g

/- The two halves of the search satisfy the same inequalities. -/
def Good (L C a b x y : ℕ) : Prop :=
  let r := (x-a)*(x-b)
  0 < a ∧ a ≤ b ∧ b < x ∧ x ≤ y ∧
  r*(7*r)^7 ≤ (7*r+x*(2*x-a-b))^7*(a*b) ∧
  a*b*L^7 ≤ r*(L-x)^7 ∧
  a*b*L^7 ≤ (y-a)*(y-b)*(L-y)^7 ∧
  a*b*L*(y+1)^6 ≤ C ∧
  a*(x-a)*(y-a)*(L-a)^6 ≤ b*(x-b)*(y-b)*(L-b)^6

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem scale_up (hl : L ≤ 197) (h : Good L C a b x y) (hy : y < L) :
    a*b*197^7 ≤ (x-a)*(x-b)*(197-x)^7 := by
  rcases h with ⟨ha,hb,hx,hxy,_,hs,_⟩
  have hi : (L-x)*197 ≤ (197-x)*L := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm L 197]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left x hl) _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L^7 from Nat.pow_pos (lt_of_le_of_lt (Nat.zero_le y) hy))
  calc
    _ = a*b*L^7*197^7 := by ac_rfl
    _ ≤ (x-a)*(x-b)*(L-x)^7*197^7 := Nat.mul_le_mul_right _ hs
    _ = (x-a)*(x-b)*((L-x)*197)^7 := by rw [mul_pow]; ac_rfl
    _ ≤ (x-a)*(x-b)*((197-x)*L)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 7)
    _ = _ := by rw [mul_pow]; ac_rfl

theorem scale_mono {c d : ℕ} (hc : c ≤ a) (hd : d ≤ b)
    (h : a*b*197^7 ≤ (x-a)*(x-b)*(197-x)^7) :
    c*d*197^7 ≤ (x-c)*(x-d)*(197-x)^7 :=
  le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hd))
    (le_trans h (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.sub_le_sub_left hc x) (Nat.sub_le_sub_left hd x))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem edgeLimits : ∀ n : Fin 198,
    let t := n.val
    (t-14)*(t-14)*(197-t)^7 < 14*14*197^7 ∧
    (t-1)*(t-55)*(197-t)^7 < 1*55*197^7 ∧
    (150 ≤ t → (t-1)*(t-1)*(197-t)^7 < 1*1*197^7) := by
  intro n
  have he : every (rangeB 0 198 (fun _ => true)) (fun t =>
      decide ((t-14)*(t-14)*(197-t)^7 < 14*14*197^7 ∧
      (t-1)*(t-55)*(197-t)^7 < 1*55*197^7 ∧
      (150 ≤ t → (t-1)*(t-1)*(197-t)^7 < 1*1*197^7))) = true := by decide +kernel
  have mem : n.val ∈ rangeB 0 198 (fun _ => true) := range_mem (Nat.zero_le n.val) n.isLt rfl
  have ok := every_ok he mem
  exact of_decide_eq_true ok

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem seedSize (ha : 1 ≤ a) (hb : a ≤ b) (hx : x < 198)
    (sc : a*b*197^7 ≤ (x-a)*(x-b)*(197-x)^7) :
    a ≤ 13 ∧ b < 55 ∧ x < 150 := by
  have e := edgeLimits ⟨x,hx⟩
  have hb1 : 1 ≤ b := ha.trans hb
  refine ⟨Nat.le_of_not_lt (fun h => ?_), Nat.lt_of_not_ge (fun h => ?_),
    Nat.lt_of_not_ge (fun h => ?_)⟩
  · exact (not_lt_of_ge (scale_mono (show 14 ≤ a from h) (show 14 ≤ b from Nat.le_trans h hb) sc)) e.1
  · exact (not_lt_of_ge (scale_mono ha h sc)) e.2.1
  · exact (not_lt_of_ge (scale_mono ha hb1 sc)) (e.2.2 h)

theorem scale_ok (q : a*b*L^7 ≤ (x-a)*(x-b)*(L-x)^7) : scale L a b x = true :=
  Eq.mpr Nat.ble_eq q

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem seedBounds (h : Good L C a b x y) (hy : y < L) (hl : L ≤ 197) :
    a ≤ 13 ∧ b < 55 ∧ x < 150 ∧ capable a b x = true := by
  have sc := scale_up hl h hy
  have hx : x < 198 :=
    Nat.lt_succ_of_le (le_trans h.2.2.2.1 (le_trans hy.le hl))
  have e := seedSize h.1 h.2.1 hx sc
  refine ⟨e.1,e.2.1,e.2.2,?_⟩
  unfold capable
  apply decide_eq_true
  exact ⟨sc, h.2.2.2.2.1⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq1 : data1 = initial 1 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq2 : data2 = initial 2 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq3 : data3 = initial 3 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq4 : data4 = initial 4 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq5 : data5 = initial 5 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq6 : data6 = initial 6 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq7 : data7 = initial 7 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq8 : data8 = initial 8 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq9 : data9 = initial 9 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq10 : data10 = initial 10 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq11 : data11 = initial 11 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq12 : data12 = initial 12 := by decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem dataEq13 : data13 = initial 13 := by decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem startingPoints {u : Seed} (ha : 0 < a) (hua : a ≤ 13) (h : u ∈ initial a) : u ∈ seeds := by
  unfold seeds
  rw [dataEq1, dataEq2, dataEq3, dataEq4, dataEq5, dataEq6, dataEq7, dataEq8, dataEq9, dataEq10, dataEq11, dataEq12, dataEq13]
  simp only [List.mem_append]
  interval_cases a
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/- When neither of the first two entries coincide, the repetition on
this side must be x = y. The other side retains all admissible choices. -/
def paired (L : ℕ) (s : Seed) : Row :=
  let a := s.1
  let b := s.2.1
  Bool.rec
    (a,b,collect s.2.2 (fun t => (t,[t])) (fun e =>
      Bool.rec false (finalIneq L a b e.1 e.1) (scale L a b e.1)))
    (chooseRow L s) (Nat.beq a b)

def leftRows (L : ℕ) : List Row :=
  collect seeds (paired L) (fun r => nonemptyB r.2.2)

def code (c d : ℕ) := Nat.add (Nat.mul c 64) d

def bucket (lo hi : ℕ) : List Seed :=
  collect seeds (fun e => e) (fun e =>
    let k := code e.1 e.2.1
    Bool.rec false (Nat.blt k hi) (Nat.ble lo k))

def block (L lo hi : ℕ) : Bool :=
  scan L (leftRows L) (rows L (bucket lo hi))
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem available (h : Good L C a b x y) (hy : y < L) (hl : L ≤ 197)
    (hC : C ≤ limit L) :
    ∃ xs ys, (a,b,xs) ∈ seeds ∧ x ∈ xs ∧ (x,ys) ∈ (chooseRow L (a,b,xs)).2.2 ∧
      y ∈ ys ∧ finalIneq L a b x y = true ∧ scale L a b x = true := by
  obtain ⟨ha',hb',hx',hp⟩ := seedBounds h hy hl
  rcases h with ⟨ha,hb,hx,hxy,_,h1,h2,h3,h4⟩
  let xs := rangeB (b+1) 150 (capable a b)
  have hxs : x ∈ xs := range_mem hx hx' hp
  have hseed : (a,b,xs) ∈ seeds := by
    apply startingPoints ha ha'
    unfold initial
    apply collect_mem (u := b)
    · exact range_mem hb hb' rfl
    · exact nonemptyB_of_mem hxs
  have hys : y ∈ rootYs L a b := by
    unfold rootYs
    dsimp only
    apply range_mem (show Nat.succ b ≤ y by omega) hy
    have bd : Nat.ble (Nat.pow (Nat.succ y) 6)
        (Nat.div (limit L) (Nat.mul (Nat.mul a b) L)) = true := by
      rw [Nat.ble_eq]
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos ha (ha.trans_le hb)) (lt_of_le_of_lt (Nat.zero_le y) hy))).2
      rw [mul_comm]
      exact h3.trans hC
    rw [bd]
    exact scale_ok h2
  have he : finalIneq L a b x y = true := Eq.mpr Nat.ble_eq h4
  have hs : scale L a b x = true := Eq.mpr Nat.ble_eq h1
  let ys := Bool.rec (motive := fun _ => List ℕ) []
      (collect (rootYs L a b) (fun t => t) (fun t =>
        Bool.rec false (Bool.rec (finalIneq L a b x t) true (Nat.beq a b)) (Nat.ble x t)))
      (scale L a b x)
  have hmem : y ∈ ys := by
    unfold ys
    rw [hs]
    apply collect_mem (u := y) hys
    have hlxy : Nat.ble x y = true := Eq.mpr Nat.ble_eq hxy
    rw [hlxy,he]
    cases Nat.beq a b <;> rfl
  let pick (t : ℕ) := (t, Bool.rec (motive := fun _ => List ℕ) []
    (collect (rootYs L a b) (fun q => q) (fun q =>
      Bool.rec false (Bool.rec (finalIneq L a b t q) true (Nat.beq a b)) (Nat.ble t q)))
    (scale L a b t))
  have hxmem := collect_mem (f := pick) (p := fun e => nonemptyB e.2)
    hxs (nonemptyB_of_mem hmem)
  exact ⟨xs,ys,hseed,hxs,hxmem,hmem,he,hs⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem selectLeft {xs ys : List ℕ} (hs : (a,b,xs) ∈ seeds) (hx : x ∈ xs)
    (hl : (x,ys) ∈ (chooseRow L (a,b,xs)).2.2) (hy : y ∈ ys)
    (hf : finalIneq L a b x y = true) (hc : scale L a b x = true)
    (he : a = b ∨ x = y) :
    ∃ ls zs, (a,b,ls) ∈ leftRows L ∧ (x,zs) ∈ ls ∧ y ∈ zs := by
  by_cases hab : a = b
  · have ep : paired L (a,b,xs) = chooseRow L (a,b,xs) := by
      subst b
      unfold paired
      dsimp only
      rw [Nat.beq_refl]
    have hm := collect_mem (f := paired L) (p := fun r => nonemptyB r.2.2) hs
    rw [ep] at hm
    exact ⟨_,ys,hm (nonemptyB_of_mem hl), hl, hy⟩
  · obtain rfl := he.resolve_left hab
    have hbe : Nat.beq a b = false := by
      cases e : Nat.beq a b with
      | false => rfl
      | true => exact False.elim (hab (Nat.eq_of_beq_eq_true e))
    let f (t : ℕ) := (t,[t])
    let p (e : ℕ × List ℕ) := Bool.rec (motive := fun _ => Bool) false
      (finalIneq L a b e.1 e.1) (scale L a b e.1)
    have ep : paired L (a,b,xs) = (a,b,collect xs f p) := by
      unfold paired
      dsimp only
      rw [hbe]
    have hm := collect_mem (f := paired L) (p := fun r => nonemptyB r.2.2) hs
    rw [ep] at hm
    have hp : p (f x) = true := by
      unfold p f
      dsimp only
      rw [hc]
      exact hf
    have he' := collect_mem (f := f) (p := p) hx hp
    exact ⟨_,[x],hm (nonemptyB_of_mem he'),he',List.mem_cons_self⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem reflected (h : Covers L a b x y w z s i C)
    (h1 : a ≤ L) (h2 : b ≤ L) (h3 : x ≤ L) (h4 : y ≤ L)
    (h5 : w ≤ L) (h6 : z ≤ L) (h7 : s ≤ L) (h8 : i ≤ L) :
    Covers L (L-i) (L-s) (L-z) (L-w) (L-y) (L-x) (L-b) (L-a) C := by
  have diff (u v : ℕ) (hu : u ≤ L) (hv : v ≤ L) : (L-u) - (L-v) = v-u := by omega
  refine ⟨h.pos, h.bound, h.multiple, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change L * (L-i) * (L-s) * (L-x) * (L-y) ∣ C
    have he : L * (L-i) * (L-s) * (L-x) * (L-y) = L * (L-i) * (L-s) * (L-x) * (L-y) := by
      ac_rfl
    rw [he]
    exact h.pL
  · change L * (L-(L-a)) * (L-(L-b)) * (L-(L-z)) * (L-(L-w)) ∣ C
    have he : L * (L-(L-a)) * (L-(L-b)) * (L-(L-z)) * (L-(L-w)) = L * a * b * z * w := by
      simp (disch := assumption) only [Nat.sub_sub_self]
    rw [he]
    exact h.p0
  · change (L-i) * ((L-b)-(L-i)) * ((L-a)-(L-i)) * ((L-z)-(L-i)) * ((L-w)-(L-i)) ∣ C
    have he : (L-i) * ((L-b)-(L-i)) * ((L-a)-(L-i)) * ((L-z)-(L-i)) * ((L-w)-(L-i)) = (L-i) * (i-a) * (i-b) * (i-z) * (i-w) := by
      simp (disch := assumption) only [diff]
      ac_rfl
    rw [he]
    exact h.pi
  · change (L-s) * ((L-b)-(L-s)) * ((L-a)-(L-s)) * ((L-z)-(L-s)) * ((L-w)-(L-s)) ∣ C
    have he : (L-s) * ((L-b)-(L-s)) * ((L-a)-(L-s)) * ((L-z)-(L-s)) * ((L-w)-(L-s)) = (L-s) * (s-a) * (s-b) * (s-z) * (s-w) := by
      simp (disch := assumption) only [diff]
      ac_rfl
    rw [he]
    exact h.ps
  · change (L-(L-a)) * ((L-a)-(L-i)) * ((L-a)-(L-s)) * ((L-a)-(L-x)) * ((L-a)-(L-y)) ∣ C
    have he : (L-(L-a)) * ((L-a)-(L-i)) * ((L-a)-(L-s)) * ((L-a)-(L-x)) * ((L-a)-(L-y)) = a * (s-a) * (i-a) * (x-a) * (y-a) := by
      simp (disch := assumption) only [Nat.sub_sub_self, diff]
      ac_rfl
    rw [he]
    exact h.pa
  · change (L-(L-b)) * ((L-b)-(L-i)) * ((L-b)-(L-s)) * ((L-b)-(L-x)) * ((L-b)-(L-y)) ∣ C
    have he : (L-(L-b)) * ((L-b)-(L-i)) * ((L-b)-(L-s)) * ((L-b)-(L-x)) * ((L-b)-(L-y)) = b * (s-b) * (i-b) * (x-b) * (y-b) := by
      simp (disch := assumption) only [Nat.sub_sub_self, diff]
      ac_rfl
    rw [he]
    exact h.pb
  · change (L-(L-z)) * ((L-z)-(L-i)) * ((L-z)-(L-s)) * ((L-x)-(L-z)) * ((L-y)-(L-z)) ∣ C
    have he : (L-(L-z)) * ((L-z)-(L-i)) * ((L-z)-(L-s)) * ((L-x)-(L-z)) * ((L-y)-(L-z)) = z * (i-z) * (s-z) * (z-x) * (z-y) := by
      simp (disch := assumption) only [Nat.sub_sub_self, diff]
    rw [he]
    exact h.pz
  · change (L-(L-w)) * ((L-w)-(L-i)) * ((L-w)-(L-s)) * ((L-x)-(L-w)) * ((L-y)-(L-w)) ∣ C
    have he : (L-(L-w)) * ((L-w)-(L-i)) * ((L-w)-(L-s)) * ((L-x)-(L-w)) * ((L-y)-(L-w)) = w * (i-w) * (s-w) * (w-x) * (w-y) := by
      simp (disch := assumption) only [Nat.sub_sub_self, diff]
    rw [he]
    exact h.pw
  · change (L-x) * ((L-a)-(L-x)) * ((L-b)-(L-x)) * ((L-x)-(L-z)) * ((L-x)-(L-w)) ∣ C
    have he : (L-x) * ((L-a)-(L-x)) * ((L-b)-(L-x)) * ((L-x)-(L-z)) * ((L-x)-(L-w)) = (L-x) * (x-a) * (x-b) * (z-x) * (w-x) := by
      simp (disch := assumption) only [diff]
    rw [he]
    exact h.px
  · change (L-y) * ((L-a)-(L-y)) * ((L-b)-(L-y)) * ((L-y)-(L-z)) * ((L-y)-(L-w)) ∣ C
    have he : (L-y) * ((L-a)-(L-y)) * ((L-b)-(L-y)) * ((L-y)-(L-z)) * ((L-y)-(L-w)) = (L-y) * (y-a) * (y-b) * (z-y) * (w-y) := by
      simp (disch := assumption) only [diff]
    rw [he]
    exact h.py
theorem normPos {u v : ℕ} (h : u ≤ v) : ((v:ℤ)-u).natAbs = v-u := by
  rw [← Int.ofNat_sub h]
  rfl

theorem normNeg {u v : ℕ} (h : v ≤ u) : ((v:ℤ)-u).natAbs = u-v := by
  rw [← Int.natAbs_neg, neg_sub]
  exact normPos h

/- Taking absolute values of the ten given integer divisibilities
recovers the products in Covers, in the order used by the sieve. -/
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem incoming (cp : 0 < C) (cv : 605404800 ∣ C) (cb : 65536 * C ≤ L ^ 9)
    (qab : a ≤ b) (qbx : b < x) (qxy : x ≤ y) (qyw : y+5 ≤ w)
    (qwz : w ≤ z) (qzs : z < s) (qsi : s ≤ i) (qiL : i < L)
    (hV : ∀ t ∈ ([0,x,y,s,i] : List ℕ), ((t:ℤ)-a)*(t-b)*(t-w)*(t-z)*(t-L) ∣ (C:ℤ))
    (hU : ∀ t ∈ ([a,b,w,z,L] : List ℕ), (t:ℤ)*(t-x)*(t-y)*(t-s)*(t-i) ∣ (C:ℤ)) :
    Covers L a b x y w z s i C := by
  refine ⟨cp, (Nat.le_div_iff_mul_le (by decide : 0 < 65536)).2 (by rwa [mul_comm]),
    cv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hj := Int.natAbs_dvd_natAbs.mpr (hV 0 (by simp))
    simp only [Int.natAbs_mul] at hj
    rw [normNeg (u := a) (v := 0) (by omega)] at hj
    rw [normNeg (u := b) (v := 0) (by omega)] at hj
    rw [normNeg (u := w) (v := 0) (by omega)] at hj
    rw [normNeg (u := z) (v := 0) (by omega)] at hj
    rw [normNeg (u := L) (v := 0) (by omega)] at hj
    change (a-0) * (b-0) * (w-0) * (z-0) * (L-0) ∣ C at hj
    change L * a * b * z * w ∣ C
    have he : L * a * b * z * w = (a-0) * (b-0) * (w-0) * (z-0) * (L-0) := by
      simp only [Nat.sub_zero]
      ac_rfl
    exact he.symm ▸ hj
  · have hj := Int.natAbs_dvd_natAbs.mpr (hU L (by simp))
    simp only [Int.natAbs_mul] at hj
    rw [normPos (u := x) (v := L) (by omega)] at hj
    rw [normPos (u := y) (v := L) (by omega)] at hj
    rw [normPos (u := s) (v := L) (by omega)] at hj
    rw [normPos (u := i) (v := L) (by omega)] at hj
    change L * (L-x) * (L-y) * (L-s) * (L-i) ∣ C at hj
    change L * (L-i) * (L-s) * (L-x) * (L-y) ∣ C
    have he : L * (L-i) * (L-s) * (L-x) * (L-y) = L * (L-x) * (L-y) * (L-s) * (L-i) := by
      ac_rfl
    exact he.symm ▸ hj
  · have hj := Int.natAbs_dvd_natAbs.mpr (hU a (by simp))
    simp only [Int.natAbs_mul] at hj
    rw [normNeg (u := x) (v := a) (by omega)] at hj
    rw [normNeg (u := y) (v := a) (by omega)] at hj
    rw [normNeg (u := s) (v := a) (by omega)] at hj
    rw [normNeg (u := i) (v := a) (by omega)] at hj
    change a * (x-a) * (y-a) * (s-a) * (i-a) ∣ C at hj
    change a * (s-a) * (i-a) * (x-a) * (y-a) ∣ C
    have he : a * (s-a) * (i-a) * (x-a) * (y-a) = a * (x-a) * (y-a) * (s-a) * (i-a) := by
      ac_rfl
    exact he.symm ▸ hj
  · have hj := Int.natAbs_dvd_natAbs.mpr (hU b (by simp))
    simp only [Int.natAbs_mul] at hj
    rw [normNeg (u := x) (v := b) (by omega)] at hj
    rw [normNeg (u := y) (v := b) (by omega)] at hj
    rw [normNeg (u := s) (v := b) (by omega)] at hj
    rw [normNeg (u := i) (v := b) (by omega)] at hj
    change b * (x-b) * (y-b) * (s-b) * (i-b) ∣ C at hj
    change b * (s-b) * (i-b) * (x-b) * (y-b) ∣ C
    have he : b * (s-b) * (i-b) * (x-b) * (y-b) = b * (x-b) * (y-b) * (s-b) * (i-b) := by
      ac_rfl
    exact he.symm ▸ hj
  · have hj := Int.natAbs_dvd_natAbs.mpr (hV i (by simp))
    simp only [Int.natAbs_mul] at hj
    rw [normPos (u := a) (v := i) (by omega)] at hj
    rw [normPos (u := b) (v := i) (by omega)] at hj
    rw [normPos (u := w) (v := i) (by omega)] at hj
    rw [normPos (u := z) (v := i) (by omega)] at hj
    rw [normNeg (u := L) (v := i) (by omega)] at hj
    change (i-a) * (i-b) * (i-w) * (i-z) * (L-i) ∣ C at hj
    change (L-i) * (i-a) * (i-b) * (i-z) * (i-w) ∣ C
    have he : (L-i) * (i-a) * (i-b) * (i-z) * (i-w) = (i-a) * (i-b) * (i-w) * (i-z) * (L-i) := by
      ac_rfl
    exact he.symm ▸ hj
  · have hj := Int.natAbs_dvd_natAbs.mpr (hV s (by simp))
    simp only [Int.natAbs_mul] at hj
    rw [normPos (u := a) (v := s) (by omega)] at hj
    rw [normPos (u := b) (v := s) (by omega)] at hj
    rw [normPos (u := w) (v := s) (by omega)] at hj
    rw [normPos (u := z) (v := s) (by omega)] at hj
    rw [normNeg (u := L) (v := s) (by omega)] at hj
    change (s-a) * (s-b) * (s-w) * (s-z) * (L-s) ∣ C at hj
    change (L-s) * (s-a) * (s-b) * (s-z) * (s-w) ∣ C
    have he : (L-s) * (s-a) * (s-b) * (s-z) * (s-w) = (s-a) * (s-b) * (s-w) * (s-z) * (L-s) := by
      ac_rfl
    exact he.symm ▸ hj
  · have hj := Int.natAbs_dvd_natAbs.mpr (hV x (by simp))
    simp only [Int.natAbs_mul] at hj
    rw [normPos (u := a) (v := x) (by omega)] at hj
    rw [normPos (u := b) (v := x) (by omega)] at hj
    rw [normNeg (u := w) (v := x) (by omega)] at hj
    rw [normNeg (u := z) (v := x) (by omega)] at hj
    rw [normNeg (u := L) (v := x) (by omega)] at hj
    change (x-a) * (x-b) * (w-x) * (z-x) * (L-x) ∣ C at hj
    change (L-x) * (x-a) * (x-b) * (z-x) * (w-x) ∣ C
    have he : (L-x) * (x-a) * (x-b) * (z-x) * (w-x) = (x-a) * (x-b) * (w-x) * (z-x) * (L-x) := by
      ac_rfl
    exact he.symm ▸ hj
  · have hj := Int.natAbs_dvd_natAbs.mpr (hV y (by simp))
    simp only [Int.natAbs_mul] at hj
    rw [normPos (u := a) (v := y) (by omega)] at hj
    rw [normPos (u := b) (v := y) (by omega)] at hj
    rw [normNeg (u := w) (v := y) (by omega)] at hj
    rw [normNeg (u := z) (v := y) (by omega)] at hj
    rw [normNeg (u := L) (v := y) (by omega)] at hj
    change (y-a) * (y-b) * (w-y) * (z-y) * (L-y) ∣ C at hj
    change (L-y) * (y-a) * (y-b) * (z-y) * (w-y) ∣ C
    have he : (L-y) * (y-a) * (y-b) * (z-y) * (w-y) = (y-a) * (y-b) * (w-y) * (z-y) * (L-y) := by
      ac_rfl
    exact he.symm ▸ hj
  · have hj := Int.natAbs_dvd_natAbs.mpr (hU z (by simp))
    simp only [Int.natAbs_mul] at hj
    rw [normPos (u := x) (v := z) (by omega)] at hj
    rw [normPos (u := y) (v := z) (by omega)] at hj
    rw [normNeg (u := s) (v := z) (by omega)] at hj
    rw [normNeg (u := i) (v := z) (by omega)] at hj
    change z * (z-x) * (z-y) * (s-z) * (i-z) ∣ C at hj
    change z * (i-z) * (s-z) * (z-x) * (z-y) ∣ C
    have he : z * (i-z) * (s-z) * (z-x) * (z-y) = z * (z-x) * (z-y) * (s-z) * (i-z) := by
      ac_rfl
    exact he.symm ▸ hj
  · have hj := Int.natAbs_dvd_natAbs.mpr (hU w (by simp))
    simp only [Int.natAbs_mul] at hj
    rw [normPos (u := x) (v := w) (by omega)] at hj
    rw [normPos (u := y) (v := w) (by omega)] at hj
    rw [normNeg (u := s) (v := w) (by omega)] at hj
    rw [normNeg (u := i) (v := w) (by omega)] at hj
    change w * (w-x) * (w-y) * (s-w) * (i-w) ∣ C at hj
    change w * (i-w) * (s-w) * (w-x) * (w-y) ∣ C
    have he : w * (i-w) * (s-w) * (w-x) * (w-y) = w * (w-x) * (w-y) * (s-w) * (i-w) := by
      ac_rfl
    exact he.symm ▸ hj
/- The final denominator comes from a scaled interpolation table.
   Each entry of the table uses the signed difference at one grid position.
   Reversing both lists and swapping them reflects the grid in its other
   diagonal. The two scalar outputs are invariant under this reflection. -/

def advance (t : State) (p q r d e : ℤ) : State :=
      let h := t.2.1
      let j := p*t.2.2.1-h
      let k := p*q*t.2.2.2.1-j
      let l := p*q*r*t.2.2.2.2.1-k
      (t.1*p*q*r*d*e,h*q*r*d*e,j*r*d*e,k*d*e,l*e,p*q*r*d*t.2.2.2.2.2-l)

def raw (g00 g01 g02 g03 g04 g10 g11 g12 g13 g14 g20 g21 g22 g23 g24 g30 g31 g32 g33 g34 g40 g41 g42 g43 g44 : ℤ) : ℤ × ℤ :=
  let v0 : State := (1,1,0,0,0,0)
  let v1 := advance v0 g00 g01 g02 g03 g04
  let v2 := advance v1 g10 g11 g12 g13 g14
  let v3 := advance v2 g20 g21 g22 g23 g24
  let v4 := advance v3 g30 g31 g32 g33 g34
  let v5 := advance v4 g40 g41 g42 g43 g44
  (v5.1,v5.2.2.2.2.2)

def out (L a b x y w z s i : ℕ) : ℤ × ℤ :=
  let A := interpolation L a b x y w z s i
  (A.1,A.2.2.2.2.2)

theorem grid (L a b x y w z s i : ℕ) :
    out L a b x y w z s i = raw
    ((a:ℤ)-(0:ℤ)) ((b:ℤ)-(0:ℤ)) ((w:ℤ)-(0:ℤ)) ((z:ℤ)-(0:ℤ)) ((L:ℤ)-(0:ℤ))
    ((a:ℤ)-(x:ℤ)) ((b:ℤ)-(x:ℤ)) ((w:ℤ)-(x:ℤ)) ((z:ℤ)-(x:ℤ)) ((L:ℤ)-(x:ℤ))
    ((a:ℤ)-(y:ℤ)) ((b:ℤ)-(y:ℤ)) ((w:ℤ)-(y:ℤ)) ((z:ℤ)-(y:ℤ)) ((L:ℤ)-(y:ℤ))
    ((a:ℤ)-(s:ℤ)) ((b:ℤ)-(s:ℤ)) ((w:ℤ)-(s:ℤ)) ((z:ℤ)-(s:ℤ)) ((L:ℤ)-(s:ℤ))
    ((a:ℤ)-(i:ℤ)) ((b:ℤ)-(i:ℤ)) ((w:ℤ)-(i:ℤ)) ((z:ℤ)-(i:ℤ)) ((L:ℤ)-(i:ℤ)) := by rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem reverseGrid (g00 g01 g02 g03 g04 g10 g11 g12 g13 g14 g20 g21 g22 g23 g24 g30 g31 g32 g33 g34 g40 g41 g42 g43 g44 : ℤ) :
    raw
    g00 g01 g02 g03 g04
    g10 g11 g12 g13 g14
    g20 g21 g22 g23 g24
    g30 g31 g32 g33 g34
    g40 g41 g42 g43 g44 = raw
    g44 g34 g24 g14 g04
    g43 g33 g23 g13 g03
    g42 g32 g22 g12 g02
    g41 g31 g21 g11 g01
    g40 g30 g20 g10 g00 := by
  unfold raw advance
  apply Prod.ext
  · dsimp only
    ac_rfl
  · dsimp only
    ring

theorem castProd (a b : ℕ) : (↑(Nat.mul a b) : ℤ) = (a:ℤ) * b := Nat.cast_mul a b
theorem castAdd (a b : ℕ) : (↑(Nat.add a b) : ℤ) = (a:ℤ) + b := Nat.cast_add a b

def interpret (v : ℕ × ℕ × ℕ) : ℤ × ℤ := (v.1, (v.2.1:ℤ) - v.2.2)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem evaluateGrid (g00 g01 g02 g03 g04 g10 g11 g12 g13 g14 g20 g21 g22 g23 g24 g30 g31 g32 g33 g34 g40 g41 g42 g43 g44 : ℕ) :
    raw
    (g00:ℤ) (g01:ℤ) (g02:ℤ) (g03:ℤ) (g04:ℤ)
    (-(g10:ℤ)) (-(g11:ℤ)) (g12:ℤ) (g13:ℤ) (g14:ℤ)
    (-(g20:ℤ)) (-(g21:ℤ)) (g22:ℤ) (g23:ℤ) (g24:ℤ)
    (-(g30:ℤ)) (-(g31:ℤ)) (-(g32:ℤ)) (-(g33:ℤ)) (g34:ℤ)
    (-(g40:ℤ)) (-(g41:ℤ)) (-(g42:ℤ)) (-(g43:ℤ)) (g44:ℤ) = interpret (magnitude
    g00 g01 g02 g03 g04
    g10 g11 g12 g13 g14
    g20 g21 g22 g23 g24
    g30 g31 g32 g33 g34
    g40 g41 g42 g43 g44) := by
  unfold raw advance interpret magnitude
  apply Prod.ext
  · dsimp only
    simp only [castProd]
    ring
  · dsimp only
    simp only [castProd,castAdd]
    ring

set_option maxHeartbeats 1000000 in
theorem reflectedGrid (ha : a ≤ L) (hb : b ≤ L) (hx : x ≤ L) (hy : y ≤ L)
    (hw : w ≤ L) (hz : z ≤ L) (hs : s ≤ L) (hi : i ≤ L) :
    out L (L-i) (L-s) (L-z) (L-w) (L-y) (L-x) (L-b) (L-a) = out L a b x y w z s i := by
  rw [grid, grid, reverseGrid]
  simp only [Int.ofNat_sub ha, Int.ofNat_sub hb, Int.ofNat_sub hx, Int.ofNat_sub hy,
    Int.ofNat_sub hw, Int.ofNat_sub hz, Int.ofNat_sub hs, Int.ofNat_sub hi]
  congr 1 <;> ring

set_option maxHeartbeats 1400000 in
theorem signedGrid (hab : a ≤ b) (hbx : b < x) (hxy : x ≤ y)
    (hyw : y+5 ≤ w) (hwz : w ≤ z) (hzs : z < s) (hsi : s ≤ i) (hiL : i < L) :
    out L a b x y w z s i = interpret (values L a b x y w z s i) := by
  unfold values
  rw [grid, ← evaluateGrid]
  have subEq (u v : ℕ) (h : v ≤ u) : (↑(Nat.sub u v) : ℤ) = (u:ℤ) - v := Int.ofNat_sub h
  simp (disch := omega) only [subEq, sub_zero, neg_sub]
theorem gapAbs (p q : ℕ) : ((p:ℤ) - q).natAbs = distanceN p q := by
  change ((p:ℤ) - q).natAbs = p - q + (q - p)
  rcases le_total q p with h | h
  · rw [normPos h,Nat.sub_eq_zero_of_le h,Nat.add_zero]
  · rw [normNeg h,Nat.sub_eq_zero_of_le h,Nat.zero_add]

theorem needed {v : ℕ × ℕ × ℕ} {p : ℤ × ℤ} (hp : p = interpret v)
    {k : ℕ} (hk : (k:ℤ) * p.2 ∣ p.1) :
    necessary v k = true := by
  rw [hp] at hk
  have h := Int.natAbs_dvd_natAbs.mpr hk
  change ((k:ℤ)*((v.2.1:ℤ)-v.2.2)).natAbs ∣ (v.1:ℤ).natAbs at h
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,gapAbs] at h
  unfold necessary
  change Nat.beq (v.1 % (k * distanceN v.2.1 v.2.2)) 0 = true
  rw [Nat.mod_eq_zero_of_dvd h]
  rfl

/- Coverage for one interval of the right-hand key. Only membership
of genuine candidates is needed. A search may include extra candidates. -/
def Region (L lo hi : ℕ) : Prop :=
  ∀ a b x y w z s i C : ℕ, L ≤ 197 →
  Covers L a b x y w z s i C → Good L C a b x y →
  Good L C (L-i) (L-s) (L-z) (L-w) →
  y+5 ≤ w → w ≤ z → z < s → s ≤ i → i < L →
  (a = b ∨ x = y) →
  lo ≤ code (L-i) (L-s) → code (L-i) (L-s) < hi →
  ∃ m, m ∣ C ∧ both L a b x y w z s i m = true

theorem splitRegion {lo hi : ℕ} (cut : ℕ) (h₁ : Region L lo cut) (h₂ : Region L cut hi) :
    Region L lo hi := by
  intro a b x y w z s i C hL d g g' hw hz hs hi' hil e low high
  rcases lt_or_ge (code (L-i) (L-s)) cut with h | h
  · exact h₁ a b x y w z s i C hL d g g' hw hz hs hi' hil e low h
  · exact h₂ a b x y w z s i C hL d g g' hw hz hs hi' hil e h high

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem block_ok {lo hi : ℕ} (hb : block L lo hi = true) : Region L lo hi := by
  intro a b x y w z s i C leL d g g' gap hwz hzs hsi hiL he low high
  have hac : 0 < a := g.1
  obtain ⟨xs,ys,left,xm,xv,ym,xlast,xsc⟩ := available g (by omega) leL d.bound
  obtain ⟨us,vs,right,_,uv,vm,_,_⟩ := available g' (by omega) leL d.bound
  obtain ⟨ls,ts,lh,tx,ty⟩ := selectLeft left xm xv ym xlast xsc he
  have hsel : (L-i,L-s,us) ∈ bucket lo hi := by
    apply collect_mem (u := (L-i,L-s,us)) right
    have hlo : Nat.ble lo (code (L-i) (L-s)) = true := Eq.mpr Nat.ble_eq low
    dsimp only
    rw [hlo]
    exact Eq.mpr Nat.blt_eq high
  have hr := collect_mem (f := chooseRow L) (p := fun s => nonemptyB s.2.2)
    hsel (nonemptyB_of_mem uv)
  unfold block scan at hb
  have row := every_ok hb lh
  have pair := every_ok row hr
  exact tryRow_ok d tx uv ty vm hiL.le (by omega) (by omega) (by omega) gap he xlast pair

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem lastTest_ok (d : Covers L a b x y w z s i C) (hm : m ∣ C)
    (h : lastTest L a b x y w z s i m = true)
    (hc : C = ((interpolation L a b x y w z s i).1 /
      (interpolation L a b x y w z s i).2.2.2.2.2).toNat)
    (hd : (C:ℤ)*(interpolation L a b x y w z s i).2.2.2.2.2 =
      (interpolation L a b x y w z s i).1) :
    conclusion L a b x y w z s i C (interpolation L a b x y w z s i) := by
  let A := interpolation L a b x y w z s i
  have hp : A.1 % ((m:ℤ)*A.2.2.2.2.2) = 0 := by
    apply Int.emod_eq_zero_of_dvd
    rw [← show (C:ℤ)*A.2.2.2.2.2 = A.1 from hd]
    exact mul_dvd_mul_right (by exact_mod_cast hm) _
  have hbound : 65536*C ≤ L^9 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 65536)).1 d.bound
  unfold lastTest at h
  dsimp only at h
  rw [if_pos hp, ← hc, if_pos ⟨d.pos,hbound⟩] at h
  exact of_decide_eq_true h

theorem first_ok {p q : Bool}
    (h : Bool.rec (motive := fun _ => Bool) false q p = true) : p = true := by
  cases p <;> simp_all

theorem second_ok {p q : Bool}
    (h : Bool.rec (motive := fun _ => Bool) false q p = true) : q = true := by
  cases p <;> simp_all

theorem useRegion (cert : Region L 0 13000) (hl : L ≤ 197)
    (d : Covers L a b x y w z s i C)
    (g : Good L C a b x y) (g' : Good L C (L-i) (L-s) (L-z) (L-w))
    (gap : y+5 ≤ w) (hwz : w ≤ z) (hzs : z < s) (hsi : s ≤ i) (hiL : i < L)
    (eq : a = b ∨ x = y) : ∃ k, k ∣ C ∧ both L a b x y w z s i k = true := by
  apply cert a b x y w z s i C hl d g g' gap hwz hzs hsi hiL eq (Nat.zero_le _)
  change (L-i)*64+(L-s) < 13000
  omega

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem full_ok (cert : Region L 0 13000) (hl : L ≤ 197)
    (hmul : (C:ℤ)*(out L a b x y w z s i).2 = (out L a b x y w z s i).1)
    (d : Covers L a b x y w z s i C)
    (g : Good L C a b x y) (g' : Good L C (L-i) (L-s) (L-z) (L-w))
    (gap : y+5 ≤ w) (hwz : w ≤ z) (hzs : z < s) (hsi : s ≤ i) (hiL : i < L)
    (eq : a = b ∨ x = y ∨ w = z ∨ s = i) :
    ∃ k, k ∣ C ∧ lastTest L a b x y w z s i k = true := by
  have can {k : ℕ} (hk : k ∣ C) :
      (k:ℤ)*(out L a b x y w z s i).2 ∣ (out L a b x y w z s i).1 := by
    rw [← hmul]
    exact mul_dvd_mul_right (by exact_mod_cast hk) _
  rcases or_assoc.mpr eq with same | mirror
  · obtain ⟨k,hk,h⟩ := useRegion cert hl d g g' gap hwz hzs hsi hiL same
    unfold both at h
    have q := needed (signedGrid g.2.1 g.2.2.1 g.2.2.2.1 gap hwz hzs hsi hiL) (can hk)
    have result := bool_if h q
    exact ⟨k,hk,first_ok result⟩
  · have ha := g.1
    have hb := g.2.1
    have hx := g.2.2.1
    have hy := g.2.2.2.1
    have haL : a ≤ L := by omega
    have hbL : b ≤ L := by omega
    have hxL : x ≤ L := by omega
    have hyL : y ≤ L := by omega
    have hwL : w ≤ L := by omega
    have hzL : z ≤ L := by omega
    have hsL : s ≤ L := by omega
    have dr := reflected d haL hbL hxL hyL hwL hzL hsL hiL.le
    have gr : Good L C (L-(L-a)) (L-(L-b)) (L-(L-x)) (L-(L-y)) := by
      rw [Nat.sub_sub_self haL,Nat.sub_sub_self hbL,Nat.sub_sub_self hxL,Nat.sub_sub_self hyL]
      exact g
    have er : L-i = L-s ∨ L-z = L-w := by omega
    obtain ⟨k,hk,h⟩ := useRegion cert hl dr g' gr (by omega) (by omega) (by omega)
      (by omega) (by omega) er
    unfold both at h
    have r := reflectedGrid haL hbL hxL hyL hwL hzL hsL hiL.le
    have e := signedGrid g'.2.1 g'.2.2.1 g'.2.2.2.1
      (show L-w+5 ≤ L-y by omega) (show L-y ≤ L-x by omega)
      (show L-x < L-b by omega) (show L-b ≤ L-a by omega) (show L-a < L by omega)
    have q := needed (r.symm.trans e) (can hk)
    have result := bool_if h q
    have last := second_ok result
    rw [Nat.sub_sub_self haL,Nat.sub_sub_self hbL,Nat.sub_sub_self hxL,Nat.sub_sub_self hyL,
      Nat.sub_sub_self hwL,Nat.sub_sub_self hzL,Nat.sub_sub_self hsL,Nat.sub_sub_self hiL.le] at last
    exact ⟨k,hk,last⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem resolve_case (cert : Region L 0 13000)
    (he : a = b ∨ x = y ∨ w = z ∨ s = i)
    (hc : C = ((interpolation L a b x y w z s i).1 /
      (interpolation L a b x y w z s i).2.2.2.2.2).toNat)
    (hL : L ≤ 197) (cp : 0 < C) (cv : 605404800 ∣ C) (cb : 65536*C ≤ L^9)
    (g : Good L C a b x y) (g' : Good L C (L-i) (L-s) (L-z) (L-w))
    (gap : y+5 ≤ w) (hwz : w ≤ z) (hzs : z < s) (hsi : s ≤ i) (hiL : i < L)
    (hmul : (C:ℤ)*(interpolation L a b x y w z s i).2.2.2.2.2 =
      (interpolation L a b x y w z s i).1)
    (hV : ∀ t ∈ ([0,x,y,s,i] : List ℕ), ((t:ℤ)-a)*(t-b)*(t-w)*(t-z)*(t-L) ∣ (C:ℤ))
    (hU : ∀ t ∈ ([a,b,w,z,L] : List ℕ), (t:ℤ)*(t-x)*(t-y)*(t-s)*(t-i) ∣ (C:ℤ)) :
    conclusion L a b x y w z s i C (interpolation L a b x y w z s i) := by
  have d := incoming cp cv cb g.2.1 g.2.2.1 g.2.2.2.1 gap hwz hzs hsi hiL hV hU
  obtain ⟨k,hk,last⟩ := full_ok cert hL hmul d g g' gap hwz hzs hsi hiL he
  exact lastTest_ok d hk last hc hmul

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem repeated_entries (full : ∀ L : ℕ, L ≤ 197 → Region L 0 13000) :
    OMA.R_oeis_a239066_R1_H3_R1_H2_R1.H1 := by
  intro L a b x y w z s i he step A D C good hL cp cv cb hleft hright gap hwz hzs hsi hiL _hd hmul U V hV hU
  exact @resolve_case L a b x y w z s i C (full L hL) he rfl hL cp cv cb
    hleft hright gap hwz hzs hsi hiL hmul hV hU
def Interval (lo hi : ℕ) : Prop := ∀ L : ℕ, lo ≤ L → L < hi → Region L 0 13000

theorem joinInterval {lo hi : ℕ} (k : ℕ) (p : Interval lo k) (q : Interval k hi) :
    Interval lo hi := by
  intro L a b
  rcases lt_or_ge L k with h | h
  · exact p L a h
  · exact q L h b

theorem one (L : ℕ) (q : Region L 0 13000) : Interval L (L+1) := by
  intro n h hn
  have e : n = L := by omega
  exact e.symm ▸ q

/- Below 33 the upper bound on C is smaller than its positive divisor. -/
theorem small : Interval 0 33 := by
  intro L _ h a b x y w z s i C hl d
  have h1 : 605404800 ≤ C := Nat.le_of_dvd d.pos d.multiple
  have h2 := Nat.pow_le_pow_left (show L ≤ 32 by omega) 9
  have h3 : C*65536 ≤ L^9 := (Nat.le_div_iff_mul_le (by decide : 0 < 65536)).1 d.bound
  omega

/- Each checked interval is split into disjoint ranges of the key 64c+d.
   The validity of a split does not depend on how the cut was chosen. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 24576 in
theorem span33 : Interval 33 177 := by
  refine (joinInterval 105
    (joinInterval 69
     (joinInterval 51
      (joinInterval 42
       (joinInterval 37
        (joinInterval 35
         (joinInterval 34
          (one 33 ?_)
          (one 34 ?_))
         (joinInterval 36
          (one 35 ?_)
          (one 36 ?_)))
        (joinInterval 39
         (joinInterval 38
          (one 37 ?_)
          (one 38 ?_))
         (joinInterval 40
          (one 39 ?_)
          (joinInterval 41
           (one 40 ?_)
           (one 41 ?_)))))
       (joinInterval 46
        (joinInterval 44
         (joinInterval 43
          (one 42 ?_)
          (one 43 ?_))
         (joinInterval 45
          (one 44 ?_)
          (one 45 ?_)))
        (joinInterval 48
         (joinInterval 47
          (one 46 ?_)
          (one 47 ?_))
         (joinInterval 49
          (one 48 ?_)
          (joinInterval 50
           (one 49 ?_)
           (one 50 ?_))))))
      (joinInterval 60
       (joinInterval 55
        (joinInterval 53
         (joinInterval 52
          (one 51 ?_)
          (one 52 ?_))
         (joinInterval 54
          (one 53 ?_)
          (one 54 ?_)))
        (joinInterval 57
         (joinInterval 56
          (one 55 ?_)
          (one 56 ?_))
         (joinInterval 58
          (one 57 ?_)
          (joinInterval 59
           (one 58 ?_)
           (one 59 ?_)))))
       (joinInterval 64
        (joinInterval 62
         (joinInterval 61
          (one 60 ?_)
          (one 61 ?_))
         (joinInterval 63
          (one 62 ?_)
          (one 63 ?_)))
        (joinInterval 66
         (joinInterval 65
          (one 64 ?_)
          (one 65 ?_))
         (joinInterval 67
          (one 66 ?_)
          (joinInterval 68
           (one 67 ?_)
           (one 68 ?_)))))))
     (joinInterval 87
      (joinInterval 78
       (joinInterval 73
        (joinInterval 71
         (joinInterval 70
          (one 69 ?_)
          (one 70 ?_))
         (joinInterval 72
          (one 71 ?_)
          (one 72 ?_)))
        (joinInterval 75
         (joinInterval 74
          (one 73 ?_)
          (one 74 ?_))
         (joinInterval 76
          (one 75 ?_)
          (joinInterval 77
           (one 76 ?_)
           (one 77 ?_)))))
       (joinInterval 82
        (joinInterval 80
         (joinInterval 79
          (one 78 ?_)
          (one 79 ?_))
         (joinInterval 81
          (one 80 ?_)
          (one 81 ?_)))
        (joinInterval 84
         (joinInterval 83
          (one 82 ?_)
          (one 83 ?_))
         (joinInterval 85
          (one 84 ?_)
          (joinInterval 86
           (one 85 ?_)
           (one 86 ?_))))))
      (joinInterval 96
       (joinInterval 91
        (joinInterval 89
         (joinInterval 88
          (one 87 ?_)
          (one 88 ?_))
         (joinInterval 90
          (one 89 ?_)
          (one 90 ?_)))
        (joinInterval 93
         (joinInterval 92
          (one 91 ?_)
          (one 92 ?_))
         (joinInterval 94
          (one 93 ?_)
          (joinInterval 95
           (one 94 ?_)
           (one 95 ?_)))))
       (joinInterval 100
        (joinInterval 98
         (joinInterval 97
          (one 96 ?_)
          (one 97 ?_))
         (joinInterval 99
          (one 98 ?_)
          (one 99 ?_)))
        (joinInterval 102
         (joinInterval 101
          (one 100 ?_)
          (one 101 ?_))
         (joinInterval 103
          (one 102 ?_)
          (joinInterval 104
           (one 103 ?_)
           (one 104 ?_))))))))
    (joinInterval 141
     (joinInterval 123
      (joinInterval 114
       (joinInterval 109
        (joinInterval 107
         (joinInterval 106
          (one 105 ?_)
          (one 106 ?_))
         (joinInterval 108
          (one 107 ?_)
          (one 108 ?_)))
        (joinInterval 111
         (joinInterval 110
          (one 109 ?_)
          (one 110 ?_))
         (joinInterval 112
          (one 111 ?_)
          (joinInterval 113
           (one 112 ?_)
           (one 113 ?_)))))
       (joinInterval 118
        (joinInterval 116
         (joinInterval 115
          (one 114 ?_)
          (one 115 ?_))
         (joinInterval 117
          (one 116 ?_)
          (one 117 ?_)))
        (joinInterval 120
         (joinInterval 119
          (one 118 ?_)
          (one 119 ?_))
         (joinInterval 121
          (one 120 (splitRegion 390 ?_ ?_))
          (joinInterval 122
           (one 121 ?_)
           (one 122 ?_))))))
      (joinInterval 132
       (joinInterval 127
        (joinInterval 125
         (joinInterval 124
          (one 123 ?_)
          (one 124 ?_))
         (joinInterval 126
          (one 125 ?_)
          (one 126 (splitRegion 261 ?_ ?_))))
        (joinInterval 129
         (joinInterval 128
          (one 127 ?_)
          (one 128 ?_))
         (joinInterval 130
          (one 129 ?_)
          (joinInterval 131
           (one 130 (splitRegion 268 ?_ ?_))
           (one 131 ?_)))))
       (joinInterval 136
        (joinInterval 134
         (joinInterval 133
          (one 132 (splitRegion 262 ?_ ?_))
          (one 133 ?_))
         (joinInterval 135
          (one 134 ?_)
          (one 135 (splitRegion 264 ?_ ?_))))
        (joinInterval 138
         (joinInterval 137
          (one 136 ?_)
          (one 137 ?_))
         (joinInterval 139
          (one 138 ?_)
          (joinInterval 140
           (one 139 ?_)
           (one 140 (splitRegion 148 ?_ (splitRegion 331 ?_ ?_)))))))))
     (joinInterval 159
      (joinInterval 150
       (joinInterval 145
        (joinInterval 143
         (joinInterval 142
          (one 141 ?_)
          (one 142 ?_))
         (joinInterval 144
          (one 143 (splitRegion 142 ?_ (splitRegion 456 ?_ ?_)))
          (one 144 (splitRegion 195 ?_ (splitRegion 393 ?_ ?_)))))
        (joinInterval 147
         (joinInterval 146
          (one 145 ?_)
          (one 146 ?_))
         (joinInterval 148
          (one 147 (splitRegion 134 ?_ (splitRegion 260 ?_ ?_)))
          (joinInterval 149
           (one 148 ?_)
           (one 149 ?_)))))
       (joinInterval 154
        (joinInterval 152
         (joinInterval 151
          (one 150 (splitRegion 261 (splitRegion 136 ?_ ?_) (splitRegion 522 ?_ ?_)))
          (one 151 ?_))
         (joinInterval 153
          (one 152 (splitRegion 271 ?_ ?_))
          (one 153 (splitRegion 272 ?_ ?_))))
        (joinInterval 156
         (joinInterval 155
          (one 154 (splitRegion 260 (splitRegion 137 ?_ ?_) (splitRegion 392 ?_ ?_)))
          (one 155 (splitRegion 521 ?_ ?_)))
         (joinInterval 157
          (one 156 (splitRegion 260 (splitRegion 137 ?_ ?_) (splitRegion 392 ?_ ?_)))
          (joinInterval 158
           (one 157 ?_)
           (one 158 ?_))))))
      (joinInterval 168
       (joinInterval 163
        (joinInterval 161
         (joinInterval 160
          (one 159 (splitRegion 459 ?_ ?_))
          (one 160 (splitRegion 196 (splitRegion 130 ?_ ?_) (splitRegion 325 ?_ (splitRegion 585 ?_ ?_)))))
         (joinInterval 162
          (one 161 (splitRegion 217 ?_ ?_))
          (one 162 (splitRegion 144 ?_ (splitRegion 276 ?_ ?_)))))
        (joinInterval 165
         (joinInterval 164
          (one 163 ?_)
          (one 164 (splitRegion 276 ?_ ?_)))
         (joinInterval 166
          (one 165 (splitRegion 260 (splitRegion 102 ?_ (splitRegion 195 ?_ ?_)) (splitRegion 336 ?_ (splitRegion 524 ?_ ?_))))
          (joinInterval 167
           (one 166 ?_)
           (one 167 ?_)))))
       (joinInterval 172
        (joinInterval 170
         (joinInterval 169
          (one 168 (splitRegion 202 (splitRegion 92 ?_ (splitRegion 141 ?_ ?_)) (splitRegion 390 (splitRegion 267 ?_ ?_) (splitRegion 520 ?_ ?_))))
          (one 169 (splitRegion 195 ?_ (splitRegion 338 ?_ ?_))))
         (joinInterval 171
          (one 170 (splitRegion 155 ?_ (splitRegion 338 ?_ ?_)))
          (one 171 (splitRegion 142 ?_ (splitRegion 333 ?_ ?_)))))
        (joinInterval 174
         (joinInterval 173
          (one 172 (splitRegion 196 ?_ (splitRegion 651 ?_ ?_)))
          (one 173 (splitRegion 589 ?_ ?_)))
         (joinInterval 175
          (one 174 (splitRegion 145 ?_ (splitRegion 272 ?_ ?_)))
          (joinInterval 176
           (one 175 (splitRegion 200 (splitRegion 90 ?_ (splitRegion 142 ?_ ?_)) (splitRegion 332 (splitRegion 263 ?_ ?_) (splitRegion 520 ?_ ?_))))
           (one 176 (splitRegion 215 (splitRegion 136 (splitRegion 90 ?_ ?_) (splitRegion 195 ?_ ?_)) (splitRegion 334 (splitRegion 270 ?_ ?_) (splitRegion 455 ?_ ?_))))))))))))
  all_goals apply block_ok
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24576 in
theorem span177 : Interval 177 198 := by
  refine (joinInterval 187
    (joinInterval 182
     (joinInterval 179
      (joinInterval 178
       (one 177 (splitRegion 261 ?_ ?_))
       (one 178 (splitRegion 268 ?_ ?_)))
      (joinInterval 180
       (one 179 (splitRegion 390 ?_ ?_))
       (joinInterval 181
        (one 180 (splitRegion 221 (splitRegion 133 (splitRegion 86 ?_ ?_) (splitRegion 151 ?_ (splitRegion 199 ?_ ?_))) (splitRegion 390 (splitRegion 275 ?_ ?_) (splitRegion 455 ?_ (splitRegion 585 ?_ ?_)))))
        (one 181 (splitRegion 455 ?_ ?_)))))
     (joinInterval 184
      (joinInterval 183
       (one 182 (splitRegion 264 (splitRegion 136 (splitRegion 88 ?_ ?_) (splitRegion 161 ?_ (splitRegion 209 ?_ ?_))) (splitRegion 390 (splitRegion 325 ?_ ?_) (splitRegion 455 ?_ (splitRegion 524 ?_ ?_)))))
       (one 183 (splitRegion 208 ?_ (splitRegion 526 ?_ ?_))))
      (joinInterval 185
       (one 184 (splitRegion 203 (splitRegion 99 ?_ ?_) (splitRegion 333 ?_ (splitRegion 520 ?_ ?_))))
       (joinInterval 186
        (one 185 (splitRegion 264 (splitRegion 138 ?_ ?_) (splitRegion 520 ?_ ?_)))
        (one 186 (splitRegion 214 (splitRegion 137 ?_ ?_) (splitRegion 400 ?_ ?_)))))))
    (joinInterval 192
     (joinInterval 189
      (joinInterval 188
       (one 187 (splitRegion 260 (splitRegion 100 ?_ (splitRegion 158 ?_ ?_)) (splitRegion 336 ?_ (splitRegion 585 ?_ ?_))))
       (one 188 (splitRegion 272 (splitRegion 146 ?_ ?_) (splitRegion 526 ?_ ?_))))
      (joinInterval 190
       (one 189 (splitRegion 202 (splitRegion 98 (splitRegion 79 ?_ ?_) (splitRegion 138 ?_ (splitRegion 195 ?_ ?_))) (splitRegion 333 (splitRegion 260 ?_ (splitRegion 274 ?_ ?_)) (splitRegion 394 ?_ (splitRegion 520 ?_ ?_)))))
       (joinInterval 191
        (one 190 (splitRegion 260 (splitRegion 108 ?_ (splitRegion 160 ?_ ?_)) (splitRegion 455 (splitRegion 330 ?_ ?_) (splitRegion 780 ?_ ?_))))
        (one 191 (splitRegion 276 ?_ ?_)))))
     (joinInterval 195
      (joinInterval 193
       (one 192 (splitRegion 260 (splitRegion 131 (splitRegion 86 ?_ ?_) (splitRegion 152 ?_ (splitRegion 202 ?_ ?_))) (splitRegion 400 (splitRegion 277 ?_ (splitRegion 337 ?_ ?_)) (splitRegion 520 ?_ (splitRegion 650 ?_ ?_)))))
       (joinInterval 194
        (one 193 (splitRegion 272 ?_ ?_))
        (one 194 (splitRegion 201 ?_ (splitRegion 401 ?_ ?_)))))
      (joinInterval 196
       (one 195 (splitRegion 260 (splitRegion 138 (splitRegion 82 ?_ (splitRegion 103 ?_ ?_)) (splitRegion 157 ?_ (splitRegion 204 ?_ ?_))) (splitRegion 390 (splitRegion 270 ?_ (splitRegion 327 ?_ ?_)) (splitRegion 521 (splitRegion 455 ?_ ?_) (splitRegion 650 ?_ ?_)))))
       (joinInterval 197
        (one 196 (splitRegion 269 (splitRegion 151 (splitRegion 88 ?_ (splitRegion 131 ?_ ?_)) (splitRegion 199 ?_ (splitRegion 223 ?_ ?_))) (splitRegion 402 (splitRegion 326 ?_ (splitRegion 390 ?_ ?_)) (splitRegion 521 ?_ (splitRegion 650 ?_ ?_)))))
        (one 197 (splitRegion 270 ?_ ?_)))))))
  all_goals apply block_ok
  all_goals decide +kernel

theorem allSpans : ∀ L : ℕ, L ≤ 197 → Region L 0 13000 :=
  fun n h => (joinInterval 177 (joinInterval 33 small span33) span177) n (Nat.zero_le n) (Nat.lt_succ_of_le h)

end
end RepeatedEight

theorem OMA.solution : OMA.R_oeis_a239066_R1_H3_R1_H2_R1.H1 :=
  RepeatedEight.repeated_entries RepeatedEight.allSpans
