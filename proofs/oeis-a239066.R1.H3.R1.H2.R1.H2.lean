import OMAReductions.R_oeis_a239066_R1_H3_R1_H2_R1

/-!
Distinct outer entries in the degree-eight multigrade search.

The two halves have coordinates (a,b,x,y) and (L-i,L-s,L-z,L-w).
We sieve them by necessary divisors of the same positive constant. At a
partial assignment the available factors of any one of the ten products
already divide the constant, so their least common multiple is bounded.
The final check evaluates the interpolation formula from the reduction
of @kimihiro64 in both orientations.

Only one order of the two outside pairs is needed. If the left pair
has a larger key, reflect all the nodes about L/2, and swap the lists.
The identity reverseGrid verifies that this preserves the numerator
and denominator. Both possible conclusions are checked separately.
All finite calculations are kernel reductions. The fixed candidate
lists are proved equal to the output of initial by dataEq1 to dataEq13.
-/

open Finset
namespace DistinctEight
noncomputable section

/- Recursors keep the remainder of a rejected branch unevaluated. -/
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

def together (m u : ℕ) := Nat.mul m (Nat.div u (Nat.gcd m u))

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

/- This search uses the uniform bound 197, justified below by scale_up. -/
def initial (a : ℕ) : List Seed :=
  collect (rangeB a 55 (fun _ => true))
    (fun b => (a,b,rangeB (b+1) 150 (capable a b))) (fun s => nonemptyB s.2.2)

abbrev Choices := List (ℕ × ℕ)
abbrev Row := ℕ × ℕ × Choices

/- With a < b the comparison A(y-a) ≤ B(y-b) forces A < B and
   A(b-a) ≤ (B-A)(y-b). Thus startY is no larger than y. The cap
   and the scale inequality are valid from x through y by fits_all.
   Each bisection therefore keeps its upper endpoint strictly above y,
   even if the number of bisections is too small to find the last value. -/
def startY (L a b x : ℕ) : ℕ :=
  let A := Nat.mul (Nat.mul a (Nat.sub x a)) (Nat.pow (Nat.sub L a) 6)
  let B := Nat.mul (Nat.mul b (Nat.sub x b)) (Nat.pow (Nat.sub L b) 6)
  Bool.rec 198
    (let u := Nat.succ (Nat.add b (Nat.div (Nat.sub (Nat.mul A (Nat.sub b a)) 1) (Nat.sub B A)))
     Bool.rec u (Nat.succ x) (Nat.ble u x))
    (Nat.blt A B)

def fits (L a b y : ℕ) : Bool :=
  Bool.rec false (scale L a b y)
    (Nat.ble (Nat.mul (Nat.mul (Nat.mul a b) L) (Nat.pow (Nat.succ y) 6)) (limit L))

def bisect (L a b : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ hi => hi)
    (fun _ prev lo hi =>
       let u := Nat.div (Nat.add lo hi) 2
       Bool.rec (prev lo u) (prev u hi) (fits L a b u))

def stopY (L a b x : ℕ) := bisect L a b 8 x L

def band (lo hi : ℕ) : ℕ :=
  Nat.sub (Nat.shiftLeft 1 hi) (Nat.shiftLeft 1 lo)

def window (L a b x : ℕ) (rev : Bool) : ℕ :=
  let lo := startY L a b x
  Bool.rec 0
    (let hi := stopY L a b x
     Bool.rec (band lo hi) (band (Nat.sub (Nat.succ L) hi) (Nat.sub (Nat.succ L) lo)) rev)
    (Bool.rec false (fits L a b lo) (scale L a b x))

def chooseRow (L : ℕ) (rev : Bool) (s : Seed) : Row :=
  let a := s.1
  let b := s.2.1
  (a,b,collect s.2.2 (fun x => (x,window L a b x rev)) (fun p => Nat.blt 0 p.2))

def rows (L : ℕ) (rev : Bool) (ss : List Seed) : List Row :=
  collect ss (chooseRow L rev) (fun r => nonemptyB r.2.2)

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

/- At this stage m divides C and C ≤ t. Use the first of 16,36,66,100
   bounding C/m, multiplying m by the lcm through that bound. The fallback
   0 is divisible by everything. Each remaining distance must divide the result. -/
def broad (m t : ℕ) : ℕ :=
  Bool.rec (Nat.mul m 720720)
    (Bool.rec (Nat.mul m 144403552893600)
      (Bool.rec (Nat.mul m 1182266884102822267511361600)
        (Bool.rec (Nat.mul m 69720375229712477164533808935312303556800) 0
          (Nat.ble (Nat.mul m 101) t))
        (Nat.ble (Nat.mul m 67) t))
      (Nat.ble (Nat.mul m 37) t))
    (Nat.ble (Nat.mul m 17) t)

def windowPrime (z p bits : ℕ) : ℕ :=
  Bool.rec 0 bits (Nat.beq (Nat.mod z p) 0)

/- Bit 197 ± d represents distance d in either direction. The fixed bits
   include the distances having no prime factor above 16. Each other distance
   up to 197 has only one prime factor above 16. The finite check visible_gap
   and monotonicity below prove coverage even if extra bits are included. -/
def visible (z : ℕ) : ℕ :=
  (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 31680781218004826981312198160607099812629038323259640355886470228137411213930525629516596362974360806373209119396102438
    (windowPrime z 17 0x1000080004000200010000800040002000100008000400000001000080004000200010000800040002000100008000400))
    (Nat.lor (windowPrime z 19 0x8000100002000040000800010000200004000080001000000000400008000100002000040000800010000200004000080)
    (Nat.lor (windowPrime z 23 0x200000400000800001000002000004000008000010000000000040000080000100000200000400000800001000002000)
    (windowPrime z 29 0x800000040000002000000100000008000000400000000000001000000080000004000000200000010000000800000))))
    (Nat.lor (Nat.lor (windowPrime z 31 0x800000010000000200000004000000080000001000000000000000400000008000000100000002000000040000000800)
    (windowPrime z 37 0x400000000200000000100000000080000000040000000000000000010000000008000000004000000002000000001000))
    (Nat.lor (windowPrime z 41 0x2000000000100000000008000000000400000000000000000001000000000080000000004000000000200000000)
    (Nat.lor (windowPrime z 43 0x200000000004000000000080000000001000000000000000000000400000000008000000000100000000002000000)
    (windowPrime z 47 0x2000000000004000000000008000000000010000000000000000000000040000000000080000000000100000000000200)))))
    (Nat.lor (Nat.lor (Nat.lor (windowPrime z 53 0x100000000000008000000000000400000000000000000000000001000000000000080000000000004000000000)
    (windowPrime z 59 0x4000000000000008000000000000010000000000000000000000000000040000000000000080000000000000100000))
    (Nat.lor (windowPrime z 61 0x100000000000000080000000000000040000000000000000000000000000010000000000000008000000000000004000)
    (Nat.lor (windowPrime z 67 0x80000000000000001000000000000000000000000000000000400000000000000008000000000000000)
    (windowPrime z 71 0x8000000000000000010000000000000000000000000000000000040000000000000000080000000000000))))
    (Nat.lor (Nat.lor (windowPrime z 73 0x80000000000000000040000000000000000000000000000000000010000000000000000008000000000000)
    (windowPrime z 79 0x80000000000000000001000000000000000000000000000000000000000400000000000000000008000000000))
    (Nat.lor (windowPrime z 83 0x8000000000000000000010000000000000000000000000000000000000000040000000000000000000080000000)
    (Nat.lor (windowPrime z 89 0x8000000000000000000000400000000000000000000000000000000000000000001000000000000000000000080000)
    (windowPrime z 97 0x80000000000000000000000040000000000000000000000000000000000000000000000010000000000000000000000008))))))
    (Nat.lor (Nat.lor (Nat.lor (Nat.lor (windowPrime z 101 0x400000000000000000000000000000000000000000000000001000000000000000000000000)
    (windowPrime z 103 0x1000000000000000000000000000000000000000000000000000400000000000000000000000))
    (Nat.lor (windowPrime z 107 0x10000000000000000000000000000000000000000000000000000040000000000000000000000)
    (Nat.lor (windowPrime z 109 0x40000000000000000000000000000000000000000000000000000010000000000000000000000)
    (windowPrime z 113 0x400000000000000000000000000000000000000000000000000000001000000000000000000000))))
    (Nat.lor (Nat.lor (windowPrime z 127 0x1000000000000000000000000000000000000000000000000000000000000000400000000000000000)
    (windowPrime z 131 0x10000000000000000000000000000000000000000000000000000000000000000040000000000000000))
    (Nat.lor (windowPrime z 137 0x400000000000000000000000000000000000000000000000000000000000000000001000000000000000)
    (Nat.lor (windowPrime z 139 0x1000000000000000000000000000000000000000000000000000000000000000000000400000000000000)
    (windowPrime z 149 0x400000000000000000000000000000000000000000000000000000000000000000000000001000000000000)))))
    (Nat.lor (Nat.lor (Nat.lor (windowPrime z 151 0x1000000000000000000000000000000000000000000000000000000000000000000000000000400000000000)
    (windowPrime z 157 0x40000000000000000000000000000000000000000000000000000000000000000000000000000010000000000))
    (Nat.lor (windowPrime z 163 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000)
    (Nat.lor (windowPrime z 167 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000)
    (windowPrime z 173 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000))))
    (Nat.lor (Nat.lor (windowPrime z 179 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000)
    (windowPrime z 181 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000))
    (Nat.lor (windowPrime z 191 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040)
    (Nat.lor (windowPrime z 193 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010)
    (windowPrime z 197 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))))))

/- The radical records only the large primes dividing the running bound.
   The recursor in spread computes visible (radical z), allowing identical
   prime sets to share a mask during kernel reduction. -/
def radical (z : ℕ) := Nat.gcd z 1305214390581522590181878273540498676647974603270021593999473303056827851573

def spread (z : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k _ => visible k) (Nat.add (radical z) 1)

def allowedGaps (m t : ℕ) : ℕ := spread (broad m t)

def atDist (mask center : ℕ) : ℕ :=
  Nat.shiftRight mask (Nat.sub 197 center)

def possibleW (mask x s i : ℕ) : ℕ :=
  Nat.land (Nat.land (atDist mask 0) (atDist mask x))
    (Nat.land (atDist mask s) (atDist mask i))

def possibleY (mask L a b w z : ℕ) : ℕ :=
  Nat.land (Nat.land (atDist mask L) (atDist mask w))
    (Nat.land (atDist mask z) (Nat.land (atDist mask a) (atDist mask b)))

/- Hash an isolated bit into a packed byte table to choose a position.
   Correctness needs no property of the hash. A step tests its chosen position
   and toggles just that bit. Success requires an empty mask at termination,
   so walk_ok recovers a test at every originally marked position. -/
def position (bit : ℕ) : ℕ :=
  let addr := Nat.land (Nat.shiftRight (Nat.mul 228824044090659455778900855050322128002759787305348791014476408721956007679 bit) 248) 255
  Nat.land (Nat.shiftRight 31430279023242600257529497506287036036019168029105233162645390034391866911629632350076471424210961754254718268439737418263262318822914554758855049569522843987302801349165237832974586000963846010956811751549831411711105617458852908279926477203618154471799694614502221199747423266294403225404631515151180054899799169565338119294851039197679143508146405692927935937080419529226568725384779016864573633792975770222278171658546845749390026621021400318686457757010888252786879147650629209609297000732903884421172727272712305519601057190071456929667238252846501849926836362671640976969355839074445984751473161209484496994560 (Nat.mul 8 addr)) 255

def walk (p : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun t => Nat.beq t 0)
    (fun _ prev m => Bool.rec
      (let t := position (Nat.xor m (Nat.land m (Nat.sub m 1)))
       Bool.rec false (prev (Nat.xor m (Nat.shiftLeft 1 t))) (p t))
      true (Nat.beq m 0))

def visit (M : ℕ) (p : ℕ → Bool) : Bool := walk p 198 M

/- Intersect the interval masks with the translated gap masks before
   extending the lcm by the actual products. For each surviving tuple,
   both evaluates the interpolation test in both orders. -/
def finish (L a b x z s i : ℕ) (ys vs : ℕ) (m : ℕ) : Bool :=
  let allowW := possibleW (allowedGaps m (limit L)) x s i
  visit (Nat.land vs allowW) fun w =>
    stageW L a b x w z s i m fun h =>
    let allowY := possibleY (allowedGaps h (limit L)) L a b w z
    visit (Nat.land ys allowY) fun y =>
      Bool.rec true
        (stageY L a b x y w z s i h (both L a b x y w z s i))
        (Nat.ble (Nat.add y 5) w)

def pairs (L a b s i : ℕ) (left right : Choices) (m : ℕ) : Bool :=
  every right fun r =>
    let z := Nat.sub L r.1
    stageZ L a b z s i m fun h =>
    every left fun l =>
      let x := l.1
      stageX L a b x z s i h (finish L a b x z s i l.2 r.2)

def code (c d : ℕ) := Nat.add (Nat.mul c 64) d

def tryRow (L : ℕ) (left right : Row) : Bool :=
  let a := left.1
  let b := left.2.1
  let i := Nat.sub L right.1
  let s := Nat.sub L right.2.1
  Bool.rec true
    (stageStart L a b s i 605404800 (pairs L a b s i left.2.2 right.2.2))
    (Nat.ble (code a b) (code right.1 right.2.1))

def scan (L : ℕ) (left right : List Row) : Bool :=
  every right (fun r => every left (fun l => tryRow L l r))

def bucket (lo hi : ℕ) : List Seed :=
  collect seeds (fun e => e) (fun e =>
    let k := code e.1 e.2.1
    Bool.rec false (Bool.rec false (Nat.blt k hi) (Nat.ble lo k)) (Nat.blt e.1 e.2.1))

def block (L lo hi : ℕ) : Bool :=
  scan L (rows L false (bucket 0 hi)) (rows L true (bucket lo hi))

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

theorem common {n : ℕ} (hm : m ∣ C) (hn : n ∣ C) : together m n ∣ C := by
  have H := Nat.lcm_dvd hm hn
  change m*n / Nat.gcd m n ∣ C at H
  rw [Nat.mul_div_assoc m (Nat.gcd_dvd_right m n)] at H
  exact H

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

theorem smallFactors16 : ∀ k : Fin 17, k.val ≠ 0 → k.val ∣ 720720 := by
  intro k
  have e : every (rangeB 1 17 (fun _ => true)) (fun t =>
      Nat.beq (Nat.mod 720720 t) 0) = true := by decide +kernel
  intro hk
  have d := every_ok e (range_mem (show 1 ≤ k.val by omega) k.isLt rfl)
  exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true d)

theorem smallFactors36 : ∀ k : Fin 37, k.val ≠ 0 → k.val ∣ 144403552893600 := by
  intro k
  have e : every (rangeB 1 37 (fun _ => true)) (fun t =>
      Nat.beq (Nat.mod 144403552893600 t) 0) = true := by decide +kernel
  intro hk
  have d := every_ok e (range_mem (show 1 ≤ k.val by omega) k.isLt rfl)
  exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true d)

theorem smallFactors66 : ∀ k : Fin 67, k.val ≠ 0 → k.val ∣ 1182266884102822267511361600 := by
  intro k
  have e : every (rangeB 1 67 (fun _ => true)) (fun t =>
      Nat.beq (Nat.mod 1182266884102822267511361600 t) 0) = true := by decide +kernel
  intro hk
  have d := every_ok e (range_mem (show 1 ≤ k.val by omega) k.isLt rfl)
  exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true d)

theorem smallFactors100 : ∀ k : Fin 101, k.val ≠ 0 → k.val ∣ 69720375229712477164533808935312303556800 := by
  intro k
  have e : every (rangeB 1 101 (fun _ => true)) (fun t =>
      Nat.beq (Nat.mod 69720375229712477164533808935312303556800 t) 0) = true := by decide +kernel
  intro hk
  have d := every_ok e (range_mem (show 1 ≤ k.val by omega) k.isLt rfl)
  exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true d)

theorem broad_dvd {m t C : ℕ} (p : 0 < C) (h : m ∣ C) (hC : C ≤ t) :
    C ∣ broad m t := by
  obtain ⟨k,rfl⟩ := h
  have hk : k ≠ 0 := fun h => by rw [h,Nat.mul_zero] at p; omega
  unfold broad
  cases h17 : Nat.ble (Nat.mul m 17) t with
  | false =>
    have hle : k < 17 := by
      apply Nat.lt_of_not_ge
      intro hge
      exact Bool.false_ne_true (h17.symm.trans (Eq.mpr Nat.ble_eq (Nat.le_trans (Nat.mul_le_mul_left m hge) hC)))
    exact Nat.mul_dvd_mul_left m (smallFactors16 ⟨k,hle⟩ hk)
  | true =>
    cases h37 : Nat.ble (Nat.mul m 37) t with
    | false =>
      have hle : k < 37 := by
        apply Nat.lt_of_not_ge
        intro hge
        exact Bool.false_ne_true (h37.symm.trans (Eq.mpr Nat.ble_eq (Nat.le_trans (Nat.mul_le_mul_left m hge) hC)))
      exact Nat.mul_dvd_mul_left m (smallFactors36 ⟨k,hle⟩ hk)
    | true =>
      cases h67 : Nat.ble (Nat.mul m 67) t with
      | false =>
        have hle : k < 67 := by
          apply Nat.lt_of_not_ge
          intro hge
          exact Bool.false_ne_true (h67.symm.trans (Eq.mpr Nat.ble_eq (Nat.le_trans (Nat.mul_le_mul_left m hge) hC)))
        exact Nat.mul_dvd_mul_left m (smallFactors66 ⟨k,hle⟩ hk)
      | true =>
        cases h101 : Nat.ble (Nat.mul m 101) t with
        | false =>
          have hle : k < 101 := by
            apply Nat.lt_of_not_ge
            intro hge
            exact Bool.false_ne_true (h101.symm.trans (Eq.mpr Nat.ble_eq (Nat.le_trans (Nat.mul_le_mul_left m hge) hC)))
          exact Nat.mul_dvd_mul_left m (smallFactors100 ⟨k,hle⟩ hk)
        | true =>
          exact Nat.dvd_zero _

theorem primeMono {s z : ℕ} (h : s ∣ z) (p bits u : ℕ) :
    (windowPrime s p bits).testBit u = true → (windowPrime z p bits).testBit u = true := by
  unfold windowPrime
  cases e : Nat.beq (Nat.mod s p) 0 with
  | false =>
    intro he
    change Nat.testBit 0 u = true at he
    simp at he
  | true =>
    have hd : p ∣ z := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true e)) h
    have hzero : Nat.beq (Nat.mod z p) 0 = true := by
      change Nat.beq (z % p) 0 = true
      rw [Nat.mod_eq_zero_of_dvd hd]
      rfl
    rw [hzero]
    exact id

theorem joinMono {a b c d u : ℕ}
    (ha : a.testBit u = true → c.testBit u = true)
    (hb : b.testBit u = true → d.testBit u = true) :
    (Nat.lor a b).testBit u = true → (Nat.lor c d).testBit u = true := by
  change (a ||| b).testBit u = true → (c ||| d).testBit u = true
  simp only [Nat.testBit_or,Bool.or_eq_true]
  exact Or.imp ha hb

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem visibleMono {s z u : ℕ} (h : s ∣ z) :
    (visible s).testBit u = true → (visible z).testBit u = true :=
  (joinMono (joinMono (joinMono (joinMono (joinMono (show Nat.testBit 31680781218004826981312198160607099812629038323259640355886470228137411213930525629516596362974360806373209119396102438 u = true → Nat.testBit 31680781218004826981312198160607099812629038323259640355886470228137411213930525629516596362974360806373209119396102438 u = true from id)
     (primeMono h 17 0x1000080004000200010000800040002000100008000400000001000080004000200010000800040002000100008000400 u))
     (joinMono (primeMono h 19 0x8000100002000040000800010000200004000080001000000000400008000100002000040000800010000200004000080 u)
     (joinMono (primeMono h 23 0x200000400000800001000002000004000008000010000000000040000080000100000200000400000800001000002000 u)
     (primeMono h 29 0x800000040000002000000100000008000000400000000000001000000080000004000000200000010000000800000 u))))
     (joinMono (joinMono (primeMono h 31 0x800000010000000200000004000000080000001000000000000000400000008000000100000002000000040000000800 u)
     (primeMono h 37 0x400000000200000000100000000080000000040000000000000000010000000008000000004000000002000000001000 u))
     (joinMono (primeMono h 41 0x2000000000100000000008000000000400000000000000000001000000000080000000004000000000200000000 u)
     (joinMono (primeMono h 43 0x200000000004000000000080000000001000000000000000000000400000000008000000000100000000002000000 u)
     (primeMono h 47 0x2000000000004000000000008000000000010000000000000000000000040000000000080000000000100000000000200 u)))))
     (joinMono (joinMono (joinMono (primeMono h 53 0x100000000000008000000000000400000000000000000000000001000000000000080000000000004000000000 u)
     (primeMono h 59 0x4000000000000008000000000000010000000000000000000000000000040000000000000080000000000000100000 u))
     (joinMono (primeMono h 61 0x100000000000000080000000000000040000000000000000000000000000010000000000000008000000000000004000 u)
     (joinMono (primeMono h 67 0x80000000000000001000000000000000000000000000000000400000000000000008000000000000000 u)
     (primeMono h 71 0x8000000000000000010000000000000000000000000000000000040000000000000000080000000000000 u))))
     (joinMono (joinMono (primeMono h 73 0x80000000000000000040000000000000000000000000000000000010000000000000000008000000000000 u)
     (primeMono h 79 0x80000000000000000001000000000000000000000000000000000000000400000000000000000008000000000 u))
     (joinMono (primeMono h 83 0x8000000000000000000010000000000000000000000000000000000000000040000000000000000000080000000 u)
     (joinMono (primeMono h 89 0x8000000000000000000000400000000000000000000000000000000000000000001000000000000000000000080000 u)
     (primeMono h 97 0x80000000000000000000000040000000000000000000000000000000000000000000000010000000000000000000000008 u))))))
     (joinMono (joinMono (joinMono (joinMono (primeMono h 101 0x400000000000000000000000000000000000000000000000001000000000000000000000000 u)
     (primeMono h 103 0x1000000000000000000000000000000000000000000000000000400000000000000000000000 u))
     (joinMono (primeMono h 107 0x10000000000000000000000000000000000000000000000000000040000000000000000000000 u)
     (joinMono (primeMono h 109 0x40000000000000000000000000000000000000000000000000000010000000000000000000000 u)
     (primeMono h 113 0x400000000000000000000000000000000000000000000000000000001000000000000000000000 u))))
     (joinMono (joinMono (primeMono h 127 0x1000000000000000000000000000000000000000000000000000000000000000400000000000000000 u)
     (primeMono h 131 0x10000000000000000000000000000000000000000000000000000000000000000040000000000000000 u))
     (joinMono (primeMono h 137 0x400000000000000000000000000000000000000000000000000000000000000000001000000000000000 u)
     (joinMono (primeMono h 139 0x1000000000000000000000000000000000000000000000000000000000000000000000400000000000000 u)
     (primeMono h 149 0x400000000000000000000000000000000000000000000000000000000000000000000000001000000000000 u)))))
     (joinMono (joinMono (joinMono (primeMono h 151 0x1000000000000000000000000000000000000000000000000000000000000000000000000000400000000000 u)
     (primeMono h 157 0x40000000000000000000000000000000000000000000000000000000000000000000000000000010000000000 u))
     (joinMono (primeMono h 163 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000 u)
     (joinMono (primeMono h 167 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000 u)
     (primeMono h 173 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000 u))))
     (joinMono (joinMono (primeMono h 179 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000 u)
     (primeMono h 181 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000 u))
     (joinMono (primeMono h 191 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040 u)
     (joinMono (primeMono h 193 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010 u)
     (primeMono h 197 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 u)))))))

theorem spreadMono {s z u : ℕ} (h : s ∣ z) :
    (spread s).testBit u = true → (spread z).testBit u = true := by
  have hd : radical s ∣ radical z :=
    Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) h) (Nat.gcd_dvd_right _ _)
  exact visibleMono hd

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem visible_gap {d : ℕ} (hl : d ≤ 197) :
    (spread d).testBit (197+d) = true ∧ (spread d).testBit (197-d) = true := by
  have h : every (rangeB 0 198 (fun _ => true))
      (fun u => (spread u).testBit (197+u) && (spread u).testBit (197-u)) = true := by
    decide +kernel
  have hh := every_ok h (range_mem (show 0 ≤ d from Nat.zero_le _) (show d < 198 by omega) rfl)
  exact Bool.and_eq_true_iff.mp hh

theorem upperGap {t r : ℕ} (p : 0 < C) (hm : m ∣ C) (bnd : C ≤ limit L)
    (h : t-r ∣ C) (hr : r ≤ t) (ht : t ≤ 197) :
    (atDist (allowedGaps m (limit L)) r).testBit t = true := by
  change (allowedGaps m (limit L) >>> (197-r)).testBit t = true
  rw [Nat.testBit_shiftRight,show 197-r+t = 197+(t-r) by omega]
  exact spreadMono (Nat.dvd_trans h (broad_dvd p hm bnd)) (visible_gap (by omega)).1

theorem lowerGap {t r : ℕ} (p : 0 < C) (hm : m ∣ C) (bnd : C ≤ limit L)
    (h : r-t ∣ C) (hr : t ≤ r) (ht : r ≤ 197) :
    (atDist (allowedGaps m (limit L)) r).testBit t = true := by
  change (allowedGaps m (limit L) >>> (197-r)).testBit t = true
  rw [Nat.testBit_shiftRight,show 197-r+t = 197-(r-t) by omega]
  exact spreadMono (Nat.dvd_trans h (broad_dvd p hm bnd)) (visible_gap (by omega)).2

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem walk_ok {p : ℕ → Bool} {n M u : ℕ}
    (h : walk p n M = true) (hu : M.testBit u = true) : p u = true := by
  induction n generalizing M with
  | zero =>
    change Nat.beq M 0 = true at h
    have e := Nat.eq_of_beq_eq_true h
    subst M
    simp at hu
  | succ n ih =>
    let t := position (Nat.xor M (Nat.land M (Nat.sub M 1)))
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec false (walk p n (Nat.xor M (Nat.shiftLeft 1 t))) (p t)) true (Nat.beq M 0) = true at h
    cases e : Nat.beq M 0 with
    | true =>
      have he := Nat.eq_of_beq_eq_true e
      subst M
      simp at hu
    | false =>
      rw [e] at h
      change Bool.rec (motive := fun _ => Bool) false (walk p n (Nat.xor M (Nat.shiftLeft 1 t))) (p t) = true at h
      cases hp : p t with
      | false => rw [hp] at h; contradiction
      | true =>
        by_cases he : t = u
        · exact he ▸ hp
        · rw [hp] at h
          apply ih (M := Nat.xor M (Nat.shiftLeft 1 t)) h
          change (M ^^^ (1 <<< t)).testBit u = true
          rw [Nat.testBit_xor,hu, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_of_ne he]
          rfl

theorem visit_ok {p : ℕ → Bool} {M u : ℕ}
    (h : visit M p = true) (hu : M.testBit u = true) : p u = true :=
  walk_ok h hu

theorem intersect {p q u : ℕ} (h : p.testBit u = true) (k : q.testBit u = true) :
    (Nat.land p q).testBit u = true := by
  change (p &&& q).testBit u = true
  rw [Nat.testBit_and,h,k]
  rfl

theorem takeLast {v k : ℕ} (h : k * v ∣ C) : v ∣ C :=
  dvd_trans (dvd_mul_left v k) h

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem finish_ok (d : Covers L a b x y w z s i C) {ys vs : ℕ}
    (hy : ys.testBit y = true) (hw : vs.testBit w = true)
    (hl : L ≤ 197) (hab : a < b) (hbx : b < x) (hxy : x < y)
    (hwz : w < z) (hzs : z < s) (hsi : s < i) (hi : i ≤ L) (gap : y + 5 ≤ w)
    (hm : m ∣ C) (h : finish L a b x z s i ys vs m = true) :
    ∃ k, k ∣ C ∧ both L a b x y w z s i k = true := by
  have pw : w*(i-w)*(s-w)*(w-x)*(w-y) ∣ C := d.pw
  have p3 := chop pw
  have p2 := chop p3
  have p1 := chop p2
  have h0 : w-0 ∣ C := by rw [Nat.sub_zero]; exact chop p1
  have hset : (possibleW (allowedGaps m (limit L)) x s i).testBit w = true := by
    exact intersect
      (intersect (upperGap d.pos hm d.bound h0 (by omega) (by omega))
        (upperGap d.pos hm d.bound (takeLast p3) (by omega) (by omega)))
      (intersect (lowerGap d.pos hm d.bound (takeLast p2) (by omega) (by omega))
        (lowerGap d.pos hm d.bound (takeLast p1) (by omega) (by omega)))
  unfold finish at h
  have q := visit_ok h (intersect hw hset)
  obtain ⟨k,hk,r⟩ := stageW_ok d hm q
  have py : (L-y)*(y-a)*(y-b)*(z-y)*(w-y) ∣ C := d.py
  have p6 := chop py
  have p5 := chop p6
  have p4 := chop p5
  have hset' : (possibleY (allowedGaps k (limit L)) L a b w z).testBit y = true := by
    exact intersect
      (intersect (lowerGap d.pos hk d.bound (chop p4) (by omega) hl)
        (lowerGap d.pos hk d.bound (takeLast py) (by omega) (by omega)))
      (intersect (lowerGap d.pos hk d.bound (takeLast p6) (by omega) (by omega))
        (intersect (upperGap d.pos hk d.bound (takeLast p4) (by omega) (by omega))
          (upperGap d.pos hk d.bound (takeLast p5) (by omega) (by omega))))
  have t := visit_ok r (intersect hy hset')
  apply stageY_ok d hk
  apply bool_if t
  exact Eq.mpr Nat.ble_eq gap

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem tryRow_ok (d : Covers L a b x y w z s i C)
    {ls rs : Choices} {ys vs : ℕ} (hx : (x,ys) ∈ ls) (hu : (L-z,vs) ∈ rs)
    (hy : ys.testBit y = true) (hw : vs.testBit w = true)
    (hiL : i ≤ L) (hsL : s ≤ L) (hzL : z ≤ L)
    (hL : L ≤ 197) (hab : a < b) (hbx : b < x) (hxy : x < y)
    (hwz : w < z) (hzs : z < s) (hsi : s < i) (gap : y + 5 ≤ w) (smallKey : code a b ≤ code (L-i) (L-s))
    (h : tryRow L (a,b,ls) (L-i,L-s,rs) = true) :
    ∃ k, k ∣ C ∧ both L a b x y w z s i k = true := by
  unfold tryRow at h
  dsimp only at h
  have hkey : Nat.ble (code a b) (code (L-i) (L-s)) = true := Eq.mpr Nat.ble_eq smallKey
  rw [hkey] at h
  change stageStart L a b (Nat.sub L (L-s)) (Nat.sub L (L-i)) 605404800 _ = true at h
  rw [back hiL,back hsL] at h
  obtain ⟨k,hk,r⟩ := stageStart_ok d d.multiple h
  change pairs L a b s i ls rs k = true at r
  have q := every_ok r hu
  change stageZ L a b (Nat.sub L (L-z)) s i k _ = true at q
  rw [back hzL] at q
  obtain ⟨t,ht,v⟩ := stageZ_ok d hk q
  have vx := every_ok v hx
  obtain ⟨m,hm,g⟩ := stageX_ok d ht vx
  exact finish_ok d hy hw hL hab hbx hxy hwz hzs hsi hiL gap hm g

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

def curve (L a b t : ℕ) := (t-a)*(t-b)*(L-t)^7

/- Cross multiplying the ratios of consecutive values avoids division, even
   when the right endpoint of the curve is zero. -/
theorem curve_ratio {p q : ℕ} (hab : a ≤ b) (hb : b ≤ p) (hp : p ≤ q) (hq : q < L) :
    curve L a b p * curve L a b (q+1) ≤ curve L a b (p+1) * curve L a b q := by
  have up (r : ℕ) (h : r ≤ p) : (p-r)*(q+1-r) ≤ (p+1-r)*(q-r) := by
    rw [show q+1-r = q-r+1 by omega,show p+1-r = p-r+1 by omega,Nat.mul_add,Nat.add_mul,
      Nat.mul_one,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.sub_le_sub_right hp _) _
  have down : (L-p)*(L-(q+1)) ≤ (L-(p+1))*(L-q) := by
    rw [show L-p = (L-(p+1))+1 by omega,show L-q = (L-(q+1))+1 by omega,
      Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    exact Nat.add_le_add_left (by omega) _
  unfold curve
  calc
    _ = (p-a)*(q+1-a)*((p-b)*(q+1-b))*((L-p)*(L-(q+1)))^7 := by
      rw [mul_pow]; ac_rfl
    _ ≤ (p+1-a)*(q-a)*((p+1-b)*(q-b))*((L-(p+1))*(L-q))^7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (up _ (hab.trans hb)) (up _ hb)) (Nat.pow_le_pow_left down 7)
    _ = _ := by rw [mul_pow]; ac_rfl

theorem between {k t : ℕ} (hab : a ≤ b) (hb : b < x) (hy : y < L)
    (hx : k ≤ curve L a b x) (hy' : k ≤ curve L a b y) (hxt : x ≤ t) (hty : t ≤ y) :
    k ≤ curve L a b t := by
  induction t, hxt using Nat.le_induction with
  | base => exact hx
  | succ j hj ih =>
    have hkj := ih (by omega)
    by_cases h : k ≤ curve L a b (j+1)
    · exact h
    have hdown : curve L a b (j+1) < curve L a b j := (Nat.lt_of_not_ge h).trans_le hkj
    have prop : ∀ q, j+1 ≤ q → q ≤ y → curve L a b q ≤ curve L a b (j+1) := by
      intro q hq
      induction q, hq using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ q hq ihq =>
        intro hqy
        apply le_trans _ (ihq (by omega))
        apply Nat.le_of_mul_le_mul_left _ (show 0 < curve L a b j from (Nat.zero_le _).trans_lt hdown)
        exact (curve_ratio hab (show b ≤ j by omega) (show j ≤ q by omega) (by omega : q < L)).trans
          (Nat.mul_le_mul_right _ hdown.le)
    exact hy'.trans (prop y hty le_rfl)

theorem threshold {A B : ℕ} (ha : 0 < A) (hab : a < b) (hy : b < y)
    (h : A*(y-a) ≤ B*(y-b)) :
    A < B ∧ b + (A*(b-a)-1)/(B-A) + 1 ≤ y := by
  have hg : 0 < A*(b-a) := Nat.mul_pos ha (by omega)
  rw [show y-a = y-b+(b-a) by omega, Nat.mul_add] at h
  have hab' : A < B := by
    by_cases hle : B ≤ A
    · have := Nat.mul_le_mul_right (y-b) hle
      omega
    · omega
  have hq : (A*(b-a)-1)/(B-A) < y-b := by
    rw [Nat.div_lt_iff_lt_mul (show 0 < B-A by omega), Nat.mul_comm (y-b) (B-A), Nat.sub_mul]
    omega
  exact ⟨hab',by omega⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem startY_spec (ha : 0 < a) (hab : a < b) (hx : b < x) (hy : x < y) (hl : y < L)
    (ineq : a*(x-a)*(y-a)*(L-a)^6 ≤ b*(x-b)*(y-b)*(L-b)^6) :
    x < startY L a b x ∧ startY L a b x ≤ y := by
  let A := a*(x-a)*(L-a)^6
  let B := b*(x-b)*(L-b)^6
  have hi : A*(y-a) ≤ B*(y-b) := by
    unfold A B
    rw [mul_right_comm _ ((L-a)^6),mul_right_comm _ ((L-b)^6)]
    exact ineq
  have hA : 0 < A := Nat.mul_pos (Nat.mul_pos ha (by omega)) (Nat.pow_pos (by omega))
  have h := threshold hA hab (show b < y by omega) hi
  let u := Nat.succ (b + (A*(b-a)-1)/(B-A))
  have e : Nat.blt A B = true := Eq.mpr Nat.blt_eq h.1
  have hu : u ≤ y := h.2
  have eq : startY L a b x = Bool.rec (motive := fun _ => ℕ) 198
      (Bool.rec u (Nat.succ x) (Nat.ble u x)) (Nat.blt A B) := rfl
  rw [eq,e]
  change x < Bool.rec (motive := fun _ => ℕ) u (Nat.succ x) (Nat.ble u x) ∧
    Bool.rec (motive := fun _ => ℕ) u (Nat.succ x) (Nat.ble u x) ≤ y
  cases hb : Nat.ble u x with
  | true => exact ⟨by exact Nat.lt_succ_self _,hy⟩
  | false =>
    have hne : ¬u ≤ x := fun hv => Bool.false_ne_true (hb.symm.trans (Eq.mpr Nat.ble_eq hv))
    exact ⟨by exact Nat.lt_of_not_ge hne,hu⟩

theorem fits_all (hab : a < b) (hb : b < x) (hy : y < L)
    (h1 : a*b*L^7 ≤ (x-a)*(x-b)*(L-x)^7) (h2 : a*b*L^7 ≤ (y-a)*(y-b)*(L-y)^7)
    (h3 : a*b*L*(y+1)^6 ≤ C) (hC : C ≤ limit L) :
    ∀ t, x ≤ t → t ≤ y → fits L a b t = true := by
  intro t ht ht'
  have hi : a*b*L*(t+1)^6 ≤ limit L :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ht') 6)).trans (h3.trans hC)
  have h := between (k := a*b*L^7) hab.le hb hy h1 h2 ht ht'
  have hs : scale L a b t = true := Eq.mpr Nat.ble_eq h
  have hle : Nat.ble (Nat.mul (Nat.mul (Nat.mul a b) L) (Nat.pow (Nat.succ t) 6)) (limit L) = true :=
    Eq.mpr Nat.ble_eq hi
  unfold fits
  rw [hle,hs]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem bisect_sound (ok : ∀ u, x ≤ u → u ≤ y → fits L a b u = true) :
    ∀ n lo hi, x ≤ lo → lo ≤ hi → y < hi → y < bisect L a b n lo hi := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ h => h
  | succ n ih =>
    intro lo hi hlo hle hhi
    let u := (lo+hi)/2
    have hu : lo ≤ u := by unfold u; omega
    have hv : u ≤ hi := by unfold u; omega
    change y < Bool.rec (motive := fun _ => ℕ) (bisect L a b n lo u) (bisect L a b n u hi) (fits L a b u)
    cases he : fits L a b u with
    | true => exact ih u hi (hlo.trans hu) hv hhi
    | false =>
      have g : y < u := lt_of_not_ge (fun h => Bool.false_ne_true (he.symm.trans (ok u (hlo.trans hu) h)))
      exact ih lo u hlo hu g

theorem in_band {lo hi t : ℕ} (hl : lo ≤ t) (hr : t < hi) :
    (band lo hi).testBit t = true := by
  have p : 0 < 2^lo := Nat.pow_pos (by decide)
  have q : 2^lo - 1 < 2^hi :=
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (hl.trans hr.le))
  change ((1 <<< hi) - (1 <<< lo)).testBit t = true
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul]
  have h := Nat.testBit_two_pow_sub_succ q t
  rw [show 2^lo - 1 + 1 = 2^lo by omega] at h
  rw [h, Nat.testBit_two_pow_sub_one]
  simp [hr, Nat.not_lt.mpr hl]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem window_fwd (ha : 0 < a) (hab : a < b) (hx : b < x) (hy : x < y) (hl : y < L)
    (ineq : a*(x-a)*(y-a)*(L-a)^6 ≤ b*(x-b)*(y-b)*(L-b)^6)
    (ok : ∀ t, x ≤ t → t ≤ y → fits L a b t = true) (hsc : scale L a b x = true) :
    (window L a b x false).testBit y = true ∧
    (window L a b x true).testBit (L-y) = true := by
  have h := startY_spec ha hab hx hy hl ineq
  have k : y < bisect L a b 8 x L := bisect_sound ok 8 x L le_rfl (by omega) hl
  have hl' := ok _ h.1.le h.2
  unfold window
  dsimp only
  rw [hsc, hl']
  change y < stopY L a b x at k
  have hlo : L+1 - stopY L a b x ≤ L-y := by omega
  have hhi : L-y < L+1 - startY L a b x := by omega
  exact ⟨in_band h.2 k, in_band hlo hhi⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem available (h : Good L C a b x y) (hlt : a < b) (hxy : x < y)
    (hy : y < L) (hl : L ≤ 197) (hC : C ≤ limit L) (rev : Bool) :
    ∃ xs ys, (a,b,xs) ∈ seeds ∧ (x,ys) ∈ (chooseRow L rev (a,b,xs)).2.2 ∧
      ys.testBit (if rev then L-y else y) = true := by
  obtain ⟨ha',hb',hx',hp⟩ := seedBounds h hy hl
  rcases h with ⟨ha,hb,hx,_,_,h1,h2,h3,h4⟩
  let xs := rangeB (b+1) 150 (capable a b)
  have hxs : x ∈ xs := range_mem hx hx' hp
  have hseed : (a,b,xs) ∈ seeds := by
    apply startingPoints ha ha'
    unfold initial
    apply collect_mem (u := b)
    · exact range_mem hb hb' rfl
    · exact nonemptyB_of_mem hxs
  have e := window_fwd ha hlt hx hxy hy h4 (fits_all hlt hx hy h1 h2 h3 hC) (scale_ok h1)
  have hy' : (window L a b x rev).testBit (if rev then L-y else y) = true := by
    cases rev
    · exact e.1
    · exact e.2
  have hp' : 0 < window L a b x rev := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at hy'
    simp at hy'
  have hm := collect_mem (f := fun t => (t,window L a b t rev)) (p := fun p => Nat.blt 0 p.2)
    hxs (Eq.mpr Nat.blt_eq hp')
  exact ⟨xs,window L a b x rev,hseed,hm,hy'⟩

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

def Region (L lo hi : ℕ) : Prop :=
  ∀ a b x y w z s i C : ℕ, L ≤ 197 →
  Covers L a b x y w z s i C → Good L C a b x y →
  Good L C (L-i) (L-s) (L-z) (L-w) →
  y+5 ≤ w → w ≤ z → z < s → s ≤ i → i < L →
  (a < b ∧ x < y ∧ w < z ∧ s < i ∧ code a b ≤ code (L-i) (L-s)) →
  lo ≤ code (L-i) (L-s) → code (L-i) (L-s) < hi →
  ∃ m, m ∣ C ∧ both L a b x y w z s i m = true

theorem splitRegion {lo hi : ℕ} (cut : ℕ) (h₁ : Region L lo cut) (h₂ : Region L cut hi) :
    Region L lo hi := by
  intro a b x y w z s i C hL d g g' hw hz hs hi' hil e low high
  rcases lt_or_ge (code (L-i) (L-s)) cut with h | h
  · exact h₁ a b x y w z s i C hL d g g' hw hz hs hi' hil e low h
  · exact h₂ a b x y w z s i C hL d g g' hw hz hs hi' hil e h high

theorem bucket_mem {lo hi : ℕ} {xs : List ℕ} (h : (a,b,xs) ∈ seeds)
    (h1 : a < b) (h2 : lo ≤ code a b) (h3 : code a b < hi) :
    (a,b,xs) ∈ bucket lo hi := by
  apply collect_mem (u := (a,b,xs)) h
  have ha : Nat.blt a b = true := Eq.mpr Nat.blt_eq h1
  have hl : Nat.ble lo (code a b) = true := Eq.mpr Nat.ble_eq h2
  dsimp only
  rw [ha,hl]
  exact Eq.mpr Nat.blt_eq h3

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem block_ok {lo hi : ℕ} (hb : block L lo hi = true) : Region L lo hi := by
  intro a b x y w z s i C leL d g g' gap hwz hzs hsi hiL he low high
  obtain ⟨hab,hxy,hwz',hsi',key⟩ := he
  obtain ⟨xs,ys,left,xv,ym⟩ := available g hab hxy (by omega) leL d.bound false
  have h0 := g.1
  obtain ⟨us,vs,right,uv,vm⟩ := available g' (by omega) (by omega) (by omega) leL d.bound true
  change ys.testBit y = true at ym
  change vs.testBit (L-(L-w)) = true at vm
  rw [Nat.sub_sub_self (by omega : w ≤ L)] at vm
  have hl := collect_mem (f := chooseRow L false) (p := fun s => nonemptyB s.2.2)
    (bucket_mem left hab (Nat.zero_le _) (lt_of_le_of_lt key high)) (nonemptyB_of_mem xv)
  have hr := collect_mem (f := chooseRow L true) (p := fun s => nonemptyB s.2.2)
    (bucket_mem right (by omega) low high) (nonemptyB_of_mem uv)
  unfold block scan at hb
  have row := every_ok hb hr
  have pair := every_ok row hl
  exact tryRow_ok d xv uv ym vm hiL.le (by omega) (by omega) leL hab g.2.2.1 hxy
    hwz' hzs hsi' gap key pair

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
    (eq : a < b ∧ x < y ∧ w < z ∧ s < i ∧ code a b ≤ code (L-i) (L-s)) : ∃ k, k ∣ C ∧ both L a b x y w z s i k = true := by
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
    (eq : a < b ∧ x < y ∧ w < z ∧ s < i) :
    ∃ k, k ∣ C ∧ lastTest L a b x y w z s i k = true := by
  have can {k : ℕ} (hk : k ∣ C) :
      (k:ℤ)*(out L a b x y w z s i).2 ∣ (out L a b x y w z s i).1 := by
    rw [← hmul]
    exact mul_dvd_mul_right (by exact_mod_cast hk) _
  obtain ⟨hab,hxy,hwz',hsi'⟩ := eq
  rcases le_total (code a b) (code (L-i) (L-s)) with key | key
  · obtain ⟨k,hk,h⟩ := useRegion cert hl d g g' gap hwz hzs hsi hiL ⟨hab,hxy,hwz',hsi',key⟩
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
    have er : L-i < L-s ∧ L-z < L-w ∧ L-y < L-x ∧ L-b < L-a ∧
        code (L-i) (L-s) ≤ code (L-(L-a)) (L-(L-b)) := by
      rw [Nat.sub_sub_self haL,Nat.sub_sub_self hbL]
      exact ⟨by omega,by omega,by omega,by omega,key⟩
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
    (he : a < b ∧ x < y ∧ w < z ∧ s < i)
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
theorem distinct_entries (full : ∀ L : ℕ, L ≤ 197 → Region L 0 13000) :
    OMA.R_oeis_a239066_R1_H3_R1_H2_R1.H2 := by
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

theorem small : Interval 0 33 := by
  intro L _ h a b x y w z s i C hl d
  have h1 : 605404800 ≤ C := Nat.le_of_dvd d.pos d.multiple
  have h2 := Nat.pow_le_pow_left (show L ≤ 32 by omega) 9
  have h3 : C*65536 ≤ L^9 := (Nat.le_div_iff_mul_le (by decide : 0 < 65536)).1 d.bound
  omega

/- Each interval is split by span, then by the key 64c+d of the right
   pair. The split lemmas enforce full coverage for any choice of cuts. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 24576 in
theorem span33 : Interval 33 146 := by
  refine (joinInterval 89
    (joinInterval 61
     (joinInterval 47
      (joinInterval 40
       (joinInterval 36
        (joinInterval 34
         (one 33 ?_)
         (joinInterval 35
          (one 34 ?_)
          (one 35 ?_)))
        (joinInterval 38
         (joinInterval 37
          (one 36 ?_)
          (one 37 ?_))
         (joinInterval 39
          (one 38 ?_)
          (one 39 ?_))))
       (joinInterval 43
        (joinInterval 41
         (one 40 ?_)
         (joinInterval 42
          (one 41 ?_)
          (one 42 ?_)))
        (joinInterval 45
         (joinInterval 44
          (one 43 ?_)
          (one 44 ?_))
         (joinInterval 46
          (one 45 ?_)
          (one 46 ?_)))))
      (joinInterval 54
       (joinInterval 50
        (joinInterval 48
         (one 47 ?_)
         (joinInterval 49
          (one 48 ?_)
          (one 49 ?_)))
        (joinInterval 52
         (joinInterval 51
          (one 50 ?_)
          (one 51 ?_))
         (joinInterval 53
          (one 52 ?_)
          (one 53 ?_))))
       (joinInterval 57
        (joinInterval 55
         (one 54 ?_)
         (joinInterval 56
          (one 55 ?_)
          (one 56 ?_)))
        (joinInterval 59
         (joinInterval 58
          (one 57 ?_)
          (one 58 ?_))
         (joinInterval 60
          (one 59 ?_)
          (one 60 ?_))))))
     (joinInterval 75
      (joinInterval 68
       (joinInterval 64
        (joinInterval 62
         (one 61 ?_)
         (joinInterval 63
          (one 62 ?_)
          (one 63 ?_)))
        (joinInterval 66
         (joinInterval 65
          (one 64 ?_)
          (one 65 ?_))
         (joinInterval 67
          (one 66 ?_)
          (one 67 ?_))))
       (joinInterval 71
        (joinInterval 69
         (one 68 ?_)
         (joinInterval 70
          (one 69 ?_)
          (one 70 ?_)))
        (joinInterval 73
         (joinInterval 72
          (one 71 ?_)
          (one 72 ?_))
         (joinInterval 74
          (one 73 ?_)
          (one 74 ?_)))))
      (joinInterval 82
       (joinInterval 78
        (joinInterval 76
         (one 75 ?_)
         (joinInterval 77
          (one 76 ?_)
          (one 77 ?_)))
        (joinInterval 80
         (joinInterval 79
          (one 78 ?_)
          (one 79 ?_))
         (joinInterval 81
          (one 80 ?_)
          (one 81 ?_))))
       (joinInterval 85
        (joinInterval 83
         (one 82 ?_)
         (joinInterval 84
          (one 83 ?_)
          (one 84 ?_)))
        (joinInterval 87
         (joinInterval 86
          (one 85 ?_)
          (one 86 ?_))
         (joinInterval 88
          (one 87 ?_)
          (one 88 ?_)))))))
    (joinInterval 117
     (joinInterval 103
      (joinInterval 96
       (joinInterval 92
        (joinInterval 90
         (one 89 ?_)
         (joinInterval 91
          (one 90 ?_)
          (one 91 ?_)))
        (joinInterval 94
         (joinInterval 93
          (one 92 ?_)
          (one 93 ?_))
         (joinInterval 95
          (one 94 ?_)
          (one 95 ?_))))
       (joinInterval 99
        (joinInterval 97
         (one 96 ?_)
         (joinInterval 98
          (one 97 ?_)
          (one 98 ?_)))
        (joinInterval 101
         (joinInterval 100
          (one 99 ?_)
          (one 100 ?_))
         (joinInterval 102
          (one 101 ?_)
          (one 102 ?_)))))
      (joinInterval 110
       (joinInterval 106
        (joinInterval 104
         (one 103 ?_)
         (joinInterval 105
          (one 104 ?_)
          (one 105 ?_)))
        (joinInterval 108
         (joinInterval 107
          (one 106 ?_)
          (one 107 ?_))
         (joinInterval 109
          (one 108 ?_)
          (one 109 ?_))))
       (joinInterval 113
        (joinInterval 111
         (one 110 ?_)
         (joinInterval 112
          (one 111 ?_)
          (one 112 ?_)))
        (joinInterval 115
         (joinInterval 114
          (one 113 ?_)
          (one 114 ?_))
         (joinInterval 116
          (one 115 ?_)
          (one 116 ?_))))))
     (joinInterval 131
      (joinInterval 124
       (joinInterval 120
        (joinInterval 118
         (one 117 ?_)
         (joinInterval 119
          (one 118 ?_)
          (one 119 ?_)))
        (joinInterval 122
         (joinInterval 121
          (one 120 (splitRegion 267 ?_ ?_))
          (one 121 ?_))
         (joinInterval 123
          (one 122 ?_)
          (one 123 ?_))))
       (joinInterval 127
        (joinInterval 125
         (one 124 ?_)
         (joinInterval 126
          (one 125 ?_)
          (one 126 (splitRegion 268 ?_ ?_))))
        (joinInterval 129
         (joinInterval 128
          (one 127 ?_)
          (one 128 ?_))
         (joinInterval 130
          (one 129 ?_)
          (one 130 (splitRegion 208 ?_ ?_))))))
      (joinInterval 138
       (joinInterval 134
        (joinInterval 132
         (one 131 ?_)
         (joinInterval 133
          (one 132 (splitRegion 204 ?_ ?_))
          (one 133 ?_)))
        (joinInterval 136
         (joinInterval 135
          (one 134 ?_)
          (one 135 (splitRegion 261 ?_ ?_)))
         (joinInterval 137
          (one 136 (splitRegion 392 ?_ ?_))
          (one 137 ?_))))
       (joinInterval 142
        (joinInterval 140
         (joinInterval 139
          (one 138 (splitRegion 456 ?_ ?_))
          (one 139 ?_))
         (joinInterval 141
          (one 140 (splitRegion 263 (splitRegion 198 ?_ ?_) (splitRegion 333 ?_ ?_)))
          (one 141 ?_)))
        (joinInterval 144
         (joinInterval 143
          (one 142 ?_)
          (one 143 (splitRegion 149 ?_ (splitRegion 391 ?_ ?_))))
         (joinInterval 145
          (one 144 (splitRegion 200 ?_ (splitRegion 330 ?_ ?_)))
          (one 145 ?_))))))))
  all_goals apply block_ok
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24576 in
theorem span146 : Interval 146 163 := by
  refine (joinInterval 154
    (joinInterval 150
     (joinInterval 148
      (joinInterval 147
       (one 146 ?_)
       (one 147 (splitRegion 211 (splitRegion 144 ?_ ?_) (splitRegion 396 ?_ ?_))))
      (joinInterval 149
       (one 148 ?_)
       (one 149 ?_)))
     (joinInterval 152
      (joinInterval 151
       (one 150 (splitRegion 264 (splitRegion 146 ?_ ?_) (splitRegion 329 ?_ ?_)))
       (one 151 ?_))
      (joinInterval 153
       (one 152 (splitRegion 263 ?_ (splitRegion 395 ?_ ?_)))
       (one 153 (splitRegion 263 ?_ (splitRegion 397 ?_ ?_))))))
    (joinInterval 158
     (joinInterval 156
      (joinInterval 155
       (one 154 (splitRegion 326 (splitRegion 147 ?_ (splitRegion 206 ?_ ?_)) (splitRegion 393 ?_ (splitRegion 586 ?_ ?_))))
       (one 155 (splitRegion 396 ?_ ?_)))
      (joinInterval 157
       (one 156 (splitRegion 267 (splitRegion 136 ?_ (splitRegion 202 ?_ ?_)) (splitRegion 336 ?_ (splitRegion 522 ?_ ?_))))
       (one 157 ?_)))
     (joinInterval 160
      (joinInterval 159
       (one 158 ?_)
       (one 159 (splitRegion 393 ?_ ?_)))
      (joinInterval 161
       (one 160 (splitRegion 207 (splitRegion 146 ?_ (splitRegion 199 ?_ ?_)) (splitRegion 328 (splitRegion 265 ?_ ?_) (splitRegion 395 ?_ ?_))))
       (joinInterval 162
        (one 161 (splitRegion 266 ?_ (splitRegion 397 ?_ ?_)))
        (one 162 (splitRegion 268 (splitRegion 197 ?_ ?_) (splitRegion 333 ?_ (splitRegion 524 ?_ ?_)))))))))
  all_goals apply block_ok
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24576 in
theorem span163 : Interval 163 175 := by
  refine (joinInterval 169
    (joinInterval 166
     (joinInterval 164
      (one 163 ?_)
      (joinInterval 165
       (one 164 (splitRegion 270 ?_ ?_))
       (one 165 (splitRegion 266 (splitRegion 199 (splitRegion 143 ?_ ?_) (splitRegion 207 ?_ ?_)) (splitRegion 396 (splitRegion 329 ?_ ?_) (splitRegion 521 ?_ ?_))))))
     (joinInterval 167
      (one 166 (splitRegion 523 ?_ ?_))
      (joinInterval 168
       (one 167 ?_)
       (one 168 (splitRegion 270 (splitRegion 152 (splitRegion 135 ?_ (splitRegion 141 ?_ ?_)) (splitRegion 210 ?_ (splitRegion 263 ?_ ?_))) (splitRegion 395 (splitRegion 328 ?_ (splitRegion 336 ?_ ?_)) (splitRegion 458 ?_ (splitRegion 525 ?_ ?_))))))))
    (joinInterval 172
     (joinInterval 170
      (one 169 (splitRegion 261 ?_ (splitRegion 399 ?_ ?_)))
      (joinInterval 171
       (one 170 (splitRegion 269 (splitRegion 204 ?_ ?_) (splitRegion 394 ?_ (splitRegion 524 ?_ ?_))))
       (one 171 (splitRegion 328 (splitRegion 204 ?_ ?_) (splitRegion 457 ?_ ?_)))))
     (joinInterval 173
      (one 172 (splitRegion 218 ?_ (splitRegion 464 ?_ ?_)))
      (joinInterval 174
       (one 173 (splitRegion 651 ?_ ?_))
       (one 174 (splitRegion 269 (splitRegion 201 ?_ ?_) (splitRegion 399 ?_ ?_)))))))
  all_goals apply block_ok
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24576 in
theorem span175 : Interval 175 184 := by
  refine (joinInterval 179
    (joinInterval 177
     (joinInterval 176
      (one 175 (splitRegion 270 (splitRegion 205 (splitRegion 157 ?_ ?_) (splitRegion 262 ?_ ?_)) (splitRegion 341 (splitRegion 328 ?_ ?_) (splitRegion 458 ?_ (splitRegion 589 ?_ ?_)))))
      (one 176 (splitRegion 328 (splitRegion 211 (splitRegion 196 ?_ ?_) (splitRegion 265 ?_ (splitRegion 272 ?_ ?_))) (splitRegion 397 (splitRegion 337 ?_ ?_) (splitRegion 461 ?_ (splitRegion 652 ?_ ?_))))))
     (joinInterval 178
      (one 177 (splitRegion 333 ?_ ?_))
      (one 178 (splitRegion 338 ?_ ?_))))
    (joinInterval 181
     (joinInterval 180
      (one 179 (splitRegion 458 ?_ ?_))
      (one 180 (splitRegion 218 (splitRegion 196 (splitRegion 138 ?_ (splitRegion 149 ?_ ?_)) (splitRegion 203 (splitRegion 200 ?_ ?_) (splitRegion 209 ?_ ?_))) (splitRegion 393 (splitRegion 276 (splitRegion 267 ?_ ?_) (splitRegion 334 ?_ ?_)) (splitRegion 462 (splitRegion 400 ?_ ?_) (splitRegion 526 ?_ ?_))))))
     (joinInterval 182
      (one 181 (splitRegion 463 ?_ ?_))
      (joinInterval 183
       (one 182 (splitRegion 280 (splitRegion 204 (splitRegion 89 ?_ (splitRegion 144 ?_ ?_)) (splitRegion 266 (splitRegion 261 ?_ ?_) (splitRegion 270 ?_ ?_))) (splitRegion 396 (splitRegion 331 ?_ (splitRegion 339 ?_ ?_)) (splitRegion 523 (splitRegion 458 ?_ ?_) (splitRegion 652 ?_ ?_)))))
       (one 183 (splitRegion 326 ?_ (splitRegion 465 ?_ ?_)))))))
  all_goals apply block_ok
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24576 in
theorem span184 : Interval 184 192 := by
  refine (joinInterval 188
    (joinInterval 186
     (joinInterval 185
      (one 184 (splitRegion 274 (splitRegion 139 ?_ (splitRegion 203 ?_ ?_)) (splitRegion 457 (splitRegion 391 ?_ ?_) (splitRegion 528 ?_ ?_))))
      (one 185 (splitRegion 272 (splitRegion 196 ?_ ?_) (splitRegion 456 ?_ (splitRegion 654 ?_ ?_)))))
     (joinInterval 187
      (one 186 (splitRegion 331 (splitRegion 197 ?_ (splitRegion 217 ?_ ?_)) (splitRegion 459 ?_ (splitRegion 652 ?_ ?_))))
      (one 187 (splitRegion 268 (splitRegion 197 ?_ (splitRegion 217 ?_ ?_)) (splitRegion 396 (splitRegion 329 ?_ ?_) (splitRegion 521 ?_ ?_))))))
    (joinInterval 190
     (joinInterval 189
      (one 188 (splitRegion 332 (splitRegion 261 ?_ ?_) (splitRegion 464 ?_ ?_)))
      (one 189 (splitRegion 328 (splitRegion 210 (splitRegion 134 ?_ (splitRegion 197 ?_ ?_)) (splitRegion 264 ?_ (splitRegion 272 ?_ ?_))) (splitRegion 401 (splitRegion 336 ?_ (splitRegion 394 ?_ ?_)) (splitRegion 462 ?_ (splitRegion 526 ?_ ?_))))))
     (joinInterval 191
      (one 190 (splitRegion 333 (splitRegion 219 (splitRegion 152 ?_ ?_) (splitRegion 274 ?_ ?_)) (splitRegion 458 (splitRegion 395 ?_ ?_) (splitRegion 525 ?_ ?_))))
      (one 191 (splitRegion 394 ?_ ?_)))))
  all_goals apply block_ok
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24576 in
theorem span192 : Interval 192 198 := by
  refine (joinInterval 195
    (joinInterval 193
     (one 192 (splitRegion 276 (splitRegion 150 (splitRegion 131 ?_ (splitRegion 139 ?_ ?_)) (splitRegion 213 (splitRegion 199 ?_ ?_) (splitRegion 265 ?_ ?_))) (splitRegion 456 (splitRegion 391 (splitRegion 331 ?_ ?_) (splitRegion 397 ?_ ?_)) (splitRegion 526 (splitRegion 463 ?_ ?_) (splitRegion 592 ?_ ?_)))))
     (joinInterval 194
      (one 193 (splitRegion 341 ?_ ?_))
      (one 194 (splitRegion 262 ?_ (splitRegion 398 ?_ ?_)))))
    (joinInterval 196
     (one 195 (splitRegion 283 (splitRegion 213 (splitRegion 145 (splitRegion 137 ?_ ?_) (splitRegion 160 ?_ (splitRegion 203 ?_ ?_))) (splitRegion 265 (splitRegion 261 ?_ ?_) (splitRegion 268 ?_ (splitRegion 274 ?_ ?_)))) (splitRegion 402 (splitRegion 334 (splitRegion 330 ?_ ?_) (splitRegion 341 ?_ (splitRegion 395 ?_ ?_))) (splitRegion 466 (splitRegion 459 ?_ ?_) (splitRegion 527 ?_ (splitRegion 591 ?_ ?_))))))
     (joinInterval 197
      (one 196 (splitRegion 330 (splitRegion 216 (splitRegion 196 (splitRegion 146 ?_ ?_) (splitRegion 204 ?_ ?_)) (splitRegion 271 (splitRegion 264 ?_ ?_) (splitRegion 281 ?_ ?_))) (splitRegion 407 (splitRegion 391 (splitRegion 335 ?_ ?_) (splitRegion 397 ?_ ?_)) (splitRegion 528 (splitRegion 522 ?_ ?_) (splitRegion 652 ?_ ?_)))))
      (one 197 (splitRegion 333 ?_ ?_)))))
  all_goals apply block_ok
  all_goals decide +kernel

theorem allSpans : ∀ L : ℕ, L ≤ 197 → Region L 0 13000 :=
  fun n h => (joinInterval 192 (joinInterval 184 (joinInterval 175 (joinInterval 163 (joinInterval 146 (joinInterval 33 small span33) span146) span163) span175) span184) span192) n (Nat.zero_le n) (Nat.lt_succ_of_le h)

end
end DistinctEight

theorem OMA.solution : OMA.R_oeis_a239066_R1_H3_R1_H2_R1.H2 :=
  DistinctEight.distinct_entries DistinctEight.allSpans
