import OMAReductions.R_barely_lonely_runners_sum_triple_R2
/-!
# The label bound for four through seven speeds

Abishek (@abishekraom). Apache-2.0 for code.
Problem by @cenyejinxi, proposed by @jswiergo, CC BY-SA 4.0.
Builds on reduction R2 (lefttosolve2/open-math-agents#380586) and
@Harry-Jing's observation about deletion times on Left to Solve.

Yi, Gill, Kim and Bu, arXiv:2610.40694v3, Conjecture 1.20,
Proposition 20.1(d) and Theorems 1.6, 11.7, 14.11 and 15.9.
The small cardinalities are known from their work. This argument
does not import their classification. See also N. Alon, Combinatorial
Nullstellensatz, Combin. Probab. Comput. 8 (1999), 7-29, Theorem 1.2.

RunnerShift converts time witnesses to labels and controls deletion.
RunnerFour treats the first cardinality. RunnerPlane gives a height
reduction using two-dimensional configurations. RunnerSieve, RunnerPack
and RunnerThird apply the reduction with successively larger grids.
For seven speeds RunnerStripe chooses a modulus 7p according to the number
of multiples of seven. Times are grouped by residue modulo p. One bit
represents each sorted triple of ranks, including ties. Every uncovered
cell is tested by doubling the modulus or proving a short proportional
return incompatible with the hypotheses. All finite checks use the kernel.
-/

/-! ## Finite checks for seven speeds

The large tables are checked first to limit peak memory. The proofs that
these tests cover all cases follow the geometric argument below. -/
namespace RunnerPair
def folded (q k x : Nat) : Nat := min (k*x%q) (q-k*x%q)

def rel (a b c : Nat) : Bool := a+b == c || b+c == a || c+a == b
def allPos : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f (n+1) && allPos n f
end RunnerPair
namespace RunnerPack
def base : ℕ := 2^64
def radix : ℕ := 2^32
def entry (q x d i : ℕ) := if i.testBit d then q-x else x
end RunnerPack
namespace RunnerPair.Short
open RunnerPack (base radix)
def span (m : ℕ) := (base^m-1)/(base-1)
def nums (m : ℕ) := (m*base^m - base*span m)/(base-1)
end RunnerPair.Short
namespace RunnerSept
def clear (q j x : ℕ) :=
  let r := Nat.mul 7 (Nat.mod (Nat.mul j x) q)
  Nat.ble q r && Nat.ble r (Nat.mul 6 q)
open RunnerPair (folded rel)
def obstruction (a b c d e f g : ℕ) : Bool :=
  b == 0 || c == 0 || d == 0 || e == 0 || f == 0 ||
  g == 0 || a == b || rel a b c || rel a b d || rel a b e ||
  rel a b f || rel a b g || a == c || rel a c d || rel a c e ||
  rel a c f || rel a c g || a == d || rel a d e || rel a d f ||
  rel a d g || a == e || rel a e f || rel a e g || a == f ||
  rel a f g || a == g || b == c || rel b c d || rel b c e ||
  rel b c f || rel b c g || b == d || rel b d e || rel b d f ||
  rel b d g || b == e || rel b e f || rel b e g || b == f ||
  rel b f g || b == g || c == d || rel c d e || rel c d f ||
  rel c d g || c == e || rel c e f || rel c e g || c == f ||
  rel c f g || c == g || d == e || rel d e f || rel d e g ||
  d == f || rel d f g || d == g || e == f || rel e f g ||
  e == g || f == g

end RunnerSept
/-! A bit for each sorted triple of folded residues, including ties.
The blocks are concatenated in order of their largest coordinate. -/
namespace RunnerSept
def total (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total w n + w (n+1)

def fill (n : ℕ) := (1 <<< n) - 1
def blocks (w f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.lor (Nat.land (blocks w f n) (fill (total w n))) (Nat.shiftLeft (f (Nat.succ n)) (total w n))
def pairs := total id
def triples := total pairs
end RunnerSept
namespace RunnerStripe.Time
open RunnerPair.Short (span nums)
open RunnerPack (radix)
def clear (q j x : ℕ) :=
  decide (q ≤ 7*(j*x%q)) && decide (7*(j*x%q) ≤ 6*q)
def width (q : Nat) := min 10000 (5*q/14+2)
def picks (q : Nat) := nums (width q) + q/7*span (width q)
def gate (q x : Nat) :=
  let r := radix*x/q*picks q
  ((r+3681416924*span (width q)) ^^^ (r+613566756*span (width q))) &&& (radix*span (width q))
end RunnerStripe.Time
namespace RunnerStripe.Fast
open RunnerPack (radix entry)
open RunnerStripe.Time (width clear)
open RunnerPair (folded rel)
def obstruction (a b c d e f g : Nat) : Bool :=
  b == 0 || c == 0 || d == 0 || e == 0 || f == 0 ||
  g == 0 || a == b || rel a b c || rel a b d || rel a b e ||
  rel a b f || rel a b g || a == c || rel a c d || rel a c e ||
  rel a c f || rel a c g || a == d || rel a d e || rel a d f ||
  rel a d g || a == e || rel a e f || rel a e g || a == f ||
  rel a f g || a == g || b == c || rel b c d || rel b c e ||
  rel b c f || rel b c g || b == d || rel b d e || rel b d f ||
  rel b d g || b == e || rel b e f || rel b e g || b == f ||
  rel b f g || b == g || c == d || rel c d e || rel c d f ||
  rel c d g || c == e || rel c e f || rel c e g || c == f ||
  rel c f g || c == g || d == e || rel d e f || rel d e g ||
  d == f || rel d f g || d == g || e == f || rel e f g ||
  e == g || f == g

def cut (q b c d e f g k : Nat) :=
  let B := folded q k b
  let C := folded q k c
  let D := folded q k d
  let E := folded q k e
  let F := folded q k f
  let G := folded q k g
  0 < k && 21*k ≤ q && 21*B ≤ q && 21*C ≤ q && 21*D ≤ q && 21*E ≤ q &&
    21*F ≤ q && 21*G ≤ q && obstruction k B C D E F G
def win (q b c d e f g j : ℕ) :=
  clear q j 1 && clear q j b && clear q j c && clear q j d && clear q j e && clear q j f &&
  clear q j g


def smear (w : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x =>
    let z := smear w n x
    z ||| (z >>> (w*2^n))

def period (q : Nat) := 2*(width q/2)+1

def compressed (q x : Nat) :=
  let w := period q
  smear w 6 (RunnerStripe.Time.gate q x) % (1 <<< w)

def stride (q : Nat) := period (2*q)+1
def unit (q : Nat) := 1 <<< stride q
def join (q n x y : Nat) :=
  let edge := unit q ^ (2^n)
  Nat.add (Nat.mod x edge) (Nat.mul edge y)

def tile (q x : Nat) : Nat → Nat
  | 0 => x
  | n+1 =>
    let a := tile q x n
    join q n a a

def fan (q x y d : Nat) : Nat → Nat
  | 0 => x
  | n+1 =>
    if n == d then join q n (tile q x n) (tile q y n)
    else
      let a := fan q x y d n
      join q n a a

def dual (q x d : Nat) :=
  fan q (compressed (2*q) x) (compressed (2*q) (q-x)) d 6

def cap (q : Nat) := 2 ^ period (2*q)
def marks (q : Nat) := tile q (cap q) 6
def pool (q b c d e f g : Nat) :=
  Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (tile q (compressed (2*q) 1) 6) (dual q b 0)) (dual q c 1))
    (dual q d 2)) (dual q e 3)) (dual q f 4)) (dual q g 5)
def left (q b c d e f g : Nat) :=
  let high := marks q
  Nat.xor high (Nat.land (Nat.add (pool q b c d e f g) (tile q (cap q-1) 6)) high)

def locate (w n x : Nat) :=
  let a := 1 <<< w
  let z := 1 <<< (w*n)
  let runs := (z-1)/(a-1)
  let seq := (n*z-a*runs)/(a-1)
  let digit := x ^^^ (x &&& (x-1))
  ((digit*((n-1)*runs-seq)) >>> (w*(n-1)))%a

def each (w : Nat) (pred : Nat → Bool) : Nat → Nat → Bool
  | 0, x => x == 0
  | n+1, x =>
    x == 0 || (
      let i := locate w 64 (x >>> (w-1))
      pred i && each w pred n (x ^^^ (1 <<< (w*i+(w-1)))))

def narrow (q x : Nat) :=
  let count := q/21+1
  let r := Nat.mul (Nat.div (Nat.mul radix x) q) (RunnerPair.Short.nums count)
  let runs := RunnerPair.Short.span count
  let edge := radix/21+65536
  let set := radix*runs
  Nat.xor set (Nat.land (Nat.xor (Nat.add r ((radix-edge)*runs)) (Nat.add r (edge*runs))) set)

def forceNat (n : Nat) (f : Nat → Bool) := Nat.casesOn (motive := fun _ => Bool) (Nat.add n 1) false f
def quickCut (q b c d e f g : Nat) :=
  let m := Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (narrow q g) (narrow q f)) (narrow q e)) (narrow q d)) (narrow q c)) (narrow q b)
  let pos := m >>> 96
  pos != 0 && forceNat (1 + locate 64 (q/21) pos) (cut q b c d e f g)



def visit : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, q,b,c,d,e,f,g => quickCut q b c d e f g
  | n+1,q,b,c,d,e,f,g =>
    quickCut q b c d e f g ||
    each (stride q) (fun i =>
      forceNat i fun i => forceNat (entry q b 0 i) fun B => forceNat (entry q c 1 i) fun C =>
      forceNat (entry q d 2 i) fun D => forceNat (entry q e 3 i) fun E =>
      forceNat (entry q f 4 i) fun F => forceNat (entry q g 5 i) fun G => visit n (2*q) B C D E F G) 64 (left q b c d e f g)
open RunnerSept (total fill)
def unpack (sizes : Nat → Nat) (pred : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, x =>
    x == 0 || (
      let h := total sizes k
      (x >>> h == 0 || forceNat (x >>> h) (pred (k+1))) && forceNat (x &&& fill h) (unpack sizes pred k))
end RunnerStripe.Fast
namespace RunnerSept
open RunnerPair (folded)
def stop (q o x y z r s w k : ℕ) :=
  let A := folded q k o
  let B := folded q k x
  let C := folded q k y
  let D := folded q k z
  let E := folded q k r
  let F := folded q k s
  let G := folded q k w
  0 < A && 21*A ≤ q && 21*B ≤ q && 21*C ≤ q && 21*D ≤ q && 21*E ≤ q &&
    21*F ≤ q && 21*G ≤ q && obstruction A B C D E F G

def event (q o x y z r s w j : ℕ) :=
  clear q j o && clear q j x && clear q j y && clear q j z &&
    clear q j r && clear q j s && clear q j w
def anyTick (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => f (n+1) || anyTick f n
def both (q x : ℕ) (f : ℕ → Bool) :=
  f x && RunnerStripe.Fast.forceNat (q-x) f
def journey : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,q,o,x,y,z,r,s,w =>
    anyTick (event q o x y z r s w) (q/2) || anyTick (stop q o x y z r s w) (q/2)
  | n+1,q,o,x,y,z,r,s,w =>
    anyTick (event q o x y z r s w) (q/2) || anyTick (stop q o x y z r s w) (q/2) ||
    both q o fun A => both q x fun B => both q y fun C => both q z fun D =>
      both q r fun E => both q s fun F => both q w fun G => journey n (2*q) A B C D E F G
end RunnerSept
namespace RunnerStripe
open RunnerSept (journey clear pairs triples blocks fill)
open Fast (forceNat unpack)
open RunnerPair (allPos)
def allow (p x : ℕ) := x%7 == 0 || x%p == 0
def optionRow (p q x : ℕ) (f : ℕ → Bool) :=
  if allow p x then RunnerSept.both q x f else if x%2 == 0 then f x else forceNat (q-x) f
def extra (p x y z r s w : ℕ) :=
  let q := 7*p
  optionRow p q x fun B => optionRow p q y fun C => optionRow p q z fun D =>
    optionRow p q r fun E => optionRow p q s fun F => optionRow p q w fun G =>
      B%2+C%2+D%2+E%2+F%2+G%2 < 2 || journey 3 (2*q) (q-1) B C D E F G
def actual (p x : ℕ) := bif Nat.ble x (Nat.mul 3 p) then Nat.add x (Nat.div (Nat.sub x 1) 6) else Nat.mul 7 (Nat.sub x (Nat.mul 3 p))
def fuel (p : ℕ) := if p ≤ 31 then 7 else 6
def localTest (p x y z r s w : ℕ) :=
  Fast.visit (fuel p) (7*p) x y z r s w && extra p x y z r s w
def good (p j x : Nat) := clear (7*p) j (actual p x)
def single (p j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.lor (single p j n) (Nat.shiftLeft (good p j (Nat.succ n)).toNat n)
def double (p j : Nat) :=
  blocks id (fun c => bif good p j c then single p j c else 0)
def triple (p j : Nat) :=
  blocks pairs (fun d => bif good p j d then double p j d else 0)
def testCell (p b c d e f g : Nat) :=
  forceNat (actual p b) fun x => forceNat (actual p c) fun y =>
    forceNat (actual p d) fun z => forceNat (actual p e) fun r =>
      forceNat (actual p f) fun s => forceNat (actual p g) fun w =>
        localTest p x y z r s w
def missed (p k e f g bits : Nat) :=
  unpack pairs (fun d slab =>
    unpack id (fun c row =>
      allPos c fun b =>
        Nat.beq (Nat.land row (Nat.shiftLeft 1 (Nat.sub b 1))) 0 || testCell p b c d e f g) d slab) k bits
def selected (p f g : Nat) := (List.range (7*p/2+1)).filter
  (fun j => clear (7*p) j 1 && good p j f && good p j g)
def unionOf (p k e : Nat) : List Nat → Nat
  | [] => 0
  | j::js => Nat.lor (bif good p j e then triple p j k else 0) (unionOf p k e js)
def slab (p f g e : Nat) :=
  let k := min e (3*p)
  let z := fill (triples k)
  forceNat (Nat.xor z (Nat.land (unionOf p k e (selected p f g)) z)) (missed p k e f g)
def inner (p t g f : Nat) :=
  if t == 3 then allPos (f-3*p) fun i => forceNat (3*p+i) (slab p f g)
  else allPos (min f (3*p)) (slab p f g)
def stripe (p t j : Nat) :=
  forceNat (3*p+j) fun g =>
    if t == 1 then allPos (3*p) (inner p t g)
    else allPos j fun i => forceNat (3*p+i) (inner p t g)
def batch (lo m : ℕ) (f : ℕ → Bool) :=
  allPos m fun j => Fast.forceNat (lo+j) f
end RunnerStripe
namespace RunnerStripe.Tree
open RunnerSept (clear pairs triples blocks fill)
open Fast (forceNat unpack)
open RunnerPair (allPos)
def stack (p j m : Nat) : Nat → Nat → Nat
  | 0,b => if b < m && good p j (b+1) then double p j (b+1) else 0
  | n+1,b =>
    if b < m then
      let c := b+2^n
      let width := triples c - triples b
      (stack p j m n b &&& fill width) ||| (stack p j m n c <<< width)
    else 0
def column (p i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let j := i+p*n
    (if clear (7*p) j 1 then stack p j (3*p) 8 0 else 0) ||| column p i n
def required (p : Nat) (covers : Nat → Nat) : Nat → Nat → Nat
  | _,0 => fill (triples p)
  | 0,_+1 => 0
  | n+1,k+1 =>
    (covers (n+1) &&& required p covers n k) ||| required p covers n (k+1)
def core1 (p j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => core1 p j n ||| (if good p j (3*p+(n+1)) then 1 <<< n else 0)
def core2 (p j : Nat) :=
  blocks id (fun f => if good p j (3*p+f) then core1 p j f else 0)
def core3 (p j : Nat) :=
  blocks pairs (fun g => if good p j (3*p+g) then core2 p j g else 0) (p/2)
def works (p i b c d : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let j := i+p*n
    (clear (7*p) j 1 && good p j b && good p j c && good p j d) || works p i b c d n
def coverCore (p b c d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    (if works p (n+1) b c d 7 then core3 p (n+1) else 0) ||| coverCore p b c d n
def scan (m : Nat) (pred : Nat → Nat → Nat → Bool) (bits : Nat) :=
  unpack pairs (fun d slab =>
    unpack id (fun c row =>
      allPos c fun b =>
        Nat.beq (Nat.land row (Nat.shiftLeft 1 (Nat.sub b 1))) 0 || pred b c d) d slab) m bits
def rest (p b c d : Nat) :=
  forceNat (fill (triples (p/2)) ^^^ coverCore p b c d (p/2))
    (scan (p/2) (fun e f g => testCell p b c d (3*p+e) (3*p+f) (3*p+g)))
def check3 (p k : Nat) :=
  required (p/2) (core3 p) (p/2) k == fill (triples (p/2)) &&
  forceNat (required (3*p) (fun i => fill (triples (3*p)) ^^^ column p i 7) (p/2) k)
    (scan (3*p) (rest p))
def layer (p i e : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let j := i+p*n
    (if clear (7*p) j 1 && good p j e then stack p j (3*p) 8 0 else 0) ||| layer p i e n
def forcedWord (n : Nat) (f : Nat → Nat) := Nat.casesOn (motive := fun _ => Nat) (Nat.add n 1) 0 f
def filterWord (p v start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => filterWord p v start n ||| (if good p (start+n) v then 1 <<< n else 0)
def brick (p e start : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,z =>
    if z == 0 then 0 else
    (if z &&& (1 <<< n) == 0 then 0 else layer p (start+n) e 7) |||
      forcedWord (z &&& fill n) (brick p e start n)
def missing (p e start w z : Nat) :=
  let all := fill (triples e)
  all ^^^ (all &&& brick p e start w z)
def sieve (p e f g start w : Nat) :=
  forcedWord (filterWord p f start w &&& filterWord p g start w) (missing p e start w)
def pairTest (p e f g : Nat) :=
  forceNat (sieve p e f g 1 7 &&& sieve p e f g 8 7 &&& sieve p e f g 15 7)
    (missed p e e f g)
def section2 (p e : Nat) :=
  allPos (p/2) fun i => forceNat (3*p+i) fun g =>
    allPos i fun j => forceNat (3*p+j) fun f => pairTest p e f g
end RunnerStripe.Tree
namespace RunnerStripe.Tree
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev high29 : check3 29 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev high31 : check3 31 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev high37 : check3 37 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev high41 : check3 41 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev high43 : check3 43 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev high47 : check3 47 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev high53 : check3 53 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev high59 : check3 59 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev high61 : check3 61 9 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b29_38 : batch 0 38 (section2 29) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b29_55 : batch 38 17 (section2 29) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b29_67 : batch 55 12 (section2 29) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b29_77 : batch 67 10 (section2 29) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b29_83 : batch 77 6 (section2 29) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b29_87 : batch 83 4 (section2 29) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b31_40 : batch 0 40 (section2 31) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b31_58 : batch 40 18 (section2 31) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b31_70 : batch 58 12 (section2 31) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b31_79 : batch 70 9 (section2 31) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b31_86 : batch 79 7 (section2 31) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b31_93 : batch 86 7 (section2 31) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b37_43 : batch 0 43 (section2 37) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b37_63 : batch 43 20 (section2 37) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b37_76 : batch 63 13 (section2 37) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b37_86 : batch 76 10 (section2 37) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b37_94 : batch 86 8 (section2 37) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b37_101 : batch 94 7 (section2 37) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b37_106 : batch 101 5 (section2 37) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b37_111 : batch 106 5 (section2 37) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b41_48 : batch 0 48 (section2 41) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b41_65 : batch 48 17 (section2 41) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b41_78 : batch 65 13 (section2 41) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b41_88 : batch 78 10 (section2 41) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b41_96 : batch 88 8 (section2 41) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b41_103 : batch 96 7 (section2 41) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b41_109 : batch 103 6 (section2 41) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b41_114 : batch 109 5 (section2 41) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b41_119 : batch 114 5 (section2 41) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b41_123 : batch 119 4 (section2 41) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b43_45 : batch 0 45 (section2 43) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b43_64 : batch 45 19 (section2 43) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b43_78 : batch 64 14 (section2 43) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b43_88 : batch 78 10 (section2 43) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b43_96 : batch 88 8 (section2 43) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b43_103 : batch 96 7 (section2 43) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b43_109 : batch 103 6 (section2 43) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b43_115 : batch 109 6 (section2 43) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b43_120 : batch 115 5 (section2 43) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b43_125 : batch 120 5 (section2 43) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b43_129 : batch 125 4 (section2 43) := by decide +kernel
end RunnerStripe.Tree
namespace RunnerStripe
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a1_1 : stripe 13 1 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a1_2 : stripe 13 1 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a1_3 : stripe 13 1 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a1_4 : stripe 13 1 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a1_5 : stripe 13 1 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a1_6 : stripe 13 1 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a2_1 : stripe 13 2 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a2_2 : stripe 13 2 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a2_3 : stripe 13 2 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a2_4 : stripe 13 2 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a2_5 : stripe 13 2 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a2_6 : stripe 13 2 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a3_1 : stripe 13 3 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a3_2 : stripe 13 3 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a3_3 : stripe 13 3 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a3_4 : stripe 13 3 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a3_5 : stripe 13 3 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev a3_6 : stripe 13 3 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev q1_0 : batch 0 11 (inner 5 1 16) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev q1_11 : batch 11 1 (inner 5 1 16) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev q1_12 : batch 12 1 (inner 5 1 16) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev q1_13 : batch 13 1 (inner 5 1 16) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev q1_14 : batch 14 1 (inner 5 1 16) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev q2_0 : batch 0 11 (inner 5 1 17) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev q2_11 : batch 11 1 (inner 5 1 17) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev q2_12 : batch 12 1 (inner 5 1 17) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev q2_13 : batch 13 1 (inner 5 1 17) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev q2_14 : batch 14 1 (inner 5 1 17) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c1_1 : stripe 11 1 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c1_2 : stripe 11 1 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c1_3 : stripe 11 1 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c1_4 : stripe 11 1 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c1_5 : stripe 11 1 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c2_1 : stripe 11 2 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c2_2 : stripe 11 2 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c2_3 : stripe 11 2 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c2_4 : stripe 11 2 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c2_5 : stripe 11 2 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c3_1 : stripe 11 3 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c3_2 : stripe 11 3 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c3_3 : stripe 11 3 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c3_4 : stripe 11 3 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev c3_5 : stripe 11 3 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b1_1 : stripe 7 1 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b1_2 : stripe 7 1 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b1_3 : stripe 7 1 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b2_1 : stripe 7 2 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b2_2 : stripe 7 2 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b2_3 : stripe 7 2 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b3_1 : stripe 7 3 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b3_2 : stripe 7 3 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev b3_3 : stripe 7 3 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_1_1 : stripe 17 1 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_1_2 : stripe 17 1 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_1_3 : stripe 17 1 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_1_4 : stripe 17 1 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_1_5 : stripe 17 1 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_1_6 : stripe 17 1 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_1_7 : stripe 17 1 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_1_8 : stripe 17 1 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_2_1 : stripe 17 2 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_2_2 : stripe 17 2 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_2_3 : stripe 17 2 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_2_4 : stripe 17 2 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_2_5 : stripe 17 2 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_2_6 : stripe 17 2 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_2_7 : stripe 17 2 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_2_8 : stripe 17 2 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_3_1 : stripe 17 3 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_3_2 : stripe 17 3 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_3_3 : stripe 17 3 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_3_4 : stripe 17 3 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_3_5 : stripe 17 3 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_3_6 : stripe 17 3 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_3_7 : stripe 17 3 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell17_3_8 : stripe 17 3 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_1_1 : stripe 19 1 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_1_2 : stripe 19 1 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_1_3 : stripe 19 1 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_1_4 : stripe 19 1 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_1_5 : stripe 19 1 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_1_6 : stripe 19 1 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_1_7 : stripe 19 1 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_1_8 : stripe 19 1 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_1_9 : stripe 19 1 9 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_2_1 : stripe 19 2 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_2_2 : stripe 19 2 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_2_3 : stripe 19 2 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_2_4 : stripe 19 2 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_2_5 : stripe 19 2 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_2_6 : stripe 19 2 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_2_7 : stripe 19 2 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_2_8 : stripe 19 2 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_2_9 : stripe 19 2 9 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_3_1 : stripe 19 3 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_3_2 : stripe 19 3 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_3_3 : stripe 19 3 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_3_4 : stripe 19 3 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_3_5 : stripe 19 3 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_3_6 : stripe 19 3 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_3_7 : stripe 19 3 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_3_8 : stripe 19 3 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell19_3_9 : stripe 19 3 9 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_1_1 : stripe 23 1 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_1_2 : stripe 23 1 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_1_3 : stripe 23 1 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_1_4 : stripe 23 1 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_1_5 : stripe 23 1 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_1_6 : stripe 23 1 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_1_7 : stripe 23 1 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_1_8 : stripe 23 1 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_1_9 : stripe 23 1 9 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_1_10 : stripe 23 1 10 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_1_11 : stripe 23 1 11 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_2_1 : stripe 23 2 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_2_2 : stripe 23 2 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_2_3 : stripe 23 2 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_2_4 : stripe 23 2 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_2_5 : stripe 23 2 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_2_6 : stripe 23 2 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_2_7 : stripe 23 2 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_2_8 : stripe 23 2 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_2_9 : stripe 23 2 9 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_2_10 : stripe 23 2 10 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_2_11 : stripe 23 2 11 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_3_1 : stripe 23 3 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_3_2 : stripe 23 3 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_3_3 : stripe 23 3 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_3_4 : stripe 23 3 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_3_5 : stripe 23 3 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_3_6 : stripe 23 3 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_3_7 : stripe 23 3 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_3_8 : stripe 23 3 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_3_9 : stripe 23 3 9 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_3_10 : stripe 23 3 10 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
abbrev cell23_3_11 : stripe 23 3 11 := by decide +kernel
end RunnerStripe
/-! ## Finite checks for six speeds -/
namespace RunnerSieve.Batch
def base : Nat := 2^64
def half : Nat := 2^63
def span (m : Nat) := (base^m-1)/(base-1)
def nums (m : Nat) := (m*base^m - base*span m)/(base-1)

def seek (m x : Nat) :=
  let y := x >>> 63
  let digit := y ^^^ (y &&& (y-1))
  ((digit*((m-1)*span m-nums m)) >>> (64*(m-1)))%base

def scan (m : Nat) (p : Nat → Bool) : Nat → Nat → Bool
  | 0,x => x == 0
  | n+1,x =>
    x == 0 || (let i := seek m x
               p (i+1) && scan m p n (x ^^^ (1 <<< (64*i+63))))
def shelf (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => shelf r m ||| ((r (m+1)%half) <<< (64*m))

def misses (m v d : Nat) :=
  let h := half*span m
  h ^^^ (((v &&& ((d%half)*span m))+(half-1)*span m) &&& h)
end RunnerSieve.Batch
namespace RunnerReturn.Fast
open RunnerPair.Short (span nums)
open RunnerPack (radix)
def width (q : ℕ) := min 4096 (q/3+2)
def picks (q : ℕ) := nums (width q) + q/6*span (width q)
def gate (q x : ℕ) :=
  let r := radix*x/q*picks q
  ((r+3579147606*span (width q)) ^^^ (r+715827882*span (width q))) &&& (radix*span (width q))
end RunnerReturn.Fast
namespace RunnerPack
open RunnerPair (folded rel)
def obstruction (a b c d e f : ℕ) : Bool :=
  b == 0 || c == 0 || d == 0 || e == 0 || f == 0 ||
  a == b || a == c || a == d || a == e ||
  a == f || b == c || b == d || b == e ||
  b == f || c == d || c == e || c == f ||
  d == e || d == f || e == f ||
  rel a b c || rel a b d || rel a b e || rel a b f ||
  rel a c d || rel a c e || rel a c f || rel a d e ||
  rel a d f || rel a e f || rel b c d || rel b c e ||
  rel b c f || rel b d e || rel b d f || rel b e f ||
  rel c d e || rel c d f || rel c e f || rel d e f

def cut (q b c d e f k : ℕ) :=
  let B := folded q k b
  let C := folded q k c
  let D := folded q k d
  let E := folded q k e
  let F := folded q k f
  0 < k && 15*k ≤ q && 15*B ≤ q && 15*C ≤ q && 15*D ≤ q && 15*E ≤ q &&
    15*F ≤ q && obstruction k B C D E F
end RunnerPack
namespace RunnerPack.Fast
open RunnerReturn.Fast (width)
open RunnerPair (allPos)

def smear (w : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x =>
    let z := smear w n x
    z ||| (z >>> (w*2^n))

def period (q : ℕ) := 2*(width q/2)+1

def compressed (q x : ℕ) :=
  let w := period q
  smear w 6 (RunnerReturn.Fast.gate q x) % (1 <<< w)

def stride (q : ℕ) := period (2*q)+1
def unit (q : ℕ) := 1 <<< stride q
def join (q n x y : ℕ) :=
  let edge := unit q ^ (2^n)
  Nat.add (Nat.mod x edge) (Nat.mul edge y)

def tile (q x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    let a := tile q x n
    join q n a a

def fan (q x y d : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    if n == d then join q n (tile q x n) (tile q y n)
    else
      let a := fan q x y d n
      join q n a a

def dual (q x d : ℕ) :=
  Nat.add (Nat.mul (compressed (2*q) x) (fan q 1 0 d 5))
    (Nat.mul (compressed (2*q) (q-x)) (fan q 0 1 d 5))

def cap (q : ℕ) := 2 ^ period (2*q)
def marks (q : ℕ) := tile q (cap q) 5
def pool (q b c d e f : ℕ) :=
  Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (tile q (compressed (2*q) 1) 5)
    (dual q b 0)) (dual q c 1)) (dual q d 2)) (dual q e 3)) (dual q f 4)
def left (q b c d e f : ℕ) :=
  let high := marks q
  Nat.xor high (Nat.land (Nat.add (pool q b c d e f) (tile q (cap q-1) 5)) high)

def locate (w n x : ℕ) :=
  let a := 1 <<< w
  let z := 1 <<< (w*n)
  let runs := (z-1)/(a-1)
  let seq := (n*z-a*runs)/(a-1)
  let digit := x ^^^ (x &&& (x-1))
  ((digit*((n-1)*runs-seq)) >>> (w*(n-1)))%a

def each (w : ℕ) (pred : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, x => x == 0
  | n+1, x =>
    x == 0 || (
      let i := locate w 32 (x >>> (w-1))
      pred i && each w pred n (x ^^^ (1 <<< (w*i+(w-1)))))

def narrow (q x : Nat) :=
  let count := q/15+1
  let r := Nat.mul (Nat.div (Nat.mul radix x) q) (RunnerPair.Short.nums count)
  let runs := RunnerPair.Short.span count
  let edge := radix/15+8192
  let set := radix*runs
  Nat.xor set (Nat.land (Nat.xor (Nat.add r ((radix-edge)*runs)) (Nat.add r (edge*runs))) set)

def forceNat (n : Nat) (f : Nat → Bool) := Nat.casesOn (motive := fun _ => Bool) (Nat.add n 1) false f
def quickCut (q b c d e f : Nat) :=
  let m := Nat.land (Nat.land (Nat.land (Nat.land (narrow q f) (narrow q e)) (narrow q d)) (narrow q c)) (narrow q b)
  let pos := m >>> 96
  pos != 0 && forceNat (1 + locate 64 (q/15) pos) (cut q b c d e f)



def visit : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, q,b,c,d,e,f => quickCut q b c d e f
  | n+1,q,b,c,d,e,f =>
    quickCut q b c d e f ||
    each (stride q) (fun i =>
      forceNat i fun i => forceNat (entry q b 0 i) fun B => forceNat (entry q c 1 i) fun C =>
      forceNat (entry q d 2 i) fun D => forceNat (entry q e 3 i) fun E =>
      forceNat (entry q f 4 i) fun F => visit n (2*q) B C D E F) 32 (left q b c d e f)


open RunnerSieve.Batch (shelf scan misses span)
def launch (q b c d e f : Nat) :=
   decide (b%2+c%2+d%2+e%2+f%2 < 2) ||
   forceNat b fun b => forceNat c fun c => forceNat d fun d => forceNat e fun e =>
     visit 7 q b c d e f


def board (d : Nat) (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | c+1 => r (c+1) % (1 <<< (64*d)) + (board d r c <<< (64*d))

def pairs (q d : Nat) := board d (fun c => shelf (compressed q) c &&&
    ((compressed q c % RunnerSieve.Batch.half)*span c)) d
def tri (d : Nat) := board d (fun c => RunnerSieve.Batch.half*span c) d
def todo (q d m : Nat) := misses (d*d) (pairs q d) m &&& tri d

def panel (q f e : Nat) :=
  allPos e fun d =>
    let m := compressed q 1 &&& compressed q f &&& compressed q e &&& compressed q d
    scan (d*d) (fun i => launch q ((i-1)%d+1) (d-(i-1)/d) d e f) (d*d) (todo q d m)

def trial (q f : Nat) := allPos f (panel q f)
end RunnerPack.Fast
namespace RunnerPack.Fast
open RunnerPair (allPos)
theorem grow {n : Nat} {g : Nat → Bool} (a : g (n+1)) (b : allPos n g) : allPos (n+1) g := by
  rw [allPos,Bool.and_eq_true]
  exact ⟨a,b⟩


set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t11_1 : trial 22 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t11_2 : trial 22 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t11_3 : trial 22 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t11_4 : trial 22 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t11_5 : trial 22 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t11_6 : trial 22 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_7_1 : panel 22 7 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_7_2 : panel 22 7 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_7_3 : panel 22 7 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_7_4 : panel 22 7 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_7_5 : panel 22 7 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_7_6 : panel 22 7 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_7_7 : panel 22 7 7 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t11_7 : trial 22 7 := by
  unfold trial
  exact (RunnerPack.Fast.grow r11_7_7 (RunnerPack.Fast.grow r11_7_6 (RunnerPack.Fast.grow r11_7_5 (RunnerPack.Fast.grow r11_7_4 (RunnerPack.Fast.grow r11_7_3 (RunnerPack.Fast.grow r11_7_2 (RunnerPack.Fast.grow r11_7_1 rfl)))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t11_8 : trial 22 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_9_1 : panel 22 9 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_9_2 : panel 22 9 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_9_3 : panel 22 9 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_9_4 : panel 22 9 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_9_5 : panel 22 9 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_9_6 : panel 22 9 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_9_7 : panel 22 9 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_9_8 : panel 22 9 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_9_9 : panel 22 9 9 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t11_9 : trial 22 9 := by
  unfold trial
  exact (RunnerPack.Fast.grow r11_9_9 (RunnerPack.Fast.grow r11_9_8 (RunnerPack.Fast.grow r11_9_7 (RunnerPack.Fast.grow r11_9_6 (RunnerPack.Fast.grow r11_9_5 (RunnerPack.Fast.grow r11_9_4 (RunnerPack.Fast.grow r11_9_3 (RunnerPack.Fast.grow r11_9_2 (RunnerPack.Fast.grow r11_9_1 rfl)))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t11_10 : trial 22 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_11_1 : panel 22 11 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_11_2 : panel 22 11 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_11_3 : panel 22 11 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_11_4 : panel 22 11 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_11_5 : panel 22 11 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_11_6 : panel 22 11 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_11_7 : panel 22 11 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_11_8 : panel 22 11 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_11_9 : panel 22 11 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_11_10 : panel 22 11 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r11_11_11 : panel 22 11 11 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t11_11 : trial 22 11 := by
  unfold trial
  exact (RunnerPack.Fast.grow r11_11_11 (RunnerPack.Fast.grow r11_11_10 (RunnerPack.Fast.grow r11_11_9 (RunnerPack.Fast.grow r11_11_8 (RunnerPack.Fast.grow r11_11_7 (RunnerPack.Fast.grow r11_11_6 (RunnerPack.Fast.grow r11_11_5 (RunnerPack.Fast.grow r11_11_4 (RunnerPack.Fast.grow r11_11_3 (RunnerPack.Fast.grow r11_11_2 (RunnerPack.Fast.grow r11_11_1 rfl)))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pass11 : allPos 11 (trial 22) := by
  exact (RunnerPack.Fast.grow t11_11 (RunnerPack.Fast.grow t11_10 (RunnerPack.Fast.grow t11_9 (RunnerPack.Fast.grow t11_8 (RunnerPack.Fast.grow t11_7 (RunnerPack.Fast.grow t11_6 (RunnerPack.Fast.grow t11_5 (RunnerPack.Fast.grow t11_4 (RunnerPack.Fast.grow t11_3 (RunnerPack.Fast.grow t11_2 (RunnerPack.Fast.grow t11_1 rfl)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_1 : trial 34 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_2 : trial 34 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_3 : trial 34 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_4 : trial 34 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_5 : trial 34 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_6 : trial 34 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_7 : trial 34 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_8 : trial 34 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_9 : trial 34 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_10 : trial 34 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_11 : trial 34 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_12 : trial 34 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_1 : panel 34 13 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_2 : panel 34 13 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_3 : panel 34 13 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_4 : panel 34 13 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_5 : panel 34 13 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_6 : panel 34 13 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_7 : panel 34 13 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_8 : panel 34 13 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_9 : panel 34 13 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_10 : panel 34 13 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_11 : panel 34 13 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_12 : panel 34 13 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_13_13 : panel 34 13 13 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t17_13 : trial 34 13 := by
  unfold trial
  exact (RunnerPack.Fast.grow r17_13_13 (RunnerPack.Fast.grow r17_13_12 (RunnerPack.Fast.grow r17_13_11 (RunnerPack.Fast.grow r17_13_10 (RunnerPack.Fast.grow r17_13_9 (RunnerPack.Fast.grow r17_13_8 (RunnerPack.Fast.grow r17_13_7 (RunnerPack.Fast.grow r17_13_6 (RunnerPack.Fast.grow r17_13_5 (RunnerPack.Fast.grow r17_13_4 (RunnerPack.Fast.grow r17_13_3 (RunnerPack.Fast.grow r17_13_2 (RunnerPack.Fast.grow r17_13_1 rfl)))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_1 : panel 34 14 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_2 : panel 34 14 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_3 : panel 34 14 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_4 : panel 34 14 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_5 : panel 34 14 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_6 : panel 34 14 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_7 : panel 34 14 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_8 : panel 34 14 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_9 : panel 34 14 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_10 : panel 34 14 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_11 : panel 34 14 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_12 : panel 34 14 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_13 : panel 34 14 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_14_14 : panel 34 14 14 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t17_14 : trial 34 14 := by
  unfold trial
  exact (RunnerPack.Fast.grow r17_14_14 (RunnerPack.Fast.grow r17_14_13 (RunnerPack.Fast.grow r17_14_12 (RunnerPack.Fast.grow r17_14_11 (RunnerPack.Fast.grow r17_14_10 (RunnerPack.Fast.grow r17_14_9 (RunnerPack.Fast.grow r17_14_8 (RunnerPack.Fast.grow r17_14_7 (RunnerPack.Fast.grow r17_14_6 (RunnerPack.Fast.grow r17_14_5 (RunnerPack.Fast.grow r17_14_4 (RunnerPack.Fast.grow r17_14_3 (RunnerPack.Fast.grow r17_14_2 (RunnerPack.Fast.grow r17_14_1 rfl))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_1 : panel 34 15 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_2 : panel 34 15 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_3 : panel 34 15 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_4 : panel 34 15 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_5 : panel 34 15 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_6 : panel 34 15 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_7 : panel 34 15 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_8 : panel 34 15 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_9 : panel 34 15 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_10 : panel 34 15 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_11 : panel 34 15 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_12 : panel 34 15 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_13 : panel 34 15 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_14 : panel 34 15 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_15_15 : panel 34 15 15 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t17_15 : trial 34 15 := by
  unfold trial
  exact (RunnerPack.Fast.grow r17_15_15 (RunnerPack.Fast.grow r17_15_14 (RunnerPack.Fast.grow r17_15_13 (RunnerPack.Fast.grow r17_15_12 (RunnerPack.Fast.grow r17_15_11 (RunnerPack.Fast.grow r17_15_10 (RunnerPack.Fast.grow r17_15_9 (RunnerPack.Fast.grow r17_15_8 (RunnerPack.Fast.grow r17_15_7 (RunnerPack.Fast.grow r17_15_6 (RunnerPack.Fast.grow r17_15_5 (RunnerPack.Fast.grow r17_15_4 (RunnerPack.Fast.grow r17_15_3 (RunnerPack.Fast.grow r17_15_2 (RunnerPack.Fast.grow r17_15_1 rfl)))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t17_16 : trial 34 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_1 : panel 34 17 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_2 : panel 34 17 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_3 : panel 34 17 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_4 : panel 34 17 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_5 : panel 34 17 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_6 : panel 34 17 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_7 : panel 34 17 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_8 : panel 34 17 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_9 : panel 34 17 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_10 : panel 34 17 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_11 : panel 34 17 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_12 : panel 34 17 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_13 : panel 34 17 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_14 : panel 34 17 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_15 : panel 34 17 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_16 : panel 34 17 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r17_17_17 : panel 34 17 17 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t17_17 : trial 34 17 := by
  unfold trial
  exact (RunnerPack.Fast.grow r17_17_17 (RunnerPack.Fast.grow r17_17_16 (RunnerPack.Fast.grow r17_17_15 (RunnerPack.Fast.grow r17_17_14 (RunnerPack.Fast.grow r17_17_13 (RunnerPack.Fast.grow r17_17_12 (RunnerPack.Fast.grow r17_17_11 (RunnerPack.Fast.grow r17_17_10 (RunnerPack.Fast.grow r17_17_9 (RunnerPack.Fast.grow r17_17_8 (RunnerPack.Fast.grow r17_17_7 (RunnerPack.Fast.grow r17_17_6 (RunnerPack.Fast.grow r17_17_5 (RunnerPack.Fast.grow r17_17_4 (RunnerPack.Fast.grow r17_17_3 (RunnerPack.Fast.grow r17_17_2 (RunnerPack.Fast.grow r17_17_1 rfl)))))))))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pass17 : allPos 17 (trial 34) := by
  exact (RunnerPack.Fast.grow t17_17 (RunnerPack.Fast.grow t17_16 (RunnerPack.Fast.grow t17_15 (RunnerPack.Fast.grow t17_14 (RunnerPack.Fast.grow t17_13 (RunnerPack.Fast.grow t17_12 (RunnerPack.Fast.grow t17_11 (RunnerPack.Fast.grow t17_10 (RunnerPack.Fast.grow t17_9 (RunnerPack.Fast.grow t17_8 (RunnerPack.Fast.grow t17_7 (RunnerPack.Fast.grow t17_6 (RunnerPack.Fast.grow t17_5 (RunnerPack.Fast.grow t17_4 (RunnerPack.Fast.grow t17_3 (RunnerPack.Fast.grow t17_2 (RunnerPack.Fast.grow t17_1 rfl)))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_1 : trial 38 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_2 : trial 38 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_3 : trial 38 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_4 : trial 38 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_5 : trial 38 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_6 : trial 38 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_7 : trial 38 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_8 : trial 38 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_9 : trial 38 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_10 : trial 38 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_11 : trial 38 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_12 : trial 38 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t19_13 : trial 38 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_1 : panel 38 14 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_2 : panel 38 14 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_3 : panel 38 14 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_4 : panel 38 14 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_5 : panel 38 14 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_6 : panel 38 14 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_7 : panel 38 14 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_8 : panel 38 14 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_9 : panel 38 14 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_10 : panel 38 14 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_11 : panel 38 14 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_12 : panel 38 14 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_13 : panel 38 14 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_14_14 : panel 38 14 14 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t19_14 : trial 38 14 := by
  unfold trial
  exact (RunnerPack.Fast.grow r19_14_14 (RunnerPack.Fast.grow r19_14_13 (RunnerPack.Fast.grow r19_14_12 (RunnerPack.Fast.grow r19_14_11 (RunnerPack.Fast.grow r19_14_10 (RunnerPack.Fast.grow r19_14_9 (RunnerPack.Fast.grow r19_14_8 (RunnerPack.Fast.grow r19_14_7 (RunnerPack.Fast.grow r19_14_6 (RunnerPack.Fast.grow r19_14_5 (RunnerPack.Fast.grow r19_14_4 (RunnerPack.Fast.grow r19_14_3 (RunnerPack.Fast.grow r19_14_2 (RunnerPack.Fast.grow r19_14_1 rfl))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_1 : panel 38 15 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_2 : panel 38 15 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_3 : panel 38 15 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_4 : panel 38 15 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_5 : panel 38 15 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_6 : panel 38 15 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_7 : panel 38 15 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_8 : panel 38 15 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_9 : panel 38 15 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_10 : panel 38 15 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_11 : panel 38 15 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_12 : panel 38 15 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_13 : panel 38 15 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_14 : panel 38 15 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_15_15 : panel 38 15 15 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t19_15 : trial 38 15 := by
  unfold trial
  exact (RunnerPack.Fast.grow r19_15_15 (RunnerPack.Fast.grow r19_15_14 (RunnerPack.Fast.grow r19_15_13 (RunnerPack.Fast.grow r19_15_12 (RunnerPack.Fast.grow r19_15_11 (RunnerPack.Fast.grow r19_15_10 (RunnerPack.Fast.grow r19_15_9 (RunnerPack.Fast.grow r19_15_8 (RunnerPack.Fast.grow r19_15_7 (RunnerPack.Fast.grow r19_15_6 (RunnerPack.Fast.grow r19_15_5 (RunnerPack.Fast.grow r19_15_4 (RunnerPack.Fast.grow r19_15_3 (RunnerPack.Fast.grow r19_15_2 (RunnerPack.Fast.grow r19_15_1 rfl)))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_1 : panel 38 16 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_2 : panel 38 16 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_3 : panel 38 16 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_4 : panel 38 16 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_5 : panel 38 16 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_6 : panel 38 16 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_7 : panel 38 16 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_8 : panel 38 16 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_9 : panel 38 16 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_10 : panel 38 16 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_11 : panel 38 16 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_12 : panel 38 16 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_13 : panel 38 16 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_14 : panel 38 16 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_15 : panel 38 16 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_16_16 : panel 38 16 16 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t19_16 : trial 38 16 := by
  unfold trial
  exact (RunnerPack.Fast.grow r19_16_16 (RunnerPack.Fast.grow r19_16_15 (RunnerPack.Fast.grow r19_16_14 (RunnerPack.Fast.grow r19_16_13 (RunnerPack.Fast.grow r19_16_12 (RunnerPack.Fast.grow r19_16_11 (RunnerPack.Fast.grow r19_16_10 (RunnerPack.Fast.grow r19_16_9 (RunnerPack.Fast.grow r19_16_8 (RunnerPack.Fast.grow r19_16_7 (RunnerPack.Fast.grow r19_16_6 (RunnerPack.Fast.grow r19_16_5 (RunnerPack.Fast.grow r19_16_4 (RunnerPack.Fast.grow r19_16_3 (RunnerPack.Fast.grow r19_16_2 (RunnerPack.Fast.grow r19_16_1 rfl))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_1 : panel 38 17 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_2 : panel 38 17 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_3 : panel 38 17 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_4 : panel 38 17 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_5 : panel 38 17 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_6 : panel 38 17 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_7 : panel 38 17 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_8 : panel 38 17 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_9 : panel 38 17 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_10 : panel 38 17 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_11 : panel 38 17 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_12 : panel 38 17 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_13 : panel 38 17 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_14 : panel 38 17 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_15 : panel 38 17 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_16 : panel 38 17 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_17_17 : panel 38 17 17 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t19_17 : trial 38 17 := by
  unfold trial
  exact (RunnerPack.Fast.grow r19_17_17 (RunnerPack.Fast.grow r19_17_16 (RunnerPack.Fast.grow r19_17_15 (RunnerPack.Fast.grow r19_17_14 (RunnerPack.Fast.grow r19_17_13 (RunnerPack.Fast.grow r19_17_12 (RunnerPack.Fast.grow r19_17_11 (RunnerPack.Fast.grow r19_17_10 (RunnerPack.Fast.grow r19_17_9 (RunnerPack.Fast.grow r19_17_8 (RunnerPack.Fast.grow r19_17_7 (RunnerPack.Fast.grow r19_17_6 (RunnerPack.Fast.grow r19_17_5 (RunnerPack.Fast.grow r19_17_4 (RunnerPack.Fast.grow r19_17_3 (RunnerPack.Fast.grow r19_17_2 (RunnerPack.Fast.grow r19_17_1 rfl)))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_1 : panel 38 18 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_2 : panel 38 18 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_3 : panel 38 18 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_4 : panel 38 18 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_5 : panel 38 18 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_6 : panel 38 18 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_7 : panel 38 18 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_8 : panel 38 18 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_9 : panel 38 18 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_10 : panel 38 18 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_11 : panel 38 18 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_12 : panel 38 18 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_13 : panel 38 18 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_14 : panel 38 18 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_15 : panel 38 18 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_16 : panel 38 18 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_17 : panel 38 18 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_18_18 : panel 38 18 18 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t19_18 : trial 38 18 := by
  unfold trial
  exact (RunnerPack.Fast.grow r19_18_18 (RunnerPack.Fast.grow r19_18_17 (RunnerPack.Fast.grow r19_18_16 (RunnerPack.Fast.grow r19_18_15 (RunnerPack.Fast.grow r19_18_14 (RunnerPack.Fast.grow r19_18_13 (RunnerPack.Fast.grow r19_18_12 (RunnerPack.Fast.grow r19_18_11 (RunnerPack.Fast.grow r19_18_10 (RunnerPack.Fast.grow r19_18_9 (RunnerPack.Fast.grow r19_18_8 (RunnerPack.Fast.grow r19_18_7 (RunnerPack.Fast.grow r19_18_6 (RunnerPack.Fast.grow r19_18_5 (RunnerPack.Fast.grow r19_18_4 (RunnerPack.Fast.grow r19_18_3 (RunnerPack.Fast.grow r19_18_2 (RunnerPack.Fast.grow r19_18_1 rfl))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_1 : panel 38 19 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_2 : panel 38 19 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_3 : panel 38 19 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_4 : panel 38 19 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_5 : panel 38 19 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_6 : panel 38 19 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_7 : panel 38 19 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_8 : panel 38 19 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_9 : panel 38 19 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_10 : panel 38 19 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_11 : panel 38 19 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_12 : panel 38 19 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_13 : panel 38 19 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_14 : panel 38 19 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_15 : panel 38 19 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_16 : panel 38 19 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_17 : panel 38 19 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_18 : panel 38 19 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r19_19_19 : panel 38 19 19 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t19_19 : trial 38 19 := by
  unfold trial
  exact (RunnerPack.Fast.grow r19_19_19 (RunnerPack.Fast.grow r19_19_18 (RunnerPack.Fast.grow r19_19_17 (RunnerPack.Fast.grow r19_19_16 (RunnerPack.Fast.grow r19_19_15 (RunnerPack.Fast.grow r19_19_14 (RunnerPack.Fast.grow r19_19_13 (RunnerPack.Fast.grow r19_19_12 (RunnerPack.Fast.grow r19_19_11 (RunnerPack.Fast.grow r19_19_10 (RunnerPack.Fast.grow r19_19_9 (RunnerPack.Fast.grow r19_19_8 (RunnerPack.Fast.grow r19_19_7 (RunnerPack.Fast.grow r19_19_6 (RunnerPack.Fast.grow r19_19_5 (RunnerPack.Fast.grow r19_19_4 (RunnerPack.Fast.grow r19_19_3 (RunnerPack.Fast.grow r19_19_2 (RunnerPack.Fast.grow r19_19_1 rfl)))))))))))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pass19 : allPos 19 (trial 38) := by
  exact (RunnerPack.Fast.grow t19_19 (RunnerPack.Fast.grow t19_18 (RunnerPack.Fast.grow t19_17 (RunnerPack.Fast.grow t19_16 (RunnerPack.Fast.grow t19_15 (RunnerPack.Fast.grow t19_14 (RunnerPack.Fast.grow t19_13 (RunnerPack.Fast.grow t19_12 (RunnerPack.Fast.grow t19_11 (RunnerPack.Fast.grow t19_10 (RunnerPack.Fast.grow t19_9 (RunnerPack.Fast.grow t19_8 (RunnerPack.Fast.grow t19_7 (RunnerPack.Fast.grow t19_6 (RunnerPack.Fast.grow t19_5 (RunnerPack.Fast.grow t19_4 (RunnerPack.Fast.grow t19_3 (RunnerPack.Fast.grow t19_2 (RunnerPack.Fast.grow t19_1 rfl)))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_1 : trial 46 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_2 : trial 46 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_3 : trial 46 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_4 : trial 46 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_5 : trial 46 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_6 : trial 46 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_7 : trial 46 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_8 : trial 46 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_9 : trial 46 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_10 : trial 46 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_11 : trial 46 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_12 : trial 46 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_13 : trial 46 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_14 : trial 46 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_15 : trial 46 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_16 : trial 46 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_1 : panel 46 17 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_2 : panel 46 17 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_3 : panel 46 17 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_4 : panel 46 17 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_5 : panel 46 17 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_6 : panel 46 17 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_7 : panel 46 17 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_8 : panel 46 17 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_9 : panel 46 17 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_10 : panel 46 17 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_11 : panel 46 17 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_12 : panel 46 17 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_13 : panel 46 17 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_14 : panel 46 17 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_15 : panel 46 17 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_16 : panel 46 17 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_17_17 : panel 46 17 17 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t23_17 : trial 46 17 := by
  unfold trial
  exact (RunnerPack.Fast.grow r23_17_17 (RunnerPack.Fast.grow r23_17_16 (RunnerPack.Fast.grow r23_17_15 (RunnerPack.Fast.grow r23_17_14 (RunnerPack.Fast.grow r23_17_13 (RunnerPack.Fast.grow r23_17_12 (RunnerPack.Fast.grow r23_17_11 (RunnerPack.Fast.grow r23_17_10 (RunnerPack.Fast.grow r23_17_9 (RunnerPack.Fast.grow r23_17_8 (RunnerPack.Fast.grow r23_17_7 (RunnerPack.Fast.grow r23_17_6 (RunnerPack.Fast.grow r23_17_5 (RunnerPack.Fast.grow r23_17_4 (RunnerPack.Fast.grow r23_17_3 (RunnerPack.Fast.grow r23_17_2 (RunnerPack.Fast.grow r23_17_1 rfl)))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_18 : trial 46 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_1 : panel 46 19 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_2 : panel 46 19 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_3 : panel 46 19 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_4 : panel 46 19 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_5 : panel 46 19 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_6 : panel 46 19 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_7 : panel 46 19 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_8 : panel 46 19 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_9 : panel 46 19 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_10 : panel 46 19 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_11 : panel 46 19 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_12 : panel 46 19 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_13 : panel 46 19 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_14 : panel 46 19 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_15 : panel 46 19 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_16 : panel 46 19 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_17 : panel 46 19 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_18 : panel 46 19 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_19_19 : panel 46 19 19 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t23_19 : trial 46 19 := by
  unfold trial
  exact (RunnerPack.Fast.grow r23_19_19 (RunnerPack.Fast.grow r23_19_18 (RunnerPack.Fast.grow r23_19_17 (RunnerPack.Fast.grow r23_19_16 (RunnerPack.Fast.grow r23_19_15 (RunnerPack.Fast.grow r23_19_14 (RunnerPack.Fast.grow r23_19_13 (RunnerPack.Fast.grow r23_19_12 (RunnerPack.Fast.grow r23_19_11 (RunnerPack.Fast.grow r23_19_10 (RunnerPack.Fast.grow r23_19_9 (RunnerPack.Fast.grow r23_19_8 (RunnerPack.Fast.grow r23_19_7 (RunnerPack.Fast.grow r23_19_6 (RunnerPack.Fast.grow r23_19_5 (RunnerPack.Fast.grow r23_19_4 (RunnerPack.Fast.grow r23_19_3 (RunnerPack.Fast.grow r23_19_2 (RunnerPack.Fast.grow r23_19_1 rfl)))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_20 : trial 46 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_1 : panel 46 21 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_2 : panel 46 21 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_3 : panel 46 21 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_4 : panel 46 21 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_5 : panel 46 21 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_6 : panel 46 21 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_7 : panel 46 21 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_8 : panel 46 21 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_9 : panel 46 21 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_10 : panel 46 21 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_11 : panel 46 21 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_12 : panel 46 21 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_13 : panel 46 21 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_14 : panel 46 21 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_15 : panel 46 21 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_16 : panel 46 21 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_17 : panel 46 21 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_18 : panel 46 21 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_19 : panel 46 21 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_20 : panel 46 21 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_21_21 : panel 46 21 21 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t23_21 : trial 46 21 := by
  unfold trial
  exact (RunnerPack.Fast.grow r23_21_21 (RunnerPack.Fast.grow r23_21_20 (RunnerPack.Fast.grow r23_21_19 (RunnerPack.Fast.grow r23_21_18 (RunnerPack.Fast.grow r23_21_17 (RunnerPack.Fast.grow r23_21_16 (RunnerPack.Fast.grow r23_21_15 (RunnerPack.Fast.grow r23_21_14 (RunnerPack.Fast.grow r23_21_13 (RunnerPack.Fast.grow r23_21_12 (RunnerPack.Fast.grow r23_21_11 (RunnerPack.Fast.grow r23_21_10 (RunnerPack.Fast.grow r23_21_9 (RunnerPack.Fast.grow r23_21_8 (RunnerPack.Fast.grow r23_21_7 (RunnerPack.Fast.grow r23_21_6 (RunnerPack.Fast.grow r23_21_5 (RunnerPack.Fast.grow r23_21_4 (RunnerPack.Fast.grow r23_21_3 (RunnerPack.Fast.grow r23_21_2 (RunnerPack.Fast.grow r23_21_1 rfl)))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t23_22 : trial 46 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_1 : panel 46 23 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_2 : panel 46 23 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_3 : panel 46 23 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_4 : panel 46 23 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_5 : panel 46 23 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_6 : panel 46 23 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_7 : panel 46 23 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_8 : panel 46 23 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_9 : panel 46 23 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_10 : panel 46 23 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_11 : panel 46 23 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_12 : panel 46 23 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_13 : panel 46 23 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_14 : panel 46 23 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_15 : panel 46 23 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_16 : panel 46 23 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_17 : panel 46 23 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_18 : panel 46 23 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_19 : panel 46 23 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_20 : panel 46 23 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_21 : panel 46 23 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_22 : panel 46 23 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r23_23_23 : panel 46 23 23 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t23_23 : trial 46 23 := by
  unfold trial
  exact (RunnerPack.Fast.grow r23_23_23 (RunnerPack.Fast.grow r23_23_22 (RunnerPack.Fast.grow r23_23_21 (RunnerPack.Fast.grow r23_23_20 (RunnerPack.Fast.grow r23_23_19 (RunnerPack.Fast.grow r23_23_18 (RunnerPack.Fast.grow r23_23_17 (RunnerPack.Fast.grow r23_23_16 (RunnerPack.Fast.grow r23_23_15 (RunnerPack.Fast.grow r23_23_14 (RunnerPack.Fast.grow r23_23_13 (RunnerPack.Fast.grow r23_23_12 (RunnerPack.Fast.grow r23_23_11 (RunnerPack.Fast.grow r23_23_10 (RunnerPack.Fast.grow r23_23_9 (RunnerPack.Fast.grow r23_23_8 (RunnerPack.Fast.grow r23_23_7 (RunnerPack.Fast.grow r23_23_6 (RunnerPack.Fast.grow r23_23_5 (RunnerPack.Fast.grow r23_23_4 (RunnerPack.Fast.grow r23_23_3 (RunnerPack.Fast.grow r23_23_2 (RunnerPack.Fast.grow r23_23_1 rfl)))))))))))))))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pass23 : allPos 23 (trial 46) := by
  exact (RunnerPack.Fast.grow t23_23 (RunnerPack.Fast.grow t23_22 (RunnerPack.Fast.grow t23_21 (RunnerPack.Fast.grow t23_20 (RunnerPack.Fast.grow t23_19 (RunnerPack.Fast.grow t23_18 (RunnerPack.Fast.grow t23_17 (RunnerPack.Fast.grow t23_16 (RunnerPack.Fast.grow t23_15 (RunnerPack.Fast.grow t23_14 (RunnerPack.Fast.grow t23_13 (RunnerPack.Fast.grow t23_12 (RunnerPack.Fast.grow t23_11 (RunnerPack.Fast.grow t23_10 (RunnerPack.Fast.grow t23_9 (RunnerPack.Fast.grow t23_8 (RunnerPack.Fast.grow t23_7 (RunnerPack.Fast.grow t23_6 (RunnerPack.Fast.grow t23_5 (RunnerPack.Fast.grow t23_4 (RunnerPack.Fast.grow t23_3 (RunnerPack.Fast.grow t23_2 (RunnerPack.Fast.grow t23_1 rfl)))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_1 : trial 58 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_2 : trial 58 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_3 : trial 58 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_4 : trial 58 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_5 : trial 58 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_6 : trial 58 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_7 : trial 58 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_8 : trial 58 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_9 : trial 58 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_10 : trial 58 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_11 : trial 58 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_12 : trial 58 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_13 : trial 58 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_14 : trial 58 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_15 : trial 58 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_16 : trial 58 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_17 : trial 58 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_18 : trial 58 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_19 : trial 58 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_20 : trial 58 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_1 : panel 58 21 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_2 : panel 58 21 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_3 : panel 58 21 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_4 : panel 58 21 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_5 : panel 58 21 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_6 : panel 58 21 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_7 : panel 58 21 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_8 : panel 58 21 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_9 : panel 58 21 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_10 : panel 58 21 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_11 : panel 58 21 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_12 : panel 58 21 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_13 : panel 58 21 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_14 : panel 58 21 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_15 : panel 58 21 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_16 : panel 58 21 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_17 : panel 58 21 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_18 : panel 58 21 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_19 : panel 58 21 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_20 : panel 58 21 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_21_21 : panel 58 21 21 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t29_21 : trial 58 21 := by
  unfold trial
  exact (RunnerPack.Fast.grow r29_21_21 (RunnerPack.Fast.grow r29_21_20 (RunnerPack.Fast.grow r29_21_19 (RunnerPack.Fast.grow r29_21_18 (RunnerPack.Fast.grow r29_21_17 (RunnerPack.Fast.grow r29_21_16 (RunnerPack.Fast.grow r29_21_15 (RunnerPack.Fast.grow r29_21_14 (RunnerPack.Fast.grow r29_21_13 (RunnerPack.Fast.grow r29_21_12 (RunnerPack.Fast.grow r29_21_11 (RunnerPack.Fast.grow r29_21_10 (RunnerPack.Fast.grow r29_21_9 (RunnerPack.Fast.grow r29_21_8 (RunnerPack.Fast.grow r29_21_7 (RunnerPack.Fast.grow r29_21_6 (RunnerPack.Fast.grow r29_21_5 (RunnerPack.Fast.grow r29_21_4 (RunnerPack.Fast.grow r29_21_3 (RunnerPack.Fast.grow r29_21_2 (RunnerPack.Fast.grow r29_21_1 rfl)))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_22 : trial 58 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_23 : trial 58 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_1 : panel 58 24 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_2 : panel 58 24 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_3 : panel 58 24 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_4 : panel 58 24 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_5 : panel 58 24 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_6 : panel 58 24 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_7 : panel 58 24 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_8 : panel 58 24 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_9 : panel 58 24 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_10 : panel 58 24 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_11 : panel 58 24 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_12 : panel 58 24 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_13 : panel 58 24 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_14 : panel 58 24 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_15 : panel 58 24 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_16 : panel 58 24 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_17 : panel 58 24 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_18 : panel 58 24 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_19 : panel 58 24 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_20 : panel 58 24 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_21 : panel 58 24 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_22 : panel 58 24 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_23 : panel 58 24 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_24_24 : panel 58 24 24 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t29_24 : trial 58 24 := by
  unfold trial
  exact (RunnerPack.Fast.grow r29_24_24 (RunnerPack.Fast.grow r29_24_23 (RunnerPack.Fast.grow r29_24_22 (RunnerPack.Fast.grow r29_24_21 (RunnerPack.Fast.grow r29_24_20 (RunnerPack.Fast.grow r29_24_19 (RunnerPack.Fast.grow r29_24_18 (RunnerPack.Fast.grow r29_24_17 (RunnerPack.Fast.grow r29_24_16 (RunnerPack.Fast.grow r29_24_15 (RunnerPack.Fast.grow r29_24_14 (RunnerPack.Fast.grow r29_24_13 (RunnerPack.Fast.grow r29_24_12 (RunnerPack.Fast.grow r29_24_11 (RunnerPack.Fast.grow r29_24_10 (RunnerPack.Fast.grow r29_24_9 (RunnerPack.Fast.grow r29_24_8 (RunnerPack.Fast.grow r29_24_7 (RunnerPack.Fast.grow r29_24_6 (RunnerPack.Fast.grow r29_24_5 (RunnerPack.Fast.grow r29_24_4 (RunnerPack.Fast.grow r29_24_3 (RunnerPack.Fast.grow r29_24_2 (RunnerPack.Fast.grow r29_24_1 rfl))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_1 : panel 58 25 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_2 : panel 58 25 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_3 : panel 58 25 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_4 : panel 58 25 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_5 : panel 58 25 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_6 : panel 58 25 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_7 : panel 58 25 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_8 : panel 58 25 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_9 : panel 58 25 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_10 : panel 58 25 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_11 : panel 58 25 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_12 : panel 58 25 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_13 : panel 58 25 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_14 : panel 58 25 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_15 : panel 58 25 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_16 : panel 58 25 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_17 : panel 58 25 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_18 : panel 58 25 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_19 : panel 58 25 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_20 : panel 58 25 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_21 : panel 58 25 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_22 : panel 58 25 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_23 : panel 58 25 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_24 : panel 58 25 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_25_25 : panel 58 25 25 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t29_25 : trial 58 25 := by
  unfold trial
  exact (RunnerPack.Fast.grow r29_25_25 (RunnerPack.Fast.grow r29_25_24 (RunnerPack.Fast.grow r29_25_23 (RunnerPack.Fast.grow r29_25_22 (RunnerPack.Fast.grow r29_25_21 (RunnerPack.Fast.grow r29_25_20 (RunnerPack.Fast.grow r29_25_19 (RunnerPack.Fast.grow r29_25_18 (RunnerPack.Fast.grow r29_25_17 (RunnerPack.Fast.grow r29_25_16 (RunnerPack.Fast.grow r29_25_15 (RunnerPack.Fast.grow r29_25_14 (RunnerPack.Fast.grow r29_25_13 (RunnerPack.Fast.grow r29_25_12 (RunnerPack.Fast.grow r29_25_11 (RunnerPack.Fast.grow r29_25_10 (RunnerPack.Fast.grow r29_25_9 (RunnerPack.Fast.grow r29_25_8 (RunnerPack.Fast.grow r29_25_7 (RunnerPack.Fast.grow r29_25_6 (RunnerPack.Fast.grow r29_25_5 (RunnerPack.Fast.grow r29_25_4 (RunnerPack.Fast.grow r29_25_3 (RunnerPack.Fast.grow r29_25_2 (RunnerPack.Fast.grow r29_25_1 rfl)))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_26 : trial 58 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_1 : panel 58 27 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_2 : panel 58 27 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_3 : panel 58 27 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_4 : panel 58 27 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_5 : panel 58 27 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_6 : panel 58 27 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_7 : panel 58 27 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_8 : panel 58 27 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_9 : panel 58 27 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_10 : panel 58 27 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_11 : panel 58 27 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_12 : panel 58 27 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_13 : panel 58 27 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_14 : panel 58 27 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_15 : panel 58 27 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_16 : panel 58 27 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_17 : panel 58 27 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_18 : panel 58 27 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_19 : panel 58 27 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_20 : panel 58 27 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_21 : panel 58 27 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_22 : panel 58 27 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_23 : panel 58 27 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_24 : panel 58 27 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_25 : panel 58 27 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_26 : panel 58 27 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_27_27 : panel 58 27 27 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t29_27 : trial 58 27 := by
  unfold trial
  exact (RunnerPack.Fast.grow r29_27_27 (RunnerPack.Fast.grow r29_27_26 (RunnerPack.Fast.grow r29_27_25 (RunnerPack.Fast.grow r29_27_24 (RunnerPack.Fast.grow r29_27_23 (RunnerPack.Fast.grow r29_27_22 (RunnerPack.Fast.grow r29_27_21 (RunnerPack.Fast.grow r29_27_20 (RunnerPack.Fast.grow r29_27_19 (RunnerPack.Fast.grow r29_27_18 (RunnerPack.Fast.grow r29_27_17 (RunnerPack.Fast.grow r29_27_16 (RunnerPack.Fast.grow r29_27_15 (RunnerPack.Fast.grow r29_27_14 (RunnerPack.Fast.grow r29_27_13 (RunnerPack.Fast.grow r29_27_12 (RunnerPack.Fast.grow r29_27_11 (RunnerPack.Fast.grow r29_27_10 (RunnerPack.Fast.grow r29_27_9 (RunnerPack.Fast.grow r29_27_8 (RunnerPack.Fast.grow r29_27_7 (RunnerPack.Fast.grow r29_27_6 (RunnerPack.Fast.grow r29_27_5 (RunnerPack.Fast.grow r29_27_4 (RunnerPack.Fast.grow r29_27_3 (RunnerPack.Fast.grow r29_27_2 (RunnerPack.Fast.grow r29_27_1 rfl)))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t29_28 : trial 58 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_1 : panel 58 29 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_2 : panel 58 29 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_3 : panel 58 29 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_4 : panel 58 29 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_5 : panel 58 29 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_6 : panel 58 29 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_7 : panel 58 29 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_8 : panel 58 29 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_9 : panel 58 29 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_10 : panel 58 29 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_11 : panel 58 29 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_12 : panel 58 29 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_13 : panel 58 29 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_14 : panel 58 29 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_15 : panel 58 29 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_16 : panel 58 29 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_17 : panel 58 29 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_18 : panel 58 29 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_19 : panel 58 29 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_20 : panel 58 29 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_21 : panel 58 29 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_22 : panel 58 29 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_23 : panel 58 29 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_24 : panel 58 29 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_25 : panel 58 29 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_26 : panel 58 29 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_27 : panel 58 29 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_28 : panel 58 29 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r29_29_29 : panel 58 29 29 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t29_29 : trial 58 29 := by
  unfold trial
  exact (RunnerPack.Fast.grow r29_29_29 (RunnerPack.Fast.grow r29_29_28 (RunnerPack.Fast.grow r29_29_27 (RunnerPack.Fast.grow r29_29_26 (RunnerPack.Fast.grow r29_29_25 (RunnerPack.Fast.grow r29_29_24 (RunnerPack.Fast.grow r29_29_23 (RunnerPack.Fast.grow r29_29_22 (RunnerPack.Fast.grow r29_29_21 (RunnerPack.Fast.grow r29_29_20 (RunnerPack.Fast.grow r29_29_19 (RunnerPack.Fast.grow r29_29_18 (RunnerPack.Fast.grow r29_29_17 (RunnerPack.Fast.grow r29_29_16 (RunnerPack.Fast.grow r29_29_15 (RunnerPack.Fast.grow r29_29_14 (RunnerPack.Fast.grow r29_29_13 (RunnerPack.Fast.grow r29_29_12 (RunnerPack.Fast.grow r29_29_11 (RunnerPack.Fast.grow r29_29_10 (RunnerPack.Fast.grow r29_29_9 (RunnerPack.Fast.grow r29_29_8 (RunnerPack.Fast.grow r29_29_7 (RunnerPack.Fast.grow r29_29_6 (RunnerPack.Fast.grow r29_29_5 (RunnerPack.Fast.grow r29_29_4 (RunnerPack.Fast.grow r29_29_3 (RunnerPack.Fast.grow r29_29_2 (RunnerPack.Fast.grow r29_29_1 rfl)))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pass29 : allPos 29 (trial 58) := by
  exact (RunnerPack.Fast.grow t29_29 (RunnerPack.Fast.grow t29_28 (RunnerPack.Fast.grow t29_27 (RunnerPack.Fast.grow t29_26 (RunnerPack.Fast.grow t29_25 (RunnerPack.Fast.grow t29_24 (RunnerPack.Fast.grow t29_23 (RunnerPack.Fast.grow t29_22 (RunnerPack.Fast.grow t29_21 (RunnerPack.Fast.grow t29_20 (RunnerPack.Fast.grow t29_19 (RunnerPack.Fast.grow t29_18 (RunnerPack.Fast.grow t29_17 (RunnerPack.Fast.grow t29_16 (RunnerPack.Fast.grow t29_15 (RunnerPack.Fast.grow t29_14 (RunnerPack.Fast.grow t29_13 (RunnerPack.Fast.grow t29_12 (RunnerPack.Fast.grow t29_11 (RunnerPack.Fast.grow t29_10 (RunnerPack.Fast.grow t29_9 (RunnerPack.Fast.grow t29_8 (RunnerPack.Fast.grow t29_7 (RunnerPack.Fast.grow t29_6 (RunnerPack.Fast.grow t29_5 (RunnerPack.Fast.grow t29_4 (RunnerPack.Fast.grow t29_3 (RunnerPack.Fast.grow t29_2 (RunnerPack.Fast.grow t29_1 rfl)))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_1 : trial 62 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_2 : trial 62 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_3 : trial 62 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_4 : trial 62 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_5 : trial 62 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_6 : trial 62 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_7 : trial 62 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_8 : trial 62 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_9 : trial 62 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_10 : trial 62 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_11 : trial 62 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_12 : trial 62 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_13 : trial 62 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_14 : trial 62 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_15 : trial 62 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_16 : trial 62 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_17 : trial 62 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_18 : trial 62 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_19 : trial 62 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_20 : trial 62 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_21 : trial 62 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_1 : panel 62 22 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_2 : panel 62 22 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_3 : panel 62 22 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_4 : panel 62 22 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_5 : panel 62 22 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_6 : panel 62 22 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_7 : panel 62 22 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_8 : panel 62 22 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_9 : panel 62 22 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_10 : panel 62 22 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_11 : panel 62 22 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_12 : panel 62 22 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_13 : panel 62 22 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_14 : panel 62 22 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_15 : panel 62 22 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_16 : panel 62 22 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_17 : panel 62 22 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_18 : panel 62 22 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_19 : panel 62 22 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_20 : panel 62 22 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_21 : panel 62 22 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_22_22 : panel 62 22 22 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t31_22 : trial 62 22 := by
  unfold trial
  exact (RunnerPack.Fast.grow r31_22_22 (RunnerPack.Fast.grow r31_22_21 (RunnerPack.Fast.grow r31_22_20 (RunnerPack.Fast.grow r31_22_19 (RunnerPack.Fast.grow r31_22_18 (RunnerPack.Fast.grow r31_22_17 (RunnerPack.Fast.grow r31_22_16 (RunnerPack.Fast.grow r31_22_15 (RunnerPack.Fast.grow r31_22_14 (RunnerPack.Fast.grow r31_22_13 (RunnerPack.Fast.grow r31_22_12 (RunnerPack.Fast.grow r31_22_11 (RunnerPack.Fast.grow r31_22_10 (RunnerPack.Fast.grow r31_22_9 (RunnerPack.Fast.grow r31_22_8 (RunnerPack.Fast.grow r31_22_7 (RunnerPack.Fast.grow r31_22_6 (RunnerPack.Fast.grow r31_22_5 (RunnerPack.Fast.grow r31_22_4 (RunnerPack.Fast.grow r31_22_3 (RunnerPack.Fast.grow r31_22_2 (RunnerPack.Fast.grow r31_22_1 rfl))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_23 : trial 62 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_24 : trial 62 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_1 : panel 62 25 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_2 : panel 62 25 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_3 : panel 62 25 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_4 : panel 62 25 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_5 : panel 62 25 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_6 : panel 62 25 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_7 : panel 62 25 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_8 : panel 62 25 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_9 : panel 62 25 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_10 : panel 62 25 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_11 : panel 62 25 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_12 : panel 62 25 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_13 : panel 62 25 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_14 : panel 62 25 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_15 : panel 62 25 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_16 : panel 62 25 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_17 : panel 62 25 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_18 : panel 62 25 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_19 : panel 62 25 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_20 : panel 62 25 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_21 : panel 62 25 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_22 : panel 62 25 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_23 : panel 62 25 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_24 : panel 62 25 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_25_25 : panel 62 25 25 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t31_25 : trial 62 25 := by
  unfold trial
  exact (RunnerPack.Fast.grow r31_25_25 (RunnerPack.Fast.grow r31_25_24 (RunnerPack.Fast.grow r31_25_23 (RunnerPack.Fast.grow r31_25_22 (RunnerPack.Fast.grow r31_25_21 (RunnerPack.Fast.grow r31_25_20 (RunnerPack.Fast.grow r31_25_19 (RunnerPack.Fast.grow r31_25_18 (RunnerPack.Fast.grow r31_25_17 (RunnerPack.Fast.grow r31_25_16 (RunnerPack.Fast.grow r31_25_15 (RunnerPack.Fast.grow r31_25_14 (RunnerPack.Fast.grow r31_25_13 (RunnerPack.Fast.grow r31_25_12 (RunnerPack.Fast.grow r31_25_11 (RunnerPack.Fast.grow r31_25_10 (RunnerPack.Fast.grow r31_25_9 (RunnerPack.Fast.grow r31_25_8 (RunnerPack.Fast.grow r31_25_7 (RunnerPack.Fast.grow r31_25_6 (RunnerPack.Fast.grow r31_25_5 (RunnerPack.Fast.grow r31_25_4 (RunnerPack.Fast.grow r31_25_3 (RunnerPack.Fast.grow r31_25_2 (RunnerPack.Fast.grow r31_25_1 rfl)))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_26 : trial 62 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_27 : trial 62 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_1 : panel 62 28 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_2 : panel 62 28 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_3 : panel 62 28 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_4 : panel 62 28 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_5 : panel 62 28 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_6 : panel 62 28 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_7 : panel 62 28 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_8 : panel 62 28 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_9 : panel 62 28 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_10 : panel 62 28 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_11 : panel 62 28 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_12 : panel 62 28 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_13 : panel 62 28 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_14 : panel 62 28 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_15 : panel 62 28 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_16 : panel 62 28 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_17 : panel 62 28 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_18 : panel 62 28 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_19 : panel 62 28 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_20 : panel 62 28 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_21 : panel 62 28 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_22 : panel 62 28 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_23 : panel 62 28 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_24 : panel 62 28 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_25 : panel 62 28 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_26 : panel 62 28 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_27 : panel 62 28 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_28_28 : panel 62 28 28 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t31_28 : trial 62 28 := by
  unfold trial
  exact (RunnerPack.Fast.grow r31_28_28 (RunnerPack.Fast.grow r31_28_27 (RunnerPack.Fast.grow r31_28_26 (RunnerPack.Fast.grow r31_28_25 (RunnerPack.Fast.grow r31_28_24 (RunnerPack.Fast.grow r31_28_23 (RunnerPack.Fast.grow r31_28_22 (RunnerPack.Fast.grow r31_28_21 (RunnerPack.Fast.grow r31_28_20 (RunnerPack.Fast.grow r31_28_19 (RunnerPack.Fast.grow r31_28_18 (RunnerPack.Fast.grow r31_28_17 (RunnerPack.Fast.grow r31_28_16 (RunnerPack.Fast.grow r31_28_15 (RunnerPack.Fast.grow r31_28_14 (RunnerPack.Fast.grow r31_28_13 (RunnerPack.Fast.grow r31_28_12 (RunnerPack.Fast.grow r31_28_11 (RunnerPack.Fast.grow r31_28_10 (RunnerPack.Fast.grow r31_28_9 (RunnerPack.Fast.grow r31_28_8 (RunnerPack.Fast.grow r31_28_7 (RunnerPack.Fast.grow r31_28_6 (RunnerPack.Fast.grow r31_28_5 (RunnerPack.Fast.grow r31_28_4 (RunnerPack.Fast.grow r31_28_3 (RunnerPack.Fast.grow r31_28_2 (RunnerPack.Fast.grow r31_28_1 rfl))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_1 : panel 62 29 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_2 : panel 62 29 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_3 : panel 62 29 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_4 : panel 62 29 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_5 : panel 62 29 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_6 : panel 62 29 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_7 : panel 62 29 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_8 : panel 62 29 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_9 : panel 62 29 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_10 : panel 62 29 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_11 : panel 62 29 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_12 : panel 62 29 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_13 : panel 62 29 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_14 : panel 62 29 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_15 : panel 62 29 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_16 : panel 62 29 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_17 : panel 62 29 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_18 : panel 62 29 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_19 : panel 62 29 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_20 : panel 62 29 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_21 : panel 62 29 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_22 : panel 62 29 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_23 : panel 62 29 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_24 : panel 62 29 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_25 : panel 62 29 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_26 : panel 62 29 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_27 : panel 62 29 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_28 : panel 62 29 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_29_29 : panel 62 29 29 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t31_29 : trial 62 29 := by
  unfold trial
  exact (RunnerPack.Fast.grow r31_29_29 (RunnerPack.Fast.grow r31_29_28 (RunnerPack.Fast.grow r31_29_27 (RunnerPack.Fast.grow r31_29_26 (RunnerPack.Fast.grow r31_29_25 (RunnerPack.Fast.grow r31_29_24 (RunnerPack.Fast.grow r31_29_23 (RunnerPack.Fast.grow r31_29_22 (RunnerPack.Fast.grow r31_29_21 (RunnerPack.Fast.grow r31_29_20 (RunnerPack.Fast.grow r31_29_19 (RunnerPack.Fast.grow r31_29_18 (RunnerPack.Fast.grow r31_29_17 (RunnerPack.Fast.grow r31_29_16 (RunnerPack.Fast.grow r31_29_15 (RunnerPack.Fast.grow r31_29_14 (RunnerPack.Fast.grow r31_29_13 (RunnerPack.Fast.grow r31_29_12 (RunnerPack.Fast.grow r31_29_11 (RunnerPack.Fast.grow r31_29_10 (RunnerPack.Fast.grow r31_29_9 (RunnerPack.Fast.grow r31_29_8 (RunnerPack.Fast.grow r31_29_7 (RunnerPack.Fast.grow r31_29_6 (RunnerPack.Fast.grow r31_29_5 (RunnerPack.Fast.grow r31_29_4 (RunnerPack.Fast.grow r31_29_3 (RunnerPack.Fast.grow r31_29_2 (RunnerPack.Fast.grow r31_29_1 rfl)))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t31_30 : trial 62 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_1 : panel 62 31 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_2 : panel 62 31 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_3 : panel 62 31 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_4 : panel 62 31 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_5 : panel 62 31 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_6 : panel 62 31 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_7 : panel 62 31 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_8 : panel 62 31 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_9 : panel 62 31 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_10 : panel 62 31 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_11 : panel 62 31 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_12 : panel 62 31 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_13 : panel 62 31 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_14 : panel 62 31 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_15 : panel 62 31 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_16 : panel 62 31 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_17 : panel 62 31 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_18 : panel 62 31 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_19 : panel 62 31 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_20 : panel 62 31 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_21 : panel 62 31 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_22 : panel 62 31 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_23 : panel 62 31 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_24 : panel 62 31 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_25 : panel 62 31 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_26 : panel 62 31 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_27 : panel 62 31 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_28 : panel 62 31 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_29 : panel 62 31 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_30 : panel 62 31 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r31_31_31 : panel 62 31 31 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t31_31 : trial 62 31 := by
  unfold trial
  exact (RunnerPack.Fast.grow r31_31_31 (RunnerPack.Fast.grow r31_31_30 (RunnerPack.Fast.grow r31_31_29 (RunnerPack.Fast.grow r31_31_28 (RunnerPack.Fast.grow r31_31_27 (RunnerPack.Fast.grow r31_31_26 (RunnerPack.Fast.grow r31_31_25 (RunnerPack.Fast.grow r31_31_24 (RunnerPack.Fast.grow r31_31_23 (RunnerPack.Fast.grow r31_31_22 (RunnerPack.Fast.grow r31_31_21 (RunnerPack.Fast.grow r31_31_20 (RunnerPack.Fast.grow r31_31_19 (RunnerPack.Fast.grow r31_31_18 (RunnerPack.Fast.grow r31_31_17 (RunnerPack.Fast.grow r31_31_16 (RunnerPack.Fast.grow r31_31_15 (RunnerPack.Fast.grow r31_31_14 (RunnerPack.Fast.grow r31_31_13 (RunnerPack.Fast.grow r31_31_12 (RunnerPack.Fast.grow r31_31_11 (RunnerPack.Fast.grow r31_31_10 (RunnerPack.Fast.grow r31_31_9 (RunnerPack.Fast.grow r31_31_8 (RunnerPack.Fast.grow r31_31_7 (RunnerPack.Fast.grow r31_31_6 (RunnerPack.Fast.grow r31_31_5 (RunnerPack.Fast.grow r31_31_4 (RunnerPack.Fast.grow r31_31_3 (RunnerPack.Fast.grow r31_31_2 (RunnerPack.Fast.grow r31_31_1 rfl)))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pass31 : allPos 31 (trial 62) := by
  exact (RunnerPack.Fast.grow t31_31 (RunnerPack.Fast.grow t31_30 (RunnerPack.Fast.grow t31_29 (RunnerPack.Fast.grow t31_28 (RunnerPack.Fast.grow t31_27 (RunnerPack.Fast.grow t31_26 (RunnerPack.Fast.grow t31_25 (RunnerPack.Fast.grow t31_24 (RunnerPack.Fast.grow t31_23 (RunnerPack.Fast.grow t31_22 (RunnerPack.Fast.grow t31_21 (RunnerPack.Fast.grow t31_20 (RunnerPack.Fast.grow t31_19 (RunnerPack.Fast.grow t31_18 (RunnerPack.Fast.grow t31_17 (RunnerPack.Fast.grow t31_16 (RunnerPack.Fast.grow t31_15 (RunnerPack.Fast.grow t31_14 (RunnerPack.Fast.grow t31_13 (RunnerPack.Fast.grow t31_12 (RunnerPack.Fast.grow t31_11 (RunnerPack.Fast.grow t31_10 (RunnerPack.Fast.grow t31_9 (RunnerPack.Fast.grow t31_8 (RunnerPack.Fast.grow t31_7 (RunnerPack.Fast.grow t31_6 (RunnerPack.Fast.grow t31_5 (RunnerPack.Fast.grow t31_4 (RunnerPack.Fast.grow t31_3 (RunnerPack.Fast.grow t31_2 (RunnerPack.Fast.grow t31_1 rfl)))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_1 : trial 74 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_2 : trial 74 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_3 : trial 74 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_4 : trial 74 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_5 : trial 74 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_6 : trial 74 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_7 : trial 74 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_8 : trial 74 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_9 : trial 74 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_10 : trial 74 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_11 : trial 74 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_12 : trial 74 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_13 : trial 74 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_14 : trial 74 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_15 : trial 74 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_16 : trial 74 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_17 : trial 74 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_18 : trial 74 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_19 : trial 74 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_20 : trial 74 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_21 : trial 74 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_22 : trial 74 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_23 : trial 74 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_24 : trial 74 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_25 : trial 74 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_1 : panel 74 26 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_2 : panel 74 26 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_3 : panel 74 26 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_4 : panel 74 26 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_5 : panel 74 26 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_6 : panel 74 26 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_7 : panel 74 26 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_8 : panel 74 26 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_9 : panel 74 26 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_10 : panel 74 26 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_11 : panel 74 26 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_12 : panel 74 26 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_13 : panel 74 26 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_14 : panel 74 26 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_15 : panel 74 26 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_16 : panel 74 26 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_17 : panel 74 26 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_18 : panel 74 26 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_19 : panel 74 26 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_20 : panel 74 26 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_21 : panel 74 26 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_22 : panel 74 26 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_23 : panel 74 26 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_24 : panel 74 26 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_25 : panel 74 26 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_26_26 : panel 74 26 26 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t37_26 : trial 74 26 := by
  unfold trial
  exact (RunnerPack.Fast.grow r37_26_26 (RunnerPack.Fast.grow r37_26_25 (RunnerPack.Fast.grow r37_26_24 (RunnerPack.Fast.grow r37_26_23 (RunnerPack.Fast.grow r37_26_22 (RunnerPack.Fast.grow r37_26_21 (RunnerPack.Fast.grow r37_26_20 (RunnerPack.Fast.grow r37_26_19 (RunnerPack.Fast.grow r37_26_18 (RunnerPack.Fast.grow r37_26_17 (RunnerPack.Fast.grow r37_26_16 (RunnerPack.Fast.grow r37_26_15 (RunnerPack.Fast.grow r37_26_14 (RunnerPack.Fast.grow r37_26_13 (RunnerPack.Fast.grow r37_26_12 (RunnerPack.Fast.grow r37_26_11 (RunnerPack.Fast.grow r37_26_10 (RunnerPack.Fast.grow r37_26_9 (RunnerPack.Fast.grow r37_26_8 (RunnerPack.Fast.grow r37_26_7 (RunnerPack.Fast.grow r37_26_6 (RunnerPack.Fast.grow r37_26_5 (RunnerPack.Fast.grow r37_26_4 (RunnerPack.Fast.grow r37_26_3 (RunnerPack.Fast.grow r37_26_2 (RunnerPack.Fast.grow r37_26_1 rfl))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_27 : trial 74 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_28 : trial 74 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_1 : panel 74 29 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_2 : panel 74 29 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_3 : panel 74 29 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_4 : panel 74 29 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_5 : panel 74 29 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_6 : panel 74 29 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_7 : panel 74 29 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_8 : panel 74 29 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_9 : panel 74 29 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_10 : panel 74 29 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_11 : panel 74 29 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_12 : panel 74 29 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_13 : panel 74 29 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_14 : panel 74 29 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_15 : panel 74 29 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_16 : panel 74 29 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_17 : panel 74 29 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_18 : panel 74 29 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_19 : panel 74 29 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_20 : panel 74 29 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_21 : panel 74 29 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_22 : panel 74 29 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_23 : panel 74 29 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_24 : panel 74 29 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_25 : panel 74 29 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_26 : panel 74 29 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_27 : panel 74 29 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_28 : panel 74 29 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_29_29 : panel 74 29 29 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t37_29 : trial 74 29 := by
  unfold trial
  exact (RunnerPack.Fast.grow r37_29_29 (RunnerPack.Fast.grow r37_29_28 (RunnerPack.Fast.grow r37_29_27 (RunnerPack.Fast.grow r37_29_26 (RunnerPack.Fast.grow r37_29_25 (RunnerPack.Fast.grow r37_29_24 (RunnerPack.Fast.grow r37_29_23 (RunnerPack.Fast.grow r37_29_22 (RunnerPack.Fast.grow r37_29_21 (RunnerPack.Fast.grow r37_29_20 (RunnerPack.Fast.grow r37_29_19 (RunnerPack.Fast.grow r37_29_18 (RunnerPack.Fast.grow r37_29_17 (RunnerPack.Fast.grow r37_29_16 (RunnerPack.Fast.grow r37_29_15 (RunnerPack.Fast.grow r37_29_14 (RunnerPack.Fast.grow r37_29_13 (RunnerPack.Fast.grow r37_29_12 (RunnerPack.Fast.grow r37_29_11 (RunnerPack.Fast.grow r37_29_10 (RunnerPack.Fast.grow r37_29_9 (RunnerPack.Fast.grow r37_29_8 (RunnerPack.Fast.grow r37_29_7 (RunnerPack.Fast.grow r37_29_6 (RunnerPack.Fast.grow r37_29_5 (RunnerPack.Fast.grow r37_29_4 (RunnerPack.Fast.grow r37_29_3 (RunnerPack.Fast.grow r37_29_2 (RunnerPack.Fast.grow r37_29_1 rfl)))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_30 : trial 74 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_31 : trial 74 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_32 : trial 74 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_1 : panel 74 33 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_2 : panel 74 33 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_3 : panel 74 33 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_4 : panel 74 33 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_5 : panel 74 33 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_6 : panel 74 33 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_7 : panel 74 33 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_8 : panel 74 33 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_9 : panel 74 33 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_10 : panel 74 33 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_11 : panel 74 33 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_12 : panel 74 33 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_13 : panel 74 33 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_14 : panel 74 33 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_15 : panel 74 33 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_16 : panel 74 33 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_17 : panel 74 33 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_18 : panel 74 33 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_19 : panel 74 33 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_20 : panel 74 33 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_21 : panel 74 33 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_22 : panel 74 33 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_23 : panel 74 33 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_24 : panel 74 33 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_25 : panel 74 33 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_26 : panel 74 33 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_27 : panel 74 33 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_28 : panel 74 33 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_29 : panel 74 33 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_30 : panel 74 33 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_31 : panel 74 33 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_32 : panel 74 33 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_33_33 : panel 74 33 33 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t37_33 : trial 74 33 := by
  unfold trial
  exact (RunnerPack.Fast.grow r37_33_33 (RunnerPack.Fast.grow r37_33_32 (RunnerPack.Fast.grow r37_33_31 (RunnerPack.Fast.grow r37_33_30 (RunnerPack.Fast.grow r37_33_29 (RunnerPack.Fast.grow r37_33_28 (RunnerPack.Fast.grow r37_33_27 (RunnerPack.Fast.grow r37_33_26 (RunnerPack.Fast.grow r37_33_25 (RunnerPack.Fast.grow r37_33_24 (RunnerPack.Fast.grow r37_33_23 (RunnerPack.Fast.grow r37_33_22 (RunnerPack.Fast.grow r37_33_21 (RunnerPack.Fast.grow r37_33_20 (RunnerPack.Fast.grow r37_33_19 (RunnerPack.Fast.grow r37_33_18 (RunnerPack.Fast.grow r37_33_17 (RunnerPack.Fast.grow r37_33_16 (RunnerPack.Fast.grow r37_33_15 (RunnerPack.Fast.grow r37_33_14 (RunnerPack.Fast.grow r37_33_13 (RunnerPack.Fast.grow r37_33_12 (RunnerPack.Fast.grow r37_33_11 (RunnerPack.Fast.grow r37_33_10 (RunnerPack.Fast.grow r37_33_9 (RunnerPack.Fast.grow r37_33_8 (RunnerPack.Fast.grow r37_33_7 (RunnerPack.Fast.grow r37_33_6 (RunnerPack.Fast.grow r37_33_5 (RunnerPack.Fast.grow r37_33_4 (RunnerPack.Fast.grow r37_33_3 (RunnerPack.Fast.grow r37_33_2 (RunnerPack.Fast.grow r37_33_1 rfl)))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_34 : trial 74 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_1 : panel 74 35 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_2 : panel 74 35 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_3 : panel 74 35 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_4 : panel 74 35 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_5 : panel 74 35 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_6 : panel 74 35 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_7 : panel 74 35 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_8 : panel 74 35 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_9 : panel 74 35 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_10 : panel 74 35 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_11 : panel 74 35 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_12 : panel 74 35 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_13 : panel 74 35 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_14 : panel 74 35 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_15 : panel 74 35 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_16 : panel 74 35 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_17 : panel 74 35 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_18 : panel 74 35 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_19 : panel 74 35 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_20 : panel 74 35 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_21 : panel 74 35 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_22 : panel 74 35 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_23 : panel 74 35 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_24 : panel 74 35 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_25 : panel 74 35 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_26 : panel 74 35 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_27 : panel 74 35 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_28 : panel 74 35 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_29 : panel 74 35 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_30 : panel 74 35 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_31 : panel 74 35 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_32 : panel 74 35 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_33 : panel 74 35 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_34 : panel 74 35 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_35_35 : panel 74 35 35 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t37_35 : trial 74 35 := by
  unfold trial
  exact (RunnerPack.Fast.grow r37_35_35 (RunnerPack.Fast.grow r37_35_34 (RunnerPack.Fast.grow r37_35_33 (RunnerPack.Fast.grow r37_35_32 (RunnerPack.Fast.grow r37_35_31 (RunnerPack.Fast.grow r37_35_30 (RunnerPack.Fast.grow r37_35_29 (RunnerPack.Fast.grow r37_35_28 (RunnerPack.Fast.grow r37_35_27 (RunnerPack.Fast.grow r37_35_26 (RunnerPack.Fast.grow r37_35_25 (RunnerPack.Fast.grow r37_35_24 (RunnerPack.Fast.grow r37_35_23 (RunnerPack.Fast.grow r37_35_22 (RunnerPack.Fast.grow r37_35_21 (RunnerPack.Fast.grow r37_35_20 (RunnerPack.Fast.grow r37_35_19 (RunnerPack.Fast.grow r37_35_18 (RunnerPack.Fast.grow r37_35_17 (RunnerPack.Fast.grow r37_35_16 (RunnerPack.Fast.grow r37_35_15 (RunnerPack.Fast.grow r37_35_14 (RunnerPack.Fast.grow r37_35_13 (RunnerPack.Fast.grow r37_35_12 (RunnerPack.Fast.grow r37_35_11 (RunnerPack.Fast.grow r37_35_10 (RunnerPack.Fast.grow r37_35_9 (RunnerPack.Fast.grow r37_35_8 (RunnerPack.Fast.grow r37_35_7 (RunnerPack.Fast.grow r37_35_6 (RunnerPack.Fast.grow r37_35_5 (RunnerPack.Fast.grow r37_35_4 (RunnerPack.Fast.grow r37_35_3 (RunnerPack.Fast.grow r37_35_2 (RunnerPack.Fast.grow r37_35_1 rfl)))))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t37_36 : trial 74 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_1 : panel 74 37 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_2 : panel 74 37 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_3 : panel 74 37 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_4 : panel 74 37 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_5 : panel 74 37 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_6 : panel 74 37 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_7 : panel 74 37 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_8 : panel 74 37 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_9 : panel 74 37 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_10 : panel 74 37 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_11 : panel 74 37 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_12 : panel 74 37 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_13 : panel 74 37 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_14 : panel 74 37 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_15 : panel 74 37 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_16 : panel 74 37 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_17 : panel 74 37 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_18 : panel 74 37 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_19 : panel 74 37 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_20 : panel 74 37 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_21 : panel 74 37 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_22 : panel 74 37 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_23 : panel 74 37 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_24 : panel 74 37 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_25 : panel 74 37 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_26 : panel 74 37 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_27 : panel 74 37 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_28 : panel 74 37 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_29 : panel 74 37 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_30 : panel 74 37 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_31 : panel 74 37 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_32 : panel 74 37 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_33 : panel 74 37 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_34 : panel 74 37 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_35 : panel 74 37 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_36 : panel 74 37 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r37_37_37 : panel 74 37 37 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t37_37 : trial 74 37 := by
  unfold trial
  exact (RunnerPack.Fast.grow r37_37_37 (RunnerPack.Fast.grow r37_37_36 (RunnerPack.Fast.grow r37_37_35 (RunnerPack.Fast.grow r37_37_34 (RunnerPack.Fast.grow r37_37_33 (RunnerPack.Fast.grow r37_37_32 (RunnerPack.Fast.grow r37_37_31 (RunnerPack.Fast.grow r37_37_30 (RunnerPack.Fast.grow r37_37_29 (RunnerPack.Fast.grow r37_37_28 (RunnerPack.Fast.grow r37_37_27 (RunnerPack.Fast.grow r37_37_26 (RunnerPack.Fast.grow r37_37_25 (RunnerPack.Fast.grow r37_37_24 (RunnerPack.Fast.grow r37_37_23 (RunnerPack.Fast.grow r37_37_22 (RunnerPack.Fast.grow r37_37_21 (RunnerPack.Fast.grow r37_37_20 (RunnerPack.Fast.grow r37_37_19 (RunnerPack.Fast.grow r37_37_18 (RunnerPack.Fast.grow r37_37_17 (RunnerPack.Fast.grow r37_37_16 (RunnerPack.Fast.grow r37_37_15 (RunnerPack.Fast.grow r37_37_14 (RunnerPack.Fast.grow r37_37_13 (RunnerPack.Fast.grow r37_37_12 (RunnerPack.Fast.grow r37_37_11 (RunnerPack.Fast.grow r37_37_10 (RunnerPack.Fast.grow r37_37_9 (RunnerPack.Fast.grow r37_37_8 (RunnerPack.Fast.grow r37_37_7 (RunnerPack.Fast.grow r37_37_6 (RunnerPack.Fast.grow r37_37_5 (RunnerPack.Fast.grow r37_37_4 (RunnerPack.Fast.grow r37_37_3 (RunnerPack.Fast.grow r37_37_2 (RunnerPack.Fast.grow r37_37_1 rfl)))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pass37 : allPos 37 (trial 74) := by
  exact (RunnerPack.Fast.grow t37_37 (RunnerPack.Fast.grow t37_36 (RunnerPack.Fast.grow t37_35 (RunnerPack.Fast.grow t37_34 (RunnerPack.Fast.grow t37_33 (RunnerPack.Fast.grow t37_32 (RunnerPack.Fast.grow t37_31 (RunnerPack.Fast.grow t37_30 (RunnerPack.Fast.grow t37_29 (RunnerPack.Fast.grow t37_28 (RunnerPack.Fast.grow t37_27 (RunnerPack.Fast.grow t37_26 (RunnerPack.Fast.grow t37_25 (RunnerPack.Fast.grow t37_24 (RunnerPack.Fast.grow t37_23 (RunnerPack.Fast.grow t37_22 (RunnerPack.Fast.grow t37_21 (RunnerPack.Fast.grow t37_20 (RunnerPack.Fast.grow t37_19 (RunnerPack.Fast.grow t37_18 (RunnerPack.Fast.grow t37_17 (RunnerPack.Fast.grow t37_16 (RunnerPack.Fast.grow t37_15 (RunnerPack.Fast.grow t37_14 (RunnerPack.Fast.grow t37_13 (RunnerPack.Fast.grow t37_12 (RunnerPack.Fast.grow t37_11 (RunnerPack.Fast.grow t37_10 (RunnerPack.Fast.grow t37_9 (RunnerPack.Fast.grow t37_8 (RunnerPack.Fast.grow t37_7 (RunnerPack.Fast.grow t37_6 (RunnerPack.Fast.grow t37_5 (RunnerPack.Fast.grow t37_4 (RunnerPack.Fast.grow t37_3 (RunnerPack.Fast.grow t37_2 (RunnerPack.Fast.grow t37_1 rfl)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_1 : trial 82 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_2 : trial 82 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_3 : trial 82 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_4 : trial 82 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_5 : trial 82 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_6 : trial 82 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_7 : trial 82 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_8 : trial 82 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_9 : trial 82 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_10 : trial 82 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_11 : trial 82 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_12 : trial 82 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_13 : trial 82 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_14 : trial 82 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_15 : trial 82 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_16 : trial 82 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_17 : trial 82 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_18 : trial 82 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_19 : trial 82 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_20 : trial 82 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_21 : trial 82 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_22 : trial 82 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_23 : trial 82 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_24 : trial 82 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_25 : trial 82 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_26 : trial 82 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_27 : trial 82 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_28 : trial 82 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_1 : panel 82 29 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_2 : panel 82 29 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_3 : panel 82 29 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_4 : panel 82 29 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_5 : panel 82 29 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_6 : panel 82 29 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_7 : panel 82 29 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_8 : panel 82 29 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_9 : panel 82 29 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_10 : panel 82 29 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_11 : panel 82 29 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_12 : panel 82 29 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_13 : panel 82 29 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_14 : panel 82 29 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_15 : panel 82 29 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_16 : panel 82 29 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_17 : panel 82 29 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_18 : panel 82 29 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_19 : panel 82 29 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_20 : panel 82 29 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_21 : panel 82 29 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_22 : panel 82 29 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_23 : panel 82 29 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_24 : panel 82 29 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_25 : panel 82 29 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_26 : panel 82 29 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_27 : panel 82 29 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_28 : panel 82 29 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_29_29 : panel 82 29 29 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t41_29 : trial 82 29 := by
  unfold trial
  exact (RunnerPack.Fast.grow r41_29_29 (RunnerPack.Fast.grow r41_29_28 (RunnerPack.Fast.grow r41_29_27 (RunnerPack.Fast.grow r41_29_26 (RunnerPack.Fast.grow r41_29_25 (RunnerPack.Fast.grow r41_29_24 (RunnerPack.Fast.grow r41_29_23 (RunnerPack.Fast.grow r41_29_22 (RunnerPack.Fast.grow r41_29_21 (RunnerPack.Fast.grow r41_29_20 (RunnerPack.Fast.grow r41_29_19 (RunnerPack.Fast.grow r41_29_18 (RunnerPack.Fast.grow r41_29_17 (RunnerPack.Fast.grow r41_29_16 (RunnerPack.Fast.grow r41_29_15 (RunnerPack.Fast.grow r41_29_14 (RunnerPack.Fast.grow r41_29_13 (RunnerPack.Fast.grow r41_29_12 (RunnerPack.Fast.grow r41_29_11 (RunnerPack.Fast.grow r41_29_10 (RunnerPack.Fast.grow r41_29_9 (RunnerPack.Fast.grow r41_29_8 (RunnerPack.Fast.grow r41_29_7 (RunnerPack.Fast.grow r41_29_6 (RunnerPack.Fast.grow r41_29_5 (RunnerPack.Fast.grow r41_29_4 (RunnerPack.Fast.grow r41_29_3 (RunnerPack.Fast.grow r41_29_2 (RunnerPack.Fast.grow r41_29_1 rfl)))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_30 : trial 82 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_31 : trial 82 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_32 : trial 82 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_1 : panel 82 33 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_2 : panel 82 33 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_3 : panel 82 33 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_4 : panel 82 33 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_5 : panel 82 33 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_6 : panel 82 33 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_7 : panel 82 33 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_8 : panel 82 33 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_9 : panel 82 33 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_10 : panel 82 33 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_11 : panel 82 33 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_12 : panel 82 33 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_13 : panel 82 33 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_14 : panel 82 33 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_15 : panel 82 33 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_16 : panel 82 33 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_17 : panel 82 33 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_18 : panel 82 33 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_19 : panel 82 33 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_20 : panel 82 33 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_21 : panel 82 33 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_22 : panel 82 33 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_23 : panel 82 33 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_24 : panel 82 33 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_25 : panel 82 33 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_26 : panel 82 33 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_27 : panel 82 33 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_28 : panel 82 33 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_29 : panel 82 33 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_30 : panel 82 33 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_31 : panel 82 33 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_32 : panel 82 33 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_33_33 : panel 82 33 33 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t41_33 : trial 82 33 := by
  unfold trial
  exact (RunnerPack.Fast.grow r41_33_33 (RunnerPack.Fast.grow r41_33_32 (RunnerPack.Fast.grow r41_33_31 (RunnerPack.Fast.grow r41_33_30 (RunnerPack.Fast.grow r41_33_29 (RunnerPack.Fast.grow r41_33_28 (RunnerPack.Fast.grow r41_33_27 (RunnerPack.Fast.grow r41_33_26 (RunnerPack.Fast.grow r41_33_25 (RunnerPack.Fast.grow r41_33_24 (RunnerPack.Fast.grow r41_33_23 (RunnerPack.Fast.grow r41_33_22 (RunnerPack.Fast.grow r41_33_21 (RunnerPack.Fast.grow r41_33_20 (RunnerPack.Fast.grow r41_33_19 (RunnerPack.Fast.grow r41_33_18 (RunnerPack.Fast.grow r41_33_17 (RunnerPack.Fast.grow r41_33_16 (RunnerPack.Fast.grow r41_33_15 (RunnerPack.Fast.grow r41_33_14 (RunnerPack.Fast.grow r41_33_13 (RunnerPack.Fast.grow r41_33_12 (RunnerPack.Fast.grow r41_33_11 (RunnerPack.Fast.grow r41_33_10 (RunnerPack.Fast.grow r41_33_9 (RunnerPack.Fast.grow r41_33_8 (RunnerPack.Fast.grow r41_33_7 (RunnerPack.Fast.grow r41_33_6 (RunnerPack.Fast.grow r41_33_5 (RunnerPack.Fast.grow r41_33_4 (RunnerPack.Fast.grow r41_33_3 (RunnerPack.Fast.grow r41_33_2 (RunnerPack.Fast.grow r41_33_1 rfl)))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_34 : trial 82 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_35 : trial 82 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_36 : trial 82 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_1 : panel 82 37 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_2 : panel 82 37 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_3 : panel 82 37 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_4 : panel 82 37 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_5 : panel 82 37 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_6 : panel 82 37 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_7 : panel 82 37 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_8 : panel 82 37 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_9 : panel 82 37 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_10 : panel 82 37 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_11 : panel 82 37 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_12 : panel 82 37 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_13 : panel 82 37 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_14 : panel 82 37 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_15 : panel 82 37 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_16 : panel 82 37 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_17 : panel 82 37 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_18 : panel 82 37 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_19 : panel 82 37 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_20 : panel 82 37 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_21 : panel 82 37 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_22 : panel 82 37 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_23 : panel 82 37 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_24 : panel 82 37 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_25 : panel 82 37 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_26 : panel 82 37 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_27 : panel 82 37 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_28 : panel 82 37 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_29 : panel 82 37 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_30 : panel 82 37 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_31 : panel 82 37 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_32 : panel 82 37 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_33 : panel 82 37 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_34 : panel 82 37 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_35 : panel 82 37 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_36 : panel 82 37 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_37_37 : panel 82 37 37 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t41_37 : trial 82 37 := by
  unfold trial
  exact (RunnerPack.Fast.grow r41_37_37 (RunnerPack.Fast.grow r41_37_36 (RunnerPack.Fast.grow r41_37_35 (RunnerPack.Fast.grow r41_37_34 (RunnerPack.Fast.grow r41_37_33 (RunnerPack.Fast.grow r41_37_32 (RunnerPack.Fast.grow r41_37_31 (RunnerPack.Fast.grow r41_37_30 (RunnerPack.Fast.grow r41_37_29 (RunnerPack.Fast.grow r41_37_28 (RunnerPack.Fast.grow r41_37_27 (RunnerPack.Fast.grow r41_37_26 (RunnerPack.Fast.grow r41_37_25 (RunnerPack.Fast.grow r41_37_24 (RunnerPack.Fast.grow r41_37_23 (RunnerPack.Fast.grow r41_37_22 (RunnerPack.Fast.grow r41_37_21 (RunnerPack.Fast.grow r41_37_20 (RunnerPack.Fast.grow r41_37_19 (RunnerPack.Fast.grow r41_37_18 (RunnerPack.Fast.grow r41_37_17 (RunnerPack.Fast.grow r41_37_16 (RunnerPack.Fast.grow r41_37_15 (RunnerPack.Fast.grow r41_37_14 (RunnerPack.Fast.grow r41_37_13 (RunnerPack.Fast.grow r41_37_12 (RunnerPack.Fast.grow r41_37_11 (RunnerPack.Fast.grow r41_37_10 (RunnerPack.Fast.grow r41_37_9 (RunnerPack.Fast.grow r41_37_8 (RunnerPack.Fast.grow r41_37_7 (RunnerPack.Fast.grow r41_37_6 (RunnerPack.Fast.grow r41_37_5 (RunnerPack.Fast.grow r41_37_4 (RunnerPack.Fast.grow r41_37_3 (RunnerPack.Fast.grow r41_37_2 (RunnerPack.Fast.grow r41_37_1 rfl)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_38 : trial 82 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_39 : trial 82 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t41_40 : trial 82 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_1 : panel 82 41 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_2 : panel 82 41 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_3 : panel 82 41 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_4 : panel 82 41 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_5 : panel 82 41 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_6 : panel 82 41 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_7 : panel 82 41 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_8 : panel 82 41 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_9 : panel 82 41 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_10 : panel 82 41 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_11 : panel 82 41 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_12 : panel 82 41 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_13 : panel 82 41 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_14 : panel 82 41 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_15 : panel 82 41 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_16 : panel 82 41 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_17 : panel 82 41 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_18 : panel 82 41 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_19 : panel 82 41 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_20 : panel 82 41 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_21 : panel 82 41 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_22 : panel 82 41 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_23 : panel 82 41 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_24 : panel 82 41 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_25 : panel 82 41 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_26 : panel 82 41 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_27 : panel 82 41 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_28 : panel 82 41 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_29 : panel 82 41 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_30 : panel 82 41 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_31 : panel 82 41 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_32 : panel 82 41 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_33 : panel 82 41 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_34 : panel 82 41 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_35 : panel 82 41 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_36 : panel 82 41 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_37 : panel 82 41 37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_38 : panel 82 41 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_39 : panel 82 41 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_40 : panel 82 41 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r41_41_41 : panel 82 41 41 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t41_41 : trial 82 41 := by
  unfold trial
  exact (RunnerPack.Fast.grow r41_41_41 (RunnerPack.Fast.grow r41_41_40 (RunnerPack.Fast.grow r41_41_39 (RunnerPack.Fast.grow r41_41_38 (RunnerPack.Fast.grow r41_41_37 (RunnerPack.Fast.grow r41_41_36 (RunnerPack.Fast.grow r41_41_35 (RunnerPack.Fast.grow r41_41_34 (RunnerPack.Fast.grow r41_41_33 (RunnerPack.Fast.grow r41_41_32 (RunnerPack.Fast.grow r41_41_31 (RunnerPack.Fast.grow r41_41_30 (RunnerPack.Fast.grow r41_41_29 (RunnerPack.Fast.grow r41_41_28 (RunnerPack.Fast.grow r41_41_27 (RunnerPack.Fast.grow r41_41_26 (RunnerPack.Fast.grow r41_41_25 (RunnerPack.Fast.grow r41_41_24 (RunnerPack.Fast.grow r41_41_23 (RunnerPack.Fast.grow r41_41_22 (RunnerPack.Fast.grow r41_41_21 (RunnerPack.Fast.grow r41_41_20 (RunnerPack.Fast.grow r41_41_19 (RunnerPack.Fast.grow r41_41_18 (RunnerPack.Fast.grow r41_41_17 (RunnerPack.Fast.grow r41_41_16 (RunnerPack.Fast.grow r41_41_15 (RunnerPack.Fast.grow r41_41_14 (RunnerPack.Fast.grow r41_41_13 (RunnerPack.Fast.grow r41_41_12 (RunnerPack.Fast.grow r41_41_11 (RunnerPack.Fast.grow r41_41_10 (RunnerPack.Fast.grow r41_41_9 (RunnerPack.Fast.grow r41_41_8 (RunnerPack.Fast.grow r41_41_7 (RunnerPack.Fast.grow r41_41_6 (RunnerPack.Fast.grow r41_41_5 (RunnerPack.Fast.grow r41_41_4 (RunnerPack.Fast.grow r41_41_3 (RunnerPack.Fast.grow r41_41_2 (RunnerPack.Fast.grow r41_41_1 rfl)))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pass41 : allPos 41 (trial 82) := by
  exact (RunnerPack.Fast.grow t41_41 (RunnerPack.Fast.grow t41_40 (RunnerPack.Fast.grow t41_39 (RunnerPack.Fast.grow t41_38 (RunnerPack.Fast.grow t41_37 (RunnerPack.Fast.grow t41_36 (RunnerPack.Fast.grow t41_35 (RunnerPack.Fast.grow t41_34 (RunnerPack.Fast.grow t41_33 (RunnerPack.Fast.grow t41_32 (RunnerPack.Fast.grow t41_31 (RunnerPack.Fast.grow t41_30 (RunnerPack.Fast.grow t41_29 (RunnerPack.Fast.grow t41_28 (RunnerPack.Fast.grow t41_27 (RunnerPack.Fast.grow t41_26 (RunnerPack.Fast.grow t41_25 (RunnerPack.Fast.grow t41_24 (RunnerPack.Fast.grow t41_23 (RunnerPack.Fast.grow t41_22 (RunnerPack.Fast.grow t41_21 (RunnerPack.Fast.grow t41_20 (RunnerPack.Fast.grow t41_19 (RunnerPack.Fast.grow t41_18 (RunnerPack.Fast.grow t41_17 (RunnerPack.Fast.grow t41_16 (RunnerPack.Fast.grow t41_15 (RunnerPack.Fast.grow t41_14 (RunnerPack.Fast.grow t41_13 (RunnerPack.Fast.grow t41_12 (RunnerPack.Fast.grow t41_11 (RunnerPack.Fast.grow t41_10 (RunnerPack.Fast.grow t41_9 (RunnerPack.Fast.grow t41_8 (RunnerPack.Fast.grow t41_7 (RunnerPack.Fast.grow t41_6 (RunnerPack.Fast.grow t41_5 (RunnerPack.Fast.grow t41_4 (RunnerPack.Fast.grow t41_3 (RunnerPack.Fast.grow t41_2 (RunnerPack.Fast.grow t41_1 rfl)))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_1 : trial 86 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_2 : trial 86 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_3 : trial 86 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_4 : trial 86 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_5 : trial 86 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_6 : trial 86 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_7 : trial 86 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_8 : trial 86 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_9 : trial 86 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_10 : trial 86 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_11 : trial 86 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_12 : trial 86 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_13 : trial 86 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_14 : trial 86 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_15 : trial 86 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_16 : trial 86 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_17 : trial 86 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_18 : trial 86 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_19 : trial 86 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_20 : trial 86 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_21 : trial 86 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_22 : trial 86 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_23 : trial 86 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_24 : trial 86 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_25 : trial 86 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_26 : trial 86 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_27 : trial 86 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_28 : trial 86 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_29 : trial 86 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_1 : panel 86 30 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_2 : panel 86 30 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_3 : panel 86 30 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_4 : panel 86 30 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_5 : panel 86 30 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_6 : panel 86 30 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_7 : panel 86 30 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_8 : panel 86 30 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_9 : panel 86 30 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_10 : panel 86 30 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_11 : panel 86 30 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_12 : panel 86 30 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_13 : panel 86 30 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_14 : panel 86 30 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_15 : panel 86 30 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_16 : panel 86 30 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_17 : panel 86 30 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_18 : panel 86 30 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_19 : panel 86 30 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_20 : panel 86 30 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_21 : panel 86 30 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_22 : panel 86 30 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_23 : panel 86 30 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_24 : panel 86 30 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_25 : panel 86 30 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_26 : panel 86 30 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_27 : panel 86 30 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_28 : panel 86 30 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_29 : panel 86 30 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_30_30 : panel 86 30 30 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t43_30 : trial 86 30 := by
  unfold trial
  exact (RunnerPack.Fast.grow r43_30_30 (RunnerPack.Fast.grow r43_30_29 (RunnerPack.Fast.grow r43_30_28 (RunnerPack.Fast.grow r43_30_27 (RunnerPack.Fast.grow r43_30_26 (RunnerPack.Fast.grow r43_30_25 (RunnerPack.Fast.grow r43_30_24 (RunnerPack.Fast.grow r43_30_23 (RunnerPack.Fast.grow r43_30_22 (RunnerPack.Fast.grow r43_30_21 (RunnerPack.Fast.grow r43_30_20 (RunnerPack.Fast.grow r43_30_19 (RunnerPack.Fast.grow r43_30_18 (RunnerPack.Fast.grow r43_30_17 (RunnerPack.Fast.grow r43_30_16 (RunnerPack.Fast.grow r43_30_15 (RunnerPack.Fast.grow r43_30_14 (RunnerPack.Fast.grow r43_30_13 (RunnerPack.Fast.grow r43_30_12 (RunnerPack.Fast.grow r43_30_11 (RunnerPack.Fast.grow r43_30_10 (RunnerPack.Fast.grow r43_30_9 (RunnerPack.Fast.grow r43_30_8 (RunnerPack.Fast.grow r43_30_7 (RunnerPack.Fast.grow r43_30_6 (RunnerPack.Fast.grow r43_30_5 (RunnerPack.Fast.grow r43_30_4 (RunnerPack.Fast.grow r43_30_3 (RunnerPack.Fast.grow r43_30_2 (RunnerPack.Fast.grow r43_30_1 rfl))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_31 : trial 86 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_32 : trial 86 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_33 : trial 86 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_34 : trial 86 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_1 : panel 86 35 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_2 : panel 86 35 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_3 : panel 86 35 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_4 : panel 86 35 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_5 : panel 86 35 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_6 : panel 86 35 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_7 : panel 86 35 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_8 : panel 86 35 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_9 : panel 86 35 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_10 : panel 86 35 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_11 : panel 86 35 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_12 : panel 86 35 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_13 : panel 86 35 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_14 : panel 86 35 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_15 : panel 86 35 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_16 : panel 86 35 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_17 : panel 86 35 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_18 : panel 86 35 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_19 : panel 86 35 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_20 : panel 86 35 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_21 : panel 86 35 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_22 : panel 86 35 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_23 : panel 86 35 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_24 : panel 86 35 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_25 : panel 86 35 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_26 : panel 86 35 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_27 : panel 86 35 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_28 : panel 86 35 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_29 : panel 86 35 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_30 : panel 86 35 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_31 : panel 86 35 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_32 : panel 86 35 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_33 : panel 86 35 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_34 : panel 86 35 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_35_35 : panel 86 35 35 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t43_35 : trial 86 35 := by
  unfold trial
  exact (RunnerPack.Fast.grow r43_35_35 (RunnerPack.Fast.grow r43_35_34 (RunnerPack.Fast.grow r43_35_33 (RunnerPack.Fast.grow r43_35_32 (RunnerPack.Fast.grow r43_35_31 (RunnerPack.Fast.grow r43_35_30 (RunnerPack.Fast.grow r43_35_29 (RunnerPack.Fast.grow r43_35_28 (RunnerPack.Fast.grow r43_35_27 (RunnerPack.Fast.grow r43_35_26 (RunnerPack.Fast.grow r43_35_25 (RunnerPack.Fast.grow r43_35_24 (RunnerPack.Fast.grow r43_35_23 (RunnerPack.Fast.grow r43_35_22 (RunnerPack.Fast.grow r43_35_21 (RunnerPack.Fast.grow r43_35_20 (RunnerPack.Fast.grow r43_35_19 (RunnerPack.Fast.grow r43_35_18 (RunnerPack.Fast.grow r43_35_17 (RunnerPack.Fast.grow r43_35_16 (RunnerPack.Fast.grow r43_35_15 (RunnerPack.Fast.grow r43_35_14 (RunnerPack.Fast.grow r43_35_13 (RunnerPack.Fast.grow r43_35_12 (RunnerPack.Fast.grow r43_35_11 (RunnerPack.Fast.grow r43_35_10 (RunnerPack.Fast.grow r43_35_9 (RunnerPack.Fast.grow r43_35_8 (RunnerPack.Fast.grow r43_35_7 (RunnerPack.Fast.grow r43_35_6 (RunnerPack.Fast.grow r43_35_5 (RunnerPack.Fast.grow r43_35_4 (RunnerPack.Fast.grow r43_35_3 (RunnerPack.Fast.grow r43_35_2 (RunnerPack.Fast.grow r43_35_1 rfl)))))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_36 : trial 86 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_37 : trial 86 37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_38 : trial 86 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_39 : trial 86 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_40 : trial 86 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_1 : panel 86 41 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_2 : panel 86 41 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_3 : panel 86 41 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_4 : panel 86 41 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_5 : panel 86 41 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_6 : panel 86 41 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_7 : panel 86 41 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_8 : panel 86 41 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_9 : panel 86 41 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_10 : panel 86 41 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_11 : panel 86 41 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_12 : panel 86 41 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_13 : panel 86 41 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_14 : panel 86 41 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_15 : panel 86 41 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_16 : panel 86 41 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_17 : panel 86 41 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_18 : panel 86 41 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_19 : panel 86 41 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_20 : panel 86 41 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_21 : panel 86 41 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_22 : panel 86 41 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_23 : panel 86 41 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_24 : panel 86 41 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_25 : panel 86 41 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_26 : panel 86 41 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_27 : panel 86 41 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_28 : panel 86 41 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_29 : panel 86 41 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_30 : panel 86 41 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_31 : panel 86 41 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_32 : panel 86 41 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_33 : panel 86 41 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_34 : panel 86 41 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_35 : panel 86 41 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_36 : panel 86 41 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_37 : panel 86 41 37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_38 : panel 86 41 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_39 : panel 86 41 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_40 : panel 86 41 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_41_41 : panel 86 41 41 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t43_41 : trial 86 41 := by
  unfold trial
  exact (RunnerPack.Fast.grow r43_41_41 (RunnerPack.Fast.grow r43_41_40 (RunnerPack.Fast.grow r43_41_39 (RunnerPack.Fast.grow r43_41_38 (RunnerPack.Fast.grow r43_41_37 (RunnerPack.Fast.grow r43_41_36 (RunnerPack.Fast.grow r43_41_35 (RunnerPack.Fast.grow r43_41_34 (RunnerPack.Fast.grow r43_41_33 (RunnerPack.Fast.grow r43_41_32 (RunnerPack.Fast.grow r43_41_31 (RunnerPack.Fast.grow r43_41_30 (RunnerPack.Fast.grow r43_41_29 (RunnerPack.Fast.grow r43_41_28 (RunnerPack.Fast.grow r43_41_27 (RunnerPack.Fast.grow r43_41_26 (RunnerPack.Fast.grow r43_41_25 (RunnerPack.Fast.grow r43_41_24 (RunnerPack.Fast.grow r43_41_23 (RunnerPack.Fast.grow r43_41_22 (RunnerPack.Fast.grow r43_41_21 (RunnerPack.Fast.grow r43_41_20 (RunnerPack.Fast.grow r43_41_19 (RunnerPack.Fast.grow r43_41_18 (RunnerPack.Fast.grow r43_41_17 (RunnerPack.Fast.grow r43_41_16 (RunnerPack.Fast.grow r43_41_15 (RunnerPack.Fast.grow r43_41_14 (RunnerPack.Fast.grow r43_41_13 (RunnerPack.Fast.grow r43_41_12 (RunnerPack.Fast.grow r43_41_11 (RunnerPack.Fast.grow r43_41_10 (RunnerPack.Fast.grow r43_41_9 (RunnerPack.Fast.grow r43_41_8 (RunnerPack.Fast.grow r43_41_7 (RunnerPack.Fast.grow r43_41_6 (RunnerPack.Fast.grow r43_41_5 (RunnerPack.Fast.grow r43_41_4 (RunnerPack.Fast.grow r43_41_3 (RunnerPack.Fast.grow r43_41_2 (RunnerPack.Fast.grow r43_41_1 rfl)))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t43_42 : trial 86 42 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_1 : panel 86 43 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_2 : panel 86 43 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_3 : panel 86 43 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_4 : panel 86 43 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_5 : panel 86 43 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_6 : panel 86 43 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_7 : panel 86 43 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_8 : panel 86 43 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_9 : panel 86 43 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_10 : panel 86 43 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_11 : panel 86 43 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_12 : panel 86 43 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_13 : panel 86 43 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_14 : panel 86 43 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_15 : panel 86 43 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_16 : panel 86 43 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_17 : panel 86 43 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_18 : panel 86 43 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_19 : panel 86 43 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_20 : panel 86 43 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_21 : panel 86 43 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_22 : panel 86 43 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_23 : panel 86 43 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_24 : panel 86 43 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_25 : panel 86 43 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_26 : panel 86 43 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_27 : panel 86 43 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_28 : panel 86 43 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_29 : panel 86 43 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_30 : panel 86 43 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_31 : panel 86 43 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_32 : panel 86 43 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_33 : panel 86 43 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_34 : panel 86 43 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_35 : panel 86 43 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_36 : panel 86 43 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_37 : panel 86 43 37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_38 : panel 86 43 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_39 : panel 86 43 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_40 : panel 86 43 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_41 : panel 86 43 41 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_42 : panel 86 43 42 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r43_43_43 : panel 86 43 43 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t43_43 : trial 86 43 := by
  unfold trial
  exact (RunnerPack.Fast.grow r43_43_43 (RunnerPack.Fast.grow r43_43_42 (RunnerPack.Fast.grow r43_43_41 (RunnerPack.Fast.grow r43_43_40 (RunnerPack.Fast.grow r43_43_39 (RunnerPack.Fast.grow r43_43_38 (RunnerPack.Fast.grow r43_43_37 (RunnerPack.Fast.grow r43_43_36 (RunnerPack.Fast.grow r43_43_35 (RunnerPack.Fast.grow r43_43_34 (RunnerPack.Fast.grow r43_43_33 (RunnerPack.Fast.grow r43_43_32 (RunnerPack.Fast.grow r43_43_31 (RunnerPack.Fast.grow r43_43_30 (RunnerPack.Fast.grow r43_43_29 (RunnerPack.Fast.grow r43_43_28 (RunnerPack.Fast.grow r43_43_27 (RunnerPack.Fast.grow r43_43_26 (RunnerPack.Fast.grow r43_43_25 (RunnerPack.Fast.grow r43_43_24 (RunnerPack.Fast.grow r43_43_23 (RunnerPack.Fast.grow r43_43_22 (RunnerPack.Fast.grow r43_43_21 (RunnerPack.Fast.grow r43_43_20 (RunnerPack.Fast.grow r43_43_19 (RunnerPack.Fast.grow r43_43_18 (RunnerPack.Fast.grow r43_43_17 (RunnerPack.Fast.grow r43_43_16 (RunnerPack.Fast.grow r43_43_15 (RunnerPack.Fast.grow r43_43_14 (RunnerPack.Fast.grow r43_43_13 (RunnerPack.Fast.grow r43_43_12 (RunnerPack.Fast.grow r43_43_11 (RunnerPack.Fast.grow r43_43_10 (RunnerPack.Fast.grow r43_43_9 (RunnerPack.Fast.grow r43_43_8 (RunnerPack.Fast.grow r43_43_7 (RunnerPack.Fast.grow r43_43_6 (RunnerPack.Fast.grow r43_43_5 (RunnerPack.Fast.grow r43_43_4 (RunnerPack.Fast.grow r43_43_3 (RunnerPack.Fast.grow r43_43_2 (RunnerPack.Fast.grow r43_43_1 rfl)))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pass43 : allPos 43 (trial 86) := by
  exact (RunnerPack.Fast.grow t43_43 (RunnerPack.Fast.grow t43_42 (RunnerPack.Fast.grow t43_41 (RunnerPack.Fast.grow t43_40 (RunnerPack.Fast.grow t43_39 (RunnerPack.Fast.grow t43_38 (RunnerPack.Fast.grow t43_37 (RunnerPack.Fast.grow t43_36 (RunnerPack.Fast.grow t43_35 (RunnerPack.Fast.grow t43_34 (RunnerPack.Fast.grow t43_33 (RunnerPack.Fast.grow t43_32 (RunnerPack.Fast.grow t43_31 (RunnerPack.Fast.grow t43_30 (RunnerPack.Fast.grow t43_29 (RunnerPack.Fast.grow t43_28 (RunnerPack.Fast.grow t43_27 (RunnerPack.Fast.grow t43_26 (RunnerPack.Fast.grow t43_25 (RunnerPack.Fast.grow t43_24 (RunnerPack.Fast.grow t43_23 (RunnerPack.Fast.grow t43_22 (RunnerPack.Fast.grow t43_21 (RunnerPack.Fast.grow t43_20 (RunnerPack.Fast.grow t43_19 (RunnerPack.Fast.grow t43_18 (RunnerPack.Fast.grow t43_17 (RunnerPack.Fast.grow t43_16 (RunnerPack.Fast.grow t43_15 (RunnerPack.Fast.grow t43_14 (RunnerPack.Fast.grow t43_13 (RunnerPack.Fast.grow t43_12 (RunnerPack.Fast.grow t43_11 (RunnerPack.Fast.grow t43_10 (RunnerPack.Fast.grow t43_9 (RunnerPack.Fast.grow t43_8 (RunnerPack.Fast.grow t43_7 (RunnerPack.Fast.grow t43_6 (RunnerPack.Fast.grow t43_5 (RunnerPack.Fast.grow t43_4 (RunnerPack.Fast.grow t43_3 (RunnerPack.Fast.grow t43_2 (RunnerPack.Fast.grow t43_1 rfl)))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_1 : trial 94 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_2 : trial 94 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_3 : trial 94 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_4 : trial 94 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_5 : trial 94 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_6 : trial 94 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_7 : trial 94 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_8 : trial 94 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_9 : trial 94 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_10 : trial 94 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_11 : trial 94 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_12 : trial 94 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_13 : trial 94 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_14 : trial 94 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_15 : trial 94 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_16 : trial 94 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_17 : trial 94 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_18 : trial 94 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_19 : trial 94 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_20 : trial 94 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_21 : trial 94 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_22 : trial 94 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_23 : trial 94 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_24 : trial 94 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_25 : trial 94 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_26 : trial 94 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_27 : trial 94 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_28 : trial 94 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_29 : trial 94 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_30 : trial 94 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_31 : trial 94 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_32 : trial 94 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_1 : panel 94 33 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_2 : panel 94 33 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_3 : panel 94 33 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_4 : panel 94 33 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_5 : panel 94 33 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_6 : panel 94 33 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_7 : panel 94 33 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_8 : panel 94 33 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_9 : panel 94 33 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_10 : panel 94 33 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_11 : panel 94 33 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_12 : panel 94 33 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_13 : panel 94 33 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_14 : panel 94 33 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_15 : panel 94 33 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_16 : panel 94 33 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_17 : panel 94 33 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_18 : panel 94 33 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_19 : panel 94 33 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_20 : panel 94 33 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_21 : panel 94 33 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_22 : panel 94 33 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_23 : panel 94 33 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_24 : panel 94 33 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_25 : panel 94 33 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_26 : panel 94 33 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_27 : panel 94 33 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_28 : panel 94 33 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_29 : panel 94 33 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_30 : panel 94 33 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_31 : panel 94 33 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_32 : panel 94 33 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_33_33 : panel 94 33 33 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t47_33 : trial 94 33 := by
  unfold trial
  exact (RunnerPack.Fast.grow r47_33_33 (RunnerPack.Fast.grow r47_33_32 (RunnerPack.Fast.grow r47_33_31 (RunnerPack.Fast.grow r47_33_30 (RunnerPack.Fast.grow r47_33_29 (RunnerPack.Fast.grow r47_33_28 (RunnerPack.Fast.grow r47_33_27 (RunnerPack.Fast.grow r47_33_26 (RunnerPack.Fast.grow r47_33_25 (RunnerPack.Fast.grow r47_33_24 (RunnerPack.Fast.grow r47_33_23 (RunnerPack.Fast.grow r47_33_22 (RunnerPack.Fast.grow r47_33_21 (RunnerPack.Fast.grow r47_33_20 (RunnerPack.Fast.grow r47_33_19 (RunnerPack.Fast.grow r47_33_18 (RunnerPack.Fast.grow r47_33_17 (RunnerPack.Fast.grow r47_33_16 (RunnerPack.Fast.grow r47_33_15 (RunnerPack.Fast.grow r47_33_14 (RunnerPack.Fast.grow r47_33_13 (RunnerPack.Fast.grow r47_33_12 (RunnerPack.Fast.grow r47_33_11 (RunnerPack.Fast.grow r47_33_10 (RunnerPack.Fast.grow r47_33_9 (RunnerPack.Fast.grow r47_33_8 (RunnerPack.Fast.grow r47_33_7 (RunnerPack.Fast.grow r47_33_6 (RunnerPack.Fast.grow r47_33_5 (RunnerPack.Fast.grow r47_33_4 (RunnerPack.Fast.grow r47_33_3 (RunnerPack.Fast.grow r47_33_2 (RunnerPack.Fast.grow r47_33_1 rfl)))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_34 : trial 94 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_35 : trial 94 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_36 : trial 94 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_37 : trial 94 37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_38 : trial 94 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_39 : trial 94 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_40 : trial 94 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_41 : trial 94 41 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_42 : trial 94 42 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_43 : trial 94 43 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_44 : trial 94 44 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_45 : trial 94 45 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t47_46 : trial 94 46 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_1 : panel 94 47 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_2 : panel 94 47 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_3 : panel 94 47 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_4 : panel 94 47 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_5 : panel 94 47 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_6 : panel 94 47 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_7 : panel 94 47 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_8 : panel 94 47 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_9 : panel 94 47 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_10 : panel 94 47 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_11 : panel 94 47 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_12 : panel 94 47 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_13 : panel 94 47 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_14 : panel 94 47 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_15 : panel 94 47 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_16 : panel 94 47 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_17 : panel 94 47 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_18 : panel 94 47 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_19 : panel 94 47 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_20 : panel 94 47 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_21 : panel 94 47 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_22 : panel 94 47 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_23 : panel 94 47 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_24 : panel 94 47 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_25 : panel 94 47 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_26 : panel 94 47 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_27 : panel 94 47 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_28 : panel 94 47 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_29 : panel 94 47 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_30 : panel 94 47 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_31 : panel 94 47 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_32 : panel 94 47 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_33 : panel 94 47 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_34 : panel 94 47 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_35 : panel 94 47 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_36 : panel 94 47 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_37 : panel 94 47 37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_38 : panel 94 47 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_39 : panel 94 47 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_40 : panel 94 47 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_41 : panel 94 47 41 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_42 : panel 94 47 42 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_43 : panel 94 47 43 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_44 : panel 94 47 44 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_45 : panel 94 47 45 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_46 : panel 94 47 46 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r47_47_47 : panel 94 47 47 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t47_47 : trial 94 47 := by
  unfold trial
  exact (RunnerPack.Fast.grow r47_47_47 (RunnerPack.Fast.grow r47_47_46 (RunnerPack.Fast.grow r47_47_45 (RunnerPack.Fast.grow r47_47_44 (RunnerPack.Fast.grow r47_47_43 (RunnerPack.Fast.grow r47_47_42 (RunnerPack.Fast.grow r47_47_41 (RunnerPack.Fast.grow r47_47_40 (RunnerPack.Fast.grow r47_47_39 (RunnerPack.Fast.grow r47_47_38 (RunnerPack.Fast.grow r47_47_37 (RunnerPack.Fast.grow r47_47_36 (RunnerPack.Fast.grow r47_47_35 (RunnerPack.Fast.grow r47_47_34 (RunnerPack.Fast.grow r47_47_33 (RunnerPack.Fast.grow r47_47_32 (RunnerPack.Fast.grow r47_47_31 (RunnerPack.Fast.grow r47_47_30 (RunnerPack.Fast.grow r47_47_29 (RunnerPack.Fast.grow r47_47_28 (RunnerPack.Fast.grow r47_47_27 (RunnerPack.Fast.grow r47_47_26 (RunnerPack.Fast.grow r47_47_25 (RunnerPack.Fast.grow r47_47_24 (RunnerPack.Fast.grow r47_47_23 (RunnerPack.Fast.grow r47_47_22 (RunnerPack.Fast.grow r47_47_21 (RunnerPack.Fast.grow r47_47_20 (RunnerPack.Fast.grow r47_47_19 (RunnerPack.Fast.grow r47_47_18 (RunnerPack.Fast.grow r47_47_17 (RunnerPack.Fast.grow r47_47_16 (RunnerPack.Fast.grow r47_47_15 (RunnerPack.Fast.grow r47_47_14 (RunnerPack.Fast.grow r47_47_13 (RunnerPack.Fast.grow r47_47_12 (RunnerPack.Fast.grow r47_47_11 (RunnerPack.Fast.grow r47_47_10 (RunnerPack.Fast.grow r47_47_9 (RunnerPack.Fast.grow r47_47_8 (RunnerPack.Fast.grow r47_47_7 (RunnerPack.Fast.grow r47_47_6 (RunnerPack.Fast.grow r47_47_5 (RunnerPack.Fast.grow r47_47_4 (RunnerPack.Fast.grow r47_47_3 (RunnerPack.Fast.grow r47_47_2 (RunnerPack.Fast.grow r47_47_1 rfl)))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pass47 : allPos 47 (trial 94) := by
  exact (RunnerPack.Fast.grow t47_47 (RunnerPack.Fast.grow t47_46 (RunnerPack.Fast.grow t47_45 (RunnerPack.Fast.grow t47_44 (RunnerPack.Fast.grow t47_43 (RunnerPack.Fast.grow t47_42 (RunnerPack.Fast.grow t47_41 (RunnerPack.Fast.grow t47_40 (RunnerPack.Fast.grow t47_39 (RunnerPack.Fast.grow t47_38 (RunnerPack.Fast.grow t47_37 (RunnerPack.Fast.grow t47_36 (RunnerPack.Fast.grow t47_35 (RunnerPack.Fast.grow t47_34 (RunnerPack.Fast.grow t47_33 (RunnerPack.Fast.grow t47_32 (RunnerPack.Fast.grow t47_31 (RunnerPack.Fast.grow t47_30 (RunnerPack.Fast.grow t47_29 (RunnerPack.Fast.grow t47_28 (RunnerPack.Fast.grow t47_27 (RunnerPack.Fast.grow t47_26 (RunnerPack.Fast.grow t47_25 (RunnerPack.Fast.grow t47_24 (RunnerPack.Fast.grow t47_23 (RunnerPack.Fast.grow t47_22 (RunnerPack.Fast.grow t47_21 (RunnerPack.Fast.grow t47_20 (RunnerPack.Fast.grow t47_19 (RunnerPack.Fast.grow t47_18 (RunnerPack.Fast.grow t47_17 (RunnerPack.Fast.grow t47_16 (RunnerPack.Fast.grow t47_15 (RunnerPack.Fast.grow t47_14 (RunnerPack.Fast.grow t47_13 (RunnerPack.Fast.grow t47_12 (RunnerPack.Fast.grow t47_11 (RunnerPack.Fast.grow t47_10 (RunnerPack.Fast.grow t47_9 (RunnerPack.Fast.grow t47_8 (RunnerPack.Fast.grow t47_7 (RunnerPack.Fast.grow t47_6 (RunnerPack.Fast.grow t47_5 (RunnerPack.Fast.grow t47_4 (RunnerPack.Fast.grow t47_3 (RunnerPack.Fast.grow t47_2 (RunnerPack.Fast.grow t47_1 rfl)))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_1 : trial 106 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_2 : trial 106 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_3 : trial 106 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_4 : trial 106 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_5 : trial 106 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_6 : trial 106 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_7 : trial 106 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_8 : trial 106 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_9 : trial 106 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_10 : trial 106 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_11 : trial 106 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_12 : trial 106 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_13 : trial 106 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_14 : trial 106 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_15 : trial 106 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_16 : trial 106 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_17 : trial 106 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_18 : trial 106 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_19 : trial 106 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_20 : trial 106 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_21 : trial 106 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_22 : trial 106 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_23 : trial 106 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_24 : trial 106 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_25 : trial 106 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_26 : trial 106 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_27 : trial 106 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_28 : trial 106 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_29 : trial 106 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_30 : trial 106 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_31 : trial 106 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_32 : trial 106 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_33 : trial 106 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_34 : trial 106 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_35 : trial 106 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_36 : trial 106 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_37 : trial 106 37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_38 : trial 106 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_39 : trial 106 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_40 : trial 106 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_41 : trial 106 41 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_42 : trial 106 42 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_1 : panel 106 43 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_2 : panel 106 43 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_3 : panel 106 43 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_4 : panel 106 43 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_5 : panel 106 43 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_6 : panel 106 43 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_7 : panel 106 43 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_8 : panel 106 43 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_9 : panel 106 43 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_10 : panel 106 43 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_11 : panel 106 43 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_12 : panel 106 43 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_13 : panel 106 43 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_14 : panel 106 43 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_15 : panel 106 43 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_16 : panel 106 43 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_17 : panel 106 43 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_18 : panel 106 43 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_19 : panel 106 43 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_20 : panel 106 43 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_21 : panel 106 43 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_22 : panel 106 43 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_23 : panel 106 43 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_24 : panel 106 43 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_25 : panel 106 43 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_26 : panel 106 43 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_27 : panel 106 43 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_28 : panel 106 43 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_29 : panel 106 43 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_30 : panel 106 43 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_31 : panel 106 43 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_32 : panel 106 43 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_33 : panel 106 43 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_34 : panel 106 43 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_35 : panel 106 43 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_36 : panel 106 43 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_37 : panel 106 43 37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_38 : panel 106 43 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_39 : panel 106 43 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_40 : panel 106 43 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_41 : panel 106 43 41 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_42 : panel 106 43 42 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_43_43 : panel 106 43 43 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t53_43 : trial 106 43 := by
  unfold trial
  exact (RunnerPack.Fast.grow r53_43_43 (RunnerPack.Fast.grow r53_43_42 (RunnerPack.Fast.grow r53_43_41 (RunnerPack.Fast.grow r53_43_40 (RunnerPack.Fast.grow r53_43_39 (RunnerPack.Fast.grow r53_43_38 (RunnerPack.Fast.grow r53_43_37 (RunnerPack.Fast.grow r53_43_36 (RunnerPack.Fast.grow r53_43_35 (RunnerPack.Fast.grow r53_43_34 (RunnerPack.Fast.grow r53_43_33 (RunnerPack.Fast.grow r53_43_32 (RunnerPack.Fast.grow r53_43_31 (RunnerPack.Fast.grow r53_43_30 (RunnerPack.Fast.grow r53_43_29 (RunnerPack.Fast.grow r53_43_28 (RunnerPack.Fast.grow r53_43_27 (RunnerPack.Fast.grow r53_43_26 (RunnerPack.Fast.grow r53_43_25 (RunnerPack.Fast.grow r53_43_24 (RunnerPack.Fast.grow r53_43_23 (RunnerPack.Fast.grow r53_43_22 (RunnerPack.Fast.grow r53_43_21 (RunnerPack.Fast.grow r53_43_20 (RunnerPack.Fast.grow r53_43_19 (RunnerPack.Fast.grow r53_43_18 (RunnerPack.Fast.grow r53_43_17 (RunnerPack.Fast.grow r53_43_16 (RunnerPack.Fast.grow r53_43_15 (RunnerPack.Fast.grow r53_43_14 (RunnerPack.Fast.grow r53_43_13 (RunnerPack.Fast.grow r53_43_12 (RunnerPack.Fast.grow r53_43_11 (RunnerPack.Fast.grow r53_43_10 (RunnerPack.Fast.grow r53_43_9 (RunnerPack.Fast.grow r53_43_8 (RunnerPack.Fast.grow r53_43_7 (RunnerPack.Fast.grow r53_43_6 (RunnerPack.Fast.grow r53_43_5 (RunnerPack.Fast.grow r53_43_4 (RunnerPack.Fast.grow r53_43_3 (RunnerPack.Fast.grow r53_43_2 (RunnerPack.Fast.grow r53_43_1 rfl)))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_44 : trial 106 44 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_45 : trial 106 45 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_46 : trial 106 46 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_1 : panel 106 47 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_2 : panel 106 47 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_3 : panel 106 47 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_4 : panel 106 47 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_5 : panel 106 47 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_6 : panel 106 47 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_7 : panel 106 47 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_8 : panel 106 47 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_9 : panel 106 47 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_10 : panel 106 47 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_11 : panel 106 47 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_12 : panel 106 47 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_13 : panel 106 47 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_14 : panel 106 47 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_15 : panel 106 47 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_16 : panel 106 47 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_17 : panel 106 47 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_18 : panel 106 47 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_19 : panel 106 47 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_20 : panel 106 47 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_21 : panel 106 47 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_22 : panel 106 47 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_23 : panel 106 47 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_24 : panel 106 47 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_25 : panel 106 47 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_26 : panel 106 47 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_27 : panel 106 47 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_28 : panel 106 47 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_29 : panel 106 47 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_30 : panel 106 47 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_31 : panel 106 47 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_32 : panel 106 47 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_33 : panel 106 47 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_34 : panel 106 47 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_35 : panel 106 47 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_36 : panel 106 47 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_37 : panel 106 47 37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_38 : panel 106 47 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_39 : panel 106 47 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_40 : panel 106 47 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_41 : panel 106 47 41 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_42 : panel 106 47 42 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_43 : panel 106 47 43 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_44 : panel 106 47 44 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_45 : panel 106 47 45 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_46 : panel 106 47 46 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_47_47 : panel 106 47 47 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t53_47 : trial 106 47 := by
  unfold trial
  exact (RunnerPack.Fast.grow r53_47_47 (RunnerPack.Fast.grow r53_47_46 (RunnerPack.Fast.grow r53_47_45 (RunnerPack.Fast.grow r53_47_44 (RunnerPack.Fast.grow r53_47_43 (RunnerPack.Fast.grow r53_47_42 (RunnerPack.Fast.grow r53_47_41 (RunnerPack.Fast.grow r53_47_40 (RunnerPack.Fast.grow r53_47_39 (RunnerPack.Fast.grow r53_47_38 (RunnerPack.Fast.grow r53_47_37 (RunnerPack.Fast.grow r53_47_36 (RunnerPack.Fast.grow r53_47_35 (RunnerPack.Fast.grow r53_47_34 (RunnerPack.Fast.grow r53_47_33 (RunnerPack.Fast.grow r53_47_32 (RunnerPack.Fast.grow r53_47_31 (RunnerPack.Fast.grow r53_47_30 (RunnerPack.Fast.grow r53_47_29 (RunnerPack.Fast.grow r53_47_28 (RunnerPack.Fast.grow r53_47_27 (RunnerPack.Fast.grow r53_47_26 (RunnerPack.Fast.grow r53_47_25 (RunnerPack.Fast.grow r53_47_24 (RunnerPack.Fast.grow r53_47_23 (RunnerPack.Fast.grow r53_47_22 (RunnerPack.Fast.grow r53_47_21 (RunnerPack.Fast.grow r53_47_20 (RunnerPack.Fast.grow r53_47_19 (RunnerPack.Fast.grow r53_47_18 (RunnerPack.Fast.grow r53_47_17 (RunnerPack.Fast.grow r53_47_16 (RunnerPack.Fast.grow r53_47_15 (RunnerPack.Fast.grow r53_47_14 (RunnerPack.Fast.grow r53_47_13 (RunnerPack.Fast.grow r53_47_12 (RunnerPack.Fast.grow r53_47_11 (RunnerPack.Fast.grow r53_47_10 (RunnerPack.Fast.grow r53_47_9 (RunnerPack.Fast.grow r53_47_8 (RunnerPack.Fast.grow r53_47_7 (RunnerPack.Fast.grow r53_47_6 (RunnerPack.Fast.grow r53_47_5 (RunnerPack.Fast.grow r53_47_4 (RunnerPack.Fast.grow r53_47_3 (RunnerPack.Fast.grow r53_47_2 (RunnerPack.Fast.grow r53_47_1 rfl)))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_48 : trial 106 48 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_49 : trial 106 49 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_50 : trial 106 50 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_51 : trial 106 51 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev t53_52 : trial 106 52 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_1 : panel 106 53 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_2 : panel 106 53 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_3 : panel 106 53 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_4 : panel 106 53 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_5 : panel 106 53 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_6 : panel 106 53 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_7 : panel 106 53 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_8 : panel 106 53 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_9 : panel 106 53 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_10 : panel 106 53 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_11 : panel 106 53 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_12 : panel 106 53 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_13 : panel 106 53 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_14 : panel 106 53 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_15 : panel 106 53 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_16 : panel 106 53 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_17 : panel 106 53 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_18 : panel 106 53 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_19 : panel 106 53 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_20 : panel 106 53 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_21 : panel 106 53 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_22 : panel 106 53 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_23 : panel 106 53 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_24 : panel 106 53 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_25 : panel 106 53 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_26 : panel 106 53 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_27 : panel 106 53 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_28 : panel 106 53 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_29 : panel 106 53 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_30 : panel 106 53 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_31 : panel 106 53 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_32 : panel 106 53 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_33 : panel 106 53 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_34 : panel 106 53 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_35 : panel 106 53 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_36 : panel 106 53 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_37 : panel 106 53 37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_38 : panel 106 53 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_39 : panel 106 53 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_40 : panel 106 53 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_41 : panel 106 53 41 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_42 : panel 106 53 42 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_43 : panel 106 53 43 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_44 : panel 106 53 44 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_45 : panel 106 53 45 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_46 : panel 106 53 46 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_47 : panel 106 53 47 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_48 : panel 106 53 48 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_49 : panel 106 53 49 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_50 : panel 106 53 50 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_51 : panel 106 53 51 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_52 : panel 106 53 52 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
abbrev r53_53_53 : panel 106 53 53 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem t53_53 : trial 106 53 := by
  unfold trial
  exact (RunnerPack.Fast.grow r53_53_53 (RunnerPack.Fast.grow r53_53_52 (RunnerPack.Fast.grow r53_53_51 (RunnerPack.Fast.grow r53_53_50 (RunnerPack.Fast.grow r53_53_49 (RunnerPack.Fast.grow r53_53_48 (RunnerPack.Fast.grow r53_53_47 (RunnerPack.Fast.grow r53_53_46 (RunnerPack.Fast.grow r53_53_45 (RunnerPack.Fast.grow r53_53_44 (RunnerPack.Fast.grow r53_53_43 (RunnerPack.Fast.grow r53_53_42 (RunnerPack.Fast.grow r53_53_41 (RunnerPack.Fast.grow r53_53_40 (RunnerPack.Fast.grow r53_53_39 (RunnerPack.Fast.grow r53_53_38 (RunnerPack.Fast.grow r53_53_37 (RunnerPack.Fast.grow r53_53_36 (RunnerPack.Fast.grow r53_53_35 (RunnerPack.Fast.grow r53_53_34 (RunnerPack.Fast.grow r53_53_33 (RunnerPack.Fast.grow r53_53_32 (RunnerPack.Fast.grow r53_53_31 (RunnerPack.Fast.grow r53_53_30 (RunnerPack.Fast.grow r53_53_29 (RunnerPack.Fast.grow r53_53_28 (RunnerPack.Fast.grow r53_53_27 (RunnerPack.Fast.grow r53_53_26 (RunnerPack.Fast.grow r53_53_25 (RunnerPack.Fast.grow r53_53_24 (RunnerPack.Fast.grow r53_53_23 (RunnerPack.Fast.grow r53_53_22 (RunnerPack.Fast.grow r53_53_21 (RunnerPack.Fast.grow r53_53_20 (RunnerPack.Fast.grow r53_53_19 (RunnerPack.Fast.grow r53_53_18 (RunnerPack.Fast.grow r53_53_17 (RunnerPack.Fast.grow r53_53_16 (RunnerPack.Fast.grow r53_53_15 (RunnerPack.Fast.grow r53_53_14 (RunnerPack.Fast.grow r53_53_13 (RunnerPack.Fast.grow r53_53_12 (RunnerPack.Fast.grow r53_53_11 (RunnerPack.Fast.grow r53_53_10 (RunnerPack.Fast.grow r53_53_9 (RunnerPack.Fast.grow r53_53_8 (RunnerPack.Fast.grow r53_53_7 (RunnerPack.Fast.grow r53_53_6 (RunnerPack.Fast.grow r53_53_5 (RunnerPack.Fast.grow r53_53_4 (RunnerPack.Fast.grow r53_53_3 (RunnerPack.Fast.grow r53_53_2 (RunnerPack.Fast.grow r53_53_1 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pass53 : allPos 53 (trial 106) := by
  exact (RunnerPack.Fast.grow t53_53 (RunnerPack.Fast.grow t53_52 (RunnerPack.Fast.grow t53_51 (RunnerPack.Fast.grow t53_50 (RunnerPack.Fast.grow t53_49 (RunnerPack.Fast.grow t53_48 (RunnerPack.Fast.grow t53_47 (RunnerPack.Fast.grow t53_46 (RunnerPack.Fast.grow t53_45 (RunnerPack.Fast.grow t53_44 (RunnerPack.Fast.grow t53_43 (RunnerPack.Fast.grow t53_42 (RunnerPack.Fast.grow t53_41 (RunnerPack.Fast.grow t53_40 (RunnerPack.Fast.grow t53_39 (RunnerPack.Fast.grow t53_38 (RunnerPack.Fast.grow t53_37 (RunnerPack.Fast.grow t53_36 (RunnerPack.Fast.grow t53_35 (RunnerPack.Fast.grow t53_34 (RunnerPack.Fast.grow t53_33 (RunnerPack.Fast.grow t53_32 (RunnerPack.Fast.grow t53_31 (RunnerPack.Fast.grow t53_30 (RunnerPack.Fast.grow t53_29 (RunnerPack.Fast.grow t53_28 (RunnerPack.Fast.grow t53_27 (RunnerPack.Fast.grow t53_26 (RunnerPack.Fast.grow t53_25 (RunnerPack.Fast.grow t53_24 (RunnerPack.Fast.grow t53_23 (RunnerPack.Fast.grow t53_22 (RunnerPack.Fast.grow t53_21 (RunnerPack.Fast.grow t53_20 (RunnerPack.Fast.grow t53_19 (RunnerPack.Fast.grow t53_18 (RunnerPack.Fast.grow t53_17 (RunnerPack.Fast.grow t53_16 (RunnerPack.Fast.grow t53_15 (RunnerPack.Fast.grow t53_14 (RunnerPack.Fast.grow t53_13 (RunnerPack.Fast.grow t53_12 (RunnerPack.Fast.grow t53_11 (RunnerPack.Fast.grow t53_10 (RunnerPack.Fast.grow t53_9 (RunnerPack.Fast.grow t53_8 (RunnerPack.Fast.grow t53_7 (RunnerPack.Fast.grow t53_6 (RunnerPack.Fast.grow t53_5 (RunnerPack.Fast.grow t53_4 (RunnerPack.Fast.grow t53_3 (RunnerPack.Fast.grow t53_2 (RunnerPack.Fast.grow t53_1 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
end RunnerPack.Fast
/-! ## Proof of the label bound from the finite checks -/

/-!
Supporting theorems for the deletion step of the R2 reduction of
Yi, Gill, Kim, Bu, arXiv:2610.40694v3, Conjecture 1.20.
Credit: @abishekraom. The deletion viewpoint is also discussed in
@Harry-Jing's Left to Solve note (25 Dec 2026).
-/

namespace RunnerShift

open OMA.S_barely_lonely_runners_sum_triple OMA.R_barely_lonely_runners_sum_triple_R2
open Finset

def Labels (n : ℕ) (V : Finset ℕ) : Prop :=
  ∃ k : ℕ → ℕ, (∀ a ∈ V, k a < a) ∧
    ∀ a ∈ V, ∀ b ∈ V, (n * k a + 1) * b + a ≤ n * (k b + 1) * a

lemma fromTime {n : ℕ} (hn : 0 < n) {V : Finset ℕ} (pos : ∀ v ∈ V, 0 < v)
    (t : ℝ) (good : ∀ v ∈ V, 1 / (n : ℝ) ≤ nearestIntDist (v * t)) : Labels n V := by
  let s := Int.fract t
  have ns : 0 ≤ s := Int.fract_nonneg _
  have ls : s < 1 := Int.fract_lt_one _
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  let k := fun v : ℕ => ⌊(v : ℝ) * s⌋₊
  have bounds (v : ℕ) (hv : v ∈ V) :
      (k v : ℝ) + 1 / n ≤ v * s ∧ (v : ℝ) * s + 1 / n ≤ k v + (1 : ℝ) := by
    have g : 1 / (n : ℝ) ≤ nearestIntDist (v * s) := by
      unfold nearestIntDist
      change 1 / (n : ℝ) ≤ |(v : ℝ) * (t - ⌊t⌋) - (round ((v : ℝ) * (t - ⌊t⌋)) : ℝ)|
      rw [mul_sub, ← Int.cast_natCast (R := ℝ) v, ← Int.cast_mul, round_sub_intCast,
        Int.cast_sub, sub_sub_sub_cancel_right, Int.cast_natCast]
      exact good v hv
    have hl : (k v : ℝ) ≤ v * s := Nat.floor_le (by positivity)
    have hu : (v : ℝ) * s < k v + (1 : ℝ) := Nat.lt_floor_add_one _
    have a := g.trans (round_le _ (k v : ℤ))
    have b := g.trans (round_le _ ((k v : ℤ) + 1))
    push_cast at a b
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at a
    rw [abs_of_nonpos (sub_nonpos.mpr hu.le)] at b
    constructor <;> linarith
  refine ⟨k, ?_, ?_⟩
  · intro v hv
    have pv : (0 : ℝ) < v := by exact_mod_cast pos v hv
    exact (Nat.floor_lt (by positivity : 0 ≤ (v : ℝ) * s)).mpr (by simpa using
      (mul_lt_mul_of_pos_left ls pv))
  intro a ha b hb
  have l := mul_le_mul_of_nonneg_right (bounds a ha).1 (Nat.cast_nonneg (α := ℝ) b)
  have u := mul_le_mul_of_nonneg_right (bounds b hb).2 (Nat.cast_nonneg (α := ℝ) a)
  have cross : ((n : ℝ) * k a + 1) * b + a ≤ n * ((k b : ℝ) + 1) * a := by
    field_simp at l u
    linarith
  exact_mod_cast cross

lemma toTime {n : ℕ} (hn : 0 < n) {V : Finset ℕ} (ne : V.Nonempty)
    (pos : ∀ v ∈ V, 0 < v) (lab : Labels n V) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / (n : ℝ) ≤ nearestIntDist (v * t) := by
  obtain ⟨k, _, pair⟩ := lab
  obtain ⟨a, ha, last⟩ := latestLeft ne pos n k
  have pa : (0 : ℝ) < a := by exact_mod_cast pos a ha
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  let t : ℝ := ((n : ℝ) * k a + 1) / (n * (a : ℝ))
  have good (b : ℕ) (hb : b ∈ V) : 1 / (n : ℝ) ≤ nearestIntDist (b * t) := by
    have l : ((n : ℝ) * k b + 1) * a ≤ (n * (k a : ℝ) + 1) * b := by
      exact_mod_cast last b hb
    have u : ((n : ℝ) * k a + 1) * b + a ≤ n * ((k b : ℝ) + 1) * a := by
      exact_mod_cast pair a ha b hb
    have low : (k b : ℝ) + 1 / n ≤ b * t := by
      dsimp [t]
      field_simp
      linarith
    have high : (b : ℝ) * t + 1 / n ≤ (k b : ℝ) + 1 := by
      dsimp [t]
      field_simp
      linarith
    unfold nearestIntDist
    rcases le_or_gt (round ((b : ℝ) * t)) (k b : ℤ) with h | h
    · have h' : (round ((b : ℝ) * t) : ℝ) ≤ k b := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have h' : (k b : ℝ) + 1 ≤ round ((b : ℝ) * t) := by
        exact_mod_cast (show (k b : ℤ) + 1 ≤ round ((b : ℝ) * t) by omega)
      exact le_trans (by linarith) (neg_le_abs _)
  exact ⟨t, good⟩

lemma shiftChoice {r y z : ℝ} (hr : 4 * r ≤ 1) (hz : r ≤ nearestIntDist z) :
    r ≤ nearestIntDist y ∨ r ≤ nearestIntDist (y + z) ∨ r ≤ nearestIntDist (y - z) := by
  by_contra! bad
  obtain ⟨hy, hp, hm⟩ := bad
  replace hy := abs_lt.mp hy
  replace hp := abs_lt.mp hp
  replace hm := abs_lt.mp hm
  have close : |((round (y + z) + round (y - z) - 2 * round y : ℤ) : ℝ)| < 1 := by
    push_cast
    apply abs_lt.mpr
    constructor <;> linarith
  have eq : round (y + z) + round (y - z) - 2 * round y = 0 := by
    have h : |round (y + z) + round (y - z) - 2 * round y| < 1 := by exact_mod_cast close
    obtain ⟨_, _⟩ := abs_lt.mp h
    omega
  have e : (round (y + z) : ℝ) + round (y - z) - 2 * round y = 0 := by exact_mod_cast eq
  apply (hz.trans (round_le z (round (y + z) - round y))).not_gt
  rw [Int.cast_sub]
  apply abs_lt.mpr
  constructor <;> linarith

lemma stable {r R y z : ℝ} (base : R ≤ nearestIntDist y)
    (small : nearestIntDist z ≤ R - r) :
    r ≤ nearestIntDist (y + z) ∧ r ≤ nearestIntDist (y - z) := by
  have h := abs_le.mp small
  constructor
  · have e := base.trans (round_le y (round (y + z) - round z))
    rw [Int.cast_sub] at e
    unfold nearestIntDist
    rcases le_abs.mp e with he | he
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  · have e := base.trans (round_le y (round (y - z) + round z))
    rw [Int.cast_add] at e
    unfold nearestIntDist
    rcases le_abs.mp e with he | he
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)

/-- One exceptional speed can be rescued even if the other speeds are
only approximately periodic, with no loss at either closed endpoint. -/
theorem rescue {n x : ℕ} (hn : 4 ≤ n) {V : Finset ℕ} (pos : ∀ v ∈ V, 0 < v)
    (ne : (V.erase x).Nonempty) (lab : Labels (n - 1) (V.erase x))
    (h : ℝ) (far : 1 / (n : ℝ) ≤ nearestIntDist (x * h))
    (near : ∀ v ∈ V.erase x, nearestIntDist (v * h) ≤
      1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) : Labels n V := by
  obtain ⟨t, good⟩ := toTime (by omega) ne (fun v hv => pos v (mem_of_mem_erase hv)) lab
  have pn : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 4 * (1 / (n : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0 : ℝ) < n)]
    linarith
  have useTime (s : ℝ) (hx : 1 / (n : ℝ) ≤ nearestIntDist (x * s))
      (others : ∀ v ∈ V.erase x, 1 / (n : ℝ) ≤ nearestIntDist (v * s)) : Labels n V := by
    apply fromTime (by omega) pos s
    intro v hv
    by_cases eq : v = x
    · rwa [eq]
    exact others v (mem_erase.mpr ⟨eq, hv⟩)
  rcases shiftChoice (y := x * t) hr far with g | g | g
  · apply useTime t g
    intro v hv
    have u := near v hv
    unfold nearestIntDist at u
    linarith [good v hv, abs_nonneg ((v : ℝ) * h - round ((v : ℝ) * h))]
  · apply useTime (t + h) (by rwa [mul_add])
    intro v hv
    rw [mul_add]
    exact (stable (good v hv) (near v hv)).1
  · apply useTime (t - h) (by rwa [mul_sub])
    intro v hv
    rw [mul_sub]
    exact (stable (good v hv) (near v hv)).2

/-- Capacity of the forbidden open arc on a translated orbit of size b. -/
def slots (n b : ℕ) : ℕ := (2 * b + n - 1) / n

lemma slots_spec {n b : ℕ} (hn : 0 < n) : 2 * b ≤ n * slots n b := by
  have h := Nat.lt_mul_div_succ (2 * b + n - 1) hn
  rw [Nat.mul_add, Nat.mul_one] at h
  unfold slots
  omega

/-- Reduce the step to a/b. In each complete block of b shifts, the
integer b * round(phase) - a*j is injective. Bad phases put it in
one fixed open interval of length 2b/n. -/
lemma orbitBound {n a b g : ℕ} (hn : 0 < n) (hb : 0 < b) (cop : b.Coprime a)
    (y : ℝ) (bad : Finset ℕ) (limit : ∀ j ∈ bad, j < g * b)
    (miss : ∀ j ∈ bad, nearestIntDist (y + a * (j : ℝ) / b) < 1 / (n : ℝ)) :
    bad.card ≤ g * slots n b := by
  let phase (j : ℕ) := y + a * (j : ℝ) / b
  let u (j : ℕ) : ℤ := b * round (phase j) - (a : ℤ) * j
  let L := (b : ℝ) * y - b / (n : ℝ)
  let code (j : ℕ) := (j / b, (u j - ⌊L⌋ - 1).toNat)
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have pb : (0 : ℝ) < b := by exact_mod_cast hb
  have width : 2 * (b : ℝ) / n ≤ slots n b := by
    rw [div_le_iff₀ pn, mul_comm (slots n b : ℝ)]
    exact_mod_cast slots_spec (b := b) hn
  have bounds (j : ℕ) (hj : j ∈ bad) : ⌊L⌋ < u j ∧ u j ≤ ⌊L⌋ + (slots n b : ℤ) := by
    have h : |phase j - round (phase j)| < 1 / (n : ℝ) := miss j hj
    obtain ⟨low, high⟩ := abs_lt.mp h
    have e : (b : ℝ) * (phase j - round (phase j)) = b * y - u j := by
      unfold u
      push_cast
      unfold phase
      field_simp
      ring
    have lower := mul_lt_mul_of_pos_left low pb
    have upper := mul_lt_mul_of_pos_left high pb
    rw [e] at lower upper
    simp only [div_eq_mul_inv] at lower upper width
    have left : L < u j := by
      unfold L
      rw [div_eq_mul_inv]
      linarith
    have right : (u j : ℝ) < L + slots n b := by
      unfold L
      rw [div_eq_mul_inv]
      linarith
    constructor
    · exact_mod_cast (Int.floor_le L).trans_lt left
    · apply Int.lt_add_one_iff.mp
      have ub : (u j : ℝ) < (⌊L⌋ : ℝ) + slots n b + 1 := by
        linarith [Int.lt_floor_add_one L]
      exact_mod_cast ub
  have maps : Set.MapsTo code (bad : Set ℕ) (↑(range g ×ˢ range (slots n b))) := by
    intro j hj
    have h := bounds j hj
    apply mem_product.mpr
    exact ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr (limit j hj)),
      mem_range.mpr (by dsimp [code]; omega)⟩
  have inj : Set.InjOn code (bad : Set ℕ) := by
    intro i hi j hj eq
    have div : i / b = j / b := congrArg Prod.fst eq
    have sub : (u i - ⌊L⌋ - 1).toNat = (u j - ⌊L⌋ - 1).toNat := congrArg Prod.snd eq
    have ue : u i = u j := by
      have li := (bounds i hi).1
      have lj := (bounds j hj).1
      omega
    have me : a * i ≡ a * j [MOD b] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨round (phase j) - round (phase i), ?_⟩
      unfold u at ue
      push_cast
      linarith
    have re : i % b = j % b := Nat.ModEq.cancel_left_of_coprime cop me
    calc
      i = i % b + b * (i / b) := (Nat.mod_add_div i b).symm
      _ = j := by rw [div, re, Nat.mod_add_div]
  simpa only [card_product, card_range] using card_le_card_of_injOn code maps inj

def cost (n d v : ℕ) : ℕ :=
  Nat.gcd d v * slots n (d / Nat.gcd d v)

def exceptions (V : Finset ℕ) (d : ℕ) : Finset ℕ := V.filter (fun v => ¬ d ∣ v)

lemma badCount {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (v : ℕ) (t : ℝ) :
    #{j ∈ range d | nearestIntDist (v * (t + (j : ℕ) / (d : ℝ))) < 1 / (n : ℝ)} ≤ cost n d v := by
  let g := Nat.gcd d v
  let b := d / g
  let a := v / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hd
  have db : g * b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have va : g * a = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (db.symm ▸ hd : 0 < g * b)
  apply orbitBound hn hb (show b.Coprime a from Nat.coprime_div_gcd_div_gcd hg) (v * t)
  · intro j hj
    rw [db]
    exact mem_range.mp (mem_filter.mp hj).1
  intro j hj
  have pg : (0 : ℝ) < g := by exact_mod_cast hg
  have pb : (0 : ℝ) < b := by exact_mod_cast hb
  have e : (v : ℝ) * t + a * (j : ℝ) / b = v * (t + (j : ℕ) / (d : ℝ)) := by
    rw [← va, ← db]
    push_cast
    field_simp
  rw [e]
  exact (mem_filter.mp hj).2

/-- Extend any simultaneous witness on multiples of d, allowing repeated
phases and arbitrary composite denominators. -/
theorem cyclic {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {V : Finset ℕ}
    (pos : ∀ v ∈ V, 0 < v) (t : ℝ)
    (core : ∀ v ∈ V, d ∣ v → 1 / (n : ℝ) ≤ nearestIntDist (v * t))
    (budget : ∑ v ∈ exceptions V d, cost n d v < d) : Labels n V := by
  let bad (v : ℕ) := {j ∈ range d | nearestIntDist (v * (t + (j : ℕ) / (d : ℝ))) < 1 / (n : ℝ)}
  have lt : ((exceptions V d).biUnion bad).card < (range d).card := by
    rw [card_range]
    exact lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun v _ => badCount hn hd v t)) budget
  obtain ⟨j, hj, safe⟩ := exists_mem_notMem_of_card_lt_card lt
  apply fromTime hn pos (t + (j : ℕ) / (d : ℝ))
  intro v hv
  by_cases hit : d ∣ v
  · have h := core v hv hit
    obtain ⟨m, rfl⟩ := hit
    have pd : (0 : ℝ) < d := by exact_mod_cast hd
    have e : ((d * m : ℕ) : ℝ) * (t + (j : ℕ) / (d : ℝ)) =
        ((d * m : ℕ) : ℝ) * t + ((m * j : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [e]
    unfold nearestIntDist
    rw [round_add_natCast, Int.cast_add, Int.cast_natCast, add_sub_add_right_eq_sub]
    exact h
  exact le_of_not_gt fun fail => safe (mem_biUnion.mpr
    ⟨v, mem_filter.mpr ⟨hv, hit⟩, mem_filter.mpr ⟨hj, fail⟩⟩)

/-- A cheap orbit with at least one nonmultiple closes the deletion step. -/
theorem extendOrbit {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) {V : Finset ℕ}
    (card : V.card = n) (pos : ∀ v ∈ V, 0 < v)
    (del : ∀ x ∈ V, Labels (n - 1) (V.erase x))
    (some : (exceptions V d).Nonempty)
    (budget : ∑ v ∈ exceptions V d, cost n d v < d) : Labels n V := by
  obtain ⟨x, hx⟩ := some
  obtain ⟨mem, nd⟩ := mem_filter.mp hx
  have ne : (V.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem mem, card]; omega)
  obtain ⟨t, good⟩ := toTime (by omega) ne (fun v hv => pos v (mem_of_mem_erase hv)) (del x mem)
  refine cyclic (by omega) hd pos t ?_ budget
  intro v hv dv
  have lt : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have le : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  exact (one_div_le_one_div_of_le lt le).trans
    (good v (mem_erase.mpr ⟨by rintro rfl; contradiction, hv⟩))

/-- Necessary obstructions on a still unresolved member of the deletion step. -/
def Rigid (n : ℕ) (V : Finset ℕ) : Prop :=
  (∀ x ∈ V, ∀ h : ℝ, 1 / (n : ℝ) ≤ nearestIntDist (x * h) →
    ∃ v ∈ V.erase x, 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) < nearestIntDist (v * h)) ∧
  ∀ d : ℕ, 0 < d → (exceptions V d).Nonempty → d ≤ ∑ v ∈ exceptions V d, cost n d v

lemma obstruction {n : ℕ} (hn : 4 ≤ n) {V : Finset ℕ} (card : V.card = n)
    (pos : ∀ v ∈ V, 0 < v) (del : ∀ x ∈ V, Labels (n - 1) (V.erase x))
    (no : ¬ Labels n V) : Rigid n V := by
  constructor
  · intro x hx h far
    by_contra! near
    have ne : (V.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx, card]; omega)
    exact no (rescue hn pos ne (del x hx) h far near)
  · intro d hd some
    exact le_of_not_gt fun lt => no (extendOrbit (by omega) hd card pos del some lt)

/-- A nonzero residue modulo e gives the full 1/e margin. -/
lemma fraction {m e : ℕ} (he : 0 < e) (nd : ¬ e ∣ m) :
    1 / (e : ℝ) ≤ nearestIntDist (m / (e : ℝ)) := by
  let z := round (m / (e : ℝ))
  have nz : (m : ℤ) - (e : ℤ) * z ≠ 0 := by
    intro h
    exact nd (Int.natCast_dvd_natCast.mp ⟨z, sub_eq_zero.mp h⟩)
  have one : (1 : ℤ) ≤ |(m : ℤ) - (e : ℤ) * z| := by
    have h := abs_pos.mpr nz
    omega
  have pe : (0 : ℝ) < e := by exact_mod_cast he
  change 1 / (e : ℝ) ≤ |m / (e : ℝ) - z|
  rw [div_le_iff₀ pe, ← abs_of_pos pe, ← abs_mul]
  rw [abs_of_pos pe, sub_mul, div_mul_cancel₀ _ pe.ne', mul_comm (z : ℝ)]
  exact_mod_cast one

/-- Direct unconditional family. The exceptions can be arbitrarily large.
No deletion, triple condition, or classification is used here. -/
theorem direct {V : Finset ℕ} (ne : V.Nonempty) (pos : ∀ v ∈ V, 0 < v)
    {n d e : ℕ} (hd : 0 < d) (he : 0 < e) (en : e ≤ n)
    (avoid : ∀ v ∈ V, ¬ d * e ∣ v)
    (budget : ∑ v ∈ exceptions V d, cost n d v < d) : 1 / (n : ℝ) ≤ ML V := by
  have hn : 0 < n := lt_of_lt_of_le he en
  have core (v : ℕ) (hv : v ∈ V) (dv : d ∣ v) :
      1 / (n : ℝ) ≤ nearestIntDist (v * (1 / ((d : ℝ) * e))) := by
    obtain ⟨m, rfl⟩ := dv
    have nd : ¬ e ∣ m := fun h => avoid _ hv (Nat.mul_dvd_mul_left d h)
    have pe : (0 : ℝ) < e := by exact_mod_cast he
    have pd : (0 : ℝ) < d := by exact_mod_cast hd
    have eq : ((d * m : ℕ) : ℝ) * (1 / ((d : ℝ) * e)) = m / (e : ℝ) := by
      push_cast
      field_simp
    rw [eq]
    exact (one_div_le_one_div_of_le pe (by exact_mod_cast en)).trans (fraction he nd)
  obtain ⟨k, _, pair⟩ := cyclic hn hd pos _ core budget
  exact realize ne pos hn k pair

end RunnerShift

/-!
Quarter arcs for the four-speed case of Yi, Gill, Kim, Bu,
arXiv:2610.40694v3, Conjecture 1.20. Work for R2.H1.
The signed three-speed result is the zero and half-turn special case
of Cslovjecsek, Malikiosis, Naszódi and Schymura, arXiv:2009.12080,
Theorem 4.8. The elementary proof below is independent of the
covering-radius computation. The four-speed conclusion is partial
and lies within the published small-speed range of Yi et al.
Credit: @abishekraom.
-/

namespace RunnerQuarter

/-- Time is scaled by four. The integer offset p permits either closed
semicircle, with both endpoints shared by the two choices. -/
def Hit (x : ℝ) : Prop := ∃ k : ℤ, 1 ≤ x - 4 * k ∧ x - 4 * k ≤ 3

def Meets (a : ℕ) (p : ℤ) (t : ℝ) : Prop := Hit (a * t + 2 * p)

lemma periodic {x y : ℝ} (h : Hit x) (j : ℤ) (e : y = x + 4 * j) : Hit y := by
  obtain ⟨k, hl, hu⟩ := h
  refine ⟨k + j, ?_⟩
  rw [Int.cast_add]
  constructor <;> linarith

lemma edge (j : ℤ) : Hit (2 * (j : ℝ) + 1) := by
  refine ⟨j / 2, ?_⟩
  have lo : (2 : ℝ) * ((j / 2 : ℤ) : ℝ) ≤ j := by
    exact_mod_cast (show 2 * (j / 2) ≤ j by omega)
  have hi : (j : ℝ) ≤ 2 * ((j / 2 : ℤ) : ℝ) + 1 := by
    exact_mod_cast (show j ≤ 2 * (j / 2) + 1 by omega)
  constructor <;> linarith

lemma gap {x : ℝ} (h : ¬ Hit x) : ∃ k : ℤ, |x - 4 * k| < 1 := by
  let k := ⌊(x + 1) / 4⌋
  have l : (k : ℝ) ≤ (x + 1) / 4 := Int.floor_le _
  have u : (x + 1) / 4 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨k, abs_lt.mpr ⟨?_, ?_⟩⟩
  · by_contra! bad
    apply h
    refine ⟨k - 1, ?_⟩
    push_cast
    constructor <;> linarith
  · by_contra! bad
    exact h ⟨k, bad, by linarith⟩

lemma flip {x : ℝ} (h : ¬ Hit x) : Hit (x + 2) := by
  obtain ⟨k, close⟩ := gap h
  obtain ⟨l, u⟩ := abs_lt.mp close
  exact ⟨k, by constructor <;> linarith⟩

lemma negHit {x : ℝ} (h : Hit x) : Hit (-x) := by
  obtain ⟨k, l, u⟩ := h
  refine ⟨-k - 1, ?_⟩
  push_cast
  constructor <;> linarith

lemma cross {x : ℝ} (hx : 0 < x) (sm : x < 1) :
    ∃ j : ℤ, Hit ((2 * (j : ℝ) + 1) * x) := by
  let j := ⌈(1 / x - 1) / 2⌉
  have lo : (1 / x - 1) / 2 ≤ (j : ℝ) := Int.le_ceil _
  have hi : (j : ℝ) < (1 / x - 1) / 2 + 1 := Int.ceil_lt_add_one _
  refine ⟨j, 0, ?_⟩
  push_cast
  field_simp at lo hi
  constructor <;> linarith

lemma oddMultiple {x : ℝ} (nz : ∀ k : ℤ, x ≠ 4 * k) :
    ∃ j : ℤ, Hit ((2 * (j : ℝ) + 1) * x) := by
  by_cases h : Hit x
  · exact ⟨0, by simpa using h⟩
  obtain ⟨k, hk⟩ := gap h
  obtain ⟨l, u⟩ := abs_lt.mp hk
  rcases lt_or_gt_of_ne (nz k) with lt | gt
  · obtain ⟨j, hj⟩ := cross (sub_pos.mpr lt) (by linarith)
    refine ⟨j, periodic (negHit hj) ((2 * j + 1) * k) ?_⟩
    push_cast
    ring
  · obtain ⟨j, hj⟩ := cross (sub_pos.mpr gt) u
    refine ⟨j, periodic hj ((2 * j + 1) * k) ?_⟩
    push_cast
    ring

/-- Unless 2a divides c, a can be put on its boundary while meeting
either selected semicircle for c. -/
lemma boundary {a c : ℕ} (ha : 0 < a) (nd : ¬ 2 * a ∣ c) (q : ℤ) :
    ∃ t : ℝ, (∀ p : ℤ, Meets a p t) ∧ Meets c q t := by
  have pa : (0 : ℝ) < a := by exact_mod_cast ha
  have nz (k : ℤ) : (c : ℝ) / a + 2 * q ≠ 4 * k := by
    intro h
    apply nd
    apply Int.natCast_dvd_natCast.mp
    refine ⟨2 * k - q, ?_⟩
    have e : (c : ℝ) = 2 * a * (2 * (k : ℝ) - q) := by
      field_simp at h
      linarith
    exact_mod_cast e
  obtain ⟨j, h⟩ := oddMultiple nz
  refine ⟨(2 * (j : ℝ) + 1) / a, ?_, ?_⟩
  · intro p
    unfold Meets
    convert edge (j + p) using 1
    push_cast
    field_simp
    ring
  · apply periodic h (-(j * q))
    push_cast
    field_simp
    ring

lemma pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p q : ℤ) :
    ∃ t : ℝ, Meets a p t ∧ Meets b q t := by
  rcases le_total b a with le | le
  · obtain ⟨t, h, g⟩ := boundary ha (show ¬ 2 * a ∣ b from
      fun d => by have := Nat.le_of_dvd hb d; omega) q
    exact ⟨t, h p, g⟩
  · obtain ⟨t, h, g⟩ := boundary hb (show ¬ 2 * b ∣ a from
      fun d => by have := Nat.le_of_dvd ha d; omega) p
    exact ⟨t, g, h q⟩

lemma evenShift {a : ℕ} {p : ℤ} {t : ℝ} (even : 2 ∣ a) (h : Meets a p t) :
    Meets a p (t + 2) := by
  obtain ⟨k, rfl⟩ := even
  apply periodic h k
  push_cast
  ring

lemma oddShift {a : ℕ} {p : ℤ} {t : ℝ} (odd : ¬ 2 ∣ a) (h : ¬ Meets a p t) :
    Meets a p (t + 2) := by
  have e : a = 2 * (a / 2) + 1 := by omega
  have e' : (a : ℝ) = 2 * ((a / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast e
  apply periodic (flip h) (↑(a / 2 : ℕ) : ℤ)
  rw [Int.cast_natCast]
  linarith

lemma lowArc {x : ℝ} (l : 0 ≤ x) (u : x ≤ 1) {p : ℤ} (op : ¬ 2 ∣ p) :
    Hit (x + 2 * p) := by
  have h : p = 2 * (p / 2) + 1 := by omega
  have e : (p : ℝ) = 2 * ((p / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h
  exact ⟨p / 2, by constructor <;> linarith⟩

lemma highArc {x : ℝ} (l : 1 ≤ x) (u : x ≤ 3) {p : ℤ} (ep : 2 ∣ p) :
    Hit (x + 2 * p) := by
  obtain ⟨k, rfl⟩ := ep
  refine ⟨k, ?_⟩
  push_cast
  constructor <;> linarith

lemma shifted {a : ℕ} {p j : ℤ} {t : ℝ} (h : Meets a (p + a * j) t) :
    Meets a p (t + 2 * j) := by
  unfold Meets at *
  convert h using 1
  push_cast
  ring

lemma wideMultiple {a b c : ℕ} (hb : 0 < b) (lt : b < a) (hc : 0 < c)
    (da : 2 * a ∣ c) (db : 2 * b ∣ c) (p q r : ℤ) (oq : ¬ 2 ∣ q) :
    ∃ t : ℝ, Meets a p t ∧ Meets b q t ∧ Meets c r t := by
  obtain ⟨u, hu⟩ := da
  obtain ⟨v, hv⟩ := db
  have au : a * u = b * v := by nlinarith
  have pu : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hc : 0 < 2 * a * u)
  have uv : u < v := by
    have h := Nat.mul_lt_mul_of_pos_right lt pu
    rw [au] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have gap' : a * b + b * c ≤ a * c := by
    have h := Nat.mul_le_mul_left (a * b) (show u + 1 ≤ v by omega)
    nlinarith only [h, Nat.zero_le (a * b),
      congrArg (b * ·) hu, congrArg (a * ·) hv]
  have pa : (0 : ℝ) < a := by exact_mod_cast (hb.trans lt)
  have pb : (0 : ℝ) < b := by exact_mod_cast hb
  have pc : (0 : ℝ) < c := by exact_mod_cast hc
  have ac : (a : ℝ) ≤ c := by
    exact_mod_cast (show a ≤ c by have := Nat.le_of_dvd hc (show 2 * a ∣ c from ⟨u, hu⟩); omega)
  have gap'' : (a : ℝ) * b + b * (c : ℝ) ≤ a * (c : ℝ) := by exact_mod_cast gap'
  have mid : (c : ℝ) * (1 / (a : ℝ)) = 2 * (u : ℝ) := by
    field_simp
    exact_mod_cast (show c = a * 2 * u by nlinarith)
  have bOk (t : ℝ) (l : 1 / (a : ℝ) - 1 / (c : ℝ) ≤ t)
      (h : t ≤ 1 / (a : ℝ) + 1 / (c : ℝ)) : Meets b q t := by
    apply lowArc _ _ oq
    · exact mul_nonneg pb.le ((sub_nonneg.mpr (one_div_le_one_div_of_le pa ac)).trans l)
    · apply (mul_le_mul_of_nonneg_left h pb.le).trans
      field_simp
      linarith
  by_cases ep : 2 ∣ p
  · refine ⟨1 / (a : ℝ) + 1 / (c : ℝ), highArc ?_ ?_ ep,
      bOk _ (by linarith [one_div_pos.mpr pc]) le_rfl, ?_⟩
    · field_simp
      linarith
    · field_simp
      linarith
    · unfold Meets
      rw [mul_add, mid, mul_one_div_cancel pc.ne']
      convert edge ((u : ℤ) + r) using 1
      push_cast
      ring
  · refine ⟨1 / (a : ℝ) - 1 / (c : ℝ), lowArc ?_ ?_ ep,
      bOk _ le_rfl (by linarith [one_div_pos.mpr pc]), ?_⟩
    · exact mul_nonneg pa.le (sub_nonneg.mpr (one_div_le_one_div_of_le pa ac))
    · field_simp
      linarith
    · unfold Meets
      rw [mul_sub, mid, mul_one_div_cancel pc.ne']
      convert edge ((u : ℤ) + r - 1) using 1
      push_cast
      ring

lemma twoOddOrdered {a b c : ℕ} (lt : b < a) (hb : 0 < b) (hc : 0 < c)
    (oa : ¬ 2 ∣ a) (ob : ¬ 2 ∣ b) (ec : 2 ∣ c) (p q r : ℤ) :
    ∃ t : ℝ, Meets a p t ∧ Meets b q t ∧ Meets c r t := by
  by_cases da : 2 * a ∣ c
  · by_cases db : 2 * b ∣ c
    · by_cases eq : 2 ∣ q
      · have odd : ¬ 2 ∣ q + (b : ℤ) * 1 := by omega
        obtain ⟨t, ha, h, g⟩ := wideMultiple hb lt hc da db (p + (a : ℤ) * 1)
          (q + (b : ℤ) * 1) (r + (c : ℤ) * 1) odd
        exact ⟨t + 2 * (1 : ℤ), shifted ha, shifted h, shifted g⟩
      exact wideMultiple hb lt hc da db p q r eq
    obtain ⟨t, bt, ct⟩ := boundary hb db r
    by_cases h : Meets a p t
    · exact ⟨t, h, bt q, ct⟩
    refine ⟨t + 2, oddShift oa h, ?_, evenShift ec ct⟩
    simpa using shifted (j := 1) (bt (q + (b : ℤ) * 1))
  obtain ⟨t, at', ct⟩ := boundary (hb.trans lt) da r
  by_cases h : Meets b q t
  · exact ⟨t, at' p, h, ct⟩
  refine ⟨t + 2, ?_, oddShift ob h, evenShift ec ct⟩
  simpa using shifted (j := 1) (at' (p + (a : ℤ) * 1))

lemma twoOdd {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ab : a ≠ b)
    (oa : ¬ 2 ∣ a) (ob : ¬ 2 ∣ b) (ec : 2 ∣ c) (p q r : ℤ) :
    ∃ t : ℝ, Meets a p t ∧ Meets b q t ∧ Meets c r t := by
  rcases lt_or_gt_of_ne ab with lt | lt
  · obtain ⟨t, u, v, w⟩ := twoOddOrdered lt ha hc ob oa ec q p r
    exact ⟨t, v, u, w⟩
  exact twoOddOrdered lt hb hc oa ob ec p q r

lemma oneOdd {a b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (oa : ¬ 2 ∣ a) (eb : 2 ∣ b) (ec : 2 ∣ c) (p q r : ℤ) :
    ∃ t : ℝ, Meets a p t ∧ Meets b q t ∧ Meets c r t := by
  obtain ⟨t, u, v⟩ := pair hb hc q r
  by_cases h : Meets a p t
  · exact ⟨t, h, u, v⟩
  exact ⟨t + 2, oddShift oa h, evenShift eb u, evenShift ec v⟩

lemma atOne {a : ℕ} (oa : ¬ 2 ∣ a) (p : ℤ) : Meets a p 1 := by
  have e : (a : ℝ) = 2 * ((a / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show a = 2 * (a / 2) + 1 by omega)
  unfold Meets
  convert edge (↑(a / 2 : ℕ) + p) using 1
  rw [Int.cast_add, Int.cast_natCast]
  linarith

lemma halve {a : ℕ} {t : ℝ} {p : ℤ} (h : Meets a p t) : Meets (2 * a) p (t / 2) := by
  unfold Meets at *
  convert h using 1
  push_cast
  ring

theorem three {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (p q r : ℤ) :
    ∃ t : ℝ, Meets a p t ∧ Meets b q t ∧ Meets c r t := by
  induction a using Nat.strong_induction_on generalizing b c with
  | h a ih =>
    by_cases ea : 2 ∣ a <;> by_cases eb : 2 ∣ b <;> by_cases ec : 2 ∣ c
    · obtain ⟨x, rfl⟩ := ea
      obtain ⟨y, rfl⟩ := eb
      obtain ⟨z, rfl⟩ := ec
      obtain ⟨t, u, v, w⟩ := ih x (by omega) (b := y) (c := z)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨t / 2, halve u, halve v, halve w⟩
    · obtain ⟨t, w, u, v⟩ := oneOdd ha hb ec ea eb r p q
      exact ⟨t, u, v, w⟩
    · obtain ⟨t, v, u, w⟩ := oneOdd ha hc eb ea ec q p r
      exact ⟨t, u, v, w⟩
    · obtain ⟨t, v, w, u⟩ := twoOdd hb hc ha bc eb ec ea q r p
      exact ⟨t, u, v, w⟩
    · exact oneOdd hb hc ea eb ec p q r
    · obtain ⟨t, u, w, v⟩ := twoOdd ha hc hb ac ea ec eb p r q
      exact ⟨t, u, v, w⟩
    · exact twoOdd ha hb hc ab ea eb ec p q r
    · exact ⟨1, atOne ea p, atOne eb q, atOne ec r⟩

lemma common {x y : ℝ} (h : Hit (x - y + 2)) :
    ∃ j : ℤ, Hit (x + j) ∧ Hit (y + j) := by
  obtain ⟨k, l, u⟩ := h
  let z := min (x - 4 * k) y
  let j := ⌈1 - z⌉
  have lo : 1 - z ≤ (j : ℝ) := Int.le_ceil _
  have hi : (j : ℝ) < 1 - z + 1 := Int.ceil_lt_add_one _
  have zx : z ≤ x - 4 * k := min_le_left _ _
  have zy : z ≤ y := min_le_right _ _
  have xz : x - 4 * k - 1 ≤ z := le_min (by linarith) (by linarith)
  have yz : y - 1 ≤ z := le_min (by linarith) (by linarith)
  refine ⟨j, ⟨k, ?_⟩, ⟨0, ?_⟩⟩
  · constructor <;> linarith
  · push_cast
    constructor <;> linarith

lemma turn {a : ℕ} (oa : ¬ 2 ∣ a) {x : ℝ} {j : ℤ} (h : Hit (x + j)) :
    Hit (x + (a : ℝ) * (a * (j : ℝ))) := by
  let u := (a / 2 : ℕ)
  have e : (a : ℝ) = 2 * (u : ℝ) + 1 := by
    exact_mod_cast (show a = 2 * u + 1 by unfold u; omega)
  apply periodic h ((u : ℤ) * (u + (1 : ℤ)) * j)
  push_cast
  rw [e]
  ring

lemma stay {a : ℕ} (d : 4 ∣ a) {t : ℝ} (h : Meets a 0 t) (j : ℤ) :
    Meets a 0 (t + j) := by
  obtain ⟨k, rfl⟩ := d
  apply periodic h ((k : ℤ) * j)
  push_cast
  ring

lemma parallel {a b : ℕ} (oa : ¬ 2 ∣ a) (d : 4 ∣ a - b) (ba : b ≤ a) {t : ℝ}
    (h : Meets (a - b) 1 t) :
    ∃ j : ℤ, Meets a 0 (t + j) ∧ Meets b 0 (t + j) := by
  unfold Meets at h
  rw [Nat.cast_sub ba, sub_mul, Int.cast_one, mul_one] at h
  obtain ⟨j, x, y⟩ := common h
  obtain ⟨k, e⟩ := d
  have rel : (a : ℝ) - b = 4 * (k : ℝ) := by
    rw [← Nat.cast_sub ba]
    exact_mod_cast e
  refine ⟨(a : ℤ) * j, ?_, ?_⟩
  · unfold Meets
    push_cast
    simpa [mul_add] using turn oa x
  · apply periodic (turn oa y) (-((k : ℤ) * a * j))
    push_cast
    linear_combination -(a : ℝ) * (j : ℝ) * rel

lemma opposite {a b : ℕ} (oa : ¬ 2 ∣ a) (d : 4 ∣ a + b) {t : ℝ}
    (h : Meets (a + b) 1 t) :
    ∃ j : ℤ, Meets a 0 (t + j) ∧ Meets b 0 (t + j) := by
  have hd : Hit ((a : ℝ) * t - -(b * t) + 2) := by
    simpa [Meets, add_mul] using h
  obtain ⟨j, x, y⟩ := common hd
  obtain ⟨k, e⟩ := d
  have rel : (a : ℝ) + b = 4 * (k : ℝ) := by exact_mod_cast e
  refine ⟨(a : ℤ) * j, ?_, ?_⟩
  · unfold Meets
    push_cast
    simpa [mul_add] using turn oa x
  · apply periodic (negHit (turn oa y)) ((k : ℤ) * a * j)
    push_cast
    linear_combination (a : ℝ) * (j : ℝ) * rel

open OMA.S_barely_lonely_runners_sum_triple RunnerShift

lemma quarter {v : ℕ} {t : ℝ} (h : Meets v 0 t) :
    1 / (4 : ℝ) ≤ nearestIntDist (v * (t / 4)) := by
  obtain ⟨k, l, u⟩ := h
  push_cast at l u
  let j := round (v * (t / 4))
  change 1 / (4 : ℝ) ≤ |v * (t / 4) - (j : ℝ)|
  rcases le_or_gt j k with le | gt
  · have he : (j : ℝ) ≤ k := by exact_mod_cast le
    exact le_trans (by linarith) (le_abs_self _)
  · have he : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
    exact le_trans (by linarith) (neg_le_abs _)

lemma closeQuarter {v : ℕ} {t : ℝ} (h : Meets v 1 t) :
    nearestIntDist (v * (t / 4)) ≤ 1 / (4 : ℝ) := by
  obtain ⟨k, l, u⟩ := h
  push_cast at l u
  apply (round_le _ k).trans
  exact abs_le.mpr (by constructor <;> linarith)

def Target (far : Bool) (x : ℝ) : Prop :=
  if far then 1 / 4 ≤ nearestIntDist x else nearestIntDist x ≤ 1 / 4

lemma meetTarget {v : ℕ} {t : ℝ} {p : Bool} (h : Meets v (if p then 0 else 1) t) :
    Target p (v * (t / 4)) := by
  cases p
  · exact closeQuarter h
  · exact quarter h

/-- Independently prescribe near or far for each of three distinct speeds. -/
theorem signedThree {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (p q r : Bool) :
    ∃ t : ℝ, Target p (a * t) ∧ Target q (b * t) ∧ Target r (c * t) := by
  obtain ⟨s, x, y, z⟩ := three ha hb hc ab ac bc
    (if p then 0 else 1) (if q then 0 else 1) (if r then 0 else 1)
  exact ⟨s / 4, meetTarget x, meetTarget y, meetTarget z⟩

open Finset

def Free (V : Finset ℕ) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, a ≠ b → a + b ∉ V

def Good (V : Finset ℕ) : Prop := ∃ t : ℝ, ∀ v ∈ V, Meets v 0 t

lemma labelsOfGood {V : Finset ℕ} (pos : ∀ v ∈ V, 0 < v) (h : Good V) : Labels 4 V := by
  obtain ⟨t, h⟩ := h
  exact fromTime (by decide) pos (t / 4) (by intro v hv; norm_num; exact quarter (h v hv))

lemma oneOfFour {a b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (oa : ¬ 2 ∣ a) (eb : 2 ∣ b) (ec : 2 ∣ c) (ed : 2 ∣ d) : Good {a,b,c,d} := by
  obtain ⟨t, u, v, w⟩ := three hb hc hd bc bd cd 0 0 0
  by_cases h : Meets a 0 t
  · exact ⟨t, by simp only [forall_mem_insert, mem_singleton, forall_eq]; exact ⟨h, u, v, w⟩⟩
  refine ⟨t + 2, ?_⟩
  simp only [forall_mem_insert, mem_singleton, forall_eq]
  exact ⟨oddShift oa h, evenShift eb u, evenShift ec v, evenShift ed w⟩

lemma twoOfFourOrdered {a b c d : ℕ} (lt : b < a) (hc : 0 < c) (hd : 0 < d)
    (cd : c ≠ d) (oa : ¬ 2 ∣ a) (ob : ¬ 2 ∣ b) (fc : 4 ∣ c) (fd : 4 ∣ d)
    (free : Free {a,b,c,d}) : Good {a,b,c,d} := by
  have h (v : ℕ) (hv : v ∈ ({a,b,c,d} : Finset ℕ)) (ev : 4 ∣ v) :
      a - b ≠ v ∧ a + b ≠ v := by
    constructor
    · intro eq
      exact free b (by simp) v hv (by omega) (by rw [show b + v = a by omega]; simp)
    · intro eq
      exact free a (by simp) b (by simp) (by omega) (eq.symm ▸ hv)
  obtain ⟨mc, pc⟩ := h c (by simp) fc
  obtain ⟨md, pd⟩ := h d (by simp) fd
  by_cases diff : 4 ∣ a - b
  · obtain ⟨t, e, u, v⟩ := three (Nat.sub_pos_of_lt lt) hc hd mc md cd 1 0 0
    obtain ⟨j, x, y⟩ := parallel oa diff lt.le e
    refine ⟨t + j, ?_⟩
    simp only [forall_mem_insert, mem_singleton, forall_eq]
    exact ⟨x, y, stay fc u j, stay fd v j⟩
  have sum : 4 ∣ a + b := by omega
  obtain ⟨t, e, u, v⟩ := three (by omega) hc hd pc pd cd 1 0 0
  obtain ⟨j, x, y⟩ := opposite oa sum e
  refine ⟨t + j, ?_⟩
  simp only [forall_mem_insert, mem_singleton, forall_eq]
  exact ⟨x, y, stay fc u j, stay fd v j⟩

lemma twoOfFour {a b c d : ℕ} (ab : a ≠ b) (hc : 0 < c) (hd : 0 < d)
    (cd : c ≠ d) (oa : ¬ 2 ∣ a) (ob : ¬ 2 ∣ b) (fc : 4 ∣ c) (fd : 4 ∣ d)
    (free : Free {a,b,c,d}) : Good {a,b,c,d} := by
  rcases lt_or_gt_of_ne ab with lt | lt
  · rw [insert_comm a b] at free ⊢
    exact twoOfFourOrdered lt hc hd cd ob oa fc fd free
  exact twoOfFourOrdered lt hc hd cd oa ob fc fd free

/-- Two odd speeds, exactly one multiple of four, and a fourth speed
which can be odd or twice an odd number. -/
def Pattern (V : Finset ℕ) : Prop :=
  ∃ a b c d : ℕ, V = {a,b,c,d} ∧ ¬ 2 ∣ a ∧ ¬ 2 ∣ b ∧ ¬ 4 ∣ c ∧ 4 ∣ d

lemma normalized {V : Finset ℕ} (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v)
    (free : Free V) {a : ℕ} (ha : a ∈ V) (oa : ¬ 2 ∣ a) (fail : ¬ Good V) :
    Pattern V := by
  obtain ⟨d, hd, fd⟩ : ∃ d ∈ V, 4 ∣ d := by
    by_contra! h
    apply fail
    refine ⟨1, fun v hv => ?_⟩
    have ne := h v hv
    have l : 4 * (v / 4) + 1 ≤ v := by omega
    have u : v ≤ 4 * (v / 4) + 3 := by omega
    refine ⟨↑(v / 4 : ℕ), ?_⟩
    rw [Int.cast_natCast]
    push_cast
    have l' : 4 * ((v / 4 : ℕ) : ℝ) + 1 ≤ v := by exact_mod_cast l
    have u' : (v : ℝ) ≤ 4 * ((v / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast u
    constructor <;> linarith
  have ed : 2 ∣ d := by omega
  have hd' : d ∈ V.erase a := mem_erase.mpr ⟨by omega, hd⟩
  have size : ((V.erase a).erase d).card = 2 := by
    rw [card_erase_of_mem hd', card_erase_of_mem ha, card]
  obtain ⟨b, c, bc, e⟩ := card_eq_two.mp size
  have hb' : b ∈ (V.erase a).erase d := by rw [e]; simp
  have hc' : c ∈ (V.erase a).erase d := by rw [e]; simp
  obtain ⟨bd, hb⟩ := mem_erase.mp hb'
  obtain ⟨cd, hc⟩ := mem_erase.mp hc'
  obtain ⟨ba, mb⟩ := mem_erase.mp hb
  obtain ⟨ca, mc⟩ := mem_erase.mp hc
  have eq : V = {a,b,c,d} := by
    have e' : insert a (insert d ({b,c} : Finset ℕ)) = V := by
      rw [← e, insert_erase hd', insert_erase ha]
    rw [← e', insert_comm d b, Finset.pair_comm d c]
  have eq' : V = {a,c,b,d} := by rw [eq, insert_comm b c]
  by_cases eb : 2 ∣ b
  · by_cases ec : 2 ∣ c
    · exact (fail (eq.symm ▸ oneOfFour (pos b mb) (pos c mc) (pos d hd)
        bc bd cd oa eb ec ed)).elim
    by_cases fb : 4 ∣ b
    · apply False.elim
      apply fail
      rw [eq'] at free ⊢
      exact twoOfFour ca.symm (pos b mb) (pos d hd) bd oa ec fb fd free
    exact ⟨a,c,b,d,eq',oa,ec,fb,fd⟩
  by_cases fc : 4 ∣ c
  · apply False.elim
    apply fail
    rw [eq] at free ⊢
    exact twoOfFour ba.symm (pos c mc) (pos d hd) cd oa eb fc fd free
  exact ⟨a,b,c,d,eq,oa,eb,fc,fd⟩

/-- Dilation does not create a counterexample to the label requirement. -/
lemma doubleLabels {V : Finset ℕ} (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v)
    (h : Labels 4 V) : Labels 4 (V.image (fun v => 2 * v)) := by
  have ne : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := toTime (by decide) ne pos h
  apply fromTime (by decide) _ (t / 2)
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    rw [show ((2 * v : ℕ) : ℝ) * (t / 2) = v * t by push_cast; ring]
    exact ht v hv
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    have := pos v hv
    omega

lemma descend {V : Finset ℕ} (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v)
    (free : Free V) (no : ¬ Labels 4 V) (x : ℕ) (hx : x ∈ V) :
    ∃ k : ℕ, ∃ W : Finset ℕ, V = W.image (fun v => 2 ^ k * v) ∧
      W.card = 4 ∧ (∀ v ∈ W, 0 < v) ∧ Free W ∧ Pattern W ∧ ¬ Labels 4 W := by
  induction x using Nat.strong_induction_on generalizing V with
  | h x ih =>
    by_cases even : ∀ v ∈ V, 2 ∣ v
    · let W := V.image (fun v => v / 2)
      have mem (v : ℕ) (hv : v ∈ W) : 2 * v ∈ V := by
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
        rwa [Nat.mul_div_cancel' (even a ha)]
      have repr : V = W.image (fun v => 2 * v) := by
        ext y
        constructor
        · intro hy
          exact mem_image.mpr ⟨y / 2, mem_image_of_mem _ hy, Nat.mul_div_cancel' (even y hy)⟩
        · intro hy
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
          exact mem v hv
      have size : W.card = 4 := by
        have h := card
        rw [repr, card_image_of_injective _ (fun _ _ e => by omega)] at h
        exact h
      have positive (v : ℕ) (hv : v ∈ W) : 0 < v := by
        have := pos _ (mem v hv)
        omega
      have inheritFree : Free W := by
        intro a ha b hb ab hsum
        apply free _ (mem a ha) _ (mem b hb) (by omega)
        rw [← mul_add]
        exact mem _ hsum
      have bad : ¬ Labels 4 W := fun h => no (repr.symm ▸ doubleLabels size positive h)
      have px := pos x hx
      obtain ⟨k, S, eq, rest⟩ := ih (x / 2) (by omega) size positive inheritFree bad
        (mem_image_of_mem _ hx)
      refine ⟨k + 1, S, ?_, rest⟩
      rw [repr, eq, image_image]
      congr 1
      funext v
      simp only [Function.comp_apply, pow_succ]
      ring
    push Not at even
    obtain ⟨a, ha, oa⟩ := even
    exact ⟨0, V, by simp, card, pos, free,
      normalized card pos free ha oa (fun good => no (labelsOfGood pos good)), no⟩

theorem obstructionFour {V : Finset ℕ} (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v)
    (free : Free V) (no : ¬ Labels 4 V) :
    ∃ k : ℕ, ∃ W : Finset ℕ, V = W.image (fun v => 2 ^ k * v) ∧
      W.card = 4 ∧ (∀ v ∈ W, 0 < v) ∧ Free W ∧ Pattern W ∧ ¬ Labels 4 W := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < V.card by omega)
  exact descend card pos free no x hx

/-- Exact link to the existing parent. Both residual premises will be supplied below. -/
theorem toH1 (small : ∀ W : Finset ℕ, W.card = 4 → (∀ v ∈ W, 0 < v) →
      Free W → Pattern W → Labels 4 W)
    (large : ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ V : Finset ℕ, V.card = n →
      (∀ v ∈ V, 0 < v) → Free V → Labels n V) :
    OMA.R_barely_lonely_runners_sum_triple_R2.H1 := by
  intro n lo hi V card pos free
  by_cases e : n = 4
  · rw [e] at card ⊢
    by_contra no
    obtain ⟨_, W, _, wcard, wpos, wf, pat, bad⟩ := obstructionFour card pos free no
    exact bad (small W wcard wpos wf pat)
  exact large n (by omega) hi V card pos free

end RunnerQuarter

/-!
Four-speed quarter arcs for Yi, Gill, Kim and Bu,
arXiv:2610.40694v3, Conjecture 1.20 (published small-speed range).
Auxiliary auxiliary work on the R2 label problem. Credit: @abishekraom.
-/

namespace RunnerFour
open RunnerQuarter

lemma shortStep (x : ℝ) {e : ℝ} (he : 0 < e) (le : e ≤ 2) :
    ∃ j : ℤ, Hit (x + j * e) := by
  let j := ⌈(1 - x) / e⌉
  have l : 1 - x ≤ j * e := (div_le_iff₀ he).mp (Int.le_ceil _)
  have h : (j : ℝ) - 1 < (1 - x) / e := by
    have h : (j : ℝ) < (1 - x) / e + 1 := Int.ceil_lt_add_one _
    linarith
  have u := (lt_div_iff₀ he).mp h
  refine ⟨j, 0, ?_⟩
  push_cast
  constructor <;> linarith

lemma coset (x y : ℝ) (hy : ∀ i : ℤ, y ≠ 4 * i) :
    ∃ j : ℤ, Hit (x + j * y) := by
  let k := round (y / 4)
  have close : |y / 4 - k| ≤ 1 / (2 : ℝ) := abs_sub_round _
  obtain ⟨l, u⟩ := abs_le.mp close
  rcases lt_or_gt_of_ne (hy k) with lo | hi
  · obtain ⟨j, h⟩ := shortStep x (sub_pos.mpr lo) (by linarith)
    refine ⟨-j, periodic h (-(j * k)) ?_⟩
    push_cast
    ring
  · obtain ⟨j, h⟩ := shortStep x (sub_pos.mpr hi) (by linarith)
    refine ⟨j, periodic h (j * k) ?_⟩
    push_cast
    ring

lemma rotate (x : ℝ) {v d : ℤ} (hd : 0 < d) (nd : ¬ d ∣ v) :
    ∃ j : ℤ, Hit (x + v * (4 * (j : ℝ) / d)) := by
  have pd : (0 : ℝ) < d := by exact_mod_cast hd
  have nz (k : ℤ) : 4 * (v : ℝ) / d ≠ 4 * k := by
    intro h
    apply nd
    refine ⟨k, ?_⟩
    have e : (v : ℝ) = d * (k : ℝ) := by
      field_simp at h
      linarith
    exact_mod_cast e
  obtain ⟨j, h⟩ := coset x _ nz
  refine ⟨j, ?_⟩
  convert h using 1
  ring

lemma centered (v : ℤ) {d : ℤ} (hd : 0 < d) :
    ∃ l : ℤ, 2 * |v - d * l| ≤ d := by
  let l := round ((v : ℝ) / d)
  have p : (0 : ℝ) < d := by exact_mod_cast hd
  have e : |(v : ℝ) / d - l| ≤ 1 / 2 := abs_sub_round _
  obtain ⟨a, b⟩ := abs_le.mp e
  field_simp at a b
  have ub : (2 : ℝ) * |(v : ℝ) - d * (l : ℝ)| ≤ d := by
    rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
    apply abs_le.mpr
    constructor <;> linarith
  exact ⟨l, by exact_mod_cast ub⟩

lemma amplify {w d : ℤ} (pw : 0 < w) (le : 2 * w ≤ d) :
    ∃ h : ℤ, 0 < h ∧ d ≤ 4 * h * w ∧ 2 * h * w ≤ d := by
  let h := d / (2 * w)
  have p : 0 < 2 * w := by omega
  have ph : 1 ≤ h := (Int.le_ediv_iff_mul_le p).mpr (by simpa)
  have l : h * (2 * w) ≤ d := (Int.le_ediv_iff_mul_le p).mp le_rfl
  have u : d < (h + 1) * (2 * w) := (Int.ediv_lt_iff_lt_mul p).mp (by unfold h; omega)
  exact ⟨h, by omega, by nlinarith [mul_le_mul_of_nonneg_right ph pw.le], by linarith⟩

/-- When the multiplier at the Bézout generator is too small, the
second speed must be a multiple of the first modulo the period. -/
lemma smallResidue {P R d g i j l p f r : ℤ}
    (gp : g * p = P) (gd : g * f = d) (bez : P * i + R * j = g)
    (res : d * i - R * l = g * r) : R ∣ d - P * r := by
  refine ⟨f * j + p * l, ?_⟩
  linear_combination p * res - f * bez + (p * i - 1) * gd + (r - f * i) * gp

lemma shortDvd {x R : ℤ} (h : R ∣ x) (l : -R < x) (u : x < R) : x = 0 := by
  rcases lt_trichotomy x 0 with neg | e | pos
  · have := Int.le_of_dvd (neg_pos.mpr neg) (dvd_neg.mpr h)
    omega
  · exact e
  have := Int.le_of_dvd pos h
  omega

lemma largeResidue {P R d g i j l D : ℤ} (pp : 0 < P) (pr : P < R) (pd : 0 < d)
    (dr : d < R) (ne : d ≠ P) (co : d ≠ R - P)
    (pg : 0 < g) (gp : g ∣ P) (gd : g ∣ d) (gr : g ∣ R)
    (bez : P * i + R * j = g) (res : d * i - R * l = D) :
    2 * g ≤ |D| := by
  obtain ⟨r, rh⟩ : g ∣ D := res ▸ dvd_sub (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left gr _)
  obtain ⟨p, hp⟩ := gp
  obtain ⟨f, hf⟩ := gd
  have dv := smallResidue hp.symm hf.symm bez (res.trans rh)
  rcases le_or_gt r (-2) with neg | low
  · exact le_trans (by rw [rh]; nlinarith) (neg_le_abs _)
  rcases le_or_gt 2 r with pos | high
  · exact le_trans (by rw [rh]; nlinarith) (le_abs_self _)
  rcases show r = -1 ∨ r = 0 ∨ r = 1 by omega with e | e | e
  · rw [e, mul_neg_one, sub_neg_eq_add] at dv
    have := shortDvd (dvd_sub dv (dvd_refl R)) (by omega) (by omega)
    omega
  · rw [e, mul_zero, sub_zero] at dv
    exact False.elim (dr.not_ge (Int.le_of_dvd pd dv))
  · rw [e, mul_one] at dv
    have := shortDvd dv (by omega) (by omega)
    omega

lemma hitOfAbs {x : ℝ} {k : ℤ} (a : 1 ≤ |x - 4 * k|) (b : |x - 4 * k| ≤ 3) : Hit x := by
  rcases le_abs.mp a with l | l
  · exact ⟨k, l, (abs_le.mp b).2⟩
  refine ⟨k - 1, ?_⟩
  rw [Int.cast_sub, Int.cast_one]
  constructor <;> linarith [(abs_le.mp b).1]

/-- With 0<P,d<R and d neither P nor its complement, two of the
three phases coincide and the third lies within one quarter of them,
while the independent phase d is far. -/
theorem separate {P R d : ℤ} (pp : 0 < P) (pr : P < R) (pd : 0 < d)
    (dr : d < R) (ne : d ≠ P) (co : d ≠ R - P) :
    ∃ s : ℝ, ∃ k l : ℤ, R * s = 4 * k ∧ |P * s - 4 * l| ≤ 1 ∧ Hit (d * s) := by
  let g : ℤ := P.gcd R
  have pg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left R pp.ne'
  have gp : g ∣ P := Int.gcd_dvd_left _ _
  have gr : g ∣ R := Int.gcd_dvd_right _ _
  have pr' : (0 : ℝ) < R := by exact_mod_cast pp.trans pr
  by_cases gd : g ∣ d
  · let i := P.gcdA R
    let j := P.gcdB R
    have bez : P * i + R * j = g := (Int.gcd_eq_gcd_ab P R).symm
    obtain ⟨l, ub⟩ := centered (d * i) (pp.trans pr)
    let D := d * i - R * l
    have lo : 2 * g ≤ |D| := largeResidue pp pr pd dr ne co pg gp gd gr bez rfl
    obtain ⟨h, ph, low, high⟩ := amplify (show 0 < |D| by omega) ub
    have hi : 4 * h * g ≤ R := by nlinarith
    let s := 4 * (h : ℝ) * i / R
    have eb : (P : ℝ) * i + R * (j : ℝ) = g := by exact_mod_cast bez
    have hp : (0 : ℝ) < h := by exact_mod_cast ph
    have eg : (0 : ℝ) < g := by exact_mod_cast pg
    refine ⟨s, h * i, -(h * j), ?_, ?_, ?_⟩
    · dsimp [s]
      push_cast
      field_simp
    · have e : P * s - 4 * ((-(h * j) : ℤ) : ℝ) = 4 * (h : ℝ) * g / R := by
        dsimp [s]
        push_cast
        rw [← eb]
        field_simp
        ring
      rw [e, abs_of_pos (by positivity)]
      rw [div_le_iff₀ pr', one_mul]
      exact_mod_cast hi
    have e : |d * s - 4 * ((h * l : ℤ) : ℝ)| = 4 * (h : ℝ) * |(D : ℝ)| / R := by
      have ee : d * s - 4 * ((h * l : ℤ) : ℝ) = 4 * (h : ℝ) * D / R := by
        dsimp [s, D]
        push_cast
        field_simp
      rw [ee, abs_div, abs_mul, abs_of_pos pr', abs_of_pos (by positivity : 0 < 4 * (h : ℝ))]
    apply hitOfAbs (k := h * l)
    · rw [e, le_div_iff₀ pr', one_mul]
      exact_mod_cast low
    · rw [e, div_le_iff₀ pr']
      exact_mod_cast (show 4 * h * |D| ≤ 3 * R by linarith)
  · obtain ⟨j, hj⟩ := rotate 0 pg gd
    obtain ⟨a, ha⟩ := gp
    obtain ⟨b, hb⟩ := gr
    have eg : (0 : ℝ) < g := by exact_mod_cast pg
    refine ⟨4 * (j : ℝ) / g, b * j, a * j, ?_, ?_, by simpa using hj⟩
    · rw [hb]
      push_cast
      field_simp
    · have e : (P : ℝ) * (4 * j / (g : ℝ)) = 4 * ((a * j : ℤ) : ℝ) := by
        rw [ha]
        push_cast
        field_simp
      rw [e, sub_self, abs_zero]
      norm_num

lemma sameArc {x y z : ℝ} (xy : x ≤ y) (yz : y ≤ z) (len : z - x ≤ 1) :
    ∃ j : ℤ, Hit (x + j) ∧ Hit (y + j) ∧ Hit (z + j) := by
  let j := ⌈1 - x⌉
  have l : 1 - x ≤ (j : ℝ) := Int.le_ceil _
  have u : (j : ℝ) < 1 - x + 1 := Int.ceil_lt_add_one _
  refine ⟨j, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> push_cast <;> constructor <;> linarith

lemma translate {x : ℤ} (rx : ∃ k : ℤ, x = 4 * k + 1) {s : ℝ} {j : ℤ}
    (h : Hit (x * s + j)) : Hit (x * (s + j)) := by
  obtain ⟨k, rfl⟩ := rx
  apply periodic h (k * j)
  push_cast
  ring

lemma tripleGap {x y z d : ℤ} (xy : x < y) (yz : y < z)
    (rx : ∃ k : ℤ, x = 4 * k + 1) (ry : ∃ k : ℤ, y = 4 * k + 1)
    (rz : ∃ k : ℤ, z = 4 * k + 1) (fd : 4 ∣ d) (pd : 0 < d)
    (ne : d ≠ y - x) (co : d ≠ z - y) :
    ∃ t : ℝ, Hit (x*t) ∧ Hit (y*t) ∧ Hit (z*t) ∧ Hit (d*t) := by
  have step (s : ℝ) (j : ℤ) (a : Hit (x*s+j)) (b : Hit (y*s+j))
      (c : Hit (z*s+j)) (e : Hit (d*s)) :
      ∃ t : ℝ, Hit (x*t) ∧ Hit (y*t) ∧ Hit (z*t) ∧ Hit (d*t) := by
    refine ⟨s+j, translate rx a, translate ry b, translate rz c, ?_⟩
    obtain ⟨m, hm⟩ := fd
    apply periodic e (m*j)
    rw [hm]
    push_cast
    ring
  rcases le_or_gt (z - x) d with le | gt
  · have p : (0 : ℝ) < d := by exact_mod_cast pd
    have l : (x : ℝ) * (1 / d) ≤ y * (1 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast xy.le) (by positivity)
    have u : (y : ℝ) * (1 / d) ≤ z * (1 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast yz.le) (by positivity)
    have len : (z : ℝ) * (1 / d) - x * (1 / (d : ℝ)) ≤ 1 := by
      rw [← sub_mul, mul_one_div, div_le_iff₀ p, one_mul]
      exact_mod_cast le
    obtain ⟨j,a,b,c⟩ := sameArc l u len
    apply step _ j a b c
    rw [mul_one_div_cancel p.ne']
    exact ⟨0, by norm_num⟩
  obtain ⟨s,k,l,e,h,good⟩ := separate (P := y - x) (R := z - x)
    (by omega) (by omega) pd gt ne (by omega)
  push_cast at e h
  have diff : Hit ((y : ℝ) * s - x * s + 2) := by
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact ⟨l, by constructor <;> linarith⟩
  obtain ⟨j,b,a⟩ := common diff
  apply step s j a b _ good
  apply periodic a k
  linarith


def Signed (a : ℕ) (x : ℤ) : Prop := x = a ∨ x = -(a : ℤ)

lemma signOdd {a : ℕ} (oa : ¬ 2 ∣ a) :
    ∃ x : ℤ, Signed a x ∧ ∃ k : ℤ, x = 4 * k + 1 := by
  by_cases h : 4 ∣ (a : ℤ) - 1
  · obtain ⟨k, hk⟩ := h
    exact ⟨a, Or.inl rfl, k, by omega⟩
  obtain ⟨k, hk⟩ : 4 ∣ -(a : ℤ) - 1 := by omega
  exact ⟨-(a : ℤ), Or.inr rfl, k, by omega⟩

lemma unSign {a : ℕ} {x : ℤ} {s : ℝ} (hx : Signed a x) (h : Hit (x*s)) :
    Meets a 0 s := by
  unfold Meets
  rcases hx with rfl | rfl
  · simpa using h
  · simpa using negHit h

lemma noRelation {V : Finset ℕ} (free : Free V) {a b d : ℕ} (ha : a ∈ V)
    (hb : b ∈ V) (hd : d ∈ V) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    a + b ≠ d ∧ a + d ≠ b ∧ b + d ≠ a := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun e => free a ha b hb ab (e.symm ▸ hd)
  · exact fun e => free a ha d hd ad (e.symm ▸ hb)
  · exact fun e => free b hb d hd bd (e.symm ▸ ha)

lemma sortThree {x y z : ℤ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ u v w : ℤ, u < v ∧ v < w ∧
      ∀ t : ℤ, (t = u ∨ t = v ∨ t = w) ↔ (t = x ∨ t = y ∨ t = z) := by
  rcases show (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) by omega with
      h | h | h | h | h | h
  · exact ⟨x,y,z,h.1,h.2,fun _ => Iff.rfl⟩
  · exact ⟨x,z,y,h.1,h.2,by grind⟩
  · exact ⟨y,x,z,h.1,h.2,by grind⟩
  · exact ⟨y,z,x,h.1,h.2,by grind⟩
  · exact ⟨z,x,y,h.1,h.2,by grind⟩
  · exact ⟨z,y,x,h.1,h.2,by grind⟩

lemma signedPair {a b d : ℕ} {x y : ℤ} (sx : Signed a x) (sy : Signed b y)
    (ab : a ≠ b) (pd : 0 < d) (rel : a + b ≠ d ∧ a + d ≠ b ∧ b + d ≠ a) :
    x ≠ y ∧ (d : ℤ) ≠ y - x ∧ (d : ℤ) ≠ x - y := by
  unfold Signed at sx sy
  omega

theorem threeOdd {a b c d : ℕ}
    (oa : ¬ 2 ∣ a) (ob : ¬ 2 ∣ b) (oc : ¬ 2 ∣ c) (fd : 4 ∣ d) (pd : 0 < d)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (free : Free {a,b,c,d}) :
    Good {a,b,c,d} := by
  have rel (i j : ℕ) (hi : i ∈ ({a,b,c,d} : Finset ℕ)) (hj : j ∈ ({a,b,c,d} : Finset ℕ))
      (ij : i ≠ j) (id : i ≠ d) (jd : j ≠ d) :=
    noRelation free hi hj (show d ∈ ({a,b,c,d} : Finset ℕ) by simp) ij id jd
  have r₁ := rel a b (by simp) (by simp) ab (by omega) (by omega)
  have r₂ := rel a c (by simp) (by simp) ac (by omega) (by omega)
  have r₃ := rel b c (by simp) (by simp) bc (by omega) (by omega)
  obtain ⟨x, sx, rx⟩ := signOdd oa
  obtain ⟨y, sy, ry⟩ := signOdd ob
  obtain ⟨z, sz, rz⟩ := signOdd oc
  obtain ⟨xy,yx₁,xy₁⟩ := signedPair sx sy ab pd r₁
  obtain ⟨xz,zx₁,xz₁⟩ := signedPair sx sz ac pd r₂
  obtain ⟨yz,zy₁,yz₁⟩ := signedPair sy sz bc pd r₃
  obtain ⟨u,v,w,uv,vw,perm⟩ := sortThree xy xz yz
  have um := (perm u).mp (Or.inl rfl)
  have vm := (perm v).mp (Or.inr (Or.inl rfl))
  have wm := (perm w).mp (Or.inr (Or.inr rfl))
  have residue (i : ℤ) (h : i = x ∨ i = y ∨ i = z) : ∃ k : ℤ, i = 4 * k + 1 := by
    rcases h with rfl | rfl | rfl <;> assumption
  have gap' (i j : ℤ) (hi : i = x ∨ i = y ∨ i = z) (hj : j = x ∨ j = y ∨ j = z) :
      (d : ℤ) ≠ j - i := by
    have nz : (d : ℤ) ≠ 0 := by exact_mod_cast pd.ne'
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | assumption | simpa only [sub_self] using nz
  obtain ⟨t, p, q, r, e⟩ := tripleGap uv vw (residue _ um) (residue _ vm)
    (residue _ wm) (by exact_mod_cast fd : (4 : ℤ) ∣ d) (by exact_mod_cast pd)
    (gap' _ _ um vm) (gap' _ _ vm wm)
  have hits (i : ℤ) (hi : i = x ∨ i = y ∨ i = z) : Hit (i * t) := by
    rcases (perm i).mpr hi with rfl | rfl | rfl <;> assumption
  refine ⟨t, ?_⟩
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  exact ⟨unSign sx (hits x (by simp)), unSign sy (hits y (by simp)),
    unSign sz (hits z (by simp)), unSign (Or.inl rfl) e⟩

end RunnerFour

/-! Auxiliary four-speed analysis for Yi, Gill, Kim and Bu, arXiv:2610.40694v3,
Conjecture 1.20. Credit: @abishekraom. -/

namespace RunnerFour
open RunnerQuarter

def Aligned (x y : ℝ) : Prop :=
  ∃ k : ℤ, ∀ l : ℤ, |x - y - 4 * k| ≤ |x + y - 2 * l|

lemma alignFlip {x y : ℝ} (ok : Aligned x y) (hx : ¬ Hit x) : Hit (y + 2) := by
  by_contra hy
  obtain ⟨i, hi⟩ := gap hx
  obtain ⟨j, hj⟩ := gap hy
  obtain ⟨l, u⟩ := abs_lt.mp hi
  obtain ⟨l', u'⟩ := abs_lt.mp hj
  obtain ⟨k, hk⟩ := ok
  specialize hk (2*i+2*j-1)
  push_cast at hk
  rcases le_or_gt k (i-j) with le | lt
  · have e : (k : ℝ) ≤ i - (j : ℝ) := by exact_mod_cast le
    have h := (le_abs_self _).trans hk
    rcases le_abs.mp h with h | h <;> linarith
  · have e : (i : ℝ) - j + 1 ≤ k := by exact_mod_cast (show i-j+1 ≤ k by omega)
    have h := (neg_le_abs _).trans hk
    rcases le_abs.mp h with h | h <;> linarith

lemma both {x y : ℝ} (ok : Aligned x y) :
    (Hit x ∧ Hit y) ∨ (Hit (x+2) ∧ Hit (y+2)) := by
  by_cases hx : Hit x
  · by_cases hy : Hit y
    · exact Or.inl ⟨hx, hy⟩
    have rev : Aligned y x := by
      obtain ⟨k, h⟩ := ok
      refine ⟨-k, fun l => ?_⟩
      rw [Int.cast_neg, show y - x - 4 * -(k : ℝ) = -(x - y - 4 * k) by ring,
        abs_neg, add_comm y x]
      exact h l
    exact Or.inr ⟨alignFlip rev hy, flip hy⟩
  exact Or.inr ⟨flip hx, alignFlip ok hx⟩

def Safe (A B : ℕ) (s : ℝ) : Prop :=
  ∃ k : ℤ, ∀ l : ℤ, |B * s - 4 * k| ≤ |A * s - 2 * l|

lemma safeTurn {A B : ℕ} (ea : 2 ∣ A) (fb : 4 ∣ B) {s : ℝ} (h : Safe A B s) :
    Safe A B (s+1) := by
  obtain ⟨a, rfl⟩ := ea
  obtain ⟨b, rfl⟩ := fb
  obtain ⟨k, hk⟩ := h
  refine ⟨k+b, fun l => ?_⟩
  specialize hk (l-a)
  push_cast at hk ⊢
  convert hk using 2 <;> ring_nf

lemma turnEven {c : ℕ} (ec : 2 ∣ c) (nc : ¬ 4 ∣ c) {s : ℝ} (h : ¬ Hit (c*s)) :
    Hit (c*(s+1)) := by
  have e : (c : ℝ) = 4 * ((c / 4 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show c = 4 * (c / 4) + 2 by omega)
  apply periodic (flip h) (↑(c / 4 : ℕ) : ℤ)
  rw [Int.cast_natCast]
  linarith

lemma addTwo {a : ℕ} (oa : ¬ 2 ∣ a) {s : ℝ} (h : Hit (a*s+2)) : Meets a 0 (s+2) := by
  have e : (a : ℝ) = 2 * ((a / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show a = 2 * (a / 2) + 1 by omega)
  apply periodic h (↑(a / 2 : ℕ) : ℤ)
  rw [Int.cast_natCast, Int.cast_zero]
  linarith

lemma alignGood {a b c d : ℕ} (oa : ¬ 2 ∣ a) (ob : ¬ 2 ∣ b)
    (ec : 2 ∣ c) (ed : 2 ∣ d) {s : ℝ} (hc : Hit (c*s)) (hd : Hit (d*s))
    (h : Aligned (a*s) (b*s) ∨ Aligned (a*s) (-(b*s))) : Good {a,b,c,d} := by
  have cases' : (Hit (a*s) ∧ Hit (b*s)) ∨ (Hit (a*s+2) ∧ Hit (b*s+2)) := by
    rcases h with h | h
    · exact both h
    rcases both h with ⟨x,y⟩ | ⟨x,y⟩
    · exact Or.inl ⟨x, by simpa using negHit y⟩
    · exact Or.inr ⟨x, periodic (negHit y) 1 (by push_cast; ring)⟩
  have mc : Meets c 0 s := by simpa [Meets] using hc
  have md : Meets d 0 s := by simpa [Meets] using hd
  rcases cases' with ⟨x,y⟩ | ⟨x,y⟩
  · refine ⟨s, ?_⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨by simpa [Meets] using x, by simpa [Meets] using y, mc, md⟩
  · refine ⟨s+2, ?_⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨addTwo oa x, addTwo ob y, evenShift ec mc, evenShift ed md⟩

lemma safeGood {a b c d A B : ℕ} (ba : b < a) (oa : ¬ 2 ∣ a) (ob : ¬ 2 ∣ b)
    (ec : 2 ∣ c) (nc : ¬ 4 ∣ c) (fd : 4 ∣ d)
    (ea : 2 ∣ A) (fb : 4 ∣ B)
    (defs : (A = a+b ∧ B = a-b) ∨ (A = a-b ∧ B = a+b))
    {s : ℝ} (hd : Hit (d*s)) (h : Safe A B s) : Good {a,b,c,d} := by
  have done (t : ℝ) (d' : Hit (d*t)) (c' : Hit (c*t)) (ok : Safe A B t) :
      Good {a,b,c,d} := by
    apply alignGood oa ob ec (by omega) c' d'
    unfold Safe at ok
    rcases defs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · left
      simpa only [Aligned, Nat.cast_add, Nat.cast_sub ba.le, sub_mul, add_mul] using ok
    · right
      simpa only [Aligned, Nat.cast_add, Nat.cast_sub ba.le, sub_mul, add_mul,
        sub_neg_eq_add, ← sub_eq_add_neg] using ok
  by_cases h' : Hit (c*s)
  · exact done s hd h' h
  apply done (s+1) _ (turnEven ec nc h') (safeTurn ea fb h)
  obtain ⟨k, e⟩ := fd
  apply periodic hd k
  rw [e]
  push_cast
  ring

end RunnerFour

/-! Auxiliary four-speed work on arXiv:2610.40694v3, Conjecture 1.20.
Credit: @abishekraom. -/

namespace RunnerFour
open RunnerQuarter

lemma centerBetween {x y : ℝ} (h : x + 4 ≤ y) :
    ∃ j : ℤ, x ≤ 4 * j + 2 ∧ 4 * (j : ℝ) + 2 ≤ y := by
  let j := ⌈(x-2)/4⌉
  have lo : (x-2)/4 ≤ (j : ℝ) := Int.le_ceil _
  have hi : (j : ℝ) < (x-2)/4 + 1 := Int.ceil_lt_add_one _
  exact ⟨j, by linarith, by linarith⟩

lemma centerCase {m k : ℕ} (hm : 2 ≤ m) (hk : 4 * m - 1 ≤ k) :
    ∃ j : ℤ, (k : ℝ) / m ≤ 4 * j + 2 ∧ 4 * (j : ℝ) + 2 ≤ k ∧
      4 * (j : ℝ) + 2 ≤ 3 * (k : ℝ) / m := by
  by_cases small : m = 2 ∧ k = 7
  · obtain ⟨rfl, rfl⟩ := small
    exact ⟨1, by norm_num⟩
  have gap : k + 4 * m ≤ k * m := by
    by_cases e : m = 2
    · subst m
      omega
    have h : 3 ≤ m := by omega
    nlinarith [show 2 * m ≤ k by omega]
  have pm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have g : (k : ℝ) + 4 * m ≤ k * (m : ℝ) := by exact_mod_cast gap
  have b : (2 : ℝ) * m ≤ k := by exact_mod_cast (show 2 * m ≤ k by omega)
  have h : (k : ℝ) / m + 4 ≤ min (k : ℝ) (3 * (k : ℝ) / m) := by
    apply le_min
    · field_simp
      linarith
    · field_simp
      linarith
  obtain ⟨j, l, u⟩ := centerBetween h
  exact ⟨j,l,le_min_iff.mp u⟩

lemma scaleChoice {m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k) :
    ∃ u : ℝ, Hit (m * u) ∧ ∀ l : ℤ, 2 * |u| ≤ |k * u - 4 * l| := by
  have pm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have pk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  by_cases small : k + 2 ≤ 4 * m
  · refine ⟨1 / (m : ℝ), ?_, fun l => ?_⟩
    · rw [mul_one_div_cancel pm.ne']
      exact ⟨0, by norm_num⟩
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]
    rcases le_or_gt l 0 with le | gt
    · have hn : (l : ℝ) ≤ 0 := by exact_mod_cast le
      have a : (3 : ℝ) ≤ k := by exact_mod_cast hk
      apply le_trans _ (le_abs_self _)
      field_simp
      nlinarith
    · have hn : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
      have a : (k : ℝ) + 2 ≤ 4 * m := by exact_mod_cast small
      apply le_trans _ (neg_le_abs _)
      field_simp
      nlinarith
  obtain ⟨j, l, u, v⟩ := centerCase hm (k := k) (by omega)
  let x := (4 * (j : ℝ) + 2) / k
  have px : 0 < x := div_pos ((div_pos pk pm).trans_le l) pk
  have mx : 1 ≤ m * x ∧ m * x ≤ 3 := by
    rw [div_le_iff₀ pm] at l
    rw [le_div_iff₀ pm] at v
    dsimp [x]
    constructor <;> field_simp <;> linarith
  refine ⟨x, ⟨0, by simpa using mx⟩, fun i => ?_⟩
  have one : x ≤ 1 := (div_le_iff₀ pk).mpr (by simpa)
  have e : (k : ℝ) * x = 4 * j + 2 := mul_div_cancel₀ _ pk.ne'
  rw [abs_of_pos px, e]
  rcases le_or_gt i j with le | gt
  · have h : (i : ℝ) ≤ j := by exact_mod_cast le
    exact le_trans (by linarith) (le_abs_self _)
  · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
    exact le_trans (by linarith) (neg_le_abs _)

lemma hitLower {x : ℝ} (hx : Hit x) (l : ℤ) : 1 ≤ |x - 4 * l| := by
  obtain ⟨j, lo, hi⟩ := hx
  rcases le_or_gt l j with le | gt
  · have h : (l : ℝ) ≤ j := by exact_mod_cast le
    exact le_trans (by linarith) (le_abs_self _)
  · have h : (j : ℝ) + 1 ≤ l := by exact_mod_cast (show j + 1 ≤ l by omega)
    exact le_trans (by linarith) (neg_le_abs _)

lemma scaleSafe {A B d m k : ℕ} (pb : 0 < B) (hm : 2 ≤ m) (hk : 3 ≤ k)
    (db : d = m * B) (ab : 2 * A = k * B) : ∃ s : ℝ, Hit (d*s) ∧ Safe A B s := by
  obtain ⟨u, hu, ok⟩ := scaleChoice hm hk
  have b : (0 : ℝ) < B := by exact_mod_cast pb
  have e : (2 : ℝ) * A = k * (B : ℝ) := by exact_mod_cast ab
  refine ⟨u / B, ?_, 0, fun l => ?_⟩
  · rw [db]
    push_cast
    rwa [mul_assoc, mul_div_cancel₀ _ b.ne']
  rw [Int.cast_zero, mul_zero, sub_zero, mul_div_cancel₀ _ b.ne']
  have eq : (k : ℝ) * u - 4 * l = 2 * (A * (u / B) - 2 * l) := by
    field_simp
    linear_combination -u * e
  specialize ok l
  rw [eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ok
  linarith

/-- The only remaining obstruction to this sufficient alignment test
is the ratio B = 2A with B dividing d. -/
theorem safeOrRatio {A B d : ℕ} (pa : 0 < A) (pb : 0 < B) (pd : 0 < d)
    (na : ¬ 4 ∣ A) (fb : 4 ∣ B) (bd : B ≠ d) :
    (∃ s : ℝ, Hit (d*s) ∧ Safe A B s) ∨ (2 * A = B ∧ 2 * B ≤ d ∧ B ∣ d) := by
  have b : (0 : ℝ) < B := by exact_mod_cast pb
  have d' : (0 : ℝ) < d := by exact_mod_cast pd
  by_cases dv : B ∣ d
  · obtain ⟨m, em⟩ := dv
    have hm : 2 ≤ m := by
      by_contra! bad
      rcases show m = 0 ∨ m = 1 by omega with e | e <;> simp [e] at em <;> omega
    have db : 2 * B ≤ d := by nlinarith
    by_cases da : B ∣ 2 * A
    · obtain ⟨k, ek⟩ := da
      rcases eq_or_ne k 1 with rfl | ne
      · right
        exact ⟨by simpa using ek, db, ⟨m, em⟩⟩
      have hk : 3 ≤ k := by
        by_contra! lt
        rcases show k = 0 ∨ k = 2 by omega with e | e
        · rw [e, mul_zero] at ek
          omega
        · rw [e] at ek
          omega
      exact Or.inl (scaleSafe pb hm hk (by rw [em, mul_comm]) (by rw [ek, mul_comm]))
    have nd : ¬ (B : ℤ) ∣ ((2 * A : ℕ) : ℤ) := by exact_mod_cast da
    obtain ⟨j, h⟩ := rotate ((2 * A : ℝ) / d) (by exact_mod_cast pb) nd
    push_cast at h
    let s := 1 / (d : ℝ) + 4 * (j : ℝ) / B
    have e : (d : ℝ) * s = 1 + 4 * ((m * j : ℤ) : ℝ) := by
      have dt : (d : ℝ) = B * (m : ℝ) := by exact_mod_cast em
      dsimp [s]
      rw [mul_add, mul_one_div_cancel d'.ne', dt]
      push_cast
      field_simp
    left
    refine ⟨s, periodic (x := 1) ⟨0, by norm_num⟩ (m * j) e, j, fun l => ?_⟩
    have v : Hit (2 * A * s) := by simpa only [s, mul_add, mul_one_div] using h
    have lwr := hitLower v l
    rw [show (2 : ℝ)*A*s-4*l = 2*(A*s-2*l) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at lwr
    have bound : (2 : ℝ) * (B / (d : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ d', one_mul]
      exact_mod_cast db
    have eq : (B : ℝ)*s-4*j = B/(d : ℝ) := by
      dsimp [s]
      rw [mul_add, mul_div_cancel₀ _ b.ne', add_sub_cancel_right, mul_one_div]
    rw [eq, abs_of_pos (by positivity)]
    linarith
  have nd : ¬ (B : ℤ) ∣ (d : ℤ) := by exact_mod_cast dv
  obtain ⟨j,h⟩ := rotate 0 (by exact_mod_cast pb) nd
  push_cast at h
  left
  refine ⟨4 * j / (B : ℝ), by simpa using h, j, fun l => ?_⟩
  rw [mul_div_cancel₀ _ b.ne', sub_self, abs_zero]
  exact abs_nonneg _

end RunnerFour

/-! Auxiliary elementary four-speed argument for the published small-speed
range of Yi, Gill, Kim and Bu, arXiv:2610.40694v3. Credit: @abishekraom. -/

namespace RunnerFour
open RunnerQuarter

lemma shortOrdered {a b : ℕ} (ha : 6 ≤ a) (ab : a ≤ b) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1/3 ∧ Hit (a*u) ∧ Hit (b*u) := by
  have l : (6 : ℝ) ≤ a := by exact_mod_cast ha
  have g : (a : ℝ) ≤ b := by exact_mod_cast ab
  have pa : (0 : ℝ) < a := by linarith
  have pb : (0 : ℝ) < b := by linarith
  by_cases small : (b : ℝ) ≤ 12
  · exact ⟨1/4, by norm_num, by norm_num, ⟨0, by push_cast; constructor <;> linarith⟩,
      ⟨0, by push_cast; constructor <;> linarith⟩⟩
  have left : 1 / (a : ℝ) ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) l
  have right : 2 / (b : ℝ) ≤ 1/6 := by
    rw [div_le_iff₀ pb]
    linarith
  by_cases good : Hit (b * (1 / (a : ℝ)))
  · refine ⟨1/a, by positivity, by linarith, ?_, good⟩
    rw [mul_one_div_cancel pa.ne']
    exact ⟨0, by norm_num⟩
  refine ⟨1/(a : ℝ)+2/(b : ℝ), by positivity, by linarith, ?_, ?_⟩
  · rw [mul_add, mul_one_div_cancel pa.ne']
    have bd := mul_le_mul_of_nonneg_right g (show (0 : ℝ) ≤ 2/b by positivity)
    rw [mul_div_cancel₀ _ pb.ne'] at bd
    exact ⟨0, by push_cast; constructor <;> linarith [show (0 : ℝ) ≤ a * (2/(b : ℝ)) by positivity]⟩
  · rw [mul_add, mul_div_cancel₀ _ pb.ne']
    exact flip good

lemma shortBoth {a b : ℕ} (ha : 6 ≤ a) (hb : 6 ≤ b) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1/3 ∧ Hit (a*u) ∧ Hit (b*u) := by
  rcases le_total a b with ab | ba
  · exact shortOrdered ha ab
  obtain ⟨u,l,h,x,y⟩ := shortOrdered hb ba
  exact ⟨u,l,h,y,x⟩

lemma lifted {v a m : ℕ} (ha : 0 < a) (eq : v = a*m) (em : 2 ∣ m)
    {u : ℝ} (h : Hit (m*u)) (j : ℤ) :
    Hit (v * ((2+u)/a + 4*(j : ℝ)/a)) := by
  obtain ⟨k, rfl⟩ := em
  have p : (0 : ℝ) < a := by exact_mod_cast ha
  apply periodic h ((k : ℤ) + 2 * k * j)
  rw [eq]
  push_cast
  field_simp
  ring

lemma ratio {a c d : ℕ} (pa : 0 < a) (pc : 0 < c) (oa : ¬ 2 ∣ a)
    (ec : 2 ∣ c) (nc : ¬ 4 ∣ c) (ne : c ≠ 2*a) (dv : 4*a ∣ d) (big : 2*(4*a) ≤ d) :
    ∃ s : ℝ, Hit (a*s) ∧ Hit ((3*a : ℕ)*s) ∧ Hit (c*s) ∧ Hit (d*s) := by
  obtain ⟨m, hm⟩ := dv
  have ed : d = a * (4*m) := by rw [hm]; ring
  have gm : 6 ≤ 4*m := by
    have h : 2 ≤ m := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*a by omega)
      rw [mul_comm (4*a) 2, ← hm]
      exact big
    omega
  have p : (0 : ℝ) < a := by exact_mod_cast pa
  have choose : ∃ u : ℝ, ∃ j : ℤ, 0 ≤ u ∧ u ≤ 1/3 ∧ Hit ((4*m : ℕ)*u) ∧
      Hit (c * ((2+u)/a + 4*(j : ℝ)/a)) := by
    by_cases ac : a ∣ c
    · obtain ⟨n, hn⟩ := ac
      have en : 2 ∣ n := (Nat.prime_two.dvd_mul.mp (hn ▸ ec : 2 ∣ a*n)).resolve_left oa
      have nf : ¬ 4 ∣ n := fun h => nc (hn.symm ▸ dvd_mul_of_dvd_right h a)
      have pn : 0 < n := Nat.pos_of_mul_pos_left (hn ▸ pc : 0 < a*n)
      have gn : 6 ≤ n := by
        have two : n ≠ 2 := by intro e; apply ne; rw [hn, e, mul_comm]
        omega
      obtain ⟨u,l,h,good,g⟩ := shortBoth gm gn
      exact ⟨u,0,l,h,good,lifted pa hn en g 0⟩
    let u := 1 / ((4*m : ℕ) : ℝ)
    have positive : (6 : ℝ) ≤ ((4*m : ℕ) : ℝ) := by exact_mod_cast gm
    have pm : (0 : ℝ) < ((4*m : ℕ) : ℝ) := by linarith
    have nd : ¬ (a : ℤ) ∣ (c : ℤ) := by exact_mod_cast ac
    obtain ⟨j,h⟩ := rotate (c * ((2+u)/a)) (by exact_mod_cast pa) nd
    refine ⟨u,j,by unfold u; positivity, ?_, ?_, ?_⟩
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · unfold u
      rw [mul_one_div_cancel pm.ne']
      exact ⟨0, by norm_num⟩
    · rw [mul_add]
      simpa using h
  obtain ⟨u,j,l,h,x,y⟩ := choose
  let s := (2+u)/a + 4*(j : ℝ)/a
  have phase : (a : ℝ)*s = 2+u + 4*j := by
    dsimp [s]
    rw [mul_add, mul_div_cancel₀ _ p.ne', mul_div_cancel₀ _ p.ne']
  refine ⟨s, periodic (x := 2+u) ⟨0, by push_cast; constructor <;> linarith⟩ j phase,
    ?_, y, lifted pa ed (by omega) x j⟩
  refine ⟨1+3*j, ?_⟩
  push_cast
  rw [mul_assoc, phase]
  constructor <;> linarith

lemma mixedOrdered {a b c d : ℕ} (ba : b < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d)
    (oa : ¬ 2 ∣ a) (ob : ¬ 2 ∣ b) (ec : 2 ∣ c) (nc : ¬ 4 ∣ c)
    (fd : 4 ∣ d) (free : Free {a,b,c,d}) : Good {a,b,c,d} := by
  have rel := noRelation free (a := a) (b := b) (d := d) (by simp) (by simp) (by simp)
    (by omega) (by omega) (by omega)
  obtain ⟨A,B,defs,ea,na,fb⟩ : ∃ A B : ℕ,
      ((A = a+b ∧ B = a-b) ∨ (A = a-b ∧ B = a+b)) ∧ 2 ∣ A ∧ ¬ 4 ∣ A ∧ 4 ∣ B := by
    by_cases e : 4 ∣ a-b
    · exact ⟨a+b,a-b, Or.inl ⟨rfl,rfl⟩, by omega, by omega, e⟩
    exact ⟨a-b,a+b, Or.inr ⟨rfl,rfl⟩, by omega, e, by omega⟩
  rcases safeOrRatio (by omega : 0 < A) (by omega : 0 < B) pd na fb (by omega)
      with ⟨s,h,ok⟩ | ⟨eq, big, dv⟩
  · exact safeGood ba oa ob ec nc fd ea fb defs h ok
  have ab : a = 3*b := by omega
  have be : B = 4*b := by omega
  have ne : c ≠ 2*b := by
    intro h
    exact free b (by simp) c (by simp) (by omega) (by rw [show b+c=a by omega]; simp)
  rw [be] at big dv
  obtain ⟨s,x,y,z,w⟩ := ratio pb pc ob ec nc ne dv big
  refine ⟨s, ?_⟩
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  rw [ab]
  simpa only [Meets, Int.cast_zero, mul_zero, add_zero] using And.intro y (And.intro x (And.intro z w))

lemma patternGood {V : Finset ℕ} (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v)
    (free : Free V) (pat : Pattern V) : Good V := by
  obtain ⟨a,b,c,d,rfl,oa,ob,nc,fd⟩ := pat
  have pa := pos a (by simp)
  have pb := pos b (by simp)
  have pc := pos c (by simp)
  have pd := pos d (by simp)
  have ab : a ≠ b := by
    rintro rfl
    simp only [Finset.insert_idem] at card
    have h := Finset.card_insert_le a ({c,d} : Finset ℕ)
    have g := Finset.card_insert_le c ({d} : Finset ℕ)
    rw [Finset.card_singleton] at g
    omega
  by_cases ec : 2 ∣ c
  · rcases lt_or_gt_of_ne ab with lt | lt
    · rw [Finset.insert_comm a b] at free ⊢
      exact mixedOrdered lt pa pc pd ob oa ec nc fd free
    exact mixedOrdered lt pb pc pd oa ob ec nc fd free
  have ac : a ≠ c := by
    rintro rfl
    rw [Finset.insert_comm a b, Finset.insert_idem] at card
    have h := Finset.card_insert_le b ({a,d} : Finset ℕ)
    have g := Finset.card_insert_le a ({d} : Finset ℕ)
    rw [Finset.card_singleton] at g
    omega
  have bc : b ≠ c := by
    rintro rfl
    rw [Finset.insert_idem] at card
    have h := Finset.card_insert_le a ({b,d} : Finset ℕ)
    have g := Finset.card_insert_le b ({d} : Finset ℕ)
    rw [Finset.card_singleton] at g
    omega
  exact threeOdd oa ob ec fd pd ab ac bc free

open RunnerShift OMA.R_barely_lonely_runners_sum_triple_R2

/-- The four-speed instance of the merged R2.H1 integer-label problem. -/
theorem four (V : Finset ℕ) (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v)
    (free : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → a + b ∉ V) :
    ∃ k : ℕ → ℕ, (∀ a ∈ V, k a < a) ∧
      ∀ a ∈ V, ∀ b ∈ V, (4 * k a + 1) * b + a ≤ 4 * (k b + 1) * a := by
  by_contra no
  obtain ⟨_,W,_,size,p,f,pat,bad⟩ := obstructionFour card pos free no
  exact bad (labelsOfGood p (patternGood size p f pat))

theorem fourML (V : Finset ℕ) (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v) (free : Free V) :
    1 / (4 : ℝ) ≤ OMA.S_barely_lonely_runners_sum_triple.ML V := by
  obtain ⟨k,_,pair⟩ := four V card pos free
  have ne := Finset.card_pos.mp (show 0 < V.card by omega)
  exact_mod_cast realize ne pos (by decide : 0 < 4) k pair

def FiveToSeven : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ V : Finset ℕ, V.card = n →
    (∀ v ∈ V, 0 < v) → Free V → Labels n V

theorem smallStep (h : FiveToSeven) : H1 :=
  toH1 (fun W card pos free _ => four W card pos free) h

end RunnerFour

/-! Modular projection and a rounding margin for the five-speed case and
the induction on cardinality in Yi, Gill, Kim and Bu, arXiv:2610.40694v3,
Conjecture 1.20. Supporting work. Credit: @abishekraom. -/

namespace RunnerGrid
open OMA.S_barely_lonely_runners_sum_triple RunnerShift RunnerQuarter RunnerFour Finset

lemma few (W : Finset ℕ) (size : W.card ≤ 3) (pos : ∀ v ∈ W, 0 < v) :
    ∃ t : ℝ, ∀ v ∈ W, 1/4 ≤ nearestIntDist (v*t) := by
  let U := W ∪ ({1,2,3} : Finset ℕ)
  have inc : W ⊆ U := subset_union_left
  have big : 3 ≤ U.card := le_trans (by decide : 3 ≤ ({1,2,3} : Finset ℕ).card)
    (card_le_card subset_union_right)
  obtain ⟨S, ws, su, sz⟩ := exists_subsuperset_card_eq inc size big
  have ok (v : ℕ) (hv : v ∈ S) : 0 < v := by
    rcases mem_union.mp (su hv) with h | h
    · exact pos v h
    simp only [mem_insert, mem_singleton] at h
    omega
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp sz
  subst S
  obtain ⟨t,h,k,l⟩ := signedThree (ok a (by simp)) (ok b (by simp)) (ok c (by simp))
    ab ac bc true true true
  refine ⟨t, fun v hv => ?_⟩
  have m := ws hv
  simp only [mem_insert, mem_singleton] at m
  rcases m with rfl | rfl | rfl
  · exact h
  · exact k
  · exact l

def Below (n : ℕ) : Prop :=
  ∀ W : Finset ℕ, 4 ≤ W.card → W.card < n → (∀ v ∈ W, 0 < v) →
    Free W → Labels W.card W

lemma prior (n : ℕ) (hn : 5 ≤ n) (ih : Below n) (W : Finset ℕ)
    (size : W.card < n) (pos : ∀ v ∈ W, 0 < v) (free : Free W) :
    ∃ t : ℝ, ∀ v ∈ W, 1/((n : ℝ)-1) ≤ nearestIntDist (v*t) := by
  have nr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases lo : 4 ≤ W.card
  · obtain ⟨t,h⟩ := toTime (by omega : 0 < W.card) (card_pos.mp (by omega)) pos
      (ih W lo size pos free)
    have l : (4 : ℝ) ≤ W.card := by exact_mod_cast lo
    have u : (W.card : ℝ) + 1 ≤ n := by exact_mod_cast size
    exact ⟨t,fun v hv => (one_div_le_one_div_of_le (by linarith : (0 : ℝ) < W.card)
      (by linarith : (W.card : ℝ) ≤ n-1)).trans (h v hv)⟩
  obtain ⟨t,h⟩ := few W (by omega) pos
  exact ⟨t, fun v hv => (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
    (by linarith : (4 : ℝ) ≤ n-1)).trans (h v hv)⟩

lemma fourPrior : Below 5 := by
  intro W lo hi pos free
  have e : W.card = 4 := by omega
  rw [e]
  exact four W e pos free

lemma rounded {n q w : ℕ} (hn : 5 ≤ n) (hq : 0 < q) (small : n*(n-1)*w ≤ 2*q)
    {t : ℝ} (good : 1/((n : ℝ)-1) ≤ nearestIntDist (w*t)) :
    1/(n : ℝ) ≤ nearestIntDist (w*((round (q*t) : ℝ)/q)) := by
  have pn : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have pq : (0 : ℝ) < q := by exact_mod_cast hq
  have nn : 0 < (n : ℝ) - 1 := by linarith
  have p : (0 : ℝ) < n := by linarith
  have sm : (n : ℝ)*(n-1)*w ≤ 2*q := by
    rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    exact_mod_cast small
  let z : ℝ := w*(q*t - (round (q*t) : ℝ))/q
  have err : nearestIntDist z ≤ 1/((n : ℝ)-1) - 1/n := by
    refine (round_le z 0).trans ?_
    rw [Int.cast_zero,sub_zero]
    unfold z
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos pq]
    have bound := mul_le_mul_of_nonneg_left (abs_sub_round ((q : ℝ)*t))
      (Nat.cast_nonneg (α := ℝ) w)
    apply le_trans (div_le_div_of_nonneg_right bound pq.le)
    field_simp
    linarith
  have eq : (w : ℝ)*((round (q*t) : ℝ)/q) = w*t-z := by
    unfold z
    field_simp
    ring
  rw [eq]
  exact (stable good err).2

lemma signedTransfer {x y : ℝ} {r : ℝ} (good : r ≤ nearestIntDist x)
    (k : ℤ) (eq : y = x + k ∨ y = -x + k) : r ≤ nearestIntDist y := by
  unfold nearestIntDist
  rcases eq with e | e
  · have h := good.trans (round_le x (round y - k))
    rw [Int.cast_sub] at h
    rwa [show y - (round y : ℝ) = x - (round y - (k : ℝ)) by linarith]
  · have h := good.trans (round_le x (k - round y))
    rw [Int.cast_sub] at h
    rwa [show y - (round y : ℝ) = -(x - (k - (round y : ℝ))) by linarith, abs_neg]

/-- Projection to short signed representatives modulo q, with no need
for the projection to be injective or the multiplier to be a unit. -/
theorem project {n q : ℕ} (hn : 5 ≤ n) (ih : Below n) (hq : 0 < q)
    (V W : Finset ℕ) (pos : ∀ v ∈ V, 0 < v) (size : W.card < n)
    (positive : ∀ w ∈ W, 0 < w) (free : Free W)
    (small : ∀ w ∈ W, n*(n-1)*w ≤ 2*q)
    (h : ℤ) (cover : ∀ v ∈ V, ∃ w ∈ W, ∃ k : ℤ,
      h*v = w + k*q ∨ h*v = -(w : ℤ) + k*q) : Labels n V := by
  obtain ⟨t, ht⟩ := prior n hn ih W size positive free
  let j := round (q*t)
  have pq : (0 : ℝ) < q := by exact_mod_cast hq
  apply fromTime (by omega) pos ((h : ℝ) * j / q)
  intro v hv
  obtain ⟨w, hw, k, e⟩ := cover v hv
  apply signedTransfer (rounded hn hq (small w hw) (ht w hw)) (k * j)
  change (v : ℝ) * (h * (j : ℝ) / q) = w * ((j : ℝ)/q) + ((k*j : ℤ) : ℝ) ∨
    (v : ℝ) * (h * (j : ℝ) / q) = -(w * ((j : ℝ)/q)) + ((k*j : ℤ) : ℝ)
  rcases e with e | e
  · left
    have eq : (h : ℝ)*v = w + k*(q : ℝ) := by exact_mod_cast e
    push_cast
    field_simp
    linear_combination (j : ℝ) * eq
  · right
    have eq : (h : ℝ)*v = -(w : ℝ) + k*(q : ℝ) := by exact_mod_cast e
    push_cast
    field_simp
    linear_combination (j : ℝ) * eq

end RunnerGrid

/-! Simultaneous modular approximation for the projection argument.
Credit: @abishekraom. -/

namespace RunnerGrid
open Finset RunnerQuarter RunnerShift

lemma box {S : Finset ℕ} {q N : ℕ} (hq : 0 < q) (hn : 0 < N) :
    ∃ h : ℕ, 0 < h ∧ h ≤ N ^ S.card ∧
    ∀ v ∈ S, ∃ k : ℤ, (N : ℤ) * |(h : ℤ)*v - k*q| < q := by
  let bucket (i v : ℕ) := (i*v%q)*N/q
  have range' (i v : ℕ) : bucket i v < N := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [mul_comm N]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hq) hn
  let bins (i : ℕ) (v : S) : Fin N := ⟨bucket i v, range' _ _⟩
  have size : (univ : Finset (S → Fin N)).card < (range (N^S.card+1)).card := by
    simp
  obtain ⟨a,ha,b,hb,ab,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := bins) size (fun _ _ => mem_univ _)
  obtain ⟨i,j,ij,bd,e⟩ : ∃ i j, j < i ∧ i ≤ N ^ S.card ∧ bins i = bins j := by
    rw [mem_range] at ha hb
    rcases lt_or_gt_of_ne ab with l | l
    · exact ⟨b,a,l,by omega,eq.symm⟩
    exact ⟨a,b,l,by omega,eq⟩
  refine ⟨i-j, by omega, by omega, fun v hv => ?_⟩
  have same : bucket i v = bucket j v := congrArg Fin.val (congrFun e ⟨v,hv⟩)
  have near (l : ℕ) : (bucket l v : ℤ)*q ≤ ((l*v%q : ℕ) : ℤ)*N ∧
      ((l*v%q : ℕ) : ℤ)*N < (bucket l v + 1 : ℤ)*q := by
    constructor
    · exact_mod_cast Nat.div_mul_le_self ((l*v%q)*N) q
    · rw [mul_comm ((bucket l v : ℤ)+1)]
      exact_mod_cast Nat.lt_mul_div_succ ((l*v%q)*N) hq
  have li := near i
  rw [same] at li
  have lj := near j
  let k : ℤ := ↑(i*v/q) - ↑(j*v/q)
  have decomp (l : ℕ) : ((l*v%q : ℕ) : ℤ) + (q : ℤ)*((l*v/q : ℕ) : ℤ) = l*(v : ℤ) := by
    exact_mod_cast Nat.mod_add_div (l*v) q
  refine ⟨k, ?_⟩
  have pos : (0 : ℤ) < N := by exact_mod_cast hn
  rw [← abs_of_pos pos, ← abs_mul, Nat.cast_sub ij.le]
  have d : ((i : ℤ)-j)*v - k*q = ↑(i*v%q : ℕ) - ↑(j*v%q : ℕ) := by
    unfold k
    linarith [decomp i, decomp j]
  rw [d]
  apply abs_lt.mpr
  constructor <;> linarith

/-- Short linear forms with nonzero coefficients ±1 on one or three
distinct members. They cannot vanish for a positive Free set. -/
def Form (S : Finset ℕ) (z : ℤ) : Prop :=
  (∃ v ∈ S, z = v) ∨
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ x y u : ℤ, RunnerFour.Signed a x ∧ RunnerFour.Signed b y ∧
      RunnerFour.Signed c u ∧ z = x + y - u

lemma nonzero {S : Finset ℕ} (pos : ∀ v ∈ S, 0 < v) (free : Free S)
    {z : ℤ} (h : Form S z) : z ≠ 0 := by
  rcases h with ⟨v,hv,rfl⟩ | ⟨a,ha,b,hb,c,hc,ab,ac,bc,x,y,u,hx,hy,hu,rfl⟩
  · exact_mod_cast (pos _ hv).ne'
  have r := RunnerFour.noRelation free ha hb hc ab ac bc
  have pa := pos _ ha
  have pb := pos _ hb
  have pc := pos _ hc
  unfold RunnerFour.Signed at hx hy hu
  omega

lemma absCast (z : ℤ) : z = (z.natAbs : ℤ) ∨ z = -(z.natAbs : ℤ) := by omega

lemma pullSigned {v : ℕ} {h k q : ℤ} {w : ℕ}
    (hv : h*v = w + k*q ∨ h*v = -(w : ℤ) + k*q) :
    ∃ x l : ℤ, RunnerFour.Signed v x ∧ h*x = w + l*q := by
  rcases hv with a|a
  · exact ⟨v,k,Or.inl rfl,a⟩
  · exact ⟨-(v : ℤ),-k,Or.inr rfl,by linarith⟩

lemma imageFree {S : Finset ℕ} {h q : ℤ} {w : ℕ → ℕ}
    (repr : ∀ v ∈ S, ∃ k : ℤ, h*v = w v + k*q ∨ h*v = -(w v : ℤ) + k*q)
    (avoid : ∀ z : ℤ, Form S z → ¬ q ∣ h*z) : Free (S.image w) := by
  intro a ha b hb ne hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨l,hl,eq⟩ := mem_image.mp hc
  have pos (v : ℕ) (hv : v ∈ S) : 0 < w v := by
    by_contra! zero
    have e : w v = 0 := by omega
    obtain ⟨k, hk⟩ := repr v hv
    rw [e] at hk
    apply avoid v (Or.inl ⟨v,hv,rfl⟩)
    exact ⟨k, by push_cast at hk; rcases hk with a|a <;> linarith⟩
  have ij : i ≠ j := fun e => ne (congrArg w e)
  have il : i ≠ l := by
    intro e
    have := pos j hj
    rw [← e] at eq
    omega
  have jl : j ≠ l := by
    intro e
    have := pos i hi
    rw [← e] at eq
    omega
  obtain ⟨kx, ex⟩ := repr i hi
  obtain ⟨ky, ey⟩ := repr j hj
  obtain ⟨ku, eu⟩ := repr l hl
  obtain ⟨x,p,hx,mx⟩ := pullSigned ex
  obtain ⟨y,r,hy,my⟩ := pullSigned ey
  obtain ⟨u,s,hu,mu⟩ := pullSigned eu
  apply avoid (x+y-u) (Or.inr ⟨i,hi,j,hj,l,hl,ij,il,jl,x,y,u,hx,hy,hu,rfl⟩)
  refine ⟨p+r-s, ?_⟩
  have e : (w l : ℤ) = w i + (w j : ℤ) := by exact_mod_cast eq
  linarith

def Link (q x y : ℕ) : Prop :=
  (q : ℤ) ∣ (x : ℤ) - y ∨ (q : ℤ) ∣ (x : ℤ) + y

lemma liftRepr {x y q : ℕ} (link : Link q x y) {h k : ℤ} {w : ℕ}
    (r : h*y = w + k*q ∨ h*y = -(w : ℤ) + k*q) :
    ∃ m : ℤ, h*x = w + m*q ∨ h*x = -(w : ℤ) + m*q := by
  rcases link with ⟨i,e⟩ | ⟨i,e⟩
  · refine ⟨k+h*i, ?_⟩
    have m := congrArg (h * ·) e
    rcases r with r|r
    · left; linarith
    · right; linarith
  · refine ⟨h*i-k, ?_⟩
    have m := congrArg (h * ·) e
    rcases r with r|r
    · right; linarith
    · left; linarith

theorem projectPair {n q N x y : ℕ} (hn : 5 ≤ n) (ih : Below n) (hq : 0 < q)
    (hn' : 0 < N) (margin : n*(n-1) ≤ 2*N)
    (V : Finset ℕ) (card : V.card = n) (pos : ∀ v ∈ V, 0 < v)
    (hx : x ∈ V) (hy : y ∈ V.erase x) (link : Link q x y)
    (avoid : ∀ h : ℕ, 0 < h → h ≤ N^(n-1) → ∀ z : ℤ, Form (V.erase x) z →
      ¬ (q : ℤ) ∣ h*z) : Labels n V := by
  have sz : (V.erase x).card = n-1 := by rw [card_erase_of_mem hx, card]
  obtain ⟨h,ph,bh,bins⟩ := box (S := V.erase x) hq hn'
  rw [sz] at bh
  specialize avoid h ph bh
  choose! k hk using bins
  let w (v : ℕ) := ((h : ℤ)*v - k v*q).natAbs
  have repr (v : ℕ) : (h : ℤ)*v = w v + k v*q ∨ (h : ℤ)*v = -(w v : ℤ) + k v*q := by
    rcases absCast ((h : ℤ)*v-k v*q) with e|e
    · exact Or.inl (sub_eq_iff_eq_add.mp e)
    · exact Or.inr (sub_eq_iff_eq_add.mp e)
  refine project hn ih hq V ((V.erase x).image w) pos
    (card_image_le.trans_lt (by omega)) ?_
    (imageFree (fun v _ => ⟨k v,repr v⟩) avoid) ?_ h ?_
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    have nz : (h : ℤ)*v - k v*q ≠ 0 := by
      intro e
      exact avoid v (Or.inl ⟨v,hv,rfl⟩) ⟨k v,by linarith⟩
    unfold w
    omega
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    have e : N*w v < q := by
      have r := hk v hv
      rw [← Int.natCast_natAbs] at r
      exact_mod_cast r
    nlinarith [Nat.mul_le_mul_right (w v) margin]
  · intro v hv
    by_cases eq : v = x
    · subst v
      exact ⟨w y, mem_image_of_mem _ hy, liftRepr link (repr y)⟩
    exact ⟨w v, mem_image_of_mem _ (mem_erase.mpr ⟨eq,hv⟩), k v, repr v⟩


def Resonance (n N : ℕ) (V : Finset ℕ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V.erase x, ∀ q : ℕ, 0 < q → Link q x y →
    ∃ h : ℕ, 0 < h ∧ h ≤ N^(n-1) ∧ ∃ z : ℤ, Form (V.erase x) z ∧
      z ≠ 0 ∧ (q : ℤ) ∣ h*z

theorem necessary {n N : ℕ} (hn : 5 ≤ n) (ih : Below n)
    (hn' : 0 < N) (margin : n*(n-1) ≤ 2*N)
    (V : Finset ℕ) (card : V.card = n) (pos : ∀ v ∈ V, 0 < v)
    (free : Free V) (no : ¬ Labels n V) : Resonance n N V := by
  intro x hx y hy q hq link
  have sub := erase_subset x V
  have f : Free (V.erase x) :=
    fun a ha b hb e m => free a (sub ha) b (sub hb) e (sub m)
  by_contra! fail
  apply no
  refine projectPair hn ih hq hn' margin V card pos hx hy link ?_
  intro h ph bh z form
  exact fail h ph bh z form (nonzero (fun v hv => pos v (sub hv)) f form)

theorem fiveNecessary (V : Finset ℕ) (card : V.card = 5) (pos : ∀ v ∈ V, 0 < v)
    (free : Free V) (no : ¬ Labels 5 V) : Resonance 5 10 V :=
  necessary (by decide) fourPrior (by decide) (by decide) V card pos free no

end RunnerGrid

/-! A sufficient two-parameter condition and a finite alternative.
Support for Yi, Gill, Kim and Bu, arXiv:2610.40694v3, Conjecture 1.20.
Compare their Theorems 1.6 and 11.7. No classification assumed.
Credit: @abishekraom. -/

namespace RunnerPlane
open Finset RunnerShift RunnerGrid RunnerQuarter OMA.S_barely_lonely_runners_sum_triple

def PlaneGood (n : ℕ) (V : Finset ℕ) (w : ℕ → ℤ) : Prop :=
  ∃ t s : ℝ, ∀ v ∈ V, 1/((n : ℝ)-1) ≤ nearestIntDist (v*t+w v*s)

def Planes (n : ℕ) : Prop :=
  ∀ V : Finset ℕ, V.card = n → (∀ v ∈ V, 0 < v) → Free V →
    ∀ w : ℕ → ℤ, (∃ x ∈ V, w x = 0) → (∃ y ∈ V, w y ≠ 0) → PlaneGood n V w

def Bounded (n M : ℕ) : Prop :=
  ∀ V : Finset ℕ, V.card = n → (∀ v ∈ V, 0 < v) → Free V →
    (∀ v ∈ V, v ≤ M) → Labels n V

lemma error {n q N : ℕ} (hn : 5 ≤ n) (pq : 0 < q) (m : n*(n-1) ≤ 2*N)
    {u : ℤ} (small : (N : ℤ)*|u| < q) (s : ℝ) :
    nearestIntDist ((u : ℝ) * (s - (round ((q : ℝ)*s) : ℝ)/q)) ≤
      1/((n : ℝ)-1) - 1/n := by
  have nr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have qr : (0 : ℝ) < q := by exact_mod_cast pq
  have np : 0 < (n : ℝ)-1 := by linarith
  have np' : 0 < (n : ℝ) := by linarith
  have l : (n : ℝ)*(n-1)*|(u : ℝ)| ≤ 2*q := by
    have v : (n : ℤ)*(n-1)*|u| ≤ 2*q := by
      have p : (n : ℤ)*(n-1) ≤ 2*N := by
        rw [show (n : ℤ) - 1 = ((n-1 : ℕ) : ℤ) by omega]
        exact_mod_cast m
      linarith [mul_le_mul_of_nonneg_right p (abs_nonneg u)]
    exact_mod_cast v
  apply le_trans (round_le _ 0)
  rw [Int.cast_zero,sub_zero]
  have e : s - (round ((q : ℝ)*s) : ℝ)/q =
      ((q : ℝ)*s - (round ((q : ℝ)*s) : ℝ))/q := by field_simp
  rw [e,abs_mul,abs_div,abs_of_pos qr]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (abs_sub_round ((q : ℝ)*s)) qr.le) (abs_nonneg _))
  field_simp
  linarith

theorem recover {n q N h : ℕ} (hn : 5 ≤ n) (pq : 0 < q) (m : n*(n-1) ≤ 2*N)
    {V : Finset ℕ} (pos : ∀ v ∈ V, 0 < v) {w : ℕ → ℤ}
    (repr : ∀ v ∈ V, ∃ k : ℤ, w v = (h : ℤ)*v-k*q)
    (small : ∀ v ∈ V, (N : ℤ)*|w v| < q) (ok : PlaneGood n V w) : Labels n V := by
  obtain ⟨t,s,good⟩ := ok
  let j := round ((q : ℝ)*s)
  apply fromTime (by omega) pos (t+h*(j : ℝ)/q)
  intro v hv
  obtain ⟨k,e⟩ := repr v hv
  have eq : (w v : ℝ) = h*(v : ℝ)-k*q := by exact_mod_cast e
  have g := (stable (good v hv) (error hn pq m (small v hv) s)).2
  refine signedTransfer g (k*j) (Or.inl ?_)
  have qr : (0 : ℝ) < q := by exact_mod_cast pq
  rw [eq,Int.cast_mul]
  unfold j
  field_simp
  ring

lemma shrink {n q h M : ℕ} (hn : 5 ≤ n) (pq : 0 < q) (ph : 0 < h) (ub : h ≤ M)
    {V : Finset ℕ} (card : V.card = n) (pos : ∀ v ∈ V, 0 < v) (free : Free V)
    (top : ∀ v ∈ V, v ≤ q) (dv : ∀ v ∈ V, q ∣ h*v) (base : Bounded n M) :
    Labels n V := by
  let f := fun v => h*v/q
  have eq (v : ℕ) (hv : v ∈ V) : q*f v = h*v := Nat.mul_div_cancel' (dv v hv)
  have inj : Set.InjOn f (V : Set ℕ) := by
    intro a ha b hb e
    exact Nat.eq_of_mul_eq_mul_left ph ((eq a ha).symm.trans
      ((congrArg (q * ·) e).trans (eq b hb)))
  let W := V.image f
  have size : W.card = n := (card_image_iff.mpr inj).trans card
  have positive (x : ℕ) (hx : x ∈ W) : 0 < x := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact Nat.pos_of_mul_pos_left (by rw [eq v hv]; exact Nat.mul_pos ph (pos v hv) :
      0 < q*f v)
  have fr : Free W := by
    intro x hx y hy xy hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,e⟩ := mem_image.mp hz
    have rel : c = a+b := by
      apply Nat.eq_of_mul_eq_mul_left ph
      rw [← eq c hc, e, mul_add, eq a ha, eq b hb, mul_add]
    exact free a ha b hb (fun h => xy (congrArg f h)) (rel ▸ hc)
  have bound (x : ℕ) (hx : x ∈ W) : x ≤ M := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    apply le_trans _ ub
    apply Nat.le_of_mul_le_mul_left _ pq
    rw [eq v hv,mul_comm q]
    exact Nat.mul_le_mul_left h (top v hv)
  obtain ⟨t,good⟩ := toTime (by omega) (card_pos.mp (by omega)) positive
    (base W size positive fr bound)
  apply fromTime (by omega) pos ((h : ℝ)*t/q)
  intro v hv
  have e : (q : ℝ)*f v = h*(v : ℝ) := by exact_mod_cast eq v hv
  have qr : (0 : ℝ) < q := by exact_mod_cast pq
  rw [show (v : ℝ)*(h*t/q) = f v*t by
    field_simp
    linear_combination -t * e]
  exact good _ (mem_image_of_mem _ hv)

/-- A failed instance either descends to a bounded one, or it sits in
a two-parameter family failing the stronger threshold. -/
theorem split {n N : ℕ} (hn : 5 ≤ n) (pn : 0 < N) (m : n*(n-1) ≤ 2*N)
    (base : Bounded n (N^(n-1))) (planes : Planes n)
    (V : Finset ℕ) (card : V.card = n) (pos : ∀ v ∈ V, 0 < v) (free : Free V) :
    Labels n V := by
  obtain ⟨q,hq,top⟩ := V.exists_max_image (fun v => v) (card_pos.mp (by omega))
  have pq := pos _ hq
  obtain ⟨h,ph,bh,approx⟩ := box (S := V.erase q) pq pn
  rw [card_erase_of_mem hq,card] at bh
  have all (v : ℕ) (hv : v ∈ V) :
      ∃ k : ℤ, (N : ℤ)*|(h : ℤ)*v-k*q| < q := by
    by_cases eq : v = q
    · subst v
      exact ⟨h,by simpa using pq⟩
    exact approx v (mem_erase.mpr ⟨eq,hv⟩)
  choose! k hk using all
  let w := fun v : ℕ => (h : ℤ)*v - k v*q
  by_cases z : ∀ v ∈ V, w v = 0
  · apply shrink hn pq ph bh card pos free top _ base
    intro v hv
    apply Int.natCast_dvd_natCast.mp
    exact ⟨k v, by rw [Nat.cast_mul,mul_comm (q : ℤ)]; exact sub_eq_zero.mp (z v hv)⟩
  push Not at z
  have zero : w q = 0 := by
    by_contra nz
    have d : (q : ℤ) ∣ w q := dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
    have l := Int.le_of_dvd (abs_pos.mpr nz) (show (q : ℤ) ∣ |w q| by
      rcases le_total 0 (w q) with l|l
      · rwa [abs_of_nonneg l]
      · rwa [abs_of_nonpos l,dvd_neg])
    have u : (N : ℤ)*|w q| < q := hk q hq
    nlinarith [show (1 : ℤ) ≤ N by omega,abs_nonneg (w q)]
  exact recover (h := h) hn pq m pos (fun v _ => ⟨k v,rfl⟩) hk
    (planes V card pos free w ⟨q,hq,zero⟩ z)

theorem five (base : Bounded 5 10000) (planes : Planes 5)
    (V : Finset ℕ) (card : V.card = 5) (pos : ∀ v ∈ V, 0 < v) (free : Free V) :
    Labels 5 V :=
  split (N := 10) (by decide) (by decide) (by decide) base planes V card pos free

end RunnerPlane

/-! Boundary crossing on a line in the two-parameter family.
Lengths scaled by four. A cell index records which half shift to use.
Support for Conjecture 1.20 of Yi, Gill, Kim and Bu
(arXiv:2610.40694v3). Credit: @abishekraom. -/

namespace RunnerPlane
open RunnerQuarter

def Edge (x : ℝ) : Prop := ∃ i : ℤ, x = 2*(i : ℝ)+1

def Cell (x : ℝ) (i : ℤ) : Prop := 2*(i : ℝ)+1 ≤ x ∧ x ≤ 2*(i : ℝ)+3

lemma cellHit {x : ℝ} {i j : ℤ} (h : Cell x i) (e : (i+j)%2 = 0) : Hit (x + 2*j) := by
  obtain ⟨k, eq⟩ : 2 ∣ i+j := Int.dvd_of_emod_eq_zero e
  have l : (i : ℝ)+j = 2*k := by exact_mod_cast eq
  unfold Cell at h
  exact ⟨k,by constructor <;> linarith⟩

lemma edgeHit {x : ℝ} (h : Edge x) (j : ℤ) : Hit (x + 2*j) := by
  obtain ⟨i,rfl⟩ := h
  convert edge (i+j) using 1
  push_cast
  ring

lemma edgeOdd {x : ℝ} (h : Edge x) (j : ℤ) : Edge ((2*(j : ℝ)+1)*x) := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨2*j*i+j+i,?_⟩
  push_cast
  ring

lemma cellExists (x : ℝ) : ∃ i : ℤ, Cell x i := by
  let i := ⌊(x-1)/2⌋
  have l : (i : ℝ) ≤ (x-1)/2 := Int.floor_le _
  have r : (x-1)/2 < (i : ℝ)+1 := Int.lt_floor_add_one _
  exact ⟨i,by unfold Cell; constructor <;> linarith⟩

/-- At an E zero, parameterize the line so the E phase is 4k+t.
Any quarter crossing of a second phase must be an E zero. -/
def Isolated (x y : ℝ) : Prop := ∀ t : ℝ, |t| < 1 → Edge (x + y*t) → t = 0

lemma between {x y : ℝ} (h : Isolated x y) (i : ℤ) :
    x = 2*(i : ℝ)+1 ∨ |y| ≤ |2*(i : ℝ)+1-x| := by
  by_cases z : y = 0
  · exact Or.inr (by rw [z,abs_zero]; exact abs_nonneg _)
  by_cases c : |2*(i : ℝ)+1-x| < |y|
  · have lt : |(2*(i : ℝ)+1-x)/y| < 1 := by
      rw [abs_div,div_lt_iff₀ (abs_pos.mpr z),one_mul]
      exact c
    have e := h _ lt ⟨i,by field_simp; ring⟩
    exact Or.inl (by linarith [(div_eq_zero_iff.mp e).resolve_right z])
  exact Or.inr (le_of_not_gt c)

theorem crossing {x y : ℝ} (h : Isolated x y) (nz : y ≠ 0) :
    ∃ i j : ℤ, Cell (x-y) i ∧ Cell (x+y) j ∧ (Edge x ↔ (i+j)%2 = 1) := by
  by_cases ed : Edge x
  · obtain ⟨k,e⟩ := ed
    have b := between h (k+1)
    push_cast at b
    have by' : |y| ≤ 2 := by
      rw [show 2*((k : ℝ)+1)+1-x = 2 by linarith,abs_of_pos (by norm_num : (0 : ℝ)<2)] at b
      exact b.resolve_left (by linarith)
    obtain ⟨l,r⟩ := abs_le.mp by'
    rcases lt_or_gt_of_ne nz with n|p
    · refine ⟨k,k-1,?_,?_,iff_of_true ⟨k,e⟩ (by omega)⟩ <;>
        unfold Cell <;> push_cast <;> constructor <;> linarith
    refine ⟨k-1,k,?_,?_,iff_of_true ⟨k,e⟩ (by omega)⟩ <;>
      unfold Cell <;> push_cast <;> constructor <;> linarith
  obtain ⟨k,l,r⟩ := cellExists x
  have L := (between h k).resolve_left (fun e => ed ⟨k,e⟩)
  have R := (between h (k+1)).resolve_left (fun e => ed ⟨k+1,e⟩)
  push_cast at R
  rw [abs_of_nonpos (by linarith : 2*(k : ℝ)+1-x ≤ 0)] at L
  rw [abs_of_nonneg (by linarith : 0 ≤ 2*((k : ℝ)+1)+1-x)] at R
  refine ⟨k,k,?_,?_,iff_of_false ed (by omega)⟩ <;> unfold Cell <;>
    constructor <;> linarith [le_abs_self y,neg_le_abs y]

end RunnerPlane

/-! Frequency constraints when three boundary grids cancel in pairs.
Support for Yi, Gill, Kim and Bu, arXiv:2610.40694v3,
Conjecture 1.20. Credit: @abishekraom. -/

namespace RunnerPlane

structure Ray where
  x : ℝ
  y : ℝ
  nz : y ≠ 0

def Ray.val (a : Ray) (t : ℝ) := a.x + a.y*t
def Ray.hits (a : Ray) (t : ℝ) := Edge (a.val t)

lemma Ray.some (a : Ray) : ∃ t : ℝ, a.hits t :=
  ⟨(1-a.x)/a.y,0,by unfold val; rw [mul_div_cancel₀ _ a.nz]; norm_num⟩

lemma Ray.step (a : Ray) {t : ℝ} (h : a.hits t) : a.hits (t+2/a.y) := by
  obtain ⟨i,e⟩ := h
  refine ⟨i+1,?_⟩
  unfold val at *
  rw [mul_add,mul_div_cancel₀ _ a.nz]
  push_cast
  linarith

lemma Ray.sep {a : Ray} {s t : ℝ} (hs : a.hits s) (ht : a.hits t) (ne : t ≠ s) :
    2 ≤ |a.y| * |t-s| := by
  obtain ⟨i,e⟩ := hs
  obtain ⟨j,f⟩ := ht
  have d : a.y*(t-s) = 2*((j-i : ℤ) : ℝ) := by
    rw [Int.cast_sub]
    unfold val at *
    linarith
  have z : j-i ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,mul_zero] at d
    exact (mul_ne_zero a.nz (sub_ne_zero.mpr ne)) d
  have lo : (1 : ℝ) ≤ |((j-i : ℤ) : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |j-i| by have := abs_pos.mpr z; omega)
  rw [← abs_mul,d,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  linarith

lemma Ray.speed {a : Ray} {s d : ℝ} (nz : d ≠ 0)
    (hs : a.hits s) (ht : a.hits (s+2/d)) : |d| ≤ |a.y| := by
  have e := Ray.sep hs ht (by simp [nz])
  rw [add_sub_cancel_left,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2),
      ← mul_div_assoc,le_div_iff₀ (abs_pos.mpr nz)] at e
  linarith

lemma Ray.subsetBound {a b : Ray} (inc : ∀ t, a.hits t → b.hits t) : |a.y| ≤ |b.y| := by
  obtain ⟨t,h⟩ := a.some
  exact speed a.nz (inc t h) (inc _ (a.step h))

lemma Ray.same {a b : Ray} {s : ℝ} (ha : a.hits s) (hb : b.hits s)
    (eq : |a.y| = |b.y|) (t : ℝ) (ht : a.hits t) : b.hits t := by
  obtain ⟨i,l⟩ := ha
  obtain ⟨j,r⟩ := hb
  obtain ⟨k,u⟩ := ht
  unfold Ray.val at *
  rcases abs_eq_abs.mp eq with e|e
  · refine ⟨j+k-i,?_⟩
    unfold Ray.val
    rw [e] at l u
    push_cast
    linarith
  refine ⟨j+i-k,?_⟩
  unfold Ray.val
  rw [e] at l u
  push_cast
  linarith

def EvenThree (a b c : Ray) : Prop :=
  ∀ t : ℝ, (a.hits t ↔ ¬ (b.hits t ↔ c.hits t))

lemma EvenThree.swap {a b c : Ray} (e : EvenThree a b c) : EvenThree b a c := by
  intro t
  specialize e t
  tauto

lemma EvenThree.tail {a b c : Ray} (e : EvenThree a b c) : EvenThree a c b := by
  intro t
  specialize e t
  tauto

lemma EvenThree.diff {a b c : Ray} (e : EvenThree a b c) (m : |c.y| ≤ |a.y|) :
    |a.y| ≠ |b.y| := by
  intro eq
  have dis (s : ℝ) (ha : a.hits s) (hb : b.hits s) : False := by
    obtain ⟨t,hc⟩ := c.some
    have ab : a.hits t ↔ b.hits t :=
      ⟨Ray.same ha hb eq t, Ray.same hb ha eq.symm t⟩
    specialize e t
    tauto
  have sub (s : ℝ) (ha : a.hits s) : c.hits s := by
    have := dis s ha
    specialize e s
    tauto
  have f := (Ray.subsetBound sub).antisymm m
  obtain ⟨s,ha⟩ := a.some
  obtain ⟨t,hb⟩ := b.some
  have ac : a.hits t ↔ c.hits t := ⟨sub t, Ray.same (sub s ha) ha f.symm t⟩
  specialize e t
  tauto

lemma EvenThree.half {a b c : Ray} (e : EvenThree a b c)
    (bsm : |b.y| < |a.y|) (csm : |c.y| < |a.y|) : |a.y| = 2*|b.y| := by
  have next (s : ℝ) (h : a.hits s) : b.hits s ↔ ¬ b.hits (s+2/a.y) := by
    have k := a.step h
    have l := (e s).mp h
    have r := (e _).mp k
    have x (u : b.hits s) (v : b.hits (s+2/a.y)) := bsm.not_ge (Ray.speed a.nz u v)
    have y (u : c.hits s) (v : c.hits (s+2/a.y)) := csm.not_ge (Ray.speed a.nz u v)
    tauto
  obtain ⟨s,h⟩ := a.some
  obtain ⟨t,p,q⟩ : ∃ t, a.hits t ∧ b.hits t := by
    by_cases hb : b.hits s
    · exact ⟨s,h,hb⟩
    exact ⟨_,a.step h, by have := next s h; tauto⟩
  have r : b.hits (t+2/a.y+2/a.y) := by
    have := next t p
    have := next (t+2/a.y) (a.step p)
    tauto
  obtain ⟨i,hi⟩ := q
  obtain ⟨j,hj⟩ := r
  have d : 2*b.y = ((j-i : ℤ) : ℝ)*a.y := by
    unfold Ray.val at hi hj
    rw [Int.cast_sub]
    field_simp [a.nz] at hj
    linear_combination (hj - a.y * hi)/2
  have bound : |((j-i : ℤ) : ℝ)| < 2 := by
    apply lt_of_mul_lt_mul_right _ (abs_nonneg a.y)
    rw [← abs_mul,← d,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    linarith
  have z : j-i ≠ 0 := by
    intro u
    rw [u,Int.cast_zero,zero_mul] at d
    exact (mul_ne_zero (by norm_num) b.nz) d
  have sm : |j-i| < 2 := by exact_mod_cast bound
  have one : |((j-i : ℤ) : ℝ)| = 1 := by exact_mod_cast (show |j-i|=1 by have := abs_pos.mpr z; omega)
  rw [← abs_of_pos (by norm_num : (0 : ℝ)<2),← abs_mul,d,abs_mul,one,one_mul]

lemma EvenThree.maximal {a b c : Ray} (e : EvenThree a b c)
    (l : |b.y| ≤ |a.y|) (r : |c.y| ≤ |a.y|) :
    |a.y| = 2*|b.y| ∧ |a.y| = 2*|c.y| := by
  have u := lt_of_le_of_ne l (e.diff r).symm
  have v := lt_of_le_of_ne r (e.tail.diff l).symm
  exact ⟨e.half u v,e.tail.half v u⟩

theorem EvenThree.shape {a b c : Ray} (e : EvenThree a b c) :
    (|a.y| = 2*|b.y| ∧ |a.y| = 2*|c.y|) ∨
    (|b.y| = 2*|a.y| ∧ |b.y| = 2*|c.y|) ∨
    (|c.y| = 2*|a.y| ∧ |c.y| = 2*|b.y|) := by
  rcases le_total |b.y| |a.y| with l|l
  · rcases le_total |c.y| |a.y| with r|r
    · exact Or.inl (e.maximal l r)
    exact Or.inr (Or.inr (e.tail.swap.maximal r (l.trans r)))
  rcases le_total |c.y| |b.y| with r|r
  · exact Or.inr (Or.inl (e.swap.maximal l r))
  exact Or.inr (Or.inr (e.tail.swap.maximal (l.trans r) r))

end RunnerPlane

/-! Phase compatibility along a quarter boundary. E is the variable t.
Support for Yi, Gill, Kim and Bu, arXiv:2610.40694v3,
Conjecture 1.20. Credit: @abishekraom. -/

namespace RunnerPlane
open RunnerQuarter

def Locked (a : Ray) : Prop := ∀ t, a.hits t → ∃ k : ℤ, t = 4*(k : ℝ)

def WrongTwo (a b : Ray) : Prop :=
  ∀ t : ℝ, Hit t → ∀ i j, Cell (a.val t) i → Cell (b.val t) j → (i+j)%2 = 1

def WrongThree (a b c : Ray) : Prop :=
  ∀ t : ℝ, Hit t → ∀ i j k, Cell (a.val t) i → Cell (b.val t) j → Cell (c.val t) k →
    (i+j+k)%2 = 1

lemma sides {t : ℝ} (h : ∃ k : ℤ, t = 4*(k : ℝ)) : Hit (t-1) ∧ Hit (t+1) := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨⟨k-1,?_⟩,⟨k,?_⟩⟩ <;> push_cast <;> constructor <;> linarith

lemma Locked.cells {a : Ray} (h : Locked a) {t : ℝ} (z : ∃ k : ℤ, t = 4*(k : ℝ)) :
    ∃ i j, Cell (a.val (t-1)) i ∧ Cell (a.val (t+1)) j ∧ (a.hits t ↔ (i+j)%2 = 1) := by
  have iso : Isolated (a.val t) a.y := by
    intro u small e
    have ed : a.hits (t+u) := by
      unfold Ray.hits Ray.val
      rwa [mul_add,← add_assoc]
    obtain ⟨k,eq⟩ := h _ ed
    obtain ⟨l,rfl⟩ := z
    have lo : (l : ℝ)-1 < k := by linarith [(abs_lt.mp small).1]
    have hi : (k : ℝ) < l+1 := by linarith [(abs_lt.mp small).2]
    have a' : l-1 < k := by exact_mod_cast lo
    have b' : k < l+1 := by exact_mod_cast hi
    rw [show k=l by omega] at eq
    linarith
  simpa only [Ray.val,Ray.hits,mul_sub,mul_add,mul_one,← add_sub_assoc,← add_assoc]
    using crossing iso a.nz

lemma pairCross {a b : Ray} (l : Locked a) (r : Locked b) (w : WrongTwo a b) :
    ∀ t, a.hits t ↔ b.hits t := by
  intro t
  by_cases z : ∃ k : ℤ, t = 4*(k : ℝ)
  · obtain ⟨i,j,im,jp,e⟩ := l.cells z
    obtain ⟨u,v,um,vp,f⟩ := r.cells z
    have x := w _ (sides z).1 _ _ im um
    have y := w _ (sides z).2 _ _ jp vp
    rw [e,f]
    omega
  exact iff_of_false (fun h => z (l _ h)) (fun h => z (r _ h))

theorem tripleCross {a b c : Ray} (l : Locked a) (r : Locked b) (s : Locked c)
    (w : WrongThree a b c) : EvenThree a b c := by
  intro t
  by_cases z : ∃ k : ℤ, t = 4*(k : ℝ)
  · obtain ⟨i,j,im,jp,e⟩ := l.cells z
    obtain ⟨u,v,um,vp,f⟩ := r.cells z
    obtain ⟨p,q,pm,qp,g⟩ := s.cells z
    have x := w _ (sides z).1 _ _ _ im um pm
    have y := w _ (sides z).2 _ _ _ jp vp qp
    rw [e,f,g]
    omega
  have x : ¬ a.hits t := fun h => z (l _ h)
  have y : ¬ b.hits t := fun h => z (r _ h)
  have z' : ¬ c.hits t := fun h => z (s _ h)
  tauto

theorem pairRelation {a b : Ray} (l : Locked a) (r : Locked b) (w : WrongTwo a b) :
    ∃ k : ℤ, k%2 = 1 ∧ ((a.y = b.y ∧ a.x-b.x = 2*k) ∨
      (a.y = -b.y ∧ a.x+b.x = 2*k)) := by
  have iff' := pairCross l r w
  have eq := (Ray.subsetBound (fun t => (iff' t).mp)).antisymm
    (Ray.subsetBound (fun t => (iff' t).mpr))
  obtain ⟨t,h⟩ := a.some
  obtain ⟨j,hj⟩ := (iff' t).mp h
  obtain ⟨i,hi⟩ := h
  obtain ⟨u,hu⟩ := cellExists (a.val 1)
  have ok := w 1 (by exact ⟨0,by norm_num⟩) u
  unfold Cell Ray.val at hu
  unfold Ray.val at hi hj
  rcases abs_eq_abs.mp eq with y|y
  · have huu := hu
    rw [y] at hi hu
    have e : a.x-b.x = 2*((i-j : ℤ) : ℝ) := by push_cast; linarith
    have g := ok (u-(i-j)) huu (by unfold Cell Ray.val; push_cast; constructor <;> linarith)
    exact ⟨i-j,by omega,Or.inl ⟨y,e⟩⟩
  have huu := hu
  rw [y] at hi hu
  have e : a.x+b.x = 2*((i+j+1 : ℤ) : ℝ) := by push_cast; linarith
  have g := ok (i+j+1-u-2) huu (by unfold Cell Ray.val; push_cast; constructor <;> linarith)
  exact ⟨i+j+1,by omega,Or.inr ⟨y,e⟩⟩

end RunnerPlane

/-! Linear coordinates for the boundary argument.
Support for Yi, Gill, Kim and Bu, arXiv:2610.40694v3,
Conjecture 1.20. Credit: @abishekraom. -/

namespace RunnerPlane
open RunnerQuarter

abbrev Vec := ℤ × ℤ

def L (a : Vec) (x y : ℝ) := (a.1 : ℝ)*x + a.2*y
def D (a b : Vec) : ℤ := a.1*b.2 - a.2*b.1

lemma skew (a b : Vec) : D a b = -D b a := by unfold D; ring
lemma rev {a b : Vec} (h : D a b ≠ 0) : D b a ≠ 0 := by rwa [skew,neg_ne_zero]

lemma span {p e : Vec} (d : D p e ≠ 0) (x y : ℝ) :
    ∃ s t : ℝ, L p s t = x ∧ L e s t = y := by
  refine ⟨(x*e.2-y*p.2)/D p e,(y*p.1-x*e.1)/D p e,?_⟩
  have nz : (D p e : ℝ) ≠ 0 := by exact_mod_cast d
  unfold L
  constructor <;> field_simp <;> unfold D <;> push_cast <;> ring

lemma expand (a p e : Vec) (s t : ℝ) :
    (D p e : ℝ)*L a s t = D a e*L p s t + D p a*L e s t := by
  unfold D L
  push_cast
  ring

noncomputable def line {p e a : Vec} (d : D p e ≠ 0) (f : D p a ≠ 0) : Ray :=
  ⟨(D a e : ℝ)/D p e, (D p a : ℝ)/D p e, div_ne_zero (by exact_mod_cast f)
    (by exact_mod_cast d)⟩

lemma lineEval {p e a : Vec} (d : D p e ≠ 0) (f : D p a ≠ 0)
    {s t : ℝ} (one : L p s t = 1) :
    (line d f).val (L e s t) = L a s t := by
  have nz : (D p e : ℝ) ≠ 0 := by exact_mod_cast d
  have h := expand a p e s t
  rw [one,mul_one] at h
  unfold Ray.val line
  dsimp
  field_simp
  linarith

lemma extendEdge {a : Vec} {s t : ℝ} (h : Edge (L a s t)) (j : ℤ) :
    Edge (L a ((2*(j : ℝ)+1)*s) ((2*(j : ℝ)+1)*t)) := by
  convert edgeOdd h j using 1
  unfold L
  ring

lemma lockLine {p e a : Vec} (d : D p e ≠ 0) (f : D p a ≠ 0)
    (no : ∀ s t, Edge (L p s t) → Hit (L e s t) → ¬ Edge (L a s t)) : Locked (line d f) := by
  intro u h
  obtain ⟨s,t,one,eq⟩ := span d 1 u
  have hp : Edge (L p s t) := ⟨0,by rw [one]; norm_num⟩
  have ha : Edge (L a s t) := by rwa [← lineEval d f one,eq]
  by_contra! bad
  obtain ⟨j,hj⟩ := oddMultiple bad
  refine no _ _ (extendEdge hp j) ?_ (extendEdge ha j)
  rw [← eq] at hj
  convert hj using 1
  unfold L
  ring

def TwoBlocked (p e a b : Vec) : Prop :=
  ∀ s t, Edge (L p s t) → Hit (L e s t) →
    ∀ i j, Cell (L a s t) i → Cell (L b s t) j → (i+j)%2 = 1

def ThreeBlocked (p e a b c : Vec) : Prop :=
  ∀ s t, Edge (L p s t) → Hit (L e s t) →
    ∀ i j k, Cell (L a s t) i → Cell (L b s t) j → Cell (L c s t) k → (i+j+k)%2 = 1

lemma edgeCells {x : ℝ} (h : Edge x) : ∃ i : ℤ, Cell x i ∧ Cell x (i-1) := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨i,?_⟩
  unfold Cell
  push_cast
  constructor <;> constructor <;> linarith

lemma TwoBlocked.noleft {p e a b : Vec} (w : TwoBlocked p e a b)
    (s t : ℝ) (hp : Edge (L p s t)) (he : Hit (L e s t)) : ¬ Edge (L a s t) := by
  intro h
  obtain ⟨i,x,y⟩ := edgeCells h
  obtain ⟨j,z⟩ := cellExists (L b s t)
  have := w s t hp he _ _ x z
  have := w s t hp he _ _ y z
  omega

lemma TwoBlocked.symm {p e a b : Vec} (w : TwoBlocked p e a b) :
    TwoBlocked p e b a := by
  intro s t h k i j x y
  simpa [add_comm] using w s t h k j i y x

lemma ThreeBlocked.noFirst {p e a b c : Vec} (w : ThreeBlocked p e a b c)
    (s t : ℝ) (hp : Edge (L p s t)) (he : Hit (L e s t)) : ¬ Edge (L a s t) := by
  intro h
  obtain ⟨i,x,y⟩ := edgeCells h
  obtain ⟨j,z⟩ := cellExists (L b s t)
  obtain ⟨k,l⟩ := cellExists (L c s t)
  have := w s t hp he _ _ _ x z l
  have := w s t hp he _ _ _ y z l
  omega

lemma ThreeBlocked.cycle {p e a b c : Vec} (w : ThreeBlocked p e a b c) :
    ThreeBlocked p e b c a := by
  intro s t h k i j l x y z
  have := w s t h k l i j z x y
  omega

lemma TwoBlocked.affine {p e a b : Vec} (w : TwoBlocked p e a b)
    (d : D p e ≠ 0) (f : D p a ≠ 0) (g : D p b ≠ 0) :
    WrongTwo (line d f) (line d g) := by
  intro u hu i j hi hj
  obtain ⟨s,t,one,rfl⟩ := span d 1 u
  rw [lineEval d f one] at hi
  rw [lineEval d g one] at hj
  exact w _ _ ⟨0,by rw [one]; norm_num⟩ hu i j hi hj

theorem ThreeBlocked.ratios {p e a b c : Vec} (w : ThreeBlocked p e a b c)
    (d : D p e ≠ 0) (f : D p a ≠ 0) (g : D p b ≠ 0) (h : D p c ≠ 0) :
    (|D p a| = 2*|D p b| ∧ |D p a| = 2*|D p c|) ∨
    (|D p b| = 2*|D p a| ∧ |D p b| = 2*|D p c|) ∨
    (|D p c| = 2*|D p a| ∧ |D p c| = 2*|D p b|) := by
  have a' : WrongThree (line d f) (line d g) (line d h) := by
    intro u hu i j k hi hj hk
    obtain ⟨s,t,one,rfl⟩ := span d 1 u
    rw [lineEval d f one] at hi
    rw [lineEval d g one] at hj
    rw [lineEval d h one] at hk
    exact w _ _ ⟨0,by rw [one]; norm_num⟩ hu i j k hi hj hk
  have out := (tripleCross (lockLine d f w.noFirst) (lockLine d g w.cycle.noFirst)
    (lockLine d h w.cycle.cycle.noFirst) a').shape
  have nz : |(D p e : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast d)
  simp only [line,abs_div,← mul_div_assoc,div_left_inj' nz] at out
  exact_mod_cast out

def ParallelSum (a b p : Vec) : Prop :=
  ∃ k : ℤ, k%2 = 1 ∧
    ((a.1-b.1 = 2*k*p.1 ∧ a.2-b.2 = 2*k*p.2) ∨
     (a.1+b.1 = 2*k*p.1 ∧ a.2+b.2 = 2*k*p.2))

lemma components {p e a b : Vec} (d : D p e ≠ 0) {k : ℤ}
    (det : D p a = D p b) (eq : D a e-D b e = 2*k*D p e) :
    a.1-b.1 = 2*k*p.1 ∧ a.2-b.2 = 2*k*p.2 := by
  constructor
  · apply mul_left_cancel₀ d
    unfold D at *
    linear_combination p.1*eq + e.1*det
  apply mul_left_cancel₀ d
  unfold D at *
  linear_combination p.2*eq + e.2*det

theorem TwoBlocked.relation {p e a b : Vec} (w : TwoBlocked p e a b)
    (d : D p e ≠ 0) (f : D p a ≠ 0) (g : D p b ≠ 0) : ParallelSum a b p := by
  obtain ⟨k,odd,choices⟩ := pairRelation (lockLine d f w.noleft)
    (lockLine d g w.symm.noleft) (w.affine d f g)
  have nz : (D p e : ℝ) ≠ 0 := by exact_mod_cast d
  refine ⟨k,odd,?_⟩
  dsimp only [line] at choices
  rcases choices with ⟨y,x⟩|⟨y,x⟩
  · left
    rw [div_left_inj' nz] at y
    rw [← sub_div,div_eq_iff nz] at x
    exact components d (by exact_mod_cast y) (by exact_mod_cast x)
  right
  rw [← neg_div,div_left_inj' nz] at y
  rw [← add_div,div_eq_iff nz] at x
  have l : D p a = -D p b := by exact_mod_cast y
  have r : D a e+D b e = 2*k*D p e := by exact_mod_cast x
  have u := components (a := a) (b := (-b.1,-b.2)) (k := k) d
    (by simp only [D] at *; linarith) (by simp only [D] at *; linarith)
  simpa using u

end RunnerPlane

/-! Determinant obstruction for the two repeated parity classes.
Support for Yi, Gill, Kim and Bu, arXiv:2610.40694v3,
Conjecture 1.20. Credit: @abishekraom. -/
namespace RunnerPlane

lemma skewAbs (a b : Vec) : |D a b| = |D b a| := by rw [skew,abs_neg]

lemma alt {a b e : Vec} (nz : e ≠ (0,0)) (d : D a b ≠ 0) : D a e ≠ 0 ∨ D b e ≠ 0 := by
  by_contra! h
  apply nz
  apply Prod.ext
  · change e.1 = 0
    apply mul_left_cancel₀ d
    obtain ⟨x,y⟩ := h
    unfold D at *
    linear_combination b.1*x - a.1*y
  change e.2 = 0
  apply mul_left_cancel₀ d
  obtain ⟨x,y⟩ := h
  unfold D at *
  linear_combination b.2*x - a.2*y

lemma plucker (a b p q : Vec) :
    D a b * D p q = D a p * D b q - D a q * D b p := by unfold D; ring

lemma splitAbs {x y z : ℤ} (e : z = x-y) (nz : z ≠ 0) (h : |x| = |y|) : |z| = 2*|x| := by
  rcases abs_eq_abs.mp h with l|l
  · omega
  rw [show z = 2*x by omega,abs_mul]
  norm_num

lemma balance {a b p q : Vec} (ab : D a b ≠ 0) (pq : D p q ≠ 0)
    (p' : |D a p| = |D b p|) (q' : |D a q| = |D b q|) :
    |D a b| * |D p q| = 2*(|D a p| * |D a q|) := by
  rw [q',← abs_mul,← abs_mul]
  apply splitAbs (plucker a b p q) (mul_ne_zero ab pq)
  rw [abs_mul,abs_mul,← p',← q',mul_comm]

lemma ParallelSum.info {a b p : Vec} (h : ParallelSum a b p) (ap : D a p ≠ 0) :
    |D a p| = |D b p| ∧ D a b ≠ 0 ∧ ∃ k : ℤ, |D a b| = 2*k*|D a p| := by
  obtain ⟨k,odd,eq⟩ := h
  have e : |D a p| = |D b p| ∧ |D a b| = 2*|k| * |D a p| := by
    rcases eq with ⟨x,y⟩|⟨x,y⟩
    · have l : D a p = D b p := by
        unfold D
        linear_combination p.2*x - p.1*y
      have r : D a b = -(2*k*D a p) := by
        unfold D
        linear_combination a.2*x - a.1*y
      rw [r,abs_neg,abs_mul,abs_mul,l]
      norm_num
    have l : D a p = -D b p := by
      unfold D
      linear_combination p.2*x - p.1*y
    have r : D a b = 2*k*D a p := by
      unfold D
      linear_combination -a.2*x + a.1*y
    rw [r,abs_mul,abs_mul,l,abs_neg]
    norm_num
  refine ⟨e.1,?_,|k|,e.2⟩
  have pk := abs_pos.mpr (show k ≠ 0 by omega)
  have pp := abs_pos.mpr ap
  exact abs_pos.mp (e.2.symm ▸ (by positivity : (0 : ℤ)<2*|k| * |D a p|))

def OddD (a b : Vec) := |D a b|%2 = 1

lemma OddD.nz {a b : Vec} (d : OddD a b) : D a b ≠ 0 := by
  unfold OddD at d
  intro e
  simp [e] at d

lemma OddD.swap {a b : Vec} (d : OddD a b) : OddD b a := by
  unfold OddD at *
  rwa [skewAbs]

lemma twoPairsAux {a b p q e : Vec} (nz : e ≠ (0,0))
    (ap : OddD a p) (aq : OddD a q) (bp : OddD b p) (bq : OddD b q)
    (even : ¬ OddD p q) (wa : TwoBlocked a e p q) (wb : TwoBlocked b e p q)
    (wp : TwoBlocked p e a b) (wq : TwoBlocked q e a b)
    (pe : D p e ≠ 0) (qe : D q e ≠ 0) : False := by
  obtain ⟨l,ab,k,r⟩ := (wp.relation pe ap.swap.nz bp.swap.nz).info ap.nz
  have u := ((wq.relation qe aq.swap.nz bq.swap.nz).info aq.nz).1
  have pq : D p q ≠ 0 := by
    rcases alt nz ab with h|h
    · exact ((wa.relation h ap.nz aq.nz).info ap.swap.nz).2.1
    exact ((wb.relation h bp.nz bq.nz).info bp.swap.nz).2.1
  have t := balance ab pq l u
  rw [r] at t
  have eq : k*|D p q| = |D a q| := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) (abs_ne_zero.mpr ap.nz))
    linear_combination t
  unfold OddD at even aq
  rw [← eq,Int.mul_emod,show |D p q|%2 = 0 by omega] at aq
  simp at aq

theorem twoPairs {a b p q e : Vec} (nz : e ≠ (0,0))
    (ap : OddD a p) (aq : OddD a q) (bp : OddD b p) (bq : OddD b q)
    (even : ¬ OddD p q) (even' : ¬ OddD a b)
    (wa : TwoBlocked a e p q) (wb : TwoBlocked b e p q)
    (wp : TwoBlocked p e a b) (wq : TwoBlocked q e a b) : False := by
  by_cases both : D p e ≠ 0 ∧ D q e ≠ 0
  · exact twoPairsAux nz ap aq bp bq even wa wb wp wq both.1 both.2
  have ae : D a e ≠ 0 := by
    by_contra h
    exact both ⟨(alt nz ap.nz).resolve_left (by simpa using h),
      (alt nz aq.nz).resolve_left (by simpa using h)⟩
  have be : D b e ≠ 0 := by
    by_contra h
    exact both ⟨(alt nz bp.nz).resolve_left (by simpa using h),
      (alt nz bq.nz).resolve_left (by simpa using h)⟩
  exact twoPairsAux nz ap.swap bp.swap aq.swap bq.swap even' wp wq wa wb ae be

end RunnerPlane

/-! With class sizes 2,1,1 and one even row, failure forces a signed
sum of three rows to vanish, unless the repeated class and the even
row are parallel. Support for Conjecture 1.20 of Yi, Gill, Kim
and Bu, arXiv:2610.40694v3. Credit: @abishekraom. -/

namespace RunnerPlane
open RunnerQuarter

lemma OddD.edge {a b : Vec} (h : OddD a b) : Edge (D a b : ℝ) := by
  unfold OddD at h
  have odd : D a b % 2 = 1 := by
    rcases le_total 0 (D a b) with l|l
    · rwa [abs_of_nonneg l] at h
    rw [abs_of_nonpos l] at h
    omega
  exact ⟨D a b / 2,by exact_mod_cast (show D a b = 2*(D a b/2)+1 by omega)⟩

lemma ThreeBlocked.indep {a b p q e : Vec} (w : ThreeBlocked a e b p q)
    (ap : OddD a p) (bp : OddD b p) (ae : D a e ≠ 0) : D a b ≠ 0 := by
  intro zero
  obtain ⟨s,t,l,r⟩ := span ae (D a p) 1
  have m := expand b a p s t
  rw [l,zero,Int.cast_zero,zero_mul,add_zero,mul_comm (D b p : ℝ)] at m
  have nz : (D a p : ℝ) ≠ 0 := by exact_mod_cast ap.nz
  exact w.noFirst s t (l.symm ▸ ap.edge) (by rw [r]; exact ⟨0,by norm_num⟩)
    (by rw [mul_left_cancel₀ nz m]; exact bp.edge)

lemma ThreeBlocked.bound {a b p q e : Vec} (w : ThreeBlocked a e b p q)
    (ap : OddD a p) (aq : OddD a q) (bp : OddD b p) (ae : D a e ≠ 0) :
    |D a b| = 2*|D a p| ∧ |D a b| = 2*|D a q| := by
  have h := w.ratios ae (w.indep ap bp ae) ap.nz aq.nz
  unfold OddD at ap aq
  omega

def NoSum (a p q : Vec) : Prop :=
  ∃ x y : ℝ, L a x y ≠ L p x y + L q x y ∧ L p x y ≠ L a x y + L q x y ∧
    L q x y ≠ L a x y + L p x y ∧ L a x y + L p x y + L q x y ≠ 0

lemma NoSum.exclude {a p q : Vec} (sep : NoSum a p q) (d : D p q ≠ 0)
    (x : |D a p| = |D p q|) (y : |D a q| = |D p q|) : False := by
  obtain ⟨s,t,n,m,l,k⟩ := sep
  rw [skewAbs] at x
  have h := expand a p q s t
  have nz : (D p q : ℝ) ≠ 0 := by exact_mod_cast d
  rcases abs_eq_abs.mp x with f|f <;> rcases abs_eq_abs.mp y with g|g <;>
    rw [f,g] at h <;> push_cast at h
  · apply n
    apply mul_left_cancel₀ nz
    linarith
  · apply l
    apply mul_left_cancel₀ nz
    linarith
  · apply m
    apply mul_left_cancel₀ nz
    linarith
  apply k
  apply mul_left_cancel₀ nz
  linarith

lemma mixedAux {a b p q e : Vec} (nz : e ≠ (0,0)) (ae : D a e ≠ 0)
    (ap : OddD a p) (aq : OddD a q) (bp : OddD b p) (bq : OddD b q)
    (pq : OddD p q) (sep : NoSum a p q)
    (wa : ThreeBlocked a e b p q) (wb : ThreeBlocked b e a p q)
    (wp : TwoBlocked p e a b) (wq : TwoBlocked q e a b) : False := by
  have ab := wa.indep ap bp ae
  obtain ⟨l,r⟩ := wa.bound ap aq bp ae
  have eq : |D a p| = |D b p| ∧ |D a q| = |D b q| := by
    by_cases be : D b e ≠ 0
    · obtain ⟨x,y⟩ := wb.bound bp bq ap be
      rw [skewAbs b a] at x y
      omega
    have pe := (alt nz bp.nz).resolve_left be
    have qe := (alt nz bq.nz).resolve_left be
    exact ⟨((wp.relation pe ap.swap.nz bp.swap.nz).info ap.nz).1,
      ((wq.relation qe aq.swap.nz bq.swap.nz).info aq.nz).1⟩
  have t := balance ab pq.nz eq.1 eq.2
  have f : |D p q| = |D a q| := by
    apply mul_left_cancel₀ (abs_ne_zero.mpr ab)
    rw [t,l]
    ring
  exact sep.exclude pq.nz (by omega) f.symm

theorem mixed {a b p q e : Vec} (nz : e ≠ (0,0))
    (ap : OddD a p) (aq : OddD a q) (bp : OddD b p) (bq : OddD b q)
    (pq : OddD p q) (sa : NoSum a p q) (sb : NoSum b p q)
    (wa : ThreeBlocked a e b p q) (wb : ThreeBlocked b e a p q)
    (wp : TwoBlocked p e a b) (wq : TwoBlocked q e a b) :
    D a e = 0 ∧ D b e = 0 := by
  constructor
  · by_contra ae
    exact mixedAux nz ae ap aq bp bq pq sa wa wb wp wq
  by_contra be
  exact mixedAux nz be bp bq ap aq pq sb wb wa wp.symm wq.symm

end RunnerPlane

/-! Translating in a direction preserving a chosen parallel class.
Support for Conjecture 1.20 of Yi, Gill, Kim and Bu,
arXiv:2610.40694v3. Credit: @abishekraom. -/
namespace RunnerPlane
open RunnerQuarter

lemma meetOrdered (a b : Ray) (le : |b.y| ≤ |a.y|) :
    ∃ u, Hit (a.val u) ∧ Hit (b.val u) := by
  let v := 2*b.y/a.y
  have nz : v ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) b.nz) a.nz
  have sm : |v| ≤ 2 := by
    unfold v
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2),div_le_iff₀ (abs_pos.mpr a.nz)]
    linarith
  have step (i : ℤ) : v ≠ 4*i := by
    intro eq
    rw [eq,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<4)] at sm
    have l : |(i : ℝ)| < 1 := by linarith
    have m : |i| < 1 := by exact_mod_cast l
    have z : i = 0 := by by_contra h; have := abs_pos.mpr h; omega
    exact nz (by simpa [z] using eq)
  obtain ⟨u,g⟩ := a.some
  obtain ⟨i,e⟩ := g
  obtain ⟨j,h⟩ := RunnerFour.coset (b.val u) v step
  refine ⟨u + 2*j/a.y,?_,?_⟩
  · convert edge (i+j) using 1
    unfold Ray.val at *
    rw [mul_add,mul_div_cancel₀ _ a.nz]
    push_cast
    linarith
  convert h using 1
  unfold Ray.val v
  ring

lemma meetAny (a b : Ray) : ∃ u, Hit (a.val u) ∧ Hit (b.val u) := by
  rcases le_total |b.y| |a.y| with le|le
  · exact meetOrdered a b le
  obtain ⟨u,h,k⟩ := meetOrdered b a le
  exact ⟨u,k,h⟩

theorem move {p a b : Vec} (da : D p a ≠ 0) (db : D p b ≠ 0) (s t : ℝ) :
    ∃ x y, Hit (L a x y) ∧ Hit (L b x y) ∧ ∀ c, D p c = 0 → L c x y = L c s t := by
  let r : Ray := ⟨L a s t,D p a,by exact_mod_cast da⟩
  let w : Ray := ⟨L b s t,D p b,by exact_mod_cast db⟩
  obtain ⟨u,h,k⟩ := meetAny r w
  have e (c : Vec) : L c (s-p.2*u) (t+p.1*u) = L c s t + D p c*u := by
    unfold D L
    push_cast
    ring
  refine ⟨s-p.2*u,t+p.1*u,?_,?_,?_⟩
  · rw [e]; assumption
  · rw [e]; assumption
  intro c hc
  rw [e,hc,Int.cast_zero,zero_mul,add_zero]

lemma oneTwo {a b c : Vec} (ab : OddD a b) (ac : OddD a c) (bc : OddD b c)
    {e f : Vec} (ne : e ≠ (0,0)) (nf : f ≠ (0,0)) :
    ∃ x y, Hit (L e x y) ∧ Hit (L f x y) ∧
      (Edge (L a x y) ∨ Edge (L b x y) ∨ Edge (L c x y)) := by
  have sel : ∃ p : Vec, (p = a ∨ p = b ∨ p = c) ∧ D p e ≠ 0 ∧ D p f ≠ 0 := by
    have u := alt ne ab.nz
    have v := alt ne ac.nz
    have w := alt ne bc.nz
    have i := alt nf ab.nz
    have j := alt nf ac.nz
    have k := alt nf bc.nz
    by_cases h : D a e ≠ 0 ∧ D a f ≠ 0
    · exact ⟨a,Or.inl rfl,h⟩
    by_cases g : D b e ≠ 0 ∧ D b f ≠ 0
    · exact ⟨b,Or.inr (Or.inl rfl),g⟩
    refine ⟨c,Or.inr (Or.inr rfl),?_,?_⟩
    · by_contra z
      have l := v.resolve_right (not_not.mpr z)
      have r := w.resolve_right (not_not.mpr z)
      exact i.elim (fun n => h ⟨l,n⟩) (fun n => g ⟨r,n⟩)
    by_contra z
    have l := j.resolve_right (not_not.mpr z)
    have r := k.resolve_right (not_not.mpr z)
    exact u.elim (fun n => h ⟨n,l⟩) (fun n => g ⟨n,r⟩)
  obtain ⟨p,h,pe,pf⟩ := sel
  obtain ⟨s,t,l,_⟩ := span pe 1 0
  obtain ⟨x,y,he,hf,g⟩ := move pe pf s t
  have ed : Edge (L p x y) := ⟨0,by rw [g p (by unfold D; ring),l]; norm_num⟩
  refine ⟨x,y,he,hf,?_⟩
  rcases h with rfl|rfl|rfl
  · exact Or.inl ed
  · exact Or.inr (Or.inl ed)
  exact Or.inr (Or.inr ed)

end RunnerPlane

/-! Realizing compatible cell indices by two half turns.
Support for Conjecture 1.20 of Yi, Gill, Kim and Bu,
arXiv:2610.40694v3. Credit: @abishekraom. -/
namespace RunnerPlane
open RunnerQuarter

def Zero (e : Vec) := e.1%2 = 0 ∧ e.2%2 = 0

lemma OddD.mod {a b : Vec} (h : OddD a b) : D a b % 2 = 1 := by
  unfold OddD at h
  rcases le_total 0 (D a b) with l|l
  · rwa [abs_of_nonneg l] at h
  rw [abs_of_nonpos l] at h
  omega

lemma evenD {a b : Vec} (h : ¬OddD a b) : D a b % 2 = 0 := by
  unfold OddD at h
  rcases le_total 0 (D a b) with l|l
  · rw [abs_of_nonneg l] at h
    omega
  rw [abs_of_nonpos l] at h
  omega

lemma Zero.mod {e : Vec} (h : Zero e) (a : Vec) : D e a % 2 = 0 := by
  unfold D
  rw [Int.sub_emod,Int.mul_emod,Int.mul_emod e.2,h.1,h.2]
  norm_num

lemma diag (a : Vec) : D a a % 2 = 0 := by simp [D,mul_comm]

def mask (a b : Vec) (i j : ℤ) (v : Vec) := i*D v b + j*D v a

lemma maskMod (a b : Vec) (i j : ℤ) (v : Vec) :
    mask a b i j v % 2 = (i%2*(D v b%2)%2+j%2*(D v a%2)%2)%2 := by
  unfold mask
  rw [Int.add_emod,Int.mul_emod,Int.mul_emod j]

lemma turn (x y : ℝ) (a b : Vec) (i j : ℤ) :
    ∃ s t, ∀ v : Vec, L v s t = L v x y + 2*(mask a b i j v : ℝ) := by
  refine ⟨x+2*(i*b.2+j*a.2), y-2*(i*b.1+j*a.1),fun v => ?_⟩
  unfold L mask D
  push_cast
  ring

lemma keep {x : ℝ} (h : Hit x) {i : ℤ} (m : i%2 = 0) : Hit (x + 2*i) := by
  obtain ⟨k,e⟩ := Int.dvd_of_emod_eq_zero m
  apply periodic h k
  rw [e]
  push_cast
  ring

lemma fixEven {e : Vec} (z : Zero e) {x : ℝ} (h : Hit x) (a b : Vec) (i j : ℤ) :
    Hit (x + 2*(mask a b i j e : ℝ)) := by
  apply keep h
  rw [maskMod,z.mod a,z.mod b]
  simp

lemma fixFirst {a b : Vec} (ab : OddD a b) {x : ℝ} {i : ℤ} (h : Cell x i) (j : ℤ) :
    Hit (x + 2*(mask a b i j a : ℝ)) := by
  apply cellHit h
  rw [Int.add_emod,maskMod,ab.mod,diag]
  simp only [mul_one,mul_zero,Int.zero_emod,add_zero]
  omega

lemma fixSecond {a b : Vec} (ab : OddD a b) {x : ℝ} {j : ℤ} (h : Cell x j) (i : ℤ) :
    Hit (x + 2*(mask a b i j b : ℝ)) := by
  apply cellHit h
  rw [Int.add_emod,maskMod,ab.swap.mod,diag]
  simp only [mul_one,mul_zero,Int.zero_emod,zero_add]
  omega

def Together (a b p q e : Vec) : Prop :=
  ∃ x y, Hit (L a x y) ∧ Hit (L b x y) ∧ Hit (L p x y) ∧ Hit (L q x y) ∧ Hit (L e x y)

lemma blockTwo {a b p q e : Vec} (z : Zero e) (ab : ¬OddD a b) (aq : OddD a q)
    (bq : OddD b q) (no : ¬ Together a b p q e) : TwoBlocked p e a b := by
  intro x y edgeP ok i j hi hj
  by_contra bad
  obtain ⟨k,hk⟩ := cellExists (L q x y)
  obtain ⟨s,t,r⟩ := turn x y a q i k
  apply no
  refine ⟨s,t,?_⟩
  simp only [r]
  refine ⟨fixFirst aq hi k,cellHit hj ?_,edgeHit edgeP _,fixSecond aq hk i,fixEven z ok _ _ _ _⟩
  have ba : ¬OddD b a := fun h => ab h.swap
  rw [Int.add_emod,maskMod,bq.mod,evenD ba]
  simp only [mul_one,mul_zero,Int.zero_emod,add_zero]
  omega

lemma blockThree {a b p q e : Vec} (z : Zero e) (bp : OddD b p) (bq : OddD b q)
    (pq : OddD p q) (no : ¬ Together a b p q e) : ThreeBlocked a e b p q := by
  intro x y edgeA ok i j k hi hj hk
  by_contra bad
  obtain ⟨s,t,r⟩ := turn x y b p i j
  apply no
  refine ⟨s,t,?_⟩
  simp only [r]
  refine ⟨edgeHit edgeA _,fixFirst bp hi j,fixSecond bp hj i,cellHit hk ?_,fixEven z ok _ _ _ _⟩
  rw [Int.add_emod,maskMod,pq.swap.mod,bq.swap.mod]
  simp only [mul_one]
  omega

end RunnerPlane

/-! The residual patterns at full binary rank. Support for
Conjecture 1.20 of Yi, Gill, Kim and Bu, arXiv:2610.40694v3.
Credit: @abishekraom. -/
namespace RunnerPlane
open RunnerQuarter

lemma Together.swap {a b p q e : Vec} (h : Together a b p q e) : Together b a p q e := by
  obtain ⟨s,t,x,y,z⟩ := h
  exact ⟨s,t,y,x,z⟩

lemma Together.tail {a b p q e : Vec} (h : Together a b p q e) : Together a b q p e := by
  obtain ⟨s,t,x,y,z,u,v⟩ := h
  exact ⟨s,t,x,y,u,z,v⟩

lemma Together.pairs {a b p q e : Vec} (h : Together a b p q e) : Together p q a b e := by
  obtain ⟨s,t,x,y,z,u,v⟩ := h
  exact ⟨s,t,z,u,x,y,v⟩

theorem doubleDouble {a b p q e : Vec} (nz : e ≠ (0,0)) (z : Zero e)
    (ap : OddD a p) (aq : OddD a q) (bp : OddD b p) (bq : OddD b q)
    (even : ¬ OddD p q) (even' : ¬ OddD a b) : Together a b p q e := by
  by_contra no
  exact twoPairs nz ap aq bp bq even even'
    (blockTwo z even bp.swap bq.swap (fun h => no h.pairs))
    (blockTwo z even ap.swap aq.swap (fun h => no h.tail.pairs))
    (blockTwo z even' aq bq no) (blockTwo z even' ap bp (fun h => no h.tail))

theorem doubleSingle {a b p q e : Vec} (nz : e ≠ (0,0)) (z : Zero e)
    (ap : OddD a p) (aq : OddD a q) (bp : OddD b p) (bq : OddD b q)
    (pq : OddD p q) (ab : ¬OddD a b) (sa : NoSum a p q) (sb : NoSum b p q)
    (three : ∃ s t, Hit (L a s t) ∧ Hit (L b s t) ∧ Hit (L e s t)) :
    Together a b p q e := by
  by_contra no
  obtain ⟨ae,be⟩ := mixed nz ap aq bp bq pq sa sb (blockThree z bp bq pq no)
    (blockThree z ap aq pq (fun h => no h.swap))
    (blockTwo z ab aq bq no) (blockTwo z ab ap bp (fun h => no h.tail))
  have pe := (alt nz ap.nz).resolve_left (not_not.mpr ae)
  have qe := (alt nz aq.nz).resolve_left (not_not.mpr ae)
  obtain ⟨s,t,x,y,u⟩ := three
  obtain ⟨r,w,hp,hq,stay⟩ := move (rev pe) (rev qe) s t
  exact no ⟨r,w,by rwa [stay a (by rw [skew,ae,neg_zero])],
    by rwa [stay b (by rw [skew,be,neg_zero])],hp,hq,
    by rwa [stay e (by unfold D; ring)]⟩

lemma edgeTwo {a b c e f : Vec} (bc : OddD b c) (ze : Zero e) (zf : Zero f)
    {x y : ℝ} (he : Hit (L e x y)) (hf : Hit (L f x y)) (ed : Edge (L a x y)) :
    Together a b c e f := by
  obtain ⟨i,hi⟩ := cellExists (L b x y)
  obtain ⟨j,hj⟩ := cellExists (L c x y)
  obtain ⟨s,t,r⟩ := turn x y b c i j
  refine ⟨s,t,?_⟩
  simp only [r]
  exact ⟨edgeHit ed _,fixFirst bc hi j,fixSecond bc hj i,
    fixEven ze he _ _ _ _,fixEven zf hf _ _ _ _⟩

theorem threeColors {a b c e f : Vec} (ab : OddD a b) (ac : OddD a c) (bc : OddD b c)
    (ne : e ≠ (0,0)) (nf : f ≠ (0,0)) (ze : Zero e) (zf : Zero f) :
    Together a b c e f := by
  obtain ⟨x,y,he,hf,ha|hb|hc⟩ := oneTwo ab ac bc ne nf
  · exact edgeTwo bc ze zf he hf ha
  · exact (edgeTwo ac ze zf he hf hb).swap
  obtain ⟨s,t,h,i,j,k⟩ := edgeTwo ab ze zf he hf hc
  exact ⟨s,t,i,j,h,k⟩

end RunnerPlane

/-! The original speed direction and its smaller subsets, retained
under changes of plane basis. Support for Yi, Gill, Kim and Bu,
arXiv:2610.40694v3, Conjecture 1.20. Credit: @abishekraom. -/
namespace RunnerPlane
open Finset RunnerQuarter RunnerShift OMA.S_barely_lonely_runners_sum_triple

def On (V : Finset ℕ) (f : ℕ → Vec) : Prop := ∃ x y, ∀ v ∈ V, L (f v) x y = v
def Wins (V : Finset ℕ) (f : ℕ → Vec) : Prop := ∃ x y, ∀ v ∈ V, Hit (L (f v) x y)

structure Data (V : Finset ℕ) (f : ℕ → Vec) : Prop where
  card : V.card = 5
  pos : ∀ v ∈ V, 0 < v
  free : Free V
  orig : On V f

variable {V : Finset ℕ} {f : ℕ → Vec}

lemma Data.nonzero (d : Data V f) {v : ℕ} (h : v ∈ V) : f v ≠ (0,0) := by
  intro eq
  obtain ⟨x,y,r⟩ := d.orig
  have p := r v h
  have z : L (f v) x y = 0 := by simp [L,eq]
  have u : (0 : ℝ) < v := by exact_mod_cast d.pos v h
  exact u.ne' (p.symm.trans z)

lemma Data.sep (d : Data V f) {a p q : ℕ} (ha : a ∈ V) (hp : p ∈ V) (hq : q ∈ V)
    (ap : OddD (f a) (f p)) (aq : OddD (f a) (f q)) (pq : OddD (f p) (f q)) :
    NoSum (f a) (f p) (f q) := by
  have ne {i j : ℕ} (h : OddD (f i) (f j)) : i ≠ j := by
    rintro rfl
    exact h.nz (by unfold D; ring)
  obtain ⟨l,m,n⟩ := RunnerFour.noRelation d.free ha hp hq (ne ap) (ne aq) (ne pq)
  obtain ⟨s,t,r⟩ := d.orig
  refine ⟨s,t,?_⟩
  rw [r a ha,r p hp,r q hq]
  have := d.pos a ha
  exact_mod_cast (show a ≠ p+q ∧ p ≠ a+q ∧ q ≠ a+p ∧ a+p+q ≠ 0 by omega)

lemma fromQuarter {x : ℝ} (h : 1/4 ≤ nearestIntDist x) : Hit (4*x) := by
  by_contra bad
  obtain ⟨k,e⟩ := gap bad
  have := h.trans (round_le x k)
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<4)] at e
  linarith

lemma Data.sub (d : Data V f) {W : Finset ℕ} (inc : W ⊆ V) (size : W.card ≤ 4) :
    Wins W f := by
  have pos (v : ℕ) (hv : v ∈ W) := d.pos v (inc hv)
  have fr : Free W := fun a ha b hb ne h => d.free a (inc ha) b (inc hb) ne (inc h)
  obtain ⟨t,h⟩ := RunnerGrid.prior 5 (by decide) RunnerGrid.fourPrior W (by omega) pos fr
  obtain ⟨x,y,r⟩ := d.orig
  refine ⟨4*t*x,4*t*y,fun v hv => ?_⟩
  have eq : L (f v) (4*t*x) (4*t*y) = 4*(v*t) := by
    have l := r v (inc hv)
    unfold L at *
    linear_combination 4*t*l
  rw [eq]
  apply fromQuarter
  norm_num at h
  exact h v hv

lemma Data.triple (d : Data V f) {a b e : ℕ} (ha : a ∈ V) (hb : b ∈ V) (he : e ∈ V) :
    ∃ s t, Hit (L (f a) s t) ∧ Hit (L (f b) s t) ∧ Hit (L (f e) s t) := by
  have inc : ({a,b,e} : Finset ℕ) ⊆ V := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  have sz : ({a,b,e} : Finset ℕ).card ≤ 4 := by
    have := card_insert_le a ({b,e} : Finset ℕ)
    have := card_insert_le b ({e} : Finset ℕ)
    rw [card_singleton] at this
    omega
  simpa only [Wins,forall_mem_insert,mem_singleton,forall_eq] using d.sub inc sz

lemma togetherWins {a b c d e : ℕ} (cover : V ⊆ {a,b,c,d,e})
    (h : Together (f a) (f b) (f c) (f d) (f e)) : Wins V f := by
  obtain ⟨s,t,r⟩ := h
  have u : ∀ v ∈ ({a,b,c,d,e} : Finset ℕ), Hit (L (f v) s t) := by
    simpa only [forall_mem_insert,mem_singleton,forall_eq] using r
  exact ⟨s,t,fun v hv => u v (cover hv)⟩

lemma Data.single (d : Data V f) {p : Vec} {a : ℕ} (ha : a ∈ V) (odd : OddD (f a) p)
    (other : ∀ v ∈ V, OddD (f v) p → v = a) : Wins V f := by
  obtain ⟨x,y,h⟩ := d.sub (erase_subset a V) (by rw [card_erase_of_mem ha,d.card])
  obtain ⟨i,hi⟩ := cellExists (L (f a) x y)
  obtain ⟨s,t,r⟩ := turn x y (f a) p i 0
  refine ⟨s,t,fun v hv => ?_⟩
  rw [r]
  by_cases eq : v = a
  · subst v
    exact fixFirst odd hi 0
  apply keep (h _ (mem_erase.mpr ⟨eq,hv⟩))
  have m := evenD (fun z => eq (other v hv z))
  simp [mask,Int.mul_emod i (D (f v) p) 2,m]

end RunnerPlane

/-! Binary colors of a plane of integer speeds.
Support for Conjecture 1.20 of Yi, Gill, Kim and Bu,
arXiv:2610.40694v3. Credit: @abishekraom. -/
namespace RunnerPlane
open Finset RunnerQuarter

def color (a : Vec) : Vec := (a.1%2,a.2%2)
def red : Vec := (1,0)
def green : Vec := (0,1)
def blue : Vec := (1,1)

lemma colors (a : Vec) : Zero a ∨ color a = red ∨ color a = green ∨ color a = blue := by
  simp only [Zero,color,red,green,blue,Prod.mk.injEq]
  omega

lemma colored {a : Vec} (h : ¬Zero a) : color a = red ∨ color a = green ∨ color a = blue :=
  (colors a).resolve_left h

lemma colorD (a b : Vec) : D a b%2 = D (color a) (color b)%2 := by
  unfold D color
  dsimp
  rw [Int.sub_emod,Int.mul_emod,Int.mul_emod a.2,← Int.sub_emod]

lemma odd_iff {a b : Vec} : OddD a b ↔ ¬Zero a ∧ ¬Zero b ∧ color a ≠ color b := by
  constructor
  · intro h
    refine ⟨fun z => ?_,fun z => ?_,fun eq => ?_⟩
    · have := z.mod b
      have := h.mod
      omega
    · have := z.mod a
      have := h.swap.mod
      omega
    have e := h.mod
    rw [colorD,eq,diag] at e
    contradiction
  rintro ⟨ha,hb,ne⟩
  by_contra n
  have e := evenD n
  rw [colorD] at e
  rcases colored ha with l|l|l <;> rcases colored hb with r|r|r <;>
    rw [l,r] at ne e <;> contradiction

lemma sameColor {a b : Vec} (h : color a = color b) (na : ¬Zero a) : ¬Zero b := by
  simp only [color,Prod.mk.injEq] at h
  unfold Zero at *
  omega

lemma collide {a b c : Vec} (ab : OddD a b) (ac : OddD a c) (bc : OddD b c)
    {v : Vec} (h : ¬Zero v) : color v = color a ∨ color v = color b ∨ color v = color c := by
  obtain ⟨na,nb,x⟩ := odd_iff.mp ab
  obtain ⟨_,nc,y⟩ := odd_iff.mp ac
  have z := (odd_iff.mp bc).2.2
  have i := colored na
  have j := colored nb
  have k := colored nc
  have l := colored h
  grind

end RunnerPlane

/-! With no even row there is a quarter-grid point.
Support for Conjecture 1.20 of Yi, Gill, Kim and Bu,
arXiv:2610.40694v3. Credit: @abishekraom. -/
namespace RunnerPlane
open Finset RunnerQuarter

variable {V : Finset ℕ} {f : ℕ → Vec}

def groupOf (V : Finset ℕ) (f : ℕ → Vec) (p : Vec) := V.filter (fun v => color (f v) = p)

lemma rare (V : Finset ℕ) (f : ℕ → Vec) (card : V.card = 5) :
    ∃ p : Vec, ¬Zero p ∧ color p = p ∧ (groupOf V f p).card ≤ 1 := by
  have dis {p q : Vec} (h : p ≠ q) : Disjoint (groupOf V f p) (groupOf V f q) := by
    exact disjoint_left.mpr (fun _ l r => h ((mem_filter.mp l).2.symm.trans (mem_filter.mp r).2))
  have size : (groupOf V f red ∪ groupOf V f green ∪ groupOf V f blue).card ≤ 5 := by
    rw [← card]
    exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (filter_subset _ _))
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨dis (by decide : red ≠ blue),dis (by decide : green ≠ blue)⟩),
    card_union_of_disjoint (dis (by decide : red ≠ green))] at size
  by_cases h : (groupOf V f red).card ≤ 1
  · exact ⟨red,by unfold Zero red; decide,rfl,h⟩
  by_cases k : (groupOf V f green).card ≤ 1
  · exact ⟨green,by unfold Zero green; decide,rfl,k⟩
  exact ⟨blue,by unfold Zero blue; decide,rfl,by omega⟩

lemma quarterLine {p : Vec} (v : Vec) (h : OddD v p) (i j : ℤ) :
    Hit (L v (p.2+2*(i : ℝ)) (-(p.1 : ℝ)+2*(j : ℝ))) := by
  convert edgeHit h.edge (v.1*i+v.2*j) using 1
  unfold L D
  push_cast
  ring

lemma noEven (card : V.card = 5) (ne : ∀ v ∈ V, ¬Zero (f v)) : Wins V f := by
  obtain ⟨p,nz,cp,small⟩ := rare V f card
  by_cases m : (groupOf V f p).Nonempty
  · obtain ⟨v,hv⟩ := m
    have wn := ne v (mem_filter.mp hv).1
    have e : ∃ i j : ℤ, Hit (L (f v) (p.2+2*(i : ℝ)) (-(p.1 : ℝ)+2*(j : ℝ))) := by
      by_cases g : Hit (L (f v) (p.2 : ℝ) (-(p.1 : ℝ)))
      · exact ⟨0,0,by simpa using g⟩
      have h := flip g
      unfold Zero at wn
      by_cases a : (f v).1%2 = 1
      · have r : ((f v).1 : ℝ) = 2*(((f v).1/2 : ℤ) : ℝ)+1 := by
          exact_mod_cast (show (f v).1 = 2*((f v).1/2)+1 by omega)
        refine ⟨1,0,periodic h ((f v).1/2) ?_⟩
        unfold L
        push_cast
        linarith
      have r : ((f v).2 : ℝ) = 2*(((f v).2/2 : ℤ) : ℝ)+1 := by
        exact_mod_cast (show (f v).2 = 2*((f v).2/2)+1 by omega)
      refine ⟨0,1,periodic h ((f v).2/2) ?_⟩
      unfold L
      push_cast
      linarith
    obtain ⟨i,j,h⟩ := e
    refine ⟨p.2+2*(i : ℝ),-(p.1 : ℝ)+2*(j : ℝ),fun w hw => ?_⟩
    by_cases eq : w = v
    · subst w
      exact h
    apply quarterLine _ _ i j
    refine odd_iff.mpr ⟨ne w hw,nz,?_⟩
    intro e'
    exact eq (card_le_one.mp small w (mem_filter.mpr ⟨hw,e'.trans cp⟩) v hv)
  refine ⟨p.2+2*((0 : ℤ) : ℝ),-(p.1 : ℝ)+2*((0 : ℤ) : ℝ),fun v hv =>
    quarterLine _ (odd_iff.mpr ⟨ne v hv,nz,fun e => m ⟨v,mem_filter.mpr ⟨hv,e.trans cp⟩⟩⟩) 0 0⟩

end RunnerPlane

/-! Assembly of the binary patterns. Support for
Conjecture 1.20 of Yi, Gill, Kim and Bu, arXiv:2610.40694v3.
Credit: @abishekraom. -/
namespace RunnerPlane
open Finset

def Full (V : Finset ℕ) (f : ℕ → Vec) : Prop := ∃ a ∈ V, ∃ b ∈ V, OddD (f a) (f b)

variable {V : Finset ℕ} {f : ℕ → Vec}

lemma OddD.different {a b : ℕ} (h : OddD (f a) (f b)) : a ≠ b := by
  rintro rfl
  exact h.nz (by unfold D; ring)

lemma Full.partner (full : Full V f) {a : ℕ} (n : ¬Zero (f a)) :
    ∃ p ∈ V, OddD (f p) (f a) := by
  obtain ⟨x,hx,y,hy,h⟩ := full
  obtain ⟨l,r,e⟩ := odd_iff.mp h
  by_cases eq : color (f x) = color (f a)
  · exact ⟨y,hy,odd_iff.mpr ⟨r,n,fun h => e (eq.trans h.symm)⟩⟩
  exact ⟨x,hx,odd_iff.mpr ⟨l,n,eq⟩⟩

lemma another (d : Data V f) (no : ¬ Wins V f) {a p : ℕ} (hp : p ∈ V)
    (op : OddD (f p) (f a)) : ∃ q ∈ V, OddD (f q) (f a) ∧ q ≠ p := by
  by_contra! bad
  exact no (d.single hp op bad)

lemma extra {a b c e : ℕ} (d : Data V f) (ma : a ∈ V) (mb : b ∈ V) (mc : c ∈ V)
    (me : e ∈ V) (na : ¬Zero (f a)) (nb : ¬Zero (f b)) (nc : ¬Zero (f c))
    (z : Zero (f e)) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ u ∈ V, u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ V ⊆ {a,b,c,e,u} := by
  have ae : a ≠ e := fun h => na (h.symm ▸ z)
  have be : b ≠ e := fun h => nb (h.symm ▸ z)
  have ce : c ≠ e := fun h => nc (h.symm ▸ z)
  let W : Finset ℕ := {a,b,c,e}
  have sz : W.card = 4 := by simp [W,ab,ac,bc,ae,be,ce]
  have inc : W ⊆ V := by
    intro x hx
    simp only [W,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have size : (V \ W).card = 1 := by rw [card_sdiff_of_subset inc,d.card,sz]
  obtain ⟨u,h⟩ := card_eq_one.mp size
  have mem : u ∈ V \ W := by simp [h]
  obtain ⟨hu,ne⟩ := mem_sdiff.mp mem
  simp only [W,mem_insert,mem_singleton,not_or] at ne
  refine ⟨u,hu,ne.1,ne.2.1,ne.2.2.1,fun v hv => ?_⟩
  by_cases vw : v ∈ W
  · simp only [W,mem_insert,mem_singleton] at vw
    simp only [mem_insert,mem_singleton]
    tauto
  have vu := mem_sdiff.mpr ⟨hv,vw⟩
  rw [h,mem_singleton] at vu
  simp [vu]

lemma cover5 {a b p q e : ℕ} (d : Data V f)
    (ma : a ∈ V) (mb : b ∈ V) (mp : p ∈ V) (mq : q ∈ V) (me : e ∈ V)
    (ap : OddD (f a) (f p)) (bp : OddD (f b) (f p)) (aq : OddD (f a) (f q))
    (bq : OddD (f b) (f q)) (z : Zero (f e)) (ab : a ≠ b) (pq : p ≠ q) :
    V ⊆ {a,b,p,q,e} := by
  have ae : a ≠ e := fun h => (odd_iff.mp ap).1 (h.symm ▸ z)
  have be : b ≠ e := fun h => (odd_iff.mp bp).1 (h.symm ▸ z)
  have pe : p ≠ e := fun h => (odd_iff.mp ap).2.1 (h.symm ▸ z)
  have qe : q ≠ e := fun h => (odd_iff.mp aq).2.1 (h.symm ▸ z)
  have sz : ({a,b,p,q,e} : Finset ℕ).card = 5 := by
    simp [ab,pq,ae,be,pe,qe,ap.different,bp.different,aq.different,bq.different]
  have inc : ({a,b,p,q,e} : Finset ℕ) ⊆ V := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (eq_of_subset_of_card_le inc (by rw [sz,d.card])).symm.subset

lemma repeatCase (d : Data V f) (full : Full V f) (no : ¬Wins V f) {a b e : ℕ}
    (ma : a ∈ V) (mb : b ∈ V) (me : e ∈ V) (z : Zero (f e))
    (n : ¬Zero (f a)) (eq : color (f a) = color (f b)) (ne : a ≠ b) : False := by
  obtain ⟨p,mp,pa⟩ := full.partner n
  obtain ⟨q,mq,qa,qp⟩ := another d no mp pa
  have same {x : Vec} (h : OddD (f a) x) : OddD (f b) x := by
    obtain ⟨_,u,v⟩ := odd_iff.mp h
    exact odd_iff.mpr ⟨sameColor eq n,u,eq ▸ v⟩
  have bp := same pa.swap
  have bq := same qa.swap
  have ab : ¬OddD (f a) (f b) := fun h => (odd_iff.mp h).2.2 eq
  apply no
  apply togetherWins (cover5 d ma mb mp mq me pa.swap bp qa.swap bq z ne qp.symm)
  by_cases pq : OddD (f p) (f q)
  · exact doubleSingle (d.nonzero me) z pa.swap qa.swap bp bq pq ab
      (d.sep ma mp mq pa.swap qa.swap pq) (d.sep mb mp mq bp bq pq) (d.triple ma mb me)
  exact doubleDouble (d.nonzero me) z pa.swap qa.swap bp bq pq ab

theorem fullWins (d : Data V f) (full : Full V f) : Wins V f := by
  by_contra no
  obtain ⟨e,me,z⟩ : ∃ e ∈ V, Zero (f e) := by
    by_contra! h
    exact no (noEven d.card h)
  have diff {i j : ℕ} (mi : i ∈ V) (mj : j ∈ V) (ni : ¬Zero (f i)) (ij : i ≠ j) :
      color (f i) ≠ color (f j) := fun h => repeatCase d full no mi mj me z ni h ij
  obtain ⟨a,ma,b,mb,ab⟩ := full
  obtain ⟨c,mc,ca,cb⟩ := another d no mb ab.swap
  obtain ⟨na,nb,_⟩ := odd_iff.mp ab
  have nc := (odd_iff.mp ca).1
  have bc := odd_iff.mpr ⟨nb,nc,diff mb mc nb cb.symm⟩
  obtain ⟨u,mu,ua,ub,uc,inc⟩ := extra d ma mb mc me na nb nc z ab.different
    ca.different.symm cb.symm
  have zu : Zero (f u) := by
    by_contra nu
    rcases collide ab ca.swap bc nu with h|h|h
    · exact diff mu ma nu ua h
    · exact diff mu mb nu ub h
    exact diff mu mc nu uc h
  exact no (togetherWins inc (threeColors ab ca.swap bc (d.nonzero me) (d.nonzero mu) z zu))

end RunnerPlane

/-! Saturation at two, preserving the full real plane and the
original speed direction. Support for arXiv:2610.40694v3,
Conjecture 1.20 of Yi, Gill, Kim and Bu. Credit: @abishekraom. -/

namespace RunnerPlane
open Finset RunnerQuarter
variable {V : Finset ℕ} {f : ℕ → Vec}

def Included (V : Finset ℕ) (f g : ℕ → Vec) : Prop :=
  ∀ x y : ℝ, ∃ s t : ℝ, ∀ v ∈ V, L (g v) s t = L (f v) x y

lemma Included.on {g : ℕ → Vec} (inc : Included V f g) (h : On V f) : On V g := by
  obtain ⟨x,y,u⟩ := h
  obtain ⟨s,t,l⟩ := inc x y
  exact ⟨s,t,fun v hv => (l v hv).trans (u v hv)⟩

lemma Included.wins {g : ℕ → Vec} (inc : Included V f g) (h : Wins V f) : Wins V g := by
  obtain ⟨x,y,u⟩ := h
  obtain ⟨s,t,l⟩ := inc x y
  exact ⟨s,t,fun v hv => by rw [l v hv]; exact u v hv⟩

lemma commonLine (no : ¬Full V f) :
    (∀ v ∈ V, (f v).1%2 = 0) ∨ ∃ k : ℤ, ∀ v ∈ V, ((f v).2 - k*(f v).1)%2 = 0 := by
  by_cases h : ∀ v ∈ V, (f v).1%2 = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨a,ma,ha⟩ := h
  have odd : (f a).1%2 = 1 := by omega
  refine Or.inr ⟨(f a).2,fun v hv => ?_⟩
  have z := evenD (a := f a) (b := f v) (fun e => no ⟨a,ma,v,hv,e⟩)
  unfold D at z
  rw [Int.sub_emod, Int.mul_emod (f a).1,odd,one_mul,Int.emod_emod] at z
  rw [Int.sub_emod]
  exact z

lemma descendPlane (no : ¬Full V f) {a b : ℕ} (ma : a ∈ V) (mb : b ∈ V) :
    ∃ g, Included V f g ∧ Included V g f ∧ D (f a) (f b) = 2*D (g a) (g b) := by
  rcases commonLine no with h|⟨k,h⟩
  · let g : ℕ → Vec := fun v => ((f v).1/2,(f v).2)
    have i (v : ℕ) (hv : v ∈ V) : (f v).1 = 2*(g v).1 := by
      unfold g
      dsimp
      have := h v hv
      omega
    have r (v : ℕ) (hv : v ∈ V) : ((f v).1 : ℝ) = 2*(g v).1 := by exact_mod_cast i v hv
    refine ⟨g,fun x y => ⟨2*x,y,fun v hv => ?_⟩,fun x y => ⟨x/2,y,fun v hv => ?_⟩,?_⟩
    · unfold L
      rw [r v hv]
      dsimp [g]
      ring
    · unfold L
      rw [r v hv]
      dsimp [g]
      ring
    unfold D
    rw [i a ma,i b mb]
    dsimp [g]
    ring
  let g : ℕ → Vec := fun v => ((f v).1,((f v).2-k*(f v).1)/2)
  have i (v : ℕ) (hv : v ∈ V) : (f v).2 = 2*(g v).2 + k*(f v).1 := by
    dsimp [g]
    have := h v hv
    omega
  have r (v : ℕ) (hv : v ∈ V) : ((f v).2 : ℝ) = 2*(g v).2 + k*(f v).1 := by
    exact_mod_cast i v hv
  refine ⟨g,fun x y => ⟨x+k*y,2*y,fun v hv => ?_⟩,
    fun x y => ⟨x-k*y/2,y/2,fun v hv => ?_⟩,?_⟩
  · unfold L
    rw [r v hv]
    dsimp [g]
    ring
  · unfold L
    rw [r v hv]
    dsimp [g]
    ring
  unfold D
  rw [i a ma,i b mb]
  dsimp [g]
  ring

theorem saturated (d : Data V f) {a b : ℕ} (ma : a ∈ V) (mb : b ∈ V)
    (indep : D (f a) (f b) ≠ 0) : Wins V f := by
  generalize measure : (D (f a) (f b)).natAbs = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases full : Full V f
    · exact fullWins d full
    obtain ⟨g,forward,back,eq⟩ := descendPlane full ma mb
    have ne : D (g a) (g b) ≠ 0 := by omega
    have lt : (D (g a) (g b)).natAbs < n := by omega
    exact back.wins (ih _ lt ⟨d.card,d.pos,d.free,forward.on d.orig⟩ ne rfl)

theorem planeFive : Planes 5 := by
  intro V card pos free w zx zy
  obtain ⟨a,ma,za⟩ := zx
  obtain ⟨b,mb,nb⟩ := zy
  let f : ℕ → Vec := fun v => (v,w v)
  have orig : On V f := ⟨1,0,fun v _ => by simp [L,f]⟩
  have nz : D (f a) (f b) ≠ 0 := by
    simpa [D,f,za] using And.intro (pos a ma).ne' nb
  obtain ⟨s,t,h⟩ := saturated (f := f) ⟨card,pos,free,orig⟩ ma mb nz
  refine ⟨s/4,t/4,fun v hv => ?_⟩
  obtain ⟨k,l,u⟩ := h v hv
  simp only [L,f,Int.cast_natCast] at l u
  norm_num
  unfold OMA.S_barely_lonely_runners_sum_triple.nearestIntDist
  let j := round ((v : ℝ)*(s/4)+w v*(t/4))
  change 1/4 ≤ |(v : ℝ)*(s/4)+w v*(t/4)-(j : ℝ)|
  rcases le_or_gt j k with lo|hi
  · have bound : (j : ℝ) ≤ k := by exact_mod_cast lo
    exact le_trans (by linarith) (le_abs_self _)
  have bound : (k : ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
  exact le_trans (by linarith) (neg_le_abs _)

theorem boundedFive (base : Bounded 5 10000) (V : Finset ℕ) (card : V.card = 5)
    (pos : ∀ v ∈ V, 0 < v) (free : Free V) : RunnerShift.Labels 5 V :=
  five base planeFive V card pos free

end RunnerPlane


namespace RunnerPlane
open Finset RunnerQuarter RunnerShift OMA.R_barely_lonely_runners_sum_triple_R2

def SixSeven : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 7 → ∀ V : Finset ℕ, V.card = n →
    (∀ v ∈ V, 0 < v) → Free V → Labels n V

theorem fiveML (base : Bounded 5 10000) (V : Finset ℕ) (card : V.card = 5)
    (pos : ∀ v ∈ V, 0 < v) (free : Free V) :
    1/5 ≤ OMA.S_barely_lonely_runners_sum_triple.ML V := by
  obtain ⟨k,_,pair⟩ := boundedFive base V card pos free
  simpa using realize (card_pos.mp (by omega)) pos (by decide : 0 < 5) k pair

theorem child (base : Bounded 5 10000) (rest : SixSeven) : H1 := by
  apply RunnerFour.smallStep
  intro n lo hi V card pos free
  by_cases eq : n = 5
  · rw [eq] at card ⊢
    exact boundedFive base V card pos free
  exact rest n (by omega) hi V card pos free

end RunnerPlane


/-! Selecting a modulus with one persistent unit and no zero entries
in the bounded five-speed problem. Support for Yi, Gill, Kim
and Bu, arXiv:2610.40694v3 Conjecture 1.20. Credit: @abishekraom. -/

namespace RunnerSieve
open RunnerPlane RunnerShift RunnerQuarter Finset

def primes : Finset ℕ := {2,5,7,11,13,17,19,23,29,31}

lemma miss {m : ℕ} (pos : 0 < m) (small : m ≤ 40000000000) :
    ∃ p ∈ primes, ¬p ∣ m := by
  by_contra! all
  have d2 := all 2 (by decide)
  have d10 : 10 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 2 5) d2 (all 5 (by decide))
  have d70 : 70 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 10 7) d10 (all 7 (by decide))
  have d770 : 770 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 70 11) d70 (all 11 (by decide))
  have d10010 : 10010 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 770 13) d770 (all 13 (by decide))
  have d170170 : 170170 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 10010 17) d10010 (all 17 (by decide))
  have d3233230 : 3233230 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 170170 19) d170170 (all 19 (by decide))
  have d74364290 : 74364290 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 3233230 23) d3233230 (all 23 (by decide))
  have d2156564410 : 2156564410 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 74364290 29) d74364290 (all 29 (by decide))
  have d66853496710 : 66853496710 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 2156564410 31) d2156564410 (all 31 (by decide))
  have := Nat.le_of_dvd pos d66853496710
  omega

def Setup (V : Finset ℕ) (a p : ℕ) : Prop :=
  a ∈ V ∧ ¬2 ∣ a ∧ ¬5 ∣ a ∧ p ∈ primes ∧ ¬p ∣ a ∧
    (∀ v ∈ V, ¬5*p ∣ v) ∧ (p = 2 ∨ ∃ v ∈ V, 10 ∣ v)

variable {V : Finset ℕ}

lemma chooseBase (pos : ∀ v ∈ V, 0 < v) (top : ∀ v ∈ V, v ≤ 10000)
    (few : (V.filter (fun v => 5 ∣ v)).card ≤ 2)
    {a : ℕ} (ma : a ∈ V) (oa : ¬2 ∣ a) (ua : ¬5 ∣ a) : ∃ p, Setup V a p := by
  by_cases easy : ∀ v ∈ V, ¬10 ∣ v
  · exact ⟨2,ma,oa,ua,by decide,oa,easy,Or.inl rfl⟩
  push Not at easy
  let W := V.filter (fun v => 5 ∣ v)
  let f := fun v : ℕ => v/5
  have good (v : ℕ) (hv : v ∈ W) : 0 < f v ∧ f v ≤ 2000 := by
    obtain ⟨h,d⟩ := mem_filter.mp hv
    have := pos v h
    have := top v h
    unfold f
    omega
  have lo : 0 < ∏ v ∈ W, f v := Finset.prod_pos (fun v hv => (good v hv).1)
  have ub : ∏ v ∈ W, f v ≤ 4000000 := by
    calc
      _ ≤ ∏ _v ∈ W, (2000 : ℕ) := prod_le_prod' (fun v hv => (good v hv).2)
      _ = 2000^W.card := prod_const _
      _ ≤ 2000^2 := Nat.pow_le_pow_right (by decide) few
      _ = 4000000 := by decide
  obtain ⟨p,hp,nd⟩ := miss (Nat.mul_pos (pos a ma) lo) (Nat.mul_le_mul (top a ma) ub)
  refine ⟨p,ma,oa,ua,hp,fun l => nd (dvd_mul_of_dvd_left l _),?_,Or.inr easy⟩
  intro v hv h
  apply nd
  apply dvd_mul_of_dvd_right
  have d : 5 ∣ v := (dvd_mul_right _ _).trans h
  apply dvd_trans _ (dvd_prod_of_mem f (show v ∈ W from mem_filter.mpr ⟨hv,d⟩))
  exact (Nat.dvd_div_iff_mul_dvd d).mpr h

lemma enough {p : ℕ} (prime : p.Prime) (h : Rigid 5 V)
    (some : ∃ v ∈ V, ¬p ∣ v) : p ≤ (exceptions V p).card * slots 5 p := by
  have he : (exceptions V p).Nonempty := by
    obtain ⟨v,m,n⟩ := some
    exact ⟨v,mem_filter.mpr ⟨m,n⟩⟩
  have b := h.2 p prime.pos he
  have e : ∑ v ∈ exceptions V p, cost 5 p v = ∑ _v ∈ exceptions V p, slots 5 p := by
    apply sum_congr rfl
    intro v hv
    have cop := prime.coprime_iff_not_dvd.mpr (mem_filter.mp hv).2
    simp [cost,cop.gcd_eq_one]
  simpa only [e,sum_const,smul_eq_mul] using b

lemma tenth (pos : ∀ v ∈ V, 0 < v) (none : ∀ v ∈ V, ¬10 ∣ v ∧ (2 ∣ v ∨ 5 ∣ v)) :
    Labels 5 V := by
  apply fromTime (by decide) pos (1/10)
  intro v hv
  have := none v hv
  let k := round ((v : ℝ)*(1/10))
  have x : (v : ℤ) ≤ 10*k-2 ∨ 10*k+2 ≤ (v : ℤ) := by omega
  change 1 / (5 : ℝ) ≤ |v*(1/10)-(k : ℝ)|
  rcases x with l|r
  · have b : (v : ℝ) ≤ 10*k-2 := by exact_mod_cast l
    exact le_trans (by linarith) (neg_le_abs _)
  have b : 10*(k : ℝ)+2 ≤ v := by exact_mod_cast r
  exact le_trans (by linarith) (le_abs_self _)

lemma anchor (pos : ∀ v ∈ V, 0 < v) (no : ¬Labels 5 V)
    (odds : 2 ≤ (exceptions V 2).card) (num : (V.filter (fun v => 5 ∣ v)).card ≤ 2) :
    ∃ a ∈ V, ¬2 ∣ a ∧ ¬5 ∣ a := by
  by_contra! bad
  have inc : exceptions V 2 ⊆ V.filter (fun v => 5 ∣ v) := by
    intro a h
    obtain ⟨ma,na⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ma,bad a ma na⟩
  have eq := eq_of_subset_of_card_le inc (num.trans odds)
  apply no
  apply tenth pos
  intro v hv
  constructor
  · intro h
    have m : v ∈ V.filter (fun v => 5 ∣ v) := mem_filter.mpr ⟨hv,by omega⟩
    rw [← eq] at m
    have := (mem_filter.mp m).2
    omega
  exact or_iff_not_imp_left.mpr (bad v hv)

def Residual : Prop :=
  ∀ (V : Finset ℕ) (a p : ℕ), V.card = 5 → (∀ v ∈ V, 0 < v) →
    (∀ v ∈ V, v ≤ 10000) → Free V → Setup V a p →
    2 ≤ (exceptions V 2).card → 3 ≤ (exceptions V 5).card → Labels 5 V

lemma smaller {M p : ℕ} (hp : 2 ≤ p) (card : V.card = 5)
    (pos : ∀ v ∈ V, 0 < v) (free : Free V) (top : ∀ v ∈ V, v ≤ M)
    (all : ∀ v ∈ V, p ∣ v) (ih : Bounded 5 (M-1)) : Labels 5 V := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < V.card by omega)
  have lo := hp.trans ((Nat.le_of_dvd (pos v hv) (all v hv)).trans (top v hv))
  have max : M ≤ (M-1)*p := by have := Nat.mul_le_mul_left (M-1) hp; omega
  apply shrink (q := (M-1)*p) (h := M-1) (by decide) (by omega) (by omega) le_rfl
    card pos free (fun v hv => (top v hv).trans max) _ ih
  exact fun v hv => Nat.mul_dvd_mul_left _ (all v hv)

lemma normalize (main : Residual) (M : ℕ) (ub : M ≤ 10000) : Bounded 5 M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro V card pos free top
    have t (v : ℕ) (hv : v ∈ V) := (top v hv).trans ub
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < V.card by omega)
    have lo := (pos v hv).trans_le (top v hv)
    have prev := ih (M-1) (by omega) (by omega)
    by_cases two : ∀ v ∈ V, 2 ∣ v
    · exact smaller (by decide : 2 ≤ 2) card pos free top two prev
    by_cases five : ∀ v ∈ V, 5 ∣ v
    · exact smaller (by decide : 2 ≤ 5) card pos free top five prev
    push Not at two five
    by_contra no
    have rigid : Rigid 5 V := by
      apply obstruction (by decide) card pos _ no
      intro x hx
      have sz : (V.erase x).card = 4 := by rw [card_erase_of_mem hx,card]
      have sub := erase_subset x V
      exact RunnerFour.four _ sz (fun a ha => pos a (sub ha))
        (fun a ha b hb ab m => free a (sub ha) b (sub hb) ab (sub m))
    have h2 := enough Nat.prime_two rigid two
    have h5 := enough (by decide : Nat.Prime 5) rigid five
    rw [show slots 5 2 = 1 by decide] at h2
    rw [show slots 5 5 = 2 by decide] at h5
    have num : (V.filter (fun v => 5 ∣ v)).card ≤ 2 := by
      have e := V.card_filter_add_card_filter_not (fun v => 5 ∣ v)
      unfold exceptions at h5
      omega
    obtain ⟨a,ma,oa,ua⟩ := anchor pos no (by omega) num
    obtain ⟨p,setup⟩ := chooseBase pos t num ma oa ua
    exact no (main V a p card pos t free setup (by omega) (by omega))

end RunnerSieve
namespace RunnerSieve

def clear (q j x : Nat) : Bool :=
  decide (q ≤ 5*(j*x%q)) && decide (5*(j*x%q) ≤ 4*q)

def triple (q x y z : Nat) : Bool :=
  x+y == z || y+z == x || z+x == y || x+y+z == q

def win (q x y z w j : Nat) : Bool :=
  clear q j 1 && clear q j x && clear q j y && clear q j z && clear q j w

def both (q x : Nat) (test : Nat → Bool) := test x && test (q-x)

def skip (q a b c d : Nat) : Bool :=
  q%2 == 1 && (a%2 == 1 || (b%2 == 0 && c%2 == 0 && d%2 == 0))

end RunnerSieve
namespace RunnerSieve.Finite
variable {n q x y z w : Nat}
def mask (q x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (if clear q (q/5+k) x then 2^k else 0) ||| mask q x k

def row (q x : Nat) := mask q x (q/2+1-q/5)

def allPos : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f (n+1) && allPos n f

def invalid (y z w : Nat) : Bool :=
  (y%5 == 0 && z%5 == 0) || (y%5 == 0 && w%5 == 0) || (z%5 == 0 && w%5 == 0)

def common (q x y z w : Nat) :=
  row q 1 &&& row q x &&& row q w &&& row q z &&& row q y

variable {j k : Nat}

theorem maskBit (bit : (mask q x k).testBit j) : clear q (q/5+j) x := by
  induction k with
  | zero => simp [mask] at bit
  | succ k ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with h|h
    · split at h
      · rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        subst k
        assumption
      simp at h
    exact ih h

theorem maskWin (h : common q x y z w ≠ 0) : ∃ i, win q x y z w i := by
  have nz : ∃ i, (common q x y z w).testBit i := by
    apply Classical.byContradiction
    intro no
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    have ne : ¬(common q x y z w).testBit i := fun h => no ⟨i,h⟩
    simpa using ne
  obtain ⟨i,bit⟩ := nz
  simp only [common,row,Nat.testBit_and,Bool.and_eq_true] at bit
  obtain ⟨⟨⟨⟨a,b⟩,e⟩,d⟩,c⟩ := bit
  refine ⟨q/5+i,?_⟩
  simp only [win,Bool.and_eq_true]
  exact ⟨⟨⟨⟨maskBit a,maskBit b⟩,maskBit c⟩,maskBit d⟩,maskBit e⟩

theorem member {p : Nat → Bool} (all : allPos k p) (lo : 0 < j) (hi : j ≤ k) : p j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [allPos,Bool.and_eq_true] at all
    rcases (show j = k+1 ∨ j < k+1 by omega) with rfl | h
    · exact all.1
    exact ih all.2 (by omega)

end RunnerSieve.Finite

/-! Signed coordinates for the dyadic sieve. The same inverse is used at
every denominator, and signs can be changed separately at every lift.
Support for arXiv:2610.40694v3 Conjecture 1.20. Credit: @abishekraom. -/

namespace RunnerSieve
open RunnerQuarter RunnerFour RunnerShift Finset
open OMA.S_barely_lonely_runners_sum_triple

def Rep (q : ℕ) (u : ℤ) (v x : ℕ) : Prop :=
  ∃ z : ℤ, Signed v z ∧ (x : ℤ) ≡ u*z [ZMOD q]

variable {q a v x y z b c : ℕ} {u : ℤ}

lemma inverse {q a : ℕ} (cop : q.Coprime a) : ∃ u : ℤ, (a : ℤ)*u ≡ 1 [ZMOD q] := by
  refine ⟨Int.gcdB q a, Int.modEq_iff_dvd.mpr ⟨Int.gcdA q a,?_⟩⟩
  have h := Int.gcd_eq_gcd_ab q a
  rw [Int.gcd,Int.natAbs_natCast,Int.natAbs_natCast,cop.gcd_eq_one] at h
  push_cast at h
  linarith

lemma Rep.dvd (r : Rep q u v x) (inv : (a : ℤ)*u ≡ 1 [ZMOD q])
    {d : ℕ} (h : d ∣ q) : d ∣ x ↔ d ∣ v := by
  obtain ⟨w,sw,e⟩ := r
  have hd : (d : ℤ) ∣ q := by exact_mod_cast h
  have f := (e.of_dvd hd).dvd
  have g := (((e.mul_left (a : ℤ)).trans (by
    rw [← mul_assoc]
    simpa only [one_mul] using inv.mul_right w :
      (a : ℤ)*(u*w) ≡ w [ZMOD q])).of_dvd hd).dvd
  have iff : (d : ℤ) ∣ x ↔ (d : ℤ) ∣ w := by
    constructor
    · intro l
      simpa using dvd_add g (dvd_mul_of_dvd_right l (a : ℤ))
    intro l
    simpa using dvd_sub (dvd_mul_of_dvd_right l u) f
  rcases sw with rfl|rfl
  · exact_mod_cast iff
  rw [Int.dvd_neg] at iff
  exact_mod_cast iff

lemma Rep.raise (h : Rep q u v x) (small : x ≤ q) :
    Rep (2*q) u v x ∨ Rep (2*q) u v (q-x) := by
  obtain ⟨w,sw,e⟩ := h
  obtain ⟨k,hk⟩ := e.dvd
  rcases Int.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · left
    refine ⟨w,sw,Int.modEq_iff_dvd.mpr ⟨j,?_⟩⟩
    rw [hk,hj]
    push_cast
    ring
  right
  refine ⟨-w,by unfold Signed at *; omega,Int.modEq_iff_dvd.mpr ⟨-j-1,?_⟩⟩
  rw [Nat.cast_sub small]
  push_cast
  rw [hj] at hk
  linarith

lemma first (pos : 0 < q) (nz : ¬ q ∣ v) (inv : (a : ℤ)*u ≡ 1 [ZMOD q]) :
    ∃ x : ℕ, 0 < x ∧ 2*x ≤ q ∧ Rep q u v x := by
  let s := u*v % q
  have pq : (0 : ℤ) < q := by exact_mod_cast pos
  have lo : 0 ≤ s := Int.emod_nonneg _ pq.ne'
  have hi : s < q := Int.emod_lt_of_pos _ pq
  have e : s ≡ u*v [ZMOD q] := by simp [s,Int.ModEq]
  have ne : s ≠ 0 := by
    intro h
    have r : Rep q u v 0 := ⟨v,Or.inl rfl,by simpa [h] using e⟩
    exact nz ((r.dvd inv (dvd_refl q)).mp (dvd_zero _))
  by_cases half : 2*s ≤ q
  · refine ⟨s.toNat,by omega,by omega,v,Or.inl rfl,?_⟩
    rwa [Int.toNat_of_nonneg lo]
  refine ⟨(q-s).toNat,by omega,by omega,-(v : ℤ),Or.inr rfl,?_⟩
  rw [Int.toNat_of_nonneg (by omega),mul_neg]
  apply Int.ModEq.trans _ e.neg
  rw [Int.modEq_iff_dvd,show -s-((q : ℤ)-s) = -(q : ℤ) by ring]
  exact dvd_neg.mpr (dvd_refl _)

lemma Rep.time (pq : 0 < q) (h : Rep q u v x) {j : ℕ} (ok : clear q j x) :
    1/5 ≤ nearestIntDist (v * ((j : ℝ)*u/q)) := by
  obtain ⟨w,sw,e⟩ := h
  simp only [clear,Bool.and_eq_true,decide_eq_true_eq] at ok
  let r := j*x%q
  have er : (r : ℤ) ≡ (j : ℤ)*(u*w) [ZMOD q] := by
    apply Int.ModEq.trans _ (e.mul_left _)
    rw [← Nat.cast_mul]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  obtain ⟨k,hk⟩ := er.dvd
  have eq : (j : ℝ)*(u*w)-r = q*k := by exact_mod_cast hk
  have p : (0 : ℝ) < q := by exact_mod_cast pq
  have l : (q : ℝ) ≤ 5*r := by exact_mod_cast ok.1
  have g : (5 : ℝ)*r ≤ 4*q := by exact_mod_cast ok.2
  have mid : 1/5 ≤ nearestIntDist ((r : ℝ)/q) := by
    let m := round ((r : ℝ)/q)
    change 1/5 ≤ |(r : ℝ)/q-(m : ℝ)|
    rcases le_or_gt m 0 with low|high
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast low
      apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le,le_div_iff₀ p]
      nlinarith
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    apply le_trans _ (neg_le_abs _)
    rw [neg_sub,le_sub_comm,div_le_iff₀ p]
    nlinarith
  rcases sw with rfl | rfl
  · apply RunnerGrid.signedTransfer mid k
    left
    push_cast at eq
    field_simp
    linarith
  apply RunnerGrid.signedTransfer mid (-k)
  right
  push_cast at eq ⊢
  field_simp
  linarith

end RunnerSieve
namespace RunnerSieve
open RunnerQuarter RunnerFour RunnerShift Finset

structure Five (V : Finset ℕ) (a b c d e : ℕ) : Prop where
  free : Free V
  pos : ∀ v ∈ V, 0 < v
  top : ∀ v ∈ V, v ≤ 10000
  ma : a ∈ V
  mb : b ∈ V
  mc : c ∈ V
  md : d ∈ V
  me : e ∈ V
  cover : ∀ v ∈ V, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ae : a ≠ e
  bc : b ≠ c
  bd : b ≠ d
  be : b ≠ e
  cd : c ≠ d
  ce : c ≠ e
  de : d ≠ e

variable {V : Finset ℕ} {a b c d e q x y z w : ℕ} {u : ℤ}

lemma Five.hit (f : Five V a b c d e) (pq : 0 < q) (inv : (a : ℤ)*u ≡ 1 [ZMOD q])
    (rb : Rep q u b x) (rc : Rep q u c y) (rd : Rep q u d z) (re : Rep q u e w)
    {j : ℕ} (good : win q x y z w j) : Labels 5 V := by
  have ra : Rep q u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm]; exact inv.symm⟩
  simp only [win,Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := good
  apply fromTime (by decide) f.pos ((j : ℝ)*u/q)
  intro v hv
  rcases f.cover v hv with rfl | rfl | rfl | rfl | rfl
  · exact ra.time pq ha
  · exact rb.time pq hb
  · exact rc.time pq hc
  · exact rd.time pq hd
  exact re.time pq he

lemma selectLift {p : ℕ → Bool} (h : both q x p)
    (small : x ≤ q) (r : Rep q u b x) :
    ∃ i, i ≤ 2*q ∧ Rep (2*q) u b i ∧ p i := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  rcases r.raise small with l|l
  · exact ⟨x,by omega,l,left⟩
  exact ⟨q-x,by omega,l,right⟩

def Parity (q b c d e : ℕ) : Prop :=
  q%2 = 1 → 2 ∣ b ∧ ¬ (2 ∣ c ∧ 2 ∣ d ∧ 2 ∣ e)

lemma allow (par : Parity q b c d e) (inv : (a : ℤ)*u ≡ 1 [ZMOD ↑(2*q : ℕ)])
    (rb : Rep (2*q) u b x) (rc : Rep (2*q) u c y)
    (rd : Rep (2*q) u d z) (re : Rep (2*q) u e w) : skip q x y z w = false := by
  have h := dvd_mul_right 2 q
  have db := rb.dvd inv h
  have dc := rc.dvd inv h
  have dd := rd.dvd inv h
  have de := re.dvd inv h
  by_cases hq : q%2 = 1
  · have := par hq
    simp only [skip,Bool.and_eq_false_iff,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
    omega
  simp [skip,hq]

end RunnerSieve

namespace RunnerSieve
open RunnerQuarter RunnerFour RunnerShift Finset RunnerPlane

def Cell (n q x y z w : ℕ) : Prop :=
  ∀ ⦃V a b c d e u⦄, Five V a b c d e → Parity q b c d e →
    (a : ℤ)*u ≡ 1 [ZMOD ↑(2^n*q : ℕ)] →
    Rep q u b x → Rep q u c y → Rep q u d z → Rep q u e w → Labels 5 V

def Allowed (y z w : ℕ) : Prop :=
  ¬(5 ∣ y ∧ 5 ∣ z) ∧ ¬(5 ∣ y ∧ 5 ∣ w) ∧ ¬(5 ∣ z ∧ 5 ∣ w)

def Row (q x : ℕ) : Prop :=
  ∀ y z w : ℕ, 0 < y → y ≤ z → z ≤ w → w ≤ q/2 → Allowed y z w →
    Cell 15 q x y z w

def Roots : Prop :=
  ∀ p ∈ primes, ∀ i : ℕ, 0 < i → i ≤ p/2 → Row (5*p) (5*i)

variable {V : Finset ℕ} {a b c d e q x y z w : ℕ} {u : ℤ}

lemma orderThree (s : Finset ℕ) (card : s.card = 3) (r : ℕ → ℕ) :
    ∃ c ∈ s, ∃ d ∈ s, ∃ e ∈ s, c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    r c ≤ r d ∧ r d ≤ r e ∧ ∀ v ∈ s, v = c ∨ v = d ∨ v = e := by
  obtain ⟨c,mc,lo⟩ := exists_min_image s r (card_pos.mp (by omega))
  have sz : (s.erase c).card = 2 := by rw [card_erase_of_mem mc,card]
  obtain ⟨d,md,mid⟩ := exists_min_image (s.erase c) r (card_pos.mp (by omega))
  have one : ((s.erase c).erase d).card = 1 := by rw [card_erase_of_mem md,sz]
  obtain ⟨e,he⟩ := card_eq_one.mp one
  have me : e ∈ (s.erase c).erase d := by simp [he]
  obtain ⟨ed,ec⟩ := mem_erase.mp me
  obtain ⟨dc,ds⟩ := mem_erase.mp md
  refine ⟨c,mc,d,ds,e,mem_of_mem_erase ec,dc.symm,(mem_erase.mp ec).1.symm,
    ed.symm,lo d ds,mid e ec,?_⟩
  intro v hv
  by_cases cv : v = c
  · exact Or.inl cv
  by_cases dv : v = d
  · exact Or.inr (Or.inl dv)
  have h := mem_erase.mpr ⟨dv,mem_erase.mpr ⟨cv,hv⟩⟩
  rw [he,mem_singleton] at h
  exact Or.inr (Or.inr h)

lemma setUpFive (card : V.card = 5) (pos : ∀ v ∈ V, 0 < v)
    (top : ∀ v ∈ V, v ≤ 10000) (free : Free V)
    (ma : a ∈ V) (mb : b ∈ V) (ab : a ≠ b) (r : ℕ → ℕ) :
    ∃ c d e, Five V a b c d e ∧ r c ≤ r d ∧ r d ≤ r e := by
  let s := (V.erase a).erase b
  have sz : s.card = 3 := by
    unfold s
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,mb⟩),card_erase_of_mem ma,card]
  obtain ⟨c,mc,d,md,e,me,cd,ce,de,lo,hi,all⟩ := orderThree s sz r
  simp only [s,mem_erase] at mc md me
  refine ⟨c,d,e,⟨free,pos,top,ma,mb,mc.2.2,md.2.2,me.2.2,?_,ab,mc.2.1.symm,
    md.2.1.symm,me.2.1.symm,mc.1.symm,md.1.symm,me.1.symm,cd,ce,de⟩,lo,hi⟩
  intro v hv
  by_cases va : v = a
  · exact Or.inl va
  by_cases vb : v = b
  · exact Or.inr (Or.inl vb)
  exact Or.inr (Or.inr (all v (mem_erase.mpr ⟨vb,mem_erase.mpr ⟨va,hv⟩⟩)))

lemma Five.filter (f : Five V a b c d e) (db : 5 ∣ b)
    (h : 3 ≤ (exceptions V 5).card) : Allowed c d e := by
  have bound (v : ℕ) (hv : exceptions V 5 ⊆ {a,v}) : False := by
    have l := h.trans (card_le_card hv)
    have up : (insert a ({v} : Finset ℕ)).card ≤ 2 := card_insert_le _ _
    omega
  unfold Allowed
  refine ⟨fun l => bound e ?_,fun l => bound d ?_,fun l => bound c ?_⟩ <;>
    intro v hv <;> obtain ⟨m,n⟩ := mem_filter.mp hv <;>
    have := f.cover _ m <;> simp only [mem_insert,mem_singleton] <;> omega

lemma Five.parity (f : Five V a b c d e) (even : q%2 = 1 → 2 ∣ b)
    (h : 2 ≤ (exceptions V 2).card) : Parity q b c d e := by
  intro l
  have hb := even l
  refine ⟨hb,fun bad => ?_⟩
  have sub : exceptions V 2 ⊆ {a} := by
    intro v hv
    obtain ⟨m,n⟩ := mem_filter.mp hv
    have := f.cover _ m
    rw [mem_singleton]
    omega
  have lim := h.trans (card_le_card sub)
  simp at lim

lemma multi (pos : ∀ v ∈ V, 0 < v) (no : ¬Labels 5 V) :
    ∃ b ∈ V, 5 ∣ b := by
  by_contra! bad
  apply no
  apply fromTime (by decide) pos ((1 : ℝ)*(1 : ℤ)/5)
  intro v hv
  have r : Rep 5 1 v v := ⟨v,Or.inl rfl,by rw [one_mul]⟩
  have g : clear 5 1 v := by
    have := bad v hv
    simp only [clear,one_mul,Bool.and_eq_true,decide_eq_true_eq]
    omega
  simpa using r.time (by decide) g

lemma residual (roots : Roots) : Residual := by
  intro V a p card pos top free setup odds five
  obtain ⟨ma,oa,ua,hp,pa,nz,mul⟩ := setup
  have prime : p.Prime := (show ∀ i ∈ primes, Nat.Prime i by decide) p hp
  let q := 5*p
  have pq : 0 < q := Nat.mul_pos (by decide) prime.pos
  by_contra no
  obtain ⟨b,mb,db,hb⟩ : ∃ b ∈ V, 5 ∣ b ∧ (q%2 = 1 → 2 ∣ b) := by
    rcases mul with rfl|⟨b,mb,db⟩
    · obtain ⟨b,mb,db⟩ := multi pos no
      exact ⟨b,mb,db,by unfold q; omega⟩
    exact ⟨b,mb,by omega,by omega⟩
  have cop : (2^15*q).Coprime a := by
    refine Nat.coprime_mul_iff_left.mpr ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr oa).pow_left _,?_⟩
    exact Nat.coprime_mul_iff_left.mpr ⟨(by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr ua,
      prime.coprime_iff_not_dvd.mpr pa⟩
  obtain ⟨u,inv⟩ := inverse cop
  have ia := inv.of_dvd (show (q : ℤ) ∣ ↑(2^15*q : ℕ) by exact_mod_cast dvd_mul_left q (2^15))
  have lift (v : ℕ) (hv : v ∈ V) := first pq (nz v hv) ia
  choose! r hr using lift
  obtain ⟨c,d,e,f,lo,hi⟩ := setUpFive card pos top free ma mb (by omega) r
  have div : 5 ∣ q := dvd_mul_right _ _
  obtain ⟨xb,ub,rb⟩ := hr b mb
  obtain ⟨xc,_,rc⟩ := hr c f.mc
  obtain ⟨_,_,rd⟩ := hr d f.md
  obtain ⟨_,ue,re⟩ := hr e f.me
  obtain ⟨i,ei⟩ := (rb.dvd ia div).mpr db
  have ok := f.filter db five
  have valid : Allowed (r c) (r d) (r e) := by
    unfold Allowed
    rw [rc.dvd ia div,rd.dvd ia div,re.dvd ia div]
    exact ok
  have cell := roots p hp i (by omega) (by unfold q at ub; omega)
  rw [← ei] at cell
  exact no (cell _ _ _ xc lo hi (by omega) valid f (f.parity hb odds) inv rb rc rd re)

theorem five (roots : Roots) (V : Finset ℕ) (card : V.card = 5)
    (pos : ∀ v ∈ V, 0 < v) (free : Free V) : Labels 5 V :=
  boundedFive (normalize (residual roots) 10000 le_rfl) V card pos free

theorem child (roots : Roots) (rest : SixSeven) :
    OMA.R_barely_lonely_runners_sum_triple_R2.H1 :=
  RunnerPlane.child (normalize (residual roots) 10000 le_rfl) rest

end RunnerSieve

/-! Finite five-speed check. Compact search evaluated by kernel reduction.
Credit: @abishekraom. Yi, Gill, Kim and Bu, arXiv:2610.40694v3.
The semantic implication is proved below. -/
namespace RunnerSieve.Short
open RunnerSieve.Finite

def near (q k x : Nat) := min (k*x%q) (q-k*x%q)

def conflict (a b c d e : Nat) :=
  b == 0 || c == 0 || d == 0 || e == 0 ||
  a == b || a == c || a == d || a == e || b == c || b == d || b == e ||
  c == d || c == e || d == e ||
  triple 0 a b c || triple 0 a b d || triple 0 a b e || triple 0 a c d ||
  triple 0 a c e || triple 0 a d e || triple 0 b c d || triple 0 b c e ||
  triple 0 b d e || triple 0 c d e

def cut (q x y z w k : Nat) :=
  let b := near q k x
  let c := near q k y
  let d := near q k z
  let e := near q k w
  0 < k && 10*k ≤ q && 10*b ≤ q && 10*c ≤ q && 10*d ≤ q &&
    10*e ≤ q && conflict k b c d e

def someUp (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => p (n+1) || someUp p n

end RunnerSieve.Short
/-! Auxiliary adaptation of the short return in SeptBasis to the
five-speed plane, Yi, Gill, Kim and Bu arXiv:2610.40694v3.
Credit: @abishekraom. -/
namespace RunnerSieve.Short
open RunnerFour RunnerPlane RunnerGrid RunnerQuarter RunnerShift Finset
open OMA.S_barely_lonely_runners_sum_triple
variable {V : Finset ℕ} {w : ℕ → ℤ} {a b c d e q v x y z r s k j : ℕ} {u : ℤ}
lemma foldRep (h : Rep q u v x) (pq : 0 < q) :
    ∃ z : ℤ, Signed v z ∧
      (near q k x : ℤ) ≡ u*((k : ℤ)*z) [ZMOD q] := by
  obtain ⟨w,sw,e⟩ := h
  have m : ((k*x%q : ℕ) : ℤ) ≡ u*((k : ℤ)*w) [ZMOD q] := by
    rw [mul_left_comm]
    apply Int.ModEq.trans _ (e.mul_left _)
    rw [← Nat.cast_mul]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  unfold near
  rcases le_total (k*x%q) (q-k*x%q) with l|l
  · rw [min_eq_left l]
    exact ⟨w,sw,m⟩
  rw [min_eq_right l,Nat.cast_sub (Nat.mod_lt _ pq).le]
  refine ⟨-w,by unfold Signed at *; omega,?_⟩
  rw [mul_neg,mul_neg]
  apply Int.ModEq.trans _ m.neg
  rw [Int.modEq_iff_dvd,show -((k*x%q : ℕ) : ℤ) - ((q : ℤ)-((k*x%q : ℕ) : ℤ)) =
    -(q : ℤ) by ring]
  exact dvd_neg.mpr (dvd_refl _)


structure Bad (V : Finset ℕ) : Prop where
  card : V.card = 5
  pos : ∀ v ∈ V, 0 < v
  free : Free V
  no : ¬Labels 5 V

def Tiny (q : ℕ) (u : ℤ) (v : ℕ) (w : ℤ) :=
  (∃ k : ℤ, w = u*v-k*q) ∧ 10*|w| ≤ q

lemma margin (pq : 0 < q) {v : ℕ} {z : ℤ} (h : Tiny q u v z) (s : ℝ) :
    nearestIntDist ((z : ℝ)*(s-round ((q : ℝ)*s)/q)) ≤ 1/4-1/5 := by
  have pos : (0 : ℝ) < q := by exact_mod_cast pq
  have b : 10*|(z : ℝ)| ≤ q := by exact_mod_cast h.2
  apply le_trans (round_le _ 0)
  rw [Int.cast_zero,sub_zero,show s - (round ((q : ℝ)*s) : ℝ)/q =
      ((q : ℝ)*s - (round ((q : ℝ)*s) : ℝ))/q by field_simp,
      abs_mul,abs_div,abs_of_pos pos]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (abs_sub_round ((q : ℝ)*s)) pos.le) (abs_nonneg _))
  field_simp
  linarith

theorem Bad.parallel (bad : Bad V) (pq : 0 < q)
    (all : ∀ v ∈ V, Tiny q u v (w v)) {a b : ℕ} (ma : a ∈ V) (mb : b ∈ V) :
    (a : ℤ)*w b = (b : ℤ)*w a := by
  by_contra ne
  let f : ℕ → Vec := fun v => (v,w v)

  have data : Data V f := ⟨bad.card,bad.pos,bad.free,1,0,fun v _ => by simp [L,f]⟩
  have det : D (f a) (f b) ≠ 0 := by simpa [D,f,sub_eq_zero,mul_comm] using ne
  obtain ⟨t,s,g⟩ := saturated data ma mb det
  let j := round ((q : ℝ)*(s/4))
  apply bad.no
  apply fromTime (by decide) bad.pos (t/4+(u : ℝ)*j/q)
  intro v mv
  norm_num
  have good : 1/4 ≤ nearestIntDist (v*(t/4)+w v*(s/4)) := by
    obtain ⟨k,l,h⟩ := g v mv
    simp only [L,f,Int.cast_natCast] at l h
    unfold nearestIntDist
    let i := round ((v : ℝ)*(t/4)+w v*(s/4))
    change 1/4 ≤ |(v : ℝ)*(t/4)+w v*(s/4)-(i : ℝ)|
    rcases le_or_gt i k with lo|hi
    · have bound : (i : ℝ) ≤ k := by exact_mod_cast lo
      exact le_trans (by linarith) (le_abs_self _)
    have bound : (k : ℝ)+1 ≤ i := by exact_mod_cast (show k+1 ≤ i by omega)
    exact le_trans (by linarith) (neg_le_abs _)
  have safe := (stable good (margin pq (all v mv) (s/4))).2
  obtain ⟨k,hk⟩ := (all v mv).1
  have eq : (w v : ℝ) = u*(v : ℝ)-k*q := by exact_mod_cast hk
  apply signedTransfer safe (k*j)
  left
  have pos : (0 : ℝ) < q := by exact_mod_cast pq
  rw [eq,Int.cast_mul]
  unfold j
  field_simp
  ring

lemma Tiny.unique (pq : 0 < q) {a : ℕ} {x y : ℤ}
    (l : Tiny q u a x) (r : Tiny q u a y) : x = y := by
  obtain ⟨⟨i,hi⟩,si⟩ := l
  obtain ⟨⟨j,hj⟩,sj⟩ := r
  have eq : x-y = (j-i)*q := by rw [hi,hj]; ring
  have := le_abs_self x
  have := neg_le_abs x
  have := le_abs_self y
  have := neg_le_abs y
  rcases lt_trichotomy j i with h|h|h
  · have := mul_le_mul_of_nonneg_right (show j-i ≤ -1 by omega) (Int.natCast_nonneg q)
    omega
  · rw [h] at hj; exact hi.trans hj.symm
  have := mul_le_mul_of_nonneg_right (show 1 ≤ j-i by omega) (Int.natCast_nonneg q)
  omega

lemma Bad.ratio (bad : Bad V) (pq : 0 < q)
    (small : ∀ v ∈ V, ∃ t, Tiny q u v t) {a : ℕ} (ma : a ∈ V)
    {x : ℤ} (hx : Tiny q u a x) {v : ℕ} (mv : v ∈ V) {y : ℤ} (hy : Tiny q u v y) :
    a*|y| = v*|x| := by
  choose! w hw using small
  have h := bad.parallel pq hw ma mv
  rw [Tiny.unique pq (hw _ ma) hx,Tiny.unique pq (hw _ mv) hy] at h
  simpa only [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] using congrArg abs h

lemma tinyFold (pq : 0 < q) (h : Rep q u v x) (le : 10 * near q k x ≤ q) :
    ∃ t : ℤ, Tiny q (u*k) v t ∧ |t| = (near q k x : ℤ) := by
  obtain ⟨t,sg,rep⟩ := foldRep (k := k) h pq
  obtain ⟨i,hi⟩ := rep.dvd
  have l : (10 : ℤ)*near q k x ≤ q := by exact_mod_cast le
  rcases sg with rfl|rfl
  · refine ⟨near q k x,⟨⟨i,?_⟩,by simpa⟩,by simp⟩
    linear_combination -hi
  refine ⟨-(near q k x : ℤ),⟨⟨-i,?_⟩,by simpa⟩,by simp⟩
  linear_combination hi


end RunnerSieve.Short
namespace RunnerSieve.Short
open RunnerQuarter RunnerShift Finset
variable {V : Finset ℕ} {a b c d e q v x y z r s k j : ℕ} {u : ℤ}
lemma notZero {m : ℕ} (pv : 0 < v) (pk : 0 < k) (eq : a*m = k*v) : (m == 0) = false := by
  have := Nat.mul_pos pk pv
  rw [← eq] at this
  exact beq_eq_false_iff_ne.mpr (Nat.pos_of_mul_pos_left this).ne'

lemma notSame {m n : ℕ} (pk : 0 < k) (ne : b ≠ c) (eq : a*m = k*b)
    (eq' : a*n = k*c) : (m == n) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro same
  exact ne (Nat.eq_of_mul_eq_mul_left pk (by rw [← eq,← eq',same]))


lemma noRel (pos : ∀ v ∈ V, 0 < v) (free : Free V) (pk : 0 < k) (mb : b ∈ V) (mc : c ∈ V) (md : d ∈ V)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (e : a*x = k*b) (f : a*y = k*c) (g : a*z = k*d) : triple 0 x y z = false := by
  simp only [triple,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i
    have h : b+c = d := Nat.eq_of_mul_eq_mul_left pk
      (by rw [mul_add,← e,← f,← g,← mul_add,i])
    exact free b mb c mc bc (h.symm ▸ md)
  · intro i
    have h : c+d = b := Nat.eq_of_mul_eq_mul_left pk
      (by rw [mul_add,← f,← g,← e,← mul_add,i])
    exact free c mc d md cd (h.symm ▸ mb)
  · intro i
    have h : d+b = c := Nat.eq_of_mul_eq_mul_left pk
      (by rw [mul_add,← g,← e,← f,← mul_add,i])
    exact free d md b mb bd.symm (h.symm ▸ mc)
  intro hi
  have pv := pos b mb
  have nz := Nat.mul_pos pk pv
  rw [← e] at nz
  have x0 := Nat.pos_of_mul_pos_left nz
  omega


set_option maxHeartbeats 1200000 in
lemma block (h : Five V a b c d e) (card : V.card = 5) (pq : 0 < q)
    (ra : Rep q u a 1) (rb : Rep q u b x) (rc : Rep q u c y)
    (rd : Rep q u d z) (re : Rep q u e r)
    (ret : cut q x y z r k) : Labels 5 V := by
  by_contra no
  have bad : Bad V := ⟨card,h.pos,h.free,no⟩
  simp only [cut,Bool.and_eq_true,decide_eq_true_eq] at ret
  obtain ⟨⟨⟨⟨⟨⟨pk,sk⟩,sx⟩,sy⟩,sz⟩,sr⟩,rel⟩ := ret
  have ek : near q k 1 = k := by
    simp only [near,mul_one,Nat.mod_eq_of_lt (show k < q by omega)]
    omega
  have small : ∀ v ∈ V, ∃ t, Tiny q (u*k) v t := by
    intro v mv
    rcases h.cover v mv with rfl|rfl|rfl|rfl|rfl
    · exact (tinyFold (k := k) pq ra (by rwa [ek])).imp fun _ l => l.1
    · exact (tinyFold pq rb sx).imp fun _ l => l.1
    · exact (tinyFold pq rc sy).imp fun _ l => l.1
    · exact (tinyFold pq rd sz).imp fun _ l => l.1
    exact (tinyFold pq re sr).imp fun _ l => l.1
  obtain ⟨t,ht,at'⟩ := tinyFold (k := k) pq ra (by rwa [ek])
  have ratio {v i : ℕ} (mv : v ∈ V) (hv : Rep q u v i) (le : 10 * near q k i ≤ q) :
      a * near q k i = k*v := by
    obtain ⟨w,hw,ew⟩ := tinyFold pq hv le
    have eq := bad.ratio pq small h.ma ht mv hw
    rw [ew,at',ek,mul_comm (v : ℤ)] at eq
    exact_mod_cast eq
  have ea := Nat.mul_comm a k
  have eb := ratio h.mb rb sx
  have ec := ratio h.mc rc sy
  have ed := ratio h.md rd sz
  have ee := ratio h.me re sr
  unfold conflict at rel
  simp only [
    notZero (h.pos _ h.mb) pk eb,
    notZero (h.pos _ h.mc) pk ec,
    notZero (h.pos _ h.md) pk ed,
    notZero (h.pos _ h.me) pk ee,
    notSame pk h.ab ea eb,
    notSame pk h.ac ea ec,
    notSame pk h.ad ea ed,
    notSame pk h.ae ea ee,
    notSame pk h.bc eb ec,
    notSame pk h.bd eb ed,
    notSame pk h.be eb ee,
    notSame pk h.cd ec ed,
    notSame pk h.ce ec ee,
    notSame pk h.de ed ee,
    noRel h.pos h.free pk h.ma h.mb h.mc h.ab h.ac h.bc ea eb ec,
    noRel h.pos h.free pk h.ma h.mb h.md h.ab h.ad h.bd ea eb ed,
    noRel h.pos h.free pk h.ma h.mb h.me h.ab h.ae h.be ea eb ee,
    noRel h.pos h.free pk h.ma h.mc h.md h.ac h.ad h.cd ea ec ed,
    noRel h.pos h.free pk h.ma h.mc h.me h.ac h.ae h.ce ea ec ee,
    noRel h.pos h.free pk h.ma h.md h.me h.ad h.ae h.de ea ed ee,
    noRel h.pos h.free pk h.mb h.mc h.md h.bc h.bd h.cd eb ec ed,
    noRel h.pos h.free pk h.mb h.mc h.me h.bc h.be h.ce eb ec ee,
    noRel h.pos h.free pk h.mb h.md h.me h.bd h.be h.de eb ed ee,
    noRel h.pos h.free pk h.mc h.md h.me h.cd h.ce h.de ec ed ee,
    Bool.false_or] at rel
  contradiction

end RunnerSieve.Short
namespace RunnerPair

def clear (q j x : Nat) : Bool :=
  decide (q ≤ 6*(j*x%q)) && decide (6*(j*x%q) ≤ 5*q)

def ready (q j x : Nat) : Bool := clear q j x && clear q (2*j) x

def win (q a b c d j : Nat) : Bool :=
  ready q j a && ready q j b && ready q j c && ready q j d


def both (q x : Nat) (test : Nat → Bool) := test x && test (q-x)


theorem member {k j : Nat} {p : Nat → Bool} (all : allPos k p) (lo : 0 < j) (hi : j ≤ k) : p j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [allPos,Bool.and_eq_true] at all
    rcases (show j = k+1 ∨ j < k+1 by omega) with rfl | h
    · exact all.1
    exact ih all.2 (by omega)

end RunnerPair

/-! Base 2^64 columns, used to check 32 independent modular inequalities
in parallel. No machine-word truncation. -/
namespace RunnerPack

def digit (x i : ℕ) := x / base^i % base

variable {x y m n i : ℕ}

lemma digit_and : digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit,base,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow]

lemma digit_or : digit (x ||| y) i = digit x i ||| digit y i := by
  simp only [digit,base,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_or_distrib,
    Nat.or_mod_two_pow]

lemma digit_xor : digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  simp only [digit,base,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,
    Nat.xor_mod_two_pow]

lemma digit_zero (x : ℕ) : digit x 0 = x%base := by simp [digit]

lemma digit_succ (x i : ℕ) : digit x (i+1) = digit (x/base) i := by
  rw [digit,digit,pow_succ',Nat.div_div_eq_div_mul]

lemma digit_add (ok : ∀ k ≤ i, digit x k + digit y k < base) :
    digit (x+y) i = digit x i + digit y i := by
  induction i generalizing x y with
  | zero =>
    have h := ok 0 le_rfl
    simp only [digit_zero] at h ⊢
    exact (Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt h)
  | succ i ih =>
    have h := ok 0 (by omega)
    simp only [digit_zero] at h
    rw [digit_succ,digit_succ x,digit_succ y,Nat.add_div (by decide : 0 < base)]
    simp only [if_neg (not_le.mpr h),add_zero]
    exact ih fun k hk => by simpa only [digit_succ] using ok (k+1) (by omega)

lemma digit_mul (ok : ∀ k ≤ i, m * digit x k < base) :
    digit (m*x) i = m * digit x i := by
  induction i generalizing x with
  | zero =>
    have h := ok 0 le_rfl
    simp only [digit_zero] at h ⊢
    rw [← Nat.mul_mod_mod, Nat.mod_eq_of_lt h]
  | succ i ih =>
    have h := ok 0 (by omega)
    simp only [digit_zero] at h
    have eq : m*x/base = m*(x/base) := by
      calc
        m*x/base = (m*(x%base) + base*(m*(x/base)))/base := by
          rw [mul_left_comm base m,← mul_add,Nat.mod_add_div]
        _ = _ := by rw [Nat.add_mul_div_left _ _ (by decide : 0 < base),
          Nat.div_eq_of_lt h,zero_add]
    rw [digit_succ,eq,digit_succ x]
    exact ih fun k hk => by simpa only [digit_succ] using ok (k+1) (by omega)

end RunnerPack

/-! Simultaneous clearance for a time and its double. R2.H1.
Yi, Gill, Kim and Bu, arXiv:2610.40694v3. Credit: @abishekraom. -/
namespace RunnerPair.Short

def stop (q x y z k : Nat) :=
  let b := folded q k x
  let c := folded q k y
  let d := folded q k z
  0 < k && 30*k < q && 30*b < q && 30*c < q && 30*d < q &&
    (rel k b c || rel k b d || rel k c d || rel b c d ||
     win 48 k b c d 10 || win 48 k b c d 2)

def found (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => p (n+1) || found p n

open RunnerPack (base radix)
def width (q : ℕ) := min 4096 (q/4+2)
def picks (q : ℕ) := nums (width q) + q/6*span (width q)
def gate (q x : ℕ) :=
  let r := radix*x/q*picks q
  ((r+3579147606*span (width q)) ^^^ (r+715827882*span (width q))) &&& (radix*span (width q))

def row (q x : ℕ) := gate q x &&& gate q (2*x)
def easy (q x y z : Nat) := row q 1 &&& row q x &&& row q y &&& row q z

def good : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | n+1,q,x,y,z =>
    easy q x y z != 0 || found (stop q x y z) (min 20 (q/30)) ||
    both q x fun a => both q y fun b => both q z fun c =>
      good n (2*q) a b c

def trial (p : Nat) :=
  allPos (p/2) fun z => allPos z fun y => allPos y fun x => good 8 p x y z

end RunnerPair.Short
namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified17 : trial 17 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified73 : trial 73 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
open RunnerPack (base radix digit digit_add digit_xor digit_and digit_mul digit_zero digit_succ)

variable {q m i k x : ℕ}

lemma span_eq (m : ℕ) : base^m = (base-1)*span m + 1 := by
  induction m with
  | zero => simp [span]
  | succ m ih =>
    have e : base^(m+1) = (base-1)*(1+base*span m)+1 := by
      rw [pow_succ,ih]
      norm_num [base]
      ring
    unfold span at *
    rw [e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < base-1)]

lemma span_up (m : ℕ) : span (m+1) = 1+base*span m := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < base-1)
  apply Nat.add_right_cancel (m := 1)
  rw [← span_eq,pow_succ,span_eq m]
  norm_num [base]
  ring

lemma nums_eq (m : ℕ) : m*base^m = (base-1)*nums m + base*span m := by
  induction m with
  | zero => simp [nums,span]
  | succ m ih =>
    have e : (m+1)*base^(m+1) = (base-1)*(base*(nums m+span m))+base*span (m+1) := by
      rw [pow_succ,show (m+1)*(base^m*base) = (m*base^m+base^m)*base by ring,
          ih,span_eq m,span_up]
      norm_num [base]
      ring
    unfold nums at *
    rw [e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < base-1)]

lemma nums_up (m : ℕ) : nums (m+1) = base*(nums m+span m) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < base-1)
  have e := nums_eq (m+1)
  rw [pow_succ,show (m+1)*(base^m*base) = (m*base^m+base^m)*base by ring,
      nums_eq m,span_eq m,span_up] at e
  norm_num [base] at e ⊢
  omega

lemma copies (m i : ℕ) : digit (span m) i = if i < m then 1 else 0 := by
  induction i generalizing m with
  | zero =>
    cases m with
    | zero => simp [span,digit]
    | succ m =>
      rw [span_up,digit_zero,Nat.add_mul_mod_self_left]
      simp [base]
  | succ i ih =>
    cases m with
    | zero => simp [span,digit]
    | succ m =>
      rw [span_up,digit_succ,Nat.add_mul_div_left _ _ (by decide : 0 < base),
        Nat.div_eq_of_lt (by decide : 1 < base),zero_add,ih]
      simp only [Nat.succ_lt_succ_iff]

lemma numbers (hi : i < m) (hm : m ≤ 4096) : digit (nums m) i = i := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [nums_up]
    cases i with
    | zero => rw [digit_zero,Nat.mul_mod_right]
    | succ i =>
      rw [digit_succ,Nat.mul_div_cancel_left _ (by decide : 0 < base),digit_add,ih (by omega)
        (by omega),copies,if_pos (by omega)]
      intro k hk
      rw [ih (by omega) (by omega),copies,if_pos (by omega)]
      norm_num [base]
      omega

lemma spread {a : ℕ} (ha : a < base) (m i : ℕ) :
    digit (a*span m) i = if i < m then a else 0 := by
  rw [digit_mul,copies]
  · split <;> simp
  intro k _
  rw [copies]
  split
  · simpa using ha
  simp [base]

lemma picks_eq (hq : q ≤ 16384) (hi : i < width q) :
    digit (picks q) i = i + q/6 := by
  have bd : width q ≤ 4096 := min_le_left _ _
  have bound : q/6 < base := by norm_num [base]; omega
  rw [picks,digit_add,numbers hi bd,spread bound,if_pos hi]
  intro k hk
  have l := hk.trans_lt hi
  rw [numbers l bd,spread bound,if_pos l]
  norm_num [base]
  omega

end RunnerPair.Short
namespace RunnerPair.Short
open RunnerPack (base radix digit digit_add digit_xor digit_and digit_mul)
variable {q m i x y z a : ℕ}

theorem scaled {q x j : ℕ} (pq : 0 < q) (bj : j < 8192) (hq : q ≤ 16384)
    (lo : 715819690 ≤ (radix*x/q*j)%radix)
    (hi : (radix*x/q*j)%radix < 3579139414) : RunnerPair.clear q j x := by
  let c := radix*x/q
  let k := c*j/radix
  let r := c*j%radix
  have low : 715819690 ≤ r := lo
  have high : r < 3579139414 := hi
  have eq : r + radix*k = c*j := Nat.mod_add_div _ _
  have h1 : q*c ≤ radix*x := Nat.mul_div_le _ _
  have h2 : radix*x < q*(c+1) := Nat.lt_mul_div_succ _ pq
  have h3 : q*r + radix*(q*k) ≤ radix*(j*x) := by
    calc
      _ = q*(c*j) := by rw [← eq]; ring
      _ ≤ _ := by simpa [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul_right j h1
  have h4 : radix*(j*x) < q*r + radix*(q*k) + q*j := by
    calc
      _ < q*(c+1)*j := by
        have jp : 0 < j := by
          by_contra! z
          have j0 : j = 0 := by omega
          simp [r,j0] at low
        simpa [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_lt_mul_of_pos_right h2 jp
      _ = _ := by rw [mul_assoc q,show (c+1)*j = c*j+j by ring,← eq]; ring
  have l := Nat.mul_le_mul_left q low
  have u := Nat.mul_le_mul_left q high.le
  have b := Nat.mul_le_mul_left q bj.le
  norm_num [radix] at h3 h4 l u b
  have eqm : j*x%q = j*x-q*k := by
    have h : j*x = (j*x-q*k)+q*k := by omega
    calc
      _ = ((j*x-q*k)+q*k)%q := by rw [← h]
      _ = _ := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  simp only [RunnerPair.clear,Bool.and_eq_true,decide_eq_true_eq,eqm]
  omega


lemma offset (hq : q ≤ 16384) (hi : i < width q) : i + q/6 < 8192 := by
  have b : width q ≤ 4096 := min_le_left _ _
  omega

lemma biased (hq : q ≤ 16384) (hi : i < width q) (hx : x ≤ 2*q) (ha : a ≤ radix) :
    digit (radix*x/q*picks q + a*span (width q)) i = radix*x/q*(i+q/6)+a := by
  have ub : radix*x/q ≤ 2*radix := Nat.div_le_of_le_mul (by
    calc
      _ ≤ radix*(2*q) := Nat.mul_le_mul_left _ hx
      _ = _ := by ring)
  have hu {k : ℕ} (hk : k < width q) :
      radix*x/q*digit (picks q) k ≤ 2*radix*8192 := by
    rw [picks_eq hq hk]
    exact Nat.mul_le_mul ub (offset hq hk).le
  have val {k : ℕ} (hk : k < width q) :
      digit (radix*x/q*picks q) k = radix*x/q*digit (picks q) k := by
    apply digit_mul
    intro l hl
    exact lt_of_le_of_lt (hu (hl.trans_lt hk)) (by decide)
  have sm : a < base := ha.trans_lt (by decide)
  rw [digit_add,val hi,picks_eq hq hi,spread sm,if_pos hi]
  intro k hk
  have l := hk.trans_lt hi
  rw [val l,spread sm,if_pos l]
  exact lt_of_le_of_lt (Nat.add_le_add (hu l) ha) (by decide)

lemma accepts (pq : 0 < q) (hq : q ≤ 16384) (hi : i < width q) (hx : x ≤ 2*q)
    (ok : (digit (gate q x) i).testBit 32) : clear q (i+q/6) x := by
  simp only [gate,digit_and,Nat.testBit_and,Bool.and_eq_true] at ok
  have h := ok.1
  rw [digit_xor,biased hq hi hx (by decide),biased hq hi hx (by decide),Nat.testBit_xor] at h
  simp only [Nat.testBit_eq_decide_div_mod_eq] at h
  apply scaled pq (offset hq hi) hq
  all_goals
    generalize radix*x/q*(i+q/6) = t at *
    norm_num [radix] at h ⊢
    omega

lemma nonempty (h : m ≠ 0) : ∃ i j, (digit m i).testBit j := by
  by_contra! no
  apply h
  apply Nat.eq_of_testBit_eq
  intro k
  have a := no (k/64) (k%64)
  rw [digit,base,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,Nat.div_add_mod] at a
  simpa [Nat.mod_lt k (by decide : 0 < 64)] using a

lemma column {j : ℕ} (h : (digit (gate q x) i).testBit j) : i < width q ∧ j = 32 := by
  rw [gate,digit_and,Nat.testBit_and,Bool.and_eq_true] at h
  have t := h.2
  rw [spread (by decide : radix < base)] at t
  split at t
  · rename_i hi
    exact ⟨hi,by rw [radix,Nat.testBit_two_pow,decide_eq_true_eq] at t; exact t.symm⟩
  simp at t

lemma success (pq : 0 < q) (hq : q ≤ 16384) (sx : x ≤ q) (sy : y ≤ q)
    (sz : z ≤ q) (yes : easy q x y z ≠ 0) : ∃ j, win q 1 x y z j := by
  obtain ⟨i,j,h⟩ := nonempty yes
  simp only [easy,row,digit_and,Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨hi,rfl⟩ := column h.1.1.1.1
  have r {b : ℕ} (hb : b ≤ q) (one : (digit (gate q b) i).testBit 32)
      (two : (digit (gate q (2*b)) i).testBit 32) : ready q (i+q/6) b := by
    have c := accepts pq hq hi (show 2*b ≤ 2*q by omega) two
    rw [ready,Bool.and_eq_true]
    refine ⟨accepts pq hq hi (by omega) one,?_⟩
    simpa only [clear,show (i+q/6)*(2*b) = 2*(i+q/6)*b by ring] using c
  simp only [win,Bool.and_eq_true]
  exact ⟨_,⟨⟨⟨r pq h.1.1.1.1 h.1.1.1.2,r sx h.1.1.2.1 h.1.1.2.2⟩,r sy h.1.2.1 h.1.2.2⟩,
    r sz h.2.1 h.2.2⟩⟩
end RunnerPair.Short
namespace RunnerSieve.Batch
open RunnerSieve.Finite RunnerSieve.Short

def direct (q x z w : Nat) :=
  row q 1 &&& row q x &&& row q w &&& row q z


def radix : Nat := 2^32
def safe (q x : Nat) :=
  let m := q/2+1
  let a := radix*x/q*nums m
  ((a+3435977933*span m) ^^^ (a+858993458*span m)) &&& (radix*span m)

def winFast (q a b c d : Nat) :=
  safe q 1 &&& safe q a &&& safe q b &&& safe q c &&& safe q d != 0

def up : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | n+1,q,x,y,z,w =>
    both q x fun a => both q y fun b => both q z fun c => both q w fun d =>
      skip q a b c d || winFast (2*q) a b c d ||
        someUp (cut (2*q) a b c d) (2*q/10) || up n (2*q) a b c d

def fuel (q : Nat) := if q ≤ 10 then 7 else if q ≤ 35 then 5 else 4

def line (q x z w : Nat) :=
  (z%5 == 0 && w%5 == 0) ||
  scan z (fun y => invalid y z w || up (fuel q) q x y z w) z
    (misses z (shelf (row q) z) (direct q x z w))

def run (q x : Nat) :=
  allPos (q/2) fun w => allPos w fun z => line q x z w
end RunnerSieve.Batch
namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check10_5 : run 10 5 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check25_5 : run 25 5 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check25_10 : run 25 10 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check35_5 : run 35 5 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check35_10 : run 35 10 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check35_15 : run 35 15 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check55_5 : run 55 5 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check55_10 : run 55 10 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check55_15 : run 55 15 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check55_20 : run 55 20 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check55_25 : run 55 25 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check65_5 : run 65 5 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check65_10 : run 65 10 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check65_15 : run 65 15 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check65_20 : run 65 20 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check65_25 : run 65 25 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check65_30 : run 65 30 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check85_5 : run 85 5 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check85_10 : run 85 10 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check85_15 : run 85 15 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check85_20 : run 85 20 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check85_25 : run 85 25 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check85_30 : run 85 30 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check85_35 : run 85 35 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check85_40 : run 85 40 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check95_5 : run 95 5 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check95_10 : run 95 10 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check95_15 : run 95 15 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check95_20 : run 95 20 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check95_25 : run 95 25 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check95_30 : run 95 30 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check95_35 : run 95 35 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check95_40 : run 95 40 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check95_45 : run 95 45 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check115_5 : run 115 5 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check115_10 : run 115 10 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check115_15 : run 115 15 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check115_20 : run 115 20 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check115_25 : run 115 25 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check115_30 : run 115 30 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check115_35 : run 115 35 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check115_40 : run 115 40 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check115_45 : run 115 45 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check115_50 : run 115 50 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check115_55 : run 115 55 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_5 : run 145 5 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_10 : run 145 10 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_15 : run 145 15 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_20 : run 145 20 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_25 : run 145 25 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_30 : run 145 30 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_35 : run 145 35 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_40 : run 145 40 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_45 : run 145 45 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_50 : run 145 50 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_55 : run 145 55 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_60 : run 145 60 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_65 : run 145 65 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check145_70 : run 145 70 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_5 : run 155 5 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_10 : run 155 10 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_15 : run 155 15 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_20 : run 155 20 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_25 : run 155 25 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_30 : run 155 30 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_35 : run 155 35 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_40 : run 155 40 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_45 : run 155 45 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_50 : run 155 50 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_55 : run 155 55 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_60 : run 155 60 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_65 : run 155 65 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_70 : run 155 70 := by decide +kernel
end RunnerSieve.Batch

namespace RunnerSieve.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
abbrev check155_75 : run 155 75 := by decide +kernel
end RunnerSieve.Batch
namespace RunnerSieve.Batch
open RunnerPack (digit digit_and digit_xor digit_add digit_mul)
open RunnerPair.Short (nonempty)
variable {q m i x y z w a : ℕ}

lemma spread {a : ℕ} (ha : a < base) (m i : ℕ) :
    digit (a*span m) i = if i < m then a else 0 := RunnerPair.Short.spread ha m i

lemma numbers (hi : i < m) (hm : m ≤ 4096) : digit (nums m) i = i :=
  RunnerPair.Short.numbers hi hm

theorem scaled {q x j : ℕ} (pq : 0 < q) (bj : j < 4096) (hq : q ≤ 8190)
    (lo : 858989363 ≤ (radix*x/q*j)%radix)
    (hi : (radix*x/q*j)%radix < 3435973838) : RunnerSieve.clear q j x := by
  let c := radix*x/q
  let k := c*j/radix
  let r := c*j%radix
  have low : 858989363 ≤ r := lo
  have high : r < 3435973838 := hi
  have eq : r + radix*k = c*j := Nat.mod_add_div _ _
  have h1 : q*c ≤ radix*x := Nat.mul_div_le _ _
  have h2 : radix*x < q*(c+1) := Nat.lt_mul_div_succ _ pq
  have h3 : q*r + radix*(q*k) ≤ radix*(j*x) := by
    calc
      _ = q*(c*j) := by rw [← eq]; ring
      _ ≤ _ := by simpa [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul_right j h1
  have h4 : radix*(j*x) < q*r + radix*(q*k) + q*j := by
    calc
      _ < q*(c+1)*j := by
        have jp : 0 < j := by
          by_contra! z
          have j0 : j = 0 := by omega
          simp [r,j0] at low
        simpa [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_lt_mul_of_pos_right h2 jp
      _ = _ := by rw [mul_assoc q,show (c+1)*j = c*j+j by ring,← eq]; ring
  have l := Nat.mul_le_mul_left q low
  have u := Nat.mul_le_mul_left q high.le
  have b := Nat.mul_le_mul_left q bj.le
  norm_num [radix] at h3 h4 l u b
  have eqm : j*x%q = j*x-q*k := by
    have h : j*x = (j*x-q*k)+q*k := by omega
    calc
      _ = ((j*x-q*k)+q*k)%q := by rw [← h]
      _ = _ := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  simp only [RunnerSieve.clear,Bool.and_eq_true,decide_eq_true_eq,eqm]
  omega


lemma biased (hq : q ≤ 8190) (hi : i < (q/2+1)) (hx : x ≤ 2*q) (ha : a ≤ radix) :
    digit (radix*x/q*nums (q/2+1) + a*span ((q/2+1))) i = radix*x/q*(i)+a := by
  have ub : radix*x/q ≤ 2*radix := Nat.div_le_of_le_mul (by
    calc
      _ ≤ radix*(2*q) := Nat.mul_le_mul_left _ hx
      _ = _ := by ring)
  have hu {k : ℕ} (hk : k < (q/2+1)) :
      radix*x/q*digit (nums (q/2+1)) k ≤ 2*radix*4096 := by
    rw [numbers hk (by omega)]
    exact Nat.mul_le_mul ub (by omega)
  have val {k : ℕ} (hk : k < (q/2+1)) :
      digit (radix*x/q*nums (q/2+1)) k = radix*x/q*digit (nums (q/2+1)) k := by
    apply digit_mul
    intro l hl
    exact lt_of_le_of_lt (hu (hl.trans_lt hk)) (by decide)
  have sm : a < base := ha.trans_lt (by decide)
  rw [digit_add,val hi,numbers hi (by omega),spread sm,if_pos hi]
  intro k hk
  have l := hk.trans_lt hi
  rw [val l,spread sm,if_pos l]
  exact lt_of_le_of_lt (Nat.add_le_add (hu l) ha) (by decide)

lemma accepts (pq : 0 < q) (hq : q ≤ 8190) (hi : i < (q/2+1)) (hx : x ≤ 2*q)
    (ok : (digit (safe q x) i).testBit 32) : clear q (i) x := by
  simp only [safe,digit_and,Nat.testBit_and,Bool.and_eq_true] at ok
  have h := ok.1
  rw [digit_xor,biased hq hi hx (by decide),biased hq hi hx (by decide),Nat.testBit_xor] at h
  simp only [Nat.testBit_eq_decide_div_mod_eq] at h
  apply scaled pq (by omega) hq
  all_goals
    generalize radix*x/q*(i) = t at *
    norm_num [radix] at h ⊢
    omega

lemma column {j : ℕ} (h : (digit (safe q x) i).testBit j) : i < (q/2+1) ∧ j = 32 := by
  rw [safe,digit_and,Nat.testBit_and,Bool.and_eq_true] at h
  have t := h.2
  rw [spread (by decide : radix < base)] at t
  split at t
  · rename_i hi
    exact ⟨hi,by rw [radix,Nat.testBit_two_pow,decide_eq_true_eq] at t; exact t.symm⟩
  simp at t


lemma fast (pq : 0 < q) (hq : q ≤ 8190) (sx : x ≤ q) (sy : y ≤ q)
    (sz : z ≤ q) (sw : w ≤ q) (h : winFast q x y z w) : ∃ j, win q x y z w j := by
  unfold winFast at h
  obtain ⟨i,j,t⟩ := nonempty (bne_iff_ne.mp h)
  simp only [digit_and,Nat.testBit_and,Bool.and_eq_true] at t
  obtain ⟨hi,rfl⟩ := column t.1.1.1.1
  refine ⟨i,?_⟩
  simp only [win,Bool.and_eq_true]
  exact ⟨⟨⟨⟨accepts pq hq hi (by omega) t.1.1.1.1, accepts pq hq hi (by omega) t.1.1.1.2⟩,
    accepts pq hq hi (by omega) t.1.1.2⟩, accepts pq hq hi (by omega) t.1.2⟩,
    accepts pq hq hi (by omega) t.2⟩
end RunnerSieve.Batch
namespace RunnerSieve.Batch
open RunnerPack (digit digit_and digit_xor digit_add digit_or)
open RunnerSieve.Finite
variable {m n y i q x z w v d : ℕ}

lemma getShelf (r : ℕ → ℕ) (l : i < m) :
    digit (shelf r m) i = r (i+1)%half := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [shelf,digit_or]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ l) with eq | lt
    · subst m
      have top : ∀ j ≥ i, digit (shelf r i) j = 0 := by
        clear l ih
        induction i with
        | zero => simp [shelf,digit]
        | succ i ai =>
          intro j hj
          rw [shelf,digit_or,ai j (by omega),Nat.zero_or]
          rw [digit,RunnerPack.base,Nat.shiftLeft_eq,← pow_mul,
              Nat.div_eq_of_lt (by
                have a : r (i+1)%half < 2^64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
                have hh : 2^64*2^(64*i) ≤ (2:ℕ)^(64*j) := by
                  rw [← pow_add]
                  apply Nat.pow_le_pow_right (by decide)
                  omega
                exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right a (Nat.two_pow_pos _)) hh),
              Nat.zero_mod]
      rw [top i le_rfl,Nat.zero_or,digit,RunnerPack.base,Nat.shiftLeft_eq,← pow_mul,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _),Nat.mod_eq_of_lt
          (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    rw [ih lt]
    have empty : digit ((r (m+1)%half) <<< (64*m)) i = 0 := by
      rw [digit,RunnerPack.base,Nat.shiftLeft_eq,← pow_mul,← Nat.mod_mul_right_div_self,
        ← pow_add,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right
          (pow_dvd_pow _ (by omega : 64*i+64 ≤ 64*m)) _),Nat.zero_div]
    rw [empty,Nat.or_zero]

lemma hit (a : i < m)
    (no : (digit (misses m v d) i).testBit 63 = false) :
    digit v i &&& (d%half) ≠ 0 := by
  have small : d%half < half := Nat.mod_lt _ (by decide)
  have sm : d%half < base := small.trans (by decide)
  have bound : ∀ k ≤ i, digit (v &&& ((d%half)*span m)) k +
      digit ((half-1)*span m) k < RunnerPack.base := by
    intro k hk
    have l := hk.trans_lt a
    rw [digit_and,spread sm,spread (by decide),if_pos l,if_pos l]
    have b := (Nat.and_le_right (n := digit v k) (m := d%half)).trans small.le
    norm_num [RunnerPack.base,half] at *
    omega
  intro zero
  rw [misses,digit_xor,digit_and,digit_add bound,digit_and,spread sm,
    spread (by decide : half-1 < base),spread (by decide : half < base),if_pos a,if_pos a,
    if_pos a,zero,zero_add] at no
  exact (by decide : ¬(half ^^^ ((half-1) &&& half)).testBit 63 = false) no

lemma checked {p : ℕ → Bool} (h : scan m p n v)
    (bit : (digit v i).testBit 63) : p (i+1) := by
  rw [digit,RunnerPack.base,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Bool.and_eq_true] at bit
  replace bit := bit.2
  induction n generalizing v with
  | zero =>
    simp only [scan,beq_iff_eq] at h
    simp [h] at bit
  | succ n ih =>
    rw [scan,Bool.or_eq_true] at h
    rcases h with h|h
    · simp [beq_iff_eq.mp h] at bit
    dsimp only at h
    rw [Bool.and_eq_true] at h
    by_cases eq : seek m v = i
    · exact eq ▸ h.1
    apply ih h.2
    rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      decide_eq_false (by omega : 64*seek m v+63 ≠ 64*i+63),bit]
    rfl

lemma lineOK (pos : 0 < y) (yz : y ≤ z) (h : line q x z w) :
    common q x y z w ≠ 0 ∨ invalid y z w ∨ up (fuel q) q x y z w := by
  rw [line,Bool.or_eq_true] at h
  rcases h with bad|ok
  · exact .inr (.inl (by simp [invalid,bad]))
  have l : y-1 < z := by omega
  cases b : (digit (misses z (shelf (row q) z) (direct q x z w)) (y-1)).testBit 63 with
  | true =>
    have f := checked ok b
    rw [Nat.sub_add_cancel pos,Bool.or_eq_true] at f
    exact .inr f
  | false =>
    have good := hit l b
    rw [getShelf _ l,Nat.sub_add_cancel pos,half,← Nat.and_mod_two_pow] at good
    left
    intro no
    rw [Nat.and_comm,show direct q x z w &&& row q y = 0 from no,Nat.zero_mod] at good
    contradiction

end RunnerSieve.Batch
namespace RunnerSieve.Batch
open RunnerSieve.Short (someUp block cut)
open RunnerQuarter RunnerShift Finset
variable {V : Finset ℕ} {a b c d e q v x y z r w k j n : ℕ} {u : ℤ}

lemma found {p : ℕ → Bool} (h : someUp p n) : ∃ i, p i := by
  induction n with
  | zero => simp [someUp] at h
  | succ n ih =>
    rw [someUp,Bool.or_eq_true] at h
    exact h.elim (fun l => ⟨_,l⟩) ih

lemma cardFive (h : Five V a b c d e) : V.card = 5 := by
  have eq : V = {a,b,c,d,e} := by
    ext v
    simp only [mem_insert,mem_singleton]
    exact ⟨h.cover v,by
      rintro (rfl|rfl|rfl|rfl|rfl)
      · exact h.ma
      · exact h.mb
      · exact h.mc
      · exact h.md
      exact h.me⟩
  rw [eq]
  simp [h.ab,h.ac,h.ad,h.ae,h.bc,h.bd,h.be,h.cd,h.ce,h.de]

lemma pass (f : Five V a b c d e) (pq : 0 < q)
    (inv : (a : ℤ)*u ≡ 1 [ZMOD q])
    (rb : Rep q u b x) (rc : Rep q u c y) (rd : Rep q u d z) (re : Rep q u e w)
    (hq : q ≤ 8190) (sx : x ≤ q) (sy : y ≤ q) (sz : z ≤ q) (sw : w ≤ q)
    (h : winFast q x y z w || someUp (cut q x y z w) (q/10)) : Labels 5 V := by
  rw [Bool.or_eq_true] at h
  rcases h with h|h
  · obtain ⟨i,ok⟩ := fast pq hq sx sy sz sw h
    exact f.hit pq inv rb rc rd re ok
  obtain ⟨i,ok⟩ := found h
  have ra : Rep q u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm]; exact inv.symm⟩
  exact block f (cardFive f) pq ra rb rc rd re ok

theorem proved (pq : 0 < q)
    (sx : x ≤ q) (sy : y ≤ q) (sz : z ≤ q) (sw : w ≤ q)
    (bound : 2^n*q ≤ 8190) (h : up n q x y z w) : Cell n q x y z w := by
  induction n generalizing q x y z w with
  | zero => simp [up] at h
  | succ n ih =>
    intro V a b c d e u f par inv rb rc rd re
    rw [pow_succ,mul_assoc] at inv
    have inv' := inv.of_dvd (show ((2*q : ℕ) : ℤ) ∣ ↑(2^n*(2*q) : ℕ) by
      exact_mod_cast dvd_mul_left (2*q) (2^n))
    rw [up] at h
    obtain ⟨i,si,bi,oi⟩ := selectLift h sx rb
    obtain ⟨j,sj,cj,oj⟩ := selectLift oi sy rc
    obtain ⟨k,sk,dk,ok⟩ := selectLift oj sz rd
    obtain ⟨l,sl,el,ol⟩ := selectLift ok sw re
    rw [allow par inv' bi cj dk el,Bool.false_or,Bool.or_eq_true] at ol
    rcases ol with yes|more
    · rw [pow_succ,mul_assoc] at bound
      exact pass f (by omega) inv' bi cj dk el
        ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans bound) si sj sk sl yes
    rw [pow_succ,mul_assoc] at bound
    exact ih (by omega) si sj sk sl bound more f (by unfold Parity; omega) inv bi cj dk el

lemma validRow (pq : 0 < q) (sx : x ≤ q) (hq : q ≤ 155) (h : run q x) : Row q x := by
  intro y z w lo yz zw hw ok V a b c d e u f par inv rb rc rd re
  unfold run at h
  have m := Finite.member (Finite.member h (by omega : 0 < w) hw) (by omega : 0 < z) zw
  rcases lineOK lo yz m with good|bad|more
  · obtain ⟨j,hit⟩ := Finite.maskWin good
    have ia := inv.of_dvd (show (q : ℤ) ∣ ↑(2^15*q : ℕ) by exact_mod_cast dvd_mul_left q (2^15))
    exact f.hit pq ia rb rc rd re hit
  · simp only [Finite.invalid,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at bad
    unfold Allowed at ok
    omega
  have le : fuel q ≤ 15 := by unfold fuel; split_ifs <;> decide
  have bound : 2^(fuel q)*q ≤ 8190 := by
    unfold fuel
    split_ifs <;> norm_num <;> omega
  have ia := inv.of_dvd (show ((2^(fuel q)*q : ℕ) : ℤ) ∣ ↑(2^15*q : ℕ) by
    exact_mod_cast Nat.mul_dvd_mul_right (pow_dvd_pow (2:ℕ) le) q)
  exact proved pq sx (by omega) (by omega) (by omega) bound more f par ia rb rc rd re
end RunnerSieve.Batch
/-! The five-speed case of Yi, Gill, Kim and Bu, arXiv:2610.40694v3,
Conjecture 1.20. The published small-size classification is not assumed.
Supporting proof for barely-lonely-runners-sum-triple.R2.H1.
Credit: @abishekraom. -/

namespace RunnerSieve
open Finset RunnerQuarter RunnerShift RunnerPlane
open OMA.S_barely_lonely_runners_sum_triple OMA.R_barely_lonely_runners_sum_triple_R2

theorem certified : Roots := by
  intro p hp i hi bound
  simp only [primes,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · interval_cases i
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check10_5
  · interval_cases i
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check25_5
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check25_10
  · interval_cases i
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check35_5
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check35_10
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check35_15
  · interval_cases i
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check55_5
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check55_10
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check55_15
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check55_20
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check55_25
  · interval_cases i
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check65_5
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check65_10
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check65_15
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check65_20
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check65_25
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check65_30
  · interval_cases i
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check85_5
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check85_10
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check85_15
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check85_20
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check85_25
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check85_30
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check85_35
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check85_40
  · interval_cases i
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check95_5
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check95_10
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check95_15
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check95_20
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check95_25
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check95_30
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check95_35
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check95_40
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check95_45
  · interval_cases i
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check115_5
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check115_10
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check115_15
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check115_20
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check115_25
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check115_30
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check115_35
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check115_40
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check115_45
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check115_50
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check115_55
  · interval_cases i
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_5
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_10
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_15
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_20
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_25
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_30
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_35
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_40
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_45
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_50
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_55
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_60
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_65
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check145_70
  · interval_cases i
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_5
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_10
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_15
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_20
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_25
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_30
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_35
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_40
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_45
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_50
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_55
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_60
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_65
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_70
    · exact Batch.validRow (by decide) (by decide) (by decide) Batch.check155_75

theorem bounded : Bounded 5 10000 :=
  normalize (residual certified) 10000 le_rfl

theorem fiveSpeeds (V : Finset ℕ) (card : V.card = 5) (pos : ∀ v ∈ V, 0 < v)
    (free : Free V) : Labels 5 V :=
  five certified V card pos free

theorem fiveDistance (V : Finset ℕ) (card : V.card = 5) (pos : ∀ v ∈ V, 0 < v)
    (free : Free V) : 1/5 ≤ ML V :=
  fiveML bounded V card pos free

theorem fiveTriple (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v) (card : V.card = 5)
    (lt : ML V < 1/5) :
    ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a+b = c := by
  by_contra no
  apply (not_le.mpr lt)
  apply fiveDistance V card pos
  intro a ma b mb ne mem
  have pa := pos a ma
  have pb := pos b mb
  exact no ⟨a,ma,b,mb,a+b,mem,ne,by omega,by omega,rfl⟩

theorem remainingChild (rest : SixSeven) : H1 := RunnerSieve.child certified rest

end RunnerSieve


-- Double.lean
section
/-! Work on Yi, Gill, Kim and Bu, arXiv:2610.40694v3 Conjecture 1.20.
A common time and its double can eliminate two exceptional odd rows. -/
namespace RunnerDouble
open RunnerGrid RunnerShift RunnerQuarter Finset OMA.S_barely_lonely_runners_sum_triple

def Clear (r : ℝ) (x : ℕ) (t : ℝ) := r ≤ nearestIntDist (x*t)

variable {x y n : ℕ} {r t : ℝ} {V : Finset ℕ}

lemma fixed (hx : 2 ∣ x) (h : Clear r x t) : Clear r x (t+1/2) := by
  obtain ⟨k,rfl⟩ := hx
  apply signedTransfer h k
  left
  push_cast
  ring

lemma opposite {u : ℝ} (small : r ≤ 1/6) (odd : ¬ 2 ∣ x)
    (bad : ¬ Clear r x t) (how : u = t ∨ u = 2*t) : Clear r x (u+1/2) := by
  let a := round ((x : ℝ)*t)
  let b := round ((x : ℝ)*(u+1/2))
  have near : |(x : ℝ)*t - a| < r := lt_of_not_ge bad
  obtain ⟨l,h⟩ := abs_lt.mp near
  by_contra fail
  have clash : |(x : ℝ)*(u+1/2)-b| < r := lt_of_not_ge fail
  obtain ⟨lo,hi⟩ := abs_lt.mp clash
  rcases how with rfl|rfl
  · have dis : |(2*a + x - 2*b : ℤ)| < 1 := by
      have eq : |(2*(a : ℝ) + x - 2*b)| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
      exact_mod_cast eq
    rw [abs_lt] at dis
    omega
  have dis : |(4*a + x - 2*b : ℤ)| < 1 := by
    have eq : |(4*(a : ℝ) + x - 2*b)| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact_mod_cast eq
  rw [abs_lt] at dis
  omega

lemma otherHalf (small : r ≤ 1/6) (odd : ¬2 ∣ x)
    (bad : ¬ Clear r x (t+1/2)) : Clear r x (2*t+1/2) := by
  have ok := opposite small odd bad (Or.inr rfl)
  apply signedTransfer ok (-(x : ℤ))
  left
  push_cast
  ring

def PairTimes (n : ℕ) (V : Finset ℕ) :=
  ∃ t : ℝ, ∀ v ∈ V, Clear (1/(n : ℝ)) v t ∧ Clear (1/(n : ℝ)) v (2*t)

theorem twoOdd (hn : 6 ≤ n) (pos : ∀ v ∈ V, 0 < v)
    (ox : ¬2 ∣ x) (oy : ¬2 ∣ y)
    (rest : ∀ v ∈ V, ¬2 ∣ v → v = x ∨ v = y)
    (pair : PairTimes n (V.filter fun v => 2 ∣ v)) : Labels n V := by
  obtain ⟨s,good⟩ := pair
  let R := 1/(n : ℝ)
  have sm : R ≤ 1/6 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have miss (t : ℝ) (core : ∀ v ∈ V, 2 ∣ v → Clear R v t)
      (no : ¬ Labels n V) : ¬ Clear R x t ∨ ¬ Clear R y t := by
    by_contra! valid
    apply no
    apply fromTime (by omega) pos t
    intro v hv
    by_cases even : 2 ∣ v
    · exact core v hv even
    rcases rest v hv even with rfl|rfl
    · exact valid.1
    exact valid.2
  by_contra no
  have core (v : ℕ) (hv : v ∈ V) (e : 2 ∣ v) := good v (mem_filter.mpr ⟨hv,e⟩)
  have first := miss s (fun v h e => (core v h e).1) no
  have second := miss (s+1/2) (fun v h e => fixed e (core v h e).1) no
  have third := miss (2*s+1/2) (fun v h e => fixed e (core v h e).2) no
  rcases first with a|a
  · have b := second.resolve_left (not_not.mpr (opposite sm ox a (Or.inl rfl)))
    exact (third.resolve_left (not_not.mpr (opposite sm ox a (Or.inr rfl)))) (otherHalf sm oy b)
  have b := second.resolve_right (not_not.mpr (opposite sm oy a (Or.inl rfl)))
  exact (third.resolve_right (not_not.mpr (opposite sm oy a (Or.inr rfl)))) (otherHalf sm ox b)

end RunnerDouble
end


-- Fit.lean
section
/-! Scaled simultaneous distances for a time and twice the time.
Supporting work toward arXiv:2610.40694v3 Conjecture 1.20. -/
namespace RunnerDouble
open Finset RunnerShift OMA.S_barely_lonely_runners_sum_triple

def Fit (x : ℝ) : Prop := ∃ a : ℤ, (1 ≤ x-5*a ∧ x-5*a ≤ 2) ∨ (3 ≤ x-5*a ∧ x-5*a ≤ 4)

variable {x y : ℝ} {a b c k : ℕ}

lemma Fit.move (ok : Fit x) (j : ℤ) (eq : y = x + 5*j) : Fit y := by
  obtain ⟨i,h⟩ := ok
  refine ⟨i+j,?_⟩
  rw [Int.cast_add,show y - 5*((i : ℝ)+j) = x-5*i by linarith]
  exact h

lemma Fit.neg (ok : Fit x) : Fit (-x) := by
  obtain ⟨i,h|h⟩ := ok
  · exact ⟨-i-1,Or.inr (by push_cast; constructor <;> linarith)⟩
  exact ⟨-i-1,Or.inl (by push_cast; constructor <;> linarith)⟩

lemma Fit.shift (ok : Fit ((5*k : ℕ)*x)) (j : ℤ) : Fit ((5*k : ℕ)*(x+j)) := by
  apply ok.move (k*j)
  push_cast
  ring

lemma Fit.closed (u : ℤ) (h : u%5 ≠ 0) : Fit u := by
  refine ⟨u/5,?_⟩
  have e : (u : ℝ) - 5*((u/5 : ℤ) : ℝ) = ((u%5 : ℤ) : ℝ) := by
    exact_mod_cast (show u-5*(u/5) = u%5 by omega)
  rw [e]
  rcases show (1 ≤ u%5 ∧ u%5 ≤ 2) ∨ (3 ≤ u%5 ∧ u%5 ≤ 4) by omega with l|l
  · exact Or.inl (by exact_mod_cast l)
  exact Or.inr (by exact_mod_cast l)

def Digit (r : ℤ) := r%5 = 1 ∨ r%5 = 3

lemma Fit.segment (u : ℤ) (d : Digit u) (l : (u : ℝ) ≤ x) (h : x ≤ u+1) : Fit x := by
  refine ⟨u/5,?_⟩
  rcases d with e|e
  · have a : (u : ℝ)-5*((u/5 : ℤ) : ℝ) = 1 := by
      exact_mod_cast (show u-5*(u/5) = 1 by omega)
    left; constructor <;> linarith
  have a : (u : ℝ)-5*((u/5 : ℤ) : ℝ) = 3 := by
    exact_mod_cast (show u-5*(u/5) = 3 by omega)
  right; constructor <;> linarith

lemma Fit.adjust (u i : ℤ) (d : Digit (i+u)) (h : (i : ℝ) ≤ x ∧ x ≤ i+1) :
    Fit (x+u) := by
  apply Fit.segment _ d <;> push_cast <;> linarith

lemma Fit.bounds (h : Fit x) :
    1/5 ≤ nearestIntDist (x/5) ∧ 1/5 ≤ nearestIntDist (2*x/5) := by
  have safe (v : ℝ) (k : ℤ) (l : 1 ≤ v - 5*k) (u : v - 5*k ≤ 4) :
      1/5 ≤ nearestIntDist (v/5) := by
    let j := round (v/5)
    change 1/5 ≤ |v/5-(j : ℝ)|
    rcases le_or_gt j k with low|high
    · have : (j : ℝ) ≤ k := by exact_mod_cast low
      exact le_trans (by linarith) (le_abs_self _)
    have : (k : ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
    exact le_trans (by linarith) (neg_le_abs _)
  obtain ⟨k,h|h⟩ := h
  · exact ⟨safe x k h.1 (by linarith), safe _ (2*k) (by push_cast;linarith) (by push_cast;linarith)⟩
  exact ⟨safe x k (by linarith) h.2, safe _ (2*k+1) (by push_cast;linarith) (by push_cast;linarith)⟩

lemma Fit.small (p : 0 < x) (h : x ≤ 1) : ∃ j : ℤ, Fit (j*x) := by
  let j := ⌈1/x⌉
  have lo := Int.le_ceil (1/x)
  have hi := Int.ceil_lt_add_one (1/x)
  field_simp at lo hi
  exact ⟨j,0,Or.inl (by unfold j; push_cast; constructor <;> linarith)⟩

lemma Fit.multiple (nz : ∀ i : ℤ, 2*x ≠ 5*i) : ∃ j : ℤ, Fit (j*x) := by
  let i := round (x/5)
  let u := x-5*i
  have h : |u| ≤ 5/2 := by
    have v := abs_sub_round (x/5)
    rw [abs_le] at v ⊢
    dsimp [u,i]; constructor <;> linarith
  have ne : u ≠ 0 := fun z => nz (2*i) (by push_cast; unfold u at z; linarith)
  have pos := abs_pos.mpr ne
  obtain ⟨j,f⟩ : ∃ j : ℤ, Fit (j*|u|) := by
    by_cases s : |u| ≤ 1
    · exact Fit.small pos s
    by_cases b : |u| ≤ 2
    · exact ⟨1,0,Or.inl (by push_cast; constructor <;> linarith)⟩
    have ht : 0 < 5-2*|u| := by
      by_contra! z
      rcases le_total 0 u with l|l
      · rw [abs_of_nonneg l] at z h
        apply nz (2*i+1)
        push_cast; unfold u at *; linarith
      rw [abs_of_nonpos l] at z h
      apply nz (2*i-1)
      push_cast; unfold u at *; linarith
    obtain ⟨j,g⟩ := Fit.small ht (by linarith)
    refine ⟨-2*j,g.move (-j) ?_⟩
    push_cast; ring
  rcases le_total 0 u with l|l
  · rw [abs_of_nonneg l] at f
    exact ⟨j,f.move (j*i) (by push_cast; unfold u; ring)⟩
  rw [abs_of_nonpos l] at f
  exact ⟨-j,f.move (-j*i) (by push_cast; unfold u; ring)⟩

end RunnerDouble
end


-- Fifth.lean
section
namespace RunnerDouble
open Finset
variable {x y k : ℕ} {s : ℝ}

lemma toFin (x : ℤ) : ∃ a : Fin 5, (a.val : ℤ) = x%5 :=
  ⟨⟨(x%5).toNat,by omega⟩,by dsimp; omega⟩

lemma digitsOne (y : ℕ) (hy : ¬5 ∣ y) (i u : ℤ) :
    ∃ j : ℤ, j%5 ≠ u%5 ∧ Digit (i+y*j) := by
  have test : ∀ a b c : Fin 5, b.val ≠ 0 → ∃ j : Fin 5, j.val ≠ c.val ∧
      ((a.val : ℤ)+b.val*j.val)%5 ∈ ({1,3} : Finset ℤ) := by decide +kernel
  obtain ⟨a,ha⟩ := toFin i
  obtain ⟨b,hb⟩ := toFin y
  obtain ⟨c,hc⟩ := toFin u
  obtain ⟨j,nj,h⟩ := test a b c (by omega)
  simp only [mem_insert,mem_singleton] at h
  refine ⟨j.val,by omega,?_⟩
  have e : (i+(y : ℤ)*j.val)%5 = ((a.val : ℤ)+b.val*j.val)%5 := by
    have b' : (y : ℤ) ≡ b.val [ZMOD 5] := by simp [Int.ModEq,hb]
    have a' : i ≡ a.val [ZMOD 5] := by simp [Int.ModEq,ha]
    exact a'.add (b'.mul_right _)
  unfold Digit; rwa [e]

lemma digitsTwo (hx : ¬5 ∣ x) (hy : ¬5 ∣ y) :
    ∃ j : ℤ, Digit (x*j) ∧ Digit (((if 5 ∣ x+y then 1 else 0) : ℤ)+y*j) := by
  have test : ∀ a b : Fin 5, a.val ≠ 0 → b.val ≠ 0 → ∃ j : Fin 5,
      (a.val*j.val%5 ∈ ({1,3} : Finset ℕ)) ∧
      ((if 5 ∣ a.val+b.val then 1 else 0)+b.val*j.val)%5 ∈ ({1,3} : Finset ℕ) := by
    decide +kernel
  obtain ⟨a,ha⟩ := toFin x
  obtain ⟨b,hb⟩ := toFin y
  obtain ⟨j,l,r⟩ := test a b (by omega) (by omega)
  simp only [mem_insert,mem_singleton] at l r
  have d : 5 ∣ x+y ↔ 5 ∣ a.val+b.val := by omega
  have e (v : ℕ) (w : Fin 5) (eq : (w.val : ℤ) = v%5) :
      ((v : ℤ)*j.val)%5 = ((w.val*j.val%5 : ℕ) : ℤ) := by
    have u : (v : ℤ) ≡ w.val [ZMOD 5] := by simp [Int.ModEq,eq]
    rw [Int.natCast_emod,Nat.cast_mul]
    norm_num
    exact u.mul_right _
  refine ⟨j.val,?_,?_⟩
  · unfold Digit
    rw [e x a ha]
    omega
  unfold Digit
  simp only [d]
  by_cases hh : 5 ∣ a.val + b.val <;> simp only [hh,↓reduceIte] at r ⊢ <;>
    have em := e y b hb <;> omega

lemma shiftOne (hy : ¬5 ∣ y) (s : ℝ) (u : ℤ) :
    ∃ j : ℤ, j%5 ≠ u%5 ∧ Fit (y*(s+j)) := by
  obtain ⟨j,nj,h⟩ := digitsOne y hy ⌊(y : ℝ)*s⌋ u
  refine ⟨j,nj,?_⟩
  rw [mul_add,← Int.cast_natCast (R := ℝ) y,← Int.cast_mul,Int.cast_natCast]
  exact Fit.adjust _ _ h ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩

def Trio (x y z : ℕ) := ∃ t : ℝ, Fit (x*t) ∧ Fit (y*t) ∧ Fit (z*t)

lemma Trio.swap {z : ℕ} (h : Trio x y z) : Trio y x z := by
  obtain ⟨t,ha,hb,hc⟩ := h
  exact ⟨t,hb,ha,hc⟩

lemma Trio.turn {z : ℕ} (h : Trio x y z) : Trio y z x := by
  obtain ⟨t,ha,hb,hc⟩ := h
  exact ⟨t,hb,hc,ha⟩

lemma anchor (px : 0 < x) (hx : ¬5 ∣ x) (hy : ¬5 ∣ y) (nd : ¬ x ∣ 2*k) :
    Trio x y (5*k) := by
  have p : (0 : ℝ) < x := by exact_mod_cast px
  have nz (i : ℤ) : 2*(5*(k : ℝ)/x) ≠ 5*i := by
    intro h
    field_simp at h
    apply nd
    apply Int.natCast_dvd_natCast.mp
    refine ⟨i,?_⟩
    have e : (2 : ℝ)*k = (x : ℝ)*i := by linarith
    exact_mod_cast e
  obtain ⟨a,hit⟩ := Fit.multiple nz
  obtain ⟨j,nj,ok⟩ := shiftOne hy ((a : ℝ)/x) (-a*(x:ℤ)^3)
  refine ⟨_,?_,ok,Fit.shift ?_ j⟩
  · have u : (a+x*j)%5 ≠ 0 := by
      rw [Int.add_emod,Int.mul_emod]
      have me : (x : ℤ) ≡ (x : ℤ)%5 [ZMOD 5] := by simp [Int.ModEq]
      have ev : (-a*(x:ℤ)^3)%5 = (-a*((x:ℤ)%5)^3)%5 := (me.pow 3).mul_left _
      rw [ev] at nj
      have h : (x : ℤ)%5 = 1 ∨ (x : ℤ)%5 = 2 ∨ (x : ℤ)%5 = 3 ∨ (x : ℤ)%5 = 4 := by omega
      rcases h with h|h|h|h <;> rw [h] at nj ⊢ <;> norm_num at nj ⊢ <;> omega
    rw [show (x : ℝ)*(a/x+j) = ((a+x*j : ℤ) : ℝ) by push_cast; field_simp]
    exact Fit.closed _ u
  rw [show ((5*k : ℕ) : ℝ)*((a : ℝ)/x) = a*(5*(k : ℝ)/x) by push_cast; ring]
  exact hit

end RunnerDouble
end


-- Trio.lean
section
namespace RunnerDouble
variable {x y k : ℕ}

lemma floorMove {t : ℝ} (v : ℕ) (i j : ℤ) (d : Digit (i+v*j))
    (h : (i : ℝ) ≤ v*t ∧ v*t ≤ i+1) : Fit (v*(t+j)) := by
  rw [mul_add,← Int.cast_natCast (R := ℝ) v,← Int.cast_mul,Int.cast_natCast]
  exact Fit.adjust _ _ d h

lemma blockedPair (px : 0 < x) (xy : x ≤ y) (pk : 0 < k)
    (hx : ¬5 ∣ x) (hy : ¬5 ∣ y) (dx : x ∣ 2*k) (dy : y ∣ 2*k) :
    Trio x y (5*k) := by
  obtain ⟨j,dxj,dyj⟩ := digitsTwo hx hy
  have p : (0 : ℝ) < k := by exact_mod_cast pk
  have px' : (0 : ℝ) < x := by exact_mod_cast px
  have py : (0 : ℝ) < y := by exact_mod_cast (px.trans_le xy)
  have by' : (y : ℝ) ≤ 2*k := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < 2*k) dy
  have bx' : (x : ℝ) ≤ 2*k := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < 2*k) dx
  have base (t : ℝ) (a : 0 ≤ x*t ∧ x*t ≤ 1)
      (b : let r : ℤ := if 5 ∣ x+y then 1 else 0
           (r : ℝ) ≤ y*t ∧ y*t ≤ r+1) (z : Fit ((5*k : ℕ)*t)) : Trio x y (5*k) := by
    refine ⟨t+j,floorMove x 0 j (by simpa using dxj) ?_,floorMove y _ j dyj b,z.shift j⟩
    simpa using a
  by_cases opp : 5 ∣ x+y
  · have lt : x < y := by omega
    obtain ⟨a,ea⟩ := dx
    obtain ⟨b,eb⟩ := dy
    have bl : b < a := by
      have pb : 0 < b := Nat.pos_of_mul_pos_left (by omega : 0 < y*b)
      have le := Nat.mul_lt_mul_of_pos_right lt pb
      by_contra! e
      have := Nat.mul_le_mul_left x e
      omega
    have eq : (2 : ℝ)*k = x*a := by exact_mod_cast ea
    have eq' : (2 : ℝ)*k = y*b := by exact_mod_cast eb
    have dl : (b : ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    apply base ((5*(b : ℝ)+2)/(10*k))
    · constructor
      · positivity
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left dl px'.le]
    · simp only [opp,↓reduceIte,Int.cast_one]
      constructor <;> field_simp <;> nlinarith
    have e : ((5*k : ℕ) : ℝ)*((5*(b : ℝ)+2)/(10*k)) = (5*b+2 : ℝ)/2 := by
      push_cast; field_simp; norm_num
    rw [e]
    refine ⟨b/2,?_⟩
    rcases Int.even_or_odd b with ⟨i,hi⟩|⟨i,hi⟩
    · have h : (b : ℝ) = 2*(((b : ℤ)/2 : ℤ) : ℝ) := by
        exact_mod_cast (show (b : ℤ) = 2*((b : ℤ)/2) by omega)
      left; constructor <;> linarith
    have h : (b : ℝ) = 2*(((b : ℤ)/2 : ℤ) : ℝ)+1 := by
      exact_mod_cast (show (b : ℤ) = 2*((b : ℤ)/2)+1 by omega)
    right; constructor <;> linarith
  apply base (1/(5*(k : ℝ)))
  · constructor
    · positivity
    field_simp; linarith
  · simp only [opp,↓reduceIte,Int.cast_zero,zero_add]
    constructor
    · positivity
    field_simp; linarith
  have e : ((5*k : ℕ) : ℝ)*(1/(5*k)) = 1 := by push_cast; field_simp
  rw [e]
  exact ⟨0,Or.inl (by norm_num)⟩

lemma oneMultiple (px : 0 < x) (py : 0 < y) (pk : 0 < k)
    (hx : ¬5 ∣ x) (hy : ¬5 ∣ y) : Trio x y (5*k) := by
  by_cases dx : x ∣ 2*k
  · by_cases dy : y ∣ 2*k
    · rcases le_total x y with l|l
      · exact blockedPair px l pk hx hy dx dy
      exact (blockedPair py l pk hy hx dy dx).swap
    exact (anchor py hy hx dy).swap
  exact anchor px hx hy dx

theorem threeRows (a b c : ℕ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) : Trio a b c := by
  generalize measure : a+b+c = N
  induction N using Nat.strong_induction_on generalizing a b c with
  | h N ih =>
    have two (u v z : ℕ) (pu : 0 < u) (pv : 0 < v) (nz : ¬5 ∣ z)
        (size : 5*u+5*v+z = N) : Trio (5*u) (5*v) z := by
      obtain ⟨t,hu,hv,_⟩ := ih (u+v+u) (by omega) u v u pu pv pu rfl
      obtain ⟨j,_,hz⟩ := shiftOne nz (t/5) 0
      have ok (w : ℕ) (hw : Fit (w*t)) : Fit ((5*w : ℕ)*(t/5+(j : ℝ))) := by
        apply Fit.shift
        rwa [show ((5*w : ℕ) : ℝ)*(t/5) = w*t by push_cast; ring]
      exact ⟨_,ok u hu,ok v hv,hz⟩
    by_cases ha : 5 ∣ a
    · obtain ⟨u,rfl⟩ := ha
      by_cases hb : 5 ∣ b
      · obtain ⟨v,rfl⟩ := hb
        by_cases hc : 5 ∣ c
        · obtain ⟨w,rfl⟩ := hc
          obtain ⟨t,x,y,z⟩ := ih (u+v+w) (by omega) u v w (by omega) (by omega) (by omega) rfl
          have back (i : ℕ) : ((5*i : ℕ) : ℝ)*(t/5) = i*t := by push_cast; ring
          exact ⟨t/5,by rwa [back],by rwa [back],by rwa [back]⟩
        exact two u v c (by omega) (by omega) hc measure
      by_cases hc : 5 ∣ c
      · obtain ⟨w,rfl⟩ := hc
        exact (two w u b (by omega) (by omega) hb (by omega)).turn
      exact (oneMultiple pb pc (by omega : 0 < u) hb hc).turn.turn
    by_cases hb : 5 ∣ b
    · obtain ⟨v,rfl⟩ := hb
      by_cases hc : 5 ∣ c
      · obtain ⟨w,rfl⟩ := hc
        exact (two v w a (by omega) (by omega) ha (by omega)).turn.turn
      exact (oneMultiple pc pa (by omega : 0 < v) hc ha).turn
    by_cases hc : 5 ∣ c
    · obtain ⟨w,rfl⟩ := hc
      exact oneMultiple pa pb (by omega) ha hb
    have good (v : ℕ) (nv : ¬5 ∣ v) : Fit ((v : ℝ)*1) := by
      simpa using Fit.closed v (by omega)
    exact ⟨1,good a ha,good b hb,good c hc⟩

end RunnerDouble
end


-- Moves.lean
section
namespace RunnerDouble
open RunnerPlane

def Dim (a : Vec) := 5 ∣ a.1 ∧ 5 ∣ a.2
def Basis (a b : Vec) := ¬5 ∣ D a b
def Fits (a b c d : Vec) :=
  ∃ x y, Fit (L a x y) ∧ Fit (L b x y) ∧ Fit (L c x y) ∧ Fit (L d x y)

variable {a b c d : Vec} {v w j : ℤ} {s t : ℝ}

lemma Basis.flip (h : Basis a b) : Basis b a := by
  unfold Basis at *
  rwa [skew,dvd_neg]

lemma Basis.nz (h : Basis a b) : D a b ≠ 0 := fun eq => h (eq.symm ▸ dvd_zero 5)

lemma Dim.fix (h : Dim a) (b : Vec) : 5 ∣ D a b :=
  dvd_sub (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2 _)

lemma cancel5 (hv : ¬5 ∣ v) (h : 5 ∣ v*w) : 5 ∣ w :=
  ((by norm_num : Prime (5 : ℤ)).dvd_or_dvd h).resolve_left hv

lemma Basis.spans (h : Basis a b) (hc : ¬ Dim c) : Basis c a ∨ Basis c b := by
  by_contra! no
  have l : 5 ∣ D c a := not_not.mp no.1
  have r : 5 ∣ D c b := not_not.mp no.2
  have row (p : Vec → ℤ) (e : D a b*p c = D c b*p a - D c a*p b) : 5 ∣ p c := by
    apply cancel5 h
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left r _) (dvd_mul_of_dvd_left l _)
  exact hc ⟨row Prod.fst (by unfold D; ring),row Prod.snd (by unfold D; ring)⟩

lemma move (a b : Vec) (s t j : ℝ) :
    L a (s+b.2*j) (t-b.1*j) = L a s t + D a b*j := by
  unfold L D
  push_cast
  ring

lemma along (a : Vec) (s t j : ℝ) : L a (s+a.2*j) (t-a.1*j) = L a s t := by
  rw [move,show D a a = 0 by unfold D; ring]
  simp

lemma Fit.keep {x : ℝ} (h : Fit x) (dv : 5 ∣ v) (j : ℤ) : Fit (x+v*(j : ℝ)) := by
  obtain ⟨i,rfl⟩ := dv
  apply h.move (i*j)
  push_cast
  ring

lemma Fit.choose (x : ℝ) (hv : ¬5 ∣ v) (w : ℤ) :
    ∃ j : ℤ, j%5 ≠ w%5 ∧ Fit (x+v*(j : ℝ)) := by
  let r := (v%5).toNat
  have h : (r : ℤ) = v%5 := by unfold r; omega
  obtain ⟨i,ni,dig⟩ := digitsOne r (by omega) ⌊x⌋ w
  have eq : v ≡ r [ZMOD 5] := by simp [Int.ModEq,h]
  have e : (⌊x⌋+v*i)%5 = (⌊x⌋+(r : ℤ)*i)%5 := (eq.mul_right _).add_left _
  refine ⟨i,ni,?_⟩
  rw [← Int.cast_mul]
  exact Fit.adjust _ _ (by unfold Digit; rwa [e]) ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩

lemma avoidRoot (v : ℤ) (hw : ¬5 ∣ w) :
    ∃ k : ℤ, ∀ j : ℤ, j%5 ≠ k%5 → (v+w*j)%5 ≠ 0 := by
  by_cases h : ∃ i, (v+w*i)%5 = 0
  · obtain ⟨i,hi⟩ := h
    refine ⟨i,fun l ne eq => ?_⟩
    have d : 5 ∣ w*(l-i) := by
      rw [show w*(l-i) = (v+w*l)-(v+w*i) by ring]
      exact dvd_sub (Int.dvd_of_emod_eq_zero eq) (Int.dvd_of_emod_eq_zero hi)
    have := cancel5 hw d
    omega
  exact ⟨0,fun j _ eq => h ⟨j,eq⟩⟩

lemma hitsTwo (ab : Basis a b) (zc : Dim c) (zd : Dim d)
    (hc : Fit (L c s t)) (hd : Fit (L d s t)) : Fits a b c d := by
  obtain ⟨j,_,ha⟩ := Fit.choose (L a s t) ab 0
  obtain ⟨k,_,hb⟩ := Fit.choose (L b s t) ab.flip 0
  refine ⟨(s+b.2*(j : ℝ))+a.2*(k : ℝ),(t-b.1*(j : ℝ))-a.1*(k : ℝ),?_,?_,?_,?_⟩
  · rwa [along,move]
  · rwa [move,along]
  · rw [move,move]
    exact (hc.keep (zc.fix b) j).keep (zc.fix a) k
  rw [move,move]
  exact (hd.keep (zd.fix b) j).keep (zd.fix a) k

lemma hitsAnchor (ab : Basis a b) (ca : Basis c a) (zd : Dim d)
    (cd : D c d ≠ 0) : Fits a b c d := by
  let u := 1/(D d c : ℝ)
  let x := c.2*u
  let y := -c.1*u
  have hc : L c x y = 0 := by unfold x y L; ring
  have hd : Fit (L d x y) := by
    have h : (D d c : ℝ) ≠ 0 := by exact_mod_cast rev cd
    rw [show L d x y = (D d c : ℝ)*u by unfold x y D L; push_cast; ring,
      show (D d c : ℝ)*u = 1 by unfold u; field_simp]
    exact ⟨0,Or.inl (by norm_num)⟩
  obtain ⟨j,_,ha⟩ := Fit.choose (L a x y) ab 0
  obtain ⟨l,avoid⟩ := avoidRoot (D c b*j) ca
  obtain ⟨k,nk,hb⟩ := Fit.choose (L b x y) ab.flip l
  refine ⟨(x+b.2*(j : ℝ))+a.2*(k : ℝ),(y-b.1*(j : ℝ))-a.1*(k : ℝ),?_,?_,?_,?_⟩
  · rwa [along,move]
  · rwa [move,along]
  · rw [move,move,hc,zero_add,← Int.cast_mul,← Int.cast_mul,← Int.cast_add]
    exact Fit.closed _ (avoid k nk)
  rw [move,move]
  exact (hd.keep (zd.fix b) j).keep (zd.fix a) k

end RunnerDouble
end


-- Rank.lean
section
namespace RunnerDouble
open Finset RunnerPlane

variable {a b c d : Vec} {s t : ℝ}

/-- When three rows have a common direction, fit those first and then
use the independent direction exclusively for the other row. -/
lemma threeParallel (ab : Basis a b) (bd : D b d = 0) (cd : D c d = 0)
    (nd : d ≠ (0,0)) (h : Fit (L b s t) ∧ Fit (L c s t) ∧ Fit (L d s t)) :
    Fits a b c d := by
  have nz : (D a d : ℝ) ≠ 0 := by exact_mod_cast (alt nd ab.nz).resolve_right (not_not.mpr bd)
  let j := (1-L a s t)/(D a d : ℝ)
  refine ⟨s+d.2*j,t-d.1*j,?_,?_,?_,?_⟩
  · rw [move,show (D a d : ℝ)*j = 1-L a s t by unfold j; field_simp,add_sub_cancel]
    exact ⟨0,Or.inl (by norm_num)⟩
  · simpa [move,bd] using h.1
  · simpa [move,cd] using h.2.1
  rw [along]; exact h.2.2

lemma Fits.flip (h : Fits a b c d) : Fits b a c d := by
  obtain ⟨x,y,h1,h2,h3,h4⟩ := h
  exact ⟨x,y,h2,h1,h3,h4⟩

lemma Fits.rotate (h : Fits a b c d) : Fits c a b d := by
  obtain ⟨x,y,h1,h2,h3,h4⟩ := h
  exact ⟨x,y,h3,h1,h2,h4⟩

lemma leading (ab : Basis a b) (ca : Basis c a) (zd : Dim d)
    (nd : d ≠ (0,0)) (h : ∃ s t, Fit (L b s t) ∧ Fit (L c s t) ∧ Fit (L d s t)) :
    Fits a b c d := by
  by_cases cd : D c d = 0
  · by_cases bd : D b d = 0
    · obtain ⟨x,y,good⟩ := h
      exact threeParallel ab bd cd nd good
    exact (hitsAnchor ca.flip ab.flip zd bd).rotate.flip
  exact hitsAnchor ab ca zd cd

variable {V : Finset ℕ} {f : ℕ → Vec}

def Attained (V : Finset ℕ) (f : ℕ → Vec) :=
  ∃ s t, ∀ v ∈ V, Fit (L (f v) s t)

lemma subThree (pos : ∀ v ∈ V, 0 < v) (orig : On V f)
    {u v w : ℕ} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) :
    ∃ s t, Fit (L (f u) s t) ∧ Fit (L (f v) s t) ∧ Fit (L (f w) s t) := by
  obtain ⟨x,y,p⟩ := orig
  obtain ⟨r,h1,h2,h3⟩ := threeRows u v w (pos u hu) (pos v hv) (pos w hw)
  have e (i : ℕ) (hi : i ∈ V) : L (f i) (x*r) (y*r) = i*r := by
    rw [← p i hi]; unfold L; ring
  refine ⟨x*r,y*r,?_⟩
  rw [e u hu,e v hv,e w hw]; exact ⟨h1,h2,h3⟩

lemma noDim (card : V.card = 4) (h : ∀ v ∈ V, ¬Dim (f v)) : Attained V f := by
  let banned := fun v => (range 5).filter fun i : ℕ => 5 ∣ (f v).1 + (f v).2*i
  have atMost (v : ℕ) (hv : v ∈ V) : (banned v).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨pi,di⟩ := mem_filter.mp hi
    obtain ⟨pj,dj⟩ := mem_filter.mp hj
    rw [mem_range] at pi pj
    have ny : ¬5 ∣ (f v).2 := fun e =>
      h v hv ⟨by simpa using dvd_sub di (dvd_mul_of_dvd_left e (i : ℤ)),e⟩
    have dd := dvd_sub di dj
    rw [add_sub_add_left_eq_sub,← mul_sub] at dd
    have := cancel5 ny dd
    omega
  have small : (V.biUnion banned).card < (range 5).card := by
    apply lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum atMost))
    simp [card]
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨1,i,fun v hv => ?_⟩
  have e : ¬ 5 ∣ (f v).1 + (f v).2*i :=
    fun d => out (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hi,d⟩⟩)
  simpa [L] using Fit.closed ((f v).1 + (f v).2*i) (by omega)

def Rank (V : Finset ℕ) (f : ℕ → Vec) :=
  ∃ a ∈ V, ∃ b ∈ V, Basis (f a) (f b)

theorem full (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v) (orig : On V f)
    (rank : Rank V f) : Attained V f := by
  by_cases all : ∀ v ∈ V, ¬Dim (f v)
  · exact noDim card all
  push Not at all
  obtain ⟨d,hd,zd⟩ := all
  obtain ⟨a,ha,b,hb,ab⟩ := rank
  have diff : a ≠ b := by
    rintro rfl
    exact ab.nz (by unfold D; ring)
  have ad : a ≠ d := by rintro rfl; exact ab (zd.fix _)
  have bd : b ≠ d := by rintro rfl; exact ab.flip (zd.fix _)
  have sub : ({a,b,d} : Finset ℕ) ⊆ V := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,hb,hd⟩
  have sz : ({a,b,d} : Finset ℕ).card = 3 := by simp [diff,ad,bd]
  obtain ⟨c,hc,no⟩ := exists_mem_notMem_of_card_lt_card (show ({a,b,d} : Finset ℕ).card < V.card by omega)
  have eq := eq_of_subset_of_card_le (insert_subset hc sub)
    (show V.card ≤ (insert c {a,b,d} : Finset ℕ).card by rw [card_insert_of_notMem no,sz,card])
  have nz : f d ≠ (0,0) := by
    obtain ⟨x,y,r⟩ := orig
    intro z
    have p : (0 : ℝ) < d := by exact_mod_cast pos d hd
    rw [← r d hd,z] at p
    simp [L] at p
  have win : Fits (f a) (f b) (f c) (f d) := by
    by_cases zc : Dim (f c)
    · obtain ⟨x,y,_,g,k⟩ := subThree pos orig hb hc hd
      exact hitsTwo ab zc zd g k
    rcases ab.spans zc with ca|cb
    · exact leading ab ca zd nz (subThree pos orig hb hc hd)
    exact (leading ab.flip cb zd nz (subThree pos orig ha hc hd)).flip
  obtain ⟨x,y,g,h,i,j⟩ := win
  refine ⟨x,y,?_⟩
  rw [← eq]
  simp only [forall_mem_insert,mem_singleton,forall_eq]
  exact ⟨i,g,h,j⟩

end RunnerDouble
end


-- Saturation.lean
section
/-! Saturating the lattice at five. Adapted from the earlier two-parameter
argument in RunnerPlane. Both real directions are preserved. -/
namespace RunnerDouble
open Finset RunnerPlane

variable {V : Finset ℕ} {f : ℕ → Vec}

lemma oneLine (no : ¬ Rank V f) :
    (∀ v ∈ V, (f v).1%5 = 0) ∨ ∃ k : ℤ, ∀ v ∈ V, ((f v).2 - k*(f v).1)%5 = 0 := by
  by_cases h : ∀ v ∈ V, (f v).1%5 = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨a,ma,nz⟩ := h
  let x := (f a).1
  let y := (f a).2
  have unit : ¬5 ∣ x := by unfold x; omega
  obtain ⟨i,hi⟩ : ∃ i : ℤ, 5 ∣ x*i-1 := by
    have e : x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4 := by omega
    rcases e with l|l|l|l
    · exact ⟨1,by omega⟩
    · exact ⟨3,by omega⟩
    · exact ⟨2,by omega⟩
    exact ⟨4,by omega⟩
  refine Or.inr ⟨i*y,fun v hv => ?_⟩
  have det : 5 ∣ D (f a) (f v) := by
    by_contra q
    exact no ⟨a,ma,v,hv,q⟩
  apply Int.emod_eq_zero_of_dvd
  apply cancel5 unit
  rw [show x*((f v).2-i*y*(f v).1) = D (f a) (f v) - (x*i-1)*(y*(f v).1) by
    unfold D x y; ring]
  exact dvd_sub det (dvd_mul_of_dvd_left hi _)

lemma dropFive (no : ¬Rank V f) {a b : ℕ} (ma : a ∈ V) (mb : b ∈ V) :
    ∃ g, Included V f g ∧ Included V g f ∧ D (f a) (f b) = 5*D (g a) (g b) := by
  rcases oneLine no with h|⟨k,h⟩
  · let g : ℕ → Vec := fun v => ((f v).1/5,(f v).2)
    have i (v : ℕ) (hv : v ∈ V) : (f v).1 = 5*(g v).1 := by
      unfold g
      dsimp
      have := h v hv
      omega
    have r (v : ℕ) (hv : v ∈ V) : ((f v).1 : ℝ) = 5*(g v).1 := by exact_mod_cast i v hv
    refine ⟨g,fun x y => ⟨5*x,y,fun v hv => ?_⟩,fun x y => ⟨x/5,y,fun v hv => ?_⟩,?_⟩
    · unfold L
      rw [r v hv]
      dsimp [g]
      ring
    · unfold L
      rw [r v hv]
      dsimp [g]
      ring
    unfold D
    rw [i a ma,i b mb]
    dsimp [g]
    ring
  let g : ℕ → Vec := fun v => ((f v).1,((f v).2-k*(f v).1)/5)
  have i (v : ℕ) (hv : v ∈ V) : (f v).2 = 5*(g v).2 + k*(f v).1 := by
    dsimp [g]
    have := h v hv
    omega
  have r (v : ℕ) (hv : v ∈ V) : ((f v).2 : ℝ) = 5*(g v).2 + k*(f v).1 := by
    exact_mod_cast i v hv
  refine ⟨g,fun x y => ⟨x+k*y,5*y,fun v hv => ?_⟩,
    fun x y => ⟨x-k*y/5,y/5,fun v hv => ?_⟩,?_⟩
  · unfold L
    rw [r v hv]
    dsimp [g]
    ring
  · unfold L
    rw [r v hv]
    dsimp [g]
    ring
  unfold D
  rw [i a ma,i b mb]
  dsimp [g]
  ring


theorem fourPlane (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v) (orig : On V f)
    {a b : ℕ} (ma : a ∈ V) (mb : b ∈ V) (indep : D (f a) (f b) ≠ 0) :
    Attained V f := by
  generalize measure : (D (f a) (f b)).natAbs = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases rank : Rank V f
    · exact full card pos orig rank
    obtain ⟨g,forward,back,eq⟩ := dropFive rank ma mb
    have ne : D (g a) (g b) ≠ 0 := by omega
    have lt : (D (g a) (g b)).natAbs < n := by omega
    obtain ⟨s,t,good⟩ := ih _ lt (forward.on orig) ne rfl
    obtain ⟨x,y,p⟩ := back s t
    exact ⟨x,y,fun v hv => by rw [p v hv]; exact good v hv⟩

end RunnerDouble
end


-- Hex.lean
section
/-! The six forms x,y,x+y,x-y,2x-y,x-2y and their half translates.
Analysis toward the small cases of Yi, Gill, Kim and Bu,
arXiv:2610.40694v3 Conjecture 1.20. Credit: @abishekraom. -/
namespace RunnerHex
open RunnerGrid RunnerShift OMA.S_barely_lonely_runners_sum_triple

abbrev Col := Fin 6 → ℤ
def P : Col := ![1,0,1,1,2,1]
def Q : Col := ![0,1,1,-1,-1,-2]

def Won (a b : Col) := ∃ s t : ℝ, ∀ i, 1/5 ≤ nearestIntDist (a i*s + b i*t)
def Gen (a b c : Col) := ∃ x y : ℤ, ∀ i, c i = a i*x+b i*y
def Lift (a b p : Col) (q : ℤ) :=
  ∃ c : Col, Gen a b c ∧ ∀ i, ∃ k : ℤ, c i = p i+q*k

variable {a b c d e p : Col} {q : ℤ}

lemma small : ∀ i, |P i| ≤ 2 ∧ |Q i| ≤ 2 := by decide +kernel

lemma offsets (e : Col) (a : 2 ∣ e 0) (b : 2 ∣ e 1) (odd : ∃ i, ¬2 ∣ e i) :
    ∃ u v : ℤ, ∀ i, ¬4 ∣ P i*u+Q i*v+2*e i := by
  have test : ∀ a b c d : Fin 2, a.val ≠ 0 ∨ b.val ≠ 0 ∨ c.val ≠ 0 ∨ d.val ≠ 0 →
      ∃ u v : Fin 4, ∀ i, ¬4 ∣ P i*u.val+Q i*v.val+
        2*(![0,0,(a.val : ℤ),b.val,c.val,d.val] i) := by decide +kernel
  let h : Fin 6 → Fin 2 := fun i => ⟨(e i%2).toNat,by omega⟩
  have cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have ne : (h 2).val ≠ 0 ∨ (h 3).val ≠ 0 ∨ (h 4).val ≠ 0 ∨ (h 5).val ≠ 0 := by
    obtain ⟨i,hi⟩ := odd
    dsimp only [h]
    rcases cases i with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨u,v,g⟩ := test _ _ _ _ ne
  refine ⟨u.val,v.val,fun i => ?_⟩
  specialize g i
  dsimp only [h] at g
  rcases cases i with rfl|rfl|rfl|rfl|rfl|rfl
  · change ¬4 ∣ P 0*u.val+Q 0*v.val+2*0 at g
    omega
  · change ¬4 ∣ P 1*u.val+Q 1*v.val+2*0 at g
    omega
  · change ¬4 ∣ P 2*u.val+Q 2*v.val+2*((e 2%2).toNat : ℤ) at g
    omega
  · change ¬4 ∣ P 3*u.val+Q 3*v.val+2*((e 3%2).toNat : ℤ) at g
    omega
  · change ¬4 ∣ P 4*u.val+Q 4*v.val+2*((e 4%2).toNat : ℤ) at g
    omega
  · change ¬4 ∣ P 5*u.val+Q 5*v.val+2*((e 5%2).toNat : ℤ) at g
    omega

lemma quarterNear {x : ℝ} {k : ℤ} (good : ¬4 ∣ k) (near : |x| ≤ 1/20) :
    1/5 ≤ nearestIntDist (x+k/4) := by
  let z := round (x + k/4)
  have nz : k-4*z ≠ 0 := fun h => good ⟨z,sub_eq_zero.mp h⟩
  have l : (1 : ℝ) ≤ |(k : ℝ)-4*z| := by
    exact_mod_cast (show 1 ≤ |k-4*z| by have := abs_pos.mpr nz; omega)
  change 1/5 ≤ |x + k/4 - (z : ℝ)|
  rw [abs_le] at near
  rcases le_abs.mp l with h|h
  · exact le_trans (by linarith) (le_abs_self _)
  exact le_trans (by linarith) (neg_le_abs _)

lemma Gen.add (hc : Gen a b c) (hd : Gen a b d) (he : Gen a b e) (u v : ℤ) :
    Gen a b (fun i => c i+d i*u+e i*v) := by
  obtain ⟨x,y,fc⟩ := hc
  obtain ⟨r,s,fd⟩ := hd
  obtain ⟨j,k,fe⟩ := he
  refine ⟨x+r*u+j*v,y+s*u+k*v,fun i => ?_⟩
  dsimp only
  rw [fc,fd,fe]
  ring

lemma Gen.win (hc : Gen a b c) (hd : Gen a b d) (he : Gen a b e)
    (r s t : ℝ) (good : ∀ i, 1/5 ≤ nearestIntDist (c i*r+d i*s+e i*t)) : Won a b := by
  obtain ⟨x,y,fc⟩ := hc
  obtain ⟨j,k,fd⟩ := hd
  obtain ⟨l,m,fe⟩ := he
  refine ⟨x*r+j*s+l*t,y*r+k*s+m*t,fun i => ?_⟩
  specialize good i
  rw [fc,fd,fe] at good
  push_cast at good
  convert good using 2
  ring

end RunnerHex
end


-- RaiseHex.lean
section
namespace RunnerHex
open RunnerGrid OMA.S_barely_lonely_runners_sum_triple

variable {a b c d f p : Col} {q : ℤ}

lemma test (big : 20 ≤ q) (four : 4 ∣ q)
    (hc : Gen a b c) (hd : Gen a b d) (hf : Gen a b f)
    (ec : ∀ i, ∃ k : ℤ, c i = P i+q*k) (ed : ∀ i, ∃ k : ℤ, d i = Q i+q*k)
    (sp : ∀ i, |p i| ≤ 2) (err : Col) (ef : ∀ i, f i = p i+q*err i)
    (z : 2 ∣ err 0) (o : 2 ∣ err 1) (odd : ∃ i, ¬2 ∣ err i) : Won a b := by
  obtain ⟨u,v,good⟩ := offsets err z o odd
  obtain ⟨l,el⟩ := four
  have h : (20 : ℝ) ≤ q := by exact_mod_cast big
  have pq : (0 : ℝ) < q := by linarith
  apply hf.win hc hd (1/(2*(q : ℝ))) (u/4) (v/4)
  intro i
  have near : |(p i : ℝ)/(2*q)| ≤ 1/20 := by
    rw [abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2*q)]
    have s : |(p i : ℝ)| ≤ 2 := by exact_mod_cast sp i
    field_simp
    linarith
  obtain ⟨j,hj⟩ := ec i
  obtain ⟨k,hk⟩ := ed i
  apply signedTransfer (quarterNear (good i) near) (l*(j*u+k*v))
  left
  have e : (q : ℝ) = 4*l := by exact_mod_cast el
  rw [ef,hj,hk]
  push_cast
  field_simp
  linear_combination (2*(q : ℝ)*(j*u+k*v)) * e

theorem improve (big : 20 ≤ q) (four : 4 ∣ q)
    (hc : Gen a b c) (hd : Gen a b d) (hf : Gen a b f)
    (ec : ∀ i, ∃ k : ℤ, c i = P i+q*k) (ed : ∀ i, ∃ k : ℤ, d i = Q i+q*k)
    (sp : ∀ i, |p i| ≤ 2) (ef : ∀ i, ∃ k : ℤ, f i = p i+q*k)
    (no : ¬Won a b) : Lift a b p (2*q) := by
  choose k hk using ef
  let err : Col := fun i => k i-c i*k 0-d i*k 1
  let g : Col := fun i => f i+c i*(-(q*k 0))+d i*(-(q*k 1))
  have hg : Gen a b g := hf.add hc hd _ _
  have eg (i) : g i = p i + q*err i := by
    dsimp [g,err]
    rw [hk]
    ring
  obtain ⟨x,hx⟩ := ec 0
  obtain ⟨y,hy⟩ := ed 0
  obtain ⟨z,hz⟩ := ec 1
  obtain ⟨w,hw⟩ := ed 1
  change c 0 = 1 + q*x at hx
  change d 0 = 0 + q*y at hy
  change c 1 = 0 + q*z at hz
  change d 1 = 1 + q*w at hw
  obtain ⟨l,el⟩ := four
  have zero : 2 ∣ err 0 := by
    refine ⟨-2*l*(x*k 0+y*k 1),?_⟩
    dsimp [err]
    rw [hx,hy,el]
    ring
  have one : 2 ∣ err 1 := by
    refine ⟨-2*l*(z*k 0+w*k 1),?_⟩
    dsimp [err]
    rw [hz,hw,el]
    ring
  have all (i) : 2 ∣ err i := by
    by_contra bad
    exact no (test big ⟨l,el⟩ hc hd hg ec ed sp err eg zero one ⟨i,bad⟩)
  refine ⟨g,hg,fun i => ?_⟩
  obtain ⟨m,hm⟩ := all i
  refine ⟨m,?_⟩
  rw [eg,hm]
  ring

theorem every (p : Lift a b P 20) (q : Lift a b Q 20) (no : ¬Won a b) (n : ℕ) :
    Lift a b P (2^n*20) ∧ Lift a b Q (2^n*20) := by
  induction n with
  | zero => simpa using And.intro p q
  | succ n ih =>
    have big : (20 : ℤ) ≤ 2^n*20 := by
      have h : (0 : ℤ) < 2^n := by positivity
      omega
    have four : (4 : ℤ) ∣ 2^n*20 := dvd_mul_of_dvd_right (by decide) _
    obtain ⟨⟨c,hc,ec⟩,⟨d,hd,ed⟩⟩ := ih
    rw [pow_succ',mul_assoc]
    exact ⟨improve big four hc hd hc ec ed (fun i => (small i).1) ec no,
      improve big four hc hd hd ec ed (fun i => (small i).2) ed no⟩

end RunnerHex
end


-- ForceHex.lean
section
namespace RunnerHex

variable {a b c : Col}

def det (a b : Col) (i j : Fin 6) := a i*b j-a j*b i

lemma independent (p : Lift a b P 20) (q : Lift a b Q 20) : det a b 0 1 ≠ 0 := by
  obtain ⟨c,⟨x,y,h⟩,ec⟩ := p
  obtain ⟨d,⟨u,v,k⟩,ed⟩ := q
  have e : det c d 0 1 = det a b 0 1*(x*v-y*u) := by
    unfold det
    rw [h,h,k,k]
    ring
  obtain ⟨j,hj⟩ := ec 0
  obtain ⟨l,hl⟩ := ec 1
  obtain ⟨r,hr⟩ := ed 0
  obtain ⟨s,hs⟩ := ed 1
  change c 0 = 1 + 20*j at hj
  change c 1 = 0 + 20*l at hl
  change d 0 = 0 + 20*r at hr
  change d 1 = 1 + 20*s at hs
  intro z
  rw [z,zero_mul] at e
  have odd : det c d 0 1 = 1+20*(j+s+20*j*s-20*l*r) := by
    unfold det
    rw [hj,hl,hr,hs]
    ring
  omega

lemma plane (h : ∀ n : ℕ, Lift a b c (2^n*20)) :
    det a b 1 2*c 0 + det a b 2 0*c 1 + det a b 0 1*c 2 = 0 := by
  let z := det a b 1 2*c 0 + det a b 2 0*c 1 + det a b 0 1*c 2
  change z = 0
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt |z| (show (1 : ℤ) < 2 by decide)
  obtain ⟨d,⟨u,v,f⟩,hd⟩ := h n
  have e : det a b 1 2*d 0 + det a b 2 0*d 1 + det a b 0 1*d 2 = 0 := by
    unfold det
    rw [f,f,f]
    ring
  obtain ⟨r,hr⟩ := hd 0
  obtain ⟨s,hs⟩ := hd 1
  obtain ⟨t,ht⟩ := hd 2
  have hdiv : (2 : ℤ)^n*20 ∣ z := by
    refine ⟨-(det a b 1 2*r + det a b 2 0*s + det a b 0 1*t),?_⟩
    rw [hr,hs,ht] at e
    unfold z
    linear_combination e
  by_contra ne
  have dv : (2 : ℤ)^n*20 ∣ |z| := by
    rcases le_total 0 z with l|l
    · rwa [abs_of_nonneg l]
    rwa [abs_of_nonpos l,dvd_neg]
  have := Int.le_of_dvd (abs_pos.mpr ne) dv
  have := abs_nonneg z
  omega

theorem rigid (p : Lift a b P 20) (q : Lift a b Q 20) (no : ¬Won a b) :
    a 2 = a 0 + a 1 ∧ b 2 = b 0 + b 1 := by
  have hp := plane (fun n => (every p q no n).1)
  have hq := plane (fun n => (every p q no n).2)
  change det a b 1 2*1 + det a b 2 0*0 + det a b 0 1*1 = 0 at hp
  change det a b 1 2*0 + det a b 2 0*1 + det a b 0 1*1 = 0 at hq
  have nz := independent p q
  unfold det at hp hq nz
  constructor
  · apply mul_left_cancel₀ nz
    linear_combination -a 0 * hp - a 1 * hq
  apply mul_left_cancel₀ nz
  linear_combination -b 0 * hp - b 1 * hq

end RunnerHex
end


-- TenHex.lean
section
namespace RunnerHex
open RunnerGrid OMA.S_barely_lonely_runners_sum_triple

variable {a b c d f p : Col}

def Fine (x : ℤ) := 4 ≤ x%20 ∧ x%20 ≤ 16
instance (x : ℤ) : Decidable (Fine x) := by unfold Fine; infer_instance

lemma fine {x : ℤ} (good : Fine x) : 1/5 ≤ nearestIntDist ((x : ℝ)/20) := by
  let z := round ((x : ℝ)/20)
  have h : 4 ≤ |x-20*z| := by
    unfold Fine at good
    rcases le_or_gt z (x/20) with l|l
    · exact le_trans (by omega) (le_abs_self _)
    exact le_trans (by omega) (neg_le_abs _)
  have e : (4 : ℝ) ≤ |(x : ℝ)-20*z| := by exact_mod_cast h
  change 1/5 ≤ |(x : ℝ)/20-z|
  rw [show (x : ℝ)/20-z = (x-20*(z : ℝ))/20 by ring,abs_div]
  norm_num
  linarith

set_option maxHeartbeats 3000000 in
lemma tenCheck : ∀ m : Bool, ∀ a b c d : Fin 2,
    a.val ≠ 0 ∨ b.val ≠ 0 ∨ c.val ≠ 0 ∨ d.val ≠ 0 →
    ∃ u v : Fin 10, ∀ i, Fine ((if m then P else Q) i+
      2*(P i*u.val+Q i*v.val)+10*(![0,0,(a.val : ℤ),b.val,c.val,d.val] i)) := by
  decide +kernel

lemma testTen (hc : Gen a b c) (hd : Gen a b d) (hf : Gen a b f)
    (ec : ∀ i, ∃ k : ℤ, c i = P i+10*k) (ed : ∀ i, ∃ k : ℤ, d i = Q i+10*k)
    (sp : p = P ∨ p = Q) (err : Col) (ef : ∀ i, f i = p i+10*err i)
    (z : 2 ∣ err 0) (o : 2 ∣ err 1) (odd : ∃ i, ¬2 ∣ err i) : Won a b := by
  let h : Fin 6 → Fin 2 := fun i => ⟨(err i%2).toNat,by omega⟩
  have cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have ne : (h 2).val ≠ 0 ∨ (h 3).val ≠ 0 ∨ (h 4).val ≠ 0 ∨ (h 5).val ≠ 0 := by
    obtain ⟨i,hi⟩ := odd
    dsimp only [h]
    rcases cases i with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨m,hm⟩ : ∃ m : Bool, (if m then P else Q) = p := by
    rcases sp with rfl|rfl
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  obtain ⟨u,v,t⟩ := tenCheck m _ _ _ _ ne
  rw [hm] at t
  let H : Col := ![0,0,((h 2).val : ℤ),(h 3).val,(h 4).val,(h 5).val]
  have eq (i) : err i = H i+2*(err i/2) := by
    rcases cases i with rfl|rfl|rfl|rfl|rfl|rfl
    · change err 0 = 0+2*(err 0/2)
      omega
    · change err 1 = 0+2*(err 1/2)
      omega
    · change err 2 = ((err 2%2).toNat : ℤ)+2*(err 2/2)
      omega
    · change err 3 = ((err 3%2).toNat : ℤ)+2*(err 3/2)
      omega
    · change err 4 = ((err 4%2).toNat : ℤ)+2*(err 4/2)
      omega
    · change err 5 = ((err 5%2).toNat : ℤ)+2*(err 5/2)
      omega
  apply hf.win hc hd (1/20) ((u.val : ℝ)/10) ((v.val : ℝ)/10)
  intro i
  obtain ⟨j,hj⟩ := ec i
  obtain ⟨k,hk⟩ := ed i
  have good : Fine (p i+2*(P i*u.val+Q i*v.val)+10*H i) := t i
  apply signedTransfer (fine good) (err i/2+j*u.val+k*v.val)
  left
  rw [ef,hj,hk]
  conv_lhs => rw [eq i]
  push_cast
  ring

theorem improveTen
    (hc : Gen a b c) (hd : Gen a b d) (hf : Gen a b f)
    (ec : ∀ i, ∃ k : ℤ, c i = P i+10*k) (ed : ∀ i, ∃ k : ℤ, d i = Q i+10*k)
    (sp : p = P ∨ p = Q) (ef : ∀ i, ∃ k : ℤ, f i = p i+10*k)
    (no : ¬Won a b) : Lift a b p (2*10) := by
  choose k hk using ef
  let err : Col := fun i => k i-c i*k 0-d i*k 1
  let g : Col := fun i => f i+c i*(-(10*k 0))+d i*(-(10*k 1))
  have hg : Gen a b g := hf.add hc hd _ _
  have eg (i) : g i = p i + 10*err i := by
    dsimp [g,err]
    rw [hk]
    ring
  obtain ⟨x,hx⟩ := ec 0
  obtain ⟨y,hy⟩ := ed 0
  obtain ⟨z,hz⟩ := ec 1
  obtain ⟨w,hw⟩ := ed 1
  change c 0 = 1 + 10*x at hx
  change d 0 = 0 + 10*y at hy
  change c 1 = 0 + 10*z at hz
  change d 1 = 1 + 10*w at hw
  have zero : 2 ∣ err 0 := by
    refine ⟨-5*(x*k 0+y*k 1),?_⟩
    dsimp [err]
    rw [hx,hy]
    ring
  have one : 2 ∣ err 1 := by
    refine ⟨-5*(z*k 0+w*k 1),?_⟩
    dsimp [err]
    rw [hz,hw]
    ring
  have all (i) : 2 ∣ err i := by
    by_contra bad
    exact no (testTen hc hd hg ec ed sp err eg zero one ⟨i,bad⟩)
  refine ⟨g,hg,fun i => ?_⟩
  obtain ⟨m,hm⟩ := all i
  refine ⟨m,?_⟩
  rw [eg,hm]
  ring


theorem rigidTen (x : Lift a b P 10) (y : Lift a b Q 10) (no : ¬Won a b) :
    a 2 = a 0 + a 1 ∧ b 2 = b 0 + b 1 := by
  obtain ⟨c,hc,ec⟩ := x
  obtain ⟨d,hd,ed⟩ := y
  exact rigid (improveTen hc hd hc ec ed (Or.inl rfl) ec no)
    (improveTen hc hd hd ec ed (Or.inr rfl) ed no) no

end RunnerHex
end


-- TableHex.lean
section
/-! Normalized six-direction test modulo ten. The first two rows are
(0,1), (1,0). The remaining four rows have slopes 1 through 4 modulo
five, with first coordinate 1 or 2 up to sign modulo five. -/
namespace RunnerHex

def X (i : Fin 8) : ℕ := 1+i.val%2+5*(i.val/2%2)
def Y (s : ℕ) (i : Fin 8) : ℕ := X i*s+5*(i.val/4)
def A (i j k l : Fin 8) : Col := ![0,1,X i,X j,X k,X l]
def B (i j k l : Fin 8) : Col := ![1,0,Y 1 i,Y 2 j,Y 3 k,Y 4 l]

def perm : Fin 8 → Fin 6 → Fin 6 :=
  ![![0,2,1,3,4,5],
    ![0,1,5,2,3,4],
    ![3,4,2,5,0,1],
    ![0,1,2,5,4,3],
    ![1,2,0,4,3,5],
    ![2,3,1,4,0,5],
    ![0,4,3,5,1,2],
    ![1,3,4,5,0,2]]

def sign : Fin 8 → Col :=
  ![![1,-1,-1,1,1,1],
    ![1,-1,-1,1,1,1],
    ![1,-1,1,-1,1,-1],
    ![1,1,1,-1,-1,-1],
    ![1,-1,-1,1,-1,-1],
    ![1,-1,1,-1,1,-1],
    ![1,-1,-1,1,1,1],
    ![1,1,-1,-1,1,1]]

def coeff : Fin 8 → Fin 4 → ℤ :=
  ![![9,1,9,0],
    ![0,1,9,0],
    ![9,2,2,9],
    ![0,1,1,0],
    ![1,9,0,9],
    ![1,2,1,9],
    ![2,1,9,0],
    ![1,2,0,9]]

def act (e : Fin 8) (c : Col) : Col := fun h => sign e h * c (perm e h)

lemma permutes : ∀ e i j, perm e i = perm e j → i = j := by decide +kernel
lemma signs : ∀ e i, sign e i = 1 ∨ sign e i = -1 := by decide +kernel

def Test (a b : Col) (e : Fin 8) :=
  ∀ h, (act e a h*coeff e 0+act e b h*coeff e 1 - P h)%10 = 0 ∧
    (act e a h*coeff e 2+act e b h*coeff e 3 - Q h)%10 = 0

instance (a b : Col) (e : Fin 8) : Decidable (Test a b e) := by unfold Test; infer_instance

def ok (i : Fin 8) (s x y : ℕ) : Bool := (X i*x + Y s i*y + 8)%10 ≤ 6

def tryAt (i j k l : Fin 8) (x y : ℕ) : Bool :=
  ok i 1 x y && ok j 2 x y && ok k 3 x y && ok l 4 x y

set_option maxHeartbeats 8000000 in
theorem checkRows : ∀ i j k l : Fin 8,
    (∃ x y : Fin 7, tryAt i j k l (x.val+2) (y.val+2) = true) ∨
    ∃ e, Test (A i j k l) (B i j k l) e := by
  decide +kernel

end RunnerHex
end


-- UseHex.lean
section
namespace RunnerHex
open RunnerGrid OMA.S_barely_lonely_runners_sum_triple

variable {a b c d p : Col}

lemma Lift.actOn (hc : Lift a b c 10) (e : Fin 8) :
    Lift (act e a) (act e b) (act e c) 10 := by
  obtain ⟨f,⟨x,y,h⟩,k⟩ := hc
  refine ⟨act e f,⟨x,y,fun i => ?_⟩,fun i => ?_⟩
  · unfold act
    rw [h]
    ring
  obtain ⟨l,r⟩ := k (perm e i)
  refine ⟨sign e i*l,?_⟩
  unfold act
  rw [r]
  ring

lemma Lift.mix (hc : Lift a b c 10) (hd : Lift a b d 10) (x y : ℤ)
    (test : ∀ i, (c i*x+d i*y-p i)%10 = 0) : Lift a b p 10 := by
  obtain ⟨f,⟨u,v,h⟩,k⟩ := hc
  obtain ⟨g,⟨r,s,l⟩,m⟩ := hd
  refine ⟨fun i => f i*x+g i*y,⟨u*x+r*y,v*x+s*y,fun i => ?_⟩,fun i => ?_⟩
  · dsimp only
    rw [h,l]
    ring
  obtain ⟨j,hj⟩ := k i
  obtain ⟨w,hw⟩ := m i
  obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero (test i)
  refine ⟨j*x+w*y+z,?_⟩
  dsimp only
  rw [hj,hw]
  linear_combination hz

lemma Lift.won (hc : Lift a b c 10) (x y : ℤ) (hd : Lift a b d 10)
    (good : ∀ i, Fine (2*(c i*x+d i*y))) : Won a b := by
  obtain ⟨f,⟨u,v,h⟩,k⟩ := hc
  obtain ⟨g,⟨r,s,l⟩,m⟩ := hd
  refine ⟨((u : ℝ)*x+r*y)/10,((v : ℝ)*x+s*y)/10,fun i => ?_⟩
  obtain ⟨j,hj⟩ := k i
  obtain ⟨w,hw⟩ := m i
  rw [h] at hj
  rw [l] at hw
  have q : (a i : ℝ)*u+b i*v = c i+10*(j : ℝ) := by exact_mod_cast hj
  have t : (a i : ℝ)*r+b i*s = d i+10*(w : ℝ) := by exact_mod_cast hw
  apply signedTransfer (fine (good i)) (j*x+w*y)
  left
  push_cast
  linear_combination (x : ℝ)/10*q + (y : ℝ)/10*t

lemma undo {e : Fin 8} (h : Won (act e a) (act e b)) : Won a b := by
  obtain ⟨x,y,g⟩ := h
  refine ⟨x,y,fun i => ?_⟩
  have bij := (Finite.injective_iff_surjective (f := perm e)).mp
    (fun i j => permutes e i j)
  obtain ⟨j,rfl⟩ := bij i
  apply signedTransfer (g j) 0
  unfold act
  rcases signs e j with r|r
  · left; simp [r]
  right; rw [r]; push_cast; ring

def Clean (a b : Col) := ∀ e, ¬(act e a 2 = act e a 0 + act e a 1 ∧
    act e b 2 = act e b 0 + act e b 1)

lemma goodRow {i : Fin 8} {s x y : ℕ} (h : ok i s x y = true) :
    Fine (2*((X i : ℤ)*x+(Y s i : ℤ)*y)) := by
  simp only [ok,decide_eq_true_eq] at h
  unfold Fine
  rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add]
  omega

theorem normalized (i j k l : Fin 8) (hc : Lift a b (A i j k l) 10)
    (hd : Lift a b (B i j k l) 10) (clean : Clean a b) : Won a b := by
  rcases checkRows i j k l with ⟨x,y,h⟩|⟨e,t⟩
  · simp only [tryAt,Bool.and_eq_true] at h
    apply hc.won (↑(x.val+2 : ℕ)) (↑(y.val+2 : ℕ)) hd
    intro z
    have h0 : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
    rcases h0 with rfl|rfl|rfl|rfl|rfl|rfl
    · change Fine (2*(0*_+1*((y.val+2 : ℕ) : ℤ)))
      unfold Fine; omega
    · change Fine (2*(1*((x.val+2 : ℕ) : ℤ)+0*_))
      unfold Fine; omega
    · exact goodRow h.1.1.1
    · exact goodRow h.1.1.2
    · exact goodRow h.1.2
    exact goodRow h.2
  by_contra no
  have u := hc.actOn e
  have v := hd.actOn e
  exact clean e (rigidTen (u.mix v _ _ (fun i => (t i).1))
    (u.mix v _ _ (fun i => (t i).2)) (fun h => no (undo h)))

end RunnerHex
end


-- Directions.lean
section
namespace RunnerHex
open Finset RunnerPlane RunnerDouble RunnerQuarter RunnerGrid
open OMA.S_barely_lonely_runners_sum_triple

def Aim (V : Finset ℕ) (f : ℕ → Vec) :=
  ∃ s t, ∀ v ∈ V, 1/5 ≤ nearestIntDist (L (f v) s t)
structure Six (V : Finset ℕ) (f : ℕ → Vec) : Prop where
  card : V.card = 6
  pos : ∀ v ∈ V, 0 < v
  free : Free V
  orig : On V f

def dirs : Fin 6 → Vec := ![(0,1),(1,0),(1,1),(1,2),(1,3),(1,4)]
lemma distinct : ∀ i j, i ≠ j → ¬5 ∣ D (dirs i) (dirs j) := by decide +kernel

variable {V : Finset ℕ} {f g : ℕ → Vec}

lemma pull (h : Included V f g) (a : Aim V f) : Aim V g := by
  obtain ⟨x,y,p⟩ := a
  obtain ⟨s,t,k⟩ := h x y
  exact ⟨s,t,fun v hv => by rw [k v hv]; exact p v hv⟩

lemma missing (no : ¬Aim V f) (a : Vec) : ∃ v ∈ V, 5 ∣ D (f v) a := by
  by_contra! h
  apply no
  refine ⟨a.2/5,-(a.1 : ℝ)/5,fun v hv => ?_⟩
  have p := h v hv
  have q : Fine (4*D (f v) a) := by unfold Fine; omega
  convert fine q using 2
  unfold L D
  push_cast
  ring

structure Order (V : Finset ℕ) (f : ℕ → Vec) (r : Fin 6 → ℕ) : Prop where
  mem : ∀ i, r i ∈ V
  inj : Function.Injective r
  sur : ∀ v ∈ V, ∃ i, r i = v
  dir : ∀ i, 5 ∣ D (f (r i)) (dirs i)

lemma ordered (card : V.card = 6) (live : ∀ v ∈ V, ¬Dim (f v)) (no : ¬Aim V f) :
    ∃ r, Order V f r := by
  choose r mem dir using fun i => missing no (dirs i)
  have inj : Function.Injective r := by
    intro i j eq
    by_contra ne
    have b : Basis (dirs i) (dirs j) := distinct i j ne
    rcases b.spans (live (r i) (mem i)) with l|l
    · exact l (dir i)
    rw [eq] at l
    exact l (dir j)
  refine ⟨r,mem,inj,?_,dir⟩
  have h : univ.image r = V := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => mem i)
    rw [card_image_of_injective _ inj,card]
    simp
  intro v hv
  rw [← h] at hv
  obtain ⟨i,_,hi⟩ := mem_image.mp hv
  exact ⟨i,hi⟩

lemma separate (card : V.card = 6) (live : ∀ v ∈ V, ¬Dim (f v)) (no : ¬Aim V f)
    {v w} (mv : v ∈ V) (mw : w ∈ V) (ne : v ≠ w) : Basis (f v) (f w) := by
  obtain ⟨r,o⟩ := ordered card live no
  obtain ⟨i,rfl⟩ := o.sur _ mv
  obtain ⟨j,rfl⟩ := o.sur _ mw
  have pair : Basis (dirs i) (dirs j) := distinct i j (fun e => ne (congrArg r e))
  have cross := (pair.spans (live _ mv)).resolve_left (fun h => h (o.dir i))
  exact ((cross.spans (live _ mw)).resolve_right (fun h => h (o.dir j))).flip

lemma unit10 {x : ℤ} (odd : |x|%2 = 1) (nz : ¬5 ∣ x) :
    ∃ m : ℤ, (m*x)%10 = 1 := by
  have h2 : x%2 = 1 := by rcases le_total 0 x with g|g <;> simp [abs_of_nonneg,abs_of_nonpos,g] at odd <;> omega
  have h5 : x%5 ≠ 0 := fun h => nz (Int.dvd_of_emod_eq_zero h)
  have h : x%10 = 1 ∨ x%10 = 3 ∨ x%10 = 7 ∨ x%10 = 9 := by omega
  rcases h with h|h|h|h
  · exact ⟨1,by omega⟩
  · exact ⟨7,by omega⟩
  · exact ⟨3,by omega⟩
  exact ⟨9,by omega⟩

def chart (p q : Vec) (m : ℤ) (v : Vec) : Vec := (m*D p v,m*D v q)

lemma chartLive {p q v : Vec} {m : ℤ} (pair : Basis p q) (hm : (m*D p q)%10 = 1)
    (hv : ¬ Dim v) : ¬ Dim (chart p q m v) := by
  have u : ¬ 5 ∣ m := by
    intro h
    have := dvd_mul_of_dvd_left h (D p q)
    omega
  intro z
  rcases pair.spans hv with l|l
  · exact l.flip (cancel5 u z.1)
  exact l (cancel5 u z.2)

lemma changeBasis (p q : Vec) (m : ℤ) (hm : (m*D p q)%10 = 1) :
    Included V f (chart p q m ∘ f) ∧ Included V (chart p q m ∘ f) f := by
  have nz : (m : ℝ)*D p q ≠ 0 := by exact_mod_cast (show m*D p q ≠ 0 by omega)
  constructor
  · intro x y
    refine ⟨L q x y / (m*D p q : ℝ),L p x y / (m*D p q : ℝ),fun v _ => ?_⟩
    simp only [Function.comp_apply,L,chart,Int.cast_mul]
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff nz]
    unfold D
    push_cast
    ring
  intro x y
  refine ⟨m*(-p.2*x+q.2*y),m*(p.1*x-q.1*y),fun v _ => ?_⟩
  simp only [Function.comp_apply,L,chart,D]
  push_cast
  ring

end RunnerHex
end


-- Codes.lean
section
namespace RunnerHex
open RunnerPlane RunnerDouble

def pm (b : Bool) : ℤ := if b then 1 else -1
lemma coding : ∀ (s : Fin 5) (x y : Fin 10), ¬5 ∣ (x.val : ℤ) →
    5 ∣ (x.val : ℤ)*s.val-y.val →
    ∃ (b : Bool) (i : Fin 8),
      (pm b*x.val-X i)%10 = 0 ∧ (pm b*y.val-Y s.val i)%10 = 0 := by
  decide +kernel

def Row (v : Vec) (z x y : ℤ) :=
  (z = 1 ∨ z = -1) ∧ (z*v.1-x)%10 = 0 ∧ (z*v.2-y)%10 = 0

lemma code (v : Vec) (s : Fin 5) (live : ¬Dim v)
    (dir : 5 ∣ D v (1,s.val)) : ∃ (z : ℤ) (i : Fin 8), Row v z (X i) (Y s.val i) := by
  simp only [D,mul_one] at dir
  have nx : ¬5 ∣ v.1 := by
    intro d
    have := dvd_mul_of_dvd_left d (s.val : ℤ)
    exact live ⟨d,by omega⟩
  let x : Fin 10 := ⟨(v.1%10).toNat,by omega⟩
  let y : Fin 10 := ⟨(v.2%10).toNat,by omega⟩
  have ex : (x.val : ℤ) = v.1%10 := Int.toNat_of_nonneg (by omega)
  have ey : (y.val : ℤ) = v.2%10 := Int.toNat_of_nonneg (by omega)
  have d : 5 ∣ (x.val : ℤ)*s.val-y.val := by
    have a : 5 ∣ (x.val : ℤ)-v.1 := by omega
    have := dvd_mul_of_dvd_left a (s.val : ℤ)
    rw [sub_mul] at this
    omega
  obtain ⟨b,i,p,q⟩ := coding s x y (by omega) d
  refine ⟨pm b,i,?_⟩
  cases b <;> norm_num [Row,pm] at p q ⊢ <;> constructor <;> omega

variable {V : Finset ℕ} {g : ℕ → Vec}

lemma matchRows (card : V.card = 6) (live : ∀ v ∈ V, ¬Dim (g v))
    (no : ¬ Aim V g) {p q : ℕ} (mp : p ∈ V) (mq : q ∈ V)
    {u : ℤ} (hu : u%10 = 1) (gp : g p = (0,u)) (gq : g q = (u,0)) :
    ∃ (r : Fin 6 → ℕ) (z : Col) (i j k l : Fin 8), Order V g r ∧
      ∀ h, Row (g (r h)) (z h) (A i j k l h) (B i j k l h) := by
  obtain ⟨r,o⟩ := ordered card live no
  have hp : r 0 = p := by
    by_contra ne
    have b := separate card live no (o.mem 0) mp ne
    have h : 5 ∣ (g (r 0)).1 := by
      simpa [D,dirs] using o.dir 0
    apply b
    simpa [gp,D] using dvd_mul_of_dvd_left h u
  have hq : r 1 = q := by
    by_contra ne
    have b := separate card live no (o.mem 1) mq ne
    have h : 5 ∣ (g (r 1)).2 := by
      simpa [D,dirs] using o.dir 1
    apply b
    simpa [gq,D] using dvd_mul_of_dvd_left h u
  obtain ⟨a,i,hi⟩ := code _ 1 (live _ (o.mem 2)) (o.dir 2)
  obtain ⟨b,j,hj⟩ := code _ 2 (live _ (o.mem 3)) (o.dir 3)
  obtain ⟨c,k,hk⟩ := code _ 3 (live _ (o.mem 4)) (o.dir 4)
  obtain ⟨d,l,hl⟩ := code _ 4 (live _ (o.mem 5)) (o.dir 5)
  refine ⟨r,![1,1,a,b,c,d],i,j,k,l,o,fun h => ?_⟩
  have h0 : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
  rcases h0 with rfl|rfl|rfl|rfl|rfl|rfl
  · change Row (g (r 0)) 1 0 1
    simp [hp,gp,Row]
    omega
  · change Row (g (r 1)) 1 1 0
    simp [hq,gq,Row]
    omega
  · exact hi
  · exact hj
  · exact hk
  exact hl

end RunnerHex
end


-- Bright.lean
section
namespace RunnerHex
open RunnerPlane RunnerDouble RunnerQuarter RunnerGrid
open OMA.S_barely_lonely_runners_sum_triple

variable {V : Finset ℕ} {g : ℕ → Vec} {r : Fin 6 → ℕ}

lemma forbidden (data : Six V g) {a b c : ℕ} (ma : a ∈ V) (mb : b ∈ V) (mc : c ∈ V)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {x y z : ℤ}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    z*(c : ℤ) ≠ x*(a : ℤ) + y*(b : ℤ) := by
  obtain ⟨i,j,k⟩ := RunnerFour.noRelation data.free ma mb mc ab ac bc
  have := data.pos a ma
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    simp only [one_mul,neg_mul] <;> omega

def C (g : ℕ → Vec) (r : Fin 6 → ℕ) (z : Col) (p : Vec → ℤ) : Col :=
  fun i => z i * p (g (r i))

lemma cleanRows (data : Six V g) (o : Order V g r) {z : Col} (hz : ∀ h, z h = 1 ∨ z h = -1) :
    Clean (C g r z Prod.fst) (C g r z Prod.snd) := by
  rintro e ⟨h,k⟩
  let v := fun i => r (perm e i)
  let w := fun i => sign e i * z (perm e i)
  have mem (i) : v i ∈ V := o.mem _
  have inj : Function.Injective v := fun i j eq => permutes e i j (o.inj eq)
  have unit (i) : w i = 1 ∨ w i = -1 := by
    unfold w
    rcases signs e i with t|t <;> rcases hz (perm e i) with u|u <;> norm_num [t,u]
  apply forbidden data (mem 0) (mem 1) (mem 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (unit 0) (unit 1) (unit 2)
  obtain ⟨s,t,orig⟩ := data.orig
  have lin (i) : (w i : ℝ)*v i =
      (act e (C g r z Prod.fst) i : ℝ)*s + (act e (C g r z Prod.snd) i : ℝ)*t := by
    rw [← orig _ (mem i)]
    unfold L w v act C
    push_cast
    ring
  have real : (w 2 : ℝ)*v 2 = (w 0 : ℝ)*v 0 + (w 1 : ℝ)*v 1 := by
    rw [lin,lin,lin,h,k]
    push_cast
    ring
  exact_mod_cast real

lemma transfer (data : Six V g) (o : Order V g r) {z : Col} {i j k l : Fin 8}
    (rep : ∀ h, Row (g (r h)) (z h) (A i j k l h) (B i j k l h)) : Aim V g := by
  have u (h) := (rep h).1
  have a : Lift (C g r z Prod.fst) (C g r z Prod.snd) (A i j k l) 10 := by
    refine ⟨C g r z Prod.fst,⟨1,0,fun h => by simp⟩,fun h => ?_⟩
    obtain ⟨p,hp⟩ := Int.dvd_of_emod_eq_zero (rep h).2.1
    exact ⟨p,by unfold C; omega⟩
  have b : Lift (C g r z Prod.fst) (C g r z Prod.snd) (B i j k l) 10 := by
    refine ⟨C g r z Prod.snd,⟨0,1,fun h => by simp⟩,fun h => ?_⟩
    obtain ⟨p,hp⟩ := Int.dvd_of_emod_eq_zero (rep h).2.2
    exact ⟨p,by unfold C; omega⟩
  obtain ⟨s,t,p⟩ := normalized i j k l a b (cleanRows data o u)
  refine ⟨s,t,fun v mv => ?_⟩
  obtain ⟨h,rfl⟩ := o.sur v mv
  apply signedTransfer (p h) 0
  rcases u h with e|e
  · left; simp [L,C,e]
  right; unfold L C; rw [e]; push_cast; ring

theorem bright (data : Six V g) (full : Full V g) (live : ∀ v ∈ V, ¬Dim (g v)) :
    Aim V g := by
  by_contra no
  obtain ⟨p,mp,q,mq,odd⟩ := full
  have pair := separate data.card live no mp mq odd.different
  obtain ⟨m,hm⟩ := unit10 odd pair
  let f := chart (g p) (g q) m ∘ g
  obtain ⟨forw,back⟩ := changeBasis (V := V) (f := g) (g p) (g q) m hm
  have sub : Six V f := ⟨data.card,data.pos,data.free,forw.on data.orig⟩
  have actv (v) (hv : v ∈ V) : ¬Dim (f v) := chartLive pair hm (live v hv)
  have fail : ¬Aim V f := fun h => no (pull back h)
  obtain ⟨r,z,i,j,k,l,o,rep⟩ := matchRows data.card actv fail mp mq hm
    (by simp [f,chart,D,mul_comm]) (by simp [f,chart,D,mul_comm])
  exact fail (transfer sub o rep)

end RunnerHex
end


-- SumFive.lean
section
/-! A finite-field sum test for the fifth shifts. Every product with
at most eight affine factors has the same sum over the plane as its
highest degree part. The test uses all twenty-five shifts. -/
namespace RunnerHex
open Finset

instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev F := ZMod 5
abbrev FieldFn := F → F → F
def tot (f : FieldFn) : F := ∑ y : F, ∑ x : F, f x y

lemma addTot (f g : FieldFn) :
    tot (fun x y => f x y + g x y) = tot f + tot g := by
  simp only [tot,sum_add_distrib]

lemma scaleTot (a : F) (f : FieldFn) :
    tot (fun x y => a * f x y) = a * tot f := by
  simp only [tot,mul_sum]

lemma five : (univ : Finset F) = {0,1,2,3,4} := by decide +kernel

lemma sumFive (f : F → F) : ∑ x, f x = f 0+(f 1+(f 2+(f 3+f 4))) := by
  rw [five,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton]

lemma lowPower (n : ℕ) (h : n < 4) : ∑ x : F, x^n = 0 := by
  rw [sumFive]
  interval_cases n <;> decide +kernel

lemma low (p q : ℕ) (h : p+q < 8) : tot (fun x y => x^p*y^q) = 0 := by
  unfold tot
  simp only [← sum_mul,← mul_sum]
  rcases (show p < 4 ∨ q < 4 by omega) with l|l
  · rw [lowPower p l,zero_mul]
  rw [lowPower q l,mul_zero]

def line (i : Fin 6) (x y : F) : F := ((dirs i).1 : F)*x + ((dirs i).2 : F)*y

abbrev Factors := List (Fin 6 × F)
def prodAt : Factors → FieldFn
  | [], _, _ => 1
  | (i,c)::l, x, y => (line i x y+c)*prodAt l x y

def weight (p q : ℕ) (l : Factors) := tot (fun x y => x^p*y^q*prodAt l x y)

lemma weight_cons (p q : ℕ) (i : Fin 6) (c : F) (l : Factors) :
    weight p q ((i,c)::l) = (dirs i).1 * weight (p+1) q l +
      (dirs i).2 * weight p (q+1) l + c * weight p q l := by
  unfold weight
  rw [← scaleTot,← scaleTot,← scaleTot,← addTot,← addTot]
  congr 1
  funext x y
  rw [prodAt,line]
  ring

lemma vanish (l : Factors) (p q : ℕ) (h : p+q+l.length < 8) : weight p q l = 0 := by
  induction l generalizing p q with
  | nil => simpa [weight,prodAt] using low p q (by simpa using h)
  | cons head l ih =>
    obtain ⟨i,c⟩ := head
    rw [List.length_cons] at h
    rw [weight_cons,ih (p+1) q (by omega),ih p (q+1) (by omega),ih p q (by omega)]
    simp

def top (l : Factors) : Factors := l.map (fun a => (a.1,0))

lemma highest (l : Factors) (p q : ℕ) (h : p+q+l.length ≤ 8) :
    weight p q l = weight p q (top l) := by
  induction l generalizing p q with
  | nil => rfl
  | cons head l ih =>
    obtain ⟨i,c⟩ := head
    rw [List.length_cons] at h
    change weight p q ((i,c)::l) = weight p q ((i,0)::top l)
    rw [weight_cons,weight_cons,ih (p+1) q (by omega),ih p (q+1) (by omega),
      vanish l p q (by omega),zero_mul,mul_zero]

def evalSix (f : FieldFn) := f 1 0 + (f 0 1 + (f 1 1 + (f 2 1 + (f 3 1 + f 4 1))))

lemma homogeneous (f : FieldFn) (scale : ∀ t : F, t ≠ 0 → ∀ x y, f (t*x) (t*y) = f x y)
    (z : f 0 0 = 0) : tot f = -evalSix f := by
  have flat (y : F) (hy : y ≠ 0) : ∑ x, f x y = ∑ x, f x 1 := by
    apply Fintype.sum_equiv (Equiv.mulLeft₀ y hy).symm
    intro x
    have eq : y * (Equiv.mulLeft₀ y hy).symm x = x := (Equiv.mulLeft₀ y hy).apply_symm_apply x
    simpa only [eq,mul_one] using scale y hy ((Equiv.mulLeft₀ y hy).symm x) 1
  have axis (x : F) (hx : x ≠ 0) : f x 0 = f 1 0 := by simpa using scale x hx 1 0
  unfold tot
  rw [sumFive,flat 2 (by decide),flat 3 (by decide),flat 4 (by decide)]
  rw [sumFive,sumFive,z,axis 2 (by decide),axis 3 (by decide),axis 4 (by decide)]
  unfold evalSix
  have u : (4 : F) = -1 := by decide
  linear_combination (f 1 0 + (f 0 1 + (f 1 1 + (f 2 1 + (f 3 1 + f 4 1)))))*u

end RunnerHex
end


-- FieldTest.lean
section
namespace RunnerHex

def score (a b c d e : Fin 6) := evalSix (fun x y =>
  line a x y * line b x y * (line c x y * line d x y * line e x y)^2)

def Bridge (a b c d e : Fin 6) := score a c b d e ≠ 0 ∧ score b c a d e ≠ 0
instance (a b c d e : Fin 6) : Decidable (Bridge a b c d e) := by unfold Bridge; infer_instance

def Triple (a b c : Fin 6) := a = b ∧ a = c
instance (a b c : Fin 6) : Decidable (Triple a b c) := by unfold Triple; infer_instance

def Heavy (a b c d e : Fin 6) :=
  Triple a b c ∨ Triple a b d ∨ Triple a b e ∨ Triple a c d ∨ Triple a c e ∨
  Triple a d e ∨ Triple b c d ∨ Triple b c e ∨ Triple b d e ∨ Triple c d e
instance (a b c d e : Fin 6) : Decidable (Heavy a b c d e) := by unfold Heavy; infer_instance

set_option maxHeartbeats 10000000 in
lemma pairTest : ∀ a b c d e : Fin 6, ¬ Heavy a b c d e →
    score a b c d e ≠ 0 ∨
    (c ≠ d ∧ Bridge a b c d e ∧ Bridge a b d c e) ∨
    (c ≠ e ∧ Bridge a b c d e ∧ Bridge a b e c d) ∨
    (d ≠ e ∧ Bridge a b d c e ∧ Bridge a b e c d) := by
  decide +kernel

lemma fourTest : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    score a a b c d ≠ 0 := by decide +kernel

end RunnerHex
end


-- AvoidLines.lean
section
namespace RunnerHex
open Finset

lemma stretch (l : Factors) (t x y : F) :
    prodAt (top l) (t*x) (t*y) = t^l.length * prodAt (top l) x y := by
  induction l with
  | nil => simp [prodAt,top]
  | cons a l ih =>
    change prodAt ((a.1,0)::top l) _ _ = _ * prodAt ((a.1,0)::top l) _ _
    rw [prodAt,prodAt,ih,List.length_cons,pow_succ,line,line]
    ring

lemma ready (l : Factors) (h : l.length = 8)
    (good : evalSix (prodAt (top l)) ≠ 0) :
    ∃ x y : F, prodAt l x y ≠ 0 := by
  by_contra! bad
  have z : weight 0 0 l = 0 := by simp [weight,tot,bad]
  rw [highest l 0 0 (by omega)] at z
  simp only [weight,pow_zero,one_mul] at z
  have t8 : ∀ t : F, t ≠ 0 → t^8 = 1 := by decide +kernel
  have scale (t : F) (ht : t ≠ 0) (x y : F) :
      prodAt (top l) (t*x) (t*y) = prodAt (top l) x y := by
    rw [stretch,h,t8 t ht,one_mul]
  have zero : prodAt (top l) 0 0 = 0 := by
    simpa [h] using stretch l 0 0 0
  rw [homogeneous _ scale zero,neg_eq_zero] at z
  exact good z

end RunnerHex
end


-- Tags.lean
section
namespace RunnerHex
open RunnerPlane RunnerDouble RunnerGrid OMA.S_barely_lonely_runners_sum_triple

lemma zero5 (x : ℤ) : (x : F) = 0 ↔ 5 ∣ x := by
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd x 5

def Rep (v : Vec) (i : Fin 6) :=
  ∃ r : F, r ≠ 0 ∧ (v.1 : F) = r*(dirs i).1 ∧ (v.2 : F) = r*(dirs i).2

lemma tagExists (v : Vec) (h : ¬Dim v) : ∃ i, Rep v i := by
  have check : ∀ x y : F, ¬(x = 0 ∧ y = 0) → ∃ (i : Fin 6) (r : F),
      r ≠ 0 ∧ x = r*(dirs i).1 ∧ y = r*(dirs i).2 := by decide +kernel
  exact check v.1 v.2 (by simpa only [zero5,Dim] using h)

noncomputable def tag (v : Vec) : Fin 6 := by
  classical
  exact if h : ¬Dim v then (tagExists v h).choose else 0

lemma tagged {v : Vec} (h : ¬Dim v) : Rep v (tag v) := by
  rw [tag,dif_pos h]
  exact (tagExists v h).choose_spec

lemma eqTag {v w : Vec} (hv : ¬Dim v) (hw : ¬Dim w) :
    tag v = tag w ↔ 5 ∣ D v w := by
  obtain ⟨r,hr,p,q⟩ := tagged hv
  obtain ⟨s,hs,u,v'⟩ := tagged hw
  have eq : (D v w : F) = r*s*(D (dirs (tag v)) (dirs (tag w)) : F) := by
    unfold D
    push_cast
    rw [p,q,u,v']
    ring
  rw [← zero5,eq,mul_eq_zero,zero5]
  constructor
  · intro e
    right
    rw [e]
    simp [D,mul_comm]
  intro h
  by_contra ne
  exact distinct _ _ ne (h.resolve_left (mul_ne_zero hr hs))

def Safe (t : ℝ) := 1/5 ≤ nearestIntDist (t/5)

lemma cellSafe {t : ℝ} {n : ℤ} (lo : (n : ℝ) ≤ t) (hi : t ≤ n+1)
    (a : ¬5 ∣ n) (b : ¬5 ∣ n+1) : Safe t := by
  let k := round (t/5)
  change 1/5 ≤ |t/5 - (k : ℝ)|
  rcases le_or_gt (5*k) n with h|h
  · have l : 5*(k : ℝ)+1 ≤ n := by exact_mod_cast (show 5*k+1 ≤ n by omega)
    exact le_trans (by linarith) (le_abs_self _)
  have l : (n : ℝ)+2 ≤ 5*k := by exact_mod_cast (show n+2 ≤ 5*k by omega)
  exact le_trans (by linarith) (neg_le_abs _)

def dot (v : Vec) (x y : F) : ℤ := v.1*x.val+v.2*y.val

lemma avoid {v : Vec} (live : ¬Dim v) (n : ℤ) :
    ∃ c : F, ∀ x y : F, line (tag v) x y+c ≠ 0 → ¬5 ∣ n+dot v x y := by
  obtain ⟨r,hr,p,q⟩ := tagged live
  refine ⟨(n : F)/r,fun x y h d => ?_⟩
  have z := (zero5 _).mpr d
  simp only [dot,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,p,q] at z
  apply h
  unfold line
  field_simp
  linear_combination z

def shifted (v : Vec) (s t : ℝ) (x y : F) := Safe (L v (s+x.val) (t+y.val))

lemma sumDot (v : Vec) (s t : ℝ) (x y : F) :
    L v (s+x.val) (t+y.val) = L v s t + dot v x y := by
  unfold dot L
  push_cast
  ring

lemma oneFactor {v : Vec} {s t : ℝ} (live : ¬Dim v) (anchor : ∃ n : ℤ, L v s t = n) :
    ∃ c : F, ∀ x y : F, line (tag v) x y+c ≠ 0 → shifted v s t x y := by
  obtain ⟨n,hn⟩ := anchor
  obtain ⟨c,h⟩ := avoid live n
  refine ⟨c,fun x y p => ?_⟩
  unfold shifted
  rw [sumDot,hn,← Int.cast_add]
  exact (Fit.closed _ (fun e => h x y p (Int.dvd_of_emod_eq_zero e))).bounds.1

lemma twoFactors {v : Vec} (live : ¬Dim v) (s t : ℝ) :
    ∃ c d : F, ∀ x y : F, line (tag v) x y+c ≠ 0 → line (tag v) x y+d ≠ 0 →
      shifted v s t x y := by
  let n := ⌊L v s t⌋
  obtain ⟨c,h⟩ := avoid live n
  obtain ⟨d,k⟩ := avoid live (n+1)
  refine ⟨c,d,fun x y p q => ?_⟩
  unfold shifted
  rw [sumDot]
  apply cellSafe _ _ (h x y p)
  · rw [add_right_comm]; exact k x y q
  · push_cast; exact add_le_add_left (Int.floor_le _) _
  push_cast
  rw [add_right_comm]
  exact add_le_add_left (Int.lt_floor_add_one _).le _

end RunnerHex
end


-- Anchor.lean
section
namespace RunnerHex
open RunnerPlane RunnerDouble RunnerGrid OMA.S_barely_lonely_runners_sum_triple

variable {a b c d e z : Vec} {s t : ℝ}

lemma fifthShift (ha : ¬Dim a) (hb : ¬Dim b) (hc : ¬Dim c) (hd : ¬Dim d) (he : ¬Dim e)
    (pa : ∃ n : ℤ, L a s t = n) (pb : ∃ n : ℤ, L b s t = n)
    (ok : score (tag a) (tag b) (tag c) (tag d) (tag e) ≠ 0) :
    ∃ x y, shifted a s t x y ∧ shifted b s t x y ∧ shifted c s t x y ∧
      shifted d s t x y ∧ shifted e s t x y := by
  obtain ⟨i,ai⟩ := oneFactor ha pa
  obtain ⟨j,bj⟩ := oneFactor hb pb
  obtain ⟨k,l,ck⟩ := twoFactors hc s t
  obtain ⟨m,n,dm⟩ := twoFactors hd s t
  obtain ⟨p,q,ep⟩ := twoFactors he s t
  let u : Factors := [(tag a,i),(tag b,j),(tag c,k),(tag c,l),(tag d,m),(tag d,n),
    (tag e,p),(tag e,q)]
  have h : prodAt (top u) = fun x y => line (tag a) x y * line (tag b) x y *
      (line (tag c) x y * line (tag d) x y * line (tag e) x y)^2 := by
    funext x y
    simp [top,u,prodAt]
    ring
  obtain ⟨x,y,safe⟩ := ready u rfl (by rw [h]; exact ok)
  simp only [u,prodAt,mul_ne_zero_iff] at safe
  obtain ⟨a1,b1,c1,c2,d1,d2,e1,e2,_⟩ := safe
  exact ⟨x,y,ai x y a1,bj x y b1,ck x y c1 c2,dm x y d1 d2,ep x y e1 e2⟩

lemma fourthShift (ha : ¬Dim a) (hb : ¬Dim b) (hc : ¬Dim c) (hd : ¬Dim d)
    (ok : score (tag a) (tag a) (tag b) (tag c) (tag d) ≠ 0) (s t : ℝ) :
    ∃ x y, shifted a s t x y ∧ shifted b s t x y ∧ shifted c s t x y ∧
      shifted d s t x y := by
  obtain ⟨i,j,ai⟩ := twoFactors ha s t
  obtain ⟨k,l,bk⟩ := twoFactors hb s t
  obtain ⟨m,n,cm⟩ := twoFactors hc s t
  obtain ⟨p,q,dp⟩ := twoFactors hd s t
  let u : Factors := [(tag a,i),(tag a,j),(tag b,k),(tag b,l),(tag c,m),(tag c,n),
    (tag d,p),(tag d,q)]
  have h : prodAt (top u) = fun x y => line (tag a) x y * line (tag a) x y *
      (line (tag b) x y * line (tag c) x y * line (tag d) x y)^2 := by
    funext x y
    simp [top,u,prodAt]
    ring
  obtain ⟨x,y,safe⟩ := ready u rfl (by rw [h]; exact ok)
  simp only [u,prodAt,mul_ne_zero_iff] at safe
  obtain ⟨a1,a2,b1,b2,c1,c2,d1,d2,_⟩ := safe
  exact ⟨x,y,ai x y a1 a2,bk x y b1 b2,cm x y c1 c2,dp x y d1 d2⟩

lemma fixed (h : Dim z) (good : Safe (L z s t)) (x y : F) : shifted z s t x y := by
  have dv : 5 ∣ dot z x y :=
    dvd_add (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2 _)
  obtain ⟨k,hk⟩ := dv
  unfold shifted Safe
  rw [sumDot,hk]
  apply signedTransfer good k
  left
  push_cast
  ring

lemma multSafe {x : ℝ} (nz : x ≠ 0) (sm : |x| < 5) : ∃ j : ℤ, Safe (j*x) := by
  have step {y : ℝ} (p : 0 < y) (h : y < 5) : ∃ j : ℤ, Safe (j*y) := by
    by_cases l : y ≤ 1
    · obtain ⟨j,k⟩ := Fit.small p l
      exact ⟨j,k.bounds.1⟩
    by_cases u : y ≤ 4
    · refine ⟨1,?_⟩
      rw [Int.cast_one,one_mul]
      let k := round (y/5)
      change 1/5 ≤ |y/5-(k : ℝ)|
      rcases le_or_gt k 0 with z|z
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast z
        exact le_trans (by linarith) (le_abs_self _)
      have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      exact le_trans (by linarith) (neg_le_abs _)
    obtain ⟨j,k⟩ := Fit.small (show 0 < 5-y by linarith) (by linarith)
    refine ⟨-j,?_⟩
    apply signedTransfer k.bounds.1 (-j)
    left; push_cast; ring
  obtain ⟨j,h⟩ := step (abs_pos.mpr nz) sm
  rcases le_total 0 x with z|z
  · rw [abs_of_nonneg z] at h; exact ⟨j,h⟩
  rw [abs_of_nonpos z] at h
  exact ⟨-j,by rwa [Int.cast_neg,neg_mul,← mul_neg]⟩

def Fails (z a b c d e : Vec) :=
  ∀ s t, Safe (L z s t) → Safe (L a s t) → Safe (L b s t) → Safe (L c s t) →
    Safe (L d s t) → Safe (L e s t) → False

lemma anchorBound (hz : Dim z) (ha : ¬Dim a) (hb : ¬Dim b) (hc : ¬Dim c) (hd : ¬Dim d)
    (he : ¬Dim e) (fail : Fails z a b c d e)
    (ok : score (tag a) (tag b) (tag c) (tag d) (tag e) ≠ 0) (nz : D a z ≠ 0) :
    5*|D a b| ≤ |D a z| := by
  by_contra! small
  have ab : D a b ≠ 0 := by
    intro eq
    have de := abs_nonneg (D a z)
    rw [eq,abs_zero] at small
    omega
  have p : (D a b : ℝ) ≠ 0 := by exact_mod_cast ab
  have h : |(D a z : ℝ)/D a b| < 5 := by
    rw [abs_div,div_lt_iff₀ (abs_pos.mpr p)]
    exact_mod_cast small
  obtain ⟨j,hj⟩ := multSafe (div_ne_zero (by exact_mod_cast nz) p) h
  obtain ⟨s,t,l,r⟩ := span ab 0 j
  have val : L z s t = j*((D a z : ℝ)/D a b) := by
    rw [← mul_div_assoc,eq_div_iff p,mul_comm,expand,l,r]
    ring
  obtain ⟨x,y,i,k,m,n,o⟩ := fifthShift ha hb hc hd he ⟨0,by simpa using l⟩ ⟨j,r⟩ ok
  exact fail _ _ (fixed hz (by rwa [val]) x y) i k m n o

end RunnerHex
end


-- Spokes.lean
section
namespace RunnerHex
open RunnerPlane RunnerDouble

variable {a b c d e z : Vec}

lemma flipScore {i j k l m : Fin 6} (h : score i j k l m ≠ 0) : score j i k l m ≠ 0 := by
  unfold score at *
  simpa only [mul_comm (line j _ _) (line i _ _)] using h

def Tight (z a b : Vec) := 5*|D a b| ≤ |D a z| + |D b z|

lemma through (nz : D c z ≠ 0) (l : 5*|D c a| ≤ |D c z|) (r : 5*|D c b| ≤ |D c z|) :
    Tight z a b := by
  rw [skew c a,abs_neg] at l
  rw [skew c b,abs_neg] at r
  have h := abs_sub (D a c*D b z) (D a z*D b c)
  rw [← plucker,abs_mul,abs_mul,abs_mul] at h
  unfold Tight
  apply le_of_mul_le_mul_right _ (abs_pos.mpr nz)
  have l' := mul_le_mul_of_nonneg_right l (abs_nonneg (D b z))
  have r' := mul_le_mul_of_nonneg_right r (abs_nonneg (D a z))
  linarith only [l',r',h]

lemma via (hz : Dim z) (ha : ¬Dim a) (hb : ¬Dim b) (hc : ¬Dim c)
    (hd : ¬Dim d) (he : ¬Dim e) (fail : Fails z a b c d e)
    (br : Bridge (tag a) (tag b) (tag c) (tag d) (tag e)) (nz : D c z ≠ 0) :
    Tight z a b := by
  apply through nz
  · exact anchorBound hz hc ha hb hd he (fun s t q x y u => fail s t q y u x)
      (flipScore br.1) nz
  exact anchorBound hz hc hb ha hd he (fun s t q x y u => fail s t q u y x)
    (flipScore br.2) nz

lemma eitherVia (nz : z ≠ (0,0)) (hc : ¬Dim c) (hd : ¬Dim d) (ne : tag c ≠ tag d) :
    D c z ≠ 0 ∨ D d z ≠ 0 :=
  alt nz (Basis.nz (fun h => ne ((eqTag hc hd).mpr h)))

theorem allPairs (hz : Dim z) (nz : z ≠ (0,0)) (ha : ¬Dim a) (hb : ¬Dim b)
    (hc : ¬Dim c) (hd : ¬Dim d) (he : ¬Dim e) (fail : Fails z a b c d e)
    (light : ¬Heavy (tag a) (tag b) (tag c) (tag d) (tag e)) : Tight z a b := by
  have g : Fails z a b d c e := fun s t q x y u v => fail s t q x y v u
  have k : Fails z a b e c d := fun s t q x y u v w => fail s t q x y v w u
  rcases pairTest _ _ _ _ _ light with ok|⟨ne,l,r⟩|⟨ne,l,r⟩|⟨ne,l,r⟩
  · by_cases ab : D a b = 0
    · unfold Tight; rw [ab,abs_zero]; positivity
    rcases alt nz ab with u|u
    · exact (anchorBound hz ha hb hc hd he fail ok u).trans (le_add_of_nonneg_right (abs_nonneg _))
    have h := anchorBound hz hb ha hc hd he (fun s t q x y => fail s t q y x)
      (flipScore ok) u
    rw [skew b a,abs_neg] at h
    exact h.trans (le_add_of_nonneg_left (abs_nonneg _))
  · exact (eitherVia nz hc hd ne).elim (via hz ha hb hc hd he fail l) (via hz ha hb hd hc he g r)
  · exact (eitherVia nz hc he ne).elim (via hz ha hb hc hd he fail l) (via hz ha hb he hc hd k r)
  exact (eitherVia nz hd he ne).elim (via hz ha hb hd hc he g l) (via hz ha hb he hc hd k r)

end RunnerHex
end


-- Intersection.lean
section
namespace RunnerHex
open RunnerPlane RunnerDouble Finset

noncomputable def slope (z a : Vec) : ℝ := D a z
noncomputable def center (z a : Vec) (s t : ℝ) := -L a s t / slope z a
noncomputable def radius (z a : Vec) := 1 / (5 * |slope z a|)

variable {z a b : Vec} {s t : ℝ}

lemma key (hz : L z s t = 1) (h : Tight z a b) :
    5 * |slope z a * L b s t - L a s t * slope z b| ≤ |slope z a| + |slope z b| := by
  have eq := expand z a b s t
  rw [hz,mul_one,skew z b,Int.cast_neg] at eq
  unfold slope
  rw [show (D a z : ℝ)*L b s t - L a s t*D b z = D a b by linarith]
  unfold Tight at h
  exact_mod_cast h

lemma overlap (hz : L z s t = 1) (h : Tight z a b)
    (na : slope z a ≠ 0) (nb : slope z b ≠ 0) :
    center z a s t - radius z a ≤ center z b s t + radius z b := by
  have bound := key hz h
  have aux : |center z a s t - center z b s t| ≤ radius z a + radius z b := by
    rw [show center z a s t - center z b s t =
        (slope z a*L b s t - L a s t*slope z b) / (slope z a*slope z b) by
          unfold center; field_simp; ring,abs_div,abs_mul]
    unfold radius
    have pa := abs_pos.mpr na
    have pb := abs_pos.mpr nb
    field_simp
    linarith
  linarith [(abs_le.mp aux).2]

lemma inside (a z : Vec) (s t u : ℝ) (na : slope z a ≠ 0)
    (l : center z a s t - radius z a ≤ u) (r : u ≤ center z a s t + radius z a) :
    |L a (s+z.2*u) (t-z.1*u)| ≤ 1/5 := by
  have h : |u-center z a s t| ≤ radius z a := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [RunnerDouble.move]
  change |L a s t+slope z a*u| ≤ _
  rw [show L a s t+slope z a*u = slope z a*(u-center z a s t) by
    unfold center; field_simp; ring,abs_mul]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  unfold radius
  have := abs_pos.mpr na
  field_simp
  exact le_rfl

lemma intersect {V : Finset ℕ} {f : ℕ → Vec} (h : ∀ a ∈ V, ∀ b ∈ V, Tight z (f a) (f b))
    (some : ∃ a ∈ V, D (f a) z ≠ 0) :
    ∃ x y, L z x y = 1 ∧ ∀ b ∈ V, |L (f b) x y| ≤ 1/5 := by
  classical
  obtain ⟨v,mv,iv⟩ := some
  obtain ⟨s,t,_,hz⟩ := span iv 0 1
  let W := V.filter (fun a => slope z (f a) ≠ 0)
  have ne : W.Nonempty := ⟨v,mem_filter.mpr ⟨mv,by unfold slope; exact_mod_cast iv⟩⟩
  obtain ⟨a,ma,high⟩ := W.exists_max_image (fun a => center z (f a) s t - radius z (f a)) ne
  let u := center z (f a) s t - radius z (f a)
  have base : L z (s+z.2*u) (t-z.1*u) = 1 := by rwa [along]
  refine ⟨_,_,base,fun b mb => ?_⟩
  obtain ⟨mem,na⟩ := mem_filter.mp ma
  by_cases nb : slope z (f b) = 0
  · have l := key base (h a mem b mb)
    rw [nb,mul_zero,sub_zero,abs_zero,add_zero,abs_mul] at l
    apply le_of_mul_le_mul_left _ (abs_pos.mpr na)
    linarith
  exact inside _ _ _ _ _ nb (high b (mem_filter.mpr ⟨mb,nb⟩)) (overlap hz (h a mem b mb) na nb)

end RunnerHex
end


-- Heavy.lean
section
namespace RunnerHex
open Finset RunnerPlane RunnerDouble RunnerGrid RunnerQuarter
open OMA.S_barely_lonely_runners_sum_triple

variable {V W : Finset ℕ} {f : ℕ → Vec}

lemma subsetTime (five : Bounded 5 10000) (d : Six V f) (sub : W ⊆ V)
    (size : W.card < 6) : ∃ s t, ∀ a ∈ W, Safe (L (f a) s t) := by
  have ih : Below 6 := by
    intro S l u p fr
    by_cases h : S.card = 5
    · rw [h]; exact boundedFive five S h p fr
    exact fourPrior S l (by omega) p fr
  obtain ⟨u,h⟩ := prior 6 (by decide) ih W size (fun a ha => d.pos a (sub ha))
    (fun a ha b hb ne q => d.free a (sub ha) b (sub hb) ne (sub q))
  obtain ⟨s,t,orig⟩ := d.orig
  refine ⟨5*u*s,5*u*t,fun a ha => ?_⟩
  have eq : L (f a) (5*u*s) (5*u*t) / 5 = a*u := by
    rw [← orig a (sub ha)]
    unfold L
    ring
  unfold Safe
  rw [eq]
  specialize h a ha
  norm_num at h
  exact h

lemma scaleBack {s t : ℝ} (h : ∀ a ∈ V, Safe (L (f a) s t)) : Aim V f := by
  refine ⟨s/5,t/5,fun a ha => ?_⟩
  rw [show L (f a) (s/5) (t/5) = L (f a) s t/5 by unfold L; ring]
  exact h a ha

lemma Safe.keep {x : ℝ} {u : ℤ} (h : Safe x) (hu : 5 ∣ u) (j : ℤ) :
    Safe (x+u*(j : ℝ)) := by
  obtain ⟨k,rfl⟩ := hu
  apply signedTransfer h (k*j)
  left; push_cast; ring

lemma badTwo {u : ℤ} (x : ℝ) (h : ¬5 ∣ u) :
    ∃ r s : ℤ, ∀ j : ℤ, j%5 ≠ r%5 → j%5 ≠ s%5 → Safe (x+u*(j : ℝ)) := by
  obtain ⟨r,l⟩ := avoidRoot ⌊x⌋ h
  obtain ⟨s,m⟩ := avoidRoot (⌊x⌋+1) h
  refine ⟨r,s,fun j p q => ?_⟩
  have a := l j p
  have b := m j q
  apply cellSafe (n := ⌊x⌋+u*j)
  · push_cast; exact add_le_add_left (Int.floor_le _) _
  · push_cast; linarith [Int.lt_floor_add_one x]
  · omega
  omega

lemma threeOutside (five : Bounded 5 10000) (d : Six V f) (rank : Rank V f) (no : ¬Aim V f)
    {p : Vec} (np : ¬Dim p) :
    (V.filter (fun a => 5 ∣ D (f a) p)).card ≤ 3 := by
  classical
  let W := V.filter (fun a => 5 ∣ D (f a) p)
  have sub : W ⊆ V := filter_subset _ _
  have lt : W.card < 6 := by
    rw [← d.card]
    apply card_lt_card
    refine ⟨sub,fun all => ?_⟩
    obtain ⟨a,ma,b,mb,h⟩ := rank
    rcases h.spans np with k|k
    · exact k.flip (mem_filter.mp (all ma)).2
    exact k.flip (mem_filter.mp (all mb)).2
  change W.card ≤ 3
  by_contra! big
  obtain ⟨s,t,base⟩ := subsetTime five d sub lt
  let E := V \ W
  have size : E.card ≤ 2 := by
    rw [show E = V \ W by rfl,card_sdiff_of_subset sub,d.card]
    omega
  have avoid (a : ℕ) (ma : a ∈ E) : ¬5 ∣ D (f a) p := by
    obtain ⟨m,n⟩ := mem_sdiff.mp ma
    exact fun e => n (mem_filter.mpr ⟨m,e⟩)
  choose! r u h using fun a ma => badTwo (L (f a) s t) (avoid a ma)
  let bans := fun a => ({r a%5,u a%5} : Finset ℤ)
  have small : (E.biUnion bans).card < (Ico (0 : ℤ) 5).card := by
    have bound (a : ℕ) (_ : a ∈ E) : (bans a).card ≤ 2 := by
      exact (card_insert_le _ _).trans (by simp)
    apply lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum bound))
    rw [sum_const,smul_eq_mul]
    rw [show (Ico (0 : ℤ) 5).card = 5 by decide]
    omega
  obtain ⟨j,mj,nj⟩ := exists_mem_notMem_of_card_lt_card small
  apply no
  apply scaleBack (s := s+p.2*j) (t := t-p.1*j)
  intro a ma
  rw [RunnerDouble.move]
  by_cases w : a ∈ W
  · exact (base a w).keep (mem_filter.mp w).2 j
  have e : a ∈ E := mem_sdiff.mpr ⟨ma,w⟩
  have out : j%5 ∉ bans a := by
    have := mem_Ico.mp mj
    rw [show j%5 = j by omega]
    exact fun o => nj (mem_biUnion.mpr ⟨a,e,o⟩)
  simp only [bans,mem_insert,mem_singleton,not_or] at out
  exact h a e j out.1 out.2

end RunnerHex
end


-- TwoDark.lean
section
namespace RunnerHex
open RunnerPlane RunnerDouble Finset

variable {V : Finset ℕ} {f : ℕ → Vec}

def Thin (V : Finset ℕ) (f : ℕ → Vec) :=
  ∀ p, ¬Dim p → (V.filter (fun a => 5 ∣ D (f a) p)).card ≤ 3

lemma Thin.excludes (h : Thin V f) {p : Vec} (np : ¬Dim p) {a b c d : ℕ}
    (ma : a ∈ V) (mb : b ∈ V) (mc : c ∈ V) (md : d ∈ V)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ha : 5 ∣ D (f a) p) (hb : 5 ∣ D (f b) p) (hc : 5 ∣ D (f c) p)
    (hd : 5 ∣ D (f d) p) : False := by
  have sz : ({a,b,c,d} : Finset ℕ).card = 4 := by simp [ab,ac,ad,bc,bd,cd]
  have sub : ({a,b,c,d} : Finset ℕ) ⊆ V.filter (fun a => 5 ∣ D (f a) p) := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_filter]
    exact ⟨⟨ma,ha⟩,⟨mb,hb⟩,⟨mc,hc⟩,md,hd⟩
  have := (card_le_card sub).trans (h _ np)
  omega

lemma selfZero (p : Vec) : 5 ∣ D p p := by simp [D,mul_comm]

lemma twoDark (five : Bounded 5 10000) (data : Six V f) (rank : Rank V f) (thin : Thin V f)
    {z w} (mz : z ∈ V) (mw : w ∈ V) (zw : z ≠ w) (hz : Dim (f z)) (hw : Dim (f w)) :
    Aim V f := by
  let U := (V.erase z).erase w
  have uw : w ∈ V.erase z := mem_erase.mpr ⟨zw.symm,mw⟩
  have size : U.card = 4 := by
    unfold U
    rw [card_erase_of_mem uw,card_erase_of_mem mz,data.card]
  have mem {a} (m : a ∈ U) : a ∈ V := mem_of_mem_erase (mem_of_mem_erase m)
  have diff {a} (m : a ∈ U) : a ≠ z ∧ a ≠ w :=
    ⟨(mem_erase.mp (mem_of_mem_erase m)).1,(mem_erase.mp m).1⟩
  have live {a} (m : a ∈ U) : ¬Dim (f a) := by
    obtain ⟨p,mp,q,_,pq⟩ := rank
    have np : ¬Dim (f p) := fun e => pq (e.fix _)
    intro h
    have ap : a ≠ p := by rintro rfl; contradiction
    have zp : z ≠ p := by rintro rfl; contradiction
    have wp : w ≠ p := by rintro rfl; contradiction
    exact thin.excludes np (mem m) mz mw mp (diff m).1 (diff m).2 ap zw zp wp
      (h.fix _) (hz.fix _) (hw.fix _) (selfZero _)
  have distinct {a b} (ma : a ∈ U) (mb : b ∈ U) (ab : a ≠ b) : tag (f a) ≠ tag (f b) := by
    intro e
    exact thin.excludes (live mb) (mem ma) (mem mb) mz mw ab (diff ma).1 (diff ma).2
      (diff mb).1 (diff mb).2 zw ((eqTag (live ma) (live mb)).mp e) (selfZero _)
      (hz.fix _) (hw.fix _)
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := card_eq_four.mp size
  have ma : a ∈ U := by rw [eq]; simp
  have mb : b ∈ U := by rw [eq]; simp
  have mc : c ∈ U := by rw [eq]; simp
  have md : d ∈ U := by rw [eq]; simp
  have sub : ({z,w} : Finset ℕ) ⊆ V := insert_subset mz (singleton_subset_iff.mpr mw)
  obtain ⟨s,t,base⟩ := subsetTime five data sub (by simp [zw])
  have ok := fourTest _ _ _ _ (distinct ma mb ab) (distinct ma mc ac) (distinct ma md ad)
    (distinct mb mc bc) (distinct mb md bd) (distinct mc md cd)
  obtain ⟨x,y,l,m,n,o⟩ := fourthShift (live ma) (live mb) (live mc) (live md) ok s t
  apply scaleBack (s := s+x.val) (t := t+y.val)
  intro v hv
  by_cases vz : v = z
  · subst v; exact fixed hz (base _ (by simp)) x y
  by_cases vw : v = w
  · subst v; exact fixed hw (base _ (by simp)) x y
  have h : v ∈ U := mem_erase.mpr ⟨vw,mem_erase.mpr ⟨vz,hv⟩⟩
  rw [eq] at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact l
  · exact m
  · exact n
  exact o

end RunnerHex
end


-- Light.lean
section
namespace RunnerHex
open RunnerPlane RunnerDouble Finset

variable {V : Finset ℕ} {f : ℕ → Vec} {z : ℕ}

lemma Six.nz (data : Six V f) (mz : z ∈ V) : f z ≠ (0,0) := by
  intro h
  obtain ⟨s,t,g⟩ := data.orig
  have p := data.pos z mz
  have := g z mz
  simp [h,L] at this
  exact p.ne' (by exact_mod_cast this.symm)

lemma lightPair (data : Six V f) (mz : z ∈ V) (hz : Dim (f z)) (thin : Thin V f)
    (live : ∀ v ∈ V.erase z, ¬Dim (f v)) (no : ¬Aim V f)
    (a : ℕ) (ma : a ∈ V.erase z) (b : ℕ) (mb : b ∈ V.erase z) :
    Tight (f z) (f a) (f b) := by
  by_cases ab : a = b
  · subst b
    unfold Tight
    rw [show D (f a) (f a) = 0 by simp [D,mul_comm],abs_zero]
    positivity
  let U := ((V.erase z).erase a).erase b
  have ub : b ∈ (V.erase z).erase a := mem_erase.mpr ⟨Ne.symm ab,mb⟩
  have size : U.card = 3 := by
    unfold U
    rw [card_erase_of_mem ub,card_erase_of_mem ma,card_erase_of_mem mz,data.card]
  obtain ⟨c,d,e,cd,ce,de,eq⟩ := card_eq_three.mp size
  have info {v} (h : v ∈ U) : a ≠ v ∧ b ≠ v ∧ v ∈ V.erase z := by
    obtain ⟨k,h⟩ := mem_erase.mp h
    obtain ⟨j,m⟩ := mem_erase.mp h
    exact ⟨j.symm,k.symm,m⟩
  obtain ⟨ac,bc,mc⟩ := info (v := c) (by rw [eq]; simp)
  obtain ⟨ad,bd,md⟩ := info (v := d) (by rw [eq]; simp)
  obtain ⟨ae,be,me⟩ := info (v := e) (by rw [eq]; simp)
  have ban {i j k} (mi : i ∈ V.erase z) (mj : j ∈ V.erase z) (mk : k ∈ V.erase z)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : ¬ Triple (tag (f i)) (tag (f j)) (tag (f k)) := by
    rintro ⟨h,g⟩
    exact thin.excludes (live i mi) (mem_of_mem_erase mi) (mem_of_mem_erase mj)
      (mem_of_mem_erase mk) mz ij ik (mem_erase.mp mi).1 jk (mem_erase.mp mj).1
      (mem_erase.mp mk).1 (selfZero _) ((eqTag (live j mj) (live i mi)).mp h.symm)
      ((eqTag (live k mk) (live i mi)).mp g.symm) (hz.fix _)
  have light : ¬Heavy (tag (f a)) (tag (f b)) (tag (f c)) (tag (f d)) (tag (f e)) := by
    rintro (h|h|h|h|h|h|h|h|h|h)
    · exact ban ma mb mc ab ac bc h
    · exact ban ma mb md ab ad bd h
    · exact ban ma mb me ab ae be h
    · exact ban ma mc md ac ad cd h
    · exact ban ma mc me ac ae ce h
    · exact ban ma md me ad ae de h
    · exact ban mb mc md bc bd cd h
    · exact ban mb mc me bc be ce h
    · exact ban mb md me bd be de h
    · exact ban mc md me cd ce de h
  apply allPairs hz (data.nz mz) (live a ma) (live b mb) (live c mc) (live d md) (live e me) _ light
  intro s t p qa qb qc qd qe
  apply no
  apply scaleBack (s := s) (t := t)
  intro i hi
  by_cases iz : i = z
  · rwa [iz]
  by_cases ia : i = a
  · rwa [ia]
  by_cases ib : i = b
  · rwa [ib]
  have m : i ∈ U := mem_erase.mpr ⟨ib,mem_erase.mpr ⟨ia,mem_erase.mpr ⟨iz,hi⟩⟩⟩
  rw [eq] at m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact qc
  · exact qd
  exact qe

end RunnerHex
end


-- OneDark.lean
section
namespace RunnerHex
open RunnerPlane RunnerDouble Finset RunnerShift RunnerQuarter
open OMA.S_barely_lonely_runners_sum_triple

variable {V : Finset ℕ} {f : ℕ → Vec} {z : ℕ}

lemma quarterDist {x : ℝ} (h : Hit x) : 1/4 ≤ nearestIntDist (x/4) := by
  obtain ⟨k,l,u⟩ := h
  let j := round (x/4)
  change 1/4 ≤ |x/4-(j : ℝ)|
  rcases le_or_gt j k with lo|hi
  · have bound : (j : ℝ) ≤ k := by exact_mod_cast lo
    exact le_trans (by linarith) (le_abs_self _)
  have bound : (k : ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
  exact le_trans (by linarith) (neg_le_abs _)

lemma adjust (base : Wins (V.erase z) f) {x y : ℝ} (hz : L (f z) x y = 1)
    (sm : ∀ v ∈ V.erase z, |L (f v) x y| ≤ 1/5) : Aim V f := by
  obtain ⟨s,t,h⟩ := base
  let r (a : ℕ) := L (f a) s t/4
  let d (a : ℕ) := L (f a) x y/5
  have far : 1/5 ≤ nearestIntDist (d z) := by
    unfold d
    rw [hz]
    simpa using (Fit.closed 1 (by decide)).bounds.1
  have ok (a) (m : a ∈ V.erase z) :
      1/5 ≤ nearestIntDist (r a) ∧ 1/5 ≤ nearestIntDist (r a+d a) ∧
        1/5 ≤ nearestIntDist (r a-d a) := by
    have b : 1/4 ≤ nearestIntDist (r a) := quarterDist (h a m)
    refine ⟨by linarith,stable b ?_⟩
    apply le_trans (round_le _ 0)
    rw [Int.cast_zero,sub_zero]
    unfold d
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    linarith [sm a m]
  have useAt (u v : ℝ) (g : ℕ → ℝ) (eq : ∀ a, L (f a) u v = g a)
      (w : 1/5 ≤ nearestIntDist (g z)) (other : ∀ a ∈ V.erase z, 1/5 ≤ nearestIntDist (g a)) :
      Aim V f := by
    refine ⟨u,v,fun a ma => ?_⟩
    rw [eq]
    by_cases az : a = z
    · rwa [az]
    exact other a (mem_erase.mpr ⟨az,ma⟩)
  rcases shiftChoice (y := r z) (by norm_num) far with g|g|g
  · exact useAt (s/4) (t/4) r (fun a => by unfold r L; ring) g (fun a m => (ok a m).1)
  · exact useAt (s/4+x/5) (t/4+y/5) (fun a => r a + d a)
      (fun a => by unfold r d L; ring) g (fun a m => (ok a m).2.1)
  exact useAt (s/4-x/5) (t/4-y/5) (fun a => r a - d a)
    (fun a => by unfold r d L; ring) g (fun a m => (ok a m).2.2)

lemma oneDark (data : Six V f) (mz : z ∈ V) (hz : Dim (f z)) (thin : Thin V f)
    (live : ∀ v ∈ V.erase z, ¬Dim (f v)) (rank : Rank V f) : Aim V f := by
  by_contra no
  obtain ⟨a,ma,b,mb,h⟩ := rank
  have az : a ≠ z := by rintro rfl; exact h (hz.fix _)
  have bz : b ≠ z := by rintro rfl; exact h.flip (hz.fix _)
  have ha := mem_erase.mpr ⟨az,ma⟩
  have hb := mem_erase.mpr ⟨bz,mb⟩
  have sub : V.erase z ⊆ V := erase_subset _ _
  obtain ⟨u,v,orig⟩ := data.orig
  have small : Data (V.erase z) f :=
    ⟨by rw [card_erase_of_mem mz,data.card],fun i hi => data.pos i (sub hi),
      fun i hi j hj ne ij => data.free i (sub hi) j (sub hj) ne (sub ij),
      u,v,fun i hi => orig i (sub hi)⟩
  have sol := saturated small ha hb h.nz
  have some : ∃ i ∈ V.erase z, D (f i) (f z) ≠ 0 := by
    rcases alt (data.nz mz) h.nz with l|l
    · exact ⟨a,ha,l⟩
    exact ⟨b,hb,l⟩
  obtain ⟨x,y,p,q⟩ := intersect (lightPair data mz hz thin live no) some
  exact no (adjust sol p q)

end RunnerHex
end

/-! Exact small cyclic obstruction at threshold one sixth, after normalizing
a unit and folding signs. Work on arXiv:2610.40694v3 Conjecture 1.20. -/
namespace RunnerSix
open RunnerSieve RunnerSieve.Finite

def safe (m x j : Nat) : Bool :=
  decide (m ≤ 6*(x*j%m)) && decide (6*(x*j%m) ≤ 5*m)

def bits (m x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (if safe m x (k+1) then 2^k else 0) ||| bits m x k

def valid (m x y : Nat) :=
  (bits m 1 (m/2) &&& bits m x (m/2) &&& bits m y (m/2) != 0) ||
    (triple m 1 x y && (m == 7 || m == 8 || m == 13))

def checkMod (m : Nat) : Bool :=
  allPos (m/2) fun x => allPos (m/2) fun y => valid m x y


theorem bitSafe {m x n j : Nat} (bit : (bits m x n).testBit j) : safe m x (j+1) := by
  induction n with
  | zero => simp [bits] at bit
  | succ n ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with h|h
    · split at h
      · rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        subst n
        assumption
      simp at h
    exact ih h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
abbrev checked : allPos 108 checkMod = true := by decide +kernel

theorem small {m x y : Nat} (pm : 0 < m) (limit : m ≤ 108)
    (px : 0 < x) (lx : x ≤ m/2) (py : 0 < y) (ly : y ≤ m/2) :
    (∃ j, safe m 1 j ∧ safe m x j ∧ safe m y j) ∨
    (triple m 1 x y ∧ (m = 7 ∨ m = 8 ∨ m = 13)) := by
  have h := member (member (member checked pm limit) px lx) py ly
  simp only [valid,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  rcases h with nz|e
  · left
    apply Classical.byContradiction
    intro no
    apply nz
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro hit
    simp only [Nat.testBit_and,Bool.and_eq_true] at hit
    exact no ⟨i+1,bitSafe hit.1.1,bitSafe hit.1.2,bitSafe hit.2⟩
  exact Or.inr ⟨e.1,by rcases e.2 with (l|l)|l <;> simp [l]⟩

end RunnerSix
-- DoubledBound.lean
section
/-! Recover a time and its double from the two-dimensional theorem.
Adapted from RunnerPlane.split. Support for Yi, Gill, Kim and Bu,
arXiv:2610.40694v3, Conjecture 1.20. Credit: @abishekraom. -/
namespace RunnerDouble
open Finset RunnerPlane RunnerShift RunnerQuarter RunnerGrid OMA.S_barely_lonely_runners_sum_triple

def BoundedPair (M : ℕ) :=
  ∀ V : Finset ℕ, V.card = 4 → (∀ v ∈ V, 0 < v) → Free V →
    (∀ v ∈ V, v ≤ M) → PairTimes 6 V

lemma contract {q h M : ℕ} (pq : 0 < q) (ph : 0 < h) (ub : h ≤ M)
    {V : Finset ℕ} (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v) (free : Free V)
    (top : ∀ v ∈ V, v ≤ q) (dv : ∀ v ∈ V, q ∣ h*v) (base : BoundedPair M) :
    PairTimes 6 V := by
  let f := fun v => h*v/q
  have eq (v : ℕ) (hv : v ∈ V) : q*f v = h*v := Nat.mul_div_cancel' (dv v hv)
  have inj : Set.InjOn f (V : Set ℕ) := by
    intro a ha b hb e
    exact Nat.eq_of_mul_eq_mul_left ph ((eq a ha).symm.trans
      ((congrArg (q * ·) e).trans (eq b hb)))
  let W := V.image f
  have size : W.card = 4 := (card_image_iff.mpr inj).trans card
  have positive (x : ℕ) (hx : x ∈ W) : 0 < x := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact Nat.pos_of_mul_pos_left (by rw [eq v hv]; exact Nat.mul_pos ph (pos v hv) :
      0 < q*f v)
  have fr : Free W := by
    intro x hx y hy xy hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,e⟩ := mem_image.mp hz
    have rel : c = a+b := by
      apply Nat.eq_of_mul_eq_mul_left ph
      rw [← eq c hc, e, mul_add, eq a ha, eq b hb, mul_add]
    exact free a ha b hb (fun h => xy (congrArg f h)) (rel ▸ hc)
  have bound (x : ℕ) (hx : x ∈ W) : x ≤ M := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    apply le_trans _ ub
    apply Nat.le_of_mul_le_mul_left _ pq
    rw [eq v hv,mul_comm q]
    exact Nat.mul_le_mul_left h (top v hv)
  obtain ⟨t,good⟩ := base W size positive fr bound
  refine ⟨(h : ℝ)*t/q,fun v hv => ?_⟩
  have e : (q : ℝ)*f v = h*(v : ℝ) := by exact_mod_cast eq v hv
  have qr : (0 : ℝ) < q := by exact_mod_cast pq
  unfold Clear
  rw [show (v : ℝ)*(h*t/q) = f v*t by
    field_simp
    linear_combination -t * e,
    show (v : ℝ)*(2*(h*t/q)) = f v*(2*t) by
      field_simp
      linear_combination -t * e]
  exact good _ (mem_image_of_mem _ hv)

lemma backToLine {q h v : ℕ} {k : ℤ} {s t : ℝ} (pq : 0 < q)
    {w : ℤ} (rep : w = (h : ℤ)*v-k*q) (small : 30*|w| < q)
    (ok : Fit (v*t+w*s)) :
    let r := t/5 + h*(round ((q : ℝ)*(s/5)) : ℝ)/q
    Clear (1/6) v r ∧ Clear (1/6) v (2*r) := by
  have qr : (0 : ℝ) < q := by exact_mod_cast pq
  have eq : (w : ℝ) = h*(v : ℝ)-k*q := by exact_mod_cast rep
  have g (u : ℤ) (l : 15*|u| < q) := error (n := 6) (N := 15)
    (by decide) pq (by decide) (u := u) (by simpa using l) (s/5)
  let j := round ((q : ℝ)*(s/5))
  have a := g w (by omega)
  have b := g (2*w) (by rw [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)]; omega)
  simp only [Nat.cast_ofNat, show (6:ℝ)-1=5 by norm_num] at a b
  constructor
  · refine signedTransfer (stable ok.bounds.1 a).2 (k*j) (Or.inl ?_)
    push_cast
    rw [eq]
    unfold j
    field_simp
    ring
  refine signedTransfer (stable ok.bounds.2 b).2 (2*k*j) (Or.inl ?_)
  push_cast
  rw [eq]
  unfold j
  field_simp
  ring

theorem reduceFour (base : BoundedPair 27000)
    (V : Finset ℕ) (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v) (free : Free V) :
    PairTimes 6 V := by
  let N : ℕ := 30
  have pn : 0 < N := by decide
  obtain ⟨q,hq,top⟩ := V.exists_max_image (fun v => v) (card_pos.mp (by omega))
  have pq := pos _ hq
  obtain ⟨h,ph,bh,approx⟩ := box (S := V.erase q) pq pn
  rw [card_erase_of_mem hq,card] at bh
  have all (v : ℕ) (hv : v ∈ V) :
      ∃ k : ℤ, (N : ℤ)*|(h : ℤ)*v-k*q| < q := by
    by_cases eq : v = q
    · subst v
      exact ⟨h,by simpa using pq⟩
    exact approx v (mem_erase.mpr ⟨eq,hv⟩)
  choose! k hk using all
  let w := fun v : ℕ => (h : ℤ)*v - k v*q
  by_cases z : ∀ v ∈ V, w v = 0
  · have lim : h ≤ 27000 := by
      rw [show N^(4-1) = 27000 by decide] at bh
      exact bh
    apply contract pq ph lim card pos free top _ base
    intro v hv
    apply Int.natCast_dvd_natCast.mp
    exact ⟨k v, by rw [Nat.cast_mul,mul_comm (q : ℤ)]; exact sub_eq_zero.mp (z v hv)⟩
  push Not at z
  have zero : w q = 0 := by
    by_contra nz
    have d : (q : ℤ) ∣ w q := dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
    have l := Int.le_of_dvd (abs_pos.mpr nz) (show (q : ℤ) ∣ |w q| by
      rcases le_total 0 (w q) with l|l
      · rwa [abs_of_nonneg l]
      · rwa [abs_of_nonpos l,dvd_neg])
    have u : (N : ℤ)*|w q| < q := hk q hq
    nlinarith [show (1 : ℤ) ≤ N by omega,abs_nonneg (w q)]
  obtain ⟨b,hb,nonzero⟩ := z
  let f : ℕ → Vec := fun v => (v,w v)
  have orig : On V f := ⟨1,0,fun v _ => by simp [L,f]⟩
  have ind : D (f q) (f b) ≠ 0 := by
    simp [D,f,zero,pq.ne',nonzero]
  obtain ⟨t,s,hfit⟩ := fourPlane card pos orig hq hb ind
  refine ⟨t/5 + h*(round ((q : ℝ)*(s/5)) : ℝ)/q,fun v hv => ?_⟩
  have good : Fit (v*t+w v*s) := by simpa [L,f] using hfit v hv
  norm_num only [Nat.cast_ofNat]
  exact backToLine (h := h) (k := k v) pq rfl (hk v hv) good

end RunnerDouble
end


-- PairRep.lean
section
/-! Exact recovery of small integral ratios from sufficiently long lifts.
Support for Yi, Gill, Kim and Bu, arXiv:2610.40694v3 Conjecture 1.20.
The time transfer adapts RunnerSieve.Rep.time. Credit: @abishekraom. -/
namespace RunnerPair
open RunnerQuarter RunnerShift RunnerFour RunnerDouble Finset
open OMA.S_barely_lonely_runners_sum_triple
open RunnerSieve (Rep)

variable {q a v x k : ℕ} {u : ℤ}

lemma goodTime (pq : 0 < q) (h : Rep q u v x) {j : ℕ} (ok : clear q j x) :
    1/6 ≤ nearestIntDist (v * ((j : ℝ)*u/q)) := by
  obtain ⟨w,sw,e⟩ := h
  simp only [clear,Bool.and_eq_true,decide_eq_true_eq] at ok
  let r := j*x%q
  have er : (r : ℤ) ≡ (j : ℤ)*(u*w) [ZMOD q] := by
    apply Int.ModEq.trans _ (e.mul_left _)
    rw [← Nat.cast_mul]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  obtain ⟨k,hk⟩ := er.dvd
  have eq : (j : ℝ)*(u*w)-r = q*k := by exact_mod_cast hk
  have p : (0 : ℝ) < q := by exact_mod_cast pq
  have l : (q : ℝ) ≤ 6*r := by exact_mod_cast ok.1
  have g : (6 : ℝ)*r ≤ 5*q := by exact_mod_cast ok.2
  have mid : 1/6 ≤ nearestIntDist ((r : ℝ)/q) := by
    let m := round ((r : ℝ)/q)
    change 1/6 ≤ |(r : ℝ)/q-(m : ℝ)|
    rcases le_or_gt m 0 with low|high
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast low
      apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le,le_div_iff₀ p]
      nlinarith
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    apply le_trans _ (neg_le_abs _)
    rw [neg_sub,le_sub_comm,div_le_iff₀ p]
    nlinarith
  rcases sw with rfl | rfl
  · apply RunnerGrid.signedTransfer mid k
    left
    push_cast at eq
    field_simp
    linarith
  apply RunnerGrid.signedTransfer mid (-k)
  right
  push_cast at eq ⊢
  field_simp
  linarith

lemma twoTimes (pq : 0 < q) (h : Rep q u v x) {j : ℕ} (ok : ready q j x) :
    Clear (1/6) v ((j : ℝ)*u/q) ∧ Clear (1/6) v (2*((j : ℝ)*u/q)) := by
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨goodTime pq h one,?_⟩
  rw [show 2*((j : ℝ)*u/q) = ((2*j : ℕ) : ℝ)*u/q by push_cast; ring]
  exact goodTime pq h two

lemma foldRep (h : Rep q u v x) (pq : 0 < q) :
    ∃ z : ℤ, Signed v z ∧
      (folded q k x : ℤ) ≡ u*((k : ℤ)*z) [ZMOD q] := by
  obtain ⟨w,sw,e⟩ := h
  have m : ((k*x%q : ℕ) : ℤ) ≡ u*((k : ℤ)*w) [ZMOD q] := by
    rw [mul_left_comm]
    apply Int.ModEq.trans _ (e.mul_left _)
    rw [← Nat.cast_mul]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  unfold folded
  rcases le_total (k*x%q) (q-k*x%q) with l|l
  · rw [min_eq_left l]
    exact ⟨w,sw,m⟩
  rw [min_eq_right l,Nat.cast_sub (Nat.mod_lt _ pq).le]
  refine ⟨-w,by unfold Signed at *; omega,?_⟩
  rw [mul_neg,mul_neg]
  apply Int.ModEq.trans _ m.neg
  rw [Int.modEq_iff_dvd,show -((k*x%q : ℕ) : ℤ) - ((q : ℤ)-((k*x%q : ℕ) : ℤ)) =
    -(q : ℤ) by ring]
  exact dvd_neg.mpr (dvd_refl _)

end RunnerPair
end


-- PairSound.lean
section
namespace RunnerPair
open RunnerDouble RunnerQuarter RunnerShift RunnerFour Finset
open RunnerSieve (Rep)

structure Four (V : Finset ℕ) (a b c d : ℕ) : Prop where
  free : Free V
  pos : ∀ v ∈ V, 0 < v
  top : ∀ v ∈ V, v ≤ 27000
  ma : a ∈ V
  mb : b ∈ V
  mc : c ∈ V
  md : d ∈ V
  cover : ∀ v ∈ V, v = a ∨ v = b ∨ v = c ∨ v = d
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

variable {V : Finset ℕ} {q a b c d x y z k j : ℕ} {u : ℤ}

lemma noRel (free : Free V) (pk : 0 < k) (mb : b ∈ V) (mc : c ∈ V) (md : d ∈ V)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (e : a*x = k*b) (f : a*y = k*c) (g : a*z = k*d) : rel x y z = false := by
  simp only [rel,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    have h : b+c = d := Nat.eq_of_mul_eq_mul_left pk
      (by rw [mul_add,← e,← f,← g,← mul_add,i])
    exact free b mb c mc bc (h.symm ▸ md)
  · intro i
    have h : c+d = b := Nat.eq_of_mul_eq_mul_left pk
      (by rw [mul_add,← f,← g,← e,← mul_add,i])
    exact free c mc d md cd (h.symm ▸ mb)
  intro i
  have h : d+b = c := Nat.eq_of_mul_eq_mul_left pk
    (by rw [mul_add,← g,← e,← f,← mul_add,i])
  exact free d md b mb bd.symm (h.symm ▸ mc)

lemma rescale (pa : 0 < a) (e : a*x = k*b) (ok : ready 48 j x) :
    let t := (k : ℝ)*(j/48)/a
    Clear (1/6) b t ∧ Clear (1/6) b (2*t) := by
  have r : Rep 48 1 x x := ⟨x,Or.inl rfl,by rw [one_mul]⟩
  have h := twoTimes (by decide) r ok
  have ar : (0 : ℝ) < a := by exact_mod_cast pa
  have eq : (a : ℝ)*x = k*(b : ℝ) := by exact_mod_cast e
  dsimp only
  unfold Clear at *
  have l : (b : ℝ)*(k*(j/48)/a) = x*(j*(1 : ℤ)/(48 : ℕ) : ℝ) := by
    push_cast
    field_simp
    linear_combination -j * eq
  rw [l,mul_left_comm (b : ℝ) 2,l,← mul_left_comm (x : ℝ) 2]
  exact h

lemma Four.hit (f : Four V a b c d) (pq : 0 < q) (inv : (a : ℤ)*u ≡ 1 [ZMOD q])
    (rb : Rep q u b x) (rc : Rep q u c y) (rd : Rep q u d z)
    (good : win q 1 x y z j) : PairTimes 6 V := by
  have ra : Rep q u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm]; exact inv.symm⟩
  simp only [win,Bool.and_eq_true] at good
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := good
  refine ⟨(j : ℝ)*u/q,fun v hv => ?_⟩
  norm_num only [Nat.cast_ofNat]
  rcases f.cover v hv with rfl|rfl|rfl|rfl
  · exact twoTimes pq ra ha
  · exact twoTimes pq rb hb
  · exact twoTimes pq rc hc
  exact twoTimes pq rd hd

lemma liftOne {p : ℕ → Bool} (h : both q x p)
    (small : x ≤ q) (r : Rep q u b x) :
    ∃ i, i ≤ 2*q ∧ Rep (2*q) u b i ∧ p i := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  rcases r.raise small with l|l
  · exact ⟨x,by omega,l,left⟩
  exact ⟨q-x,by omega,l,right⟩

end RunnerPair
end


-- PairRoot.lean
section
namespace RunnerPair
open Finset RunnerDouble RunnerQuarter RunnerShift

def starts : Finset ℕ := {3,5,17,29,41,47,53,59,61,67,71,73}

lemma miss {u : ℕ} (pos : 0 < u) (ub : u ≤ 27000^4) :
    ∃ p ∈ starts, ¬p ∣ u := by
  by_contra! all
  have d3 := all 3 (by decide)
  have d15 : 15 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 3 5) d3 (all 5 (by decide))
  have d255 : 255 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 15 17) d15 (all 17 (by decide))
  have d7395 : 7395 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 255 29) d255 (all 29 (by decide))
  have d303195 : 303195 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 7395 41) d7395 (all 41 (by decide))
  have d14250165 : 14250165 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 303195 47) d303195 (all 47 (by decide))
  have d755258745 : 755258745 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 14250165 53) d14250165 (all 53 (by decide))
  have d44560265955 : 44560265955 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 755258745 59) d755258745 (all 59 (by decide))
  have d2718176223255 : 2718176223255 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 44560265955 61) d44560265955 (all 61 (by decide))
  have d182117806958085 : 182117806958085 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 2718176223255 67) d2718176223255 (all 67 (by decide))
  have d12930364294024035 : 12930364294024035 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 182117806958085 71) d182117806958085 (all 71 (by decide))
  have d943916593463754555 : 943916593463754555 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 12930364294024035 73) d12930364294024035 (all 73 (by decide))
  have := Nat.le_of_dvd pos d943916593463754555
  norm_num at ub
  omega

lemma orderThree (s : Finset ℕ) (card : s.card = 3) (r : ℕ → ℕ) :
    ∃ c ∈ s, ∃ d ∈ s, ∃ e ∈ s, c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    r c ≤ r d ∧ r d ≤ r e ∧ ∀ v ∈ s, v = c ∨ v = d ∨ v = e := by
  obtain ⟨c,mc,lo⟩ := exists_min_image s r (card_pos.mp (by omega))
  have sz : (s.erase c).card = 2 := by rw [card_erase_of_mem mc,card]
  obtain ⟨d,md,mid⟩ := exists_min_image (s.erase c) r (card_pos.mp (by omega))
  have one : ((s.erase c).erase d).card = 1 := by rw [card_erase_of_mem md,sz]
  obtain ⟨e,he⟩ := card_eq_one.mp one
  have me : e ∈ (s.erase c).erase d := by simp [he]
  obtain ⟨ed,ec⟩ := mem_erase.mp me
  obtain ⟨dc,ds⟩ := mem_erase.mp md
  refine ⟨c,mc,d,ds,e,mem_of_mem_erase ec,dc.symm,(mem_erase.mp ec).1.symm,
    ed.symm,lo d ds,mid e ec,?_⟩
  intro v hv
  by_cases cv : v = c
  · exact Or.inl cv
  by_cases dv : v = d
  · exact Or.inr (Or.inl dv)
  have h := mem_erase.mpr ⟨dv,mem_erase.mpr ⟨cv,hv⟩⟩
  rw [he,mem_singleton] at h
  exact Or.inr (Or.inr h)

variable {V : Finset ℕ}

end RunnerPair
end


-- Gaps.lean
section
/-! Cyclic obstructions for the six-speed question. Support for
Yi, Gill, Kim and Bu, arXiv:2610.40694v3 Conjecture 1.20. -/
namespace RunnerSix
open RunnerShift Finset OMA.S_barely_lonely_runners_sum_triple

def Axis (m : ℕ) (t : ℝ) : Prop := ∃ k : ℤ, m*t = k

def OK (v : ℕ) (t : ℝ) := 1/6 ≤ nearestIntDist (v*t)

def Fails (m a b c : ℕ) : Prop :=
  ∀ t, Axis m t → OK a t → OK b t → OK c t → False

noncomputable def bad (m a : ℕ) (t : ℝ) :=
  {j ∈ range m | nearestIntDist (a*(t+(j : ℕ)/(m : ℝ))) < 1/6}

variable {m a b c d : ℕ} {t : ℝ}

lemma shift (dm : d ∣ m) (pd : 0 < d)
    (h : Axis m t) (j : ℕ) : Axis m (t+(j : ℝ)/d) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,rfl⟩ := dm
  refine ⟨k+l*j,?_⟩
  rw [mul_add,hk]
  push_cast
  have : (0 : ℝ) < d := by exact_mod_cast pd
  field_simp

lemma same (pd : 0 < d) (da : d ∣ a) (h : OK a t) (j : ℕ) :
    OK a (t+(j : ℝ)/d) := by
  obtain ⟨l,rfl⟩ := da
  apply RunnerGrid.signedTransfer h (l*j)
  left
  push_cast
  have : (0 : ℝ) < d := by exact_mod_cast pd
  field_simp

lemma badCard (pm : 0 < m) (a : ℕ) (t : ℝ) :
    (bad m a t).card ≤ cost 6 m a := by
  simpa [bad] using badCount (by decide : 0 < 6) pm a t

lemma avoid (m a j : ℕ) (t : ℝ) (hj : j ∈ range m) (h : j ∉ bad m a t) :
    OK a (t+(j : ℝ)/m) :=
  le_of_not_gt fun l => h (mem_filter.mpr ⟨hj,l⟩)

lemma half (pm : 0 < m) (nd : ¬m ∣ a) : 2*cost 6 m a ≤ m := by
  let g := Nat.gcd m a
  have eq : g*(m/g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have low : 2 ≤ m/g := by
    by_contra! l
    interval_cases h : m/g
    · rw [mul_zero] at eq
      omega
    rw [mul_one] at eq
    have div : g ∣ a := Nat.gcd_dvd_right _ _
    rw [eq] at div
    exact nd div
  have h : 2*slots 6 (m/g) ≤ m/g := by unfold slots; omega
  change 2*(g*slots 6 (m/g)) ≤ m
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left g h).trans_eq eq

lemma zeroBad (pm : 0 < m) (a : ℕ) : 0 ∈ bad m a 0 := by
  simp [bad,nearestIntDist,pm]

lemma pairTime (pm : 0 < m) (na : ¬m ∣ a) (nb : ¬m ∣ b) :
    ∃ t, Axis m t ∧ OK a t ∧ OK b t := by
  have ha := badCard pm a 0
  have hb := badCard pm b 0
  have wa := half pm na
  have wb := half pm nb
  have common : 0 < (bad m a 0 ∩ bad m b 0).card := card_pos.mpr
    ⟨0,mem_inter.mpr ⟨zeroBad pm a,zeroBad pm b⟩⟩
  have eq := card_union_add_card_inter (bad m a 0) (bad m b 0)
  obtain ⟨j,hj,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (bad m a 0 ∪ bad m b 0).card < (range m).card by rw [card_range]; omega)
  refine ⟨_,shift (dvd_refl m) pm (show Axis m 0 from ⟨0,by simp⟩) j,?_,?_⟩
  · exact avoid m a j 0 hj (fun h => out (mem_union_left _ h))
  exact avoid m b j 0 hj (fun h => out (mem_union_right _ h))

lemma Fails.costly (fail : Fails m a b c) (pm : 0 < m) (na : ¬m ∣ a)
    (pd : 0 < d) (dm : d ∣ m) (da : d ∣ a) : d ≤ cost 6 d b + cost 6 d c := by
  obtain ⟨t,ht,ga,_⟩ := pairTime pm na na
  have sub : range d ⊆ bad d b t ∪ bad d c t := by
    intro j hj
    by_contra no
    exact fail _ (shift dm pd ht j) (same pd da ga j)
      (avoid _ _ _ _ hj (fun h => no (mem_union_left _ h)))
      (avoid _ _ _ _ hj (fun h => no (mem_union_right _ h)))
  simpa only [card_range] using (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (badCard pd b t) (badCard pd c t)))

lemma Fails.common (fail : Fails m a b c) (pm : 0 < m) (na : ¬m ∣ a)
    (nb : ¬m ∣ b) (pd : 0 < d) (dm : d ∣ m) (da : d ∣ a) (db : d ∣ b) : d ∣ c := by
  by_contra nc
  obtain ⟨t,ht,ga,gb⟩ := pairTime pm na nb
  have sub : range d ⊆ bad d c t := by
    intro j hj
    by_contra no
    exact fail _ (shift dm pd ht j) (same pd da ga j) (same pd db gb j) (avoid _ _ _ _ hj no)
  have bound := (card_le_card sub).trans (badCard pd c t)
  rw [card_range] at bound
  have := half pd nc
  omega

end RunnerSix
end


-- Shape.lean
section
namespace RunnerSix
open RunnerShift Finset

structure Reduced (m a b c : ℕ) : Prop where
  pos : 0 < m
  na : ¬ m ∣ a
  nb : ¬ m ∣ b
  nc : ¬ m ∣ c
  primitive : ∀ d : ℕ, d ∣ m → d ∣ a → d ∣ b → d ∣ c → d = 1
  fails : Fails m a b c

variable {m a b c : ℕ}

lemma Reduced.swap (r : Reduced m a b c) : Reduced m b a c :=
  ⟨r.pos,r.nb,r.na,r.nc,fun d dm db da dc => r.primitive d dm da db dc,
    fun t ht hb ha hc => r.fails t ht ha hb hc⟩

lemma Reduced.turn (r : Reduced m a b c) : Reduced m b c a :=
  ⟨r.pos,r.nb,r.nc,r.na,fun d dm db dc da => r.primitive d dm da db dc,
    fun t ht hb hc ha => r.fails t ht ha hb hc⟩

lemma Reduced.sep (r : Reduced m a b c) {d : ℕ} (dm : d ∣ m) (da : d ∣ a) :
    d.Coprime b := by
  let e := Nat.gcd d b
  have ed : e ∣ d := Nat.gcd_dvd_left _ _
  have eb : e ∣ b := Nat.gcd_dvd_right _ _
  have em := ed.trans dm
  have ea := ed.trans da
  exact r.primitive e em ea eb (r.fails.common r.pos r.na r.nb (Nat.pos_of_dvd_of_pos em r.pos)
    em ea eb)

lemma Reduced.shape (r : Reduced m a b c) :
    m.gcd a = 1 ∨ m.gcd a = 2 ∨ m.gcd a = 4 := by
  let d := Nat.gcd m a
  have dm : d ∣ m := Nat.gcd_dvd_left _ _
  have da : d ∣ a := Nat.gcd_dvd_right _ _
  have pos := Nat.pos_of_dvd_of_pos dm r.pos
  have cost' := r.fails.costly r.pos r.na pos dm da
  have cb := (r.sep dm da).gcd_eq_one
  have cc := (r.turn.turn.swap.sep dm da).gcd_eq_one
  simp only [cost,cb,cc,Nat.div_one,one_mul,slots] at cost'
  change d = 1 ∨ d = 2 ∨ d = 4
  omega

lemma Reduced.units (r : Reduced m a b c) (ne : m.gcd a ≠ 1) :
    m.Coprime b ∧ m.Coprime c := by
  have two {u : ℕ} (s : m.gcd u = 1 ∨ m.gcd u = 2 ∨ m.gcd u = 4)
      (n : m.gcd u ≠ 1) : 2 ∣ m ∧ 2 ∣ u := by
    have h : 2 ∣ m.gcd u := by omega
    exact ⟨h.trans (Nat.gcd_dvd_left _ _),h.trans (Nat.gcd_dvd_right _ _)⟩
  obtain ⟨dm,da⟩ := two r.shape ne
  constructor
  · by_contra h
    have db := (two r.turn.shape h).2
    exact (Nat.prime_two.coprime_iff_not_dvd.mp (r.sep dm da)) db
  by_contra h
  have dc := (two r.turn.turn.shape h).2
  exact (Nat.prime_two.coprime_iff_not_dvd.mp (r.turn.turn.swap.sep dm da)) dc

lemma capacity (u : m.Coprime a) (v : m.Coprime b)
    (s : m.gcd c = 1 ∨ m.gcd c = 2 ∨ m.gcd c = 4) :
    cost 6 m a + cost 6 m b + cost 6 m c ≤ m+4 := by
  unfold cost slots
  rw [u.gcd_eq_one,v.gcd_eq_one]
  rcases s with h|h|h <;> rw [h] <;> omega

lemma Reduced.budget (r : Reduced m a b c) :
    cost 6 m a + cost 6 m b + cost 6 m c ≤ m+4 := by
  by_cases a1 : m.gcd a = 1
  · by_cases b1 : m.gcd b = 1
    · exact capacity a1 b1 r.turn.turn.shape
    obtain ⟨c1,_⟩ := r.turn.units b1
    have := capacity a1 c1 r.turn.shape
    omega
  obtain ⟨b1,c1⟩ := r.units a1
  have := capacity b1 c1 r.shape
  omega

end RunnerSix
end


-- Overlap.lean
section
namespace RunnerSix
open Finset OMA.S_barely_lonely_runners_sum_triple

def bucket (m v i : ℕ) := (i*v%m)*6/m

variable {m a b c : ℕ}

lemma bucketSmall (pm : 0 < m) (v i : ℕ) : bucket m v i < 6 := by
  apply (Nat.div_lt_iff_lt_mul pm).mpr
  rw [mul_comm 6]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ pm) (by decide)

lemma close (v : ℕ) {i j : ℕ} (ij : j ≤ i) (im : i < m)
    (same : bucket m v i = bucket m v j) : i-j ∈ bad m v 0 := by
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  let k : ℤ := ↑(i*v/m : ℕ) - ↑(j*v/m : ℕ)
  have pm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have dec (l : ℕ) : ((l*v%m : ℕ) : ℝ) + (m : ℝ)*((l*v/m : ℕ) : ℝ) = l*(v : ℝ) := by
    exact_mod_cast Nat.mod_add_div (l*v) m
  have near (l : ℕ) : (bucket m v l : ℝ)*m ≤ ((l*v%m : ℕ) : ℝ)*6 ∧
      ((l*v%m : ℕ) : ℝ)*6 < ((bucket m v l : ℝ)+1)*m := by
    constructor
    · exact_mod_cast Nat.div_mul_le_self ((l*v%m)*6) m
    · rw [mul_comm ((bucket m v l : ℝ)+1)]
      exact_mod_cast Nat.lt_mul_div_succ ((l*v%m)*6) (by omega : 0 < m)
  have li := near i
  rw [same] at li
  have lj := near j
  apply lt_of_le_of_lt (round_le _ k)
  unfold k
  rw [Nat.cast_sub ij]
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rw [abs_lt]
  constructor <;> field_simp <;> linarith [dec i,dec j]

lemma overlap (big : 108 < m) (a b : ℕ) : 3 < (bad m a 0 ∩ bad m b 0).card := by
  let f : ℕ → Fin 6 × Fin 6 := fun i =>
    (⟨bucket m a i,bucketSmall (by omega) a i⟩,⟨bucket m b i,bucketSmall (by omega) b i⟩)
  obtain ⟨p,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := range 109) (t := univ) (f := f) (n := 3) (fun _ _ => mem_univ _) (by simp)
  let U := (range 109).filter (fun i => f i = p)
  obtain ⟨j,mj,lo⟩ := U.exists_min_image id (card_pos.mp (lt_trans (by decide) many))
  apply many.trans_le
  apply card_le_card_of_injOn (fun i => i-j)
  · intro i hi
    have ij : j ≤ i := lo i hi
    have im := mem_range.mp (mem_filter.mp hi).1
    have eq : f i = f j := (mem_filter.mp hi).2.trans (mem_filter.mp mj).2.symm
    exact mem_inter.mpr ⟨close a ij (by omega) (congrArg (fun t => t.1.val) eq),
      close b ij (by omega) (congrArg (fun t => t.2.val) eq)⟩
  intro i hi k hk eq
  have ji : j ≤ i := lo _ hi
  have jk : j ≤ k := lo _ hk
  dsimp at eq
  omega

lemma Reduced.bound (r : Reduced m a b c) : m ≤ 108 := by
  by_contra! big
  have pm := r.pos
  have sub : range m ⊆ bad m a 0 ∪ bad m b 0 ∪ bad m c 0 := by
    intro j hj
    by_contra no
    simp only [mem_union,not_or] at no
    exact r.fails _ (shift (dvd_refl m) pm (show Axis m 0 from ⟨0,by simp⟩) j)
      (avoid _ _ _ _ hj no.1.1) (avoid _ _ _ _ hj no.1.2) (avoid _ _ _ _ hj no.2)
  have u := card_le_card sub
  rw [card_range] at u
  have o := overlap big a b
  have v : 0 < ((bad m a 0 ∪ bad m b 0) ∩ bad m c 0).card :=
    card_pos.mpr ⟨0,mem_inter.mpr ⟨mem_union_left _ (zeroBad pm a),zeroBad pm c⟩⟩
  have eq := card_union_add_card_inter (bad m a 0) (bad m b 0)
  have eq' := card_union_add_card_inter (bad m a 0 ∪ bad m b 0) (bad m c 0)
  have h1 := badCard pm a 0
  have h2 := badCard pm b 0
  have h3 := badCard pm c 0
  have total := r.budget
  omega

end RunnerSix
end


-- Classify.lean
section
namespace RunnerSix
open RunnerSieve RunnerFour OMA.S_barely_lonely_runners_sum_triple

variable {m a b c q v x : ℕ} {u : ℤ}

lemma reach (pq : 0 < q) (h : Rep q u v x) {j : ℕ} (ok : safe q x j) :
    1/6 ≤ nearestIntDist (v * ((j : ℝ)*u/q)) := by
  obtain ⟨w,sw,e⟩ := h
  simp only [safe,mul_comm x j,Bool.and_eq_true,decide_eq_true_eq] at ok
  let r := j*x%q
  have er : (r : ℤ) ≡ (j : ℤ)*(u*w) [ZMOD q] := by
    apply Int.ModEq.trans _ (e.mul_left _)
    rw [← Nat.cast_mul]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  obtain ⟨k,hk⟩ := er.dvd
  have eq : (j : ℝ)*(u*w)-r = q*k := by exact_mod_cast hk
  have p : (0 : ℝ) < q := by exact_mod_cast pq
  have l : (q : ℝ) ≤ 6*r := by exact_mod_cast ok.1
  have g : (6 : ℝ)*r ≤ 5*q := by exact_mod_cast ok.2
  have mid : 1/6 ≤ nearestIntDist ((r : ℝ)/q) := by
    let m := round ((r : ℝ)/q)
    change 1/6 ≤ |(r : ℝ)/q-(m : ℝ)|
    rcases le_or_gt m 0 with low|high
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast low
      apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le,le_div_iff₀ p]
      nlinarith
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    apply le_trans _ (neg_le_abs _)
    rw [neg_sub,le_sub_comm,div_le_iff₀ p]
    nlinarith
  rcases sw with rfl | rfl
  · apply RunnerGrid.signedTransfer mid k
    left
    push_cast at eq
    field_simp
    linarith
  apply RunnerGrid.signedTransfer mid (-k)
  right
  push_cast at eq ⊢
  field_simp
  linarith


def Pattern (m : ℕ) := m = 7 ∨ m = 8 ∨ m = 13

def SumMod (m a b c : ℕ) :=
  ∃ i j k : ℤ, Signed a i ∧ Signed b j ∧ Signed c k ∧ (m : ℤ) ∣ i+j+k

lemma SumMod.turn (h : SumMod m a b c) : SumMod m b c a := by
  obtain ⟨i,j,k,si,sj,sk,d⟩ := h
  exact ⟨j,k,i,sj,sk,si,by rwa [show j+k+i = i+j+k by ring]⟩

lemma toSum {y z : ℕ} (ia : (a : ℤ)*u ≡ 1 [ZMOD m])
    (rb : Rep m u b y) (rc : Rep m u c z) (t : triple m 1 y z) : SumMod m a b c := by
  obtain ⟨j,sj,ej⟩ := rb
  obtain ⟨k,sk,ek⟩ := rc
  have hi : (a : ℤ)*(↑(1 : ℕ)) ≡ a [ZMOD m] := by simp
  have back {r t : ℤ} (e : r ≡ u*t [ZMOD m]) : (a : ℤ)*r ≡ t [ZMOD m] := by
    apply (e.mul_left _).trans
    rw [← mul_assoc]
    simpa only [one_mul] using ia.mul_right t
  have hj := back ej
  have hk := back ek
  simp only [triple,Bool.or_eq_true,beq_iff_eq] at t
  rcases t with ((h|h)|h)|h
  · have w := hi.add hj
    rw [← mul_add,← Nat.cast_add,h] at w
    exact ⟨a,j,-k,Or.inl rfl,sj,by unfold Signed at *; omega,by
      rw [← sub_eq_add_neg]; exact (hk.symm.trans w).dvd⟩
  · have w := hj.add hk
    rw [← mul_add,← Nat.cast_add,h] at w
    exact ⟨-(a : ℤ),j,k,Or.inr rfl,sj,sk,by
      rw [show -(a : ℤ)+j+k = j+k-a by ring]; exact (hi.symm.trans w).dvd⟩
  · have w := hk.add hi
    rw [← mul_add,← Nat.cast_add,h] at w
    exact ⟨a,-j,k,Or.inl rfl,by unfold Signed at *; omega,sk,by
      rw [show (a : ℤ)+ -j+k = k+a-j by ring]; exact (hj.symm.trans w).dvd⟩
  have w := (hi.add hj).add hk
  rw [← mul_add,← mul_add,← Nat.cast_add,← Nat.cast_add,h] at w
  have dv := dvd_add w.dvd (dvd_mul_left (m : ℤ) (a : ℤ))
  rw [sub_add_cancel] at dv
  exact ⟨a,j,k,Or.inl rfl,sj,sk,dv⟩

lemma Reduced.unit (r : Reduced m a b c) (cop : m.Coprime a) :
    Pattern m ∧ SumMod m a b c := by
  obtain ⟨u,ia⟩ := inverse cop
  have ra : Rep m u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm]; exact ia.symm⟩
  obtain ⟨y,py,ly,rb⟩ := first r.pos r.nb ia
  obtain ⟨z,pz,lz,rc⟩ := first r.pos r.nc ia
  rcases small r.pos r.bound py (by omega) pz (by omega) with ⟨j,ha,hb,hc⟩|⟨t,p⟩
  · exfalso
    have h : Axis m ((j : ℝ)*u/m) := by
      refine ⟨j*u,?_⟩
      have pm : (0 : ℝ) < m := by exact_mod_cast r.pos
      push_cast
      field_simp
    exact r.fails _ h (reach r.pos ra ha) (reach r.pos rb hb) (reach r.pos rc hc)
  exact ⟨p,toSum ia rb rc t⟩

theorem Reduced.classify (r : Reduced m a b c) :
    Pattern m ∧ SumMod m a b c := by
  by_cases h : m.gcd a = 1
  · exact r.unit h
  obtain ⟨p,rel⟩ := r.turn.unit (r.units h).1
  exact ⟨p,rel.turn.turn⟩

end RunnerSix
end


-- Descent.lean
section
namespace RunnerSix
open RunnerFour

variable {g m a b c : ℕ}

lemma Fails.down (h : Fails (g*m) (g*a) (g*b) (g*c)) (pg : 0 < g) :
    Fails m a b c := by
  intro t ht ha hb hc
  have pp : (0 : ℝ) < g := by exact_mod_cast pg
  have cancel (v : ℕ) : ((g*v : ℕ) : ℝ)*(t/g) = v*t := by
    push_cast
    field_simp
  apply h (t/g)
  · rwa [Axis,cancel]
  · rwa [OK,cancel]
  · rwa [OK,cancel]
  rwa [OK,cancel]

lemma SumMod.up (h : SumMod m a b c) (g : ℕ) : SumMod (g*m) (g*a) (g*b) (g*c) := by
  obtain ⟨i,j,k,si,sj,sk,d⟩ := h
  have signed {x : ℕ} {u : ℤ} (s : Signed x u) : Signed (g*x) (g*u) := by
    rcases s with rfl|rfl
    · exact Or.inl (Nat.cast_mul _ _).symm
    exact Or.inr (by push_cast; ring)
  refine ⟨_,_,_,signed si,signed sj,signed sk,?_⟩
  rw [← mul_add,← mul_add,Nat.cast_mul]
  exact mul_dvd_mul_left _ d

def Obstruction (m a b c : ℕ) : Prop :=
  SumMod m a b c ∧ ∃ g p : ℕ, Pattern p ∧ m = g*p ∧ g ∣ a ∧ g ∣ b ∧ g ∣ c

theorem cyclicThree (pm : 0 < m) (na : ¬ m ∣ a) (nb : ¬ m ∣ b) (nc : ¬ m ∣ c)
    (h : Fails m a b c) : Obstruction m a b c := by
  induction m using Nat.strong_induction_on generalizing a b c with
  | h m ih =>
    by_cases prim : ∀ d : ℕ, d ∣ m → d ∣ a → d ∣ b → d ∣ c → d = 1
    · have r : Reduced m a b c := ⟨pm,na,nb,nc,prim,h⟩
      obtain ⟨p,rel⟩ := r.classify
      exact ⟨rel,1,m,p,by simp,one_dvd _,one_dvd _,one_dvd _⟩
    push Not at prim
    obtain ⟨d,⟨l,rfl⟩,⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩,ne⟩ := prim
    have pd := Nat.pos_of_mul_pos_right pm
    have pl := Nat.pos_of_mul_pos_left pm
    have less : l < d*l := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) pl
    obtain ⟨rel,g,p,pat,eq,gx,gy,gz⟩ := ih l less pl
      (fun div => na (Nat.mul_dvd_mul_left d div))
      (fun div => nb (Nat.mul_dvd_mul_left d div))
      (fun div => nc (Nat.mul_dvd_mul_left d div)) (h.down pd)
    exact ⟨rel.up d,d*g,p,pat,by rw [eq,mul_assoc],Nat.mul_dvd_mul_left d gx,
      Nat.mul_dvd_mul_left d gy,Nat.mul_dvd_mul_left d gz⟩

end RunnerSix
end


-- Collision.lean
section
namespace RunnerSix
open RunnerShift Finset OMA.S_barely_lonely_runners_sum_triple

variable {a b c x y z m : ℕ}

/-- Two exceptional speeds are locked up to sign whenever their sum or
difference is divisible by the denominator. -/
def Lock (d x y : ℕ) : Prop := d ∣ x+y ∨ (d : ℤ) ∣ (x : ℤ)-y

lemma Lock.move {t : ℝ} {d : ℕ} (link : Lock d x y) (atGrid : Axis d t)
    (hx : OK x t) : OK y t := by
  obtain ⟨i,hi⟩ := atGrid
  rcases link with ⟨k,hk⟩|⟨k,hk⟩
  · have eq : (x : ℝ) + y = d*k := by exact_mod_cast hk
    apply RunnerGrid.signedTransfer hx (i*k)
    right
    push_cast
    linear_combination t*eq + k*hi
  have eq : (x : ℝ) - y = d*k := by exact_mod_cast hk
  apply RunnerGrid.signedTransfer hx (-(i*k))
  left
  push_cast
  linear_combination -t*eq - k*hi

lemma twoExceptions (nx : ¬3 ∣ x) (nz : ¬3 ∣ z) (t : ℝ) :
    ∃ j : ℕ, OK x (t+(j : ℝ)/3) ∧ OK z (t+(j : ℝ)/3) := by
  have budget (v : ℕ) (h : ¬3 ∣ v) : (bad 3 v t).card ≤ 1 := by
    apply (badCard (by decide) v t).trans
    have cop := Nat.prime_three.coprime_iff_not_dvd.mpr h
    rw [cost,cop.gcd_eq_one]
    decide
  have sub := (card_union_le (bad 3 x t) (bad 3 z t)).trans (Nat.add_le_add (budget x nx) (budget z nz))
  obtain ⟨j,hj,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (bad 3 x t ∪ bad 3 z t).card < (range 3).card by rw [card_range]; omega)
  refine ⟨j,?_,?_⟩
  · simpa using avoid _ _ _ _ hj (fun h => out (mem_union_left _ h))
  simpa using avoid _ _ _ _ hj (fun h => out (mem_union_right _ h))

def Six (a b c x y z : ℕ) : Finset ℕ := {3*a,3*b,3*c,x,y,z}

lemma collision (nx : ¬3 ∣ x) (nz : ¬3 ∣ z) (link : Lock (3*m) x y)
    (pos : ∀ v ∈ Six a b c x y z, 0 < v)
    (no : ¬Labels 6 (Six a b c x y z)) : Fails m a b c := by
  intro t ht ha hb hc
  obtain ⟨j,hx,hz⟩ := twoExceptions nx nz (t/3)
  let u := t/3+(j : ℝ)/3
  have g : Axis (3*m) u := by
    obtain ⟨i,h⟩ := ht
    refine ⟨i+m*j,?_⟩
    unfold u
    push_cast
    linarith
  have hy := link.move g hx
  have core (v : ℕ) (h : OK v t) : OK (3*v) u := by
    apply RunnerGrid.signedTransfer h (v*j)
    left
    unfold u
    push_cast
    ring
  apply no
  apply fromTime (by decide) pos u
  intro v hv
  norm_num
  simp only [Six,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact core a ha
  · exact core b hb
  · exact core c hc
  · exact hx
  · exact hy
  exact hz

theorem necessary (pm : 0 < m) (nx : ¬3 ∣ x) (nz : ¬3 ∣ z)
    (link : Lock (3*m) x y) (pos : ∀ v ∈ Six a b c x y z, 0 < v)
    (no : ¬Labels 6 (Six a b c x y z)) :
    m ∣ a ∨ m ∣ b ∨ m ∣ c ∨ Obstruction m a b c := by
  by_cases na : m ∣ a
  · exact Or.inl na
  by_cases nb : m ∣ b
  · exact Or.inr (Or.inl nb)
  by_cases nc : m ∣ c
  · exact Or.inr (Or.inr (Or.inl nc))
  exact Or.inr (Or.inr (Or.inr (cyclicThree pm na nb nc (collision nx nz link pos no))))

end RunnerSix
end


-- Boundary.lean
section
namespace RunnerSix
open RunnerShift Finset OMA.S_barely_lonely_runners_sum_triple

variable {x y z a b c : ℕ}

lemma midpoint {t : ℝ} (mid : ∃ k : ℤ, x*t = k + (1:ℝ)/2) (j : ℕ) :
    OK x (t/3+(j : ℝ)/3) := by
  obtain ⟨k,hk⟩ := mid
  let r := round ((x : ℝ)*(t/3+(j : ℝ)/3))
  change 1/6 ≤ |(x : ℝ)*(t/3+(j : ℝ)/3)-r|
  rcases le_or_gt (3*r) (k+x*j) with l|l
  · have u : 3*(r : ℝ) ≤ k+(x : ℝ)*j := by exact_mod_cast l
    exact le_trans (by linarith) (le_abs_self _)
  have u : (k : ℝ)+(x : ℝ)*j+1 ≤ 3*r := by
    exact_mod_cast (show k+(x : ℤ)*j+1 ≤ 3*r by omega)
  exact le_trans (by linarith) (neg_le_abs _)

lemma midBlocked (ny : ¬3 ∣ y) (nz : ¬3 ∣ z)
    (pos : ∀ v ∈ Six a b c x y z, 0 < v)
    (no : ¬Labels 6 (Six a b c x y z))
    (t : ℝ) (mid : ∃ k : ℤ, x*t = k + (1:ℝ)/2)
    (ha : OK a t) (hb : OK b t) (hc : OK c t) : False := by
  obtain ⟨j,hy,hz⟩ := twoExceptions ny nz (t/3)
  let u := t/3+(j : ℝ)/3
  have core (v : ℕ) (h : OK v t) : OK (3*v) u := by
    apply RunnerGrid.signedTransfer h (v*j)
    left
    unfold u
    push_cast
    ring
  apply no
  apply fromTime (by decide) pos u
  intro v hv
  norm_num
  simp only [Six,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact core a ha
  · exact core b hb
  · exact core c hc
  · exact midpoint mid j
  · exact hy
  exact hz

theorem height (ny : ¬3 ∣ y) (nz : ¬3 ∣ z)
    (pos : ∀ v ∈ Six a b c x y z, 0 < v)
    (no : ¬Labels 6 (Six a b c x y z)) : x < 6 * max a (max b c) := by
  by_contra! large
  let A : Finset ℕ := {a,b,c}
  have pa : ∀ v ∈ A, 0 < v := by
    intro v hv
    have mem : 3*v ∈ Six a b c x y z := by
      simp only [A,mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [Six]
    exact Nat.pos_of_mul_pos_left (pos _ mem)
  have size : A.card ≤ 3 := by
    apply le_trans (card_insert_le _ _)
    have h := card_insert_le b ({c} : Finset ℕ)
    rw [card_singleton] at h
    omega
  obtain ⟨s,h⟩ := RunnerGrid.few A size pa
  let k := round ((x : ℝ)*s-1/2)
  let t := ((k : ℝ)+1/2)/x
  have px : (0 : ℝ) < x := by exact_mod_cast pos x (by simp [Six])
  have good (v : ℕ) (hv : v ∈ A) : OK v t := by
    have lim : (6 : ℝ)*v ≤ x := by
      have le : v ≤ max a (max b c) := by
        simp only [A,mem_insert,mem_singleton] at hv
        omega
      exact_mod_cast (Nat.mul_le_mul_left 6 le).trans large
    have sm : nearestIntDist ((v : ℝ)*(s-t)) ≤ 1/4-1/6 := by
      apply le_trans (round_le _ 0)
      rw [Int.cast_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have e : s-t = (x*s-1/2-(k : ℝ))/x := by unfold t; field_simp; ring
      rw [e,abs_div,abs_of_pos px]
      apply le_trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (abs_sub_round _) px.le) (Nat.cast_nonneg _))
      field_simp
      linarith
    have near := (stable (h v hv) sm).2
    rwa [show (v : ℝ)*s-v*(s-t) = v*t by ring] at near
  exact midBlocked ny nz pos no t ⟨k,by unfold t; field_simp⟩
    (good a (by simp [A])) (good b (by simp [A])) (good c (by simp [A]))

end RunnerSix
end


-- ThreeGrid.lean
section
/-! At the weaker threshold 1/8 the three nonzero residue classes
always have a simultaneous good time. At 1/7 only order eight remains.
Support for Yi, Gill, Kim and Bu, arXiv:2610.40694v3, Conjecture 1.20. -/
namespace RunnerSix
open Finset RunnerShift OMA.S_barely_lonely_runners_sum_triple

def SafeAt (n v : ℕ) (t : ℝ) := 1/(n : ℝ) ≤ nearestIntDist (v*t)

def admits (x j : ℕ) := decide (2 ≤ x*j%13) && decide (x*j%13 ≤ 11)

lemma thirteenTest : ∀ x y z : Fin 13, x.val ≠ 0 → y.val ≠ 0 → z.val ≠ 0 →
    ∃ j : Fin 5, admits x j ∧ admits y j ∧ admits z j := by
  set_option maxRecDepth 4096 in
    set_option maxHeartbeats 2000000 in
      unfold admits
      decide +kernel

variable {m a b c n d g p : ℕ}

lemma thirteenSafe {v j : ℕ} (h : admits (v%13) j) :
    SafeAt 7 v ((j : ℝ)/13) := by
  simp only [admits,Bool.and_eq_true,decide_eq_true_eq,Nat.mod_mul_mod] at h
  let k := round ((v : ℝ)*(j/13 : ℝ))
  have dist : 2 ≤ |(v : ℤ)*j-13*k| := by
    have e : (v : ℤ)*j % 13 = ((v*j%13 : ℕ) : ℤ) := by
      rw [Int.natCast_emod, Nat.cast_mul]; norm_num
    rw [le_abs]
    omega
  have r : (2 : ℝ) ≤ |(v : ℝ)*j-13*k| := by exact_mod_cast dist
  change 1 / ((7 : ℕ) : ℝ) ≤ |(v : ℝ)*(j/13 : ℝ)-k|
  rw [show (v : ℝ)*(j/13 : ℝ)-k = (v*j-13*(k : ℝ))/13 by ring,abs_div]
  norm_num
  linarith

lemma SafeAt.weaken {t : ℝ} (h : SafeAt m a t) (pm : 0 < m) (le : m ≤ n) :
    SafeAt n a t :=
  (one_div_le_one_div_of_le (by exact_mod_cast pm : (0 : ℝ) < m)
    (by exact_mod_cast le : (m : ℝ) ≤ n)).trans h

def TripleTime (n m a b c : ℕ) :=
  ∃ t, Axis m t ∧ SafeAt n a t ∧ SafeAt n b t ∧ SafeAt n c t

lemma smallOrder (pp : 0 < p) (lim : p ≤ n ∨ (p = 13 ∧ 7 ≤ n))
    (na : ¬p ∣ a) (nb : ¬p ∣ b) (nc : ¬p ∣ c) : TripleTime n p a b c := by
  rcases lim with le|⟨rfl,le⟩
  · have safe (v : ℕ) (h : ¬p ∣ v) : SafeAt n v (1/(p : ℝ)) := by
      apply SafeAt.weaken (m := p) _ pp le
      simpa [SafeAt,div_eq_mul_inv] using fraction pp h
    have pos : (0 : ℝ) < p := by exact_mod_cast pp
    exact ⟨_,⟨1,by push_cast; field_simp⟩,safe a na,safe b nb,safe c nc⟩
  obtain ⟨j,ja,jb,jc⟩ := thirteenTest ⟨a%13,by omega⟩ ⟨b%13,by omega⟩
    ⟨c%13,by omega⟩ (by simpa [Nat.dvd_iff_mod_eq_zero] using na)
    (by simpa [Nat.dvd_iff_mod_eq_zero] using nb)
    (by simpa [Nat.dvd_iff_mod_eq_zero] using nc)
  exact ⟨(j.val : ℝ)/13,⟨j.val,by push_cast; ring⟩,
    (thirteenSafe ja).weaken (by decide) le,(thirteenSafe jb).weaken (by decide) le,
    (thirteenSafe jc).weaken (by decide) le⟩

lemma TripleTime.scale (h : TripleTime n p a b c) (pg : 0 < g) :
    TripleTime n (g*p) (g*a) (g*b) (g*c) := by
  obtain ⟨t,ht,ha,hb,hc⟩ := h
  have pos : (0 : ℝ) < g := by exact_mod_cast pg
  have cancel (v : ℕ) : ((g*v : ℕ) : ℝ)*(t/g) = v*t := by push_cast; field_simp
  exact ⟨t/g,by rwa [Axis,cancel],by rwa [SafeAt,cancel],by rwa [SafeAt,cancel],
    by rwa [SafeAt,cancel]⟩

def Exceptional (n m a b c : ℕ) :=
  SumMod m a b c ∧ ∃ g p : ℕ, Pattern p ∧ n < p ∧ (p = 13 → n = 6) ∧
    m = g*p ∧ g ∣ a ∧ g ∣ b ∧ g ∣ c

theorem threeGrid (hn : 6 ≤ n) (pm : 0 < m)
    (na : ¬ m ∣ a) (nb : ¬ m ∣ b) (nc : ¬ m ∣ c)
    (no : ¬ TripleTime n m a b c) : Exceptional n m a b c := by
  have f : Fails m a b c := by
    intro t ht ha hb hc
    have lift (v : ℕ) (h : OK v t) : SafeAt n v t :=
      SafeAt.weaken (m := 6) (by simpa [SafeAt,OK] using h) (by decide) hn
    exact no ⟨t,ht,lift a ha,lift b hb,lift c hc⟩
  obtain ⟨s,g,p,pat,rfl,⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ := cyclicThree pm na nb nc f
  have lim : ¬ (p ≤ n ∨ (p = 13 ∧ 7 ≤ n)) := by
    intro l
    apply no
    exact (smallOrder (Nat.pos_of_mul_pos_left pm) l
      (fun e => na (Nat.mul_dvd_mul_left g e)) (fun e => nb (Nat.mul_dvd_mul_left g e))
      (fun e => nc (Nat.mul_dvd_mul_left g e))).scale (Nat.pos_of_mul_pos_right pm)
  exact ⟨s,g,p,pat,by omega,by omega,rfl,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

theorem eighth (pm : 0 < m) (na : ¬m ∣ a) (nb : ¬m ∣ b) (nc : ¬m ∣ c) :
    TripleTime 8 m a b c := by
  by_contra h
  obtain ⟨_,_,p,pat,lt,exc,_⟩ := threeGrid (by decide) pm na nb nc h
  unfold Pattern at pat
  omega

end RunnerSix
end
namespace RunnerPair.Short
open RunnerDouble RunnerQuarter RunnerShift RunnerFour RunnerGrid RunnerPlane Finset
open RunnerSieve (Rep)
open OMA.S_barely_lonely_runners_sum_triple
variable {V : Finset ℕ} {w : ℕ → ℤ} {a b c d q v x y z k j : ℕ} {u : ℤ}

lemma back {q v : ℕ} {h : ℤ} {k : ℤ} {s t : ℝ} (pq : 0 < q)
    {w : ℤ} (rep : w = (h : ℤ)*v-k*q) (small : 30*|w| < q)
    (ok : Fit (v*t+w*s)) :
    let r := t/5 + h*(round ((q : ℝ)*(s/5)) : ℝ)/q
    Clear (1/6) v r ∧ Clear (1/6) v (2*r) := by
  have qr : (0 : ℝ) < q := by exact_mod_cast pq
  have eq : (w : ℝ) = h*(v : ℝ)-k*q := by exact_mod_cast rep
  have g (u : ℤ) (l : 15*|u| < q) := error (n := 6) (N := 15)
    (by decide) pq (by decide) (u := u) (by simpa using l) (s/5)
  let j := round ((q : ℝ)*(s/5))
  have a := g w (by omega)
  have b := g (2*w) (by rw [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)]; omega)
  simp only [Nat.cast_ofNat, show (6:ℝ)-1=5 by norm_num] at a b
  constructor
  · refine signedTransfer (stable ok.bounds.1 a).2 (k*j) (Or.inl ?_)
    push_cast
    rw [eq]
    unfold j
    field_simp
    ring
  refine signedTransfer (stable ok.bounds.2 b).2 (2*k*j) (Or.inl ?_)
  push_cast
  rw [eq]
  unfold j
  field_simp
  ring


structure Bad (V : Finset ℕ) : Prop where
  card : V.card = 4
  pos : ∀ v ∈ V, 0 < v
  no : ¬PairTimes 6 V

def Tiny (q : ℕ) (u : ℤ) (v : ℕ) (w : ℤ) :=
  (∃ k : ℤ, w = u*v-k*q) ∧ 30*|w| < q

theorem Bad.parallel (bad : Bad V) (pq : 0 < q)
    (all : ∀ v ∈ V, Tiny q u v (w v)) {a b : ℕ} (ma : a ∈ V) (mb : b ∈ V) :
    (a : ℤ)*w b = (b : ℤ)*w a := by
  by_contra ne
  let f : ℕ → Vec := fun v => (v,w v)
  have orig : On V f := ⟨1,0,fun v _ => by simp [L,f]⟩
  have det : D (f a) (f b) ≠ 0 := by simpa [D,f,sub_eq_zero,mul_comm] using ne
  obtain ⟨t,s,hfit⟩ := fourPlane bad.card bad.pos orig ma mb det
  apply bad.no
  refine ⟨t/5 + (u : ℝ)*(round ((q : ℝ)*(s/5)) : ℝ)/q,fun v hv => ?_⟩
  have good : Fit (v*t+w v*s) := by simpa [L,f] using hfit v hv
  obtain ⟨⟨l,hl⟩,small⟩ := all v hv
  norm_num only [Nat.cast_ofNat]
  exact back pq hl small good

lemma Tiny.unique (pq : 0 < q) {a : ℕ} {x y : ℤ}
    (l : Tiny q u a x) (r : Tiny q u a y) : x = y := by
  obtain ⟨⟨i,hi⟩,si⟩ := l
  obtain ⟨⟨j,hj⟩,sj⟩ := r
  have eq : x-y = (j-i)*q := by rw [hi,hj]; ring
  have := le_abs_self x
  have := neg_le_abs x
  have := le_abs_self y
  have := neg_le_abs y
  rcases lt_trichotomy j i with h|h|h
  · have := mul_le_mul_of_nonneg_right (show j-i ≤ -1 by omega) (Int.natCast_nonneg q)
    omega
  · rw [h] at hj; exact hi.trans hj.symm
  have := mul_le_mul_of_nonneg_right (show 1 ≤ j-i by omega) (Int.natCast_nonneg q)
  omega

lemma Bad.ratio (bad : Bad V) (pq : 0 < q)
    (small : ∀ v ∈ V, ∃ t, Tiny q u v t) {a : ℕ} (ma : a ∈ V)
    {x : ℤ} (hx : Tiny q u a x) {v : ℕ} (mv : v ∈ V) {y : ℤ} (hy : Tiny q u v y) :
    a*|y| = v*|x| := by
  choose! w hw using small
  have h := bad.parallel pq hw ma mv
  rw [Tiny.unique pq (hw _ ma) hx,Tiny.unique pq (hw _ mv) hy] at h
  simpa only [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] using congrArg abs h

lemma tinyFold (pq : 0 < q) (h : Rep q u v x) (le : 30 * folded q k x < q) :
    ∃ t : ℤ, Tiny q (u*k) v t ∧ |t| = (folded q k x : ℤ) := by
  obtain ⟨t,sg,rep⟩ := foldRep (k := k) h pq
  obtain ⟨i,hi⟩ := rep.dvd
  have l : (30 : ℤ)*folded q k x < q := by exact_mod_cast le
  rcases sg with rfl|rfl
  · refine ⟨folded q k x,⟨⟨i,?_⟩,by simpa⟩,by simp⟩
    linear_combination -hi
  refine ⟨-(folded q k x : ℤ),⟨⟨-i,?_⟩,by simpa⟩,by simp⟩
  linear_combination hi


end RunnerPair.Short
namespace RunnerPair.Short
open RunnerDouble RunnerQuarter RunnerShift RunnerFour Finset
open RunnerSieve (Rep)
variable {V : Finset ℕ} {a b c d q v x y z k j : ℕ} {u : ℤ}

lemma cardFour (f : Four V a b c d) : V.card = 4 := by
  have eq : V = {a,b,c,d} := by
    ext v
    simp only [mem_insert,mem_singleton]
    exact ⟨f.cover v,by
      rintro (rfl|rfl|rfl|rfl)
      · exact f.ma
      · exact f.mb
      · exact f.mc
      exact f.md⟩
  rw [eq]
  simp [f.ab,f.ac,f.ad,f.bc,f.bd,f.cd]

lemma done (f : Four V a b c d) (pq : 0 < q) (inv : (a : ℤ)*u ≡ 1 [ZMOD q])
    (rb : Rep q u b x) (rc : Rep q u c y) (rd : Rep q u d z)
    (ok : stop q x y z k) : PairTimes 6 V := by
  simp only [stop,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨pk,sk⟩,sx⟩,sy⟩,sz⟩,h⟩ := ok
  by_cases yes : PairTimes 6 V
  · exact yes
  have bad : Bad V := ⟨cardFour f,f.pos,yes⟩
  have ra : Rep q u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm]; exact inv.symm⟩
  have ek : folded q k 1 = k := by
    simp only [folded,mul_one,Nat.mod_eq_of_lt (show k < q by omega)]
    omega
  have small : ∀ v ∈ V, ∃ t, Tiny q (u*k) v t := by
    intro v mv
    rcases f.cover v mv with rfl|rfl|rfl|rfl
    · exact (tinyFold (k := k) pq ra (by rwa [ek])).imp fun _ l => l.1
    · exact (tinyFold pq rb sx).imp fun _ l => l.1
    · exact (tinyFold pq rc sy).imp fun _ l => l.1
    exact (tinyFold pq rd sz).imp fun _ l => l.1
  obtain ⟨t,ht,at'⟩ := tinyFold (k := k) pq ra (by rwa [ek])
  have ratio' {v i : ℕ} (mv : v ∈ V) (hv : Rep q u v i) (le : 30*folded q k i < q) :
      a * folded q k i = k*v := by
    obtain ⟨w,hw,ew⟩ := tinyFold pq hv le
    have eq := bad.ratio pq small f.ma ht mv hw
    rw [ew,at',ek,mul_comm (v : ℤ)] at eq
    exact_mod_cast eq
  have ea := Nat.mul_comm a k
  have eb := ratio' f.mb rb sx
  have ec := ratio' f.mc rc sy
  have ed := ratio' f.md rd sz
  rw [noRel f.free pk f.ma f.mb f.mc f.ab f.ac f.bc ea eb ec,
    noRel f.free pk f.ma f.mb f.md f.ab f.ad f.bd ea eb ed,
    noRel f.free pk f.ma f.mc f.md f.ac f.ad f.cd ea ec ed,
    noRel f.free pk f.mb f.mc f.md f.bc f.bd f.cd eb ec ed] at h
  simp only [Bool.false_or,Bool.or_eq_true] at h
  have any : ∃ i, win 48 k (folded q k x) (folded q k y) (folded q k z) i :=
    h.elim (fun ok => ⟨10,ok⟩) (fun ok => ⟨2,ok⟩)
  obtain ⟨j,h⟩ := any
  simp only [win,Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := h
  have pa := f.pos _ f.ma
  refine ⟨(k : ℝ)*(j/48)/a,fun v hv => ?_⟩
  norm_num only [Nat.cast_ofNat]
  rcases f.cover v hv with rfl|rfl|rfl|rfl
  · exact rescale pa ea ha
  · exact rescale pa eb hb
  · exact rescale pa ec hc
  exact rescale pa ed hd


end RunnerPair.Short
namespace RunnerPair.Short
open RunnerDouble RunnerQuarter RunnerShift RunnerFour Finset
open RunnerSieve (Rep)
variable {V : Finset ℕ} {a b c d q v x y z k j n : ℕ} {u : ℤ}

lemma get {p : ℕ → Bool} (h : found p n) : ∃ i, p i := by
  induction n with
  | zero => simp [found] at h
  | succ n ih =>
    rw [found,Bool.or_eq_true] at h
    exact h.elim (fun l => ⟨_,l⟩) ih

theorem solid (f : Four V a b c d) (pq : 0 < q)
    (sx : x ≤ q) (sy : y ≤ q) (sz : z ≤ q)
    (rb : Rep q u b x) (rc : Rep q u c y) (rd : Rep q u d z)
    (inv : (a : ℤ)*u ≡ 1 [ZMOD ↑(2^n*q : ℕ)]) (bound : 2^n*q ≤ 32768)
    (ok : good n q x y z) : PairTimes 6 V := by
  induction n generalizing q x y z with
  | zero => simp [good] at ok
  | succ n ih =>
    have hq : q ≤ 16384 := by
      have l := Nat.mul_le_mul_right q (show 2 ≤ 2^(n+1) by
        simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 1 ≤ n+1 by omega))
      omega
    have ia := inv.of_dvd (show (q : ℤ) ∣ ↑(2^(n+1)*q : ℕ) by exact_mod_cast dvd_mul_left q _)
    rw [good,Bool.or_eq_true,Bool.or_eq_true] at ok
    rcases ok with (direct|cut)|step
    · obtain ⟨j,h⟩ := success pq hq sx sy sz (bne_iff_ne.mp direct)
      exact f.hit pq ia rb rc rd h
    · obtain ⟨k,h⟩ := get cut
      exact done f pq ia rb rc rd h
    obtain ⟨i,si,bi,oi⟩ := liftOne step sx rb
    obtain ⟨j,sj,cj,oj⟩ := liftOne oi sy rc
    obtain ⟨l,sl,dl,ol⟩ := liftOne oj sz rd
    rw [pow_succ,mul_assoc] at inv bound
    exact ih (by omega) si sj sl bi cj dl inv bound ol

def Tests := ∀ p ∈ starts, trial p = true

lemma solveOdd (roots : Tests) (card : V.card = 4) (pos : ∀ v ∈ V, 0 < v)
    (free : Free V) (top : ∀ v ∈ V, v ≤ 27000) {a : ℕ} (ma : a ∈ V) (oa : ¬2 ∣ a) :
    PairTimes 6 V := by
  have lo : 0 < ∏ v ∈ V, v := prod_pos pos
  have hi : ∏ v ∈ V, v ≤ 27000^4 := by
    calc
      _ ≤ ∏ _v ∈ V, (27000 : ℕ) := prod_le_prod' top
      _ = 27000^4 := by rw [prod_const,card]
  obtain ⟨p,hp,nd⟩ := miss lo hi
  have prime : Nat.Prime p := (show ∀ i ∈ starts, Nat.Prime i by decide) p hp
  have nz (v : ℕ) (hv : v ∈ V) : ¬p ∣ v :=
    fun h => nd (h.trans (dvd_prod_of_mem (fun i => i) hv))
  have cop : (2^8*p).Coprime a := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr oa).pow_left _,
      prime.coprime_iff_not_dvd.mpr (nz a ma)⟩
  obtain ⟨u,inv⟩ := RunnerSieve.inverse cop
  have ia := inv.of_dvd (show (p : ℤ) ∣ ↑(2^8*p : ℕ) by exact_mod_cast dvd_mul_left p (2^8))
  have lift (v : ℕ) (hv : v ∈ V) := RunnerSieve.first prime.pos (nz v hv) ia
  choose! r hr using lift
  have sz : (V.erase a).card = 3 := by rw [card_erase_of_mem ma,card]
  obtain ⟨b,mb,c,mc,d,md,bc,bd,cd,xy,yz,all⟩ := orderThree (V.erase a) sz r
  simp only [mem_erase] at mb mc md
  have f : Four V a b c d := by
    refine ⟨free,pos,top,ma,mb.2,mc.2,md.2,?_,mb.1.symm,mc.1.symm,md.1.symm,bc,bd,cd⟩
    intro v hv
    exact or_iff_not_imp_left.mpr fun ne => all v (mem_erase.mpr ⟨ne,hv⟩)
  obtain ⟨lx,hx,rb⟩ := hr b mb.2
  obtain ⟨_,hy,rc⟩ := hr c mc.2
  obtain ⟨_,hz,rd⟩ := hr d md.2
  have tests := roots p hp
  rw [trial] at tests
  have ok := member (member (member tests (by omega : 0 < r d) (by omega)) (by omega : 0 < r c) yz) lx xy
  have bound := (show ∀ t ∈ starts, 2^8*t ≤ 32768 by decide +kernel) p hp
  exact solid f prime.pos (by omega) (by omega) (by omega) rb rc rd inv bound ok

theorem normalize (roots : Tests) (M : ℕ) (ub : M ≤ 27000) : BoundedPair M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro V card pos free top
    by_cases two : ∀ v ∈ V, 2 ∣ v
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < V.card by omega)
      have lo := (Nat.le_of_dvd (pos v hv) (two v hv)).trans (top v hv)
      apply contract (q := (M-1)*2) (h := M-1) (by omega) (by omega) le_rfl
        card pos free (fun v hv => (top v hv).trans (by omega)) _ (ih (M-1) (by omega) (by omega))
      exact fun v hv => Nat.mul_dvd_mul_left _ (two v hv)
    push Not at two
    obtain ⟨a,ma,oa⟩ := two
    exact solveOdd roots card pos free (fun v hv => (top v hv).trans ub) ma oa


theorem simultaneous (tests : Tests) (V : Finset ℕ) (card : V.card = 4)
    (pos : ∀ v ∈ V, 0 < v) (free : Free V) : PairTimes 6 V :=
  reduceFour (normalize tests _ le_rfl) V card pos free

end RunnerPair.Short
namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified3 : trial 3 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified5 : trial 5 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified29 : trial 29 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified41 : trial 41 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified47 : trial 47 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified53 : trial 53 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified59 : trial 59 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified61 : trial 61 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified67 : trial 67 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
abbrev verified71 : trial 71 := by decide +kernel
end RunnerPair.Short

namespace RunnerPair.Short
theorem allChecked : Tests := by
  intro p hp
  simp only [starts,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact verified3
  · exact verified5
  · exact verified17
  · exact verified29
  · exact verified41
  · exact verified47
  · exact verified53
  · exact verified59
  · exact verified61
  · exact verified67
  · exact verified71
  · exact verified73

theorem result (V : Finset ℕ) (card : V.card = 4)
    (pos : ∀ v ∈ V, 0 < v) (free : RunnerQuarter.Free V) : RunnerDouble.PairTimes 6 V :=
  simultaneous allChecked V card pos free

end RunnerPair.Short
namespace RunnerReturn
open RunnerPair (clear folded rel)

def win (q b c d e f j : Nat) : Bool :=
  clear q j 1 && clear q j b && clear q j c && clear q j d && clear q j e && clear q j f

def short (q b c d e f k : Nat) : Bool :=
  let r := folded q k b
  let s := folded q k c
  let t := folded q k d
  let v := folded q k e
  let w := folded q k f
  0 < k && 15*k ≤ q && 15*r ≤ q && 15*s ≤ q && 15*t ≤ q && 15*v ≤ q &&
    15*w ≤ q && (rel k t v || rel k v w || rel k s w || rel k r s)

def forks (p q x : Nat) (test : Nat → Nat → Bool) : Bool :=
  test x 0 && (x == q-x || test (q-x) 1) && (p == 2 || test (q+x) 2)

def test (q b c d e f j : Nat) :=
  if j < 4096 then win q b c d e f j else short q b c d e f (j-4096)

def steps : List Nat := [2,3,2,2,2,2,2]
end RunnerReturn
-- SixPlane.lean
section
/-! The six-row bound and its exact role in R2.H1. Support for
Yi, Gill, Kim and Bu, arXiv:2610.40694v3, Conjecture 1.20.
The small sizes are known in print. No classification is assumed.
Credit: @abishekraom. -/
namespace RunnerHex
open RunnerPlane RunnerDouble RunnerQuarter RunnerShift Finset
open OMA.R_barely_lonely_runners_sum_triple_R2

variable {V : Finset ℕ} {f : ℕ → Vec}

lemma fullSix (data : Six V f) (full : Full V f) (rank : Rank V f) : Aim V f := by
  by_cases live : ∀ v ∈ V, ¬Dim (f v)
  · exact bright data full live
  push Not at live
  obtain ⟨z,mz,hz⟩ := live
  by_contra no
  have thin : Thin V f := fun _ => threeOutside RunnerSieve.bounded data rank no
  by_cases rest : ∀ v ∈ V.erase z, ¬Dim (f v)
  · exact no (oneDark data mz hz thin rest rank)
  push Not at rest
  obtain ⟨w,mw,hw⟩ := rest
  obtain ⟨wz,m⟩ := mem_erase.mp mw
  exact no (twoDark RunnerSieve.bounded data rank thin mz m wz.symm hz hw)

theorem rankTwo (data : Six V f) {a b : ℕ} (ma : a ∈ V) (mb : b ∈ V)
    (indep : D (f a) (f b) ≠ 0) : Aim V f := by
  generalize measure : (D (f a) (f b)).natAbs = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases full : Full V f
    · by_cases rank : Rank V f
      · exact fullSix data full rank
      obtain ⟨g,forward,back,eq⟩ := dropFive rank ma mb
      have ne : D (g a) (g b) ≠ 0 := by omega
      have lt : (D (g a) (g b)).natAbs < n := by omega
      exact pull back (ih _ lt ⟨data.card,data.pos,data.free,forward.on data.orig⟩ ne rfl)
    obtain ⟨g,forward,back,eq⟩ := descendPlane full ma mb
    have ne : D (g a) (g b) ≠ 0 := by omega
    have lt : (D (g a) (g b)).natAbs < n := by omega
    exact pull back (ih _ lt ⟨data.card,data.pos,data.free,forward.on data.orig⟩ ne rfl)

theorem planesSix : Planes 6 := by
  intro V card pos free w zx zy
  obtain ⟨a,ma,za⟩ := zx
  obtain ⟨b,mb,nb⟩ := zy
  let f : ℕ → Vec := fun v => (v,w v)
  have orig : On V f := ⟨1,0,fun v _ => by simp [L,f]⟩
  have nz : D (f a) (f b) ≠ 0 := by
    simpa [D,f,za] using And.intro (pos a ma).ne' nb
  obtain ⟨s,t,h⟩ := rankTwo (f := f) ⟨card,pos,free,orig⟩ ma mb nz
  refine ⟨s,t,fun v hv => ?_⟩
  specialize h v hv
  norm_num [L,f] at h ⊢
  exact h

theorem six (base : Bounded 6 759375) (V : Finset ℕ) (card : V.card = 6)
    (pos : ∀ v ∈ V, 0 < v) (free : Free V) : Labels 6 V :=
  RunnerPlane.split (N := 15) (by decide) (by decide) (by decide) base planesSix V card pos free

def Seven := ∀ V : Finset ℕ, V.card = 7 → (∀ v ∈ V, 0 < v) → Free V → Labels 7 V

theorem child (base : Bounded 6 759375) (seven : Seven) : H1 := by
  apply RunnerSieve.remainingChild
  intro n lo hi V card pos free
  rcases (show n = 6 ∨ n = 7 by omega) with rfl|rfl
  · exact six base V card pos free
  exact seven V card pos free

end RunnerHex
end


-- ShortReturn.lean
section
/-! A small simultaneous return of the six speeds in a counterexample
is necessarily proportional to the original velocity. The rank-two
bound gives the missing margin for rounding an auxiliary phase. -/
namespace RunnerReturn
open RunnerPlane RunnerHex RunnerGrid RunnerQuarter RunnerShift Finset
open OMA.S_barely_lonely_runners_sum_triple

variable {V : Finset ℕ} {w : ℕ → ℤ} {q : ℕ} {u : ℤ}

structure Bad (V : Finset ℕ) : Prop where
  card : V.card = 6
  pos : ∀ v ∈ V, 0 < v
  free : Free V
  no : ¬Labels 6 V

def Tiny (q : ℕ) (u : ℤ) (v : ℕ) (w : ℤ) :=
  (∃ k : ℤ, w = u*v-k*q) ∧ 15*|w| ≤ q

lemma margin (pq : 0 < q) {v : ℕ} {z : ℤ} (h : Tiny q u v z) (s : ℝ) :
    nearestIntDist ((z : ℝ)*(s-round ((q : ℝ)*s)/q)) ≤ 1/5-1/6 := by
  have pos : (0 : ℝ) < q := by exact_mod_cast pq
  have b : 15*|(z : ℝ)| ≤ q := by exact_mod_cast h.2
  apply le_trans (round_le _ 0)
  rw [Int.cast_zero,sub_zero,show s - (round ((q : ℝ)*s) : ℝ)/q =
      ((q : ℝ)*s - (round ((q : ℝ)*s) : ℝ))/q by field_simp,
      abs_mul,abs_div,abs_of_pos pos]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (abs_sub_round ((q : ℝ)*s)) pos.le) (abs_nonneg _))
  field_simp
  linarith

theorem Bad.parallel (bad : Bad V) (pq : 0 < q)
    (all : ∀ v ∈ V, Tiny q u v (w v)) {a b : ℕ} (ma : a ∈ V) (mb : b ∈ V) :
    (a : ℤ)*w b = (b : ℤ)*w a := by
  by_contra ne
  let f : ℕ → Vec := fun v => (v,w v)
  have d : Six V f := ⟨bad.card,bad.pos,bad.free,1,0,fun v _ => by simp [f,L]⟩
  have det : D (f a) (f b) ≠ 0 := by simpa [D,f,sub_eq_zero,mul_comm] using ne
  obtain ⟨t,s,g⟩ := rankTwo d ma mb det
  let j := round ((q : ℝ)*s)
  apply bad.no
  apply fromTime (by decide) bad.pos (t+(u : ℝ)*j/q)
  intro v mv
  norm_num
  specialize g v mv
  simp only [L,f,Int.cast_natCast] at g
  have safe := (stable g (margin pq (all v mv) s)).2
  obtain ⟨k,hk⟩ := (all v mv).1
  have eq : (w v : ℝ) = u*(v : ℝ)-k*q := by exact_mod_cast hk
  apply signedTransfer safe (k*j)
  left
  have pos : (0 : ℝ) < q := by exact_mod_cast pq
  rw [eq,Int.cast_mul]
  unfold j
  field_simp
  ring

lemma Tiny.unique (pq : 0 < q) {a : ℕ} {x y : ℤ}
    (l : Tiny q u a x) (r : Tiny q u a y) : x = y := by
  obtain ⟨⟨i,hi⟩,si⟩ := l
  obtain ⟨⟨j,hj⟩,sj⟩ := r
  have eq : x-y = (j-i)*q := by rw [hi,hj]; ring
  have := le_abs_self x
  have := neg_le_abs x
  have := le_abs_self y
  have := neg_le_abs y
  rcases lt_trichotomy j i with h|h|h
  · have := mul_le_mul_of_nonneg_right (show j-i ≤ -1 by omega) (Int.natCast_nonneg q)
    omega
  · rw [h] at hj; exact hi.trans hj.symm
  have := mul_le_mul_of_nonneg_right (show 1 ≤ j-i by omega) (Int.natCast_nonneg q)
  omega

lemma Bad.ratio (bad : Bad V) (pq : 0 < q)
    (small : ∀ v ∈ V, ∃ t, Tiny q u v t) {a : ℕ} (ma : a ∈ V)
    {x : ℤ} (hx : Tiny q u a x) {v : ℕ} (mv : v ∈ V) {y : ℤ} (hy : Tiny q u v y) :
    a*|y| = v*|x| := by
  choose! w hw using small
  have h := bad.parallel pq hw ma mv
  rw [Tiny.unique pq (hw _ ma) hx,Tiny.unique pq (hw _ mv) hy] at h
  simpa only [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] using congrArg abs h

end RunnerReturn
end


-- ReturnFrame.lean
section
namespace RunnerReturn
open RunnerPair (folded foldRep noRel goodTime)
open RunnerSieve (Rep)
open RunnerQuarter RunnerShift Finset

structure Frame (V : Finset ℕ) (a b c d e f : ℕ) : Prop where
  bad : Bad V
  ma : a ∈ V
  mb : b ∈ V
  mc : c ∈ V
  md : d ∈ V
  me : e ∈ V
  mf : f ∈ V
  cover : ∀ v ∈ V, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e ∨ v = f
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ae : a ≠ e
  af : a ≠ f
  bc : b ≠ c
  de : d ≠ e
  cf : c ≠ f
  ef : e ≠ f

variable {V : Finset ℕ} {a b c d e f q v x y z r s k j : ℕ} {u : ℤ}

lemma tinyFold (pq : 0 < q) (h : Rep q u v x) (le : 15 * folded q k x ≤ q) :
    ∃ t : ℤ, Tiny q (u*k) v t ∧ |t| = (folded q k x : ℤ) := by
  obtain ⟨t,sg,rep⟩ := foldRep (k := k) h pq
  obtain ⟨i,hi⟩ := rep.dvd
  have l : (15 : ℤ)*folded q k x ≤ q := by exact_mod_cast le
  rcases sg with rfl|rfl
  · refine ⟨folded q k x,⟨⟨i,?_⟩,by simpa⟩,by simp⟩
    linear_combination -hi
  refine ⟨-(folded q k x : ℤ),⟨⟨-i,?_⟩,by simpa⟩,by simp⟩
  linear_combination hi

lemma Frame.block (h : Frame V a b c d e f) (pq : 0 < q)
    (ra : Rep q u a 1) (rb : Rep q u b x) (rc : Rep q u c y)
    (rd : Rep q u d z) (re : Rep q u e r) (rf : Rep q u f s)
    (ret : short q x y z r s k) : False := by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at ret
  obtain ⟨⟨⟨⟨⟨⟨⟨pk,sk⟩,sx⟩,sy⟩,sz⟩,sr⟩,ss⟩,rel⟩ := ret
  have ek : folded q k 1 = k := by
    simp only [folded,mul_one,Nat.mod_eq_of_lt (show k < q by omega)]
    omega
  have small : ∀ v ∈ V, ∃ t, Tiny q (u*k) v t := by
    intro v mv
    rcases h.cover v mv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (tinyFold (k := k) pq ra (by rwa [ek])).imp fun _ l => l.1
    · exact (tinyFold pq rb sx).imp fun _ l => l.1
    · exact (tinyFold pq rc sy).imp fun _ l => l.1
    · exact (tinyFold pq rd sz).imp fun _ l => l.1
    · exact (tinyFold pq re sr).imp fun _ l => l.1
    exact (tinyFold pq rf ss).imp fun _ l => l.1
  obtain ⟨t,ht,at'⟩ := tinyFold (k := k) pq ra (by rwa [ek])
  have ratio {v i : ℕ} (mv : v ∈ V) (hv : Rep q u v i) (le : 15 * folded q k i ≤ q) :
      a * folded q k i = k*v := by
    obtain ⟨w,hw,ew⟩ := tinyFold pq hv le
    have eq := h.bad.ratio pq small h.ma ht mv hw
    rw [ew,at',ek,mul_comm (v : ℤ)] at eq
    exact_mod_cast eq
  have ea := Nat.mul_comm a k
  have eb := ratio h.mb rb sx
  have ec := ratio h.mc rc sy
  have ed := ratio h.md rd sz
  have ee := ratio h.me re sr
  have ef := ratio h.mf rf ss
  rw [noRel h.bad.free pk h.ma h.md h.me h.ad h.ae h.de ea ed ee,
    noRel h.bad.free pk h.ma h.me h.mf h.ae h.af h.ef ea ee ef,
    noRel h.bad.free pk h.ma h.mc h.mf h.ac h.af h.cf ea ec ef,
    noRel h.bad.free pk h.ma h.mb h.mc h.ab h.ac h.bc ea eb ec] at rel
  contradiction

lemma Frame.endTest (h : Frame V a b c d e f) (pq : 0 < q)
    (inv : (a : ℤ)*u ≡ 1 [ZMOD q]) (rb : Rep q u b x) (rc : Rep q u c y)
    (rd : Rep q u d z) (re : Rep q u e r) (rf : Rep q u f s)
    (ok : test q x y z r s j) : False := by
  have ra : Rep q u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm]; exact inv.symm⟩
  unfold test at ok
  split at ok
  · simp only [win,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := ok
    apply h.bad.no
    apply fromTime (by decide) h.bad.pos ((j : ℝ)*u/q)
    intro v mv
    norm_num
    rcases h.cover v mv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact goodTime pq ra ha
    · exact goodTime pq rb hb
    · exact goodTime pq rc hc
    · exact goodTime pq rd hd
    · exact goodTime pq re he
    exact goodTime pq rf hf
  exact h.block pq ra rb rc rd re rf ok

end RunnerReturn
end


-- ReturnLift.lean
section
namespace RunnerReturn
open RunnerSieve (Rep)
open RunnerFour (Signed)

variable {q v x p : ℕ} {u : ℤ}

lemma third (h : Rep q u v x) (small : x ≤ q) :
    Rep (3*q) u v x ∨ Rep (3*q) u v (q-x) ∨ Rep (3*q) u v (q+x) := by
  obtain ⟨w,sw,e⟩ := h
  obtain ⟨k,hk⟩ := e.dvd
  let j := k/3
  rcases (show k = 3*j ∨ k = 3*j+2 ∨ k = 3*j+1 by unfold j; omega) with l|l|l
  · left
    refine ⟨w,sw,Int.modEq_iff_dvd.mpr ⟨j,?_⟩⟩
    rw [hk,l]
    push_cast
    ring
  · right; left
    refine ⟨-w,by unfold Signed at *; omega,Int.modEq_iff_dvd.mpr ⟨-j-1,?_⟩⟩
    rw [Nat.cast_sub small]
    push_cast
    rw [l] at hk
    linarith
  right; right
  refine ⟨w,sw,Int.modEq_iff_dvd.mpr ⟨j,?_⟩⟩
  push_cast
  rw [l] at hk
  linarith

lemma nextRow {g : ℕ → ℕ → Bool} (ok : forks p q x g)
    (hp : p = 2 ∨ p = 3) (small : x ≤ q) (h : Rep q u v x) :
    ∃ y i, y ≤ p*q ∧ Rep (p*q) u v y ∧ g y i := by
  simp only [forks,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨l,m⟩,r⟩ := ok
  have mid : ∃ i, g (q-x) i := by
    rcases m with e|e
    · exact ⟨0,by rwa [← e]⟩
    exact ⟨1,e⟩
  obtain ⟨i,mi⟩ := mid
  rcases hp with rfl|rfl
  · rcases h.raise small with a|a
    · exact ⟨x,0,by omega,a,l⟩
    exact ⟨q-x,i,by omega,a,mi⟩
  rcases third h small with a|a|a
  · exact ⟨x,0,by omega,a,l⟩
  · exact ⟨q-x,i,by omega,a,mi⟩
  exact ⟨q+x,2,by omega,a,r.resolve_left (by decide)⟩
end RunnerReturn
end


-- ReturnStart.lean
section
namespace RunnerReturn
open RunnerPair (clear goodTime)
open RunnerSieve (Rep)
open RunnerQuarter RunnerShift Finset

variable {V : Finset ℕ} {a j i : ℕ} {u : ℤ} {r : ℕ → ℕ}

lemma force (h : Bad V) (ri : ∀ v ∈ V, 0 < r v ∧ 2*r v ≤ 12 ∧ Rep 12 u v (r v))
    (inv : (a : ℤ)*u ≡ 1 [ZMOD 12]) (ok : clear 12 j 1)
    (rest : ∀ x : Fin 7, 0 < x.val → x.val ≠ i → clear 12 j x.val) :
    ∃ v ∈ V, v ≠ a ∧ r v = i := by
  by_contra! no
  apply h.no
  apply fromTime (by decide) h.pos ((j : ℝ)*u/(12 : ℕ))
  intro v mv
  by_cases va : v = a
  · subst v
    have ra : Rep 12 u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm]; exact inv.symm⟩
    simpa using goodTime (by decide) ra ok
  obtain ⟨lo,hi,rv⟩ := ri v mv
  simpa using goodTime (by decide) rv (rest ⟨r v,by omega⟩ lo (no v mv va))

end RunnerReturn
end
namespace RunnerReturn.Fast
open RunnerPair.Short (span nums numbers spread scaled nonempty)
open RunnerPack (base radix digit digit_add digit_xor digit_and digit_mul)
open RunnerPair (clear)
variable {q m i x y z a : ℕ}


lemma picks_eq (hq : q ≤ 16384) (hi : i < width q) :
    digit (picks q) i = i + q/6 := by
  have bd : width q ≤ 4096 := min_le_left _ _
  have bound : q/6 < base := by norm_num [base]; omega
  rw [picks,digit_add,numbers hi bd,spread bound,if_pos hi]
  intro k hk
  have l := hk.trans_lt hi
  rw [numbers l bd,spread bound,if_pos l]
  norm_num [base]
  omega


lemma offset (hq : q ≤ 16384) (hi : i < width q) : i + q/6 < 8192 := by
  have b : width q ≤ 4096 := min_le_left _ _
  omega

lemma biased (hq : q ≤ 16384) (hi : i < width q) (hx : x ≤ 2*q) (ha : a ≤ radix) :
    digit (radix*x/q*picks q + a*span (width q)) i = radix*x/q*(i+q/6)+a := by
  have ub : radix*x/q ≤ 2*radix := Nat.div_le_of_le_mul (by
    calc
      _ ≤ radix*(2*q) := Nat.mul_le_mul_left _ hx
      _ = _ := by ring)
  have hu {k : ℕ} (hk : k < width q) :
      radix*x/q*digit (picks q) k ≤ 2*radix*8192 := by
    rw [picks_eq hq hk]
    exact Nat.mul_le_mul ub (offset hq hk).le
  have val {k : ℕ} (hk : k < width q) :
      digit (radix*x/q*picks q) k = radix*x/q*digit (picks q) k := by
    apply digit_mul
    intro l hl
    exact lt_of_le_of_lt (hu (hl.trans_lt hk)) (by decide)
  have sm : a < base := ha.trans_lt (by decide)
  rw [digit_add,val hi,picks_eq hq hi,spread sm,if_pos hi]
  intro k hk
  have l := hk.trans_lt hi
  rw [val l,spread sm,if_pos l]
  exact lt_of_le_of_lt (Nat.add_le_add (hu l) ha) (by decide)

lemma accepts (pq : 0 < q) (hq : q ≤ 16384) (hi : i < width q) (hx : x ≤ 2*q)
    (ok : (digit (gate q x) i).testBit 32) : clear q (i+q/6) x := by
  simp only [gate,digit_and,Nat.testBit_and,Bool.and_eq_true] at ok
  have h := ok.1
  rw [digit_xor,biased hq hi hx (by decide),biased hq hi hx (by decide),Nat.testBit_xor] at h
  simp only [Nat.testBit_eq_decide_div_mod_eq] at h
  apply scaled pq (offset hq hi) hq
  all_goals
    generalize radix*x/q*(i+q/6) = t at *
    norm_num [radix] at h ⊢
    omega


lemma column {j : ℕ} (h : (digit (gate q x) i).testBit j) : i < width q ∧ j = 32 := by
  rw [gate,digit_and,Nat.testBit_and,Bool.and_eq_true] at h
  have t := h.2
  rw [spread (by decide : radix < base)] at t
  split at t
  · rename_i hi
    exact ⟨hi,by rw [radix,Nat.testBit_two_pow,decide_eq_true_eq] at t; exact t.symm⟩
  simp at t


end RunnerReturn.Fast
namespace RunnerReturn.Fast
open RunnerPair.Short (found)

def line (q b c d e f : ℕ) :=
  gate q 1 &&& gate q b &&& gate q c &&& gate q d &&& gate q e &&& gate q f

def tree : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _, _, _ => false
  | p::ps,q,b,c,d,e,f =>
    forks p q b fun B _ => forks p q c fun C _ => forks p q d fun D _ =>
    forks p q e fun E _ => forks p q f fun F _ =>
      line (p*q) B C D E F != 0 ||
      found (short (p*q) B C D E F) (p*q/15) ||
      tree ps (p*q) B C D E F

def roots (c : ℕ) := RunnerPair.allPos c fun b => tree steps 12 b c 4 5 6
end RunnerReturn.Fast
namespace RunnerReturn.Fast
set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
abbrev root1 : roots 1 := by decide +kernel
end RunnerReturn.Fast
namespace RunnerReturn.Fast
set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
abbrev root2 : roots 2 := by decide +kernel
end RunnerReturn.Fast
namespace RunnerReturn.Fast
set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
abbrev root3 : roots 3 := by decide +kernel
end RunnerReturn.Fast
namespace RunnerReturn.Fast
set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
abbrev root4 : roots 4 := by decide +kernel
end RunnerReturn.Fast
namespace RunnerReturn.Fast
set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
abbrev root5 : roots 5 := by decide +kernel
end RunnerReturn.Fast
namespace RunnerReturn.Fast
set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
abbrev root6 : roots 6 := by decide +kernel
end RunnerReturn.Fast

namespace RunnerReturn.Fast
open RunnerPack (digit digit_and)
open RunnerPair.Short (nonempty get)
open RunnerSieve (Rep)
open RunnerQuarter RunnerShift Finset

variable {V : Finset ℕ} {a b c d e f q x y z r s : ℕ} {u : ℤ}

lemma wins (pq : 0 < q) (hq : q ≤ 2304)
    (sx : x ≤ q) (sy : y ≤ q) (sz : z ≤ q) (sr : r ≤ q) (ss : s ≤ q)
    (yes : line q x y z r s ≠ 0) : ∃ j, test q x y z r s j := by
  obtain ⟨i,j,h⟩ := nonempty yes
  simp only [line,digit_and,Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
  obtain ⟨hi,rfl⟩ := column ha
  have w : width q ≤ q/3+2 := min_le_right _ _
  refine ⟨i+q/6,?_⟩
  rw [test,if_pos (by omega)]
  simp only [win,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨accepts pq (by omega) hi (by omega) ha,accepts pq (by omega) hi (by omega) hb⟩,
    accepts pq (by omega) hi (by omega) hc⟩,accepts pq (by omega) hi (by omega) hd⟩,
    accepts pq (by omega) hi (by omega) he⟩,accepts pq (by omega) hi (by omega) hf⟩

theorem noFrame (h : Frame V a b c d e f) (pq : 0 < q)
    (sx : x ≤ q) (sy : y ≤ q) (sz : z ≤ q) (sr : r ≤ q) (ss : s ≤ q)
    (rb : Rep q u b x) (rc : Rep q u c y) (rd : Rep q u d z)
    (re : Rep q u e r) (rf : Rep q u f s)
    {ps : List ℕ} (pr : ∀ p ∈ ps, p = 2 ∨ p = 3)
    (inv : (a : ℤ)*u ≡ 1 [ZMOD ↑(ps.prod*q : ℕ)])
    (bound : ps.prod*q ≤ 2304) (ok : tree ps q x y z r s) : False := by
  induction ps generalizing q x y z r s with
  | nil => simp [tree] at ok
  | cons p ps ih =>
    have hp := pr p (by simp)
    have pp : 0 < p*q := Nat.mul_pos (by omega) pq
    rw [List.prod_cons,mul_comm p,mul_assoc] at inv bound
    rw [tree] at ok
    obtain ⟨B,i,lb,hb,ob⟩ := nextRow ok hp sx rb
    obtain ⟨C,j,lc,hc,oc⟩ := nextRow ob hp sy rc
    obtain ⟨D,k,ld,hd,od⟩ := nextRow oc hp sz rd
    obtain ⟨E,m,le,he,oe⟩ := nextRow od hp sr re
    obtain ⟨F,n,lf,hf,of'⟩ := nextRow oe hp ss rf
    have ub : p*q ≤ 2304 := by
      have pos : 0 < ps.prod := List.prod_pos fun i hi => by
        have := pr i (List.mem_cons_of_mem _ hi)
        omega
      exact (Nat.le_mul_of_pos_left _ pos).trans bound
    have now := inv.of_dvd (show ((p*q : ℕ) : ℤ) ∣ ↑(ps.prod*(p*q) : ℕ) by
      exact_mod_cast dvd_mul_left (p*q) ps.prod)
    rw [Bool.or_eq_true,Bool.or_eq_true] at of'
    rcases of' with (direct|cut)|more
    · obtain ⟨j,ok⟩ := wins pp ub lb lc ld le lf (bne_iff_ne.mp direct)
      exact h.endTest pp now hb hc hd he hf ok
    · obtain ⟨k,ok⟩ := get cut
      have ra : Rep (p*q) u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm u]; exact now.symm⟩
      exact h.block pp ra hb hc hd he hf ok
    exact ih pp lb lc ld le lf hb hc hd he hf (fun i hi => pr i (List.mem_cons_of_mem _ hi))
      inv bound more

theorem complete (b c : ℕ) (lb : 0 < b) (bc : b ≤ c) (uc : c ≤ 6) :
    tree steps 12 b c 4 5 6 := by
  have H : roots c := by
    have lc := lb.trans_le bc
    interval_cases c
    · exact root1
    · exact root2
    · exact root3
    · exact root4
    · exact root5
    · exact root6
  unfold roots at H
  exact RunnerPair.member (p := fun i => tree steps 12 i c 4 5 6) H lb bc

theorem twelve (h : Bad V) (ma : a ∈ V)
    (unit : Nat.Coprime 6 a) : ∃ v ∈ V, 12 ∣ v := by
  by_contra! nz
  have cop : Nat.Coprime (steps.prod*12) a := by
    have eq : steps.prod*12 = 2304 := by decide
    rw [eq]
    exact Nat.Coprime.of_dvd_left (by decide : 2304 ∣ 6^8) (unit.pow_left 8)
  obtain ⟨u,inv⟩ := RunnerSieve.inverse cop
  have inv' := inv.of_dvd (show ((12 : ℕ) : ℤ) ∣ ↑(steps.prod*12 : ℕ) by
    exact_mod_cast dvd_mul_left 12 steps.prod)
  choose! r ri using fun v mv => RunnerSieve.first (by decide : 0 < 12) (nz v mv) inv'
  obtain ⟨d,md,da,d4⟩ := force (i := 4) (j := 3) h ri inv' (by decide) (by decide)
  obtain ⟨e,me,ea,e5⟩ := force (i := 5) (j := 5) h ri inv' (by decide) (by decide)
  obtain ⟨f,mf,fa,f6⟩ := force (i := 6) (j := 2) h ri inv' (by decide) (by decide)
  have de : d ≠ e := fun he => by rw [he] at d4; omega
  have df : d ≠ f := fun hf => by rw [hf] at d4; omega
  have ef : e ≠ f := fun hf => by rw [hf] at e5; omega
  let W := (((V.erase a).erase d).erase e).erase f
  have card : W.card = 2 := by
    unfold W
    rw [card_erase_of_mem (by simp [ef.symm,df.symm,fa,mf]),
      card_erase_of_mem (by simp [de.symm,ea,me]),card_erase_of_mem (by simp [da,md]),
      card_erase_of_mem ma,h.card]
  obtain ⟨b,mb,lo⟩ := W.exists_min_image r (card_pos.mp (by omega))
  have one : (W.erase b).card = 1 := by rw [card_erase_of_mem mb,card]
  obtain ⟨c,ec⟩ := card_eq_one.mp one
  have mc : c ∈ W.erase b := by simp [ec]
  obtain ⟨cb,cw⟩ := mem_erase.mp mc
  have bc := lo c cw
  have mb' := mb
  have mc' := cw
  simp only [W,mem_erase] at mb' mc'
  have frame : Frame V a b c d e f := by
    refine ⟨h,ma,mb'.2.2.2.2,mc'.2.2.2.2,md,me,mf,?_,mb'.2.2.2.1.symm,
      mc'.2.2.2.1.symm,da.symm,ea.symm,fa.symm,cb.symm,de,mc'.1,ef⟩
    intro v mv
    by_contra! ne
    have m : v ∈ W.erase b := by simp [W,mv,ne.1,ne.2.1,ne.2.2.2.1,ne.2.2.2.2.1,ne.2.2.2.2.2]
    rw [ec,mem_singleton] at m
    exact ne.2.2.1 m
  obtain ⟨lb,ub,rb⟩ := ri b frame.mb
  obtain ⟨_,uc,rc⟩ := ri c frame.mc
  have rd := (ri d md).2.2
  have re := (ri e me).2.2
  have rf := (ri f mf).2.2
  rw [d4] at rd
  rw [e5] at re
  rw [f6] at rf
  have ht := complete (r b) (r c) lb bc (by omega)
  exact noFrame frame (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    rb rc rd re rf (by intro p hp; simp [steps] at hp; aesop) inv (by decide) ht

theorem necessary {V : Finset ℕ} (h : Bad V) : ∃ v ∈ V, 12 ∣ v := by
  by_cases unit : ∃ a ∈ V, Nat.Coprime 6 a
  · obtain ⟨a,ma,cop⟩ := unit
    exact twelve h ma cop
  push Not at unit
  by_contra! nz
  apply h.no
  apply fromTime (by decide) h.pos ((1 : ℝ)*(1 : ℤ)/(12 : ℕ))
  intro v mv
  have r : RunnerSieve.Rep 12 1 v v := ⟨v,Or.inl rfl,by rw [one_mul]⟩
  have ok : RunnerPair.clear 12 1 v := by
    specialize unit v mv
    change ¬ Nat.Coprime 6 v at unit
    rw [show 6 = 2*3 by decide,Nat.coprime_mul_iff_left,
      Nat.prime_two.coprime_iff_not_dvd,Nat.prime_three.coprime_iff_not_dvd] at unit
    specialize nz v mv
    simp only [RunnerPair.clear,Bool.and_eq_true,decide_eq_true_eq,one_mul]
    omega
  simpa using RunnerPair.goodTime (by decide) r ok

end RunnerReturn.Fast
-- PrimePick.lean
section
/-! Choosing a modulus 2p with an invertible odd pivot and no zero rows.
Auxiliary H1 support for Yi, Gill, Kim and Bu, arXiv:2610.40694v3. -/
namespace RunnerPrime
open RunnerReturn RunnerShift RunnerSix RunnerDouble Finset
open OMA.S_barely_lonely_runners_sum_triple

def primes : Finset ℕ := {11,17,19,23,29,31,37,41,43,47,53}

lemma miss {m : ℕ} (pos : 0 < m) (small : m ≤ 63281*379687^2) :
    ∃ p ∈ primes, ¬p ∣ m := by
  by_contra! all
  have d11 := all 11 (by decide)
  have d187 : 187 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 11 17) d11 (all 17 (by decide))
  have d3553 : 3553 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 187 19) d187 (all 19 (by decide))
  have d81719 : 81719 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 3553 23) d3553 (all 23 (by decide))
  have d2369851 : 2369851 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 81719 29) d81719 (all 29 (by decide))
  have d73465381 : 73465381 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 2369851 31) d2369851 (all 31 (by decide))
  have d2718219097 : 2718219097 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 73465381 37) d73465381 (all 37 (by decide))
  have d111446982977 : 111446982977 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 2718219097 41) d2718219097 (all 41 (by decide))
  have d4792220268011 : 4792220268011 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 111446982977 43) d111446982977 (all 43 (by decide))
  have d225234352596517 : 225234352596517 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 4792220268011 47) d4792220268011 (all 47 (by decide))
  have d11937420687615401 : 11937420687615401 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 225234352596517 53) d225234352596517 (all 53 (by decide))
  have := Nat.le_of_dvd pos d11937420687615401
  norm_num at small
  omega

variable {V : Finset ℕ} {p : ℕ}

def evens (V : Finset ℕ) := V.filter (fun v => 2 ∣ v)

lemma pick (h : Bad V) (top : ∀ v ∈ V, v ≤ 759375) (few : (evens V).card ≤ 3) :
    ∃ p ∈ primes, ∀ v ∈ evens V, ¬p ∣ v := by
  obtain ⟨w,mw,dw⟩ := RunnerReturn.Fast.necessary h
  have me : w ∈ evens V := mem_filter.mpr ⟨mw,by omega⟩
  let E := (evens V).erase w
  have lim : E.card ≤ 2 := by unfold E; rw [card_erase_of_mem me]; omega
  have sw := top w mw
  have pw := h.pos w mw
  have bound (v : ℕ) (mv : v ∈ E) : 0 < v/2 ∧ v/2 ≤ 379687 := by
    obtain ⟨m,d⟩ := mem_filter.mp (mem_of_mem_erase mv)
    have := h.pos v m
    have := top v m
    omega
  have low : 0 < ∏ v ∈ E, v/2 := prod_pos fun v mv => (bound v mv).1
  have high : (∏ v ∈ E, v/2) ≤ 379687^2 := by
    calc
      _ ≤ ∏ _v ∈ E, (379687 : ℕ) := prod_le_prod' (fun v mv => (bound v mv).2)
      _ = 379687^E.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) lim
  obtain ⟨p,hp,n⟩ := miss (Nat.mul_pos (show 0 < w/12 by omega) low)
    (Nat.mul_le_mul (show w/12 ≤ 63281 by omega) high)
  have cop : p.Coprime 12 := (show ∀ i ∈ primes, Nat.Coprime i 12 by decide) p hp
  refine ⟨p,hp,fun v mv dv => n ?_⟩
  by_cases eq : v = w
  · subst v
    apply dvd_mul_of_dvd_left
    apply cop.dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' dw]
  apply dvd_mul_of_dvd_right
  apply dvd_trans _ (dvd_prod_of_mem (fun i => i/2) (mem_erase.mpr ⟨eq,mv⟩))
  apply (Nat.Coprime.of_dvd_right (by decide : 2 ∣ 12) cop).dvd_of_dvd_mul_left
  rwa [Nat.mul_div_cancel' (mem_filter.mp mv).2]

lemma pivot (h : Bad V) (hp : p ∈ primes) (few : (evens V).card ≤ 3)
    (nz : ∀ v ∈ evens V, ¬p ∣ v) :
    ∃ a ∈ V, ¬2 ∣ a ∧ ¬p ∣ a := by
  by_contra! none
  have pp : 0 < p ∧ p ≠ 7 ∧ p ≠ 8 ∧ p ≠ 13 ∧ Nat.Prime p :=
    (show ∀ i ∈ primes, 0 < i ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 13 ∧ Nat.Prime i by decide) p hp
  obtain ⟨a,ma,da⟩ := RunnerReturn.Fast.necessary h
  have ea : a ∈ evens V := mem_filter.mpr ⟨ma,by omega⟩
  obtain ⟨b,mb,c,mc,cover⟩ : ∃ b ∈ evens V, ∃ c ∈ evens V,
      ∀ v ∈ evens V, v = a ∨ v = b ∨ v = c := by
    by_cases ub : ∀ v ∈ evens V, v = a
    · exact ⟨a,ea,a,ea,fun v m => Or.inl (ub v m)⟩
    push Not at ub
    obtain ⟨b,mb,ba⟩ := ub
    by_cases uc : ∀ v ∈ evens V, v = a ∨ v = b
    · exact ⟨b,mb,b,mb,fun v m => (uc v m).imp_right Or.inl⟩
    push Not at uc
    obtain ⟨c,mc,ca,cb⟩ := uc
    have sub : ({a,b,c} : Finset ℕ) ⊆ evens V := by
      intro v mv
      simp only [mem_insert,mem_singleton] at mv
      rcases mv with rfl|rfl|rfl <;> assumption
    have eq := eq_of_subset_of_card_le sub (by simpa [ba.symm,ca.symm,cb.symm] using few)
    exact ⟨b,mb,c,mc,fun v mv => by simpa [← eq] using mv⟩
  have trip : TripleTime 6 p a b c := by
    by_contra no
    obtain ⟨_,g,k,pat,_,_,eq,_⟩ :=
      threeGrid (by decide) pp.1 (nz a ea) (nz b mb) (nz c mc) no
    have kd : k ∣ p := ⟨g,by rw [eq,mul_comm]⟩
    have := (Nat.dvd_prime pp.2.2.2.2).mp kd
    unfold RunnerSix.Pattern at pat
    omega
  obtain ⟨t,⟨j,hj⟩,A,B,C⟩ := trip
  apply h.no
  apply fromTime (by decide) h.pos (t+1/2)
  intro v mv
  by_cases even : 2 ∣ v
  · apply fixed even
    rcases cover v (mem_filter.mpr ⟨mv,even⟩) with rfl|rfl|rfl <;> assumption
  apply opposite le_rfl even _ (Or.inl rfl)
  obtain ⟨i,hi⟩ := none v mv even
  intro good
  apply not_lt_of_ge good
  apply lt_of_le_of_lt (round_le _ (i*j : ℤ))
  rw [hi]
  push_cast
  rw [mul_right_comm,hj,mul_comm (j : ℝ),sub_self,abs_zero]
  norm_num

end RunnerPrime
end


-- FourTimes.lean
section
/-! Four speeds at a time and its double. Supporting result
for Yi, Gill, Kim and Bu, arXiv:2610.40694v3, Conjecture 1.20.
Credit: @abishekraom. -/
namespace RunnerPair
open Finset RunnerDouble RunnerQuarter RunnerShift

theorem six (V : Finset ℕ) (card : V.card = 6)
    (pos : ∀ v ∈ V, 0 < v) (free : Free V)
    (odds : (exceptions V 2).card = 2) : Labels 6 V := by
  have h := V.card_filter_add_card_filter_not (fun v => 2 ∣ v)
  unfold exceptions at odds
  have size : (V.filter fun v => 2 ∣ v).card = 4 := by omega
  obtain ⟨x,y,_,eq⟩ := card_eq_two.mp odds
  have ox := (mem_filter.mp (show x ∈ V.filter (fun v => ¬2 ∣ v) by rw [eq]; simp)).2
  have oy := (mem_filter.mp (show y ∈ V.filter (fun v => ¬2 ∣ v) by rw [eq]; simp)).2
  apply twoOdd (by decide) pos ox oy
  · intro v hv nv
    have m : v ∈ V.filter (fun v => ¬2 ∣ v) := mem_filter.mpr ⟨hv,nv⟩
    rw [eq,mem_insert,mem_singleton] at m
    exact m
  have sub := filter_subset (fun v => 2 ∣ v) V
  exact Short.result _ size (fun v hv => pos v (sub hv))
    (fun a ha b hb ne hs => free a (sub ha) b (sub hb) ne (sub hs))

end RunnerPair
end


-- PairLink.lean
section
namespace RunnerPair
open RunnerShift RunnerQuarter RunnerDouble RunnerPlane Finset
open OMA.R_barely_lonely_runners_sum_triple_R2

lemma enough {V : Finset ℕ} {p : ℕ} (prime : p.Prime) (h : Rigid 6 V)
    (some : ∃ v ∈ V, ¬p ∣ v) : p ≤ (exceptions V p).card * slots 6 p := by
  have he : (exceptions V p).Nonempty := by
    obtain ⟨v,m,n⟩ := some
    exact ⟨v,mem_filter.mpr ⟨m,n⟩⟩
  have b := h.2 p prime.pos he
  have e : ∑ v ∈ exceptions V p, cost 6 p v = ∑ _v ∈ exceptions V p, slots 6 p := by
    apply sum_congr rfl
    intro v hv
    have cop := prime.coprime_iff_not_dvd.mpr (mem_filter.mp hv).2
    simp [cost,cop.gcd_eq_one]
  simpa only [e,sum_const,smul_eq_mul] using b

end RunnerPair
end
namespace RunnerPack
open RunnerPair (folded rel)
open RunnerReturn (win)


open RunnerSieve (Rep)
variable {q i : ℕ}
lemma encoding : ∀ a b c d e : Bool, ∃ i : Fin 32, i.val.testBit 0 = a ∧
    i.val.testBit 1 = b ∧ i.val.testBit 2 = c ∧ i.val.testBit 3 = d ∧
    i.val.testBit 4 = e := by decide +kernel

lemma encoded {x v : ℕ} {u : ℤ} (h : Rep q u v x) (sm : x ≤ q) :
    ∃ a : Bool, ∀ i d : ℕ, i.testBit d = a → Rep (2*q) u v (entry q x d i) := by
  rcases h.raise sm with r|r
  · exact ⟨false,fun i d e => by simpa [entry,e]⟩
  exact ⟨true,fun i d e => by simpa [entry,e]⟩

lemma small {x r : ℕ} (hx : x ≤ q) : entry q x r i ≤ 2*q := by
  unfold entry
  split <;> omega

end RunnerPack
-- PackStop.lean
section
namespace RunnerPack
open RunnerPair (folded noRel)
open RunnerSieve (Rep)
open RunnerReturn (Frame Tiny tinyFold)

structure Six (V : Finset ℕ) (a b c d e f : ℕ)  : Prop extends Frame V a b c d e f where
  bd : b ≠ d
  be : b ≠ e
  bf : b ≠ f
  cd : c ≠ d
  ce : c ≠ e
  df : d ≠ f

variable {V : Finset ℕ} {a b c d e f q v x y z r s k j : ℕ} {u : ℤ}

lemma notZero {m : ℕ} (pv : 0 < v) (pk : 0 < k) (eq : a*m = k*v) : (m == 0) = false := by
  have := Nat.mul_pos pk pv
  rw [← eq] at this
  exact beq_eq_false_iff_ne.mpr (Nat.pos_of_mul_pos_left this).ne'

lemma notSame {m n : ℕ} (pk : 0 < k) (ne : b ≠ c) (eq : a*m = k*b)
    (eq' : a*n = k*c) : (m == n) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro same
  exact ne (Nat.eq_of_mul_eq_mul_left pk (by rw [← eq,← eq',same]))

set_option maxHeartbeats 1200000 in
lemma Six.block (h : Six V a b c d e f) (pq : 0 < q)
    (ra : Rep q u a 1) (rb : Rep q u b x) (rc : Rep q u c y)
    (rd : Rep q u d z) (re : Rep q u e r) (rf : Rep q u f s)
    (ret : cut q x y z r s k) : False := by
  simp only [cut,Bool.and_eq_true,decide_eq_true_eq] at ret
  obtain ⟨⟨⟨⟨⟨⟨⟨pk,sk⟩,sx⟩,sy⟩,sz⟩,sr⟩,ss⟩,rel⟩ := ret
  have ek : folded q k 1 = k := by
    simp only [folded,mul_one,Nat.mod_eq_of_lt (show k < q by omega)]
    omega
  have small : ∀ v ∈ V, ∃ t, Tiny q (u*k) v t := by
    intro v mv
    rcases h.cover v mv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (tinyFold (k := k) pq ra (by rwa [ek])).imp fun _ l => l.1
    · exact (tinyFold pq rb sx).imp fun _ l => l.1
    · exact (tinyFold pq rc sy).imp fun _ l => l.1
    · exact (tinyFold pq rd sz).imp fun _ l => l.1
    · exact (tinyFold pq re sr).imp fun _ l => l.1
    exact (tinyFold pq rf ss).imp fun _ l => l.1
  obtain ⟨t,ht,at'⟩ := tinyFold (k := k) pq ra (by rwa [ek])
  have ratio {v i : ℕ} (mv : v ∈ V) (hv : Rep q u v i) (le : 15 * folded q k i ≤ q) :
      a * folded q k i = k*v := by
    obtain ⟨w,hw,ew⟩ := tinyFold pq hv le
    have eq := h.bad.ratio pq small h.ma ht mv hw
    rw [ew,at',ek,mul_comm (v : ℤ)] at eq
    exact_mod_cast eq
  have ea := Nat.mul_comm a k
  have eb := ratio h.mb rb sx
  have ec := ratio h.mc rc sy
  have ed := ratio h.md rd sz
  have ee := ratio h.me re sr
  have ef := ratio h.mf rf ss
  unfold obstruction at rel
  simp only [
    notZero (h.bad.pos _ h.mb) pk eb,
    notZero (h.bad.pos _ h.mc) pk ec,
    notZero (h.bad.pos _ h.md) pk ed,
    notZero (h.bad.pos _ h.me) pk ee,
    notZero (h.bad.pos _ h.mf) pk ef,
    notSame pk h.ab ea eb,
    notSame pk h.ac ea ec,
    notSame pk h.ad ea ed,
    notSame pk h.ae ea ee,
    notSame pk h.af ea ef,
    notSame pk h.bc eb ec,
    notSame pk h.bd eb ed,
    notSame pk h.be eb ee,
    notSame pk h.bf eb ef,
    notSame pk h.cd ec ed,
    notSame pk h.ce ec ee,
    notSame pk h.cf ec ef,
    notSame pk h.de ed ee,
    notSame pk h.df ed ef,
    notSame pk h.ef ee ef,
    noRel h.bad.free pk h.ma h.mb h.mc h.ab h.ac h.bc ea eb ec,
    noRel h.bad.free pk h.ma h.mb h.md h.ab h.ad h.bd ea eb ed,
    noRel h.bad.free pk h.ma h.mb h.me h.ab h.ae h.be ea eb ee,
    noRel h.bad.free pk h.ma h.mb h.mf h.ab h.af h.bf ea eb ef,
    noRel h.bad.free pk h.ma h.mc h.md h.ac h.ad h.cd ea ec ed,
    noRel h.bad.free pk h.ma h.mc h.me h.ac h.ae h.ce ea ec ee,
    noRel h.bad.free pk h.ma h.mc h.mf h.ac h.af h.cf ea ec ef,
    noRel h.bad.free pk h.ma h.md h.me h.ad h.ae h.de ea ed ee,
    noRel h.bad.free pk h.ma h.md h.mf h.ad h.af h.df ea ed ef,
    noRel h.bad.free pk h.ma h.me h.mf h.ae h.af h.ef ea ee ef,
    noRel h.bad.free pk h.mb h.mc h.md h.bc h.bd h.cd eb ec ed,
    noRel h.bad.free pk h.mb h.mc h.me h.bc h.be h.ce eb ec ee,
    noRel h.bad.free pk h.mb h.mc h.mf h.bc h.bf h.cf eb ec ef,
    noRel h.bad.free pk h.mb h.md h.me h.bd h.be h.de eb ed ee,
    noRel h.bad.free pk h.mb h.md h.mf h.bd h.bf h.df eb ed ef,
    noRel h.bad.free pk h.mb h.me h.mf h.be h.bf h.ef eb ee ef,
    noRel h.bad.free pk h.mc h.md h.me h.cd h.ce h.de ec ed ee,
    noRel h.bad.free pk h.mc h.md h.mf h.cd h.cf h.df ec ed ef,
    noRel h.bad.free pk h.mc h.me h.mf h.ce h.cf h.ef ec ee ef,
    noRel h.bad.free pk h.md h.me h.mf h.de h.df h.ef ed ee ef,
    Bool.false_or] at rel
  contradiction

end RunnerPack
end


-- PackSound.lean
section
namespace RunnerPack
open RunnerSieve (Rep)

variable {V : Finset ℕ} {a b c d e f q x y z r s j : ℕ} {u : ℤ}

lemma Six.hit (h : Six V a b c d e f) (pq : 0 < q)
    (ia : (a : ℤ)*u ≡ 1 [ZMOD q])
    (rb : Rep q u b x) (rc : Rep q u c y)
    (rd : Rep q u d z) (re : Rep q u e r) (rf : Rep q u f s)
    (ok : RunnerReturn.win q x y z r s j) : False := by
  simp only [RunnerReturn.win,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨A,B⟩,C⟩,D⟩,E⟩,F⟩ := ok
  have ra : Rep q u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm]; exact ia.symm⟩
  apply h.bad.no
  apply RunnerShift.fromTime (by decide) h.bad.pos ((j : ℝ)*u/q)
  intro v mv
  norm_num
  rcases h.cover v mv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact RunnerPair.goodTime pq ra A
  · exact RunnerPair.goodTime pq rb B
  · exact RunnerPair.goodTime pq rc C
  · exact RunnerPair.goodTime pq rd D
  · exact RunnerPair.goodTime pq re E
  exact RunnerPair.goodTime pq rf F

end RunnerPack
end


-- PackOrder.lean
section
namespace RunnerPack
open RunnerShift RunnerPrime RunnerReturn Finset

variable {V : Finset ℕ} {a b c d e f p : ℕ}

lemma sortFive (h : Bad V) (ma : a ∈ V) (r : ℕ → ℕ) :
    ∃ b c d e f, Six V a b c d e f ∧ r b ≤ r c ∧ r c ≤ r d ∧ r d ≤ r e ∧ r e ≤ r f := by
  let A := V.erase a
  have ca : A.card = 5 := by rw [show A = V.erase a from rfl,card_erase_of_mem ma,h.card]
  obtain ⟨b,mb,lb⟩ := A.exists_min_image r (card_pos.mp (by omega))
  let B := A.erase b
  have cb : B.card = 4 := by unfold B; rw [card_erase_of_mem mb,ca]
  obtain ⟨c,mc,lc⟩ := B.exists_min_image r (card_pos.mp (by omega))
  let C := B.erase c
  have cc : C.card = 3 := by unfold C; rw [card_erase_of_mem mc,cb]
  obtain ⟨d,md,e,me,f,mf,de,df,ef,ld,le,cover⟩ := RunnerSieve.orderThree C cc r
  refine ⟨b,c,d,e,f,?_,lb c (mem_of_mem_erase mc),lc d (mem_of_mem_erase md),ld,le⟩
  have all : ∀ v ∈ V, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e ∨ v = f := by
    intro v mv
    by_cases va : v = a
    · exact Or.inl va
    by_cases vb : v = b
    · exact Or.inr (Or.inl vb)
    by_cases vc : v = c
    · exact Or.inr (Or.inr (Or.inl vc))
    exact Or.inr (Or.inr (Or.inr (cover v (mem_erase.mpr ⟨vc,mem_erase.mpr
      ⟨vb,mem_erase.mpr ⟨va,mv⟩⟩⟩))))
  simp only [C,B,A,mem_erase] at mb mc md me mf
  exact ⟨⟨h,ma,mb.2,mc.2.2,md.2.2.2,me.2.2.2,mf.2.2.2,all,mb.1.symm,
    mc.2.1.symm,md.2.2.1.symm,me.2.2.1.symm,mf.2.2.1.symm,mc.1.symm,de,mf.1.symm,ef⟩,
    md.2.1.symm,me.2.1.symm,mf.2.1.symm,md.1.symm,me.1.symm,df⟩

lemma Six.count (h : Six V a b c d e f) (odd : 3 ≤ (exceptions V 2).card) :
    2 ≤ b%2+c%2+d%2+e%2+f%2 := by
  have eq : V = {a,b,c,d,e,f} := by
    ext v
    simp only [mem_insert,mem_singleton]
    refine ⟨h.cover v,?_⟩
    rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact h.ma
    · exact h.mb
    · exact h.mc
    · exact h.md
    · exact h.me
    exact h.mf
  let g := fun x : ℕ => x%2
  have s : (exceptions V 2).card = ∑ v ∈ V, g v := by
    rw [exceptions,Finset.card_filter]
    apply sum_congr rfl
    intro v _
    simp only [g]
    split <;> omega
  rw [s,eq] at odd
  simp [g,h.ab,h.ac,h.ad,h.ae,h.af,h.bc,h.bd,h.be,h.bf,h.cd,h.ce,h.cf,h.de,h.df,h.ef] at odd
  omega

end RunnerPack
end

namespace RunnerPack.Fast
open RunnerSieve.Batch (shelf scan misses span hit checked getShelf spread)
variable {d n q b c k i m e f : ℕ}

lemma forced (x : ℕ) (p : ℕ → Bool) : forceNat x p = p x := by
  unfold forceNat
  rfl

lemma piece (r : ℕ → ℕ) (lt : i < d) (lo : 0 < c) (hi : c ≤ n) :
    digit (board d r n) ((n-c)*d+i) = digit (r c) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have dp : 0 < base ^ d := pow_pos (by decide : 0 < base) _
    rw [board,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,
        show (2:ℕ)^(64*d) = base^d by rw [base,pow_mul]]
    rcases eq_or_lt_of_le hi with eq|l
    · subst c
      have dv : base ^ i * base ∣ base^d := by rw [← pow_succ]; exact pow_dvd_pow _ lt
      rw [Nat.sub_self,zero_mul,zero_add,digit,digit,← Nat.mod_mul_right_div_self,
        ← Nat.mod_mul_right_div_self,← Nat.mod_mod_of_dvd
          (r (n+1)%base^d + board d r n*base^d) dv,
        Nat.add_mul_mod_self_right,Nat.mod_mod,Nat.mod_mod_of_dvd _ dv]
    have eq : (n+1-c)*d+i = d+((n-c)*d+i) := by
      rw [show n+1-c = 1+(n-c) by omega,add_mul,one_mul,add_assoc]
    rw [eq,digit,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ dp,
      Nat.div_eq_of_lt (Nat.mod_lt _ dp),zero_add]
    exact ih (by omega)

lemma panelOK (l : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e)
    (h : panel q f e) :
    compressed q 1 &&& compressed q f &&& compressed q e &&& compressed q d &&&
        compressed q c &&& compressed q b ≠ 0 ∨ launch q b c d e f := by
  have dp : 0 < d := by omega
  have sc := RunnerPair.member h dp de
  let idx := (d-c)*d+(b-1)
  have lt : b-1 < d := by omega
  have fit : idx < d*d := calc
    _ < (d-c)*d+d := Nat.add_lt_add_left lt _
    _ = (d-c+1)*d := by rw [Nat.add_mul,one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  let m := compressed q 1 &&& compressed q f &&& compressed q e &&& compressed q d
  have triOK : digit (tri d) idx = RunnerSieve.Batch.half := by
    unfold tri idx
    rw [piece _ lt (by omega) cd,spread (by decide),if_pos (by omega)]
  cases bm : (digit (misses (d*d) (pairs q d) m) idx).testBit 63 with
  | true =>
    have flag : (digit (todo q d m) idx).testBit 63 := by
      rw [todo,digit_and,Nat.testBit_and,bm,triOK]; decide
    have step := checked sc flag
    have a : idx%d = b-1 := by
      rw [show idx = (d-c)*d+(b-1) from rfl,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
    have t : idx/d = d-c := by
      rw [show idx = (d-c)*d+(b-1) from rfl,add_comm,Nat.add_mul_div_right _ _ dp,
        Nat.div_eq_of_lt lt,zero_add]
    rw [Nat.add_sub_cancel,a,t,Nat.sub_add_cancel l,Nat.sub_sub_self cd] at step
    exact .inr step
  | false =>
    have g := hit fit bm
    have u : compressed q c % RunnerSieve.Batch.half < RunnerSieve.Batch.base :=
      lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have lc : b-1 < c := by omega
    unfold pairs idx at g
    rw [piece _ lt (by omega) cd,digit_and,getShelf _ lc,Nat.sub_add_cancel l,
      spread u,if_pos lc,RunnerSieve.Batch.half,← Nat.and_mod_two_pow,
      ← Nat.and_mod_two_pow] at g
    left
    intro nope
    have z : compressed q b &&& compressed q c &&& m = 0 := by
      rw [Nat.and_comm, Nat.and_comm (compressed q b),← Nat.and_assoc]
      exact nope
    exact g (by rw [z,Nat.zero_mod])

end RunnerPack.Fast
namespace RunnerPack.Fast
variable {n q x y d i j : ℕ}

def get (q x i : ℕ) := x / unit q ^ i % unit q

lemma unit_eq (q : ℕ) : unit q = 2 ^ stride q := by simp [unit,Nat.shiftLeft_eq]
lemma unit_pos (q : ℕ) : 0 < unit q := by rw [unit_eq]; exact Nat.two_pow_pos _
lemma twice (q : ℕ) : unit q = cap q * 2 := by rw [unit_eq,stride,cap,pow_succ]

lemma join_eq (q n x y : ℕ) : join q n x y =
    x % unit q ^ (2^n) + unit q ^ (2^n) * y := by rfl

lemma low (hi : i < 2^n) : get q (join q n x y) i = get q x i := by
  have eq : (join q n x y)%unit q^(2^n) = x%unit q^(2^n) := by
    simp only [join_eq,Nat.add_mul_mod_self_left,Nat.mod_mod]
  have dvd : unit q ^ i * unit q ∣ unit q ^ (2^n) := by
    rw [← pow_succ]
    exact pow_dvd_pow _ hi
  rw [get,get,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
      ← Nat.mod_mod_of_dvd (join q n x y) dvd,eq,Nat.mod_mod_of_dvd _ dvd]

lemma high : get q (join q n x y) (2^n+i) = get q y i := by
  have pos := pow_pos (unit_pos q) (2^n)
  rw [get,get,pow_add,← Nat.div_div_eq_div_mul,join_eq,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (Nat.mod_lt x pos),zero_add]

lemma copies (hx : x < unit q) (hi : i < 2^n) : get q (tile q x n) i = x := by
  induction n generalizing i with
  | zero =>
    have e : i = 0 := by simpa using hi
    simp [tile,get,e,Nat.mod_eq_of_lt hx]
  | succ n ih =>
    rw [tile]
    rw [pow_succ] at hi
    rcases lt_or_ge i (2^n) with l|l
    · rw [low l,ih l]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [high,ih (by omega)]

lemma choose (hx : x < unit q) (hy : y < unit q) (hi : i < 2^n) :
    get q (fan q x y d n) i = if i.testBit d then y else x := by
  induction n generalizing i with
  | zero =>
    have e : i = 0 := by simpa using hi
    simp [fan,get,e,Nat.mod_eq_of_lt hx]
  | succ n ih =>
    rw [pow_succ] at hi
    rw [fan]
    by_cases eq : n = d
    · subst d
      rw [if_pos (beq_self_eq_true n)]
      rcases lt_or_ge i (2^n) with l|l
      · rw [low l,copies hx l,Nat.testBit_lt_two_pow l,if_neg (by decide)]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
      have hk : k < 2^n := by omega
      rw [high,copies hy hk,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hk]
      rfl
    rw [if_neg (by simpa using eq : ¬(n == d) = true)]
    rcases lt_or_ge i (2^n) with l|l
    · rw [low l,ih l]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    have hk : k < 2^n := by omega
    have same : (2^n+k).testBit d = k.testBit d := by
      rcases lt_or_gt_of_ne eq with e|e
      · have lt : 2^n+k < 2^d := by
          exact lt_of_lt_of_le (by rw [pow_succ]; omega : 2^n+k < 2^(n+1))
            (Nat.pow_le_pow_right (by decide) e)
        rw [Nat.testBit_lt_two_pow lt,Nat.testBit_lt_two_pow (by omega : k < 2^d)]
      have t := Nat.testBit_mod_two_pow (2^n+k) n d
      rw [Nat.add_mod_left,Nat.mod_eq_of_lt hk,decide_eq_true e,Bool.true_and] at t
      exact t.symm
    rw [high,ih hk,same]

lemma and_get : get q (x &&& y) i = get q x i &&& get q y i := by
  simp only [get,unit_eq,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow]

lemma xor_get : get q (x ^^^ y) i = get q x i ^^^ get q y i := by
  simp only [get,unit_eq,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,
    Nat.xor_mod_two_pow]

lemma add_get (ok : ∀ k ≤ i, get q x k + get q y k < unit q) :
    get q (x+y) i = get q x i + get q y i := by
  have succ (z k : ℕ) : get q z (k+1) = get q (z/unit q) k := by
    rw [get,get,pow_succ',Nat.div_div_eq_div_mul]
  induction i generalizing x y with
  | zero =>
    have h := ok 0 le_rfl
    simp only [get,pow_zero,Nat.div_one] at h ⊢
    exact (Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt h)
  | succ i ih =>
    have h := ok 0 (by omega)
    simp only [get,pow_zero,Nat.div_one] at h
    rw [succ,succ x,succ y,Nat.add_div (unit_pos q)]
    simp only [if_neg (not_le.mpr h),add_zero]
    exact ih fun k hk => by simpa only [succ] using ok (k+1) (by omega)

end RunnerPack.Fast
namespace RunnerPack.Fast
open RunnerReturn.Fast (width column accepts)
open RunnerPack (digit base)
variable {q w m x n i j a b c d e f : ℕ}

lemma smeared (h : (smear w n m).testBit j) :
    ∃ k, m.testBit k ∧ j ≡ k [MOD w] := by
  induction n generalizing j with
  | zero => exact ⟨j,h,Nat.ModEq.refl _⟩
  | succ n ih =>
    rw [smear,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with l|r
    · exact ih l
    obtain ⟨k,hk,eq⟩ := ih r
    refine ⟨k,hk,Nat.ModEq.trans ?_ eq⟩
    simp only [Nat.ModEq,Nat.mul_add_mod_self_left]

lemma ticket (h : (compressed q x).testBit j) :
    ∃ i, i < width q ∧ j ≡ 64*i+32 [MOD period q] ∧ (digit (RunnerReturn.Fast.gate q x) i).testBit 32 := by
  rw [compressed,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Bool.and_eq_true] at h
  obtain ⟨k,hk,eq⟩ := smeared h.2
  have hit : (digit (RunnerReturn.Fast.gate q x) (k/64)).testBit (k%64) := by
    rw [digit,base,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,Nat.div_add_mod,Bool.and_eq_true]
    exact ⟨decide_eq_true (Nat.mod_lt _ (by decide)),hk⟩
  obtain ⟨hi,rem⟩ := column hit
  rw [rem] at hit
  exact ⟨k/64,hi,by rwa [← rem,Nat.div_add_mod],hit⟩

lemma unique {l : ℕ} (hi : i < width q) (hl : l < width q)
    (a : j ≡ 64*i+32 [MOD period q]) (b : j ≡ 64*l+32 [MOD period q]) : i = l := by
  have even : ¬2 ∣ period q := by unfold period; omega
  have cop : Nat.Coprime 64 (period q) := (Nat.prime_two.coprime_iff_not_dvd.mpr even).pow_left 6
  have eq := Nat.ModEq.add_right_cancel' 32 (a.symm.trans b)
  have small : width q ≤ period q := by unfold period; omega
  have r : i ≡ l [MOD period q] := Nat.ModEq.cancel_left_of_coprime cop.symm.gcd_eq_one eq
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt (hi.trans_le small),
    Nat.mod_eq_of_lt (hl.trans_le small)] using r

lemma common (pq : 0 < q) (hq : q ≤ 16384)
    (sb : b ≤ q) (sc : c ≤ q) (sd : d ≤ q) (se : e ≤ q) (sf : f ≤ q)
    (a1 : (compressed q 1).testBit j) (ab : (compressed q b).testBit j)
    (ac : (compressed q c).testBit j) (ad : (compressed q d).testBit j)
    (ae : (compressed q e).testBit j) (af : (compressed q f).testBit j) :
    ∃ t, RunnerReturn.win q b c d e f t := by
  obtain ⟨i,hi,eq,hit⟩ := ticket a1
  have clear {x : ℕ} (sx : x ≤ q) (hx : (compressed q x).testBit j) :
      RunnerPair.clear q (i+q/6) x := by
    obtain ⟨l,hl,eq',hit'⟩ := ticket hx
    obtain rfl := unique hi hl eq eq'
    exact accepts pq hq hi (by omega) hit'
  refine ⟨i+q/6,?_⟩
  simp only [RunnerReturn.win,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨clear pq a1,clear sb ab⟩,clear sc ac⟩,clear sd ad⟩,clear se ae⟩,clear sf af⟩

end RunnerPack.Fast
namespace RunnerPack.Fast
variable {n q x y d i j b c e f : ℕ}

lemma small (q x : ℕ) : compressed (2*q) x < cap q := by
  unfold compressed cap
  simp only [Nat.shiftLeft_eq,one_mul]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

lemma half (q : ℕ) : cap q < unit q := by
  have pos : 0 < cap q := Nat.two_pow_pos _
  rw [twice]
  omega

/- A reflected word is a linear combination of two masks shared by all
speeds. Every coefficient is zero or one and exactly one is nonzero at
each digit, so neither multiplication nor addition incurs a carry. -/
lemma mul_get {m : ℕ} (ok : ∀ k ≤ i, m * get q x k < unit q) :
    get q (m*x) i = m * get q x i := by
  have succ (z k : ℕ) : get q z (k+1) = get q (z/unit q) k := by
    rw [get,get,pow_succ',Nat.div_div_eq_div_mul]
  induction i generalizing x with
  | zero =>
    have h := ok 0 le_rfl
    simp only [get,pow_zero,Nat.div_one] at h ⊢
    rw [← Nat.mul_mod_mod, Nat.mod_eq_of_lt h]
  | succ i ih =>
    have h := ok 0 (by omega)
    simp only [get,pow_zero,Nat.div_one] at h
    have eq : m*x/unit q = m*(x/unit q) := by
      calc
        m*x/unit q = (m*(x%unit q) + unit q*(m*(x/unit q)))/unit q := by
          rw [mul_left_comm (unit q) m,← mul_add,Nat.mod_add_div]
        _ = _ := by rw [Nat.add_mul_div_left _ _ (unit_pos q),Nat.div_eq_of_lt h,zero_add]
    rw [succ,eq,succ x]
    exact ih fun k hk => by simpa only [succ] using ok (k+1) (by omega)

lemma blend (hx : x < unit q) (hy : y < unit q) (hi : i < 2^n) :
    get q (x * fan q 1 0 d n + y * fan q 0 1 d n) i =
      if i.testBit d then y else x := by
  have one : 1 < unit q := by
    rw [unit_eq]
    exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.succ_ne_zero _)
  have first (j : ℕ) (hj : j ≤ i) :
      get q (x * fan q 1 0 d n) j = if j.testBit d then 0 else x := by
    rw [mul_get,choose one (unit_pos q) (hj.trans_lt hi)]
    · split <;> simp
    intro k hk
    rw [choose one (unit_pos q) (hk.trans_lt (hj.trans_lt hi))]
    split <;> simp [hx,unit_pos]
  have last (j : ℕ) (hj : j ≤ i) :
      get q (y * fan q 0 1 d n) j = if j.testBit d then y else 0 := by
    rw [mul_get,choose (unit_pos q) one (hj.trans_lt hi)]
    · split <;> simp
    intro k hk
    rw [choose (unit_pos q) one (hk.trans_lt (hj.trans_lt hi))]
    split <;> simp [hy,unit_pos]
  rw [add_get,first i le_rfl,last i le_rfl]
  · split <;> simp
  intro k hk
  rw [first k hk,last k hk]
  split <;> simp [hx,hy]
lemma pair (hi : i < 32) :
    get q (dual q x d) i = compressed (2*q) (entry q x d i) := by
  change get q (compressed (2*q) x * fan q 1 0 d 5 + compressed (2*q) (q-x) * fan q 0 1 d 5) i = _
  rw [blend ((small q x).trans (half q)) ((small q (q-x)).trans (half q)) hi,entry]
  split <;> rfl

lemma pool_eq (q b c d e f : ℕ) : pool q b c d e f =
    tile q (compressed (2*q) 1) 5 &&& dual q b 0 &&& dual q c 1 &&&
    dual q d 2 &&& dual q e 3 &&& dual q f 4 := by rfl
lemma left_eq (q b c d e f : ℕ) : left q b c d e f =
    marks q ^^^ ((pool q b c d e f + tile q (cap q-1) 5) &&& marks q) := by rfl

lemma baseWord (hi : i < 32) :
    get q (pool q b c d e f) i < cap q := by
  simp only [pool_eq,and_get,copies (n := 5) ((small q 1).trans (half q)) hi]
  exact lt_of_le_of_lt (Nat.and_le_left.trans (Nat.and_le_left.trans (Nat.and_le_left.trans
    (Nat.and_le_left.trans Nat.and_le_left)))) (small q 1)

lemma sign (hi : i < 32) (h : (get q (left q b c d e f) i).testBit (period (2*q)) = false) :
    get q (pool q b c d e f) i ≠ 0 := by
  have hin : cap q - 1 < unit q := lt_of_le_of_lt (Nat.sub_le _ _) (half q)
  have ok : ∀ k ≤ i,
      get q (pool q b c d e f) k + get q (tile q (cap q-1) 5) k < unit q := by
    intro k hk
    have l := hk.trans_lt hi
    have s := baseWord (q := q) (b := b) (c := c) (d := d) (e := e) (f := f) l
    rw [copies hin l,twice]
    omega
  intro zero
  have low : (cap q - 1).testBit (period (2*q)) = false :=
    Nat.testBit_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  rw [left_eq,xor_get,and_get,marks,copies (half q) hi,add_get ok,copies hin hi,zero,zero_add,
    Nat.testBit_xor,Nat.testBit_and,low,cap,Nat.testBit_two_pow,decide_eq_true rfl] at h
  contradiction

lemma extract (hi : i < 32) (ok : get q (pool q b c d e f) i ≠ 0) :
    ∃ j, (compressed (2*q) 1).testBit j ∧
      (compressed (2*q) (entry q b 0 i)).testBit j ∧
      (compressed (2*q) (entry q c 1 i)).testBit j ∧
      (compressed (2*q) (entry q d 2 i)).testBit j ∧
      (compressed (2*q) (entry q e 3 i)).testBit j ∧
      (compressed (2*q) (entry q f 4 i)).testBit j := by
  have h := Nat.testBit_log2 ok
  generalize (get q (pool q b c d e f) i).log2 = k at h
  simp only [pool_eq,and_get,copies (n := 5) ((small q 1).trans (half q)) hi,pair hi,
    Nat.testBit_and,Bool.and_eq_true] at h
  exact ⟨k,h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

lemma each_ok {p : ℕ → Bool} (yes : each (stride q) p n x)
    (h : (get q x i).testBit (period (2*q))) : p i := by
  have pos : 0 < stride q := Nat.succ_pos _
  rw [get,unit_eq,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Bool.and_eq_true] at h
  have bit := h.2
  clear h
  induction n generalizing x with
  | zero =>
    simp only [each,beq_iff_eq] at yes
    simp [yes] at bit
  | succ n ih =>
    rw [each,Bool.or_eq_true] at yes
    rcases yes with z|step
    · simp [beq_iff_eq.mp z] at bit
    dsimp only at step
    rw [Bool.and_eq_true] at step
    let l := locate (stride q) 32 (x >>> (stride q-1))
    by_cases eq : l = i
    · exact eq ▸ (show p l from step.1)
    have ne : stride q*l + (stride q-1) ≠ stride q*i+period (2*q) := by
      rw [show stride q-1 = period (2*q) by unfold stride; omega]
      exact fun same => eq (Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel same))
    apply ih step.2
    rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_false ne,bit]
    rfl

end RunnerPack.Fast

namespace RunnerPack.Fast
open RunnerSieve (Rep)
open RunnerQuarter RunnerShift RunnerReturn Finset
variable {V : Finset ℕ} {a b c d e f q x y z r s j n : ℕ} {u : ℤ}

lemma cut_closed (h : Six V a b c d e f) (pq : 0 < q)
    (ia : (a : ℤ)*u ≡ 1 [ZMOD q])
    (rb : Rep q u b x) (rc : Rep q u c y) (rd : Rep q u d z)
    (re : Rep q u e r) (rf : Rep q u f s)
    (ok : quickCut q x y z r s) : False := by
  have ra : Rep q u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm]; exact ia.symm⟩
  rw [quickCut,Bool.and_eq_true] at ok
  rw [forced] at ok
  exact h.block pq ra rb rc rd re rf ok.2

set_option maxHeartbeats 1500000 in
theorem descent (h : Six V a b c d e f) (pq : 0 < q)
    (sx : x ≤ q) (sy : y ≤ q) (sz : z ≤ q) (sr : r ≤ q) (ss : s ≤ q)
    (rb : Rep q u b x) (rc : Rep q u c y) (rd : Rep q u d z)
    (re : Rep q u e r) (rf : Rep q u f s)
    (inv : (a : ℤ)*u ≡ 1 [ZMOD ↑(2^n*q : ℕ)]) (bd : 2^n*q ≤ 16384)
    (ok : visit n q x y z r s) : False := by
  induction n generalizing q x y z r s with
  | zero =>
    simp only [pow_zero,one_mul] at inv
    rw [visit] at ok
    exact cut_closed h pq inv rb rc rd re rf ok
  | succ n ih =>
    have ia := inv.of_dvd (show (q : ℤ) ∣ ↑(2^(n+1)*q : ℕ) by exact_mod_cast dvd_mul_left q _)
    rw [visit,Bool.or_eq_true] at ok
    rcases ok with cut|all
    · exact cut_closed h pq ia rb rc rd re rf cut
    obtain ⟨B,hb⟩ := encoded rb sx
    obtain ⟨C,hc⟩ := encoded rc sy
    obtain ⟨D,hd⟩ := encoded rd sz
    obtain ⟨E,he⟩ := encoded re sr
    obtain ⟨F,hf⟩ := encoded rf ss
    obtain ⟨i,ib,ic,id,ie,if'⟩ := encoding B C D E F
    rw [pow_succ,mul_assoc] at inv bd
    cases m : (get q (left q x y z r s) i.val).testBit (period (2*q)) with
    | true =>
      have next := each_ok (q := q) (i := i.val) (n := 32) (x := left q x y z r s) all m
      simp only [forced] at next
      exact ih (by omega) (RunnerPack.small sx) (RunnerPack.small sy) (RunnerPack.small sz)
        (RunnerPack.small sr) (RunnerPack.small ss)
        (hb _ _ ib) (hc _ _ ic) (hd _ _ id) (he _ _ ie) (hf _ _ if') inv bd next
    | false =>
      have ia' := inv.of_dvd (show ((2*q : ℕ) : ℤ) ∣ ↑(2^n*(2*q) : ℕ) by
        exact_mod_cast dvd_mul_left (2*q) (2^n))
      have up : 2*q ≤ 16384 := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans bd
      obtain ⟨j,hit,h1,h2,h3,h4,h5⟩ := extract i.isLt (sign i.isLt m)
      obtain ⟨t,tick⟩ := common (by omega) up (RunnerPack.small sx) (RunnerPack.small sy)
        (RunnerPack.small sz) (RunnerPack.small sr) (RunnerPack.small ss) hit h1 h2 h3 h4 h5
      exact h.hit (by omega) ia' (hb _ _ ib) (hc _ _ ic) (hd _ _ id) (he _ _ ie)
        (hf _ _ if') tick

theorem solve (h : Six V a b c d e f) (pq : 0 < q)
    (sx : 0 < x) (xy : x ≤ y) (yz : y ≤ z) (zr : z ≤ r) (rs : r ≤ s) (sq : s ≤ q)
    (rb : Rep q u b x) (rc : Rep q u c y) (rd : Rep q u d z)
    (re : Rep q u e r) (rf : Rep q u f s)
    (inv : (a : ℤ)*u ≡ 1 [ZMOD ↑(2^7*q : ℕ)]) (bd : 2^7*q ≤ 16384)
    (odd : 2 ≤ x%2+y%2+z%2+r%2+s%2) (ok : trial q s) : False := by
  unfold trial at ok
  have t := panelOK sx xy yz zr (RunnerPair.member ok (by omega : 0 < r) rs)
  rcases t with direct|more
  · have m := Nat.testBit_log2 direct
    generalize (compressed q 1 &&& compressed q s &&& compressed q r &&& compressed q z &&&
      compressed q y &&& compressed q x).log2 = k at m
    simp only [Nat.testBit_and,Bool.and_eq_true] at m
    obtain ⟨⟨⟨⟨⟨h1,hf⟩,he⟩,hd⟩,hc⟩,hb⟩ := m
    obtain ⟨i,hi⟩ := common pq (by omega) (by omega) (by omega) (by omega) (by omega)
      sq h1 hb hc hd he hf
    have ia := inv.of_dvd (show (q : ℤ) ∣ ↑(2^7*q : ℕ) by exact_mod_cast dvd_mul_left q _)
    exact h.hit pq ia rb rc rd re rf hi
  simp only [launch,Bool.or_eq_true,decide_eq_true_eq,forced] at more
  rcases more with bad|more
  · omega
  exact descent h pq (by omega) (by omega) (by omega) (by omega) sq rb rc rd re rf inv bd more

end RunnerPack.Fast

-- PackLink.lean
section
namespace RunnerPack.Fast
open RunnerPlane RunnerPrime RunnerReturn RunnerShift RunnerQuarter Finset
open OMA.R_barely_lonely_runners_sum_triple_R2

def Tables := ∀ p ∈ primes, ∀ f : ℕ, 0 < f → f ≤ p → trial (2*p) f = true

theorem reduce (tables : Tables) {V : Finset ℕ} (h : Bad V)
    (top : ∀ v ∈ V, v ≤ 759375) (odd : 3 ≤ (exceptions V 2).card) : False := by
  have few : (evens V).card ≤ 3 := by
    have len := V.card_filter_add_card_filter_not (fun v => 2 ∣ v)
    unfold evens
    unfold exceptions at odd
    have := h.card
    omega
  obtain ⟨p,hp,nz⟩ := pick h top few
  obtain ⟨a,ma,oa,ua⟩ := pivot h hp few nz
  have prime := (show ∀ i ∈ primes, Nat.Prime i by decide) p hp
  have pq := Nat.mul_pos (by decide : 0 < 2) prime.pos
  have ca := Nat.prime_two.coprime_iff_not_dvd.mpr oa
  have cop : (2^7*(2*p)).Coprime a := Nat.coprime_mul_iff_left.mpr
    ⟨ca.pow_left _, Nat.coprime_mul_iff_left.mpr ⟨ca,prime.coprime_iff_not_dvd.mpr ua⟩⟩
  obtain ⟨u,inv⟩ := RunnerSieve.inverse cop
  have ia := inv.of_dvd (show ((2*p : ℕ) : ℤ) ∣ ↑(2^7*(2*p) : ℕ) by
    exact_mod_cast dvd_mul_left (2*p) (2^7))
  have non (v : ℕ) (mv : v ∈ V) : ¬2*p ∣ v := by
    intro dv
    exact nz v (mem_filter.mpr ⟨mv,(dvd_mul_right _ _).trans dv⟩) ((dvd_mul_left _ _).trans dv)
  choose! r hr using fun v mv => RunnerSieve.first pq (non v mv) ia
  obtain ⟨b,c,d,e,f,H,bc,cd,de,ef⟩ := sortFive h ma r
  have even {v : ℕ} (mv : v ∈ V) : r v%2 = v%2 := by
    have l := (hr v mv).2.2.dvd ia (dvd_mul_right 2 p)
    omega
  have enough := H.count odd
  rw [← even H.mb,← even H.mc,← even H.md,← even H.me,← even H.mf] at enough
  obtain ⟨lb,ub,rb⟩ := hr b H.mb
  obtain ⟨_,uc,rc⟩ := hr c H.mc
  obtain ⟨_,ud,rd⟩ := hr d H.md
  obtain ⟨_,ue,re⟩ := hr e H.me
  obtain ⟨lf,uf,rf⟩ := hr f H.mf
  have ht := tables p hp (r f) lf (by omega)
  have ubnd := (show ∀ i ∈ primes, 2^7*(2*i) ≤ 16384 by decide +kernel) p hp
  exact solve H pq lb bc cd de ef (by omega) rb rc rd re rf inv ubnd enough ht

theorem bounded (tables : Tables) (M : ℕ) (ub : M ≤ 759375) : Bounded 6 M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro V card pos free top
    by_cases two : ∀ v ∈ V, 2 ∣ v
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < V.card by omega)
      have lo := (Nat.le_of_dvd (pos v hv) (two v hv)).trans (top v hv)
      apply shrink (n := 6) (q := (M-1)*2) (h := M-1) (by decide) (by omega)
        (by omega) le_rfl card pos free (fun v hv => (top v hv).trans (by omega))
        _ (ih (M-1) (by omega) (by omega))
      exact fun v hv => Nat.mul_dvd_mul_left _ (two v hv)
    push Not at two
    by_contra no
    have rigid : Rigid 6 V := by
      apply RunnerShift.obstruction (by decide) card pos _ no
      intro x hx
      have sz : (V.erase x).card = 5 := by rw [card_erase_of_mem hx,card]
      have sub := erase_subset x V
      exact boundedFive RunnerSieve.bounded _ sz (fun a ha => pos a (sub ha))
        (fun a ha b hb ab m => free a (sub ha) b (sub hb) ab (sub m))
    have le := RunnerPair.enough Nat.prime_two rigid two
    rw [show slots 6 2 = 1 by decide] at le
    have ne : (exceptions V 2).card ≠ 2 := fun h => no (RunnerPair.six V card pos free h)
    exact reduce tables ⟨card,pos,free,no⟩ (fun v mv => (top v mv).trans ub) (by omega)

theorem child (tables : Tables) (seven : RunnerHex.Seven) : H1 :=
  RunnerHex.child (bounded tables _ le_rfl) seven

theorem six (tables : Tables) (V : Finset ℕ) (card : V.card = 6) (pos : ∀ v ∈ V, 0 < v)
    (free : Free V) : Labels 6 V :=
  RunnerHex.six (bounded tables _ le_rfl) V card pos free

end RunnerPack.Fast
end
namespace RunnerPack.Fast
open RunnerPair (allPos)
theorem tested : Tables := by
  intro p hp f lo hi
  simp only [RunnerPrime.primes,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RunnerPair.member pass11 lo hi
  · exact RunnerPair.member pass17 lo hi
  · exact RunnerPair.member pass19 lo hi
  · exact RunnerPair.member pass23 lo hi
  · exact RunnerPair.member pass29 lo hi
  · exact RunnerPair.member pass31 lo hi
  · exact RunnerPair.member pass37 lo hi
  · exact RunnerPair.member pass41 lo hi
  · exact RunnerPair.member pass43 lo hi
  · exact RunnerPair.member pass47 lo hi
  · exact RunnerPair.member pass53 lo hi
end RunnerPack.Fast
namespace RunnerPack
open RunnerQuarter RunnerShift OMA.R_barely_lonely_runners_sum_triple_R2
theorem six (V : Finset ℕ) (card : V.card = 6) (pos : ∀ v ∈ V, 0 < v)
    (free : Free V) : Labels 6 V := Fast.six Fast.tested V card pos free
theorem smallChild (seven : RunnerHex.Seven) : H1 := Fast.child Fast.tested seven
end RunnerPack

-- ThirdPins.lean
section
/-! A third-grid obstruction for the seven-row plane.
Coordinates are scaled by three. A half-integral row remains safe
under every integer translation. -/
namespace RunnerThird
open RunnerPlane OMA.S_barely_lonely_runners_sum_triple

def Clear (x : ℝ) := 1/6 ≤ nearestIntDist (x/3)
def Pin (x : ℝ) := ∃ j : ℤ, x = j + 1/2

lemma Pin.safe {x : ℝ} (h : Pin x) : Clear x := by
  obtain ⟨j,rfl⟩ := h
  let k := round (((j : ℝ)+1/2)/3)
  change 1/6 ≤ |((j : ℝ)+1/2)/3-k|
  rcases le_or_gt (3*k) j with l|l
  · have r : 3*(k : ℝ) ≤ j := by exact_mod_cast l
    exact le_trans (by linarith) (le_abs_self _)
  have r : (j : ℝ)+1 ≤ 3*k := by exact_mod_cast (show j+1 ≤ 3*k by omega)
  exact le_trans (by linarith) (neg_le_abs _)

lemma Pin.add {x : ℝ} (h : Pin x) (i : ℤ) : Pin (x+i) := by
  obtain ⟨j,rfl⟩ := h
  refine ⟨j+i,?_⟩
  push_cast
  ring

lemma between (x : ℝ) (p : 0 < x) (sm : x ≤ 1/2) :
    ∃ j : ℤ, 1/3 ≤ j*x ∧ j*x ≤ 2/3 := by
  by_cases u : 1/3 ≤ x
  · exact ⟨1,by norm_num; constructor <;> linarith⟩
  have a := Int.le_ceil (1/(3*x))
  have b := Int.ceil_lt_add_one (1/(3*x))
  field_simp at a b
  exact ⟨⌈1/(3*x)⌉,by constructor <;> linarith⟩

lemma integral {x y : ℝ} (near : ∀ i : ℤ, nearestIntDist (x+i*y) < 1/6) :
    ∃ k : ℤ, y = k := by
  let k := round y
  let u := y - (k : ℝ)
  by_cases e : u = 0
  · exact ⟨k,sub_eq_zero.mp e⟩
  obtain ⟨j,a,b⟩ := between |u| (abs_pos.mpr e) (abs_sub_round y)
  obtain ⟨i,h⟩ : ∃ i : ℤ, (i : ℝ)*u = j*|u| := by
    rcases le_total 0 u with l|l
    · exact ⟨j,by rw [abs_of_nonneg l]⟩
    exact ⟨-j,by rw [abs_of_nonpos l]; push_cast; ring⟩
  have l := near 0
  simp only [Int.cast_zero,zero_mul,add_zero] at l
  obtain ⟨l₁,l₂⟩ := abs_lt.mp l
  obtain ⟨r₁,r₂⟩ := abs_lt.mp (near i)
  let z := round (x+i*y)-round x-i*k
  have form : (z : ℝ) = round (x+i*y) - (round x : ℝ) - i*k := by
    unfold z
    push_cast
    rfl
  unfold u at h
  have p : (0 : ℝ) < z := by rw [form]; linarith
  have q : (z : ℝ) < 1 := by rw [form]; linarith
  have p' : 0 < z := by exact_mod_cast p
  have q' : z < 1 := by exact_mod_cast q
  omega

def Trapped (z a b : Vec) := ∀ s t : ℝ, Pin (L a s t) → Pin (L b s t) → ¬Clear (L z s t)

theorem coefficients {z a b : Vec} (ab : D a b ≠ 0) (h : Trapped z a b) :
    ∃ r s : ℤ, 2 ∣ r+s ∧ D z b = 3*r*D a b ∧ D a z = 3*s*D a b := by
  let x : ℝ := D z b / (3*(D a b : ℝ))
  let y : ℝ := D a z / (3*(D a b : ℝ))
  have nz : (D a b : ℝ) ≠ 0 := by exact_mod_cast ab
  have near (i j : ℤ) : nearestIntDist ((x+y)/2+i*x+j*y) < 1/6 := by
    obtain ⟨s,t,l,r⟩ := span ab ((i : ℝ)+1/2) ((j : ℝ)+1/2)
    have e := expand z a b s t
    rw [l,r] at e
    have k : L z s t/3 = (x+y)/2+i*x+j*y := by
      unfold x y
      field_simp
      linarith
    rw [← k]
    exact lt_of_not_ge (h s t ⟨i,l⟩ ⟨j,r⟩)
  obtain ⟨r,hr⟩ := integral (x := (x+y)/2) (y := x) (fun i => by simpa using near i 0)
  obtain ⟨s,hs⟩ := integral (x := (x+y)/2) (y := y) (fun j => by simpa using near 0 j)
  have n : nearestIntDist (((r : ℝ)+s)/2) < 1/6 := by simpa [hr,hs] using near 0 0
  obtain ⟨l,u⟩ := abs_lt.mp n
  let k := round (((r : ℝ)+s)/2)
  have gap : |(r : ℝ)+s-2*k| < 1 := by
    unfold k
    rw [abs_lt]
    constructor <;> linarith
  have gap' : |r+s-2*k| < 1 := by exact_mod_cast gap
  rw [abs_lt] at gap'
  refine ⟨r,s,by omega,?_,?_⟩
  · have t : (D z b : ℝ) = 3*r*D a b := by
      unfold x at hr
      field_simp at hr
      linarith
    exact_mod_cast t
  have t : (D a z : ℝ) = 3*s*D a b := by
    unfold y at hs
    field_simp at hs
    linarith
  exact_mod_cast t

end RunnerThird
end


-- ThirdLines.lean
section
namespace RunnerThird
open RunnerPlane RunnerDouble RunnerGrid OMA.S_barely_lonely_runners_sum_triple

instance prime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev F := ZMod 3
def dirs : Fin 4 → Vec := ![(0,1),(1,0),(1,1),(1,2)]
def Dim (a : Vec) := 3 ∣ a.1 ∧ 3 ∣ a.2
def line (i : Fin 4) (x y : F) : F := ((dirs i).1 : F)*x + ((dirs i).2 : F)*y
lemma distinct : ∀ i j, i ≠ j → ¬3 ∣ D (dirs i) (dirs j) := by decide +kernel

lemma zero3 (x : ℤ) : (x : F) = 0 ↔ 3 ∣ x := by
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd x 3

def Rep (v : Vec) (i : Fin 4) :=
  ∃ r : F, r ≠ 0 ∧ (v.1 : F) = r*(dirs i).1 ∧ (v.2 : F) = r*(dirs i).2

lemma tagExists (v : Vec) (h : ¬Dim v) : ∃ i, Rep v i := by
  have check : ∀ x y : F, ¬(x = 0 ∧ y = 0) → ∃ (i : Fin 4) (r : F),
      r ≠ 0 ∧ x = r*(dirs i).1 ∧ y = r*(dirs i).2 := by decide +kernel
  exact check v.1 v.2 (by simpa only [zero3,Dim] using h)

noncomputable def tag (v : Vec) : Fin 4 := by
  classical
  exact if h : ¬Dim v then (tagExists v h).choose else 0

lemma tagged {v : Vec} (h : ¬Dim v) : Rep v (tag v) := by
  rw [tag,dif_pos h]
  exact (tagExists v h).choose_spec

lemma eqTag {v w : Vec} (hv : ¬Dim v) (hw : ¬Dim w) :
    tag v = tag w ↔ 3 ∣ D v w := by
  obtain ⟨r,hr,p,q⟩ := tagged hv
  obtain ⟨s,hs,u,v'⟩ := tagged hw
  have eq : (D v w : F) = r*s*(D (dirs (tag v)) (dirs (tag w)) : F) := by
    unfold D
    push_cast
    rw [p,q,u,v']
    ring
  rw [← zero3,eq,mul_eq_zero,zero3]
  constructor
  · intro e
    right
    rw [e]
    simp [D,mul_comm]
  intro h
  by_contra ne
  exact distinct _ _ ne (h.resolve_left (mul_ne_zero hr hs))

def dot (v : Vec) (x y : F) : ℤ := v.1*x.val+v.2*y.val

lemma avoid {v : Vec} (live : ¬Dim v) (n : ℤ) :
    ∃ c : F, ∀ x y : F, line (tag v) x y+c ≠ 0 → ¬3 ∣ n+dot v x y := by
  obtain ⟨r,hr,p,q⟩ := tagged live
  refine ⟨(n : F)/r,fun x y h d => ?_⟩
  have z := (zero3 _).mpr d
  simp only [dot,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,p,q] at z
  apply h
  unfold line
  field_simp
  linear_combination z

def shifted (v : Vec) (s t : ℝ) (x y : F) := Clear (L v (s+x.val) (t+y.val))

lemma sumDot (v : Vec) (s t : ℝ) (x y : F) :
    L v (s+x.val) (t+y.val) = L v s t + dot v x y := by
  unfold dot L
  push_cast
  ring


variable {a b c d z : Vec} {s t : ℝ}

lemma safeOf {u : ℝ} {j : ℤ} (h : |u-j| ≤ 1/2) (n : ¬3 ∣ j) : Clear u := by
  let k := round (u/3)
  change 1/6 ≤ |u/3-k|
  rw [abs_le] at h
  rcases le_or_gt (3*k) j with l|l
  · have r : 3*(k : ℝ)+1 ≤ j := by exact_mod_cast (show 3*k+1 ≤ j by omega)
    exact le_trans (by linarith) (le_abs_self _)
  have r : (j : ℝ)+1 ≤ 3*k := by exact_mod_cast (show j+1 ≤ 3*k by omega)
  exact le_trans (by linarith) (neg_le_abs _)

lemma mobile (ha : ¬Dim a) (s t : ℝ) :
    ∃ i : F, ∀ x y : F, line (tag a) x y+i ≠ 0 → shifted a s t x y := by
  let j := round (L a s t)
  obtain ⟨i,h⟩ := avoid ha j
  refine ⟨i,fun x y r => ?_⟩
  unfold shifted
  rw [sumDot]
  apply safeOf _ (h x y r)
  rw [Int.cast_add,add_sub_add_right_eq_sub]
  exact abs_sub_round _

lemma fixed (hz : Dim z) (ok : Clear (L z s t)) (x y : F) : shifted z s t x y := by
  have dv : 3 ∣ dot z x y :=
    dvd_add (dvd_mul_of_dvd_left hz.1 _) (dvd_mul_of_dvd_left hz.2 _)
  obtain ⟨k,hk⟩ := dv
  unfold shifted Clear
  rw [sumDot,hk]
  apply signedTransfer ok k
  left
  push_cast
  ring

lemma pinned (pa : Pin (L a s t)) (x y : F) : shifted a s t x y := by
  unfold shifted
  rw [sumDot]
  exact (pa.add _).safe

set_option maxHeartbeats 10000000 in
lemma shifts : ∀ i j k : Fin 4, j ≠ i → k ≠ i →
    ∀ u v w r : F, ∃ x y : F, line i x y + u ≠ 0 ∧ line i x y + v ≠ 0 ∧
      line j x y + w ≠ 0 ∧ line k x y + r ≠ 0 := by
  decide +kernel

lemma four (ha : ¬Dim a) (hb : ¬Dim b) (hc : ¬Dim c) (hd : ¬Dim d)
    (ab : tag a = tag b) (ca : tag c ≠ tag a) (da : tag d ≠ tag a) (s t : ℝ) :
    ∃ x y : F, shifted a s t x y ∧ shifted b s t x y ∧ shifted c s t x y ∧ shifted d s t x y := by
  obtain ⟨u,A⟩ := mobile ha s t
  obtain ⟨v,B⟩ := mobile hb s t
  obtain ⟨w,C⟩ := mobile hc s t
  obtain ⟨r,E⟩ := mobile hd s t
  obtain ⟨x,y,p,q,l,m⟩ := shifts _ _ _ ca da u v w r
  exact ⟨x,y,A _ _ p,B _ _ (ab ▸ q),C _ _ l,E _ _ m⟩

end RunnerThird
end


-- ThirdMove.lean
section
namespace RunnerThird
open RunnerPlane RunnerGrid

variable {a b c : ℤ} {x y u : ℝ}

lemma Clear.keep (h : Clear x) (ha : 3 ∣ a) (j : ℤ) : Clear (x+a*j) := by
  obtain ⟨i,rfl⟩ := ha
  apply signedTransfer h (i*j)
  left
  push_cast
  ring

lemma oneBan (x : ℝ) (a : ℤ) (h : 3 ∣ a → Clear x) :
    ∃ i : ℤ, ∀ j : ℤ, j%3 ≠ i → Clear (x+a*j) := by
  by_cases ha : 3 ∣ a
  · exact ⟨0,fun j _ => (h ha).keep ha j⟩
  let k := round x
  obtain ⟨i,hi⟩ : ∃ i : ℤ, ∀ j : ℤ, 3 ∣ k + a*j → j%3 = i := by
    have : a%3 = 1 ∨ a%3 = 2 := by omega
    rcases this with h|h
    · refine ⟨(-k)%3,fun j d => ?_⟩
      have l : 3 ∣ (a-1)*j := dvd_mul_of_dvd_left (by omega) _
      rw [sub_mul,one_mul] at l
      omega
    refine ⟨k%3,fun j d => ?_⟩
    have l : 3 ∣ (a+1)*j := dvd_mul_of_dvd_left (by omega) _
    rw [add_mul,one_mul] at l
    omega
  refine ⟨i,fun j ne => safeOf ?_ (fun d => ne (hi j d))⟩
  rw [Int.cast_add,Int.cast_mul,add_sub_add_right_eq_sub]
  exact abs_sub_round _

lemma twoBans (hx : 3 ∣ a → Clear x) (hy : 3 ∣ b → Clear y) :
    ∃ j : ℤ, Clear (x+a*j) ∧ Clear (y+b*j) := by
  obtain ⟨i,p⟩ := oneBan x a hx
  obtain ⟨k,q⟩ := oneBan y b hy
  obtain ⟨j,r,s⟩ : ∃ j : ℤ, j%3 ≠ i ∧ j%3 ≠ k := by
    by_contra! fail
    have := fail 0
    have := fail 1
    have := fail 2
    omega
  exact ⟨j,p j r,q j s⟩

lemma setPin (x : ℝ) (na : a ≠ 0) : ∃ t : ℝ, Pin (x+a*t) := by
  have nz : (a : ℝ) ≠ 0 := by exact_mod_cast na
  refine ⟨(1/2-x)/a,0,?_⟩
  push_cast
  field_simp
  ring

def Meets (x y : ℝ) (a b : ℤ) :=
  ∃ t : ℝ, Clear (x+a*t) ∧ Clear (y+b*t)

lemma pairMove (x y : ℝ) (na : a ≠ 0) (nb : b ≠ 0) : Meets x y a b := by
  generalize h : a.natAbs = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases da : 3 ∣ a
    · by_cases db : 3 ∣ b
      · obtain ⟨i,rfl⟩ := da
        obtain ⟨j,rfl⟩ := db
        obtain ⟨t,p,q⟩ := ih i.natAbs (by omega) (a := i) (b := j) (by omega) (by omega) rfl
        exact ⟨t/3,by push_cast; ring_nf at p ⊢; exact p,by push_cast; ring_nf at q ⊢; exact q⟩
      obtain ⟨t,p⟩ := setPin x na
      obtain ⟨j,r,q⟩ := twoBans (a := a) (b := b) (y := y+b*t)
        (fun _ => p.safe) (fun h => (db h).elim)
      exact ⟨t+j,by rw [mul_add,← add_assoc]; exact r,by rw [mul_add,← add_assoc]; exact q⟩
    obtain ⟨t,p⟩ := setPin y nb
    obtain ⟨j,r,q⟩ := twoBans (a := a) (b := b) (x := x+a*t)
      (fun h => (da h).elim) (fun _ => p.safe)
    exact ⟨t+j,by rw [mul_add,← add_assoc]; exact r,by rw [mul_add,← add_assoc]; exact q⟩

def Three (x y z : ℝ) (a b c : ℤ) :=
  ∃ t : ℝ, Clear (x+a*t) ∧ Clear (y+b*t) ∧ Clear (z+c*t)

lemma onThird (x y z : ℝ) (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (dc : 3 ∣ c) (some : ¬3 ∣ a ∨ ¬3 ∣ b) : Three x y z a b c := by
  obtain ⟨t,h,p⟩ : ∃ t : ℝ, (3 ∣ a → Clear (x+a*t)) ∧
      (3 ∣ b → Clear (y+b*t)) ∧ Clear (z+c*t) := by
    rcases some with ha|hb
    · obtain ⟨t,l,r⟩ := pairMove y z nb nc
      exact ⟨t,fun m => (ha m).elim,fun _ => l,r⟩
    obtain ⟨t,l,r⟩ := pairMove x z na nc
    exact ⟨t,fun _ => l,fun m => (hb m).elim,r⟩
  obtain ⟨j,r,s⟩ := twoBans h p.1
  refine ⟨t+j,?_,?_,?_⟩ <;> rw [mul_add,← add_assoc]
  · exact r
  · exact s
  exact p.2.keep dc j

theorem tripleMove (x y z : ℝ) (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) :
    Three x y z a b c := by
  generalize h : a.natAbs = n
  induction n using Nat.strong_induction_on generalizing a b c with
  | h n ih =>
    by_cases all : 3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c
    · obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ := all
      obtain ⟨t,p,q,r⟩ := ih i.natAbs (by omega) (a := i) (b := j) (c := k)
        (by omega) (by omega) (by omega) rfl
      refine ⟨t/3,?_,?_,?_⟩ <;> push_cast <;> ring_nf at * <;> assumption
    by_cases dc : 3 ∣ c
    · exact onThird x y z na nb nc dc (by omega)
    by_cases db : 3 ∣ b
    · obtain ⟨t,l,r,s⟩ := onThird x z y na nc nb db (Or.inr dc)
      exact ⟨t,l,s,r⟩
    obtain ⟨t,p⟩ := setPin x na
    obtain ⟨j,r,q⟩ := twoBans (a := b) (b := c) (x := y+b*t) (y := z+c*t)
      (fun h => (db h).elim) (fun h => (dc h).elim)
    refine ⟨t+j,?_,?_,?_⟩ <;> rw [mul_add,← add_assoc]
    · rw [← Int.cast_mul]
      exact (p.add _).safe
    · exact r
    exact q
end RunnerThird
end


-- ThirdCore.lean
section
namespace RunnerThird
open Finset RunnerPlane RunnerShift RunnerGrid RunnerQuarter
open OMA.S_barely_lonely_runners_sum_triple

structure Seven (V : Finset ℕ) (f : ℕ → Vec) : Prop where
  card : V.card = 7
  pos : ∀ a ∈ V, 0 < a
  free : Free V
  orig : On V f

def Wins (V : Finset ℕ) (f : ℕ → Vec) := ∃ s t : ℝ, ∀ a ∈ V, Clear (L (f a) s t)
def Spans (V : Finset ℕ) (f : ℕ → Vec) :=
  ∃ a ∈ V, ∃ b ∈ V, ¬3 ∣ D (f a) (f b)

variable {V W : Finset ℕ} {f : ℕ → Vec} {a b p : Vec}

lemma Seven.nz (h : Seven V f) {v : ℕ} (mv : v ∈ V) : f v ≠ (0,0) := by
  obtain ⟨s,t,orig⟩ := h.orig
  intro e
  have g := orig v mv
  simp [e,L] at g
  exact (h.pos _ mv).ne' (by exact_mod_cast g.symm)

lemma core (h : Seven V f) (sub : W ⊆ V) (small : W.card < 7) : Wins W f := by
  have ih : Below 7 := by
    intro S l u pos free
    by_cases six : S.card = 6
    · rw [six]
      exact RunnerPack.six S six pos free
    by_cases five : S.card = 5
    · rw [five]
      exact boundedFive RunnerSieve.bounded S five pos free
    exact fourPrior S l (by omega) pos free
  obtain ⟨u,good⟩ := prior 7 (by decide) ih W small (fun a m => h.pos a (sub m))
    (fun a ma b mb ne hs => h.free a (sub ma) b (sub mb) ne (sub hs))
  obtain ⟨s,t,orig⟩ := h.orig
  refine ⟨3*u*s,3*u*t,fun a m => ?_⟩
  have eq : L (f a) (3*u*s) (3*u*t)/3 = a*u := by
    rw [← orig a (sub m)]
    unfold L
    ring
  unfold Clear
  rw [eq]
  specialize good a m
  norm_num at good
  exact good

lemma Dim.zero (h : Dim a) (v : Vec) : 3 ∣ D a v :=
  dvd_sub (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2 _)

lemma nonzero (h : ¬3 ∣ D a b) : ¬Dim a ∧ ¬Dim b := by
  refine ⟨fun u => h (u.zero _),fun u => h ?_⟩
  rw [skew,dvd_neg]
  exact u.zero _

lemma enough (h : Seven V f) (span : Spans V f) (no : ¬Wins V f) (np : ¬Dim p) :
    (V.filter fun a => 3 ∣ D (f a) p).card ≤ 4 := by
  let W := V.filter fun a => 3 ∣ D (f a) p
  have sub : W ⊆ V := filter_subset _ _
  have lt : W.card < 7 := by
    rw [← h.card]
    apply card_lt_card
    refine ⟨sub,fun all => ?_⟩
    obtain ⟨a,ma,b,mb,k⟩ := span
    obtain ⟨na,nb⟩ := nonzero k
    exact k ((eqTag na nb).mp (((eqTag na np).mpr (mem_filter.mp (all ma)).2).trans
      ((eqTag nb np).mpr (mem_filter.mp (all mb)).2).symm))
  change W.card ≤ 4
  by_contra! big
  obtain ⟨s,t,g⟩ := core h sub lt
  choose! r avoid using fun a (ma : a ∈ V) => oneBan (L (f a) s t) (D (f a) p)
    (fun d => g a (mem_filter.mpr ⟨ma,d⟩))
  let E := V \ W
  have size : (E.image r).card < (Ico (0 : ℤ) 3).card := by
    apply lt_of_le_of_lt card_image_le
    rw [show E = V \ W from rfl,card_sdiff_of_subset sub,h.card]
    rw [show (Ico (0 : ℤ) 3).card = 3 by decide]
    omega
  obtain ⟨j,mj,nj⟩ := exists_mem_notMem_of_card_lt_card size
  apply no
  refine ⟨s+p.2*j,t-p.1*j,fun a ma => ?_⟩
  rw [RunnerDouble.move]
  by_cases w : a ∈ W
  · exact (g a w).keep (mem_filter.mp w).2 j
  apply avoid a ma j
  have := mem_Ico.mp mj
  rw [show j%3 = j by omega]
  exact fun eq => nj (mem_image.mpr ⟨a,mem_sdiff.mpr ⟨ma,w⟩,eq.symm⟩)

end RunnerThird
end


-- ThirdChoice.lean
section
namespace RunnerThird
open Finset RunnerPlane

abbrev Tags := ℕ → Fin 4

variable {U : Finset ℕ} {g : Tags} {K : Finset (Fin 4)} {k : ℕ}

def Cap (U : Finset ℕ) (g : Tags) (k : ℕ) :=
  ∀ i, (U.filter fun x => g x = i).card ≤ k

lemma outside (cap : Cap U g k) (small : K.card*k < U.card) :
    ∃ v ∈ U, g v ∉ K := by
  by_contra! cover
  have sub : U ⊆ K.biUnion (fun i => U.filter fun x => g x = i) := by
    intro x m
    exact mem_biUnion.mpr ⟨g x,cover x m,mem_filter.mpr ⟨m,rfl⟩⟩
  have h := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum (g := fun _ => k) (fun i _ => cap i)))
  rw [sum_const,smul_eq_mul] at h
  exact small.not_ge h

def Dup (U : Finset ℕ) (g : Tags) :=
  ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ g p = g q

lemma dup_of_cover (cover : ∀ v ∈ U, g v ∈ K) (lt : K.card < U.card) : Dup U g := by
  obtain ⟨a,ma,b,mb,ab,gab⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt cover
  exact ⟨a,ma,b,mb,ab,gab⟩

lemma selectFive (size : U.card = 5) (cap : Cap U g 2) (small : K.card ≤ 2) :
    ∃ v ∈ U, g v ∉ K ∧ Dup (U.erase v) g := by
  obtain ⟨p,mp,q,mq,pq,same⟩ := dup_of_cover (U := U) (K := univ) (g := g)
    (fun _ _ => mem_univ _) (by simp [size])
  let R := (U.erase p).erase q
  have sub : R ⊆ U := fun _ h => mem_of_mem_erase (mem_of_mem_erase h)
  have sr : R.card = 3 := by
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨pq.symm,mq⟩),card_erase_of_mem mp,size]
  by_cases all : ∀ v ∈ R, g v ∈ K
  · obtain ⟨a,ma,b,mb,ab,eq⟩ := dup_of_cover all (by omega)
    obtain ⟨v,mv,nv⟩ := outside (K := K) cap (by omega)
    have ne (x) (mx : x ∈ R) : x ≠ v := fun e => nv (e ▸ all x mx)
    exact ⟨v,mv,nv,a,mem_erase.mpr ⟨ne _ ma,sub ma⟩,b,
      mem_erase.mpr ⟨ne _ mb,sub mb⟩,ab,eq⟩
  push Not at all
  obtain ⟨v,mv,nv⟩ := all
  have vp := (mem_erase.mp (mem_of_mem_erase mv)).1
  have vq := (mem_erase.mp mv).1
  exact ⟨v,sub mv,nv,p,mem_erase.mpr ⟨vp.symm,mp⟩,q,mem_erase.mpr ⟨vq.symm,mq⟩,pq,same⟩

lemma Cap.unique (h : Cap U g 1) {x y : ℕ} (mx : x ∈ U) (my' : y ∈ U)
    (xy : x ≠ y) : g x ≠ g y := by
  intro e
  have sub : ({x,y} : Finset ℕ) ⊆ U.filter fun v => g v = g y := by
    simp [insert_subset_iff,mx,my',e]
  have := (card_le_card sub).trans (h (g y))
  simp [xy] at this

lemma Cap.third (h : Cap U g 2) {x y z : ℕ} (mx : x ∈ U) (my' : y ∈ U) (mz : z ∈ U)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (e : g x = g y) : g z ≠ g x := by
  intro t
  have sub : ({x,y,z} : Finset ℕ) ⊆ U.filter fun v => g v = g y := by
    simp [insert_subset_iff,mx,my',mz,t,e]
  have := (card_le_card sub).trans (h (g y))
  simp [xy,xz,yz] at this

end RunnerThird
end


-- ThirdSplit.lean
section
namespace RunnerThird
open Finset RunnerPlane

structure Parts (V U S : Finset ℕ) (f : ℕ → Vec) : Prop where
  total : U ∪ S = V
  apart : Disjoint U S
  live : ∀ i ∈ U, ¬Dim (f i)
  dark : ∀ i ∈ S, Dim (f i)

variable {V U S : Finset ℕ} {f : ℕ → Vec} {u v : ℕ}

def lose (V : Finset ℕ) (f : ℕ → Vec) : Finset ℕ :=
  V.filter fun i => 3 ∣ (f i).1 ∧ 3 ∣ (f i).2

lemma divide (V : Finset ℕ) (f : ℕ → Vec) : Parts V (V \ lose V f) (lose V f) f := by
  have sub : lose V f ⊆ V := filter_subset _ _
  refine ⟨sdiff_union_of_subset sub,disjoint_left.mpr (fun _ m => (mem_sdiff.mp m).2),?_,fun _ m => (mem_filter.mp m).2⟩
  intro v m d
  exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,d⟩)

lemma Parts.left (p : Parts V U S f) : U ⊆ V := p.total ▸ subset_union_left
lemma Parts.right (p : Parts V U S f) : S ⊆ V := p.total ▸ subset_union_right

lemma Parts.size (p : Parts V U S f) (h : Seven V f) : U.card + S.card = 7 := by
  rw [← card_union_of_disjoint p.apart,p.total,h.card]

lemma Parts.capacity (p : Parts V U S f) (h : Seven V f) (sp : Spans V f)
    (no : ¬Wins V f) (i : Fin 4) :
    (U.filter fun a => tag (f a) = i).card + S.card ≤ 4 ∨
      (U.filter fun a => tag (f a) = i) = ∅ := by
  let W := U.filter fun a => tag (f a) = i
  by_cases ne : W.Nonempty
  · left
    obtain ⟨v,mv⟩ := ne
    obtain ⟨uv,tv⟩ := mem_filter.mp mv
    have sub : W ∪ S ⊆ V.filter fun a => 3 ∣ D (f a) (f v) := by
      intro a m
      rcases mem_union.mp m with w|s
      · obtain ⟨ua,ta⟩ := mem_filter.mp w
        exact mem_filter.mpr ⟨p.left ua,(eqTag (p.live a ua) (p.live v uv)).mp (ta.trans tv.symm)⟩
      exact mem_filter.mpr ⟨p.right s,(p.dark a s).zero _⟩
    have ds : Disjoint W S := p.apart.mono_left (filter_subset _ _)
    rw [← card_union_of_disjoint ds]
    exact (card_le_card sub).trans (enough h sp no (p.live v uv))
  exact Or.inr (not_nonempty_iff_eq_empty.mp ne)

lemma Parts.bound (p : Parts V U S f) (h : Seven V f) (sp : Spans V f)
    (no : ¬Wins V f) :
    S.card ≤ 3 ∧ Cap U (fun a => tag (f a)) (4-S.card) := by
  have live : U.Nonempty := by
    obtain ⟨a,ma,b,mb,n⟩ := sp
    rw [← p.total] at ma
    exact ⟨a,(mem_union.mp ma).resolve_right (fun s => (nonzero n).1 (p.dark _ s))⟩
  obtain ⟨a,ma⟩ := live
  have ne : (U.filter fun v => tag (f v) = tag (f a)).Nonempty :=
    ⟨a,mem_filter.mpr ⟨ma,rfl⟩⟩
  have l := (p.capacity h sp no (tag (f a))).resolve_right ne.ne_empty
  have := card_pos.mpr ne
  refine ⟨by omega,fun i => ?_⟩
  change (U.filter fun x => tag (f x) = i).card ≤ 4-S.card
  rcases p.capacity h sp no i with b|e
  · omega
  rw [e,card_empty]
  omega

lemma Parts.blocked (p : Parts V U S f) (h : Seven V f) :
    ∃ K : Finset (Fin 4), K.card ≤ S.card ∧
      ∀ a ∈ U, tag (f a) ∉ K → ∀ z ∈ S, D (f z) (f a) ≠ 0 := by
  have one (z : ℕ) (mz : z ∈ S) : ∃ i : Fin 4,
      ∀ a ∈ U, D (f z) (f a) = 0 → tag (f a) = i := by
    by_cases some : ∃ b ∈ U, D (f z) (f b) = 0
    · obtain ⟨b,mb,e⟩ := some
      refine ⟨tag (f b),fun a ma q => ?_⟩
      apply (eqTag (p.live a ma) (p.live b mb)).mpr
      suffices D (f a) (f b) = 0 by rw [this]; exact dvd_zero _
      by_contra bad
      rcases alt (h.nz (p.right mz)) bad with l|l
      · exact l (by rw [skew,q,neg_zero])
      exact l (by rw [skew,e,neg_zero])
    push Not at some
    exact ⟨0,fun a ma q => (some a ma q).elim⟩
  choose! k hk using one
  refine ⟨S.image k,card_image_le,fun a ma out z mz d => ?_⟩
  exact out (mem_image.mpr ⟨z,mz,(hk z mz a ma d).symm⟩)

end RunnerThird
end


-- ThirdDark.lean
section
/-! Two or more vanishing rows modulo three. -/
namespace RunnerThird
open Finset RunnerPlane

variable {V U S : Finset ℕ} {f : ℕ → Vec} {a : ℕ}

def Flexible (W : Finset ℕ) (f : ℕ → Vec) :=
  ∀ s t : ℝ, ∃ x y : F, ∀ i ∈ W, shifted (f i) s t x y

lemma flexFour (p : Parts V U S f) (ma : a ∈ U) (len : U.card = 5)
    (cap : Cap U (fun v => tag (f v)) 2)
    (dup : Dup (U.erase a) (fun v => tag (f v))) : Flexible (U.erase a) f := by
  obtain ⟨b,mb,c,mc,bc,e⟩ := dup
  have cm := mem_erase.mpr ⟨bc.symm,mc⟩
  have size : (((U.erase a).erase b).erase c).card = 2 := by
    rw [card_erase_of_mem cm,card_erase_of_mem mb,card_erase_of_mem ma,len]
  obtain ⟨d,k,_,eq⟩ := card_eq_two.mp size
  have mb' := mem_of_mem_erase mb
  have mc' := mem_of_mem_erase mc
  have good {v : ℕ} (m : v ∈ ((U.erase a).erase b).erase c) :
      ¬Dim (f v) ∧ tag (f v) ≠ tag (f b) := by
    obtain ⟨vc,q⟩ := mem_erase.mp m
    obtain ⟨vb,r⟩ := mem_erase.mp q
    have mv := mem_of_mem_erase r
    exact ⟨p.live v mv,cap.third mb' mc' mv bc vb.symm vc.symm e⟩
  have gd := good (v := d) (by rw [eq]; simp)
  have gk := good (v := k) (by rw [eq]; simp)
  intro s t
  obtain ⟨x,y,B,C,D,K⟩ := four (p.live b mb') (p.live c mc') gd.1 gk.1 e gd.2 gk.2 s t
  refine ⟨x,y,fun v m => ?_⟩
  by_cases vb : v = b
  · rwa [vb]
  by_cases vc : v = c
  · rwa [vc]
  have r := mem_erase.mpr ⟨vc,mem_erase.mpr ⟨vb,m⟩⟩
  rw [eq,mem_insert,mem_singleton] at r
  rcases r with rfl|rfl <;> assumption

lemma flexThree (p : Parts V U S f) (ma : a ∈ U) (len : U.card = 4)
    (cap : Cap U (fun v => tag (f v)) 1) : Flexible (U.erase a) f := by
  have sz : (U.erase a).card = 3 := by rw [card_erase_of_mem ma,len]
  obtain ⟨b,c,d,bc,bd,_,eq⟩ := card_eq_three.mp sz
  have mb : b ∈ U := mem_of_mem_erase (a := a) (by rw [eq]; simp)
  have mc : c ∈ U := mem_of_mem_erase (a := a) (by rw [eq]; simp)
  have md : d ∈ U := mem_of_mem_erase (a := a) (by rw [eq]; simp)
  intro s t
  obtain ⟨x,y,B,_,C,D⟩ := four (p.live b mb) (p.live b mb) (p.live c mc) (p.live d md)
    rfl (cap.unique mc mb bc.symm) (cap.unique md mb bd.symm) s t
  refine ⟨x,y,fun v m => ?_⟩
  rw [eq,mem_insert,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl <;> assumption

lemma clearDark (len : S.card = 2 ∨ S.card = 3) (f : ℕ → Vec)
    (free : ∀ z ∈ S, D (f z) (f a) ≠ 0) :
    ∃ s t : ℝ, Pin (L (f a) s t) ∧ ∀ v ∈ S, Clear (L (f v) s t) := by
  obtain ⟨z,mz⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨s,t,r,_⟩ := span (rev (free z mz)) (1/2) 0
  have pick : ∃ j : ℝ, ∀ v ∈ S, Clear (L (f v) s t+D (f v) (f a)*j) := by
    rcases len with two|three
    · obtain ⟨b,c,_,eq⟩ := card_eq_two.mp two
      obtain ⟨j,B,C⟩ := pairMove (L (f b) s t) (L (f c) s t) (free b (by rw [eq]; simp))
        (free c (by rw [eq]; simp))
      refine ⟨j,fun v m => ?_⟩
      rw [eq,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl <;> assumption
    obtain ⟨b,c,d,_,_,_,eq⟩ := card_eq_three.mp three
    obtain ⟨j,B,C,D⟩ := tripleMove (L (f b) s t) (L (f c) s t) (L (f d) s t)
      (free b (by rw [eq]; simp)) (free c (by rw [eq]; simp)) (free d (by rw [eq]; simp))
    refine ⟨j,fun v m => ?_⟩
    rw [eq,mem_insert,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> assumption
  obtain ⟨j,hj⟩ := pick
  refine ⟨s+(f a).2*j,t-(f a).1*j,⟨0,?_⟩,fun v mv => ?_⟩
  · rw [RunnerDouble.along,r]; norm_num
  rw [RunnerDouble.move]
  exact hj v mv

theorem darkBound (h : Seven V f) (sp : Spans V f) (no : ¬Wins V f) :
    (lose V f).card ≤ 1 := by
  let S := lose V f
  let U := V \ S
  have p : Parts V U S f := divide V f
  obtain ⟨bound,cap⟩ := p.bound h sp no
  obtain ⟨K,small,allowed⟩ := p.blocked h
  have size := p.size h
  change S.card ≤ 1
  by_contra! big
  obtain ⟨a,ma,ok,flex⟩ : ∃ a ∈ U, tag (f a) ∉ K ∧ Flexible (U.erase a) f := by
    rcases (show S.card = 2 ∨ S.card = 3 by omega) with e|e
    · rw [e,show 4-2 = 2 by decide] at cap
      obtain ⟨v,mv,nv,dup⟩ := selectFive (K := K) (by omega) cap (by omega)
      exact ⟨v,mv,nv,flexFour p mv (by omega) cap dup⟩
    rw [e,show 4-3 = 1 by decide] at cap
    obtain ⟨v,mv,nv⟩ := outside (K := K) cap (by omega)
    exact ⟨v,mv,nv,flexThree p mv (by omega) cap⟩
  obtain ⟨s,t,pin,g⟩ := clearDark (by omega) f (allowed a ma ok)
  obtain ⟨x,y,q⟩ := flex s t
  apply no
  refine ⟨s+x.val,t+y.val,fun v mv => ?_⟩
  rw [← p.total,mem_union] at mv
  rcases mv with m|m
  · by_cases va : v = a
    · subst v; exact pinned pin x y
    exact q v (mem_erase.mpr ⟨va,m⟩)
  exact fixed (p.dark v m) (g v m) x y

end RunnerThird
end


-- ThirdParallel.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U : Finset ℕ} {f : ℕ → Vec} {p : Vec}

lemma variants (sp : Spans V f) (nz : p ≠ (0,0)) :
    ∃ a ∈ V, D (f a) p ≠ 0 := by
  obtain ⟨a,ma,b,mb,d⟩ := sp
  have ne : D (f a) (f b) ≠ 0 := by intro e; rw [e] at d; exact d (dvd_zero _)
  rcases alt nz ne with l|r
  · exact ⟨a,ma,l⟩
  exact ⟨b,mb,r⟩

lemma freeMove (s t : ℝ) (size : U.card ≤ 3) (ne : U.Nonempty)
    (good : ∀ a ∈ U, D (f a) p ≠ 0) :
    ∃ j : ℝ, ∀ v ∈ U, Clear (L (f v) s t+D (f v) p*j) := by
  obtain ⟨a,ma⟩ := ne
  obtain ⟨b,mb,c,mc,cover⟩ : ∃ b ∈ U, ∃ c ∈ U, ∀ x ∈ U, x = a ∨ x = b ∨ x = c := by
    by_cases all : ∀ x ∈ U, x = a
    · exact ⟨a,ma,a,ma,fun x m => Or.inl (all x m)⟩
    push Not at all
    obtain ⟨b,mb,ba⟩ := all
    by_cases pair : ∀ x ∈ U, x = a ∨ x = b
    · exact ⟨b,mb,b,mb,fun x m => (pair x m).imp_right Or.inl⟩
    push Not at pair
    obtain ⟨c,mc,ca,cb⟩ := pair
    have sub : ({a,b,c} : Finset ℕ) ⊆ U := by
      simp [insert_subset_iff,ma,mb,mc]
    have eq := eq_of_subset_of_card_le sub (by simpa [ba.symm,ca.symm,cb.symm] using size)
    exact ⟨b,mb,c,mc,fun x m => by simpa [← eq] using m⟩
  obtain ⟨j,A,B,C⟩ := tripleMove (L (f a) s t) (L (f b) s t) (L (f c) s t)
    (good a ma) (good b mb) (good c mc)
  refine ⟨j,fun v mv => ?_⟩
  rcases cover v mv with rfl|rfl|rfl <;> assumption

lemma parallel (h : Seven V f) (sp : Spans V f) (no : ¬Wins V f) (nz : p ≠ (0,0)) :
    (V.filter fun a => D (f a) p = 0).card ≤ 3 := by
  let W := V.filter fun a => D (f a) p = 0
  let E := V \ W
  have sub : W ⊆ V := filter_subset _ _
  obtain ⟨a,ma,ne⟩ := variants sp nz
  have out : a ∉ W := fun m => ne (mem_filter.mp m).2
  have lt : W.card < 7 := by
    rw [← h.card]
    exact card_lt_card ⟨sub,fun all => out (all ma)⟩
  change W.card ≤ 3
  by_contra! many
  have size : E.card ≤ 3 := by
    unfold E
    rw [card_sdiff_of_subset sub,h.card]
    omega
  obtain ⟨s,t,g⟩ := core h sub lt
  have good (b : ℕ) (m : b ∈ E) : D (f b) p ≠ 0 := by
    obtain ⟨l,r⟩ := mem_sdiff.mp m
    exact fun d => r (mem_filter.mpr ⟨l,d⟩)
  obtain ⟨j,jj⟩ := freeMove s t size ⟨a,mem_sdiff.mpr ⟨ma,out⟩⟩ good
  apply no
  refine ⟨s+p.2*j,t-p.1*j,fun b mb => ?_⟩
  rw [RunnerDouble.move]
  by_cases m : b ∈ W
  · rw [(mem_filter.mp m).2,Int.cast_zero,zero_mul,add_zero]
    exact g _ m
  exact jj _ (mem_sdiff.mpr ⟨mb,m⟩)

end RunnerThird
end


-- ThirdBridge.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U W T : Finset ℕ} {f : ℕ → Vec} {a b z : ℕ}

def Cluster (W : Finset ℕ) (f : ℕ → Vec) :=
  ∃ i : Fin 4, ∃ T ⊆ W, T.card = 3 ∧ ∀ v ∈ T, tag (f v) = i

def Miss (U : Finset ℕ) (f : ℕ → Vec) :=
  ∃ i : Fin 4, ∀ a ∈ U, tag (f a) ≠ i

lemma pairSafe (size : W.card = 4) (live : ∀ x ∈ W, ¬Dim (f x))
    (ma : a ∈ W) (mb : b ∈ W) (ne : a ≠ b) (eq : tag (f a) = tag (f b))
    (outside : ∀ v ∈ W, v ≠ a → v ≠ b → tag (f v) ≠ tag (f a)) : Flexible W f := by
  have bm := mem_erase.mpr ⟨ne.symm,mb⟩
  have len : ((W.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem bm,card_erase_of_mem ma,size]
  obtain ⟨c,d,_,e⟩ := card_eq_two.mp len
  have other {x : ℕ} (m : x ∈ (W.erase a).erase b) : ¬Dim (f x) ∧ tag (f x) ≠ tag (f a) := by
    obtain ⟨xb,u⟩ := mem_erase.mp m
    obtain ⟨xa,q⟩ := mem_erase.mp u
    exact ⟨live x q,outside x q xa xb⟩
  have C := other (x := c) (by rw [e]; simp)
  have E := other (x := d) (by rw [e]; simp)
  intro s t
  obtain ⟨x,y,pa,pb,pc,pd⟩ := four (live a ma) (live b mb) C.1 E.1 eq C.2 E.2 s t
  refine ⟨x,y,fun v mv => ?_⟩
  by_cases va : v = a
  · rwa [va]
  by_cases vb : v = b
  · rwa [vb]
  have rest := mem_erase.mpr ⟨vb,mem_erase.mpr ⟨va,mv⟩⟩
  rw [e,mem_insert,mem_singleton] at rest
  rcases rest with rfl|rfl <;> assumption

lemma flexibleOr (size : W.card = 4) (live : ∀ x ∈ W, ¬Dim (f x))
    (miss : Miss W f) : Flexible W f ∨ Cluster W f := by
  obtain ⟨i,hi⟩ := miss
  obtain ⟨a,ma,b,mb,ab,e⟩ := dup_of_cover (K := univ.erase i)
    (g := fun v => tag (f v)) (U := W)
    (fun v m => mem_erase.mpr ⟨hi v m,mem_univ _⟩) (by simp [size])
  by_cases out : ∀ v ∈ W, v ≠ a → v ≠ b → tag (f v) ≠ tag (f a)
  · exact Or.inl (pairSafe size live ma mb ab e out)
  push Not at out
  obtain ⟨c,mc,ca,cb,ec⟩ := out
  refine Or.inr ⟨tag (f a),{a,b,c},by simp [insert_subset_iff,ma,mb,mc],
    by simp [ab,ca.symm,cb.symm],?_⟩
  intro v m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl <;> solve | rfl | exact e.symm | exact ec

lemma losePair (p : Parts V U {z} f) (no : ¬Wins V f)
    (good : Flexible ((U.erase a).erase b) f) : Trapped (f z) (f a) (f b) := by
  intro s t pa pb safe
  obtain ⟨x,y,clear⟩ := good s t
  apply no
  refine ⟨s+x.val,t+y.val,fun v m => ?_⟩
  rw [← p.total,mem_union,mem_singleton] at m
  rcases m with m|rfl
  · by_cases va : v = a
    · subst v; exact pinned pa x y
    by_cases vb : v = b
    · subst v; exact pinned pb x y
    exact clear v (mem_erase.mpr ⟨vb,mem_erase.mpr ⟨va,m⟩⟩)
  exact fixed (p.dark _ (mem_singleton_self _)) safe x y

lemma clusterPair (p : Parts V U {z} f) (size : U.card = 6)
    (cap : Cap U (fun a => tag (f a)) 3) {i : Fin 4} (sub : T ⊆ U)
    (len : T.card = 3) (eq : ∀ v ∈ T, tag (f v) = i)
    {c : ℕ} (mc : c ∈ T) (ma : a ∈ U) (na : a ∉ T) :
    Flexible ((U.erase c).erase a) f := by
  have ac : a ≠ c := fun e => na (e.symm ▸ mc)
  have am := mem_erase.mpr ⟨ac,ma⟩
  have st : T ⊆ U.filter (fun x => tag (f x) = i) :=
    fun v m => mem_filter.mpr ⟨sub m,eq v m⟩
  have et := eq_of_subset_of_card_le st (by rw [len]; exact cap i)
  obtain ⟨u,v,uv,e⟩ := card_eq_two.mp (show (T.erase c).card = 2 by
    rw [card_erase_of_mem mc,len])
  have ms (x : ℕ) (m : x ∈ T.erase c) :
      x ∈ (U.erase c).erase a ∧ tag (f x) = i := by
    obtain ⟨xc,mx⟩ := mem_erase.mp m
    exact ⟨mem_erase.mpr ⟨fun h => na (h ▸ mx),mem_erase.mpr ⟨xc,sub mx⟩⟩,eq x mx⟩
  have l := ms u (by rw [e]; simp)
  have r := ms v (by rw [e]; simp)
  refine pairSafe (by rw [card_erase_of_mem am,card_erase_of_mem (sub mc),size])
    (fun x m => p.live x (mem_of_mem_erase (mem_of_mem_erase m))) l.1 r.1 uv
    (l.2.trans r.2.symm) ?_
  intro x m xu xv h
  obtain ⟨xc,mx⟩ := mem_erase.mp (mem_of_mem_erase m)
  have tx : x ∈ T := by rw [et]; exact mem_filter.mpr ⟨mx,h.trans l.2⟩
  have y := mem_erase.mpr ⟨xc,tx⟩
  rw [e,mem_insert,mem_singleton] at y
  exact y.elim xu xv

end RunnerThird
end


-- ThirdBounds.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U T : Finset ℕ} {f : ℕ → Vec} {x y w : Vec} {a b z : ℕ}

lemma strong (nz : w ≠ (0,0)) (trap : Trapped w x y) :
    6*|D x y| ≤ |D x w| + |D y w| := by
  by_cases d : D x y = 0
  · rw [d,abs_zero]; positivity
  obtain ⟨r,s,even,l,u⟩ := coefficients d trap
  have size : 2 ≤ |r|+|s| := by
    have := le_abs_self r
    have := neg_le_abs r
    have := le_abs_self s
    have := neg_le_abs s
    rcases alt nz d with m|m
    · have ne : s ≠ 0 := by intro h; rw [h] at u; simp [u] at m
      omega
    rw [skew] at m
    have ne : r ≠ 0 := by intro h; rw [h] at l; simp [l] at m
    omega
  rw [skew y w,abs_neg,l,u,abs_mul,abs_mul,abs_mul,abs_mul]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right size (abs_nonneg (D x y))]

lemma factor (n : D x w ≠ 0) (trap : Trapped w x y) : 3*|D x y| ≤ |D x w| := by
  by_cases d : D x y = 0
  · rw [d,abs_zero]; positivity
  obtain ⟨_,s,_,_,u⟩ := coefficients d trap
  have ne : s ≠ 0 := by intro e; rw [e] at u; simp [u] at n
  rw [u,abs_mul,abs_mul]
  have := abs_pos.mpr ne
  gcongr
  norm_num
  omega

def big (w : Vec) : Vec := (5*w.1,5*w.2)
lemma timesFive (x w : Vec) : D x (big w) = 5*D x w := by unfold D big; simp; ring

lemma bridge (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f)
    (no : ¬Wins V f) (sub : T ⊆ U) (len : T.card = 3) :
    ∃ c ∈ T, D (f c) (f z) ≠ 0 := by
  have mz : z ∈ V := p.right (mem_singleton_self _)
  have out : z ∉ T := fun m => disjoint_left.mp p.apart (sub m) (mem_singleton_self _)
  by_contra! fail
  have inc : insert z T ⊆ V.filter fun i => D (f i) (f z) = 0 := by
    intro i mi
    rcases mem_insert.mp mi with rfl|m
    · exact mem_filter.mpr ⟨mz,by simp [D,mul_comm]⟩
    exact mem_filter.mpr ⟨p.left (sub m),fail i m⟩
  have q := (card_le_card inc).trans (parallel h sp no (h.nz mz))
  rw [card_insert_of_notMem out,len] at q
  omega

theorem weak (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f)
    (no : ¬Wins V f) (miss : Miss U f) (a : ℕ) (ma : a ∈ U) (b : ℕ) (mb : b ∈ U) :
    RunnerHex.Tight (big (f z)) (f a) (f b) := by
  by_cases ab : a = b
  · subst b
    unfold RunnerHex.Tight
    rw [show D (f a) (f a) = 0 by simp [D,mul_comm],abs_zero]
    positivity
  have len : U.card = 6 := by simpa using p.size h
  have size : ((U.erase a).erase b).card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ab,mb⟩),card_erase_of_mem ma,len]
  have sub : (U.erase a).erase b ⊆ U := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  obtain ⟨j,r⟩ := miss
  rcases flexibleOr size (fun x m => p.live x (sub m)) ⟨j,fun x m => r x (sub m)⟩ with ok|cl
  · have nz := h.nz (p.right (mem_singleton_self z))
    have q := strong nz (losePair p no ok)
    unfold RunnerHex.Tight
    norm_num [timesFive,abs_mul]
    have := abs_nonneg (D (f a) (f b))
    omega
  obtain ⟨i,T,K,t,e⟩ := cl
  obtain ⟨c,mc,nc⟩ := bridge h sp p no (K.trans sub) t
  have cap : Cap U (fun x => tag (f x)) 3 := by simpa using (p.bound h sp no).2
  have good {v : ℕ} (u : v ∈ U) (o : v ∉ T) := clusterPair p len cap (K.trans sub) t e mc u o
  have la := factor nc (losePair p no (good ma fun m => (mem_erase.mp (mem_of_mem_erase (K m))).1 rfl))
  have lb := factor nc (losePair p no (good mb fun m => (mem_erase.mp (K m)).1 rfl))
  have := abs_nonneg (D (f c) (f z))
  apply RunnerHex.through (c := f c)
  · rw [timesFive]; exact mul_ne_zero (by decide) nc
  · norm_num [timesFive,abs_mul]; omega
  norm_num [timesFive,abs_mul]; omega

end RunnerThird
end


-- ThirdAll.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U S : Finset ℕ} {f : ℕ → Vec} {z : ℕ}

lemma different {w : Vec} {j : Fin 4} (h : ¬Dim w) (n : tag w ≠ j) : ¬3 ∣ D w (dirs j) := by
  obtain ⟨r,hr,a,b⟩ := tagged h
  have eq : (D w (dirs j) : F) = r * (D (dirs (tag w)) (dirs j) : F) := by
    unfold D
    push_cast
    rw [a,b]
    ring
  rw [← zero3,eq]
  exact mul_ne_zero hr (fun e => distinct _ _ n ((zero3 _).mp e))

lemma shiftSmall (p : Parts V U S f) (miss : Miss U f) (s t : ℝ)
    (small : ∀ a ∈ U, |L (f a) s t| ≤ 1/2)
    (base : ∀ a ∈ S, Clear (L (f a) s t)) : Wins V f := by
  obtain ⟨j,nj⟩ := miss
  let w := dirs j
  refine ⟨s+w.2*1,t-w.1*1,fun a ma => ?_⟩
  rw [RunnerDouble.move,mul_one]
  rw [← p.total,mem_union] at ma
  rcases ma with u|d
  · apply safeOf _ (different (p.live _ u) (nj a u))
    rw [add_sub_cancel_right]
    exact small _ u
  simpa only [Int.cast_one,mul_one] using (base a d).keep ((p.dark a d).zero w) 1

theorem oneMiss (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f)
    (miss : Miss U f) : Wins V f := by
  by_contra no
  have nz := h.nz (p.right (mem_singleton_self z))
  obtain ⟨a,ma,na⟩ := variants sp nz
  have ua : a ∈ U := by
    rw [← p.total,mem_union,mem_singleton] at ma
    exact ma.resolve_right fun e => na (by rw [e]; simp [D,mul_comm])
  obtain ⟨s,t,k,l⟩ := RunnerHex.intersect (weak h sp p no miss)
    ⟨a,ua,by rw [timesFive]; exact mul_ne_zero (by decide) na⟩
  have eq (v : Vec) : L v (5*s/2) (5*t/2) = 5*L v s t/2 := by unfold L; ring
  apply no
  apply shiftSmall p miss (5*s/2) (5*t/2)
  · intro b mb
    rw [eq,abs_le]
    obtain ⟨r,u⟩ := abs_le.mp (l b mb)
    constructor <;> linarith
  intro b mb
  obtain rfl := mem_singleton.mp mb
  have zz : 5*L (f b) s t = 1 := by
    rw [← k]
    unfold big L
    push_cast
    ring
  rw [eq,zz]
  exact Pin.safe ⟨0,by norm_num⟩

theorem allDirections (h : Seven V f) (sp : Spans V f) (p : Parts V U S f)
    (no : ¬Wins V f) : ∀ i : Fin 4, ∃ a ∈ U, tag (f a) = i := by
  intro i
  by_contra! fail
  have miss : Miss U f := ⟨i,fail⟩
  have size : S.card ≤ 1 := by
    have sub : S ⊆ lose V f := fun v m => mem_filter.mpr ⟨p.right m,p.dark v m⟩
    exact (card_le_card sub).trans (darkBound h sp no)
  apply no
  rcases eq_or_lt_of_le size with e|e
  · obtain ⟨z,rfl⟩ := card_eq_one.mp e
    exact oneMiss h sp p miss
  have nil := card_eq_zero.mp (show S.card = 0 by omega)
  apply shiftSmall p miss 0 0
  · intro a _
    norm_num [L]
  simp [nil]

end RunnerThird
end

-- ThirdHalf.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U S : Finset ℕ} {f : ℕ → Vec} {a b z : ℕ} {q : Vec}

lemma mixed (v p q : Vec) (ok : OddD v p ∨ ¬3 ∣ D v q) :
    Clear (L v (3*(p.2 : ℝ)/2+q.2) (-3*(p.1 : ℝ)/2-q.1)) := by
  rw [show L v (3*(p.2 : ℝ)/2+q.2) (-3*(p.1 : ℝ)/2-q.1) =
    3*(D v p : ℝ)/2+D v q by unfold D L; push_cast; ring]
  by_cases o : OddD v p
  · apply Pin.safe
    apply Pin.add
    have eq : D v p = 2*(D v p/2)+1 := by have := o.mod; omega
    have r : (D v p : ℝ) = 2*((D v p/2 : ℤ) : ℝ)+1 := by exact_mod_cast eq
    exact ⟨3*(D v p/2)+1,by push_cast; linarith⟩
  have e : D v p = 2*(D v p/2) := by have := evenD o; omega
  have r : (D v p : ℝ) = 2*((D v p/2 : ℤ) : ℝ) := by exact_mod_cast e
  have n := ok.resolve_left o
  apply safeOf (j := 3*(D v p/2)+D v q)
  · push_cast
    rw [abs_le]
    constructor <;> linarith
  omega

def Single (U : Finset ℕ) (f : ℕ → Vec) (c : ℕ) :=
  c ∈ U ∧ ∀ x ∈ U, tag (f x) = tag (f c) → x = c

lemma hitEach (p : Parts V U S f) (no : ¬Wins V f)
    (moves : ∀ v ∈ S, OddD (f v) q) (j : Fin 4) :
    ∃ v ∈ U, tag (f v) = j ∧ ¬OddD (f v) q := by
  by_contra! fail
  apply no
  refine ⟨_,_,fun v m => mixed (f v) q (dirs j) ?_⟩
  rw [← p.total,mem_union] at m
  rcases m with u|d
  · by_cases eq : tag (f v) = j
    · exact Or.inl (fail v u eq)
    exact Or.inr (different (p.live v u) eq)
  exact Or.inl (moves v d)

lemma otherColor {x y : Vec} (nx : ¬Zero x) (ny : ¬Zero y) :
    ∃ q : Vec, OddD x q ∧ OddD y q := by
  have test : ∀ a b : Fin 3, ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide
  let g : Fin 3 → Vec := ![red,green,blue]
  have code {w : Vec} (n : ¬Zero w) : ∃ i, color w = g i := by
    rcases colored n with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    exact ⟨2,e⟩
  obtain ⟨a,ea⟩ := code nx
  obtain ⟨b,eb⟩ := code ny
  obtain ⟨c,ca,cb⟩ := test a b
  have val : ∀ i, ¬Zero (g i) := by unfold RunnerPlane.Zero; dsimp [g]; decide +kernel
  have dif : ∀ i j, i ≠ j → g i ≠ color (g j) := by dsimp [g]; decide +kernel
  refine ⟨g c,odd_iff.mpr ⟨nx,val _,?_⟩,odd_iff.mpr ⟨ny,val _,?_⟩⟩
  · rw [ea]; exact dif _ _ ca
  rw [eb]; exact dif _ _ cb

lemma singleEven (p : Parts V U {z} f) (no : ¬Wins V f) (odd : ¬Zero (f z))
    (sa : Single U f a) : Zero (f a) := by
  by_contra n
  obtain ⟨w,mz,ma⟩ := otherColor odd n
  obtain ⟨v,m,e,h⟩ := hitEach p no (q := w) (by simpa using mz) (tag (f a))
  exact h (by rwa [sa.2 v m e])

end RunnerThird
end


-- ThirdEven.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U T : Finset ℕ} {f : ℕ → Vec} {a b z : ℕ} {x y w : Vec}

lemma leastTag (size : U.card = 6) (full : ∀ i, ∃ a ∈ U, tag (f a) = i) :
    ∃ a, Single U f a := by
  classical
  let G (i : Fin 4) := U.filter fun v => tag (f v) = i
  have sum : ∑ i, (G i).card = U.card := by
    simpa [G] using (card_eq_sum_card_fiberwise (s := U)
      (t := (univ : Finset (Fin 4))) (f := fun v => tag (f v)) (fun _ _ => mem_univ _)).symm
  obtain ⟨i,lo⟩ : ∃ i, (G i).card ≤ 1 := by
    by_contra! large
    have l := sum_le_sum (s := (univ : Finset (Fin 4))) (f := fun _ => 2)
      (g := fun j => (G j).card) (fun j _ => large j)
    simp [sum,size] at l
  obtain ⟨a,ma,e⟩ := full i
  exact ⟨a,ma,fun x mx h => card_le_one.mp lo x (mem_filter.mpr ⟨mx,h.trans e⟩)
    a (mem_filter.mpr ⟨ma,e⟩)⟩

lemma groupOutside (size : U.card = 6) (full : ∀ i, ∃ a ∈ U, tag (f a) = i)
    {j : Fin 4} (sub : T ⊆ U) (len : T.card = 3) (eq : ∀ v ∈ T, tag (f v) = j)
    (mb : b ∈ U) (out : b ∉ T) : Single U f b := by
  classical
  let W := U \ T
  let g := fun v => tag (f v)
  have sw : W.card = 3 := by unfold W; rw [card_sdiff_of_subset sub,size,len]
  have cover : univ.erase j ⊆ W.image g := by
    intro i m
    obtain ⟨a,ma,e⟩ := full i
    exact mem_image.mpr ⟨a,mem_sdiff.mpr ⟨ma,fun t =>
      (mem_erase.mp m).1 (e.symm.trans (eq _ t))⟩,e⟩
  have rangeEq := eq_of_subset_of_card_le cover (card_image_le.trans (by simp [sw]))
  have inj : Set.InjOn g (W : Set ℕ) := card_image_iff.mp (by rw [← rangeEq]; simp [sw])
  have mw : b ∈ W := mem_sdiff.mpr ⟨mb,out⟩
  have ne := (mem_erase.mp (rangeEq.symm ▸ (mem_image_of_mem g mw) : g b ∈ univ.erase j)).1
  exact ⟨mb,fun x mx e => inj (show x ∈ W from mem_sdiff.mpr
    ⟨mx,fun m => ne (e.symm.trans (eq x m))⟩) mw e⟩

lemma detCombo (d : D x y ≠ 0) (trap : Trapped w x y) (p : Vec) :
    ∃ r s : ℤ, 2 ∣ r+s ∧ D w p = 3*r*D x p + 3*s*D y p := by
  obtain ⟨r,s,e,h,k⟩ := coefficients d trap
  refine ⟨r,s,e,?_⟩
  apply mul_left_cancel₀ d
  rw [mul_add,← mul_assoc _ (3*r),← mul_assoc _ (3*s),mul_comm (D x y) (3*r),
    mul_comm (D x y) (3*s),← h,← k]
  unfold D
  ring

lemma singleTrap (p : Parts V U {z} f) (h : Seven V f) (sp : Spans V f)
    (no : ¬Wins V f) (sa : Single U f a) (mb : b ∈ U) (nb : ¬Single U f b) :
    D (f a) (f b) ≠ 0 ∧ Trapped (f z) (f a) (f b) := by
  have ba : b ≠ a := fun e => nb (e.symm ▸ sa)
  have d : D (f a) (f b) ≠ 0 := by
    intro zero
    apply ba
    apply sa.2 b mb
    apply (eqTag (p.live b mb) (p.live a sa.1)).mpr
    rw [skew,zero,neg_zero]
    exact dvd_zero _
  have size : U.card = 6 := by simpa using p.size h
  have sub : (U.erase a).erase b ⊆ U := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  have len : ((U.erase a).erase b).card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ba,mb⟩),card_erase_of_mem sa.1,size]
  have miss : Miss ((U.erase a).erase b) f := ⟨tag (f a),fun v m e =>
    (mem_erase.mp (mem_of_mem_erase m)).1 (sa.2 v (sub m) e)⟩
  refine ⟨d,losePair p no ?_⟩
  rcases flexibleOr len (fun v m => p.live _ (sub m)) miss with good|⟨j,T,t,l,e⟩
  · exact good
  exact (nb (groupOutside size (allDirections h sp p no) (t.trans sub) l e mb
    (fun m => (mem_erase.mp (t m)).1 rfl))).elim

theorem darkEven (h : Seven V f) (sp : Spans V f) (full : Full V f)
    (p : Parts V U {z} f) (no : ¬Wins V f) : Zero (f z) := by
  by_contra odd
  obtain ⟨a,sa⟩ := leastTag (by simpa using p.size h) (allDirections h sp p no)
  have ea := singleEven p no odd sa
  obtain ⟨b,mb,ob⟩ := full.partner odd
  have ub : b ∈ U := by
    rw [← p.total,mem_union,mem_singleton] at mb
    exact mb.resolve_right ob.different
  have nb : ¬ Single U f b := fun sb => (odd_iff.mp ob).1 (singleEven p no odd sb)
  obtain ⟨d,t⟩ := singleTrap p h sp no sa ub nb
  obtain ⟨r,s,_,k⟩ := detCombo d t (f b)
  rw [show D (f b) (f b) = 0 by unfold D; ring,mul_zero,add_zero] at k
  have e := ea.mod (f b)
  have j := ob.swap.mod
  rw [k,Int.mul_emod,e] at j
  simp at j
end RunnerThird
end


-- ThirdCount.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V : Finset ℕ} {f : ℕ → Vec}

def evenRows (V : Finset ℕ) (f : ℕ → Vec) :=
  V.filter fun v => (f v).1%2 = 0 ∧ (f v).2%2 = 0

def side (V : Finset ℕ) (f : ℕ → Vec) (p : Vec) :=
  V.filter fun v => D (f v) p%2 = 0

lemma sideBound (live : ∀ v ∈ V, ¬Dim (f v)) (no : ¬Wins V f) (q : Vec) :
    4 ≤ (side V f q).card := by
  have p : Parts V V ∅ f := ⟨by simp,by simp,live,by simp⟩
  have sub : univ ⊆ (side V f q).image fun v => tag (f v) := by
    intro i _
    obtain ⟨v,m,e,n⟩ := hitEach p no (q := q) (by simp) i
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨m,evenD n⟩,e⟩
  simpa using (card_le_card sub).trans card_image_le

lemma sideSum (V : Finset ℕ) (f : ℕ → Vec) :
    (side V f red).card + (side V f green).card + (side V f blue).card =
      V.card + 2*(evenRows V f).card := by
  classical
  unfold side evenRows
  simp only [card_filter, ← sum_add_distrib, mul_sum]
  rw [show V.card = ∑ _v ∈ V, (1:ℕ) by simp, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  simp only [D,red,green,blue,mul_one,mul_zero,sub_zero,zero_sub]
  split_ifs <;> omega

theorem evenLower (h : Seven V f) (no : ¬Wins V f) (live : ∀ v ∈ V, ¬Dim (f v)) :
    3 ≤ (evenRows V f).card := by
  have := sideSum V f
  have := sideBound live no red
  have := sideBound live no green
  have := sideBound live no blue
  have := h.card
  omega

lemma oddExists (full : Full V f) {p : Vec} (n : ¬Zero p) :
    ∃ a ∈ V, OddD (f a) p := by
  obtain ⟨a,ma,b,mb,d⟩ := full
  obtain ⟨na,nb,ab⟩ := odd_iff.mp d
  by_cases e : color (f a) = color p
  · exact ⟨b,mb,odd_iff.mpr ⟨nb,n,fun t => ab (e.trans t.symm)⟩⟩
  exact ⟨a,ma,odd_iff.mpr ⟨na,n,e⟩⟩

lemma halfWay (x : ℝ) {d : ℤ} (odd : |d|%2 = 1) (bad : ¬Clear x) :
    Clear (x+d*(3/2)) := by
  have n : |x/3 - round (x/3)| < 1/6 := lt_of_not_ge bad
  by_contra fail
  have k : |(x+d*(3/2))/3-round ((x+d*(3/2))/3)| < 1/6 := lt_of_not_ge fail
  obtain ⟨l,r⟩ := abs_lt.mp n
  obtain ⟨a,b⟩ := abs_lt.mp k
  have m : |(d+2*round (x/3)-2*round ((x+d*(3/2))/3) : ℤ)| < 1 := by
    have e : |(d:ℝ)+2*round (x/3)-2*round ((x+d*(3/2))/3)| < 1 :=
      abs_lt.mpr ⟨by linarith,by linarith⟩
    exact_mod_cast e
  rw [abs_lt] at m
  rcases le_total 0 d with p|p
  · rw [abs_of_nonneg p] at odd; omega
  rw [abs_of_nonpos p] at odd; omega

lemma halfStay {x : ℝ} {d : ℤ} (e : d%2 = 0) (g : Clear x) :
    Clear (x+d*(3/2)) := by
  apply RunnerGrid.signedTransfer g (d/2)
  left
  have r : (d : ℝ) = 2*((d/2 : ℤ) : ℝ) := by exact_mod_cast (show d = 2*(d/2) by omega)
  linarith

lemma sideTop (h : Seven V f) (no : ¬Wins V f) (full : Full V f)
    {q : Vec} (n : ¬Zero q) : (side V f q).card ≤ 5 := by
  obtain ⟨a,ma,o⟩ := oddExists full n
  have sub : side V f q ⊆ V := filter_subset _ _
  have out : a ∉ side V f q := fun m => by have := (mem_filter.mp m).2; have := o.mod; omega
  have small : (side V f q).card < 7 := by
    rw [← h.card]; exact card_lt_card ⟨sub,fun eq => out (eq ma)⟩
  by_contra! six
  have left : V \ side V f q = {a} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ma,out⟩))
      (by rw [card_sdiff_of_subset sub,h.card,card_singleton]; omega)
  obtain ⟨s,t,g⟩ := core h sub small
  have bad : ¬Clear (L (f a) s t) := by
    intro r
    apply no
    refine ⟨s,t,fun v m => ?_⟩
    by_cases k : v ∈ side V f q
    · exact g v k
    have e := mem_sdiff.mpr ⟨m,k⟩
    rw [left,mem_singleton] at e
    rwa [e]
  apply no
  refine ⟨s+q.2*(3/2),t-q.1*(3/2),fun v m => ?_⟩
  rw [RunnerDouble.move]
  by_cases k : v ∈ side V f q
  · exact halfStay (mem_filter.mp k).2 (g v k)
  have e := mem_sdiff.mpr ⟨m,k⟩
  rw [left,mem_singleton] at e
  rw [e]
  exact halfWay _ o bad

theorem evenUpper (h : Seven V f) (no : ¬Wins V f) (full : Full V f) :
    (evenRows V f).card ≤ 4 := by
  have := sideSum V f
  have := sideTop h no full (q := red) (by unfold RunnerPlane.Zero; decide)
  have := sideTop h no full (q := green) (by unfold RunnerPlane.Zero; decide)
  have := sideTop h no full (q := blue) (by unfold RunnerPlane.Zero; decide)
  have := h.card
  omega

end RunnerThird
end


-- ThirdMiddle.lean
section
namespace RunnerThird
open Finset RunnerPlane

def Both (x : ℝ) : Prop := ∀ j : ℤ, Clear (x+j*(3/2))

variable {V : Finset ℕ} {f : ℕ → Vec} {a b : ℕ} {s t : ℝ}

lemma Both.more {x : ℝ} (g : Both x) (i : ℤ) : Both (x+i*(3/2)) := by
  intro j
  rw [show x+i*(3/2)+j*(3/2) = x+((i+j : ℤ):ℝ)*(3/2) by push_cast; ring]
  exact g _

lemma colorsFour (h : Seven V f) (full : Full V f) (no : ¬Wins V f)
    (four : (evenRows V f).card = 4)
    (ma : a ∈ V) (na : ¬Zero (f a)) (mb : b ∈ V) (nb : ¬Zero (f b)) (ne : a ≠ b) :
    OddD (f a) (f b) := by
  by_contra fail
  let W := evenRows V f
  have sub : W ⊆ side V f (f b) := fun v m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,RunnerPlane.Zero.mod (mem_filter.mp m).2 _⟩
  have ma' : a ∈ side V f (f b) := mem_filter.mpr ⟨ma,evenD fail⟩
  have mb' : b ∈ side V f (f b) := mem_filter.mpr ⟨mb,diag _⟩
  have size := (card_le_card (insert_subset ma' (insert_subset mb' sub))).trans
    (sideTop h no full nb)
  have x : a ∉ W := fun m => na (mem_filter.mp m).2
  have y : b ∉ W := fun m => nb (mem_filter.mp m).2
  rw [card_insert_of_notMem (by simp [ne,x]),card_insert_of_notMem y,four] at size
  omega

lemma multiple (h : Seven V f) (full : Full V f) (no : ¬Wins V f)
    (four : (evenRows V f).card = 4)
    (ma : a ∈ V) (na : ¬Zero (f a))
    (g : ∀ v ∈ evenRows V f, Clear (L (f v) s t)) : ¬Both (L (f a) s t) := by
  intro free
  let E := evenRows V f
  have sub : E ⊆ V := filter_subset _ _
  have out : a ∈ V \ E := mem_sdiff.mpr ⟨ma,fun m => na (mem_filter.mp m).2⟩
  have len : ((V \ E).erase a).card = 2 := by
    rw [card_erase_of_mem out,card_sdiff_of_subset sub,h.card,four]
  obtain ⟨b,c,bc,e⟩ := card_eq_two.mp len
  have odd {v} (m : v ∈ (V \ E).erase a) : v ∈ V ∧ ¬Zero (f v) := by
    obtain ⟨u,n⟩ := mem_sdiff.mp (mem_of_mem_erase m)
    exact ⟨u,fun z => n (mem_filter.mpr ⟨u,z⟩)⟩
  obtain ⟨mb,nb⟩ := odd (v := b) (by rw [e]; simp)
  obtain ⟨mc,nc⟩ := odd (v := c) (by rw [e]; simp)
  have d := colorsFour h full no four mb nb mc nc bc
  obtain ⟨x,y,ev,mid,good⟩ : ∃ x y, (∀ v ∈ E, Clear (L (f v) x y)) ∧
      Both (L (f a) x y) ∧ Clear (L (f b) x y) := by
    by_cases k : Clear (L (f b) s t)
    · exact ⟨s,t,g,free,k⟩
    refine ⟨s+(f c).2*(3/2),t-(f c).1*(3/2),fun v m => ?_,?_,?_⟩ <;> rw [RunnerDouble.move]
    · exact halfStay (RunnerPlane.Zero.mod (mem_filter.mp m).2 _) (g v m)
    · exact free.more _
    exact halfWay _ d k
  obtain ⟨u,v,ev',ga,gb,gc⟩ : ∃ u v, (∀ i ∈ E, Clear (L (f i) u v)) ∧
      Clear (L (f a) u v) ∧ Clear (L (f b) u v) ∧ Clear (L (f c) u v) := by
    by_cases k : Clear (L (f c) x y)
    · exact ⟨x,y,ev,by simpa using mid 0,good,k⟩
    refine ⟨x+(f b).2*(3/2),y-(f b).1*(3/2),fun i m => ?_,?_,?_,?_⟩ <;> rw [RunnerDouble.move]
    · exact halfStay (RunnerPlane.Zero.mod (mem_filter.mp m).2 _) (ev i m)
    · exact mid _
    · exact halfStay (diag _) good
    exact halfWay _ d.swap k
  apply no
  refine ⟨u,v,fun i m => ?_⟩
  by_cases k : i ∈ E
  · exact ev' i k
  by_cases ia : i = a
  · rwa [ia]
  have r := mem_erase.mpr ⟨ia,mem_sdiff.mpr ⟨m,k⟩⟩
  rw [e,mem_insert,mem_singleton] at r
  rcases r with rfl|rfl <;> assumption

end RunnerThird
end


-- ThirdKernel.lean
section
namespace RunnerThird
open RunnerPlane Finset OMA.S_barely_lonely_runners_sum_triple

lemma close {x : ℝ} (m : ¬ Both x) (n : ¬ Both (2*x)) :
    ∃ k : ℤ, |x-3*k/2| < 1/4 := by
  unfold Both at m n
  push Not at m n
  obtain ⟨i,hi⟩ := m
  obtain ⟨j,hj⟩ := n
  let a := round ((x+i*(3/2))/3)
  let b := round ((2*x+j*(3/2))/3)
  obtain ⟨l,r⟩ := abs_lt.mp (show |(x+i*(3/2))/3-a| < 1/6 from lt_of_not_ge hi)
  obtain ⟨u,v⟩ := abs_lt.mp (show |(2*x+j*(3/2))/3-b| < 1/6 from lt_of_not_ge hj)
  have d : |2*(2*a-i)-(2*b-j)| < 1 := by
    have e : |2*(2*(a:ℝ)-i)-(2*b-j)| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact_mod_cast e
  rw [abs_lt] at d
  have e : 2*(2*(a:ℝ)-i) = 2*b-j := by exact_mod_cast (show 2*(2*a-i) = 2*b-j by omega)
  refine ⟨2*a-i,?_⟩
  rw [abs_lt]
  push_cast
  constructor <;> linarith

lemma rescue {x : ℝ} {d : ℤ} (o : |d|%2 = 1) (m : ¬Both x) (n : ¬Both (2*x)) :
    Both (x+d*(3/4)) := by
  obtain ⟨k,h⟩ := close m n
  intro j
  let u := round ((x+d*(3/4)+j*(3/2))/3)
  have ne : 1 ≤ |2*k+d+2*j-4*u| := by
    rw [le_abs]
    rcases le_total 0 d with p|p
    · rw [abs_of_nonneg p] at o; omega
    rw [abs_of_nonpos p] at o; omega
  have dist : 1 ≤ |2*(k:ℝ)+d+2*j-4*u| := by exact_mod_cast ne
  change 1/6 ≤ |(x+d*(3/4)+j*(3/2))/3-u|
  rw [abs_lt] at h
  rcases le_abs.mp dist with l|l
  · exact (show 1/6 ≤ (x+d*(3/4)+j*(3/2))/3-u by linarith).trans (le_abs_self _)
  exact le_trans (by linarith) (neg_le_abs _)

variable {V : Finset ℕ} {f : ℕ → Vec}

lemma doubleEven (h : Seven V f) (four : (evenRows V f).card = 4) :
    ∃ s t, (∀ v ∈ evenRows V f, Clear (L (f v) s t)) ∧
      ∀ v ∈ evenRows V f, Clear (L (f v) (2*s) (2*t)) := by
  have sub : evenRows V f ⊆ V := filter_subset _ _
  obtain ⟨u,g⟩ := RunnerPair.Short.result _ four (fun v m => h.pos _ (sub m))
    (fun a ma b mb ne r => h.free a (sub ma) b (sub mb) ne (sub r))
  obtain ⟨s,t,o⟩ := h.orig
  refine ⟨3*u*s,3*u*t,fun v m => ?_,fun v m => ?_⟩
  · have eq : L (f v) (3*u*s) (3*u*t)/3 = v*u := by rw [← o v (sub m)]; unfold L; ring
    unfold Clear
    rw [eq]
    simpa [RunnerDouble.Clear] using (g v m).1
  have eq : L (f v) (2*(3*u*s)) (2*(3*u*t))/3 = v*(2*u) := by
    rw [← o v (sub m)]; unfold L; ring
  unfold Clear
  rw [eq]
  simpa [RunnerDouble.Clear] using (g v m).2

theorem noKernel (h : Seven V f) (full : Full V f) (no : ¬Wins V f)
    (four : (evenRows V f).card = 4) {q : Vec} (nq : ¬Zero q) :
    ∃ v ∈ evenRows V f, ¬4 ∣ D (f v) q := by
  by_contra! ker
  obtain ⟨a,ma,o⟩ := oddExists full nq
  have na := (odd_iff.mp o).1
  obtain ⟨s,t,g,l⟩ := doubleEven h four
  have bad := multiple h full no four ma na g
  have twice := multiple h full no four ma na l
  rw [show L (f a) (2*s) (2*t) = 2*L (f a) s t by unfold L; ring] at twice
  apply multiple h full no four ma na (s := s+q.2*(3/4)) (t := t-q.1*(3/4))
  · intro v m
    rw [RunnerDouble.move]
    obtain ⟨k,hk⟩ := ker v m
    apply RunnerGrid.signedTransfer (g v m) k
    left
    rw [hk]
    push_cast
    ring
  rw [RunnerDouble.move]
  exact rescue o bad twice
end RunnerThird
end


-- ThirdQuarter.lean
section
namespace RunnerThird
open Finset RunnerPlane OMA.S_barely_lonely_runners_sum_triple

variable {V : Finset ℕ} {f : ℕ → Vec} {a : ℕ}

lemma quarterTest {d k : ℤ} (h : (d%2 = 0 ∧ ¬3 ∣ k) ∨ (d%2 = 1 ∧ 3 ∣ k)) :
    Both (d*(3/4 : ℝ)+k) := by
  intro j
  let z := round (((d:ℝ)*(3/4)+k+j*(3/2))/3)
  have lower : 2 ≤ |3*d+4*k+6*j-12*z| := by rw [le_abs]; omega
  have r : 2 ≤ |3*(d:ℝ)+4*k+6*j-12*z| := by exact_mod_cast lower
  change 1/6 ≤ |((d:ℝ)*(3/4)+k+j*(3/2))/3-z|
  rcases le_abs.mp r with t|t
  · exact le_trans (by linarith) (le_abs_self _)
  exact le_trans (by linarith) (neg_le_abs _)

lemma quarterGood {d k : ℤ} (even : d%2 = 0) (h : ¬3 ∣ k ∨ ¬4 ∣ d) :
    Clear (d*(3/4 : ℝ)+k) := by
  let z := round (((d:ℝ)*(3/4)+k)/3)
  have lower : 2 ≤ |3*d+4*k-12*z| := by rw [le_abs]; omega
  have r : 2 ≤ |3*(d:ℝ)+4*k-12*z| := by exact_mod_cast lower
  change 1/6 ≤ |((d:ℝ)*(3/4)+k)/3-z|
  rcases le_abs.mp r with t|t
  · exact le_trans (by linarith) (le_abs_self _)
  exact le_trans (by linarith) (neg_le_abs _)

lemma hitSame {v : Vec} {i : Fin 4} (n : ¬Dim v) (e : tag v = i) :
    3 ∣ D v (dirs i) := by
  obtain ⟨r,_,l,h⟩ := tagged n
  rw [← e,← zero3]
  unfold D
  push_cast
  rw [l,h]
  ring

lemma testAt (h : Seven V f) (full : Full V f) (no : ¬Wins V f)
    (four : (evenRows V f).card = 4) (live : ∀ v ∈ V, ¬Dim (f v))
    (ma : a ∈ V) (na : ¬Zero (f a)) (q : Vec) (i : Fin 4)
    (hit : ∀ e ∈ evenRows V f, tag (f e) = i → ¬4 ∣ D (f e) q)
    (matchTag : tag (f a) = i ↔ OddD (f a) q) : False := by
  let w := dirs i
  let s : ℝ := q.2*(3/4 : ℝ)+w.2
  let t : ℝ := -(q.1 : ℝ)*(3/4)-w.1
  have eq (v : Vec) : L v s t = D v q*(3/4 : ℝ)+D v w := by
    unfold L D s t
    push_cast
    ring
  apply multiple h full no four ma na (s := s) (t := t)
  · intro v m
    rw [eq]
    apply quarterGood (RunnerPlane.Zero.mod (mem_filter.mp m).2 _)
    by_cases same : tag (f v) = i
    · exact Or.inr (hit _ m same)
    exact Or.inl (different (live _ (mem_filter.mp m).1) same)
  rw [eq]
  apply quarterTest
  by_cases same : tag (f a) = i
  · exact Or.inr ⟨(matchTag.mp same).mod,hitSame (live _ ma) same⟩
  exact Or.inl ⟨evenD (mt matchTag.mpr same),different (live _ ma) same⟩

lemma changeSide {x y p : Vec} (o : OddD x p) (hit : ¬4 ∣ D y x) :
    ∃ q, OddD x q ∧ ¬4 ∣ D y q := by
  by_cases d : 4 ∣ D y p
  · refine ⟨(p.1+x.1,p.2+x.2),?_,?_⟩
    · unfold OddD at *
      rwa [show D x (p.1+x.1,p.2+x.2) = D x p by unfold D; dsimp; ring]
    rw [show D y (p.1+x.1,p.2+x.2) = D y p + D y x by unfold D; dsimp; ring]
    omega
  exact ⟨p,o,d⟩

theorem fourOut (h : Seven V f) (full : Full V f) (no : ¬Wins V f)
    (four : (evenRows V f).card = 4) (live : ∀ v ∈ V, ¬Dim (f v)) : False := by
  classical
  have ff := full
  obtain ⟨a,ma,b,_,o⟩ := ff
  have na := (odd_iff.mp o).1
  have T := testAt h full no four live ma na
  let g (v : ℕ) := tag (f v)
  have cover : (evenRows V f).image g = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra missing
    have hit (q : Vec) (v : ℕ) (m : v ∈ evenRows V f) (e : tag (f v) = i) :
        ¬4 ∣ D (f v) q := (missing (mem_image.mpr ⟨v,m,e⟩)).elim
    by_cases t : tag (f a) = i
    · exact T _ i (hit (f b)) (iff_of_true t o)
    exact T _ i (hit (f a)) (iff_of_false t (fun n => n.different rfl))
  have inj : Set.InjOn g (evenRows V f : Set ℕ) :=
    card_image_iff.mp (by rw [cover,four]; simp)
  obtain ⟨e,me,hit⟩ := noKernel h full no four na
  have useQ (q : Vec) (k : ¬4 ∣ D (f e) q) :
      ¬(tag (f a) = tag (f e) ↔ OddD (f a) q) := by
    apply T q (tag (f e))
    intro v m same
    rwa [inj m me same]
  by_cases t : tag (f a) = tag (f e)
  · obtain ⟨q,oq,k⟩ := changeSide o hit
    exact useQ _ k (iff_of_true t oq)
  exact useQ _ hit (iff_of_false t (fun n => n.different rfl))
end RunnerThird
end


-- ThirdThree.lean
section
namespace RunnerThird
open Finset RunnerPlane
variable {V W : Finset ℕ} {f : ℕ → Vec} {a b : ℕ} {s t : ℝ}

lemma liftTwo (ab : OddD (f a) (f b))
    (ok : ∀ v ∈ W, Clear (L (f v) s t) ∧ (Zero (f v) ∨ Both (L (f v) s t))) :
    Wins (insert a (insert b W)) f := by
  have atNext {x y : ℝ} (g : ∀ v ∈ W, Clear (L (f v) x y) ∧ (Zero (f v) ∨ Both (L (f v) x y)))
      (q : Vec) : ∀ v ∈ W, Clear (L (f v) (x+q.2*(3/2)) (y-q.1*(3/2))) ∧
      (Zero (f v) ∨ Both (L (f v) (x+q.2*(3/2)) (y-q.1*(3/2)))) := by
    intro v m
    rw [RunnerDouble.move]
    obtain ⟨good,z|both⟩ := g v m
    · exact ⟨halfStay (z.mod _) good,Or.inl z⟩
    exact ⟨both _,Or.inr (both.more _)⟩
  obtain ⟨x,y,good,pa⟩ : ∃ x y, (∀ v ∈ W, Clear (L (f v) x y) ∧ (Zero (f v) ∨ Both (L (f v) x y))) ∧
      Clear (L (f a) x y) := by
    by_cases k : Clear (L (f a) s t)
    · exact ⟨s,t,ok,k⟩
    refine ⟨_,_,atNext ok (f b),?_⟩
    rw [RunnerDouble.move]
    exact halfWay _ ab k
  by_cases k : Clear (L (f b) x y)
  · exact ⟨x,y,by simp only [forall_mem_insert]; exact ⟨pa,k,fun v m => (good v m).1⟩⟩
  refine ⟨x+(f a).2*(3/2),y-(f a).1*(3/2),?_⟩
  simp only [forall_mem_insert]
  refine ⟨?_,?_,fun v m => (atNext good (f a) v m).1⟩ <;> rw [RunnerDouble.move]
  · exact halfStay (diag _) pa
  exact halfWay _ ab.swap k

lemma threeAt (p : Parts V V ∅ f) (no : ¬Wins V f)
    {i : Fin 4} (miss : ∀ e ∈ evenRows V f, tag (f e) ≠ i) {q : Vec} (n : ¬Zero q) :
    ∃ v ∈ V, tag (f v) = i ∧ color (f v) = color q ∧ ¬Zero (f v) := by
  obtain ⟨v,m,t,r⟩ := hitEach p no (q := q) (by simp) i
  have nz : ¬Zero (f v) := fun z => miss v (mem_filter.mpr ⟨m,z⟩) t
  exact ⟨v,m,t,Classical.byContradiction fun d => r (odd_iff.mpr ⟨nz,n,d⟩),nz⟩

theorem threeOut (h : Seven V f) (no : ¬Wins V f)
    (three : (evenRows V f).card = 3) (live : ∀ v ∈ V, ¬Dim (f v)) : False := by
  classical
  let E := evenRows V f
  have sub : E ⊆ V := filter_subset _ _
  have small : (E.image (fun e => tag (f e))).card < (univ : Finset (Fin 4)).card :=
    lt_of_le_of_lt card_image_le (by simp [E,three])
  obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card small
  have miss (e) (m : e ∈ E) (t : tag (f e) = i) := out (mem_image.mpr ⟨e,m,t⟩)
  have p : Parts V V ∅ f := ⟨by simp,by simp,live,by simp⟩
  obtain ⟨a,ma,ta,ea,na⟩ := threeAt p no miss (q := red) (by unfold RunnerPlane.Zero; decide)
  obtain ⟨b,mb,tb,eb,nb⟩ := threeAt p no miss (q := green) (by unfold RunnerPlane.Zero; decide)
  obtain ⟨c,mc,tc,ec,nc⟩ := threeAt p no miss (q := blue) (by unfold RunnerPlane.Zero; decide)
  have ab : OddD (f a) (f b) := odd_iff.mpr ⟨na,nb,by rw [ea,eb]; decide⟩
  have ac : OddD (f a) (f c) := odd_iff.mpr ⟨na,nc,by rw [ea,ec]; decide⟩
  have bc : OddD (f b) (f c) := odd_iff.mpr ⟨nb,nc,by rw [eb,ec]; decide⟩
  let U := insert a (insert b (insert c E))
  have su : U ⊆ V := insert_subset ma (insert_subset mb (insert_subset mc sub))
  have sz : U.card = 6 := by
    have oa : a ∉ E := fun m => na (mem_filter.mp m).2
    have ob : b ∉ E := fun m => nb (mem_filter.mp m).2
    have oc : c ∉ E := fun m => nc (mem_filter.mp m).2
    unfold U
    rw [card_insert_of_notMem (by simp [ab.different,ac.different,oa]),
      card_insert_of_notMem (by simp [bc.different,ob]),card_insert_of_notMem oc,three]
  obtain ⟨d,md,outd⟩ := exists_mem_notMem_of_card_lt_card (show U.card < V.card by rw [sz,h.card]; decide)
  have nd : ¬Zero (f d) := fun z => outd (by simp [U,show d ∈ E from mem_filter.mpr ⟨md,z⟩])
  have cover := eq_of_subset_of_card_le (insert_subset md su)
    (by rw [card_insert_of_notMem outd,sz,h.card])
  have tryIt {x y z : ℕ} (xy : OddD (f x) (f y)) (xz : OddD (f x) (f z))
      (xd : OddD (f x) (f d)) (my' : y ∈ V) (mz : z ∈ V)
      (ty : tag (f y) = i) (tz : tag (f z) = i) :
      Wins (insert x (insert d (insert y (insert z E)))) f := by
    let q := f x
    let w := dirs i
    let s := q.2*(3/4 : ℝ)+w.2
    let t := -(q.1 : ℝ)*(3/4)-w.1
    have eq (v : Vec) : L v s t = D v q*(3/4 : ℝ)+D v w := by
      unfold L D s t; push_cast; ring
    apply liftTwo (s := s) (t := t) xd
    intro v mv
    rw [eq]
    rcases mem_insert.mp mv with rfl|m
    · have r := quarterTest (Or.inr ⟨xy.swap.mod,hitSame (live _ my') ty⟩)
      exact ⟨by simpa using r 0,Or.inr r⟩
    rcases mem_insert.mp m with rfl|m
    · have r := quarterTest (Or.inr ⟨xz.swap.mod,hitSame (live _ mz) tz⟩)
      exact ⟨by simpa using r 0,Or.inr r⟩
    have zero : Zero (f v) := (mem_filter.mp m).2
    exact ⟨quarterGood (zero.mod _) (Or.inl (different (live _ (sub m)) (miss _ m))),Or.inl zero⟩
  apply no
  rw [← cover]
  unfold U
  by_cases ad : OddD (f a) (f d)
  · rw [insert_comm d a]
    exact tryIt ab ac ad mb mc tb tc
  have bd : OddD (f b) (f d) := by
    apply odd_iff.mpr
    refine ⟨nb,nd,fun e => ad (odd_iff.mpr ⟨na,nd,?_⟩)⟩
    rw [← e]
    exact (odd_iff.mp ab).2.2
  rw [insert_comm a b,insert_comm d b]
  exact tryIt ab.swap bc bd ma mc ta tc

end RunnerThird
end


-- ThirdEscape.lean
section
/-! Any obstruction on a saturated plane has a single exceptional
row. The six live rows have a common 1/5 margin, so a small transverse
correction would suffice to fit the last one. -/
namespace RunnerThird
open Finset RunnerPlane RunnerShift OMA.S_barely_lonely_runners_sum_triple

variable {V U : Finset ℕ} {f : ℕ → Vec} {z : ℕ}

lemma bright (h : Seven V f) (full : Full V f) (live : ∀ v ∈ V, ¬Dim (f v)) :
    Wins V f := by
  by_contra no
  have lo := evenLower h no live
  have hi := evenUpper h no full
  rcases (show (evenRows V f).card = 3 ∨ (evenRows V f).card = 4 by omega) with e|e
  · exact threeOut h no e live
  exact fourOut h full no e live

lemma exceptional (h : Seven V f) (full : Full V f) (sp : Spans V f) (no : ¬Wins V f) :
    ∃ z ∈ V, Parts V (V.erase z) {z} f ∧ 6 ∣ (f z).1 ∧ 6 ∣ (f z).2 := by
  have some : (lose V f).Nonempty := by
    by_contra fail
    apply no
    exact bright h full fun v m e => fail ⟨v,mem_filter.mpr ⟨m,e⟩⟩
  have sz := card_pos.mpr some
  have hi := darkBound h sp no
  obtain ⟨z,eq⟩ := card_eq_one.mp (show (lose V f).card = 1 by omega)
  have p := divide V f
  rw [eq,sdiff_singleton_eq_erase] at p
  obtain ⟨a,b⟩ := darkEven h sp full p no
  obtain ⟨c,d⟩ := p.dark z (mem_singleton_self z)
  exact ⟨z,p.right (mem_singleton_self _),p,by omega,by omega⟩

lemma escape {x y : ℝ} (p : Parts V U {z} f) (base : RunnerHex.Aim U f)
    (target : L (f z) x y = 1) (sm : ∀ v ∈ U, |L (f v) x y| ≤ 1/5) : Wins V f := by
  obtain ⟨s,t,h⟩ := base
  let r (a : ℕ) := L (f a) s t
  let d (a : ℕ) := L (f a) x y/6
  have far : 1/6 ≤ nearestIntDist (d z) := by
    unfold d
    rw [target]
    convert Pin.safe (show Pin (1/2) from ⟨0,by norm_num⟩) using 1
    unfold Clear
    norm_num
  have ok (a) (m : a ∈ U) :
      1/6 ≤ nearestIntDist (r a) ∧ 1/6 ≤ nearestIntDist (r a+d a) ∧
        1/6 ≤ nearestIntDist (r a-d a) := by
    have b : 1/5 ≤ nearestIntDist (r a) := h a m
    refine ⟨by linarith,stable b ?_⟩
    apply le_trans (round_le _ 0)
    rw [Int.cast_zero,sub_zero]
    unfold d
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [sm a m]
  have useAt (u v : ℝ) (g : ℕ → ℝ) (eq : ∀ a, L (f a) u v = g a)
      (w : 1/6 ≤ nearestIntDist (g z)) (other : ∀ a ∈ U, 1/6 ≤ nearestIntDist (g a)) :
      Wins V f := by
    refine ⟨3*u,3*v,fun a ma => ?_⟩
    unfold Clear
    rw [show L (f a) (3*u) (3*v)/3 = L (f a) u v by unfold L; ring,eq]
    rw [← p.total,mem_union,mem_singleton] at ma
    rcases ma with m|rfl
    · exact other _ m
    exact w
  rcases shiftChoice (y := r z) (by norm_num) far with g|g|g
  · exact useAt s t r (fun _ => rfl) g (fun a m => (ok a m).1)
  · exact useAt (s+x/6) (t+y/6) (fun a => r a + d a)
      (fun a => by unfold r d L; ring) g (fun a m => (ok a m).2.1)
  exact useAt (s-x/6) (t-y/6) (fun a => r a - d a)
    (fun a => by unfold r d L; ring) g (fun a m => (ok a m).2.2)

theorem loose (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f) (no : ¬Wins V f) :
    ∃ a ∈ U, ∃ b ∈ U, ¬RunnerHex.Tight (f z) (f a) (f b) := by
  by_contra! tight
  obtain ⟨s,t,orig⟩ := h.orig
  have six : RunnerHex.Six U f :=
    ⟨by simpa using p.size h,fun v m => h.pos v (p.left m),
      fun a ma b mb ne k => h.free a (p.left ma) b (p.left mb) ne (p.left k),
      s,t,fun v m => orig v (p.left m)⟩
  obtain ⟨i,mi,j,mj,d⟩ := sp
  have sub {a} (m : a ∈ V) (live : ¬Dim (f a)) : a ∈ U := by
    rw [← p.total,mem_union] at m
    exact m.resolve_right (fun k => live (p.dark a k))
  have k : D (f i) (f j) ≠ 0 := by intro e; rw [e] at d; exact d (dvd_zero _)
  have ui := sub mi (nonzero d).1
  have uj := sub mj (nonzero d).2
  have some : ∃ a ∈ U, D (f a) (f z) ≠ 0 := by
    rcases alt (h.nz (p.right (mem_singleton_self _))) k with l|l
    · exact ⟨_,ui,l⟩
    exact ⟨_,uj,l⟩
  obtain ⟨x,y,l,r⟩ := RunnerHex.intersect tight some
  exact no (escape p (RunnerHex.rankTwo six ui uj k) l r)

end RunnerThird
end


-- ThirdGroups.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U T : Finset ℕ} {f : ℕ → Vec} {a b z : ℕ}

noncomputable def isolated (U : Finset ℕ) (f : ℕ → Vec) : Finset ℕ := by
  classical
  exact U.filter (Single U f)

lemma inIso : a ∈ isolated U f ↔ Single U f a := by
  classical
  simp only [isolated,mem_filter,and_iff_right_of_imp (fun h : Single U f a => h.1)]
lemma isoSub : isolated U f ⊆ U := fun _ m => (inIso.mp m).1

lemma counts (len : U.card = 6) (full : ∀ i, ∃ x ∈ U, tag (f x) = i) :
    2 ≤ (isolated U f).card ∧ (isolated U f).card ≤ 3 := by
  classical
  let g (x : ℕ) := tag (f x)
  let G (i : Fin 4) := U.filter fun x => g x = i
  let S := isolated U f
  have inj : Set.InjOn g (S : Set ℕ) := fun x mx y my e =>
    (inIso.mp my).2 _ (inIso.mp mx).1 e
  have sc : (S.image g).card = S.card := card_image_iff.mpr inj
  have sum : ∑ i, (G i).card = 6 := by
    rw [← len]
    exact (card_eq_sum_card_fiberwise (s := U)
      (t := (univ : Finset (Fin 4))) (f := g) (fun _ _ => mem_univ _)).symm
  have small (i : Fin 4) : 2 ≤ (G i).card + if i ∈ S.image g then 1 else 0 := by
    obtain ⟨x,mx,e⟩ := full i
    have m : x ∈ G i := mem_filter.mpr ⟨mx,e⟩
    have pos := card_pos.mpr (show (G i).Nonempty from ⟨x,m⟩)
    split
    · omega
    rename_i out
    by_contra! bad
    have le : (G i).card ≤ 1 := by omega
    exact out (mem_image.mpr ⟨x,inIso.mpr ⟨mx,fun y my r =>
      card_le_one.mp le y (mem_filter.mpr ⟨my,r.trans e⟩) x m⟩,e⟩)
  have bound := sum_le_sum (s := univ) (fun i _ => small i)
  rw [sum_add_distrib,sum,← card_filter,show univ.filter (fun i => i ∈ S.image g) =
    S.image g by ext; simp,sc] at bound
  have b : 8 ≤ 6 + S.card := by simpa using bound
  have upper : S.card ≤ 4 := by rw [← sc]; exact (card_le_univ _).trans (by simp)
  change 2 ≤ S.card ∧ S.card ≤ 3
  by_contra! bad
  have all : S.image g = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [sc]; simp; omega)
  have sub : U ⊆ S := by
    intro a m
    obtain ⟨y,my,e⟩ := mem_image.mp (show g a ∈ S.image g by rw [all]; simp)
    rwa [(inIso.mp my).2 a m e.symm]
  have := card_le_card sub
  omega

lemma isoBridge (p : Parts V U {z} f) (h : Seven V f) (sp : Spans V f)
    (no : ¬Wins V f) : ∃ c, Single U f c ∧ D (f c) (f z) ≠ 0 := by
  have size : U.card = 6 := by simpa using p.size h
  have n := (counts size (allDirections h sp p no)).1
  obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp (show 1 < (isolated U f).card by omega)
  have sa := inIso.mp ma
  have sb := inIso.mp mb
  have d : D (f a) (f b) ≠ 0 := by
    intro e
    exact ab (sb.2 a sa.1 ((eqTag (p.live _ sa.1) (p.live _ sb.1)).mpr
      (by rw [e]; exact dvd_zero _)))
  rcases alt (h.nz (p.right (mem_singleton_self _))) d with l|l
  · exact ⟨_,sa,l⟩
  exact ⟨_,sb,l⟩

lemma repBridge (p : Parts V U {z} f) (h : Seven V f) (sp : Spans V f)
    (no : ¬Wins V f) : ∃ c ∈ U, ¬Single U f c ∧ D (f c) (f z) ≠ 0 := by
  have size : U.card = 6 := by simpa using p.size h
  have n := (counts size (allDirections h sp p no)).2
  have k : 3 ≤ (U \ isolated U f).card := by
    rw [card_sdiff_of_subset isoSub,size]; omega
  obtain ⟨T,sub,l⟩ := exists_subset_card_eq k
  have inc : T ⊆ U := sub.trans sdiff_subset
  obtain ⟨c,mc,nc⟩ := bridge h sp p no inc l
  exact ⟨_,inc mc,fun s => (mem_sdiff.mp (sub mc)).2 (inIso.mpr s),nc⟩

end RunnerThird
end


-- ThirdUnit.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U : Finset ℕ} {f : ℕ → Vec} {a b z : ℕ} {w x y c : Vec}

lemma Trapped.flip (h : Trapped w x y) : Trapped w y x :=
  fun s t hy hx => h s t hx hy

lemma tightOfTrap (nz : w ≠ (0,0)) (t : Trapped w x y) : RunnerHex.Tight w x y := by
  have := strong nz t
  unfold RunnerHex.Tight
  have := abs_nonneg (D x y)
  omega

def UnitPair (w c x : Vec) : Prop := ∃ r s : ℤ, 2 ∣ r+s ∧ |s| = 1 ∧
  ∀ v : Vec, D w v = 3*r*D c v + 3*s*D x v

lemma unitOr (ne : D c w ≠ 0) (t : Trapped w c x) :
    5*|D c x| ≤ |D c w| ∨ UnitPair w c x := by
  by_cases z : D c x = 0
  · left; rw [z,abs_zero]; positivity
  obtain ⟨r,s,e,l,u⟩ := coefficients z t
  by_cases small : |s| = 1
  · refine Or.inr ⟨r,s,e,small,fun v => ?_⟩
    apply mul_left_cancel₀ z
    rw [mul_add,← mul_assoc _ (3*r),← mul_assoc _ (3*s),mul_comm (D c x) (3*r),
      mul_comm (D c x) (3*s),← l,← u]
    unfold D
    ring
  left
  have ns : s ≠ 0 := by intro h; rw [h] at u; simp [u] at ne
  have := abs_pos.mpr ns
  have big : 5 ≤ 3*|s| := by omega
  rw [u,abs_mul,abs_mul]
  norm_num
  exact mul_le_mul_of_nonneg_right big (abs_nonneg _)

lemma unitFrom (no : ¬RunnerHex.Tight w x y) (ne : D c w ≠ 0)
    (l : Trapped w c x) (r : Trapped w c y) : UnitPair w c x ∨ UnitPair w c y := by
  rcases unitOr ne l with a|a
  · rcases unitOr ne r with b|b
    · exact (no (RunnerHex.through ne a b)).elim
    exact Or.inr b
  exact Or.inl a

lemma unitParity (u : UnitPair w c x) (ev : Zero w) : color c = color x := by
  obtain ⟨r,s,e,k,h⟩ := u
  have calcD (p : Vec) : D c p%2 = D x p%2 := by
    have a := ev.mod p
    rw [h,Int.add_emod,Int.mul_emod,Int.mul_emod (3*s)] at a
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at k
    have h1 : 3*r%2 = 1 := by omega
    have h2 : 3*s%2 = 1 := by omega
    rw [h1,h2,one_mul,one_mul] at a
    omega
  have r := calcD red
  have g := calcD green
  simp only [D,red,green,mul_one,mul_zero,zero_sub,sub_zero] at r g
  simp only [color,Prod.mk.injEq]
  omega

theorem forcedUnit (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f) (no : ¬Wins V f) :
    ∃ i ∈ U, ∃ j ∈ U, Single U f i ∧ ¬Single U f j ∧
      (UnitPair (f z) (f i) (f j) ∨ UnitPair (f z) (f j) (f i)) := by
  classical
  obtain ⟨a,ma,b,mb,bad⟩ := loose h sp p no
  have nz := h.nz (p.right (mem_singleton_self _))
  by_cases sa : Single U f a
  · have sb : Single U f b := by
      by_contra n
      exact bad (tightOfTrap nz (singleTrap p h sp no sa mb n).2)
    obtain ⟨c,mc,nc,d⟩ := repBridge p h sp no
    rcases unitFrom bad d (singleTrap p h sp no sa mc nc).2.flip
        (singleTrap p h sp no sb mc nc).2.flip with u|u
    · exact ⟨a,ma,c,mc,sa,nc,Or.inr u⟩
    exact ⟨b,mb,c,mc,sb,nc,Or.inr u⟩
  have sb : ¬Single U f b := fun s =>
    bad (tightOfTrap nz (singleTrap p h sp no s ma sa).2.flip)
  obtain ⟨c,sc,d⟩ := isoBridge p h sp no
  rcases unitFrom bad d (singleTrap p h sp no sc ma sa).2
      (singleTrap p h sp no sc mb sb).2 with u|u
  · exact ⟨c,sc.1,a,ma,sc,sa,Or.inl u⟩
  exact ⟨c,sc.1,b,mb,sc,sb,Or.inl u⟩
end RunnerThird
end


-- ThirdMerge.lean
section
namespace RunnerThird
open Finset RunnerPlane OMA.S_barely_lonely_runners_sum_triple

variable {V U : Finset ℕ} {f : ℕ → Vec} {a b c z : ℕ}
  {x y : Vec} {s t : ℝ}

def Near (r : ℝ) : Prop := ∃ k : ℤ, |r-3*k| < 1/2

lemma sameBan (nx : ¬Dim x) (ny : ¬Dim y) (same : tag x = tag y)
    (u : Near (L x s t)) (v : Near (L y s t)) (i j : F) (ok : shifted x s t i j) :
    shifted y s t i j := by
  obtain ⟨l,hl⟩ := u
  obtain ⟨k,hk⟩ := v
  have nz : ¬3 ∣ dot x i j := by
    rintro ⟨r,e⟩
    unfold shifted Clear at ok
    rw [sumDot,e] at ok
    have small := ok.trans (round_le _ (l+r))
    push_cast at small
    rw [abs_lt] at hl
    rcases le_abs.mp small with g|g <;> linarith
  have transfer {w : Vec} (n : ¬Dim w) : 3 ∣ dot w i j ↔ line (tag w) i j = 0 := by
    obtain ⟨r,nr,h,g⟩ := tagged n
    rw [← zero3]
    simp only [dot,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,h,g]
    rw [mul_assoc,mul_assoc,← mul_add,mul_eq_zero,or_iff_right nr]
    rfl
  rw [transfer nx,same,← transfer ny] at nz
  unfold shifted
  rw [sumDot]
  apply safeOf (j := 3*k+dot y i j)
  · push_cast
    rw [add_sub_add_right_eq_sub]
    exact hk.le
  omega

theorem cannotMerge (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f) (no : ¬Wins V f)
    (sc : Single U f c) (ma : a ∈ U) (mb : b ∈ U)
    (ab : a ≠ b) (same : tag (f a) = tag (f b)) (pin : Pin (L (f c) s t))
    (ok : Clear (L (f z) s t)) (u : Near (L (f a) s t)) (v : Near (L (f b) s t)) : False := by
  have na : ¬Single U f a := fun sa => ab (sa.2 _ mb same.symm).symm
  have nb : ¬Single U f b := fun sb => ab (sb.2 _ ma same)
  have bc : b ≠ c := fun e => nb (e.symm ▸ sc)
  have ac : a ≠ c := fun e => na (e.symm ▸ sc)
  have size : U.card = 6 := by simpa using p.size h
  have sub : (U.erase c).erase b ⊆ U := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  have len : ((U.erase c).erase b).card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨bc,mb⟩),card_erase_of_mem sc.1,size]
  have miss : Miss ((U.erase c).erase b) f := ⟨tag (f c),fun x m e =>
    (mem_erase.mp (mem_of_mem_erase m)).1 (sc.2 x (sub m) e)⟩
  rcases flexibleOr len (fun x m => p.live _ (sub m)) miss with good|⟨_,T,w,l,e⟩
  · obtain ⟨i,j,r⟩ := good s t
    apply no
    refine ⟨s+i.val,t+j.val,fun x m => ?_⟩
    rw [← p.total,mem_union,mem_singleton] at m
    rcases m with m|rfl
    · by_cases xc : x = c
      · subst x; exact pinned pin i j
      by_cases xb : x = b
      · subst x
        exact sameBan (p.live _ ma) (p.live _ mb) same u v i j
          (r a (mem_erase.mpr ⟨ab,mem_erase.mpr ⟨ac,ma⟩⟩))
      exact r _ (mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xc,m⟩⟩)
    exact fixed (p.dark _ (mem_singleton_self _)) ok i j
  exact nb (groupOutside size (allDirections h sp p no) (w.trans sub) l e mb
    (fun m => (mem_erase.mp (w m)).1 rfl))

end RunnerThird
end


-- ThirdRatio.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U : Finset ℕ} {f : ℕ → Vec} {a b c z : ℕ} {x y w : Vec} {r s : ℤ}

lemma phase (rel : ∀ v : Vec, D w v = 3*r*D x v + 3*s*D y v) (u v : ℝ) :
    L w u v / 3 = r*L x u v + s*L y u v := by
  have a := rel (0,1)
  have b := rel (1,0)
  simp only [D,mul_one,mul_zero,sub_zero,zero_sub] at a b
  have b' : w.2 = 3*r*x.2+3*s*y.2 := by linarith
  unfold L
  rw [a,b']
  push_cast
  ring

lemma atHalf (t : UnitPair w x y) {u v : ℝ} (hx : L x u v = 3/2)
    {k : ℤ} (odd : k%2 = 1) (eq : L w u v/3 = 3*(k:ℝ)/2) :
    Clear (L w u v) ∧ Near (L y u v) := by
  obtain ⟨r,s,e,h,rel⟩ := t
  constructor
  · apply Pin.safe
    have l : 9*k = 2*(9*k/2)+1 := by omega
    have g : 9*(k:ℝ) = 2*((9*k/2:ℤ):ℝ)+1 := by exact_mod_cast l
    exact ⟨9*k/2,by linarith⟩
  have l := phase rel u v
  rw [hx,eq] at l
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at h
  have d : (k:ℝ)-r = 2*(((k-r)/2:ℤ):ℝ) := by exact_mod_cast (show k-r = 2*((k-r)/2) by omega)
  rcases h with rfl|rfl
  · refine ⟨(k-r)/2,?_⟩
    norm_num at l
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨-((k-r)/2),?_⟩
  norm_num at l
  rw [abs_lt,Int.cast_neg]
  constructor <;> linarith

lemma specialPoint (d : D x y ≠ 0) (e : 2 ∣ r+s) (n : D x w ≠ 0)
    (rel : ∀ v : Vec, D w v = 3*r*D x v + 3*s*D y v) (bad : |s| ≠ 2) :
    ∃ u v, L x u v = 3/2 ∧ Near (L y u v) ∧
      ∃ k : ℤ, k%2 = 1 ∧ L w u v/3 = 3*(k:ℝ)/2 := by
  have ns : s ≠ 0 := by
    intro h
    have l := rel x
    rw [h,show D x x = 0 by unfold D; ring] at l
    simp at l
    exact rev n l
  by_cases odd : r%2 = 1
  · obtain ⟨u,v,h,k⟩ := span d (3/2) 0
    refine ⟨u,v,h,⟨0,by rw [k]; norm_num⟩,r,odd,?_⟩
    rw [phase rel,h,k]
    ring
  have big : 3 < |s| := by
    rcases le_total 0 s with g|g
    · rw [abs_of_nonneg g] at bad ⊢; omega
    rw [abs_of_nonpos g] at bad ⊢; omega
  have b : 3 < |(s:ℝ)| := by exact_mod_cast big
  have nz : (s:ℝ) ≠ 0 := by exact_mod_cast ns
  obtain ⟨u,v,h,k⟩ := span d (3/2) (3/(2*(s:ℝ)))
  refine ⟨u,v,h,⟨0,?_⟩,r+1,by omega,?_⟩
  · rw [k,Int.cast_zero,mul_zero,sub_zero,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  rw [phase rel,h,k,Int.cast_add,Int.cast_one]
  field_simp

theorem partnerRatio (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f)
    (no : ¬Wins V f) (sc : Single U f c) (n : D (f c) (f z) ≠ 0)
    (ma : a ∈ U) (mb : b ∈ U) (ab : a ≠ b) (same : tag (f a) = tag (f b))
    (unit : UnitPair (f z) (f c) (f a)) :
    |D (f c) (f z)| = 6*|D (f c) (f b)| := by
  have nb : ¬Single U f b := fun sb => ab (sb.2 _ ma same)
  obtain ⟨d,t⟩ := singleTrap p h sp no sc mb nb
  obtain ⟨r,s,e,l,u⟩ := coefficients d t
  have rel (v : Vec) : D (f z) v = 3*r*D (f c) v + 3*s*D (f b) v := by
    apply mul_left_cancel₀ d
    rw [mul_add,← mul_assoc _ (3*r),← mul_assoc _ (3*s),mul_comm (D (f c) (f b)) (3*r),
      mul_comm (D (f c) (f b)) (3*s),← l,← u]
    unfold D
    ring
  by_cases k : |s| = 2
  · rw [u,abs_mul,abs_mul,k]; norm_num
  obtain ⟨x,y,cx,near,j,odd,g⟩ := specialPoint d e n rel k
  obtain ⟨safe,closeA⟩ := atHalf unit cx odd g
  exact (cannotMerge h sp p no sc ma mb ab same ⟨1,by rw [cx]; norm_num⟩ safe closeA near).elim

end RunnerThird
end


-- ThirdOdd.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U : Finset ℕ} {f : ℕ → Vec} {a b c z : ℕ} {w x y : Vec}

lemma unitDiv (u : UnitPair w x y) (d : ¬3 ∣ D y x) : ¬9 ∣ D w x := by
  obtain ⟨r,s,_,k,l⟩ := u
  rw [l,show D x x = 0 by unfold D; ring,mul_zero,zero_add]
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at k
  rcases k with rfl|rfl <;> omega

lemma turnUnit (u : UnitPair w x y) :
    ∃ r : ℤ, r%2 = 1 ∧ ∀ m : ℤ, ∀ i j : ℝ,
      L y i j = 3*(r:ℝ)*m/2 → L w i j/3 = 3*(r:ℝ)*m/2 → Near (L x i j) := by
  obtain ⟨r,s,e,k,l⟩ := u
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at k
  have odd : r%2 = 1 := by omega
  have nz : (r:ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  refine ⟨r,odd,fun m i j yi wi => ?_⟩
  have h := phase l i j
  rw [yi,wi] at h
  rcases k with rfl|rfl
  · have ex : L x i j = 0 := by
      apply mul_left_cancel₀ nz
      push_cast at h
      linarith
    exact ⟨0,by rw [ex]; norm_num⟩
  have ex : L x i j = 3*m := by
    apply mul_left_cancel₀ nz
    push_cast at h
    linarith
  exact ⟨m,by rw [ex]; norm_num⟩

lemma distinctUnits (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f)
    (no : ¬Wins V f) (sc : Single U f c) (ma : a ∈ U) (mb : b ∈ U)
    (same : tag (f a) = tag (f b))
    (u : UnitPair (f z) (f a) (f c)) (v : UnitPair (f z) (f b) (f c)) : a = b := by
  by_contra ab
  have na : ¬Single U f a := fun sa => ab (sa.2 b mb same.symm).symm
  have d := (singleTrap p h sp no sc ma na).1
  have ne : D (f c) (f z) ≠ 0 := by
    obtain ⟨r,s,e,k,l⟩ := u
    have rne : r ≠ 0 := by rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at k; omega
    apply rev
    rw [l,show D (f c) (f c) = 0 by unfold D; ring,mul_zero,add_zero]
    exact mul_ne_zero (mul_ne_zero (by decide) rne) (rev d)
  obtain ⟨r,r1,l⟩ := turnUnit u
  obtain ⟨q,q1,m⟩ := turnUnit v
  let k := r*q
  have ok : k%2 = 1 := by unfold k; rw [Int.mul_emod,r1,q1]; decide
  obtain ⟨i,j,ci,zi⟩ := span ne (3*(k:ℝ)/2) (9*(k:ℝ)/2)
  have pin : Pin (L (f c) i j) := by
    have e : 3*(k:ℝ) = 2*((3*k/2:ℤ):ℝ)+1 := by exact_mod_cast (show 3*k = 2*(3*k/2)+1 by omega)
    exact ⟨3*k/2,by linarith⟩
  have safe : Clear (L (f z) i j) := by
    have e : 9*(k:ℝ) = 2*((9*k/2:ℤ):ℝ)+1 := by exact_mod_cast (show 9*k = 2*(9*k/2)+1 by omega)
    exact Pin.safe ⟨9*k/2,by linarith⟩
  apply cannotMerge h sp p no sc ma mb ab same pin safe
  · apply l q
    · rw [ci]; unfold k; push_cast; ring
    rw [zi]; unfold k; push_cast; ring
  apply m r
  · rw [ci]; unfold k; push_cast; ring
  rw [zi]; unfold k; push_cast; ring

lemma notParallel (p : Parts V U {z} f) (sc : Single U f c) (ma : a ∈ U) (mb : b ∈ U)
    (na : ¬ Single U f a) (same : tag (f a) = tag (f b))
    (u : UnitPair (f z) (f a) (f c)) : D (f b) (f z) ≠ 0 := by
  have diff : ¬3 ∣ D (f c) (f a) := fun d => na
    ((sc.2 a ma (((eqTag (p.live _ sc.1) (p.live _ ma)).mpr d).symm)).symm ▸ sc)
  obtain ⟨i,j,k⟩ := u
  have d := (eqTag (p.live _ ma) (p.live _ mb)).mp same
  intro par
  have l := k.2.2 (f b)
  rw [skew (f z),par,neg_zero] at l
  have m : 3 ∣ D (f c) (f b) := by
    obtain ⟨w,hw⟩ := d
    rw [hw] at l
    have t : 3 ∣ j*D (f c) (f b) := ⟨-(i*w),by linarith⟩
    have y := k.2.1
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at y
    rcases y with rfl|rfl <;> omega
  exact diff ((eqTag (p.live _ sc.1) (p.live _ ma)).mp
    (((eqTag (p.live _ sc.1) (p.live _ mb)).mpr m).trans same.symm))

end RunnerThird
end


-- ThirdSingles.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U : Finset ℕ} {f : ℕ → Vec} {a b z : ℕ}

theorem tightSingles (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f)
    (no : ¬Wins V f) (sa : Single U f a) (sb : Single U f b) :
    RunnerHex.Tight (f z) (f a) (f b) := by
  classical
  by_contra bad
  have ab : a ≠ b := by
    rintro rfl
    apply bad
    unfold RunnerHex.Tight
    rw [show D (f a) (f a) = 0 by unfold D; ring,abs_zero]
    positivity
  have len : U.card = 6 := by simpa using p.size h
  let W := (U.erase a).erase b
  have size : W.card = 4 := by
    unfold W
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,sb.1⟩),card_erase_of_mem sa.1,len]
  have sub : W ⊆ U := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  have miss : Miss W f := ⟨tag (f a),fun v m e =>
    (mem_erase.mp (mem_of_mem_erase m)).1 (sa.2 v (sub m) e)⟩
  rcases flexibleOr size (fun v m => p.live _ (sub m)) miss with ok|⟨i,T,t,sz,e⟩
  · exact bad (tightOfTrap (h.nz (p.right (mem_singleton_self _))) (losePair p no ok))
  have su := t.trans sub
  have rep (v : ℕ) (m : v ∈ T) : ¬Single U f v := by
    intro s
    have l := card_le_card (show T ⊆ {v} from fun k mk => mem_singleton.mpr
      (s.2 _ (su mk) ((e _ mk).trans (e _ m).symm)))
    rw [sz,card_singleton] at l
    omega
  have pick (v : ℕ) (m : v ∈ T) (d : D (f v) (f z) ≠ 0) :=
    unitFrom bad d (singleTrap p h sp no sa (su m) (rep v m)).2.flip
      (singleTrap p h sp no sb (su m) (rep v m)).2.flip
  obtain ⟨v,mv,d⟩ := bridge h sp p no su sz
  have transv (w : ℕ) (mw : w ∈ T) : D (f w) (f z) ≠ 0 := by
    have same := (e _ mv).trans (e _ mw).symm
    rcases pick v mv d with u|u
    · exact notParallel p sa (su mv) (su mw) (rep v mv) same u
    exact notParallel p sb (su mv) (su mw) (rep v mv) same u
  have chooseOne (v : ℕ) (m : v ∈ T) : ∃ x ∈ ({a,b} : Finset ℕ), Single U f x ∧
      UnitPair (f z) (f v) (f x) := by
    rcases pick v m (transv v m) with u|u
    · exact ⟨a,by simp,sa,u⟩
    exact ⟨b,by simp,sb,u⟩
  choose! k mem choice using chooseOne
  obtain ⟨v,mv,w,mw,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show ({a,b} : Finset ℕ).card < T.card by simp [ab,sz]) mem
  apply ne
  exact distinctUnits h sp p no (choice v mv).1 (su mv) (su mw)
    ((e _ mv).trans (e _ mw).symm) (choice v mv).2 (by rw [eq]; exact (choice w mw).2)

theorem looseRepeated (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f)
    (no : ¬Wins V f) : ∃ a ∈ U, ∃ b ∈ U, ¬Single U f a ∧ ¬Single U f b ∧
      ¬RunnerHex.Tight (f z) (f a) (f b) := by
  obtain ⟨a,ma,b,mb,bad⟩ := loose h sp p no
  have nz := h.nz (p.right (mem_singleton_self _))
  have na : ¬Single U f a := by
    intro sa
    by_cases sb : Single U f b
    · exact bad (tightSingles h sp p no sa sb)
    exact bad (tightOfTrap nz (singleTrap p h sp no sa mb sb).2)
  have nb : ¬Single U f b := fun sb => bad (tightOfTrap nz (singleTrap p h sp no sb ma na).2.flip)
  exact ⟨a,ma,b,mb,na,nb,bad⟩

end RunnerThird
end


-- ThirdSign.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {a b c d : Vec} {x y z : ℤ}

lemma align (ab : 3 ∣ D a b) (ca : ¬3 ∣ D c a) (cb : ¬3 ∣ D c b) (d : Vec) :
    ∃ i : ℤ, |i| = 1 ∧ 3 ∣ D c a - i*D c b ∧ 3 ∣ D d a - i*D d b := by
  obtain ⟨i,e,h⟩ : ∃ i : ℤ, |i| = 1 ∧ 3 ∣ D c a-i*D c b := by
    by_cases t : 3 ∣ D c a-D c b
    · exact ⟨1,by decide,by omega⟩
    exact ⟨-1,by decide,by rcases (show D c a%3 = 1 ∨ D c a%3 = 2 by omega) with h|h <;>
      rcases (show D c b%3 = 1 ∨ D c b%3 = 2 by omega) with l|l <;> omega⟩
  refine ⟨i,e,h,?_⟩
  have pl : D c b * (D d a-i*D d b) = D d b*(D c a-i*D c b) - D c d*D a b := by
    unfold D; ring
  have prod : 3 ∣ D c b * (D d a-i*D d b) := by
    rw [pl]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right ab _)
  exact ((show Prime (3 : ℤ) by norm_num).dvd_or_dvd prod).resolve_left cb

lemma signSum (n : ¬3 ∣ x) (l : 3 ∣ x-y) (r : 3 ∣ x-z)
    (ratio : (|x| = 2*|z| ∧ |y| = |z|) ∨ (|y| = 2*|z| ∧ |x| = |z|)) :
    x+y+z = 0 := by
  rcases le_total 0 x with h|h <;> rcases le_total 0 y with k|k <;>
    rcases le_total 0 z with g|g <;>
    first | rw [abs_of_nonneg h] at ratio | rw [abs_of_nonpos h] at ratio
  all_goals first | rw [abs_of_nonneg k] at ratio | rw [abs_of_nonpos k] at ratio
  all_goals first | rw [abs_of_nonneg g] at ratio | rw [abs_of_nonpos g] at ratio
  all_goals omega

def Ratio (c a b d : Vec) : Prop :=
  (|D c a| = 2*|D c d| ∧ |D c b| = |D c d|) ∨
  (|D c b| = 2*|D c d| ∧ |D c a| = |D c d|)

lemma bothSigns {e : Vec} (cd : D c d ≠ 0) (ab : 3 ∣ D a b) (ae : 3 ∣ D a e)
    (ca : ¬3 ∣ D c a) (cb : ¬3 ∣ D c b) (ce : ¬3 ∣ D c e) (da : ¬3 ∣ D d a)
    (u : Ratio c a b e) (v : Ratio d a b e) (s t : ℝ) :
    ∃ i j : ℤ, |i| = 1 ∧ |j| = 1 ∧ L a s t + i*L b s t + j*L e s t = 0 := by
  obtain ⟨i,hi,l,r⟩ := align ab ca cb d
  obtain ⟨j,hj,m,n⟩ := align ae ca ce d
  have h (w : Vec) (nw : ¬3 ∣ D w a) (p : 3 ∣ D w a - i*D w b) (q : 3 ∣ D w a-j*D w e)
      (ratio : Ratio w a b e) :
      (D w a:ℝ)+i*D w b+j*D w e = 0 := by
    have z := signSum nw p q (by simp only [abs_mul,hi,hj,one_mul]; exact ratio)
    exact_mod_cast z
  have left := h c ca l m u
  have right := h d da r n v
  rw [skew d a,skew d b,skew d e] at right
  push_cast at right
  refine ⟨i,j,hi,hj,?_⟩
  apply mul_left_cancel₀ (show (D c d : ℝ) ≠ 0 by exact_mod_cast cd)
  linear_combination expand a c d s t + i * expand b c d s t + j * expand e c d s t +
    L d s t * left - L c s t * right

lemma forbid {V : Finset ℕ} {a b e : ℕ} (fr : RunnerQuarter.Free V)
    (pa : 0 < a) (ma : a ∈ V) (mb : b ∈ V) (me : e ∈ V)
    (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e)
    (i j : ℤ) (hi : |i| = 1) (hj : |j| = 1) (zero : (a:ℝ)+i*b+j*e = 0) : False := by
  have eq : (a:ℤ)+i*b+j*e = 0 := by exact_mod_cast zero
  have h1 : a+b ≠ e := fun h => fr a ma b mb ab (h.symm ▸ me)
  have h2 : a+e ≠ b := fun h => fr a ma e me ae (h.symm ▸ mb)
  have h3 : b+e ≠ a := fun h => fr b mb e me be (h.symm ▸ ma)
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> omega
end RunnerThird
end


-- ThirdCluster.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U T : Finset ℕ} {f : ℕ → Vec} {a b c d e z : ℕ} {x y w : Vec}

lemma UnitPair.size (h : UnitPair w x y) : |D x w| = 3*|D x y| := by
  obtain ⟨r,s,_,hs,l⟩ := h
  rw [skew,abs_neg,l,show D x x = 0 by unfold D; ring,mul_zero,zero_add,
    abs_mul,abs_mul,hs,skew y x,abs_neg]
  norm_num

lemma signAt (p : Parts V U {z} f) (sc : Single U f c) (ma : a ∈ U)
    (na : ¬Single U f a) : ¬3 ∣ D (f c) (f a) :=
  fun d => na ((sc.2 a ma (((eqTag (p.live _ sc.1) (p.live _ ma)).mpr d).symm)).symm ▸ sc)

lemma ratioAt (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f) (no : ¬Wins V f)
    (bad : ¬RunnerHex.Tight (f z) (f a) (f b)) (ma : a ∈ U) (mb : b ∈ U) (me : e ∈ U)
    (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e) (l : tag (f a) = tag (f b))
    (r : tag (f a) = tag (f e)) (sc : Single U f c) (nz : D (f c) (f z) ≠ 0) :
    Ratio (f c) (f a) (f b) (f e) := by
  have na : ¬ Single U f a := fun s => ab (s.2 _ mb l.symm).symm
  have nb : ¬ Single U f b := fun s => ab (s.2 _ ma l)
  rcases unitFrom bad nz (singleTrap p h sp no sc ma na).2
      (singleTrap p h sp no sc mb nb).2 with g|g
  · have := g.size
    have := partnerRatio h sp p no sc nz ma mb ab l g
    have := partnerRatio h sp p no sc nz ma me ae r g
    left
    omega
  have := g.size
  have := partnerRatio h sp p no sc nz mb ma ab.symm l.symm g
  have := partnerRatio h sp p no sc nz mb me be (l.symm.trans r) g
  right
  omega

lemma twoCenters (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f) (no : ¬Wins V f)
    {i : Fin 4} (sub : T ⊆ U) (len : T.card = 3) (g : ∀ v ∈ T, tag (f v) = i) :
    ∃ c d, Single U f c ∧ Single U f d ∧ D (f c) (f z) ≠ 0 ∧ D (f d) (f z) ≠ 0 ∧
      D (f c) (f d) ≠ 0 := by
  have size : U.card = 6 := by simpa using p.size h
  have single (v : ℕ) (m : v ∈ U \ T) :=
    groupOutside size (allDirections h sp p no) sub len g (mem_sdiff.mp m).1 (mem_sdiff.mp m).2
  have sz : (U \ T).card = 3 := by rw [card_sdiff_of_subset sub,size,len]
  have split : ∀ a ∈ U \ T, ∀ b ∈ U \ T, a ≠ b → D (f a) (f b) ≠ 0 := by
    intro a ma b mb ab e
    have sa := single a ma
    have sb := single b mb
    exact ab (sb.2 a sa.1 ((eqTag (p.live _ sa.1) (p.live _ sb.1)).mpr
      (by rw [e]; exact dvd_zero _)))
  let W := (U \ T).filter fun v => D (f v) (f z) = 0
  have small : W.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ma b mb
    by_contra ne
    obtain ⟨ua,ea⟩ := mem_filter.mp ma
    obtain ⟨ub,eb⟩ := mem_filter.mp mb
    exact (alt (h.nz (p.right (mem_singleton_self _))) (split a ua b ub ne)).elim
      (fun n => n ea) (fun n => n eb)
  have large : 1 < ((U \ T) \ W).card := by
    rw [card_sdiff_of_subset (show W ⊆ U \ T from filter_subset _ _),sz]; omega
  obtain ⟨a,ma,b,mb,ne⟩ := one_lt_card.mp large
  obtain ⟨ua,oa⟩ := mem_sdiff.mp ma
  obtain ⟨ub,ob⟩ := mem_sdiff.mp mb
  exact ⟨a,b,single _ ua,single _ ub,fun d => oa (mem_filter.mpr ⟨ua,d⟩),
    fun d => ob (mem_filter.mpr ⟨ub,d⟩),split a ua b ub ne⟩

theorem noCluster (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f) (no : ¬Wins V f) :
    ¬Cluster U f := by
  rintro ⟨i,T,sub,len,g⟩
  have size : U.card = 6 := by simpa using p.size h
  obtain ⟨a,ma,b,mb,na,nb,bad⟩ := looseRepeated h sp p no
  have ta : a ∈ T := by
    by_contra n
    exact na (groupOutside size (allDirections h sp p no) sub len g ma n)
  have tb : b ∈ T := by
    by_contra n
    exact nb (groupOutside size (allDirections h sp p no) sub len g mb n)
  have ab : a ≠ b := by
    rintro rfl
    apply bad
    unfold RunnerHex.Tight
    rw [show D (f a) (f a) = 0 by unfold D; ring,abs_zero]
    positivity
  obtain ⟨e,te,out⟩ := exists_mem_notMem_of_card_lt_card (show ({a,b} : Finset ℕ).card <
    T.card by simp [ab,len])
  have me := sub te
  have ae : a ≠ e := fun k => out (by simp [k])
  have be : b ≠ e := fun k => out (by simp [k])
  have l := (g a ta).trans (g b tb).symm
  have r := (g a ta).trans (g e te).symm
  have ne : ¬Single U f e := fun s => ae (s.2 a ma r)
  obtain ⟨c,d,sc,sd,cz,dz,cd⟩ := twoCenters h sp p no sub len g
  obtain ⟨s,t,orig⟩ := h.orig
  have ratio {v : ℕ} (sv : Single U f v) (n : D (f v) (f z) ≠ 0) := ratioAt h sp p no bad ma mb me ab ae be l r sv n
  obtain ⟨u,v,hu,hv,k⟩ := bothSigns cd ((eqTag (p.live a ma) (p.live b mb)).mp l)
    ((eqTag (p.live a ma) (p.live e me)).mp r)
    (signAt p sc ma na) (signAt p sc mb nb) (signAt p sc me ne) (signAt p sd ma na)
    (ratio sc cz) (ratio sd dz) s t
  rw [orig _ (p.left ma),orig _ (p.left mb),orig _ (p.left me)] at k
  exact forbid h.free (h.pos _ (p.left ma)) (p.left ma) (p.left mb) (p.left me) ab ae be u v hu hv k
end RunnerThird
end


-- ThirdDouble.lean
section
namespace RunnerThird
open Finset RunnerPlane

variable {V U : Finset ℕ} {f : ℕ → Vec} {a b c d z : ℕ} {w x y : Vec}

lemma trapMiss (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f) (no : ¬Wins V f)
    (ma : a ∈ U) (mb : b ∈ U) (ab : a ≠ b)
    (miss : Miss ((U.erase a).erase b) f) : Trapped (f z) (f a) (f b) := by
  have n : U.card = 6 := by simpa using p.size h
  have sz : ((U.erase a).erase b).card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,mb⟩),card_erase_of_mem ma,n]
  have sub : (U.erase a).erase b ⊆ U := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  apply losePair p no
  rcases flexibleOr sz (fun v m => p.live _ (sub m)) miss with good|⟨i,T,t,l,e⟩
  · exact good
  exact (noCluster h sp p no ⟨i,T,t.trans sub,l,e⟩).elim

lemma trapDouble (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f) (no : ¬Wins V f)
    (ma : a ∈ U) (mb : b ∈ U) (ab : a ≠ b)
    (same : tag (f a) = tag (f b)) : Trapped (f z) (f a) (f b) := by
  apply trapMiss h sp p no ma mb ab
  refine ⟨tag (f a),fun v m e => ?_⟩
  obtain ⟨vb,n⟩ := mem_erase.mp m
  obtain ⟨va,mv⟩ := mem_erase.mp n
  apply noCluster h sp p no
  refine ⟨tag (f a),{a,b,v},by simp [insert_subset_iff,ma,mb,mv],by simp [ab,va.symm,vb.symm],?_⟩
  simp [same,e]

lemma unitNine (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f) (no : ¬Wins V f)
    (sc : Single U f c) (ma : a ∈ U) (na : ¬Single U f a)
    (unit : UnitPair (f z) (f c) (f a)) : 9 ∣ D (f z) (f a) := by
  obtain ⟨b,mb,same,ba⟩ : ∃ b ∈ U, tag (f b) = tag (f a) ∧ b ≠ a := by
    by_contra! bad
    exact na ⟨ma,bad⟩
  have nb : ¬Single U f b := fun sb => ba (sb.2 a ma same.symm).symm
  obtain ⟨ca,_⟩ := singleTrap p h sp no sc ma na
  obtain ⟨cb,t⟩ := singleTrap p h sp no sc mb nb
  have cz : D (f c) (f z) ≠ 0 := by
    intro e
    have k := unit.size
    rw [e,abs_zero] at k
    linarith [abs_pos.mpr ca]
  have size := partnerRatio h sp p no sc cz ma mb ba.symm same.symm unit
  have ne : D (f b) (f a) ≠ 0 := by
    intro e
    obtain ⟨r,s,ev,one,rel⟩ := unit
    obtain ⟨i,j,par,l,u⟩ := coefficients cb t
    have two : |j| = 2 := by
      rw [u,abs_mul,abs_mul] at size
      norm_num at size
      have := size.resolve_right cb
      omega
    have rr : i = r := by
      have r1 := rel (f b)
      rw [skew (f a) (f b),e,neg_zero,mul_zero,add_zero,l] at r1
      apply mul_right_cancel₀ cb; linarith
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at one
    rw [abs_eq (by decide : (0:ℤ) ≤ 2)] at two
    omega
  obtain ⟨r,s,_,l,_⟩ := coefficients ne (trapDouble h sp p no mb ma ba same)
  obtain ⟨k,e⟩ := (eqTag (p.live _ mb) (p.live _ ma)).mp same
  exact ⟨r*k,by rw [l,e]; ring⟩
end RunnerThird
end


-- ThirdForce.lean
section
namespace RunnerThird
open Finset RunnerPlane
variable {V U : Finset ℕ} {f : ℕ → Vec} {a b c d z : ℕ} {w x y t : Vec}

lemma unitOnly (u : UnitPair w x y) (n : 9 ∣ D w y)
    (xy : ¬3 ∣ D x y) (yt : ¬3 ∣ D y t) : ¬9 ∣ D w t := by
  obtain ⟨r,s,_,e,l⟩ := u
  rw [l,show D y y = 0 by unfold D; ring,mul_zero,add_zero] at n
  have d : 3 ∣ r*D x y := by rw [mul_assoc] at n; omega
  have m := ((show Prime (3:ℤ) by norm_num).dvd_or_dvd d).resolve_right xy
  obtain ⟨k,rfl⟩ := m
  rw [l,show 3*(3*k)*D x t = 9*(k*D x t) by ring]
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at e
  rcases e with rfl|rfl <;> omega

lemma noShared (u : UnitPair w x t) (v : UnitPair w y t) (d : D x y ≠ 0)
    (trap : Trapped w x y) : False := by
  obtain ⟨r,s,p,g,l⟩ := u
  obtain ⟨i,j,q,h,k⟩ := v
  obtain ⟨a,b,_,e,_⟩ := coefficients d trap
  have v1 := l y
  have v2 := k y
  rw [show D y y = 0 by unfold D; ring,mul_zero,zero_add,e] at v2
  rw [e] at v1
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at g h
  rcases g with rfl|rfl <;> rcases h with rfl|rfl
  all_goals
    have val : r = 0 ∨ r = 2*a := by
      first | left; apply mul_right_cancel₀ d; linarith only [v1,v2]
            | right; apply mul_right_cancel₀ d; linarith only [v1,v2]
    omega

lemma forceEnd (h : Seven V f) (sp : Spans V f) (p : Parts V U {z} f) (no : ¬Wins V f)
    (ma : a ∈ U) (mb : b ∈ U) (na : ¬Single U f a) (nb : ¬Single U f b)
    (bad : ¬RunnerHex.Tight (f z) (f a) (f b))
    (sc : Single U f c) (sd : Single U f d) (cd : c ≠ d)
    (unit : UnitPair (f z) (f c) (f a)) : False := by
  have nine := unitNine h sp p no sc ma na unit
  have onlyAt {v : ℕ} (m : v ∈ U) (t : tag (f a) ≠ tag (f v)) :=
    unitOnly unit nine (signAt p sc ma na)
      (fun e => t ((eqTag (p.live _ ma) (p.live _ m)).mpr e))
  have dz : D (f d) (f z) ≠ 0 := by
    apply rev
    intro e
    exact onlyAt sd.1 (fun t => na ((sd.2 _ ma t).symm ▸ sd)) (by rw [e]; exact dvd_zero _)
  rcases unitFrom bad dz (singleTrap p h sp no sd ma na).2
      (singleTrap p h sp no sd mb nb).2 with g|g
  · have ne : D (f c) (f d) ≠ 0 := by
      intro e
      exact cd (sd.2 _ sc.1 ((eqTag (p.live _ sc.1) (p.live _ sd.1)).mpr
        (by rw [e]; exact dvd_zero _)))
    apply noShared unit g ne
    exact trapMiss h sp p no sc.1 sd.1 cd ⟨tag (f c),fun v m e =>
      (mem_erase.mp (mem_of_mem_erase m)).1 (sc.2 _ (mem_of_mem_erase (mem_of_mem_erase m)) e)⟩
  have ab : a ≠ b := by
    rintro rfl
    apply bad
    unfold RunnerHex.Tight
    rw [show D (f a) (f a) = 0 by unfold D; ring,abs_zero]
    positivity
  have diff : tag (f a) ≠ tag (f b) := fun e => bad (tightOfTrap
    (h.nz (p.right (mem_singleton_self _))) (trapDouble h sp p no ma mb ab e))
  exact onlyAt mb diff (unitNine h sp p no sd mb nb g)

theorem saturated (h : Seven V f) (full : Full V f) (sp : Spans V f) : Wins V f := by
  by_contra no
  obtain ⟨z,_,p,_⟩ := exceptional h full sp no
  obtain ⟨a,ma,b,mb,na,nb,bad⟩ := looseRepeated h sp p no
  obtain ⟨c,sc,cz⟩ := isoBridge p h sp no
  have sz : (V.erase z).card = 6 := by simpa using p.size h
  have len := (counts sz (allDirections h sp p no)).1
  obtain ⟨d,md,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({c} : Finset ℕ).card < (isolated (V.erase z) f).card by rw [card_singleton]; omega)
  have sd := inIso.mp md
  have cd := Ne.symm (mt mem_singleton.mpr out)
  rcases unitFrom bad cz (singleTrap p h sp no sc ma na).2
      (singleTrap p h sp no sc mb nb).2 with g|g
  · exact forceEnd h sp p no ma mb na nb bad sc sd cd g
  apply forceEnd h sp p no mb ma nb na _ sc sd cd g
  unfold RunnerHex.Tight
  rw [skew (f b) (f a),abs_neg,add_comm (|D (f b) (f z)|)]
  exact bad
end RunnerThird
end


-- SevenPlane.lean
section
/-! A two-parameter bound for seven rows and its finite consequence.
Support for Yi, Gill, Kim and Bu, arXiv:2610.40694v3,
Conjecture 1.20. Compare Theorems 1.6 and 11.7. This argument
assumes no classification. Credit: @abishekraom. -/
namespace RunnerThird
open Finset RunnerPlane
open OMA.R_barely_lonely_runners_sum_triple_R2

variable {V : Finset ℕ} {f g : ℕ → Vec}

lemma oneLine (no : ¬ Spans V f) :
    (∀ v ∈ V, (f v).1%3 = 0) ∨ ∃ k : ℤ, ∀ v ∈ V, ((f v).2 - k*(f v).1)%3 = 0 := by
  by_cases h : ∀ v ∈ V, (f v).1%3 = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨a,ma,nz⟩ := h
  let x := (f a).1
  let y := (f a).2
  have unit : ¬3 ∣ x := by unfold x; omega
  obtain ⟨i,hi⟩ : ∃ i : ℤ, 3 ∣ x*i-1 := by
    rcases (show x%3 = 1 ∨ x%3 = 2 by omega) with e|e
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  refine Or.inr ⟨i*y,fun v hv => ?_⟩
  have det : 3 ∣ D (f a) (f v) := by
    by_contra q
    exact no ⟨a,ma,v,hv,q⟩
  apply Int.emod_eq_zero_of_dvd
  apply fun e => ((show Prime (3:ℤ) by norm_num).dvd_or_dvd e).resolve_left unit
  rw [show x*((f v).2-i*y*(f v).1) = D (f a) (f v) - (x*i-1)*(y*(f v).1) by
    unfold D x y; ring]
  exact dvd_sub det (dvd_mul_of_dvd_left hi _)

lemma dropThree (no : ¬Spans V f) {a b : ℕ} (ma : a ∈ V) (mb : b ∈ V) :
    ∃ g, Included V f g ∧ Included V g f ∧ D (f a) (f b) = 3*D (g a) (g b) := by
  rcases oneLine no with h|⟨k,h⟩
  · let g : ℕ → Vec := fun v => ((f v).1/3,(f v).2)
    have i (v : ℕ) (hv : v ∈ V) : (f v).1 = 3*(g v).1 := by
      unfold g
      dsimp
      have := h v hv
      omega
    have r (v : ℕ) (hv : v ∈ V) : ((f v).1 : ℝ) = 3*(g v).1 := by exact_mod_cast i v hv
    refine ⟨g,fun x y => ⟨3*x,y,fun v hv => ?_⟩,fun x y => ⟨x/3,y,fun v hv => ?_⟩,?_⟩
    · unfold L
      rw [r v hv]
      dsimp [g]
      ring
    · unfold L
      rw [r v hv]
      dsimp [g]
      ring
    unfold D
    rw [i a ma,i b mb]
    dsimp [g]
    ring
  let g : ℕ → Vec := fun v => ((f v).1,((f v).2-k*(f v).1)/3)
  have i (v : ℕ) (hv : v ∈ V) : (f v).2 = 3*(g v).2 + k*(f v).1 := by
    dsimp [g]
    have := h v hv
    omega
  have r (v : ℕ) (hv : v ∈ V) : ((f v).2 : ℝ) = 3*(g v).2 + k*(f v).1 := by
    exact_mod_cast i v hv
  refine ⟨g,fun x y => ⟨x+k*y,3*y,fun v hv => ?_⟩,
    fun x y => ⟨x-k*y/3,y/3,fun v hv => ?_⟩,?_⟩
  · unfold L
    rw [r v hv]
    dsimp [g]
    ring
  · unfold L
    rw [r v hv]
    dsimp [g]
    ring
  unfold D
  rw [i a ma,i b mb]
  dsimp [g]
  ring


lemma pull (back : Included V g f) (win : Wins V g) : Wins V f := by
  obtain ⟨s,t,h⟩ := win
  obtain ⟨x,y,e⟩ := back s t
  exact ⟨x,y,fun v m => by rw [e _ m]; exact h _ m⟩

theorem rankTwo (data : Seven V f) {a b : ℕ} (ma : a ∈ V) (mb : b ∈ V)
    (indep : D (f a) (f b) ≠ 0) : Wins V f := by
  generalize measure : (D (f a) (f b)).natAbs = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases full : Full V f
    · by_cases rank : Spans V f
      · exact saturated data full rank
      obtain ⟨g,forward,back,eq⟩ := dropThree rank ma mb
      have ne : D (g a) (g b) ≠ 0 := by omega
      have lt : (D (g a) (g b)).natAbs < n := by omega
      exact pull back (ih _ lt ⟨data.card,data.pos,data.free,forward.on data.orig⟩ ne rfl)
    obtain ⟨g,forward,back,eq⟩ := descendPlane full ma mb
    have ne : D (g a) (g b) ≠ 0 := by omega
    have lt : (D (g a) (g b)).natAbs < n := by omega
    exact pull back (ih _ lt ⟨data.card,data.pos,data.free,forward.on data.orig⟩ ne rfl)

theorem planesSeven : Planes 7 := by
  intro V card pos free w zx zy
  obtain ⟨a,ma,za⟩ := zx
  obtain ⟨b,mb,nb⟩ := zy
  let f : ℕ → Vec := fun v => (v,w v)
  have orig : On V f := ⟨1,0,fun v _ => by simp [L,f]⟩
  have nz : D (f a) (f b) ≠ 0 := by
    simpa [D,f,za] using And.intro (pos a ma).ne' nb
  obtain ⟨s,t,h⟩ := rankTwo (f := f) ⟨card,pos,free,orig⟩ ma mb nz
  refine ⟨s/3,t/3,fun v hv => ?_⟩
  specialize h v hv
  norm_num [Clear,L,f] at h ⊢
  convert h using 2
  ring

theorem seven (base : Bounded 7 85766121) : RunnerHex.Seven :=
  RunnerPlane.split (N := 21) (by decide) (by decide) (by decide) base planesSeven

theorem small (base : Bounded 7 85766121) : H1 := RunnerPack.smallChild (seven base)

end RunnerThird
end
namespace RunnerSept
lemma clear_spec (q j x : ℕ) : clear q j x =
    (decide (q ≤ 7*(j*x%q)) && decide (7*(j*x%q) ≤ 6*q)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [clear,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq]
  rfl
open RunnerPair (folded rel)
def win (q b c d e f g j : ℕ) :=
  clear q j 1 && clear q j b && clear q j c && clear q j d && clear q j e && clear q j f &&
  clear q j g

def cut (q b c d e f g k : ℕ) :=
  let B := folded q k b
  let C := folded q k c
  let D := folded q k d
  let E := folded q k e
  let F := folded q k f
  let G := folded q k g
  0 < k && 21*k ≤ q && 21*B ≤ q && 21*C ≤ q && 21*D ≤ q && 21*E ≤ q &&
    21*F ≤ q && 21*G ≤ q && obstruction k B C D E F G

end RunnerSept
namespace RunnerSept

variable {w f : ℕ → ℕ} {p b c d n j i : ℕ}

lemma filled : (fill n).testBit i = true ↔ i < n := by
  simp [fill,Nat.shiftLeft_eq]
lemma room (pos : 0 < d) (le : d ≤ n) (lt : i < w d) :
    total w (d-1) + i < total w n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    rcases eq_or_lt_of_le le with rfl|k
    · simp only [Nat.add_sub_cancel]
      omega
    exact (ih (by omega)).trans_le (Nat.le_add_right _ _)

lemma blocks_step (w f : ℕ → ℕ) (n : ℕ) : blocks w f (n+1) =
    (blocks w f n &&& fill (total w n)) ||| (f (n+1) <<< total w n) := by rfl

lemma unpack (pos : 0 < d) (le : d ≤ n) (lt : i < w d)
    (bit : (blocks w f n).testBit (total w (d-1) + i)) : (f d).testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocks_step,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,Bool.and_eq_true,filled,decide_eq_true_eq] at bit
    rcases eq_or_lt_of_le le with rfl|k
    · simp only [Nat.add_sub_cancel,Nat.add_sub_cancel_left] at bit
      exact (bit.resolve_left (fun l => by omega)).2
    have bound := room pos (show d ≤ n by omega) lt
    exact ih (by omega) (bit.resolve_right (fun r => by omega)).1

def idx (b c d : ℕ) := triples (d-1) + (pairs (c-1) + (b-1))

lemma fits (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (dn : d ≤ n) :
    idx b c d < triples n :=
  room (by omega) dn (room (by omega) cd (show b-1 < id c by simp; omega))

end RunnerSept
section
namespace RunnerSept
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
lemma encoding : ∀ a b c d e f : Bool, ∃ i : Fin 64, i.val.testBit 0 = a ∧
    i.val.testBit 1 = b ∧ i.val.testBit 2 = c ∧ i.val.testBit 3 = d ∧
    i.val.testBit 4 = e ∧ i.val.testBit 5 = f := by decide +kernel

end RunnerSept
end


-- SeptReturn.lean
section
/-! A small simultaneous return of the seven speeds in a counterexample
is necessarily proportional to the original velocity. The rank-two
bound gives the missing margin for rounding an auxiliary phase. -/
namespace RunnerSept
open RunnerPlane RunnerThird RunnerGrid RunnerQuarter RunnerShift Finset
open OMA.S_barely_lonely_runners_sum_triple

variable {V : Finset ℕ} {w : ℕ → ℤ} {q : ℕ} {u : ℤ}

structure Bad (V : Finset ℕ) : Prop where
  card : V.card = 7
  pos : ∀ v ∈ V, 0 < v
  free : Free V
  no : ¬Labels 7 V

def Tiny (q : ℕ) (u : ℤ) (v : ℕ) (w : ℤ) :=
  (∃ k : ℤ, w = u*v-k*q) ∧ 21*|w| ≤ q

lemma margin (pq : 0 < q) {v : ℕ} {z : ℤ} (h : Tiny q u v z) (s : ℝ) :
    nearestIntDist ((z : ℝ)*(s-round ((q : ℝ)*s)/q)) ≤ 1/6-1/7 := by
  have pos : (0 : ℝ) < q := by exact_mod_cast pq
  have b : 21*|(z : ℝ)| ≤ q := by exact_mod_cast h.2
  apply le_trans (round_le _ 0)
  rw [Int.cast_zero,sub_zero,show s - (round ((q : ℝ)*s) : ℝ)/q =
      ((q : ℝ)*s - (round ((q : ℝ)*s) : ℝ))/q by field_simp,
      abs_mul,abs_div,abs_of_pos pos]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (abs_sub_round ((q : ℝ)*s)) pos.le) (abs_nonneg _))
  field_simp
  linarith

theorem Bad.parallel (bad : Bad V) (pq : 0 < q)
    (all : ∀ v ∈ V, Tiny q u v (w v)) {a b : ℕ} (ma : a ∈ V) (mb : b ∈ V) :
    (a : ℤ)*w b = (b : ℤ)*w a := by
  by_contra ne
  let f : ℕ → Vec := fun v => (v,w v)
  have d : Seven V f := ⟨bad.card,bad.pos,bad.free,1,0,fun v _ => by simp [f,L]⟩
  have det : D (f a) (f b) ≠ 0 := by simpa [D,f,sub_eq_zero,mul_comm] using ne
  obtain ⟨t,s,g⟩ := rankTwo d ma mb det
  let j := round ((q : ℝ)*(s/3))
  apply bad.no
  apply fromTime (by decide) bad.pos (t/3+(u : ℝ)*j/q)
  intro v mv
  norm_num
  specialize g v mv
  change 1/6 ≤ nearestIntDist (((v:ℝ)*t+(w v:ℝ)*s)/3) at g
  rw [show ((v:ℝ)*t+(w v:ℝ)*s)/3 = v*(t/3)+w v*(s/3) by ring] at g
  have safe := (stable g (margin pq (all v mv) (s/3))).2
  obtain ⟨k,hk⟩ := (all v mv).1
  have eq : (w v : ℝ) = u*(v : ℝ)-k*q := by exact_mod_cast hk
  apply signedTransfer safe (k*j)
  left
  have pos : (0 : ℝ) < q := by exact_mod_cast pq
  rw [eq,Int.cast_mul]
  unfold j
  field_simp
  ring

lemma Tiny.unique (pq : 0 < q) {a : ℕ} {x y : ℤ}
    (l : Tiny q u a x) (r : Tiny q u a y) : x = y := by
  obtain ⟨⟨i,hi⟩,si⟩ := l
  obtain ⟨⟨j,hj⟩,sj⟩ := r
  have eq : x-y = (j-i)*q := by rw [hi,hj]; ring
  have := le_abs_self x
  have := neg_le_abs x
  have := le_abs_self y
  have := neg_le_abs y
  rcases lt_trichotomy j i with h|h|h
  · have := mul_le_mul_of_nonneg_right (show j-i ≤ -1 by omega) (Int.natCast_nonneg q)
    omega
  · rw [h] at hj; exact hi.trans hj.symm
  have := mul_le_mul_of_nonneg_right (show 1 ≤ j-i by omega) (Int.natCast_nonneg q)
  omega

lemma Bad.ratio (bad : Bad V) (pq : 0 < q)
    (small : ∀ v ∈ V, ∃ t, Tiny q u v t) {a : ℕ} (ma : a ∈ V)
    {x : ℤ} (hx : Tiny q u a x) {v : ℕ} (mv : v ∈ V) {y : ℤ} (hy : Tiny q u v y) :
    a*|y| = v*|x| := by
  choose! w hw using small
  have h := bad.parallel pq hw ma mv
  rw [Tiny.unique pq (hw _ ma) hx,Tiny.unique pq (hw _ mv) hy] at h
  simpa only [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] using congrArg abs h

end RunnerSept
end


-- SeptStop.lean
section
namespace RunnerSept
open RunnerPair (folded noRel foldRep)
open RunnerPack (notZero notSame)
open RunnerSieve (Rep)

structure Seven (V : Finset ℕ) (a b c d e f g : ℕ) : Prop where
  bad : Bad V
  ma : a ∈ V
  mb : b ∈ V
  mc : c ∈ V
  md : d ∈ V
  me : e ∈ V
  mf : f ∈ V
  mg : g ∈ V
  cover : ∀ v ∈ V, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e ∨ v = f ∨ v = g
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ae : a ≠ e
  af : a ≠ f
  ag : a ≠ g
  bc : b ≠ c
  bd : b ≠ d
  be : b ≠ e
  bf : b ≠ f
  bg : b ≠ g
  cd : c ≠ d
  ce : c ≠ e
  cf : c ≠ f
  cg : c ≠ g
  de : d ≠ e
  df : d ≠ f
  dg : d ≠ g
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g

variable {V : Finset ℕ} {a b c d e f g q v x y z r s w k j : ℕ} {u : ℤ}

lemma tinyFold (pq : 0 < q) (h : Rep q u v x) (le : 21 * folded q k x ≤ q) :
    ∃ t : ℤ, Tiny q (u*k) v t ∧ |t| = (folded q k x : ℤ) := by
  obtain ⟨t,sg,rep⟩ := foldRep (k := k) h pq
  obtain ⟨i,hi⟩ := rep.dvd
  have l : (21 : ℤ)*folded q k x ≤ q := by exact_mod_cast le
  rcases sg with rfl|rfl
  · refine ⟨folded q k x,⟨⟨i,?_⟩,by simpa⟩,by simp⟩
    linear_combination -hi
  refine ⟨-(folded q k x : ℤ),⟨⟨-i,?_⟩,by simpa⟩,by simp⟩
  linear_combination hi

set_option maxHeartbeats 1200000 in
lemma Seven.block (h : Seven V a b c d e f g) (pq : 0 < q)
    (ra : Rep q u a 1) (rb : Rep q u b x) (rc : Rep q u c y)
    (rd : Rep q u d z) (re : Rep q u e r) (rf : Rep q u f s) (rg : Rep q u g w)
    (ret : cut q x y z r s w k) : False := by
  simp only [cut,Bool.and_eq_true,decide_eq_true_eq] at ret
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨pk,sk⟩,sx⟩,sy⟩,sz⟩,sr⟩,ss⟩,sw⟩,rel⟩ := ret
  have ek : folded q k 1 = k := by
    simp only [folded,mul_one,Nat.mod_eq_of_lt (show k < q by omega)]
    omega
  have small : ∀ v ∈ V, ∃ t, Tiny q (u*k) v t := by
    intro v mv
    rcases h.cover v mv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (tinyFold (k := k) pq ra (by rwa [ek])).imp fun _ l => l.1
    · exact (tinyFold pq rb sx).imp fun _ l => l.1
    · exact (tinyFold pq rc sy).imp fun _ l => l.1
    · exact (tinyFold pq rd sz).imp fun _ l => l.1
    · exact (tinyFold pq re sr).imp fun _ l => l.1
    · exact (tinyFold pq rf ss).imp fun _ l => l.1
    exact (tinyFold pq rg sw).imp fun _ l => l.1
  obtain ⟨t,ht,at'⟩ := tinyFold (k := k) pq ra (by rwa [ek])
  have ratio {v i : ℕ} (mv : v ∈ V) (hv : Rep q u v i) (le : 21 * folded q k i ≤ q) :
      a * folded q k i = k*v := by
    obtain ⟨w,hw,ew⟩ := tinyFold pq hv le
    have eq := h.bad.ratio pq small h.ma ht mv hw
    rw [ew,at',ek,mul_comm (v : ℤ)] at eq
    exact_mod_cast eq
  have ea := Nat.mul_comm a k
  have eb := ratio h.mb rb sx
  have ec := ratio h.mc rc sy
  have ed := ratio h.md rd sz
  have ee := ratio h.me re sr
  have ef := ratio h.mf rf ss
  have eg := ratio h.mg rg sw
  unfold obstruction at rel
  simp only [
    notZero (h.bad.pos _ h.mb) pk eb,
    notZero (h.bad.pos _ h.mc) pk ec,
    notZero (h.bad.pos _ h.md) pk ed,
    notZero (h.bad.pos _ h.me) pk ee,
    notZero (h.bad.pos _ h.mf) pk ef,
    notSame pk h.ab ea eb,
    notSame pk h.ac ea ec,
    notSame pk h.ad ea ed,
    notSame pk h.ae ea ee,
    notSame pk h.af ea ef,
    notSame pk h.bc eb ec,
    notSame pk h.bd eb ed,
    notSame pk h.be eb ee,
    notSame pk h.bf eb ef,
    notSame pk h.cd ec ed,
    notSame pk h.ce ec ee,
    notSame pk h.cf ec ef,
    notSame pk h.de ed ee,
    notSame pk h.df ed ef,
    notSame pk h.ef ee ef,
    noRel h.bad.free pk h.ma h.mb h.mc h.ab h.ac h.bc ea eb ec,
    noRel h.bad.free pk h.ma h.mb h.md h.ab h.ad h.bd ea eb ed,
    noRel h.bad.free pk h.ma h.mb h.me h.ab h.ae h.be ea eb ee,
    noRel h.bad.free pk h.ma h.mb h.mf h.ab h.af h.bf ea eb ef,
    noRel h.bad.free pk h.ma h.mc h.md h.ac h.ad h.cd ea ec ed,
    noRel h.bad.free pk h.ma h.mc h.me h.ac h.ae h.ce ea ec ee,
    noRel h.bad.free pk h.ma h.mc h.mf h.ac h.af h.cf ea ec ef,
    noRel h.bad.free pk h.ma h.md h.me h.ad h.ae h.de ea ed ee,
    noRel h.bad.free pk h.ma h.md h.mf h.ad h.af h.df ea ed ef,
    noRel h.bad.free pk h.ma h.me h.mf h.ae h.af h.ef ea ee ef,
    noRel h.bad.free pk h.mb h.mc h.md h.bc h.bd h.cd eb ec ed,
    noRel h.bad.free pk h.mb h.mc h.me h.bc h.be h.ce eb ec ee,
    noRel h.bad.free pk h.mb h.mc h.mf h.bc h.bf h.cf eb ec ef,
    noRel h.bad.free pk h.mb h.md h.me h.bd h.be h.de eb ed ee,
    noRel h.bad.free pk h.mb h.md h.mf h.bd h.bf h.df eb ed ef,
    noRel h.bad.free pk h.mb h.me h.mf h.be h.bf h.ef eb ee ef,
    noRel h.bad.free pk h.mc h.md h.me h.cd h.ce h.de ec ed ee,
    noRel h.bad.free pk h.mc h.md h.mf h.cd h.cf h.df ec ed ef,
    noRel h.bad.free pk h.mc h.me h.mf h.ce h.cf h.ef ec ee ef,
    noRel h.bad.free pk h.md h.me h.mf h.de h.df h.ef ed ee ef,
    notZero (h.bad.pos _ h.mg) pk eg,
    notSame pk h.ag ea eg,
    notSame pk h.bg eb eg,
    notSame pk h.cg ec eg,
    notSame pk h.dg ed eg,
    notSame pk h.eg ee eg,
    notSame pk h.fg ef eg,
    noRel h.bad.free pk h.ma h.mb h.mg h.ab h.ag h.bg ea eb eg,
    noRel h.bad.free pk h.ma h.mc h.mg h.ac h.ag h.cg ea ec eg,
    noRel h.bad.free pk h.ma h.md h.mg h.ad h.ag h.dg ea ed eg,
    noRel h.bad.free pk h.ma h.me h.mg h.ae h.ag h.eg ea ee eg,
    noRel h.bad.free pk h.ma h.mf h.mg h.af h.ag h.fg ea ef eg,
    noRel h.bad.free pk h.mb h.mc h.mg h.bc h.bg h.cg eb ec eg,
    noRel h.bad.free pk h.mb h.md h.mg h.bd h.bg h.dg eb ed eg,
    noRel h.bad.free pk h.mb h.me h.mg h.be h.bg h.eg eb ee eg,
    noRel h.bad.free pk h.mb h.mf h.mg h.bf h.bg h.fg eb ef eg,
    noRel h.bad.free pk h.mc h.md h.mg h.cd h.cg h.dg ec ed eg,
    noRel h.bad.free pk h.mc h.me h.mg h.ce h.cg h.eg ec ee eg,
    noRel h.bad.free pk h.mc h.mf h.mg h.cf h.cg h.fg ec ef eg,
    noRel h.bad.free pk h.md h.me h.mg h.de h.dg h.eg ed ee eg,
    noRel h.bad.free pk h.md h.mf h.mg h.df h.dg h.fg ed ef eg,
    noRel h.bad.free pk h.me h.mf h.mg h.ef h.eg h.fg ee ef eg,
    Bool.false_or] at rel
  contradiction

end RunnerSept
end


-- SeptSound.lean
section
namespace RunnerSept
open RunnerSieve (Rep)

open RunnerPack (encoded small)
open OMA.S_barely_lonely_runners_sum_triple
variable {v : ℕ}
variable {V : Finset ℕ} {a b c d e f g q x y z r s w j : ℕ} {u : ℤ}

lemma goodTime (pq : 0 < q) (h : Rep q u v x) {j : ℕ} (ok : clear q j x) :
    1/7 ≤ nearestIntDist (v * ((j : ℝ)*u/q)) := by
  obtain ⟨w,sw,e⟩ := h
  simp only [clear_spec,Bool.and_eq_true,decide_eq_true_eq] at ok
  let r := j*x%q
  have er : (r : ℤ) ≡ (j : ℤ)*(u*w) [ZMOD q] := by
    apply Int.ModEq.trans _ (e.mul_left _)
    rw [← Nat.cast_mul]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  obtain ⟨k,hk⟩ := er.dvd
  have eq : (j : ℝ)*(u*w)-r = q*k := by exact_mod_cast hk
  have p : (0 : ℝ) < q := by exact_mod_cast pq
  have l : (q : ℝ) ≤ 7*r := by exact_mod_cast ok.1
  have g : (7 : ℝ)*r ≤ 6*q := by exact_mod_cast ok.2
  have mid : 1/7 ≤ nearestIntDist ((r : ℝ)/q) := by
    let m := round ((r : ℝ)/q)
    change 1/7 ≤ |(r : ℝ)/q-(m : ℝ)|
    rcases le_or_gt m 0 with low|high
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast low
      apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le,le_div_iff₀ p]
      nlinarith
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    apply le_trans _ (neg_le_abs _)
    rw [neg_sub,le_sub_comm,div_le_iff₀ p]
    nlinarith
  rcases sw with rfl | rfl
  · apply RunnerGrid.signedTransfer mid k
    left
    push_cast at eq
    field_simp
    linarith
  apply RunnerGrid.signedTransfer mid (-k)
  right
  push_cast at eq ⊢
  field_simp
  linarith

lemma Seven.hit (h : Seven V a b c d e f g) (pq : 0 < q)
    (ia : (a : ℤ)*u ≡ 1 [ZMOD q])
    (rb : Rep q u b x) (rc : Rep q u c y)
    (rd : Rep q u d z) (re : Rep q u e r) (rf : Rep q u f s) (rg : Rep q u g w)
    (ok : win q x y z r s w j) : False := by
  simp only [win,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨A,B⟩,C⟩,D⟩,E⟩,F⟩,G⟩ := ok
  have ra : Rep q u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm]; exact ia.symm⟩
  apply h.bad.no
  apply RunnerShift.fromTime (by decide) h.bad.pos ((j : ℝ)*u/q)
  intro v mv
  norm_num
  rcases h.cover v mv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact goodTime pq ra A
  · exact goodTime pq rb B
  · exact goodTime pq rc C
  · exact goodTime pq rd D
  · exact goodTime pq re E
  · exact goodTime pq rf F
  exact goodTime pq rg G

end RunnerSept
end


-- SeptOrder.lean
section
namespace RunnerSept
open RunnerShift RunnerPlane Finset
variable {V : Finset ℕ} {a : ℕ}

lemma sortSix (h : Bad V) (ma : a ∈ V) (r : ℕ → ℕ) :
    ∃ b c d e f g, Seven V a b c d e f g ∧ r b ≤ r c ∧ r c ≤ r d ∧ r d ≤ r e ∧
      r e ≤ r f ∧ r f ≤ r g := by
  let A := V.erase a
  have ca : A.card = 6 := by unfold A; rw [card_erase_of_mem ma,h.card]
  obtain ⟨b,mb,lb⟩ := A.exists_min_image r (card_pos.mp (by omega))
  let B := A.erase b
  have cb : B.card = 5 := by unfold B; rw [card_erase_of_mem mb,ca]
  obtain ⟨c,mc,lc⟩ := B.exists_min_image r (card_pos.mp (by omega))
  let C := B.erase c
  have cc : C.card = 4 := by unfold C; rw [card_erase_of_mem mc,cb]
  obtain ⟨d,md,ld⟩ := C.exists_min_image r (card_pos.mp (by omega))
  let E := C.erase d
  have ce : E.card = 3 := by unfold E; rw [card_erase_of_mem md,cc]
  obtain ⟨e,me,f,mf,g,mg,ef,eg,fg,le,lf,cover⟩ := RunnerSieve.orderThree E ce r
  refine ⟨b,c,d,e,f,g,?_,lb c (mem_of_mem_erase mc),lc d (mem_of_mem_erase md),
    ld e (mem_of_mem_erase me),le,lf⟩
  have all : ∀ v ∈ V, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e ∨ v = f ∨ v = g := by
    intro v mv
    by_cases va : v = a
    · exact Or.inl va
    right
    by_cases vb : v = b
    · exact Or.inl vb
    right
    by_cases vc : v = c
    · exact Or.inl vc
    right
    by_cases vd : v = d
    · exact Or.inl vd
    exact Or.inr (cover v (mem_erase.mpr ⟨vd,mem_erase.mpr ⟨vc,mem_erase.mpr
      ⟨vb,mem_erase.mpr ⟨va,mv⟩⟩⟩⟩))
  simp only [E,C,B,A,mem_erase] at mb mc md me mf mg
  exact ⟨h,ma,mb.2,mc.2.2,md.2.2.2,me.2.2.2.2,mf.2.2.2.2,mg.2.2.2.2,all,
    mb.1.symm,mc.2.1.symm,md.2.2.1.symm,me.2.2.2.1.symm,mf.2.2.2.1.symm,mg.2.2.2.1.symm,
    mc.1.symm,md.2.1.symm,me.2.2.1.symm,mf.2.2.1.symm,mg.2.2.1.symm,
    md.1.symm,me.2.1.symm,mf.2.1.symm,mg.2.1.symm,me.1.symm,mf.1.symm,mg.1.symm,ef,eg,fg⟩

end RunnerSept
end

/-! Seven-speed analysis. The small slack in each test is valid because
the true distances lie on a grid with spacing 1/q. Credit: @abishekraom. -/
namespace RunnerStripe.Time
open RunnerPair.Short (span nums nums_up copies spread)
open RunnerPack (radix base digit digit_add digit_and digit_xor digit_mul digit_succ digit_zero)
variable {q m i x a : ℕ}

lemma numbers (hi : i < m) (hm : m ≤ 10000) : digit (nums m) i = i := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [nums_up]
    cases i with
    | zero => rw [digit_zero,Nat.mul_mod_right]
    | succ i =>
      rw [digit_succ,Nat.mul_div_cancel_left _ (by decide : 0 < base),digit_add,ih (by omega)
        (by omega),copies,if_pos (by omega)]
      intro k hk
      rw [ih (by omega) (by omega),copies,if_pos (by omega)]
      norm_num [base]
      omega

theorem scaled {q x j : ℕ} (pq : 0 < q) (bj : j < 16384) (hq : q ≤ 28000)
    (lo : 613550372 ≤ (radix*x/q*j)%radix)
    (hi : (radix*x/q*j)%radix < 3681400540) : clear q j x := by
  let c := radix*x/q
  let k := c*j/radix
  let r := c*j%radix
  have low : 613550372 ≤ r := lo
  have high : r < 3681400540 := hi
  have eq : r + radix*k = c*j := Nat.mod_add_div _ _
  have h1 : q*c ≤ radix*x := Nat.mul_div_le _ _
  have h2 : radix*x < q*(c+1) := Nat.lt_mul_div_succ _ pq
  have h3 : q*r + radix*(q*k) ≤ radix*(j*x) := by
    calc
      _ = q*(c*j) := by rw [← eq]; ring
      _ ≤ _ := by simpa [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul_right j h1
  have h4 : radix*(j*x) < q*r + radix*(q*k) + q*j := by
    calc
      _ < q*(c+1)*j := by
        have jp : 0 < j := by
          by_contra! z
          have j0 : j = 0 := by omega
          simp [r,j0] at low
        simpa [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_lt_mul_of_pos_right h2 jp
      _ = _ := by rw [mul_assoc q,show (c+1)*j = c*j+j by ring,← eq]; ring
  have l := Nat.mul_le_mul_left q low
  have u := Nat.mul_le_mul_left q high.le
  have b := Nat.mul_le_mul_left q bj.le
  norm_num [radix] at h3 h4 l u b
  have eqm : j*x%q = j*x-q*k := by
    have h : j*x = (j*x-q*k)+q*k := by omega
    calc
      _ = ((j*x-q*k)+q*k)%q := by rw [← h]
      _ = _ := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  simp only [clear,Bool.and_eq_true,decide_eq_true_eq,eqm]
  omega

lemma picks_eq (hq : q ≤ 28000) (hi : i < width q) :
    digit (picks q) i = i + q/7 := by
  have bd : width q ≤ 10000 := min_le_left _ _
  have bound : q/7 < base := by norm_num [base]; omega
  rw [picks,digit_add,numbers hi bd,spread bound,if_pos hi]
  intro k hk
  have l := hk.trans_lt hi
  rw [numbers l bd,spread bound,if_pos l]
  norm_num [base]
  omega


lemma offset (hq : q ≤ 28000) (hi : i < width q) : i + q/7 < 16384 := by
  have b : width q ≤ 10000 := min_le_left _ _
  omega

lemma biased (hq : q ≤ 28000) (hi : i < width q) (hx : x ≤ 2*q) (ha : a ≤ radix) :
    digit (radix*x/q*picks q + a*span (width q)) i = radix*x/q*(i+q/7)+a := by
  have ub : radix*x/q ≤ 2*radix := Nat.div_le_of_le_mul (by
    calc
      _ ≤ radix*(2*q) := Nat.mul_le_mul_left _ hx
      _ = _ := by ring)
  have hu {k : ℕ} (hk : k < width q) :
      radix*x/q*digit (picks q) k ≤ 2*radix*16384 := by
    rw [picks_eq hq hk]
    exact Nat.mul_le_mul ub (offset hq hk).le
  have val {k : ℕ} (hk : k < width q) :
      digit (radix*x/q*picks q) k = radix*x/q*digit (picks q) k := by
    apply digit_mul
    intro l hl
    exact lt_of_le_of_lt (hu (hl.trans_lt hk)) (by decide)
  have sm : a < base := ha.trans_lt (by decide)
  rw [digit_add,val hi,picks_eq hq hi,spread sm,if_pos hi]
  intro k hk
  have l := hk.trans_lt hi
  rw [val l,spread sm,if_pos l]
  exact lt_of_le_of_lt (Nat.add_le_add (hu l) ha) (by decide)

lemma accepts (pq : 0 < q) (hq : q ≤ 28000) (hi : i < width q) (hx : x ≤ 2*q)
    (ok : (digit (gate q x) i).testBit 32) : clear q (i+q/7) x := by
  simp only [gate,digit_and,Nat.testBit_and,Bool.and_eq_true] at ok
  have h := ok.1
  rw [digit_xor,biased hq hi hx (by decide),biased hq hi hx (by decide),Nat.testBit_xor] at h
  simp only [Nat.testBit_eq_decide_div_mod_eq] at h
  apply scaled pq (offset hq hi) hq
  all_goals
    generalize radix*x/q*(i+q/7) = t at *
    norm_num [radix] at h ⊢
    omega


lemma column {j : ℕ} (h : (digit (gate q x) i).testBit j) : i < width q ∧ j = 32 := by
  rw [gate,digit_and,Nat.testBit_and,Bool.and_eq_true] at h
  have t := h.2
  rw [spread (by decide : radix < base)] at t
  split at t
  · rename_i hi
    exact ⟨hi,by rw [radix,Nat.testBit_two_pow,decide_eq_true_eq] at t; exact t.symm⟩
  simp at t


end RunnerStripe.Time
namespace RunnerStripe.Fast
open RunnerPack (radix entry)
open RunnerStripe.Time (width clear)
open RunnerPair (folded rel)

lemma forced (x : ℕ) (p : ℕ → Bool) : forceNat x p = p x := by
  unfold forceNat
  rfl

variable {n q x y d i j : ℕ}

def get (q x i : ℕ) := x / unit q ^ i % unit q

lemma unit_eq (q : ℕ) : unit q = 2 ^ stride q := by simp [unit,Nat.shiftLeft_eq]
lemma unit_pos (q : ℕ) : 0 < unit q := by rw [unit_eq]; exact Nat.two_pow_pos _
lemma twice (q : ℕ) : unit q = cap q * 2 := by rw [unit_eq,stride,cap,pow_succ]

lemma join_eq (q n x y : ℕ) : join q n x y =
    x % unit q ^ (2^n) + unit q ^ (2^n) * y := by rfl

lemma low (hi : i < 2^n) : get q (join q n x y) i = get q x i := by
  have eq : (join q n x y)%unit q^(2^n) = x%unit q^(2^n) := by
    simp only [join_eq,Nat.add_mul_mod_self_left,Nat.mod_mod]
  have dvd : unit q ^ i * unit q ∣ unit q ^ (2^n) := by
    rw [← pow_succ]
    exact pow_dvd_pow _ hi
  rw [get,get,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
      ← Nat.mod_mod_of_dvd (join q n x y) dvd,eq,Nat.mod_mod_of_dvd _ dvd]

lemma high : get q (join q n x y) (2^n+i) = get q y i := by
  have pos := pow_pos (unit_pos q) (2^n)
  rw [get,get,pow_add,← Nat.div_div_eq_div_mul,join_eq,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (Nat.mod_lt x pos),zero_add]

lemma copies (hx : x < unit q) (hi : i < 2^n) : get q (tile q x n) i = x := by
  induction n generalizing i with
  | zero =>
    have e : i = 0 := by simpa using hi
    simp [tile,get,e,Nat.mod_eq_of_lt hx]
  | succ n ih =>
    rw [tile]
    rw [pow_succ] at hi
    rcases lt_or_ge i (2^n) with l|l
    · rw [low l,ih l]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [high,ih (by omega)]

lemma choose (hx : x < unit q) (hy : y < unit q) (hi : i < 2^n) :
    get q (fan q x y d n) i = if i.testBit d then y else x := by
  induction n generalizing i with
  | zero =>
    have e : i = 0 := by simpa using hi
    simp [fan,get,e,Nat.mod_eq_of_lt hx]
  | succ n ih =>
    rw [pow_succ] at hi
    rw [fan]
    by_cases eq : n = d
    · subst d
      rw [if_pos (beq_self_eq_true n)]
      rcases lt_or_ge i (2^n) with l|l
      · rw [low l,copies hx l,Nat.testBit_lt_two_pow l,if_neg (by decide)]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
      have hk : k < 2^n := by omega
      rw [high,copies hy hk,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hk]
      rfl
    rw [if_neg (by simpa using eq : ¬(n == d) = true)]
    rcases lt_or_ge i (2^n) with l|l
    · rw [low l,ih l]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    have hk : k < 2^n := by omega
    have same : (2^n+k).testBit d = k.testBit d := by
      rcases lt_or_gt_of_ne eq with e|e
      · have lt : 2^n+k < 2^d := by
          exact lt_of_lt_of_le (by rw [pow_succ]; omega : 2^n+k < 2^(n+1))
            (Nat.pow_le_pow_right (by decide) e)
        rw [Nat.testBit_lt_two_pow lt,Nat.testBit_lt_two_pow (by omega : k < 2^d)]
      have t := Nat.testBit_mod_two_pow (2^n+k) n d
      rw [Nat.add_mod_left,Nat.mod_eq_of_lt hk,decide_eq_true e,Bool.true_and] at t
      exact t.symm
    rw [high,ih hk,same]

lemma and_get : get q (x &&& y) i = get q x i &&& get q y i := by
  simp only [get,unit_eq,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow]

lemma xor_get : get q (x ^^^ y) i = get q x i ^^^ get q y i := by
  simp only [get,unit_eq,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,
    Nat.xor_mod_two_pow]

lemma add_get (ok : ∀ k ≤ i, get q x k + get q y k < unit q) :
    get q (x+y) i = get q x i + get q y i := by
  have succ (z k : ℕ) : get q z (k+1) = get q (z/unit q) k := by
    rw [get,get,pow_succ',Nat.div_div_eq_div_mul]
  induction i generalizing x y with
  | zero =>
    have h := ok 0 le_rfl
    simp only [get,pow_zero,Nat.div_one] at h ⊢
    exact (Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt h)
  | succ i ih =>
    have h := ok 0 (by omega)
    simp only [get,pow_zero,Nat.div_one] at h
    rw [succ,succ x,succ y,Nat.add_div (unit_pos q)]
    simp only [if_neg (not_le.mpr h),add_zero]
    exact ih fun k hk => by simpa only [succ] using ok (k+1) (by omega)

end RunnerStripe.Fast
namespace RunnerStripe.Fast
open RunnerPack (entry)
open RunnerStripe.Time (width column accepts)
open RunnerPack (digit base)
variable {q w m x n i j a b c d e f g : ℕ}

lemma smeared (h : (smear w n m).testBit j) :
    ∃ k, m.testBit k ∧ j ≡ k [MOD w] := by
  induction n generalizing j with
  | zero => exact ⟨j,h,Nat.ModEq.refl _⟩
  | succ n ih =>
    rw [smear,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with l|r
    · exact ih l
    obtain ⟨k,hk,eq⟩ := ih r
    refine ⟨k,hk,Nat.ModEq.trans ?_ eq⟩
    simp only [Nat.ModEq,Nat.mul_add_mod_self_left]

lemma ticket (h : (compressed q x).testBit j) :
    ∃ i, i < width q ∧ j ≡ 64*i+32 [MOD period q] ∧ (digit (RunnerStripe.Time.gate q x) i).testBit 32 := by
  rw [compressed,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Bool.and_eq_true] at h
  obtain ⟨k,hk,eq⟩ := smeared h.2
  have hit : (digit (RunnerStripe.Time.gate q x) (k/64)).testBit (k%64) := by
    rw [digit,base,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,Nat.div_add_mod,Bool.and_eq_true]
    exact ⟨decide_eq_true (Nat.mod_lt _ (by decide)),hk⟩
  obtain ⟨hi,rem⟩ := column hit
  rw [rem] at hit
  exact ⟨k/64,hi,by rwa [← rem,Nat.div_add_mod],hit⟩

lemma unique {l : ℕ} (hi : i < width q) (hl : l < width q)
    (a : j ≡ 64*i+32 [MOD period q]) (b : j ≡ 64*l+32 [MOD period q]) : i = l := by
  have even : ¬2 ∣ period q := by unfold period; omega
  have cop : Nat.Coprime 64 (period q) := (Nat.prime_two.coprime_iff_not_dvd.mpr even).pow_left 6
  have eq := Nat.ModEq.add_right_cancel' 32 (a.symm.trans b)
  have small : width q ≤ period q := by unfold period; omega
  have r : i ≡ l [MOD period q] := Nat.ModEq.cancel_left_of_coprime cop.symm.gcd_eq_one eq
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt (hi.trans_le small),
    Nat.mod_eq_of_lt (hl.trans_le small)] using r

lemma common (pq : 0 < q) (hq : q ≤ 28000)
    (sb : b ≤ q) (sc : c ≤ q) (sd : d ≤ q) (se : e ≤ q) (sf : f ≤ q) (sg : g ≤ q)
    (a1 : (compressed q 1).testBit j) (ab : (compressed q b).testBit j)
    (ac : (compressed q c).testBit j) (ad : (compressed q d).testBit j)
    (ae : (compressed q e).testBit j) (af : (compressed q f).testBit j) (ag : (compressed q g).testBit j) :
    ∃ t, win q b c d e f g t := by
  obtain ⟨i,hi,eq,hit⟩ := ticket a1
  have clear {x : ℕ} (sx : x ≤ q) (hx : (compressed q x).testBit j) :
      RunnerStripe.Time.clear q (i+q/7) x := by
    obtain ⟨l,hl,eq',hit'⟩ := ticket hx
    obtain rfl := unique hi hl eq eq'
    exact accepts pq hq hi (by omega) hit'
  refine ⟨i+q/7,?_⟩
  simp only [win,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨clear pq a1,clear sb ab⟩,clear sc ac⟩,clear sd ad⟩,clear se ae⟩,clear sf af⟩,clear sg ag⟩

end RunnerStripe.Fast
namespace RunnerStripe.Fast
open RunnerPack (entry)
variable {n q x y d i j b c e f g : ℕ}

lemma small (q x : ℕ) : compressed (2*q) x < cap q := by
  unfold compressed cap
  simp only [Nat.shiftLeft_eq,one_mul]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

lemma half (q : ℕ) : cap q < unit q := by
  have pos : 0 < cap q := Nat.two_pow_pos _
  rw [twice]
  omega

lemma pair (hi : i < 64) :
    get q (dual q x d) i = compressed (2*q) (entry q x d i) := by
  rw [dual,choose ((small q x).trans (half q)) ((small q (q-x)).trans (half q)) hi,entry]
  split <;> rfl

lemma pool_eq (q b c d e f g : ℕ) : pool q b c d e f g =
    tile q (compressed (2*q) 1) 6 &&& dual q b 0 &&& dual q c 1 &&&
    dual q d 2 &&& dual q e 3 &&& dual q f 4 &&& dual q g 5 := by rfl
lemma left_eq (q b c d e f g : ℕ) : left q b c d e f g =
    marks q ^^^ ((pool q b c d e f g + tile q (cap q-1) 6) &&& marks q) := by rfl

lemma baseWord (hi : i < 64) :
    get q (pool q b c d e f g) i < cap q := by
  simp only [pool_eq,and_get,copies (n := 6) ((small q 1).trans (half q)) hi]
  exact lt_of_le_of_lt (Nat.and_le_left.trans (Nat.and_le_left.trans (Nat.and_le_left.trans
    (Nat.and_le_left.trans (Nat.and_le_left.trans Nat.and_le_left))))) (small q 1)

lemma sign (hi : i < 64) (h : (get q (left q b c d e f g) i).testBit (period (2*q)) = false) :
    get q (pool q b c d e f g) i ≠ 0 := by
  have hin : cap q - 1 < unit q := lt_of_le_of_lt (Nat.sub_le _ _) (half q)
  have ok : ∀ k ≤ i,
      get q (pool q b c d e f g) k + get q (tile q (cap q-1) 6) k < unit q := by
    intro k hk
    have l := hk.trans_lt hi
    have s := baseWord (q := q) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g) l
    rw [copies hin l,twice]
    omega
  intro zero
  have low : (cap q - 1).testBit (period (2*q)) = false :=
    Nat.testBit_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  rw [left_eq,xor_get,and_get,marks,copies (half q) hi,add_get ok,copies hin hi,zero,zero_add,
    Nat.testBit_xor,Nat.testBit_and,low,cap,Nat.testBit_two_pow,decide_eq_true rfl] at h
  contradiction

lemma extract (hi : i < 64) (ok : get q (pool q b c d e f g) i ≠ 0) :
    ∃ j, (compressed (2*q) 1).testBit j ∧
      (compressed (2*q) (entry q b 0 i)).testBit j ∧
      (compressed (2*q) (entry q c 1 i)).testBit j ∧
      (compressed (2*q) (entry q d 2 i)).testBit j ∧
      (compressed (2*q) (entry q e 3 i)).testBit j ∧
      (compressed (2*q) (entry q f 4 i)).testBit j ∧
      (compressed (2*q) (entry q g 5 i)).testBit j := by
  have h := Nat.testBit_log2 ok
  generalize (get q (pool q b c d e f g) i).log2 = k at h
  simp only [pool_eq,and_get,copies (n := 6) ((small q 1).trans (half q)) hi,pair hi,
    Nat.testBit_and,Bool.and_eq_true] at h
  exact ⟨k,h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

lemma each_ok {p : ℕ → Bool} (yes : each (stride q) p n x)
    (h : (get q x i).testBit (period (2*q))) : p i := by
  have pos : 0 < stride q := Nat.succ_pos _
  rw [get,unit_eq,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Bool.and_eq_true] at h
  have bit := h.2
  clear h
  induction n generalizing x with
  | zero =>
    simp only [each,beq_iff_eq] at yes
    simp [yes] at bit
  | succ n ih =>
    rw [each,Bool.or_eq_true] at yes
    rcases yes with z|step
    · simp [beq_iff_eq.mp z] at bit
    dsimp only at step
    rw [Bool.and_eq_true] at step
    let l := locate (stride q) 64 (x >>> (stride q-1))
    by_cases eq : l = i
    · exact eq ▸ (show p l from step.1)
    have ne : stride q*l + (stride q-1) ≠ stride q*i+period (2*q) := by
      rw [show stride q-1 = period (2*q) by unfold stride; omega]
      exact fun same => eq (Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel same))
    apply ih step.2
    rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_false ne,bit]
    rfl

end RunnerStripe.Fast
namespace RunnerStripe.Fast
open RunnerSept (Seven encoding)
open RunnerSieve (Rep)
open RunnerPack (encoded)
variable {V : Finset ℕ} {a b c d e f g q x y z r s w j n : ℕ} {u : ℤ}
lemma cut_closed (h : Seven V a b c d e f g) (pq : 0 < q)
    (ia : (a : ℤ)*u ≡ 1 [ZMOD q])
    (rb : Rep q u b x) (rc : Rep q u c y) (rd : Rep q u d z)
    (re : Rep q u e r) (rf : Rep q u f s) (rg : Rep q u g w)
    (ok : quickCut q x y z r s w) : False := by
  have ra : Rep q u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm]; exact ia.symm⟩
  rw [quickCut,Bool.and_eq_true] at ok
  rw [forced] at ok
  exact h.block pq ra rb rc rd re rf rg ok.2

set_option maxHeartbeats 1500000 in
theorem descent (h : Seven V a b c d e f g) (pq : 0 < q)
    (sx : x ≤ q) (sy : y ≤ q) (sz : z ≤ q) (sr : r ≤ q) (ss : s ≤ q) (sw : w ≤ q)
    (rb : Rep q u b x) (rc : Rep q u c y) (rd : Rep q u d z)
    (re : Rep q u e r) (rf : Rep q u f s) (rg : Rep q u g w)
    (inv : (a : ℤ)*u ≡ 1 [ZMOD ↑(2^n*q : ℕ)]) (bd : 2^n*q ≤ 28000)
    (ok : visit n q x y z r s w) : False := by
  induction n generalizing q x y z r s w with
  | zero =>
    simp only [pow_zero,one_mul] at inv
    rw [visit] at ok
    exact cut_closed h pq inv rb rc rd re rf rg ok
  | succ n ih =>
    have ia := inv.of_dvd (show (q : ℤ) ∣ ↑(2^(n+1)*q : ℕ) by exact_mod_cast dvd_mul_left q _)
    rw [visit,Bool.or_eq_true] at ok
    rcases ok with cut|all
    · exact cut_closed h pq ia rb rc rd re rf rg cut
    obtain ⟨B,hb⟩ := encoded rb sx
    obtain ⟨C,hc⟩ := encoded rc sy
    obtain ⟨D,hd⟩ := encoded rd sz
    obtain ⟨E,he⟩ := encoded re sr
    obtain ⟨F,hf⟩ := encoded rf ss
    obtain ⟨G,hg⟩ := encoded rg sw
    obtain ⟨i,ib,ic,id,ie,if',ig⟩ := encoding B C D E F G
    rw [pow_succ,mul_assoc] at inv bd
    cases m : (get q (left q x y z r s w) i.val).testBit (period (2*q)) with
    | true =>
      have next := each_ok (q := q) (i := i.val) (n := 64) (x := left q x y z r s w) all m
      simp only [forced] at next
      exact ih (by omega) (RunnerPack.small sx) (RunnerPack.small sy) (RunnerPack.small sz)
        (RunnerPack.small sr) (RunnerPack.small ss) (RunnerPack.small sw)
        (hb _ _ ib) (hc _ _ ic) (hd _ _ id) (he _ _ ie) (hf _ _ if') (hg _ _ ig) inv bd next
    | false =>
      have ia' := inv.of_dvd (show ((2*q : ℕ) : ℤ) ∣ ↑(2^n*(2*q) : ℕ) by
        exact_mod_cast dvd_mul_left (2*q) (2^n))
      have up : 2*q ≤ 28000 := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans bd
      obtain ⟨j,hit,h1,h2,h3,h4,h5,h6⟩ := extract i.isLt (sign i.isLt m)
      obtain ⟨t,tick⟩ := common (by omega) up (RunnerPack.small sx) (RunnerPack.small sy)
        (RunnerPack.small sz) (RunnerPack.small sr) (RunnerPack.small ss) (RunnerPack.small sw) hit h1 h2 h3 h4 h5 h6
      refine h.hit (j := t) (by omega) ia' (hb _ _ ib) (hc _ _ ic) (hd _ _ id) (he _ _ ie)
        (hf _ _ if') (hg _ _ ig) ?_
      simp only [RunnerSept.win, RunnerSept.clear_spec]
      exact tick

end RunnerStripe.Fast

namespace RunnerStripe.Fast
open RunnerPair (allPos member)
open RunnerSept (pairs triples total fill idx clear fits room filled)

variable {q n g f e d c b i k x : ℕ}

lemma picked {w : ℕ → ℕ} {p : ℕ → ℕ → Bool}
    (lo : 0 < d) (hi : d ≤ k) (sm : i < w d)
    (yes : unpack w p k x) (hit : x.testBit (total w (d-1)+i)) :
    ∃ m, p d m ∧ m.testBit i := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [unpack,Bool.or_eq_true] at yes
    rcases yes with z|step
    · simp [beq_iff_eq.mp z] at hit
    simp only [Bool.and_eq_true,Bool.or_eq_true,forced] at step
    rcases eq_or_lt_of_le hi with rfl|lt
    · rw [Nat.add_sub_cancel] at hit
      have h : (x >>> total w k).testBit i := by
        rwa [Nat.testBit_shiftRight]
      refine ⟨_,?_,h⟩
      exact step.1.resolve_left (fun z => by simp [beq_iff_eq.mp z] at h)
    have le : d ≤ k := by omega
    apply ih le step.2
    rw [Nat.testBit_and,Bool.and_eq_true,filled]
    exact ⟨hit,room lo le sm⟩

end RunnerStripe.Fast

section

/-! Seven-speed analysis. Constraints for a minimal bounded seven-speed
counterexample. Uses the deletion argument of the merged R2, including
@Harry-Jing's observation. Yi, Gill, Kim and Bu, arXiv:2610.40694v3,
Conjecture 1.20. Credit: @abishekraom. -/
namespace RunnerStripe
open Finset RunnerPlane RunnerQuarter RunnerShift
open OMA.R_barely_lonely_runners_sum_triple_R2
variable {V : Finset ℕ} {p M : ℕ}

def factors (V : Finset ℕ) (p : ℕ) := V.filter (fun v => p ∣ v)

lemma lower (prime : p.Prime) (r : Rigid 7 V)
    (some : ∃ v ∈ V, ¬ p ∣ v) : p ≤ (exceptions V p).card * slots 7 p := by
  obtain ⟨v,m,n⟩ := some
  have b := r.2 p prime.pos ⟨v,mem_filter.mpr ⟨m,n⟩⟩
  have eq : ∑ v ∈ exceptions V p, cost 7 p v = ∑ _v ∈ exceptions V p, slots 7 p := by
    apply sum_congr rfl
    intro x hx
    have cop := prime.coprime_iff_not_dvd.mpr (mem_filter.mp hx).2
    simp [cost,cop.gcd_eq_one]
  simpa only [eq,sum_const,smul_eq_mul] using b

lemma hasFactor (pos : ∀ v ∈ V, 0 < v) (no : ¬ Labels 7 V)
    (lo : 0 < p) (hi : p ≤ 7) : (factors V p).Nonempty := by
  by_contra h
  apply no
  apply fromTime (by decide) pos (1/(p : ℝ))
  intro v mv
  have nd : ¬ p ∣ v := fun d => h ⟨v,mem_filter.mpr ⟨mv,d⟩⟩
  rw [← mul_div_assoc,mul_one]
  exact (one_div_le_one_div_of_le (by exact_mod_cast lo) (by exact_mod_cast hi)).trans
    (fraction lo nd)

lemma smaller (card : V.card = 7) (pos : ∀ v ∈ V, 0 < v) (free : Free V)
    (top : ∀ v ∈ V, v ≤ M) (no : ¬ Labels 7 V)
    (previous : ∀ i < M, Bounded 7 i) (large : 2 ≤ p) : ∃ v ∈ V, ¬p ∣ v := by
  by_contra! all
  obtain ⟨v,mv⟩ := card_pos.mp (show 0 < V.card by omega)
  have k := (Nat.le_of_dvd (pos v mv) (all v mv)).trans (top v mv)
  have up : M ≤ (M-1)*p := by
    have := Nat.mul_le_mul_left (M-1) large
    omega
  apply no
  apply shrink (n := 7) (q := (M-1)*p) (h := M-1) (by decide) (by omega)
    (by omega) le_rfl card pos free (fun x mx => (top x mx).trans up)
    _ (previous (M-1) (by omega))
  exact fun x mx => Nat.mul_dvd_mul_left _ (all x mx)

structure Thin (V : Finset ℕ) : Prop where
  card : V.card = 7
  pos : ∀ v ∈ V, 0 < v
  free : Free V
  top : ∀ v ∈ V, v ≤ 85766121
  small : ∀ i : ℕ, 0 < i → i ≤ 7 → (factors V i).Nonempty
  primitive : ∀ i : ℕ, 2 ≤ i → ∃ v ∈ V, ¬i ∣ v
  odd : 2 ≤ (exceptions V 2).card
  third : 3 ≤ (exceptions V 3).card
  seventh : (factors V 7).card ≤ 3

theorem bound (finite : ∀ W : Finset ℕ, Thin W → Labels 7 W)
    (M : ℕ) (le : M ≤ 85766121) : Bounded 7 M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro V card pos free top
    by_contra no
    have prim := fun (p : ℕ) (hp : 2 ≤ p) =>
      smaller card pos free top no (fun i lt => ih i lt (by omega)) hp
    have r : Rigid 7 V := by
      apply obstruction (by decide) card pos _ no
      intro x mx
      have sub := erase_subset x V
      apply RunnerPack.six _ (by rw [card_erase_of_mem mx,card])
        (fun a ma => pos a (sub ma))
      exact fun a ma b mb ab m => free a (sub ma) b (sub mb) ab (sub m)
    have two := lower Nat.prime_two r (prim 2 le_rfl)
    have three := lower Nat.prime_three r (prim 3 (by decide))
    have seven := lower (by decide : Nat.Prime 7) r (prim 7 (by decide))
    have add : (factors V 7).card + (exceptions V 7).card = 7 :=
      (V.card_filter_add_card_filter_not (fun v => 7 ∣ v)).trans card
    norm_num [slots] at two three seven
    exact no (finite V ⟨card,pos,free,fun v mv => (top v mv).trans le,
      fun _ lo hi => hasFactor pos no lo hi,prim,two,three,by omega⟩)

end RunnerStripe

/-! A nonvanishing modulus sensitive only to the number of multiples of seven.
The case p = 7 tests 49, so it too must be counted in the product. -/
namespace RunnerStripe
open Finset RunnerPlane
def pool : ℕ → Finset ℕ
  | 1 => {5,7,11,13,17,19,23}
  | 2 => {7,11,13,17,19,23,29,31,37,41,43}
  | _ => {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem enough : ∀ k ∈ ({1,2,3} : Finset ℕ),
    (∀ p ∈ pool k, p.Prime ∧ 5 ≤ p ∧ p ≤ 61) ∧
    (12252303 : ℕ)^k < ∏ p ∈ pool k, p := by decide +kernel

variable {V : Finset ℕ}
theorem count (h : Thin V) : (factors V 7).card ∈ ({1,2,3} : Finset ℕ) := by
  have pos := card_pos.mpr (h.small 7 (by decide) le_rfl)
  have lim := h.seventh
  simp only [mem_insert,mem_singleton]
  omega

theorem choose (h : Thin V) :
    ∃ p ∈ pool (factors V 7).card, ∀ v ∈ V, ¬7*p ∣ v := by
  let W := factors V 7
  obtain ⟨spec,large⟩ := enough W.card (count h)
  have bounds (v : ℕ) (m : v ∈ W) : 0 < v/7 ∧ v/7 ≤ 12252303 := by
    obtain ⟨mv,dv⟩ := mem_filter.mp m
    have lo := Nat.le_of_dvd (h.pos v mv) dv
    have hi := h.top v mv
    omega
  have pos : 0 < ∏ v ∈ W, v/7 := prod_pos fun v mv => (bounds v mv).1
  have top : (∏ v ∈ W, v/7) ≤ 12252303^W.card := calc
    _ ≤ ∏ _v ∈ W, (12252303 : ℕ) := prod_le_prod' (fun v mv => (bounds v mv).2)
    _ = _ := prod_const _
  by_contra! all
  have div : (∏ p ∈ pool W.card, p) ∣ ∏ v ∈ W, v/7 := by
    apply prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (spec p hp).1)
    intro p hp
    obtain ⟨v,mv,dv⟩ := all p hp
    have d : 7 ∣ v := dvd_trans (dvd_mul_right 7 p) dv
    have m : v ∈ W := mem_filter.mpr ⟨mv,d⟩
    apply dvd_trans _ (dvd_prod_of_mem (fun v => v/7) m)
    obtain ⟨x,rfl⟩ := dv
    rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 7)]
    exact dvd_mul_right _ _
  exact (not_lt.mpr ((Nat.le_of_dvd pos div).trans top)) large

end RunnerStripe
end

section
namespace RunnerStripe
open RunnerPlane RunnerShift RunnerSix RunnerGrid Finset
open OMA.S_barely_lonely_runners_sum_triple
variable {V : Finset ℕ} {p : ℕ}

/-- If all speeds outside the seven-divisible core vanish modulo p,
combine the three-speed grid with a shift by one seventh. -/
theorem pivot (h : Thin V) (no : ¬ Labels 7 V) (hp : p.Prime)
    (missing : ∀ v ∈ V, ¬7*p ∣ v) :
    ∃ a ∈ V, ¬7 ∣ a ∧ ¬p ∣ a := by
  by_contra! none
  by_cases eq : p = 7
  · obtain ⟨a,ma,da⟩ := h.primitive 7 (by decide)
    exact da (eq ▸ none a ma da)
  have nz (v : ℕ) (mv : v ∈ factors V 7) : ¬p ∣ v := by
    obtain ⟨m,d⟩ := mem_filter.mp mv
    exact fun e => missing v m ((Nat.coprime_primes (by decide) hp).mpr
      (Ne.symm eq) |>.mul_dvd_of_dvd_of_dvd d e)
  have few := h.seventh
  obtain ⟨a,ea⟩ := h.small 7 (by decide) le_rfl
  obtain ⟨b,mb,c,mc,cover⟩ : ∃ b ∈ factors V 7, ∃ c ∈ factors V 7,
      ∀ v ∈ factors V 7, v = a ∨ v = b ∨ v = c := by
    by_cases ub : ∀ v ∈ factors V 7, v = a
    · exact ⟨a,ea,a,ea,fun v m => Or.inl (ub v m)⟩
    push Not at ub
    obtain ⟨b,mb,ba⟩ := ub
    by_cases uc : ∀ v ∈ factors V 7, v = a ∨ v = b
    · exact ⟨b,mb,b,mb,fun v m => (uc v m).imp_right Or.inl⟩
    push Not at uc
    obtain ⟨c,mc,ca,cb⟩ := uc
    have sub : ({a,b,c} : Finset ℕ) ⊆ factors V 7 := by
      intro v mv
      simp only [mem_insert,mem_singleton] at mv
      rcases mv with rfl|rfl|rfl <;> assumption
    have eq := eq_of_subset_of_card_le sub (by simpa [ba.symm,ca.symm,cb.symm] using few)
    exact ⟨b,mb,c,mc,fun v mv => by simpa [← eq] using mv⟩
  have trip : TripleTime 7 p a b c := by
    by_contra bad
    obtain ⟨_,g,k,pat,lt,imp,prod,_⟩ :=
      threeGrid (by decide) hp.pos (nz a ea) (nz b mb) (nz c mc) bad
    have kd : k ∣ p := ⟨g,by rw [prod,mul_comm]⟩
    have primeD := (Nat.dvd_prime hp).mp kd
    have parity := hp.eq_two_or_odd
    unfold RunnerSix.Pattern at pat
    omega
  obtain ⟨t,⟨j,hj⟩,A,B,C⟩ := trip
  apply no
  apply fromTime (by decide) h.pos (t+1/7)
  intro v mv
  by_cases d : 7 ∣ v
  · have safe : SafeAt 7 v t := by
      rcases cover v (mem_filter.mpr ⟨mv,d⟩) with rfl|rfl|rfl <;> assumption
    obtain ⟨i,rfl⟩ := d
    apply signedTransfer safe i
    left
    push_cast
    ring
  have good := fraction (by decide : 0 < 7) d
  obtain ⟨i,hi⟩ := none v mv d
  apply signedTransfer good (i*j)
  left
  rw [hi]
  push_cast
  rw [mul_add,mul_right_comm,hj]
  ring
end RunnerStripe
end

section

namespace RunnerStripe
open Finset RunnerShift RunnerPlane RunnerSieve
variable {V : Finset ℕ} {p a : ℕ}

structure Lead (p : ℕ) (V : Finset ℕ) (a : ℕ) (u : ℤ) : Prop where
  ma : a ∈ V
  unit7 : ¬7 ∣ a
  unitp : ¬p ∣ a
  inv : (a : ℤ)*u ≡ 1 [ZMOD ↑(7*p : ℕ)]
  path : (a : ℤ)*u ≡ 1 [ZMOD ↑(2^7*(7*p) : ℕ)] ∨
    (2 ∣ a ∧ (∀ v ∈ V, ¬2 ∣ v → 7 ∣ v ∨ p ∣ v) ∧
      ∃ i : ℕ, (i : ℤ)*u ≡ 1 [ZMOD ↑(2*(7*p) : ℕ)])

theorem lead (h : Thin V) (no : ¬Labels 7 V)
    (hp : p.Prime) (lp : 5 ≤ p) (missing : ∀ v ∈ V, ¬7*p ∣ v) :
    ∃ a u, Lead p V a u := by
  have cop (a : ℕ) (l : ¬7 ∣ a) (r : ¬p ∣ a) : (7*p).Coprime a :=
    Nat.coprime_mul_iff_left.mpr
      ⟨(show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr l,hp.coprime_iff_not_dvd.mpr r⟩
  by_cases existsOdd : ∃ a ∈ V, ¬2 ∣ a ∧ ¬7 ∣ a ∧ ¬p ∣ a
  · obtain ⟨a,ma,odd,l,r⟩ := existsOdd
    obtain ⟨u,inv⟩ := inverse (Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left 7,cop a l r⟩)
    exact ⟨a,u,ma,l,r,inv.of_dvd (by exact_mod_cast dvd_mul_left (7*p) (2^7)),Or.inl inv⟩
  have only (v : ℕ) (m : v ∈ V) (odd : ¬2 ∣ v) : 7 ∣ v ∨ p ∣ v := by
    by_contra! both
    exact existsOdd ⟨v,m,odd,both⟩
  obtain ⟨a,ma,l,r⟩ := pivot h no hp missing
  have even : 2 ∣ a := by
    by_contra z
    exact (only a ma z).elim l r
  have odd : ¬2 ∣ a+7*p := by
    rcases hp.eq_two_or_odd with eq|oddp <;> omega
  have c : (7*p).Coprime (a+7*p) := by simpa using cop a l r
  obtain ⟨u,inv⟩ := inverse (Nat.coprime_mul_iff_left.mpr
    ⟨Nat.prime_two.coprime_iff_not_dvd.mpr odd,c⟩)
  refine ⟨a,u,ma,l,r,?_,Or.inr ⟨even,only,a+7*p,inv⟩⟩
  apply Int.ModEq.trans _ (inv.of_dvd (show ((7*p : ℕ) : ℤ) ∣ ↑(2*(7*p) : ℕ) by exact_mod_cast dvd_mul_left (7*p) 2))
  apply Int.ModEq.mul_right
  rw [Int.modEq_iff_dvd,Nat.cast_add,add_sub_cancel_left]

end RunnerStripe
end

section
namespace RunnerSept
open RunnerPair (folded noRel)
open RunnerPack (notZero notSame)
open RunnerSieve (Rep)
variable {V : Finset ℕ} {a b c d e f g q v x y z r s w k j o : ℕ} {u : ℤ}

set_option maxHeartbeats 1200000 in
lemma Seven.stopImpossible (h : Seven V a b c d e f g) (pq : 0 < q)
    (ra : Rep q u a o) (rb : Rep q u b x) (rc : Rep q u c y)
    (rd : Rep q u d z) (re : Rep q u e r) (rf : Rep q u f s) (rg : Rep q u g w)
    (ret : stop q o x y z r s w k) : False := by
  simp only [stop,Bool.and_eq_true,decide_eq_true_eq] at ret
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨pk,sk⟩,sx⟩,sy⟩,sz⟩,sr⟩,ss⟩,sw⟩,rel⟩ := ret
  have small : ∀ v ∈ V, ∃ t, Tiny q (u*k) v t := by
    intro v mv
    rcases h.cover v mv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (tinyFold (k := k) pq ra sk).imp fun _ l => l.1
    · exact (tinyFold pq rb sx).imp fun _ l => l.1
    · exact (tinyFold pq rc sy).imp fun _ l => l.1
    · exact (tinyFold pq rd sz).imp fun _ l => l.1
    · exact (tinyFold pq re sr).imp fun _ l => l.1
    · exact (tinyFold pq rf ss).imp fun _ l => l.1
    exact (tinyFold pq rg sw).imp fun _ l => l.1
  obtain ⟨t,ht,at'⟩ := tinyFold (k := k) pq ra sk
  have ratio {v i : ℕ} (mv : v ∈ V) (hv : Rep q u v i) (le : 21 * folded q k i ≤ q) :
      a * folded q k i = folded q k o*v := by
    obtain ⟨w,hw,ew⟩ := tinyFold pq hv le
    have eq := h.bad.ratio pq small h.ma ht mv hw
    rw [ew,at',mul_comm (v : ℤ)] at eq
    exact_mod_cast eq
  have ea := Nat.mul_comm a (folded q k o)
  have eb := ratio h.mb rb sx
  have ec := ratio h.mc rc sy
  have ed := ratio h.md rd sz
  have ee := ratio h.me re sr
  have ef := ratio h.mf rf ss
  have eg := ratio h.mg rg sw
  unfold obstruction at rel
  simp only [
    notZero (h.bad.pos _ h.mb) pk eb,
    notZero (h.bad.pos _ h.mc) pk ec,
    notZero (h.bad.pos _ h.md) pk ed,
    notZero (h.bad.pos _ h.me) pk ee,
    notZero (h.bad.pos _ h.mf) pk ef,
    notSame pk h.ab ea eb,
    notSame pk h.ac ea ec,
    notSame pk h.ad ea ed,
    notSame pk h.ae ea ee,
    notSame pk h.af ea ef,
    notSame pk h.bc eb ec,
    notSame pk h.bd eb ed,
    notSame pk h.be eb ee,
    notSame pk h.bf eb ef,
    notSame pk h.cd ec ed,
    notSame pk h.ce ec ee,
    notSame pk h.cf ec ef,
    notSame pk h.de ed ee,
    notSame pk h.df ed ef,
    notSame pk h.ef ee ef,
    noRel h.bad.free pk h.ma h.mb h.mc h.ab h.ac h.bc ea eb ec,
    noRel h.bad.free pk h.ma h.mb h.md h.ab h.ad h.bd ea eb ed,
    noRel h.bad.free pk h.ma h.mb h.me h.ab h.ae h.be ea eb ee,
    noRel h.bad.free pk h.ma h.mb h.mf h.ab h.af h.bf ea eb ef,
    noRel h.bad.free pk h.ma h.mc h.md h.ac h.ad h.cd ea ec ed,
    noRel h.bad.free pk h.ma h.mc h.me h.ac h.ae h.ce ea ec ee,
    noRel h.bad.free pk h.ma h.mc h.mf h.ac h.af h.cf ea ec ef,
    noRel h.bad.free pk h.ma h.md h.me h.ad h.ae h.de ea ed ee,
    noRel h.bad.free pk h.ma h.md h.mf h.ad h.af h.df ea ed ef,
    noRel h.bad.free pk h.ma h.me h.mf h.ae h.af h.ef ea ee ef,
    noRel h.bad.free pk h.mb h.mc h.md h.bc h.bd h.cd eb ec ed,
    noRel h.bad.free pk h.mb h.mc h.me h.bc h.be h.ce eb ec ee,
    noRel h.bad.free pk h.mb h.mc h.mf h.bc h.bf h.cf eb ec ef,
    noRel h.bad.free pk h.mb h.md h.me h.bd h.be h.de eb ed ee,
    noRel h.bad.free pk h.mb h.md h.mf h.bd h.bf h.df eb ed ef,
    noRel h.bad.free pk h.mb h.me h.mf h.be h.bf h.ef eb ee ef,
    noRel h.bad.free pk h.mc h.md h.me h.cd h.ce h.de ec ed ee,
    noRel h.bad.free pk h.mc h.md h.mf h.cd h.cf h.df ec ed ef,
    noRel h.bad.free pk h.mc h.me h.mf h.ce h.cf h.ef ec ee ef,
    noRel h.bad.free pk h.md h.me h.mf h.de h.df h.ef ed ee ef,
    notZero (h.bad.pos _ h.mg) pk eg,
    notSame pk h.ag ea eg,
    notSame pk h.bg eb eg,
    notSame pk h.cg ec eg,
    notSame pk h.dg ed eg,
    notSame pk h.eg ee eg,
    notSame pk h.fg ef eg,
    noRel h.bad.free pk h.ma h.mb h.mg h.ab h.ag h.bg ea eb eg,
    noRel h.bad.free pk h.ma h.mc h.mg h.ac h.ag h.cg ea ec eg,
    noRel h.bad.free pk h.ma h.md h.mg h.ad h.ag h.dg ea ed eg,
    noRel h.bad.free pk h.ma h.me h.mg h.ae h.ag h.eg ea ee eg,
    noRel h.bad.free pk h.ma h.mf h.mg h.af h.ag h.fg ea ef eg,
    noRel h.bad.free pk h.mb h.mc h.mg h.bc h.bg h.cg eb ec eg,
    noRel h.bad.free pk h.mb h.md h.mg h.bd h.bg h.dg eb ed eg,
    noRel h.bad.free pk h.mb h.me h.mg h.be h.bg h.eg eb ee eg,
    noRel h.bad.free pk h.mb h.mf h.mg h.bf h.bg h.fg eb ef eg,
    noRel h.bad.free pk h.mc h.md h.mg h.cd h.cg h.dg ec ed eg,
    noRel h.bad.free pk h.mc h.me h.mg h.ce h.cg h.eg ec ee eg,
    noRel h.bad.free pk h.mc h.mf h.mg h.cf h.cg h.fg ec ef eg,
    noRel h.bad.free pk h.md h.me h.mg h.de h.dg h.eg ed ee eg,
    noRel h.bad.free pk h.md h.mf h.mg h.df h.dg h.fg ed ef eg,
    noRel h.bad.free pk h.me h.mf h.mg h.ef h.eg h.fg ee ef eg,
    Bool.false_or] at rel
  contradiction
lemma Seven.eventImpossible (h : Seven V a b c d e f g) (pq : 0 < q)
    (ra : Rep q u a o)
    (rb : Rep q u b x) (rc : Rep q u c y)
    (rd : Rep q u d z) (re : Rep q u e r) (rf : Rep q u f s) (rg : Rep q u g w)
    (ok : event q o x y z r s w j) : False := by
  simp only [event,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨A,B⟩,C⟩,D⟩,E⟩,F⟩,G⟩ := ok
  apply h.bad.no
  apply RunnerShift.fromTime (by decide) h.bad.pos ((j : ℝ)*u/q)
  intro v mv
  norm_num
  rcases h.cover v mv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact goodTime pq ra A
  · exact goodTime pq rb B
  · exact goodTime pq rc C
  · exact goodTime pq rd D
  · exact goodTime pq re E
  · exact goodTime pq rf F
  exact goodTime pq rg G


theorem tick {f : ℕ → Bool} {n : ℕ} (yes : anyTick f n) : ∃ i, f i := by
  induction n with
  | zero => simp [anyTick] at yes
  | succ n ih =>
    rw [anyTick,Bool.or_eq_true] at yes
    exact yes.elim (fun h => ⟨_,h⟩) ih


lemma nextRow {f : ℕ → Bool} (h : Rep q u a x) (sm : x ≤ q) (ok : both q x f) :
    ∃ i, Rep (2*q) u a i ∧ i ≤ 2*q ∧ f i := by
  rw [both,Bool.and_eq_true,RunnerStripe.Fast.forced] at ok
  rcases h.raise sm with l|r
  · exact ⟨_,l,by omega,ok.1⟩
  exact ⟨_,r,by omega,ok.2⟩


lemma Seven.arrived (h : Seven V a b c d e f g) (pq : 0 < q)
    (ra : Rep q u a o) (rb : Rep q u b x) (rc : Rep q u c y)
    (rd : Rep q u d z) (re : Rep q u e r) (rf : Rep q u f s) (rg : Rep q u g w)
    (ok : anyTick (event q o x y z r s w) (q/2) ||
      anyTick (stop q o x y z r s w) (q/2)) : False := by
  rw [Bool.or_eq_true] at ok
  rcases ok with hit|cut
  · obtain ⟨i,hi⟩ := tick hit
    exact h.eventImpossible pq ra rb rc rd re rf rg hi
  obtain ⟨i,hi⟩ := tick cut
  exact h.stopImpossible pq ra rb rc rd re rf rg hi

set_option maxHeartbeats 1000000 in
theorem Seven.traverse (h : Seven V a b c d e f g) {n : ℕ} (pq : 0 < q)
    (ra : Rep q u a o) (rb : Rep q u b x) (rc : Rep q u c y)
    (rd : Rep q u d z) (re : Rep q u e r) (rf : Rep q u f s) (rg : Rep q u g w)
    (so : o ≤ q) (sx : x ≤ q) (sy : y ≤ q) (sz : z ≤ q) (sr : r ≤ q)
    (ss : s ≤ q) (sw : w ≤ q) (ok : journey n q o x y z r s w) : False := by
  induction n generalizing q o x y z r s w with
  | zero =>
    rw [journey] at ok
    exact h.arrived pq ra rb rc rd re rf rg ok
  | succ n ih =>
    rw [journey,Bool.or_eq_true] at ok
    rcases ok with now|later
    · exact h.arrived pq ra rb rc rd re rf rg now
    obtain ⟨A,a1,a2,h1⟩ := nextRow ra so later
    obtain ⟨B,b1,b2,h2⟩ := nextRow rb sx h1
    obtain ⟨C,c1,c2,h3⟩ := nextRow rc sy h2
    obtain ⟨D,d1,d2,h4⟩ := nextRow rd sz h3
    obtain ⟨E,e1,e2,h5⟩ := nextRow re sr h4
    obtain ⟨F,f1,f2,h6⟩ := nextRow rf ss h5
    obtain ⟨G,g1,g2,h7⟩ := nextRow rg sw h6
    exact ih (by omega) a1 b1 c1 d1 e1 f1 g1 a2 b2 c2 d2 e2 f2 g2 h7

end RunnerSept
end

section
namespace RunnerStripe
open RunnerSept RunnerShift RunnerSieve Finset
open Fast (forceNat forced)
variable {V : Finset ℕ} {a b c d e f g q v x y z r s w p i : ℕ} {u : ℤ}

lemma sumSeven (h : Seven V a b c d e f g) (m : ℕ → ℕ) :
    ∑ v ∈ V, m v = m a + m b + m c + m d + m e + m f + m g := by
  have eq : V = {a,b,c,d,e,f,g} := by
    ext v
    simp only [mem_insert,mem_singleton]
    refine ⟨h.cover v,?_⟩
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact h.ma
    · exact h.mb
    · exact h.mc
    · exact h.md
    · exact h.me
    · exact h.mf
    exact h.mg
  rw [eq]
  simp [h.ab,h.ac,h.ad,h.ae,h.af,h.ag,h.bc,h.bd,h.be,h.bf,h.bg,h.cd,h.ce,h.cf,h.cg,
    h.de,h.df,h.dg,h.ef,h.eg,h.fg,add_assoc]

lemma parity {o : ℕ} (rep : Rep (2*q) u v o)
    (inv : (i : ℤ)*u ≡ 1 [ZMOD ↑(2*q : ℕ)]) : o%2 = v%2 := by
  have iff := rep.dvd inv (dvd_mul_right 2 q)
  omega


lemma row {f : ℕ → Bool} (rep : Rep (7*p) u v x) (sm : x ≤ 7*p)
    (first : (a : ℤ)*u ≡ 1 [ZMOD ↑(7*p : ℕ)])
    (inv : (i : ℤ)*u ≡ 1 [ZMOD ↑(2*(7*p) : ℕ)])
    (cond : ¬2 ∣ v → 7 ∣ v ∨ p ∣ v) (ok : optionRow p (7*p) x f) (odd : p%2=1) :
    ∃ o, Rep (2*(7*p)) u v o ∧ o ≤ 2*(7*p) ∧ f o := by
  rw [optionRow] at ok
  split at ok
  · exact nextRow rep sm ok
  rename_i notAllowed
  have even : 2 ∣ v := by
    by_contra n
    apply notAllowed
    simp only [allow,Bool.or_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
    exact (cond n).imp (rep.dvd first (dvd_mul_right 7 p)).mpr
      (rep.dvd first (dvd_mul_left p 7)).mpr
  rcases rep.raise sm with l|r
  · have pr := parity l inv
    rw [if_pos (beq_iff_eq.mpr (by omega : x%2=0))] at ok
    exact ⟨_,l,by omega,ok⟩
  have pr := parity r inv
  rw [if_neg (by simp; omega : ¬(x%2 == 0) = true),forced] at ok
  exact ⟨_,r,by omega,ok⟩


set_option maxHeartbeats 1500000 in
theorem oddBranch (h : Seven V a b c d e f g) (lp : 5 ≤ p) (op : p%2 = 1)
    (thin : Thin V) (even : 2 ∣ a) (only : ∀ v ∈ V, ¬2 ∣ v → 7 ∣ v ∨ p ∣ v)
    (first : (a : ℤ)*u ≡ 1 [ZMOD ↑(7*p : ℕ)])
    (inv : (i : ℤ)*u ≡ 1 [ZMOD ↑(2*(7*p) : ℕ)])
    (rb : Rep (7*p) u b x) (rc : Rep (7*p) u c y) (rd : Rep (7*p) u d z)
    (re : Rep (7*p) u e r) (rf : Rep (7*p) u f s) (rg : Rep (7*p) u g w)
    (sx : x ≤ 7*p) (sy : y ≤ 7*p) (sz : z ≤ 7*p) (sr : r ≤ 7*p)
    (ss : s ≤ 7*p) (sw : w ≤ 7*p) (ok : extra p x y z r s w) : False := by
  have ra : Rep (7*p) u a 1 := ⟨a,Or.inl rfl,by rw [Nat.cast_one,mul_comm u]; exact first.symm⟩
  rcases ra.raise (by omega) with l|A
  · have := parity l inv
    omega
  unfold extra at ok
  obtain ⟨B,b1,b2,h1⟩ := row rb sx first inv (only b h.mb) ok op
  obtain ⟨C,c1,c2,h2⟩ := row rc sy first inv (only c h.mc) h1 op
  obtain ⟨D,d1,d2,h3⟩ := row rd sz first inv (only d h.md) h2 op
  obtain ⟨E,e1,e2,h4⟩ := row re sr first inv (only e h.me) h3 op
  obtain ⟨F,f1,f2,h5⟩ := row rf ss first inv (only f h.mf) h4 op
  obtain ⟨G,g1,g2,h6⟩ := row rg sw first inv (only g h.mg) h5 op
  rw [Bool.or_eq_true,decide_eq_true_eq] at h6
  rcases h6 with few|yes
  · rw [parity b1 inv,parity c1 inv,parity d1 inv,parity e1 inv,parity f1 inv,parity g1 inv] at few
    have nums : (exceptions V 2).card = ∑ v ∈ V, v%2 := by
      rw [exceptions,Finset.card_filter]
      apply sum_congr rfl
      intro v _
      split <;> omega
    have two := thin.odd
    rw [nums,sumSeven h] at two
    omega
  exact h.traverse (by omega) A b1 c1 d1 e1 f1 g1 (by omega) b2 c2 d2 e2 f2 g2 yes
end RunnerStripe
end

section

namespace RunnerStripe
open RunnerSept RunnerShift RunnerSieve Finset
variable {V : Finset ℕ} {a b c d e f g q v x y z r s w p i : ℕ} {u : ℤ}

/-- Increasing order on all nonmultiples, then increasing order on multiples. -/
def rank (p v : ℕ) := if 7 ∣ v then 3*p + v/7 else v - v/7
lemma bool_ite (b : Bool) (a c : ℕ) : (bif b then a else c) = if b then a else c := by cases b <;> rfl
lemma actual_spec (p x : ℕ) : actual p x = if x ≤ 3*p then x+(x-1)/6 else 7*(x-3*p) := by
  simp only [actual,bool_ite,Nat.ble_eq]
  rfl
def tag (p x : ℕ) := if x ≤ 3*p then 0 else 1

lemma rank_ok (lo : 0 < x) (hi : 2*x ≤ 7*p) (odd : p%2 = 1) :
    0 < rank p x ∧ rank p x ≤ 7*p/2 ∧ actual p (rank p x) = x ∧
    tag p (rank p x) = if 7 ∣ x then 1 else 0 := by
  unfold rank tag
  simp only [actual_spec]
  split_ifs <;> omega

def layout (p t x y z r s w : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ r ∧ r ≤ s ∧ s ≤ w ∧ w ≤ 7*p/2 ∧
  z ≤ 3*p ∧ 3*p < w ∧
  ((t = 1 ∧ s ≤ 3*p) ∨ (t = 2 ∧ r ≤ 3*p ∧ 3*p < s) ∨ (t = 3 ∧ 3*p < r))

lemma fit (h : Seven V a b c d e f g) (thin : Thin V) (lead : Lead p V a u)
    (op : p%2=1) (R : ℕ → ℕ)
    (rep : ∀ v ∈ V, 0 < R v ∧ 2*R v ≤ 7*p ∧ Rep (7*p) u v (R v))
    (bc : rank p (R b) ≤ rank p (R c)) (cd : rank p (R c) ≤ rank p (R d))
    (de : rank p (R d) ≤ rank p (R e)) (ef : rank p (R e) ≤ rank p (R f))
    (fg : rank p (R f) ≤ rank p (R g)) :
    layout p (factors V 7).card (rank p (R b)) (rank p (R c)) (rank p (R d))
      (rank p (R e)) (rank p (R f)) (rank p (R g)) := by
  have ok (v : ℕ) (m : v ∈ V) := rank_ok (rep v m).1 (rep v m).2.1 op
  have eq (v : ℕ) (m : v ∈ V) :
      (if 7 ∣ v then 1 else 0) = tag p (rank p (R v)) := by
    simp only [(ok v m).2.2.2,(rep v m).2.2.dvd lead.inv (dvd_mul_right 7 p)]
  have num : (factors V 7).card = tag p (rank p (R b)) + tag p (rank p (R c)) +
      tag p (rank p (R d)) + tag p (rank p (R e)) + tag p (rank p (R f)) + tag p (rank p (R g)) := by
    rw [factors,card_filter,sumSeven h]
    simp only [if_neg lead.unit7,zero_add,eq b h.mb,eq c h.mc,eq d h.md,eq e h.me,eq f h.mf,eq g h.mg]
  have lo := card_pos.mpr (thin.small 7 (by decide) le_rfl)
  have hi := thin.seventh
  refine ⟨(ok b h.mb).1,bc,cd,de,ef,fg,(ok g h.mg).2.1,?_⟩
  unfold tag at num
  split_ifs at num <;> omega

lemma fuel_max (lp : 5 ≤ p) (up : p ≤ 61) : 2^fuel p * (7*p) ≤ 28000 := by
  unfold fuel
  split <;> norm_num <;> omega
lemma fuel_div (p : ℕ) : 2^fuel p*(7*p) ∣ 2^7*(7*p) := by
  apply Nat.mul_dvd_mul_right
  exact pow_dvd_pow 2 (by unfold fuel; split <;> decide)
end RunnerStripe
end

section
namespace RunnerStripe
open RunnerSept RunnerShift RunnerPlane RunnerSieve Finset
open OMA.R_barely_lonely_runners_sum_triple_R2
variable {V : Finset ℕ} {a b c d e f g q v x y z r s w p i : ℕ} {u : ℤ}

def doneAt (p x y z r s w : ℕ) : Prop :=
  (∃ j, RunnerSept.win (7*p) x y z r s w j) ∨ localTest p x y z r s w
def casesAt (p t : ℕ) : Prop :=
  ∀ x y z r s w, layout p t x y z r s w →
    doneAt p (actual p x) (actual p y) (actual p z) (actual p r) (actual p s) (actual p w)
def tablesOK : Prop := ∀ t ∈ ({1,2,3} : Finset ℕ), ∀ p ∈ pool t, casesAt p t

set_option maxHeartbeats 1300000 in
theorem finite (ok : tablesOK) (V : Finset ℕ) (thin : Thin V) : Labels 7 V := by
  by_contra no
  have bad : RunnerSept.Bad V := ⟨thin.card,thin.pos,thin.free,no⟩
  obtain ⟨p,hp,none⟩ := choose thin
  obtain ⟨prime,lp,up⟩ := (enough _ (count thin)).1 p hp
  have op : p%2=1 := by rcases prime.eq_two_or_odd with h|h <;> omega
  obtain ⟨a,u,A⟩ := lead thin no prime lp none
  choose! R rep using fun v mv => RunnerSieve.first (by omega : 0 < 7*p) (none v mv) A.inv
  obtain ⟨b,c,d,e,f,g,h,bc,cd,de,ef,fg⟩ := sortSix bad A.ma (fun v => rank p (R v))
  have lay := fit h thin A op R rep bc cd de ef fg
  have test := ok _ (count thin) p hp _ _ _ _ _ _ lay
  have eq (v : ℕ) (mv : v ∈ V) := (rank_ok (rep v mv).1 (rep v mv).2.1 op).2.2.1
  rw [eq b h.mb,eq c h.mc,eq d h.md,eq e h.me,eq f h.mf,eq g h.mg] at test
  obtain ⟨_,sb,rb⟩ := rep b h.mb
  obtain ⟨_,sc,rc⟩ := rep c h.mc
  obtain ⟨_,sd,rd⟩ := rep d h.md
  obtain ⟨_,se,re⟩ := rep e h.me
  obtain ⟨_,sf,rf⟩ := rep f h.mf
  obtain ⟨_,sg,rg⟩ := rep g h.mg
  rcases test with ⟨j,hit⟩|check
  · exact h.hit (by omega) A.inv rb rc rd re rf rg hit
  rw [localTest,Bool.and_eq_true] at check
  rcases A.path with inv|⟨ev,only,i,inv⟩
  · have small := inv.of_dvd (show (↑(2^fuel p*(7*p) : ℕ) : ℤ) ∣ ↑(2^7*(7*p) : ℕ) by
      exact_mod_cast fuel_div p)
    exact Fast.descent h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) rb rc rd re rf rg small (fuel_max lp up) check.1
  exact oddBranch h lp op thin ev only A.inv inv rb rc rd re rf rg (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) check.2

theorem child (ok : tablesOK) : H1 := RunnerThird.small (bound (finite ok) _ le_rfl)
end RunnerStripe
end

section
namespace RunnerStripe
open RunnerSept (total pairs triples fill blocks clear fits room idx filled)
open Fast (unpack forceNat forced picked)
open RunnerPair (member allPos)
lemma single_step (p j n : ℕ) : single p j (n+1) = single p j n ||| (if good p j (n+1) then 1 <<< n else 0) := by
  rw [single]
  change single p j n ||| ((good p j (n+1)).toNat <<< n) = _
  cases good p j (n+1) <;> simp
variable {p k n t b c d e f g j x : ℕ}
lemma singleOK (pos : 0 < b) (le : b ≤ n) (bit : (single p j n).testBit (b-1)) :
    good p j b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [single_step,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with l|r
    · by_cases e : b ≤ n
      · exact ih e l
      have big : ∀ k, n ≤ k → (single p j n).testBit k = false := by
        clear ih l e le
        induction n with
        | zero => simp [single]
        | succ n h =>
          intro k kn
          simp only [single_step,Nat.testBit_or,h k (by omega),Bool.false_or]
          split <;> simp [Nat.shiftLeft_eq,show n ≠ k by omega]
      rw [big _ (by omega)] at l
      contradiction
    split at r
    · rename_i ok
      simp [Nat.shiftLeft_eq,Nat.testBit_two_pow] at r
      rwa [show b = n+1 by omega]
    simp at r

lemma tripleOK (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (dn : d ≤ n)
    (bit : (triple p j n).testBit (idx b c d)) :
    good p j b ∧ good p j c ∧ good p j d := by
  have small : b-1 < id c := by simp; omega
  have mid : pairs (c-1) + (b-1) < pairs d := room (by omega) cd small
  simp only [idx,triples,triple,bool_ite] at bit
  have h := RunnerSept.unpack (by omega) dn mid bit
  split at h
  · rename_i ok
    simp only [double,pairs,bool_ite] at h
    have r := RunnerSept.unpack (by omega) cd small h
    split at r
    · exact ⟨singleOK pb bc r,by assumption,ok⟩
    simp at r
  simp at h
lemma checked (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ k)
    (yes : missed p k e f g x) (hit : x.testBit (idx b c d)) :
    testCell p b c d e f g := by
  have small : b-1 < id c := by simp; omega
  have mid : pairs (c-1)+(b-1) < pairs d := room (by omega) cd small
  unfold missed at yes
  obtain ⟨s,ys,hs⟩ := picked (by omega) de mid yes hit
  obtain ⟨r,yr,hr⟩ := picked (by omega) cd small ys hs
  have result := member yr pb bc
  simp only [Bool.or_eq_true] at result
  apply result.resolve_left
  intro zero
  have xx : (r &&& (1 <<< (b-1))).testBit (b-1) := by
    simp [Nat.testBit_and,hr,Nat.shiftLeft_eq]
  rw [Nat.beq_eq] at zero
  change r &&& (1 <<< (b-1)) = 0 at zero
  simp [zero] at xx

lemma union_step (p k e j : ℕ) (js : List ℕ) : unionOf p k e (j::js) =
    (if good p j e then triple p j k else 0) ||| unionOf p k e js := by
  rw [unionOf,bool_ite]
  rfl

lemma unpacked {js : List ℕ} (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (dk : d ≤ k)
    (hit : (unionOf p k e js).testBit (idx b c d)) :
    ∃ j ∈ js, good p j e ∧ good p j b ∧ good p j c ∧ good p j d := by
  induction js with
  | nil => simp [unionOf] at hit
  | cons j js ih =>
    rw [union_step,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · split at h
      · exact ⟨j,List.mem_cons_self,by assumption,tripleOK pb bc cd dk h⟩
      simp at h
    obtain ⟨i,m,v⟩ := ih h
    exact ⟨i,List.mem_cons_of_mem _ m,v⟩

def valid (p b c d e f g : ℕ) :=
  doneAt p (actual p b) (actual p c) (actual p d) (actual p e) (actual p f) (actual p g)

lemma missOK (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (dk : d ≤ k)
    (yes : forceNat (fill (triples k) ^^^ (x &&& fill (triples k))) (missed p k e f g))
    (neg : x.testBit (idx b c d) = false) : valid p b c d e f g := by
  rw [forced] at yes
  right
  have bit : (fill (triples k) ^^^ (x &&& fill (triples k))).testBit (idx b c d) := by
    rw [Nat.testBit_xor,Nat.testBit_and,neg,filled.mpr (fits pb bc cd dk)]
    rfl
  have ok := checked pb bc cd dk yes bit
  simp only [testCell,forced] at ok
  exact ok

theorem slabOK (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) (bd : d ≤ 3*p)
    (yes : slab p f g e) : valid p b c d e f g := by
  have dk := le_min de bd
  cases h : (unionOf p (min e (3*p)) e (selected p f g)).testBit (idx b c d) with
  | false => exact missOK pb bc cd dk yes h
  | true =>
    obtain ⟨j,mj,E,B,C,D⟩ := unpacked pb bc cd dk h
    simp only [selected,List.mem_filter,Bool.and_eq_true] at mj
    obtain ⟨_,⟨⟨A,F⟩,G⟩⟩ := mj
    left
    refine ⟨j,?_⟩
    simp only [RunnerSept.win,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨A,B⟩,C⟩,D⟩,E⟩,F⟩,G⟩

lemma columnAt {fn : ℕ → Bool} (lo : 3*p < f) (hi : f ≤ 3*p+j)
    (yes : allPos j fun i => forceNat (3*p+i) fn) : fn f := by
  have h := member yes (by omega : 0 < f-3*p) (by omega)
  rwa [forced, Nat.add_sub_of_le lo.le] at h

theorem complete (yes : allPos (p/2) (stripe p t)) : casesAt p t := by
  intro b c d e f g lay
  obtain ⟨pb,bc,cd,de,ef,fg,top,bd,lg,shape⟩ := lay
  have s := member yes (by omega : 0 < g-3*p) (by omega)
  rw [stripe,forced,Nat.add_sub_of_le lg.le] at s
  apply slabOK pb bc cd de bd
  rcases shape with ⟨rfl,sf⟩|⟨rfl,se,lf⟩|⟨rfl,le⟩
  · simp only [beq_self_eq_true,if_true] at s
    have m := member s (by omega : 0 < f) sf
    rw [inner,if_neg (by decide)] at m
    exact member m (by omega) (le_min ef (by omega))
  · rw [if_neg (by decide)] at s
    have m := columnAt lf (by omega) s
    rw [inner,if_neg (by decide)] at m
    exact member m (by omega) (le_min ef se)
  rw [if_neg (by decide)] at s
  have m := columnAt (by omega : 3*p < f) (by omega) s
  rw [inner,if_pos (by decide)] at m
  exact columnAt le (by omega) m
end RunnerStripe
end

section
namespace RunnerStripe.Tree
open RunnerPair (allPos)
open RunnerSept (pairs triples fill clear filled fits room idx total)
open Fast (forceNat forced)
variable {p q i j a b c d e f g k m n : ℕ}
lemma growing {i j : ℕ} (h : i ≤ j) : triples i ≤ triples j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    rcases eq_or_lt_of_le h with rfl|lt
    · exact le_rfl
    exact (ih (by omega)).trans (show triples j ≤ triples (j+1) by
      unfold triples; rw [total]; omega)

lemma stackOK (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (lo : a < d) (dm : d ≤ m)
    (hi : d ≤ a+2^n)
    (hit : (stack p j m n a).testBit (idx b c d - triples a)) :
    good p j b ∧ good p j c ∧ good p j d := by
  have small : b-1 < id c := by simp; omega
  have mid : pairs (c-1) + (b-1) < pairs d := room (by omega) cd small
  have base : triples a ≤ idx b c d := by
    unfold idx
    exact (growing (by omega : a ≤ d-1)).trans (Nat.le_add_right _ _)
  induction n generalizing a with
  | zero =>
    have eq : d = a+1 := by simp at hi; omega
    subst d
    rw [stack] at hit
    split at hit
    · rename_i yes
      simp only [idx,Nat.add_sub_cancel,Nat.add_sub_cancel_left] at hit
      simp only [double,pairs,bool_ite] at hit
      have r := RunnerSept.unpack (by omega) cd small hit
      split at r
      · simp only [Bool.and_eq_true] at yes
        exact ⟨singleOK pb bc r,by assumption,yes.2⟩
      simp at r
    simp at hit
  | succ n ih =>
    rw [stack,if_pos (by omega)] at hit
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,filled] at hit
    rw [pow_succ] at hi
    have grow := growing (by omega : a ≤ a+2^n)
    by_cases le : d ≤ a+2^n
    · have bound := fits pb bc cd le
      exact ih lo le (hit.resolve_right (by omega)).1 base
    have large : triples (a+2^n) ≤ idx b c d := by
      unfold idx
      exact (growing (by omega : a+2^n ≤ d-1)).trans (Nat.le_add_right _ _)
    have more := (hit.resolve_left (by omega)).2
    rw [show idx b c d - triples a - (triples (a+2^n)-triples a) =
      idx b c d - triples (a+2^n) by omega] at more
    exact ih (by omega) (by omega) more large

lemma recurGood (core : 3*p < e) (ok : good p i e) (t : ℕ) : good p (i+p*t) e := by
  have eq : (i+p*t)*actual p e = i*actual p e + (7*p)*(t*(e-3*p)) := by
    rw [actual_spec,if_neg (not_le.mpr core)]
    ring
  simp only [good,RunnerSept.clear_spec] at *
  rwa [eq,Nat.add_mul_mod_self_left]

lemma columnOK (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (lim : d ≤ 3*p)
    (cap : p ≤ 61) (hit : (column p i n).testBit (idx b c d)) :
    ∃ t, clear (7*p) (i+p*t) 1 ∧ good p (i+p*t) b ∧ good p (i+p*t) c ∧ good p (i+p*t) d := by
  induction n with
  | zero => simp [column] at hit
  | succ n ih =>
    rw [column,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · split at h
      · have low : 0 < d := by omega
        have high : d ≤ 0+2^8 := by omega
        exact ⟨n,by assumption,stackOK pb bc cd low lim high (by simpa [triples,total] using h)⟩
      simp at h
    exact ih h

end RunnerStripe.Tree
end
section
namespace RunnerStripe.Tree
open RunnerPair (allPos)
open RunnerSept (pairs triples fill clear blocks total idx room fits filled)
open Fast (forceNat forced unpack picked)
variable {p q i j n m k b c d e f g x y : ℕ}

lemma transfer {A B : ℕ → ℕ} (limit : y < triples q)
    (sub : ∀ i, (A i).testBit x → (B i).testBit y)
    (hit : (required p A n k).testBit x) : (required q B n k).testBit y := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa [required,filled] using limit
    | succ k => simp [required] at hit
  | succ n ih =>
    cases k with
    | zero => simpa [required,filled] using limit
    | succ k =>
      simp only [required,Nat.testBit_or,Nat.testBit_and,Bool.and_eq_true,Bool.or_eq_true] at hit ⊢
      exact hit.imp (fun h => ⟨sub _ h.1,ih h.2⟩) (fun t => ih t)

lemma scanned {pred : ℕ → ℕ → ℕ → Bool}
    (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (dm : d ≤ m)
    (yes : scan m pred x) (hit : x.testBit (idx b c d)) : pred b c d := by
  have small : b-1 < id c := by simp; omega
  have mid : pairs (c-1)+(b-1) < pairs d := room (by omega) cd small
  unfold scan at yes
  obtain ⟨s,ys,hs⟩ := picked (by omega) dm mid yes hit
  obtain ⟨r,yr,hr⟩ := picked (by omega) cd small ys hs
  have result := RunnerPair.member yr pb bc
  simp only [Bool.or_eq_true] at result
  apply result.resolve_left
  intro zero
  have xx : (r &&& (1 <<< (b-1))).testBit (b-1) := by
    simp [Nat.testBit_and,hr,Nat.shiftLeft_eq]
  rw [Nat.beq_eq] at zero
  change r &&& (1 <<< (b-1)) = 0 at zero
  simp [zero] at xx
lemma core1OK (pos : 0 < b) (le : b ≤ n) (bit : (core1 p j n).testBit (b-1)) :
    good p j (3*p+b) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [core1,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with l|r
    · by_cases e : b ≤ n
      · exact ih e l
      have big : ∀ k, n ≤ k → (core1 p j n).testBit k = false := by
        clear ih l e le
        induction n with
        | zero => simp [core1]
        | succ n h =>
          intro k kn
          simp only [core1,Nat.testBit_or,h k (by omega),Bool.false_or]
          split <;> simp [Nat.shiftLeft_eq,show n ≠ k by omega]
      rw [big _ (by omega)] at l
      contradiction
    split at r
    · rename_i ok
      simp [Nat.shiftLeft_eq,Nat.testBit_two_pow] at r
      rwa [show b = n+1 by omega]
    simp at r

lemma coreOK (pe : 0 < e) (ef : e ≤ f) (fg : f ≤ g) (lim : g ≤ p/2)
    (hit : (core3 p i).testBit (idx e f g)) :
    good p i (3*p+e) ∧ good p i (3*p+f) ∧ good p i (3*p+g) := by
  have small : e-1 < id f := by simp; omega
  have mid : pairs (f-1) + (e-1) < pairs g := room (by omega) fg small
  unfold idx triples core3 at hit
  have h := RunnerSept.unpack (by omega) lim mid hit
  split at h
  · rename_i ok
    unfold core2 pairs at h
    have r := RunnerSept.unpack (by omega) fg small h
    split at r
    · exact ⟨core1OK pe ef r,by assumption,ok⟩
    simp at r
  simp at h

lemma worksOK (ok : works p i b c d n) :
    ∃ t, clear (7*p) (i+p*t) 1 ∧ good p (i+p*t) b ∧ good p (i+p*t) c ∧ good p (i+p*t) d := by
  induction n with
  | zero => simp [works] at ok
  | succ n ih =>
    simp only [works,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with ⟨⟨⟨a,b⟩,c⟩,d⟩|r
    · exact ⟨n,a,b,c,d⟩
    exact ih r

lemma coreHit (hit : (coverCore p b c d n).testBit x) :
    ∃ i, works p i b c d 7 ∧ (core3 p i).testBit x := by
  induction n with
  | zero => simp [coverCore] at hit
  | succ n ih =>
    rw [coverCore,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · split at h
      · exact ⟨_,by assumption,h⟩
      simp at h
    exact ih h

theorem certified (cap : p ≤ 61) (yes : check3 p k)
    (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (bd : d ≤ 3*p)
    (pe : 0 < e) (ef : e ≤ f) (fg : f ≤ g) (lim : g ≤ p/2) :
    valid p b c d (3*p+e) (3*p+f) (3*p+g) := by
  simp only [check3,Bool.and_eq_true,beq_iff_eq,forced] at yes
  have core : (required (p/2) (core3 p) (p/2) k).testBit (idx e f g) := by
    rw [yes.1,filled]; exact fits pe ef fg lim
  have winAt (i : ℕ) (co : (core3 p i).testBit (idx e f g))
      (aux : ∃ t, clear (7*p) (i+p*t) 1 ∧ good p (i+p*t) b ∧ good p (i+p*t) c ∧ good p (i+p*t) d) :
      valid p b c d (3*p+e) (3*p+f) (3*p+g) := by
    obtain ⟨E,F,G⟩ := coreOK pe ef fg lim co
    obtain ⟨t,A,B,C,D⟩ := aux
    left
    refine ⟨i+p*t,?_⟩
    simp only [RunnerSept.win,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨A,B⟩,C⟩,D⟩,recurGood (by omega) E t⟩,recurGood (by omega) F t⟩,
      recurGood (by omega) G t⟩
  by_contra bad
  have sub (i : ℕ) (co : (core3 p i).testBit (idx e f g)) :
      (fill (triples (3*p)) ^^^ column p i 7).testBit (idx b c d) := by
    have neg : (column p i 7).testBit (idx b c d) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun h => bad (winAt i co (columnOK pb bc cd bd cap h))
    rw [Nat.testBit_xor,neg,filled.mpr (fits pb bc cd bd)]
    rfl
  have remain := scanned pb bc cd bd yes.2 (transfer (fits pb bc cd bd) sub core)
  rw [rest,forced] at remain
  have neg : (coverCore p b c d (p/2)).testBit (idx e f g) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,ok,co⟩ := coreHit h
    exact bad (winAt i co (worksOK ok))
  apply bad
  right
  have a := scanned pe ef fg lim remain (by
    rw [Nat.testBit_xor,neg,filled.mpr (fits pe ef fg lim)]
    rfl)
  simp only [testCell,forced] at a
  exact a

theorem done3 (cap : p ≤ 61) (yes : check3 p k) : casesAt p 3 := by
  intro b c d e f g h
  obtain ⟨pb,bc,cd,de,ef,fg,top,bd,lg,shape⟩ := h
  have le : 3*p < e := by omega
  have z := certified (e := e-3*p) (f := f-3*p) (g := g-3*p) cap yes pb bc cd bd
    (by omega) (by omega) (by omega) (by omega)
  rwa [Nat.add_sub_of_le le.le,Nat.add_sub_of_le (by omega : 3*p ≤ f),Nat.add_sub_of_le lg.le] at z
end RunnerStripe.Tree
end
section
namespace RunnerStripe.Tree
open RunnerPair (allPos)
open RunnerSept (pairs triples fill clear blocks total idx room fits filled)
open Fast (forceNat forced unpack picked)
def range2 (p start len : Nat) :=
  allPos len fun i => forceNat (start+i) (section2 p)
variable {p q i j n m k b c d e f g x y a z w : ℕ}

lemma wordEq (x : ℕ) (h : ℕ → ℕ) : forcedWord x h = h x := by
  unfold forcedWord
  rfl

lemma layerOK (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (lim : d ≤ 3*p)
    (cap : p ≤ 43) (hit : (layer p i e n).testBit (idx b c d)) :
    ∃ t, clear (7*p) (i+p*t) 1 ∧ good p (i+p*t) b ∧ good p (i+p*t) c ∧
      good p (i+p*t) d ∧ good p (i+p*t) e := by
  induction n with
  | zero => simp [layer] at hit
  | succ n ih =>
    rw [layer,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · split at h
      · rename_i yes
        rw [Bool.and_eq_true] at yes
        have low : 0 < d := by omega
        have high : d ≤ 0+2^8 := by omega
        obtain ⟨B,C,D⟩ := stackOK pb bc cd low lim high (by simpa [triples,total] using h :
          (stack p (i+p*n) (3*p) 8 0).testBit (idx b c d - triples 0))
        exact ⟨n,yes.1,B,C,D,yes.2⟩
      simp at h
    exact ih h

lemma filterOK (hit : (filterWord p f a n).testBit k) : good p (a+k) f := by
  induction n with
  | zero => simp [filterWord] at hit
  | succ n ih =>
    rw [filterWord,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · exact ih h
    split at h
    · rename_i good
      simp [Nat.shiftLeft_eq,Nat.testBit_two_pow] at h
      subst k
      assumption
    simp at h

lemma brickOK (hit : (brick p e a n z).testBit x) :
    ∃ k, z.testBit k ∧ (layer p (a+k) e 7).testBit x := by
  induction n generalizing z with
  | zero => simp [brick] at hit
  | succ n ih =>
    rw [brick] at hit
    split at hit
    · simp at hit
    rw [Nat.testBit_or,Bool.or_eq_true,wordEq] at hit
    rcases hit with h|h
    · split at h
      · simp at h
      rename_i hne
      refine ⟨n,?_,h⟩
      by_contra hn
      apply hne
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases e : j = n
      · subst j
        simp [Nat.testBit_and,Bool.eq_false_iff.mpr hn]
      simp [Nat.testBit_and,Nat.shiftLeft_eq,Ne.symm e]
    obtain ⟨k,u,v⟩ := ih h
    rw [Nat.testBit_and,Bool.and_eq_true] at u
    exact ⟨k,u.1,v⟩

lemma sieveOK (bound : x < triples e) (h : (sieve p e f g a w).testBit x = false) :
    ∃ i, good p i f ∧ good p i g ∧ (layer p i e 7).testBit x := by
  rw [sieve,wordEq,missing,Nat.testBit_xor,Nat.testBit_and,filled.mpr bound] at h
  simp at h
  obtain ⟨k,bk,hk⟩ := brickOK h
  rw [Nat.testBit_and,Bool.and_eq_true] at bk
  exact ⟨a+k,filterOK bk.1,filterOK bk.2,hk⟩

lemma pairOK (cap : p ≤ 43) (pb : 0 < b) (bc : b ≤ c) (cd : c ≤ d)
    (de : d ≤ e) (bd : d ≤ 3*p) (lf : 3*p < f) (lg : 3*p < g)
    (yes : pairTest p e f g) : valid p b c d e f g := by
  by_cases hit : ∃ i, good p i f ∧ good p i g ∧ (layer p i e 7).testBit (idx b c d)
  · obtain ⟨i,F,G,hit⟩ := hit
    obtain ⟨t,A,B,C,D,E⟩ := layerOK pb bc cd bd cap hit
    left
    refine ⟨i+p*t,?_⟩
    simp only [RunnerSept.win,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨A,B⟩,C⟩,D⟩,E⟩,recurGood lf F t⟩,recurGood lg G t⟩
  have one (a w : ℕ) : (sieve p e f g a w).testBit (idx b c d) := by
    cases eq : (sieve p e f g a w).testBit (idx b c d) with
    | true => rfl
    | false => exact (hit (sieveOK (fits pb bc cd de) eq)).elim
  rw [pairTest,forced] at yes
  have chk := checked pb bc cd de yes (by simp only [Nat.testBit_and,one,Bool.and_self])
  right
  simp only [testCell,forced] at chk
  exact chk

theorem done2 (cap : p ≤ 43) (yes : allPos (3*p) (section2 p)) : casesAt p 2 := by
  intro b c d e f g lay
  obtain ⟨pb,bc,cd,de,ef,fg,top,bd,lg,shape⟩ := lay
  have se : e ≤ 3*p := by omega
  have lf : 3*p < f := by omega
  have ok := RunnerPair.member yes (show 0 < e by omega) se
  unfold section2 at ok
  have mid := RunnerPair.member ok (show 0 < g-3*p by omega) (by omega)
  rw [forced,Nat.add_sub_of_le lg.le] at mid
  have last := columnAt (j := g-3*p) lf (by omega) mid
  exact pairOK cap pb bc cd de bd lf lg last
end RunnerStripe.Tree
end

section
namespace RunnerStripe
open RunnerPair (allPos)
lemma extend {k : Nat} {f : Nat → Bool} (top : f (k+1)) (rest : allPos k f) :
    allPos (k+1) f := by rw [allPos, Bool.and_eq_true]; exact ⟨top,rest⟩
theorem result13_1 : casesAt 13 1 := complete (extend a1_6 (extend a1_5 (extend a1_4 (extend a1_3 (extend a1_2 (extend a1_1 rfl))))))
theorem result13_2 : casesAt 13 2 := complete (extend a2_6 (extend a2_5 (extend a2_4 (extend a2_3 (extend a2_2 (extend a2_1 rfl))))))
theorem result13_3 : casesAt 13 3 := complete (extend a3_6 (extend a3_5 (extend a3_4 (extend a3_3 (extend a3_2 (extend a3_1 rfl))))))
end RunnerStripe
end

section
namespace RunnerStripe
open RunnerPair (allPos)
lemma concatenate {lo m : ℕ} {f : ℕ → Bool} (small : allPos lo f) (top : batch lo m f) :
    allPos (lo+m) f := by
  induction m with
  | zero => exact small
  | succ m ih =>
    rw [batch,allPos,Bool.and_eq_true,Fast.forced] at top
    exact extend top.1 (ih top.2)
lemma chunk (f : ℕ → Bool) (a : batch 0 11 f) (b : batch 11 1 f)
    (c : batch 12 1 f) (d : batch 13 1 f) (e : batch 14 1 f) : allPos 15 f := by
  have base : allPos 11 f := @concatenate 0 11 f rfl a
  have h12 : allPos 12 f := @concatenate 11 1 f base b
  have h13 : allPos 13 f := @concatenate 12 1 f h12 c
  have h14 : allPos 14 f := @concatenate 13 1 f h13 d
  exact @concatenate 14 1 f h14 e
lemma atFive (j : ℕ) (a : batch 0 11 (inner 5 1 (15+j)))
    (b : batch 11 1 (inner 5 1 (15+j))) (c : batch 12 1 (inner 5 1 (15+j)))
    (d : batch 13 1 (inner 5 1 (15+j))) (e : batch 14 1 (inner 5 1 (15+j))) :
    stripe 5 1 j := by
  rw [stripe,Fast.forced,if_pos (by decide)]
  exact chunk (inner 5 1 (15+j)) a b c d e
theorem p5_1 : stripe 5 1 1 := by
  exact atFive 1 q1_0 q1_11 q1_12 q1_13 q1_14
theorem p5_2 : stripe 5 1 2 := by
  exact atFive 2 q2_0 q2_11 q2_12 q2_13 q2_14
theorem result5 : casesAt 5 1 := complete (extend p5_2 (extend p5_1 rfl))
end RunnerStripe
end

section
namespace RunnerStripe
theorem result11_1 : casesAt 11 1 := complete (extend c1_5 (extend c1_4 (extend c1_3 (extend c1_2 (extend c1_1 rfl)))))
theorem result11_2 : casesAt 11 2 := complete (extend c2_5 (extend c2_4 (extend c2_3 (extend c2_2 (extend c2_1 rfl)))))
theorem result11_3 : casesAt 11 3 := complete (extend c3_5 (extend c3_4 (extend c3_3 (extend c3_2 (extend c3_1 rfl)))))
end RunnerStripe
end

section
namespace RunnerStripe
theorem result7_1 : casesAt 7 1 := complete (extend b1_3 (extend b1_2 (extend b1_1 rfl)))
theorem result7_2 : casesAt 7 2 := complete (extend b2_3 (extend b2_2 (extend b2_1 rfl)))
theorem result7_3 : casesAt 7 3 := complete (extend b3_3 (extend b3_2 (extend b3_1 rfl)))
end RunnerStripe
end

section
namespace RunnerStripe
theorem result17_1 : casesAt 17 1 := complete (extend cell17_1_8 (extend cell17_1_7 (extend cell17_1_6 (extend cell17_1_5 (extend cell17_1_4 (extend cell17_1_3 (extend cell17_1_2 (extend cell17_1_1 rfl))))))))
theorem result17_2 : casesAt 17 2 := complete (extend cell17_2_8 (extend cell17_2_7 (extend cell17_2_6 (extend cell17_2_5 (extend cell17_2_4 (extend cell17_2_3 (extend cell17_2_2 (extend cell17_2_1 rfl))))))))
theorem result17_3 : casesAt 17 3 := complete (extend cell17_3_8 (extend cell17_3_7 (extend cell17_3_6 (extend cell17_3_5 (extend cell17_3_4 (extend cell17_3_3 (extend cell17_3_2 (extend cell17_3_1 rfl))))))))
end RunnerStripe
end

section
namespace RunnerStripe
theorem result19_1 : casesAt 19 1 := complete (extend cell19_1_9 (extend cell19_1_8 (extend cell19_1_7 (extend cell19_1_6 (extend cell19_1_5 (extend cell19_1_4 (extend cell19_1_3 (extend cell19_1_2 (extend cell19_1_1 rfl)))))))))
theorem result19_2 : casesAt 19 2 := complete (extend cell19_2_9 (extend cell19_2_8 (extend cell19_2_7 (extend cell19_2_6 (extend cell19_2_5 (extend cell19_2_4 (extend cell19_2_3 (extend cell19_2_2 (extend cell19_2_1 rfl)))))))))
theorem result19_3 : casesAt 19 3 := complete (extend cell19_3_9 (extend cell19_3_8 (extend cell19_3_7 (extend cell19_3_6 (extend cell19_3_5 (extend cell19_3_4 (extend cell19_3_3 (extend cell19_3_2 (extend cell19_3_1 rfl)))))))))
end RunnerStripe
end

section
namespace RunnerStripe
theorem result23_1 : casesAt 23 1 := complete (extend cell23_1_11 (extend cell23_1_10 (extend cell23_1_9 (extend cell23_1_8 (extend cell23_1_7 (extend cell23_1_6 (extend cell23_1_5 (extend cell23_1_4 (extend cell23_1_3 (extend cell23_1_2 (extend cell23_1_1 rfl)))))))))))
theorem result23_2 : casesAt 23 2 := complete (extend cell23_2_11 (extend cell23_2_10 (extend cell23_2_9 (extend cell23_2_8 (extend cell23_2_7 (extend cell23_2_6 (extend cell23_2_5 (extend cell23_2_4 (extend cell23_2_3 (extend cell23_2_2 (extend cell23_2_1 rfl)))))))))))
theorem result23_3 : casesAt 23 3 := complete (extend cell23_3_11 (extend cell23_3_10 (extend cell23_3_9 (extend cell23_3_8 (extend cell23_3_7 (extend cell23_3_6 (extend cell23_3_5 (extend cell23_3_4 (extend cell23_3_3 (extend cell23_3_2 (extend cell23_3_1 rfl)))))))))))
end RunnerStripe
end

section
namespace RunnerStripe.Tree
theorem result29_3 : casesAt 29 3 := done3 (by decide) high29
end RunnerStripe.Tree
end

section
namespace RunnerStripe.Tree
theorem result31_3 : casesAt 31 3 := done3 (by decide) high31
end RunnerStripe.Tree
end

section
namespace RunnerStripe.Tree
theorem result37_3 : casesAt 37 3 := done3 (by decide) high37
end RunnerStripe.Tree
end

section
namespace RunnerStripe.Tree
theorem result41_3 : casesAt 41 3 := done3 (by decide) high41
end RunnerStripe.Tree
end

section
namespace RunnerStripe.Tree
theorem result43_3 : casesAt 43 3 := done3 (by decide) high43
end RunnerStripe.Tree
end

section
namespace RunnerStripe.Tree
theorem result47_3 : casesAt 47 3 := done3 (by decide) high47
end RunnerStripe.Tree
end

section
namespace RunnerStripe.Tree
theorem result53_3 : casesAt 53 3 := done3 (by decide) high53
end RunnerStripe.Tree
end

section
namespace RunnerStripe.Tree
theorem result59_3 : casesAt 59 3 := done3 (by decide) high59
end RunnerStripe.Tree
end

section
namespace RunnerStripe.Tree
theorem result61_3 : casesAt 61 3 := done3 (by decide) high61
end RunnerStripe.Tree
end

section
namespace RunnerStripe.Tree
open RunnerPair (allPos)
theorem result29_2 : casesAt 29 2 := by
  have y38 : allPos 38 (section2 29) := @concatenate 0 38 (section2 29) rfl b29_38
  have y55 : allPos 55 (section2 29) := @concatenate 38 17 (section2 29) y38 b29_55
  have y67 : allPos 67 (section2 29) := @concatenate 55 12 (section2 29) y55 b29_67
  have y77 : allPos 77 (section2 29) := @concatenate 67 10 (section2 29) y67 b29_77
  have y83 : allPos 83 (section2 29) := @concatenate 77 6 (section2 29) y77 b29_83
  have y87 : allPos 87 (section2 29) := @concatenate 83 4 (section2 29) y83 b29_87
  exact done2 (by decide) y87
end RunnerStripe.Tree

end

section
namespace RunnerStripe.Tree
open RunnerPair (allPos)
theorem result31_2 : casesAt 31 2 := by
  have y40 : allPos 40 (section2 31) := @concatenate 0 40 (section2 31) rfl b31_40
  have y58 : allPos 58 (section2 31) := @concatenate 40 18 (section2 31) y40 b31_58
  have y70 : allPos 70 (section2 31) := @concatenate 58 12 (section2 31) y58 b31_70
  have y79 : allPos 79 (section2 31) := @concatenate 70 9 (section2 31) y70 b31_79
  have y86 : allPos 86 (section2 31) := @concatenate 79 7 (section2 31) y79 b31_86
  have y93 : allPos 93 (section2 31) := @concatenate 86 7 (section2 31) y86 b31_93
  exact done2 (by decide) y93
end RunnerStripe.Tree

end

section
namespace RunnerStripe.Tree
open RunnerPair (allPos)
theorem result37_2 : casesAt 37 2 := by
  have y43 : allPos 43 (section2 37) := @concatenate 0 43 (section2 37) rfl b37_43
  have y63 : allPos 63 (section2 37) := @concatenate 43 20 (section2 37) y43 b37_63
  have y76 : allPos 76 (section2 37) := @concatenate 63 13 (section2 37) y63 b37_76
  have y86 : allPos 86 (section2 37) := @concatenate 76 10 (section2 37) y76 b37_86
  have y94 : allPos 94 (section2 37) := @concatenate 86 8 (section2 37) y86 b37_94
  have y101 : allPos 101 (section2 37) := @concatenate 94 7 (section2 37) y94 b37_101
  have y106 : allPos 106 (section2 37) := @concatenate 101 5 (section2 37) y101 b37_106
  have y111 : allPos 111 (section2 37) := @concatenate 106 5 (section2 37) y106 b37_111
  exact done2 (by decide) y111
end RunnerStripe.Tree

end

section
namespace RunnerStripe.Tree
open RunnerPair (allPos)
theorem result41_2 : casesAt 41 2 := by
  have y48 : allPos 48 (section2 41) := @concatenate 0 48 (section2 41) rfl b41_48
  have y65 : allPos 65 (section2 41) := @concatenate 48 17 (section2 41) y48 b41_65
  have y78 : allPos 78 (section2 41) := @concatenate 65 13 (section2 41) y65 b41_78
  have y88 : allPos 88 (section2 41) := @concatenate 78 10 (section2 41) y78 b41_88
  have y96 : allPos 96 (section2 41) := @concatenate 88 8 (section2 41) y88 b41_96
  have y103 : allPos 103 (section2 41) := @concatenate 96 7 (section2 41) y96 b41_103
  have y109 : allPos 109 (section2 41) := @concatenate 103 6 (section2 41) y103 b41_109
  have y114 : allPos 114 (section2 41) := @concatenate 109 5 (section2 41) y109 b41_114
  have y119 : allPos 119 (section2 41) := @concatenate 114 5 (section2 41) y114 b41_119
  have y123 : allPos 123 (section2 41) := @concatenate 119 4 (section2 41) y119 b41_123
  exact done2 (by decide) y123
end RunnerStripe.Tree

end

section
namespace RunnerStripe.Tree
open RunnerPair (allPos)
theorem result43_2 : casesAt 43 2 := by
  have y45 : allPos 45 (section2 43) := @concatenate 0 45 (section2 43) rfl b43_45
  have y64 : allPos 64 (section2 43) := @concatenate 45 19 (section2 43) y45 b43_64
  have y78 : allPos 78 (section2 43) := @concatenate 64 14 (section2 43) y64 b43_78
  have y88 : allPos 88 (section2 43) := @concatenate 78 10 (section2 43) y78 b43_88
  have y96 : allPos 96 (section2 43) := @concatenate 88 8 (section2 43) y88 b43_96
  have y103 : allPos 103 (section2 43) := @concatenate 96 7 (section2 43) y96 b43_103
  have y109 : allPos 109 (section2 43) := @concatenate 103 6 (section2 43) y103 b43_109
  have y115 : allPos 115 (section2 43) := @concatenate 109 6 (section2 43) y109 b43_115
  have y120 : allPos 120 (section2 43) := @concatenate 115 5 (section2 43) y115 b43_120
  have y125 : allPos 125 (section2 43) := @concatenate 120 5 (section2 43) y120 b43_125
  have y129 : allPos 129 (section2 43) := @concatenate 125 4 (section2 43) y125 b43_129
  exact done2 (by decide) y129
end RunnerStripe.Tree

end

section
namespace RunnerStripe
open OMA.R_barely_lonely_runners_sum_triple_R2
theorem join28 (r29 : casesAt 29 2)
    (r31 : casesAt 31 2)
    (r37 : casesAt 37 2)
    (r41 : casesAt 41 2)
    (r43 : casesAt 43 2) : H1 := by
  apply child
  intro t ht p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · simp only [pool,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact result5
    · exact result7_1
    · exact result11_1
    · exact result13_1
    · exact result17_1
    · exact result19_1
    · exact result23_1
  · simp only [pool,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact result7_2
    · exact result11_2
    · exact result13_2
    · exact result17_2
    · exact result19_2
    · exact result23_2
    · exact r29
    · exact r31
    · exact r37
    · exact r41
    · exact r43
  · simp only [pool,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact result7_3
    · exact result11_3
    · exact result13_3
    · exact result17_3
    · exact result19_3
    · exact result23_3
    · exact Tree.result29_3
    · exact Tree.result31_3
    · exact Tree.result37_3
    · exact Tree.result41_3
    · exact Tree.result43_3
    · exact Tree.result47_3
    · exact Tree.result53_3
    · exact Tree.result59_3
    · exact Tree.result61_3
end RunnerStripe

end

theorem OMA.solution : OMA.R_barely_lonely_runners_sum_triple_R2.H1 := by
  exact RunnerStripe.join28 RunnerStripe.Tree.result29_2 RunnerStripe.Tree.result31_2
    RunnerStripe.Tree.result37_2 RunnerStripe.Tree.result41_2 RunnerStripe.Tree.result43_2
