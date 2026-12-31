import OMAReductions.R_OeisA2_density_one_R3_H2_R1_H1_R1

/-!
Each digit of the positive-index word is expanded 21 times, with one
phase bit per expansion. The lowest bit controls the initial sign.
Charge 151 times the current sign minus 1, then switch sign on a 2.
A potential on the 2^22 states bounds the charge on every path from
either sign. A final incomplete expansion costs only a constant.

For the finite proof, a row is a natural number with one bit per state.
The value attached to a state is read vertically across a list of rows.
Thus operations on natural numbers implement many independent Boolean
operations. The following lemmas prove that interpretation in Lean.

The numeric witnesses are generated with Mathlib's eval% term facility.
Every transition, routing mask and final inequality used in the proof
is certified separately by kernel reduction. The search for a potential
does not enter the correctness argument.
-/

namespace SignBound

def tr : Nat → Nat → Nat → Nat × Int
  | 0, b, s => ((s+b)%2, if s = 0 then 150 else -152)
  | d+1, b, s =>
    let n := 2^(d+1)
    let h := s / n
    let x := tr d h (s % n)
    let y := tr d h x.1
    if b = 0 then ((1-h)*n + x.1, x.2)
    else ((1-h)*n + y.1, x.2 + y.2)

def Feasible (d : Nat) : Prop :=
  ∃ (p : Nat → Int) (C : Nat), (∀ s < 2^(d+1), 0 ≤ p s ∧ p s ≤ (C:Int)) ∧
    ∀ b < 2, ∀ s < 2^(d+1), let z := tr d b s; z.2 + p z.1 ≤ p s

end SignBound

namespace SignBound

abbrev Rows := List Nat

def active (n : Nat) : Nat := (1 <<< n) - 1
def choose (m u v : Nat) := v ^^^ ((u ^^^ v) &&& m)
def move (m a i : Nat) : Nat :=
  if m.testBit i then i+a else if (m <<< a).testBit i then i-a else i

def route : Rows → Nat → Nat → Nat
  | [], _, i => i
  | m::ms, a, i => route ms (2*a) (move m a i)

def pull : Rows → Nat → Nat → Nat
  | [], _, x => x
  | m::ms, a, x =>
    let v := pull ms (2*a) x
    choose m (v >>> a) (choose (m <<< a) (v <<< a) v)

def value : Rows → Nat → Nat
  | [], _ => 0
  | x::xs, i => (x.testBit i).toNat + 2 * value xs i

def bits (m : Rows) (u : Rows) : Rows := u.map (pull m 1)

theorem readActive (n i : Nat) : (active n).testBit i = decide (i < n) := by
  simp only [active, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem readChoose (m u v i : Nat) :
    (choose m u v).testBit i = (if m.testBit i then u else v).testBit i := by
  rw [choose, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
  cases h : m.testBit i <;> simp only [Bool.false_eq_true, if_false, if_true]
    <;> cases u.testBit i <;> cases v.testBit i <;> rfl

theorem readPull (m : Rows) (a x i : Nat) :
    (pull m a x).testBit i = x.testBit (route m a i) := by
  induction m generalizing a i with
  | nil => rfl
  | cons c m ih =>
    rw [pull, route, move, readChoose]
    by_cases h : c.testBit i = true
    · simp only [h, if_true, Nat.testBit_shiftRight, ih]
      try rw [Nat.add_comm i a]
    · rw [if_neg h, if_neg h, readChoose]
      by_cases k : (c <<< a).testBit i = true
      · rw [if_pos k, if_pos k, Nat.testBit_shiftLeft, ih]
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at k
        rw [k.1, Bool.true_and]
      · rw [if_neg k, if_neg k, ih]

theorem readBits (m u : Rows) (i : Nat) :
    value (bits m u) i = value u (route m 1 i) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    change value (pull m 1 x :: bits m u) i = _
    rw [value, value, readPull, ih]

def tile (n : Nat) : Rows → Rows → Rows
  | x::xs, y::ys => ((x &&& active n) ||| (y <<< n)) :: tile n xs ys
  | _, _ => []

theorem readTile (n : Nat) (u v : Rows) (e : u.length = v.length) (i : Nat) :
    value (tile n u v) i = if i < n then value u i else value v (i-n) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [tile, value]
  | cons x u ih =>
    cases v with
    | nil => simp at e
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      rw [tile, value, Nat.testBit_or, Nat.testBit_and, readActive, Nat.testBit_shiftLeft, ih v e]
      by_cases h : i < n
      · simp [h, Nat.not_le.mpr h, value]
      · simp [h, Nat.le_of_not_gt h, value]

theorem lenTile (n : Nat) (u v : Rows) (e : u.length = v.length) :
    (tile n u v).length = u.length := by
  induction u generalizing v with
  | nil => rfl
  | cons x u ih =>
    cases v with
    | nil => simp at e
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      simp only [tile, List.length_cons, ih v e]

theorem readLast (u : Rows) (x i : Nat) :
    value (u ++ [x]) i = value u i + 2^u.length * (x.testBit i).toNat := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    rw [List.cons_append, value, ih, value, List.length_cons, Nat.pow_succ', Nat.mul_assoc]
    omega

def basis : Nat → Rows
  | 0 => []
  | k+1 => let u := basis k; tile (2^k) u u ++ [active (2^k) <<< (2^k)]

theorem lenBasis (k : Nat) : (basis k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [basis, List.length_append, lenTile _ _ _ rfl, ih]; rfl

theorem readBasis (k i : Nat) (h : i < 2^k) : value (basis k) i = i := by
  induction k generalizing i with
  | zero => simp [value, basis]; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [basis, readLast, readTile _ _ _ rfl, lenTile _ _ _ rfl, lenBasis, Nat.testBit_shiftLeft, readActive]
    by_cases e : i < 2^k
    · simp [e, Nat.not_le.mpr e, ih i e]
    · have h' : i - 2^k < 2^k := by omega
      simp [e, Nat.le_of_not_gt e, h', ih _ h']
      <;> omega


def plus : Rows → Rows → Nat → Rows
  | [], _, c => [c]
  | _, [], c => [c]
  | x::xs, y::ys, c =>
    (x ^^^ y ^^^ c) :: plus xs ys ((x &&& y) ||| ((x ^^^ y) &&& c))

theorem readPlus (u v : Rows) (e : u.length = v.length) (c i : Nat) :
    value (plus u v c) i = value u i + value v i + (c.testBit i).toNat := by
  induction u generalizing v c with
  | nil => cases v <;> simp_all [plus, value]
  | cons x u ih =>
    cases v with
    | nil => simp at e
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      rw [plus, value, ih v e, value, value]
      simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
      cases x.testBit i <;> cases y.testBit i <;> cases c.testBit i <;> simp <;> omega

theorem readSum (u v : Rows) (e : u.length = v.length) (i : Nat) :
    value (plus u v 0) i = value u i + value v i := by
  simp [readPlus u v e]

theorem lenSum (u v : Rows) (e : u.length = v.length) (c : Nat) :
    (plus u v c).length = u.length + 1 := by
  induction u generalizing v c with
  | nil => rfl
  | cons x u ih =>
    cases v with
    | nil => simp at e
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      simp only [plus, List.length_cons, ih v e]

def constRows (n v : Nat) : Nat → Rows
  | 0 => []
  | k+1 => constRows n v k ++ [if v.testBit k then active n else 0]

theorem lenConst (n v k : Nat) : (constRows n v k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [constRows, ih]

theorem zeros (n k i : Nat) : value (constRows n 0 k) i = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [constRows, readLast, ih]; simp

def bias (k n : Nat) := constRows n 0 k ++ [active n]

theorem readBias (k n i : Nat) (h : i < n) :
    value (bias k n) i = 2^k := by
  rw [bias, readLast, zeros, lenConst, readActive]; simp [h]

theorem lenBias (k n : Nat) : (bias k n).length = k+1 := by simp [bias, lenConst]

def leRows : Rows → Rows → Nat → Nat
 | x::xs,y::ys,j => leRows xs ys (choose (x ^^^ y) y j)
 | _,_,j => j

theorem readLe (u v : Rows) (e : u.length = v.length) (c i : Nat) :
    (leRows u v c).testBit i = true ↔ value u i < value v i ∨
      value u i = value v i ∧ c.testBit i = true := by
  induction u generalizing v c with
  | nil => cases v <;> simp_all [leRows, value]
  | cons x u ih =>
    cases v with
    | nil => simp at e
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      rw [leRows, ih v e, readChoose, Nat.testBit_xor, value, value]
      cases hx : x.testBit i <;> cases hy : y.testBit i <;> cases hc : c.testBit i <;>
        simp [hy,hc] <;> omega

theorem valueBound (u : Rows) (i : Nat) : value u i < 2^u.length := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    rw [value, List.length_cons, Nat.pow_succ]
    cases a.testBit i <;> simp <;> omega

abbrev Cell := Rows × Rows

def start (b : Nat) : Cell :=
  ([if b = 0 then 2 else 1], tile 1 (constRows 1 406 9) (constRows 1 104 9))

def flags (d : Nat) (x : Cell) :=
  x.1.zipWith (fun a b => a &&& (b ^^^ active (2^(d+1)))) (basis (d+1))

def once (d : Nat) (u : Cell) : Cell :=
  (u.1, plus u.2 (bias (d+8) (2^(d+1))) 0)

def twice (d : Nat) (u : Cell) : Cell :=
  let m := flags d u
  (bits m u.1, plus u.2 (bits m u.2) 0)

def combine (d : Nat) (u v : Cell) : Cell :=
  let n := 2^(d+1)
  (tile n u.1 v.1 ++ [active n], tile n u.2 v.2)

def accurate (d : Nat) (u : Cell) : Prop :=
  pull (flags d u) 1 (active (2^(d+1))) = active (2^(d+1)) ∧
  bits (flags d u) (basis (d+1)) = u.1

def validCell (d b : Nat) (u : Cell) : Prop :=
  u.1.length = d+1 ∧ u.2.length = d+9 ∧
  ∀ s < 2^(d+1), (tr d b s).1 = value u.1 s ∧
    (tr d b s).2 + (2:Int)^(d+8) = (value u.2 s : Int)


theorem startValid (b : Nat) (hb : b < 2) : validCell 0 b (start b) := by
  refine ⟨rfl, rfl, ?_⟩
  intro s hs
  have ha : s = 0 ∨ s = 1 := by omega
  have hc : b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

theorem readRoute {d b : Nat} {u : Cell}
    (hu : validCell d b u) (ha : accurate d u) {i : Nat} (hi : i < 2^(d+1)) :
    route (flags d u) 1 i = (tr d b i).1 ∧ (tr d b i).1 < 2^(d+1) := by
  have hr := congrArg (fun z : Nat => z.testBit i) ha.1
  rw [readPull, readActive, readActive, decide_eq_true hi, decide_eq_true_eq] at hr
  have he := readBits (flags d u) (basis (d+1)) i
  rw [ha.2, readBasis _ _ hr, ← (hu.2.2 i hi).1] at he
  exact ⟨he.symm, he.symm ▸ hr⟩

def goodPiece (d h b : Nat) (x : Cell) : Prop :=
  x.1.length = d+1 ∧ x.2.length = d+10 ∧
  ∀ s < 2^(d+1),
    let f := tr d h s
    let g := tr d h f.1
    (if b = 0 then f.1 else g.1) = value x.1 s ∧
    (if b = 0 then f.2 else f.2+g.2) + (2:Int)^(d+9) = (value x.2 s : Int)

theorem onePiece {d h : Nat} {u : Cell} (hu : validCell d h u) :
    goodPiece d h 0 (once d u) := by
  have he : u.2.length = (bias (d+8) (2^(d+1))).length :=
    hu.2.1.trans (lenBias _ _).symm
  refine ⟨hu.1, ?_, ?_⟩
  · simp only [once, lenSum _ _ he, hu.2.1]
  · intro s hs
    have hh := hu.2.2 s hs
    refine ⟨hh.1, ?_⟩
    simp only [once, if_true, readSum _ _ he, readBias _ _ _ hs, Int.natCast_add,
      Int.natCast_pow, show ((2:Nat):Int) = 2 from rfl]
    rw [show d+9 = (d+8)+1 by omega, Int.pow_succ]
    omega

theorem twoPiece {d h : Nat} {u : Cell} (hu : validCell d h u) (ha : accurate d u) :
    goodPiece d h 1 (twice d u) := by
  have he : u.2.length = (bits (flags d u) u.2).length := by simp [bits]
  refine ⟨?_, ?_, ?_⟩
  · simp [twice, bits, hu.1]
  · simp only [twice, lenSum _ _ he, hu.2.1]
  · intro s hs
    obtain ⟨hr, ht⟩ := readRoute hu ha hs
    have h1 := hu.2.2 s hs
    have h2 := hu.2.2 _ ht
    simp only [twice, readSum _ _ he, readBits, hr, Nat.one_ne_zero, if_false, Int.natCast_add]
    refine ⟨h2.1, ?_⟩
    rw [show d+9 = (d+8)+1 by omega, Int.pow_succ]
    omega


theorem joinPiece {d b : Nat} {u v : Cell} (hu : goodPiece d 0 b u)
    (hv : goodPiece d 1 b v) :
    validCell (d+1) b (combine d u v) := by
  have ea := hu.1.trans hv.1.symm
  have eb := hu.2.1.trans hv.2.1.symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [combine, List.length_append, lenTile _ _ _ ea, hu.1]; rfl
  · simp only [combine, lenTile _ _ _ eb, hu.2.1]
  · intro s hs
    rw [Nat.pow_succ] at hs
    simp only [tr, combine, readLast, readTile _ _ _ ea, readTile _ _ _ eb,
      lenTile _ _ _ ea, hu.1, readActive]
    by_cases h : s < 2^(d+1)
    · have hp := hu.2.2 s h
      simp only [if_pos h, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.sub_zero,
        decide_eq_true h, Bool.toNat_true, Nat.mul_one, Nat.one_mul]
      split <;> simp_all only [if_true, if_false, Nat.add_comm, and_self]
    · have hlt : s - 2^(d+1) < 2^(d+1) := by omega
      have hd : s / 2^(d+1) = 1 := (Nat.div_eq_of_lt_le (by simpa using Nat.le_of_not_gt h) (by omega))
      have hm : s % 2^(d+1) = s-2^(d+1) := by
        rw [Nat.mod_eq_sub_mul_div, hd, Nat.mul_one]
      have hp := hv.2.2 _ hlt
      simp only [if_neg h, hd, hm, decide_eq_false h, Bool.toNat_false, Nat.sub_self,
        Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
      split <;> simp_all only [if_true, if_false, and_self]


def ask (d : Nat) (u : Cell) (v : Rows) : Rows :=
  plus u.2 (bits (flags d u) v) 0

def allow (d : Nat) (p : Rows) :=
  plus p (bias (d+8) (2^(d+1))) 0

def verify (d : Nat) (u : Cell) (v : Rows) : Prop :=
  leRows (ask d u v) (allow d v) (active (2^(d+1))) = active (2^(d+1))

theorem safe {d b : Nat} {u : Cell} {p : Rows} (hu : validCell d b u)
    (ha : accurate d u) (hp : p.length = d+9) (he : verify d u p)
    (i : Nat) (hi : i < 2^(d+1)) :
    (tr d b i).2 + (value p (tr d b i).1 : Int) ≤ (value p i : Int) := by
  have e1 : u.2.length = (bits (flags d u) p).length := by simp [hu.2.1, bits, hp]
  have e2 : p.length = (bias (d+8) (2^(d+1))).length :=
    hp.trans (lenBias _ _).symm
  have e3 : (ask d u p).length = (allow d p).length := by
    rw [ask, allow, lenSum _ _ e1, lenSum _ _ e2, hu.2.1, hp]
  have ht := (hu.2.2 i hi).2
  obtain ⟨hr, _⟩ := readRoute hu ha hi
  have hh : (leRows (ask d u p) (allow d p) (active (2^(d+1)))).testBit i = true := by
    rw [show leRows _ _ _ = _ from he, readActive, decide_eq_true hi]
  have hq := (readLe _ _ e3 _ _).mp hh
  have cmp : (value (ask d u p) i : Int) ≤ (value (allow d p) i : Int) := by omega
  rw [ask, allow, readSum _ _ e1, readSum _ _ e2, readBits, hr,
      readBias _ _ _ hi, Int.natCast_add, Int.natCast_add, Int.natCast_pow] at cmp
  change (value u.2 i : Int) + value p (tr d b i).1 ≤ (value p i : Int) + (2:Int)^(d+8) at cmp
  omega

theorem certificate {d : Nat} {u v : Cell} {p : Rows}
    (hu : validCell d 0 u) (hv : validCell d 1 v)
    (ha : accurate d u) (hb : accurate d v) (hp : p.length = d+9)
    (eu : verify d u p) (ev : verify d v p) : Feasible d := by
  refine ⟨fun i => (value p i : Int), 2^p.length, fun i _ => ?_, fun b h i hi => ?_⟩
  · exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt (valueBound p i))⟩
  · rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · exact safe hu ha hp eu i hi
    · exact safe hv hb hp ev i hi


/- This is a witness search using only natural number arithmetic. The
   values it produces are checked independently by the equalities below. -/
def clip (d : Nat) (u : Rows) : Rows :=
  let c := u[d+8]?.getD 0
  ((u.take (d+8)).map (fun x => x &&& c)) ++ [0]

def update (d : Nat) (u v : Cell) (p : Rows) : Rows :=
  let a := clip d (ask d u p)
  let b := clip d (ask d v p)
  let m := leRows a b 0
  a.zipWith (fun x y => choose m y x) b

def search (d : Nat) (u v : Cell) : Nat → Rows → Rows
  | 0, p => p
  | k+1, p =>
    let q := update d u v p
    if p == q then p else search d u v k q


/- Splitting wide vectors into groups of four rows limits the amount of
   intermediate data needed to check any one of the larger equalities. -/
theorem joinRows {x y : Rows} (k : Nat)
    (e : x.take k = y.take k) (f : x.drop k = y.drop k) : x = y := by
  calc
    x = x.take k ++ x.drop k := (List.take_append_drop k x).symm
    _ = y.take k ++ y.drop k := by rw [e, f]
    _ = y := List.take_append_drop k y

theorem makeDouble {d : Nat} {u w : Cell} {a b : Rows}
    (e : a = bits (flags d u) u.1) (f : b = bits (flags d u) u.2)
    (g : w = (a, plus u.2 b 0)) : w = twice d u := by
  rw [g, e, f]; rfl

theorem makeCheck {d : Nat} {p a : Rows} {u : Cell}
    (e : a = bits (flags d u) p)
    (g : leRows (plus u.2 a 0) (allow d p) (active (2^(d+1))) = active (2^(d+1))) :
    verify d u p := by
  rw [e] at g
  exact g

def u0 : Cell := start 0
def v0 : Cell := start 1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u0t : Cell := eval% twice 0 u0
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u0tok : u0t = twice 0 u0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u0ok : accurate 0 u0 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v0t : Cell := eval% twice 0 v0
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v0tok : v0t = twice 0 v0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v0ok : accurate 0 v0 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u1 : Cell := eval% combine 0 (once 0 u0) (once 0 v0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u1ck : u1 = combine 0 (once 0 u0) (once 0 v0) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v1 : Cell := eval% combine 0 u0t v0t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v1ck : v1 = combine 0 u0t v0t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u1t : Cell := eval% twice 1 u1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u1tok : u1t = twice 1 u1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u1ok : accurate 1 u1 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v1t : Cell := eval% twice 1 v1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v1tok : v1t = twice 1 v1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v1ok : accurate 1 v1 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u2 : Cell := eval% combine 1 (once 1 u1) (once 1 v1)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u2ck : u2 = combine 1 (once 1 u1) (once 1 v1) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v2 : Cell := eval% combine 1 u1t v1t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v2ck : v2 = combine 1 u1t v1t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u2t : Cell := eval% twice 2 u2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u2tok : u2t = twice 2 u2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u2ok : accurate 2 u2 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v2t : Cell := eval% twice 2 v2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v2tok : v2t = twice 2 v2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v2ok : accurate 2 v2 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u3 : Cell := eval% combine 2 (once 2 u2) (once 2 v2)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u3ck : u3 = combine 2 (once 2 u2) (once 2 v2) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v3 : Cell := eval% combine 2 u2t v2t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v3ck : v3 = combine 2 u2t v2t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u3t : Cell := eval% twice 3 u3
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u3tok : u3t = twice 3 u3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u3ok : accurate 3 u3 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v3t : Cell := eval% twice 3 v3
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v3tok : v3t = twice 3 v3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v3ok : accurate 3 v3 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u4 : Cell := eval% combine 3 (once 3 u3) (once 3 v3)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u4ck : u4 = combine 3 (once 3 u3) (once 3 v3) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v4 : Cell := eval% combine 3 u3t v3t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v4ck : v4 = combine 3 u3t v3t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u4t : Cell := eval% twice 4 u4
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u4tok : u4t = twice 4 u4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u4ok : accurate 4 u4 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v4t : Cell := eval% twice 4 v4
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v4tok : v4t = twice 4 v4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v4ok : accurate 4 v4 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u5 : Cell := eval% combine 4 (once 4 u4) (once 4 v4)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u5ck : u5 = combine 4 (once 4 u4) (once 4 v4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v5 : Cell := eval% combine 4 u4t v4t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v5ck : v5 = combine 4 u4t v4t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u5t : Cell := eval% twice 5 u5
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u5tok : u5t = twice 5 u5 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u5ok : accurate 5 u5 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v5t : Cell := eval% twice 5 v5
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v5tok : v5t = twice 5 v5 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v5ok : accurate 5 v5 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u6 : Cell := eval% combine 5 (once 5 u5) (once 5 v5)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u6ck : u6 = combine 5 (once 5 u5) (once 5 v5) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v6 : Cell := eval% combine 5 u5t v5t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v6ck : v6 = combine 5 u5t v5t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u6t : Cell := eval% twice 6 u6
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u6tok : u6t = twice 6 u6 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u6ok : accurate 6 u6 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v6t : Cell := eval% twice 6 v6
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v6tok : v6t = twice 6 v6 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v6ok : accurate 6 v6 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u7 : Cell := eval% combine 6 (once 6 u6) (once 6 v6)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u7ck : u7 = combine 6 (once 6 u6) (once 6 v6) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v7 : Cell := eval% combine 6 u6t v6t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v7ck : v7 = combine 6 u6t v6t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u7t : Cell := eval% twice 7 u7
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u7tok : u7t = twice 7 u7 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u7ok : accurate 7 u7 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v7t : Cell := eval% twice 7 v7
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v7tok : v7t = twice 7 v7 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v7ok : accurate 7 v7 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u8 : Cell := eval% combine 7 (once 7 u7) (once 7 v7)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u8ck : u8 = combine 7 (once 7 u7) (once 7 v7) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v8 : Cell := eval% combine 7 u7t v7t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v8ck : v8 = combine 7 u7t v7t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u8t : Cell := eval% twice 8 u8
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u8tok : u8t = twice 8 u8 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u8ok : accurate 8 u8 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v8t : Cell := eval% twice 8 v8
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v8tok : v8t = twice 8 v8 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v8ok : accurate 8 v8 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u9 : Cell := eval% combine 8 (once 8 u8) (once 8 v8)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u9ck : u9 = combine 8 (once 8 u8) (once 8 v8) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v9 : Cell := eval% combine 8 u8t v8t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v9ck : v9 = combine 8 u8t v8t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u9t : Cell := eval% twice 9 u9
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u9tok : u9t = twice 9 u9 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u9ok : accurate 9 u9 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v9t : Cell := eval% twice 9 v9
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v9tok : v9t = twice 9 v9 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v9ok : accurate 9 v9 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u10 : Cell := eval% combine 9 (once 9 u9) (once 9 v9)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u10ck : u10 = combine 9 (once 9 u9) (once 9 v9) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v10 : Cell := eval% combine 9 u9t v9t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v10ck : v10 = combine 9 u9t v9t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u10t : Cell := eval% twice 10 u10
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u10tok : u10t = twice 10 u10 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u10ok : accurate 10 u10 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v10t : Cell := eval% twice 10 v10
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v10tok : v10t = twice 10 v10 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v10ok : accurate 10 v10 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u11 : Cell := eval% combine 10 (once 10 u10) (once 10 v10)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u11ck : u11 = combine 10 (once 10 u10) (once 10 v10) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v11 : Cell := eval% combine 10 u10t v10t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v11ck : v11 = combine 10 u10t v10t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u11t : Cell := eval% twice 11 u11
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u11tok : u11t = twice 11 u11 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u11ok : accurate 11 u11 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v11t : Cell := eval% twice 11 v11
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v11tok : v11t = twice 11 v11 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v11ok : accurate 11 v11 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u12 : Cell := eval% combine 11 (once 11 u11) (once 11 v11)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u12ck : u12 = combine 11 (once 11 u11) (once 11 v11) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v12 : Cell := eval% combine 11 u11t v11t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v12ck : v12 = combine 11 u11t v11t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u12t : Cell := eval% twice 12 u12
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u12tok : u12t = twice 12 u12 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u12ok : accurate 12 u12 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v12t : Cell := eval% twice 12 v12
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v12tok : v12t = twice 12 v12 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v12ok : accurate 12 v12 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u13 : Cell := eval% combine 12 (once 12 u12) (once 12 v12)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u13ck : u13 = combine 12 (once 12 u12) (once 12 v12) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v13 : Cell := eval% combine 12 u12t v12t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v13ck : v13 = combine 12 u12t v12t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u13t : Cell := eval% twice 13 u13
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u13tok : u13t = twice 13 u13 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u13ok : accurate 13 u13 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v13t : Cell := eval% twice 13 v13
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v13tok : v13t = twice 13 v13 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v13ok : accurate 13 v13 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u14 : Cell := eval% combine 13 (once 13 u13) (once 13 v13)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u14ck : u14 = combine 13 (once 13 u13) (once 13 v13) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v14 : Cell := eval% combine 13 u13t v13t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v14ck : v14 = combine 13 u13t v13t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u14t : Cell := eval% twice 14 u14
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u14tok : u14t = twice 14 u14 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u14ok : accurate 14 u14 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v14t : Cell := eval% twice 14 v14
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v14tok : v14t = twice 14 v14 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v14ok : accurate 14 v14 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u15 : Cell := eval% combine 14 (once 14 u14) (once 14 v14)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u15ck : u15 = combine 14 (once 14 u14) (once 14 v14) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v15 : Cell := eval% combine 14 u14t v14t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v15ck : v15 = combine 14 u14t v14t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u15t : Cell := eval% twice 15 u15
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u15tok : u15t = twice 15 u15 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u15ok : accurate 15 u15 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v15t : Cell := eval% twice 15 v15
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v15tok : v15t = twice 15 v15 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v15ok : accurate 15 v15 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u16 : Cell := eval% combine 15 (once 15 u15) (once 15 v15)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u16ck : u16 = combine 15 (once 15 u15) (once 15 v15) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v16 : Cell := eval% combine 15 u15t v15t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v16ck : v16 = combine 15 u15t v15t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u16t : Cell := eval% twice 16 u16
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u16tok : u16t = twice 16 u16 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u16ok : accurate 16 u16 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v16t : Cell := eval% twice 16 v16
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v16tok : v16t = twice 16 v16 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v16ok : accurate 16 v16 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u17 : Cell := eval% combine 16 (once 16 u16) (once 16 v16)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u17ck : u17 = combine 16 (once 16 u16) (once 16 v16) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v17 : Cell := eval% combine 16 u16t v16t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v17ck : v17 = combine 16 u16t v16t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u17t : Cell := eval% twice 17 u17
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u17tok : u17t = twice 17 u17 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u17ok : accurate 17 u17 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v17t : Cell := eval% twice 17 v17
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v17tok : v17t = twice 17 v17 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v17ok : accurate 17 v17 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u18 : Cell := eval% combine 17 (once 17 u17) (once 17 v17)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ck : u18 = combine 17 (once 17 u17) (once 17 v17) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v18 : Cell := eval% combine 17 u17t v17t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ck : v18 = combine 17 u17t v17t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u18A : Rows := eval% bits (flags 18 u18) u18.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u18B : Rows := eval% bits (flags 18 u18) u18.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofAPart0 : (u18A).take 4 = (bits (flags 18 u18) u18.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofAPart1 : ((u18A).drop 4).take 4 = ((bits (flags 18 u18) u18.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofAPart2 : (((u18A).drop 4).drop 4).take 4 = (((bits (flags 18 u18) u18.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofAPart3 : ((((u18A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 18 u18) u18.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofAPart4 : (((((u18A).drop 4).drop 4).drop 4).drop 4) = (((((bits (flags 18 u18) u18.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem u18ProofA : u18A = bits (flags 18 u18) u18.1 :=
  joinRows 4 u18ProofAPart0 (joinRows 4 u18ProofAPart1 (joinRows 4 u18ProofAPart2 (joinRows 4 u18ProofAPart3 (u18ProofAPart4))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart0 : (u18B).take 4 = (bits (flags 18 u18) u18.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart1 : ((u18B).drop 4).take 4 = ((bits (flags 18 u18) u18.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart2 : (((u18B).drop 4).drop 4).take 4 = (((bits (flags 18 u18) u18.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart3 : ((((u18B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 18 u18) u18.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart4 : (((((u18B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 18 u18) u18.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart5 : ((((((u18B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 18 u18) u18.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart6 : (((((((u18B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = (((((((bits (flags 18 u18) u18.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem u18ProofB : u18B = bits (flags 18 u18) u18.2 :=
  joinRows 4 u18ProofBPart0 (joinRows 4 u18ProofBPart1 (joinRows 4 u18ProofBPart2 (joinRows 4 u18ProofBPart3 (joinRows 4 u18ProofBPart4 (joinRows 4 u18ProofBPart5 (u18ProofBPart6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u18t : Cell := eval% (u18A, plus u18.2 u18B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18pair : u18t = (u18A, plus u18.2 u18B 0) := by decide +kernel
theorem u18tok : u18t = twice 18 u18 := makeDouble u18ProofA u18ProofB u18pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18IndexPart0 : (bits (flags 18 u18) (basis (18+1))).take 4 = (u18.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18IndexPart1 : ((bits (flags 18 u18) (basis (18+1))).drop 4).take 4 = ((u18.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18IndexPart2 : (((bits (flags 18 u18) (basis (18+1))).drop 4).drop 4).take 4 = (((u18.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18IndexPart3 : ((((bits (flags 18 u18) (basis (18+1))).drop 4).drop 4).drop 4).take 4 = ((((u18.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18IndexPart4 : (((((bits (flags 18 u18) (basis (18+1))).drop 4).drop 4).drop 4).drop 4) = (((((u18.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem u18Index : bits (flags 18 u18) (basis (18+1)) = u18.1 :=
  joinRows 4 u18IndexPart0 (joinRows 4 u18IndexPart1 (joinRows 4 u18IndexPart2 (joinRows 4 u18IndexPart3 (u18IndexPart4))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ok : accurate 18 u18 := ⟨by decide +kernel, u18Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v18A : Rows := eval% bits (flags 18 v18) v18.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v18B : Rows := eval% bits (flags 18 v18) v18.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofAPart0 : (v18A).take 4 = (bits (flags 18 v18) v18.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofAPart1 : ((v18A).drop 4).take 4 = ((bits (flags 18 v18) v18.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofAPart2 : (((v18A).drop 4).drop 4).take 4 = (((bits (flags 18 v18) v18.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofAPart3 : ((((v18A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 18 v18) v18.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofAPart4 : (((((v18A).drop 4).drop 4).drop 4).drop 4) = (((((bits (flags 18 v18) v18.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem v18ProofA : v18A = bits (flags 18 v18) v18.1 :=
  joinRows 4 v18ProofAPart0 (joinRows 4 v18ProofAPart1 (joinRows 4 v18ProofAPart2 (joinRows 4 v18ProofAPart3 (v18ProofAPart4))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart0 : (v18B).take 4 = (bits (flags 18 v18) v18.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart1 : ((v18B).drop 4).take 4 = ((bits (flags 18 v18) v18.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart2 : (((v18B).drop 4).drop 4).take 4 = (((bits (flags 18 v18) v18.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart3 : ((((v18B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 18 v18) v18.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart4 : (((((v18B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 18 v18) v18.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart5 : ((((((v18B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 18 v18) v18.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart6 : (((((((v18B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = (((((((bits (flags 18 v18) v18.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem v18ProofB : v18B = bits (flags 18 v18) v18.2 :=
  joinRows 4 v18ProofBPart0 (joinRows 4 v18ProofBPart1 (joinRows 4 v18ProofBPart2 (joinRows 4 v18ProofBPart3 (joinRows 4 v18ProofBPart4 (joinRows 4 v18ProofBPart5 (v18ProofBPart6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v18t : Cell := eval% (v18A, plus v18.2 v18B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18pair : v18t = (v18A, plus v18.2 v18B 0) := by decide +kernel
theorem v18tok : v18t = twice 18 v18 := makeDouble v18ProofA v18ProofB v18pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18IndexPart0 : (bits (flags 18 v18) (basis (18+1))).take 4 = (v18.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18IndexPart1 : ((bits (flags 18 v18) (basis (18+1))).drop 4).take 4 = ((v18.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18IndexPart2 : (((bits (flags 18 v18) (basis (18+1))).drop 4).drop 4).take 4 = (((v18.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18IndexPart3 : ((((bits (flags 18 v18) (basis (18+1))).drop 4).drop 4).drop 4).take 4 = ((((v18.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18IndexPart4 : (((((bits (flags 18 v18) (basis (18+1))).drop 4).drop 4).drop 4).drop 4) = (((((v18.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem v18Index : bits (flags 18 v18) (basis (18+1)) = v18.1 :=
  joinRows 4 v18IndexPart0 (joinRows 4 v18IndexPart1 (joinRows 4 v18IndexPart2 (joinRows 4 v18IndexPart3 (v18IndexPart4))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ok : accurate 18 v18 := ⟨by decide +kernel, v18Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u19 : Cell := eval% combine 18 (once 18 u18) (once 18 v18)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ck : u19 = combine 18 (once 18 u18) (once 18 v18) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v19 : Cell := eval% combine 18 u18t v18t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ck : v19 = combine 18 u18t v18t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u19A : Rows := eval% bits (flags 19 u19) u19.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u19B : Rows := eval% bits (flags 19 u19) u19.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofAPart0 : (u19A).take 4 = (bits (flags 19 u19) u19.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofAPart1 : ((u19A).drop 4).take 4 = ((bits (flags 19 u19) u19.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofAPart2 : (((u19A).drop 4).drop 4).take 4 = (((bits (flags 19 u19) u19.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofAPart3 : ((((u19A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 19 u19) u19.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofAPart4 : (((((u19A).drop 4).drop 4).drop 4).drop 4) = (((((bits (flags 19 u19) u19.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem u19ProofA : u19A = bits (flags 19 u19) u19.1 :=
  joinRows 4 u19ProofAPart0 (joinRows 4 u19ProofAPart1 (joinRows 4 u19ProofAPart2 (joinRows 4 u19ProofAPart3 (u19ProofAPart4))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart0 : (u19B).take 4 = (bits (flags 19 u19) u19.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart1 : ((u19B).drop 4).take 4 = ((bits (flags 19 u19) u19.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart2 : (((u19B).drop 4).drop 4).take 4 = (((bits (flags 19 u19) u19.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart3 : ((((u19B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 19 u19) u19.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart4 : (((((u19B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 19 u19) u19.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart5 : ((((((u19B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 19 u19) u19.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart6 : (((((((u19B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = (((((((bits (flags 19 u19) u19.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem u19ProofB : u19B = bits (flags 19 u19) u19.2 :=
  joinRows 4 u19ProofBPart0 (joinRows 4 u19ProofBPart1 (joinRows 4 u19ProofBPart2 (joinRows 4 u19ProofBPart3 (joinRows 4 u19ProofBPart4 (joinRows 4 u19ProofBPart5 (u19ProofBPart6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u19t : Cell := eval% (u19A, plus u19.2 u19B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19pair : u19t = (u19A, plus u19.2 u19B 0) := by decide +kernel
theorem u19tok : u19t = twice 19 u19 := makeDouble u19ProofA u19ProofB u19pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19IndexPart0 : (bits (flags 19 u19) (basis (19+1))).take 4 = (u19.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19IndexPart1 : ((bits (flags 19 u19) (basis (19+1))).drop 4).take 4 = ((u19.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19IndexPart2 : (((bits (flags 19 u19) (basis (19+1))).drop 4).drop 4).take 4 = (((u19.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19IndexPart3 : ((((bits (flags 19 u19) (basis (19+1))).drop 4).drop 4).drop 4).take 4 = ((((u19.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19IndexPart4 : (((((bits (flags 19 u19) (basis (19+1))).drop 4).drop 4).drop 4).drop 4) = (((((u19.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem u19Index : bits (flags 19 u19) (basis (19+1)) = u19.1 :=
  joinRows 4 u19IndexPart0 (joinRows 4 u19IndexPart1 (joinRows 4 u19IndexPart2 (joinRows 4 u19IndexPart3 (u19IndexPart4))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ok : accurate 19 u19 := ⟨by decide +kernel, u19Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v19A : Rows := eval% bits (flags 19 v19) v19.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v19B : Rows := eval% bits (flags 19 v19) v19.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofAPart0 : (v19A).take 4 = (bits (flags 19 v19) v19.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofAPart1 : ((v19A).drop 4).take 4 = ((bits (flags 19 v19) v19.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofAPart2 : (((v19A).drop 4).drop 4).take 4 = (((bits (flags 19 v19) v19.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofAPart3 : ((((v19A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 19 v19) v19.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofAPart4 : (((((v19A).drop 4).drop 4).drop 4).drop 4) = (((((bits (flags 19 v19) v19.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem v19ProofA : v19A = bits (flags 19 v19) v19.1 :=
  joinRows 4 v19ProofAPart0 (joinRows 4 v19ProofAPart1 (joinRows 4 v19ProofAPart2 (joinRows 4 v19ProofAPart3 (v19ProofAPart4))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart0 : (v19B).take 4 = (bits (flags 19 v19) v19.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart1 : ((v19B).drop 4).take 4 = ((bits (flags 19 v19) v19.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart2 : (((v19B).drop 4).drop 4).take 4 = (((bits (flags 19 v19) v19.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart3 : ((((v19B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 19 v19) v19.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart4 : (((((v19B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 19 v19) v19.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart5 : ((((((v19B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 19 v19) v19.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart6 : (((((((v19B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = (((((((bits (flags 19 v19) v19.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem v19ProofB : v19B = bits (flags 19 v19) v19.2 :=
  joinRows 4 v19ProofBPart0 (joinRows 4 v19ProofBPart1 (joinRows 4 v19ProofBPart2 (joinRows 4 v19ProofBPart3 (joinRows 4 v19ProofBPart4 (joinRows 4 v19ProofBPart5 (v19ProofBPart6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v19t : Cell := eval% (v19A, plus v19.2 v19B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19pair : v19t = (v19A, plus v19.2 v19B 0) := by decide +kernel
theorem v19tok : v19t = twice 19 v19 := makeDouble v19ProofA v19ProofB v19pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19IndexPart0 : (bits (flags 19 v19) (basis (19+1))).take 4 = (v19.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19IndexPart1 : ((bits (flags 19 v19) (basis (19+1))).drop 4).take 4 = ((v19.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19IndexPart2 : (((bits (flags 19 v19) (basis (19+1))).drop 4).drop 4).take 4 = (((v19.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19IndexPart3 : ((((bits (flags 19 v19) (basis (19+1))).drop 4).drop 4).drop 4).take 4 = ((((v19.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19IndexPart4 : (((((bits (flags 19 v19) (basis (19+1))).drop 4).drop 4).drop 4).drop 4) = (((((v19.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem v19Index : bits (flags 19 v19) (basis (19+1)) = v19.1 :=
  joinRows 4 v19IndexPart0 (joinRows 4 v19IndexPart1 (joinRows 4 v19IndexPart2 (joinRows 4 v19IndexPart3 (v19IndexPart4))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ok : accurate 19 v19 := ⟨by decide +kernel, v19Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u20 : Cell := eval% combine 19 (once 19 u19) (once 19 v19)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ck : u20 = combine 19 (once 19 u19) (once 19 v19) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v20 : Cell := eval% combine 19 u19t v19t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ck : v20 = combine 19 u19t v19t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u20A : Rows := eval% bits (flags 20 u20) u20.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u20B : Rows := eval% bits (flags 20 u20) u20.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart0 : (u20A).take 4 = (bits (flags 20 u20) u20.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart1 : ((u20A).drop 4).take 4 = ((bits (flags 20 u20) u20.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart2 : (((u20A).drop 4).drop 4).take 4 = (((bits (flags 20 u20) u20.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart3 : ((((u20A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 20 u20) u20.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart4 : (((((u20A).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 20 u20) u20.1).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart5 : ((((((u20A).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((bits (flags 20 u20) u20.1).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem u20ProofA : u20A = bits (flags 20 u20) u20.1 :=
  joinRows 4 u20ProofAPart0 (joinRows 4 u20ProofAPart1 (joinRows 4 u20ProofAPart2 (joinRows 4 u20ProofAPart3 (joinRows 4 u20ProofAPart4 (u20ProofAPart5)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart0 : (u20B).take 4 = (bits (flags 20 u20) u20.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart1 : ((u20B).drop 4).take 4 = ((bits (flags 20 u20) u20.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart2 : (((u20B).drop 4).drop 4).take 4 = (((bits (flags 20 u20) u20.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart3 : ((((u20B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 20 u20) u20.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart4 : (((((u20B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 20 u20) u20.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart5 : ((((((u20B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 20 u20) u20.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart6 : (((((((u20B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = (((((((bits (flags 20 u20) u20.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart7 : ((((((((u20B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((((bits (flags 20 u20) u20.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem u20ProofB : u20B = bits (flags 20 u20) u20.2 :=
  joinRows 4 u20ProofBPart0 (joinRows 4 u20ProofBPart1 (joinRows 4 u20ProofBPart2 (joinRows 4 u20ProofBPart3 (joinRows 4 u20ProofBPart4 (joinRows 4 u20ProofBPart5 (joinRows 4 u20ProofBPart6 (u20ProofBPart7)))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u20t : Cell := eval% (u20A, plus u20.2 u20B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20pair : u20t = (u20A, plus u20.2 u20B 0) := by decide +kernel
theorem u20tok : u20t = twice 20 u20 := makeDouble u20ProofA u20ProofB u20pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart0 : (bits (flags 20 u20) (basis (20+1))).take 4 = (u20.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart1 : ((bits (flags 20 u20) (basis (20+1))).drop 4).take 4 = ((u20.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart2 : (((bits (flags 20 u20) (basis (20+1))).drop 4).drop 4).take 4 = (((u20.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart3 : ((((bits (flags 20 u20) (basis (20+1))).drop 4).drop 4).drop 4).take 4 = ((((u20.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart4 : (((((bits (flags 20 u20) (basis (20+1))).drop 4).drop 4).drop 4).drop 4).take 4 = (((((u20.1).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart5 : ((((((bits (flags 20 u20) (basis (20+1))).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((u20.1).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem u20Index : bits (flags 20 u20) (basis (20+1)) = u20.1 :=
  joinRows 4 u20IndexPart0 (joinRows 4 u20IndexPart1 (joinRows 4 u20IndexPart2 (joinRows 4 u20IndexPart3 (joinRows 4 u20IndexPart4 (u20IndexPart5)))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ok : accurate 20 u20 := ⟨by decide +kernel, u20Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v20A : Rows := eval% bits (flags 20 v20) v20.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v20B : Rows := eval% bits (flags 20 v20) v20.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart0 : (v20A).take 4 = (bits (flags 20 v20) v20.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart1 : ((v20A).drop 4).take 4 = ((bits (flags 20 v20) v20.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart2 : (((v20A).drop 4).drop 4).take 4 = (((bits (flags 20 v20) v20.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart3 : ((((v20A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 20 v20) v20.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart4 : (((((v20A).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 20 v20) v20.1).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart5 : ((((((v20A).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((bits (flags 20 v20) v20.1).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem v20ProofA : v20A = bits (flags 20 v20) v20.1 :=
  joinRows 4 v20ProofAPart0 (joinRows 4 v20ProofAPart1 (joinRows 4 v20ProofAPart2 (joinRows 4 v20ProofAPart3 (joinRows 4 v20ProofAPart4 (v20ProofAPart5)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart0 : (v20B).take 4 = (bits (flags 20 v20) v20.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart1 : ((v20B).drop 4).take 4 = ((bits (flags 20 v20) v20.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart2 : (((v20B).drop 4).drop 4).take 4 = (((bits (flags 20 v20) v20.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart3 : ((((v20B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 20 v20) v20.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart4 : (((((v20B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 20 v20) v20.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart5 : ((((((v20B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 20 v20) v20.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart6 : (((((((v20B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = (((((((bits (flags 20 v20) v20.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart7 : ((((((((v20B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((((bits (flags 20 v20) v20.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem v20ProofB : v20B = bits (flags 20 v20) v20.2 :=
  joinRows 4 v20ProofBPart0 (joinRows 4 v20ProofBPart1 (joinRows 4 v20ProofBPart2 (joinRows 4 v20ProofBPart3 (joinRows 4 v20ProofBPart4 (joinRows 4 v20ProofBPart5 (joinRows 4 v20ProofBPart6 (v20ProofBPart7)))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v20t : Cell := eval% (v20A, plus v20.2 v20B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20pair : v20t = (v20A, plus v20.2 v20B 0) := by decide +kernel
theorem v20tok : v20t = twice 20 v20 := makeDouble v20ProofA v20ProofB v20pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart0 : (bits (flags 20 v20) (basis (20+1))).take 4 = (v20.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart1 : ((bits (flags 20 v20) (basis (20+1))).drop 4).take 4 = ((v20.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart2 : (((bits (flags 20 v20) (basis (20+1))).drop 4).drop 4).take 4 = (((v20.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart3 : ((((bits (flags 20 v20) (basis (20+1))).drop 4).drop 4).drop 4).take 4 = ((((v20.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart4 : (((((bits (flags 20 v20) (basis (20+1))).drop 4).drop 4).drop 4).drop 4).take 4 = (((((v20.1).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart5 : ((((((bits (flags 20 v20) (basis (20+1))).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((v20.1).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem v20Index : bits (flags 20 v20) (basis (20+1)) = v20.1 :=
  joinRows 4 v20IndexPart0 (joinRows 4 v20IndexPart1 (joinRows 4 v20IndexPart2 (joinRows 4 v20IndexPart3 (joinRows 4 v20IndexPart4 (v20IndexPart5)))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ok : accurate 20 v20 := ⟨by decide +kernel, v20Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u21 : Cell := eval% combine 20 (once 20 u20) (once 20 v20)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ck : u21 = combine 20 (once 20 u20) (once 20 v20) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v21 : Cell := eval% combine 20 u20t v20t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ck : v21 = combine 20 u20t v20t := by decide +kernel
theorem hu0 : validCell 0 0 u0 := startValid _ (by decide)
theorem hv0 : validCell 0 1 v0 := startValid _ (by decide)
theorem hu1 : validCell 1 0 u1 := by
  rw [u1ck]; exact joinPiece (onePiece hu0) (onePiece hv0)
theorem hv1 : validCell 1 1 v1 := by
  rw [v1ck, u0tok, v0tok]
  exact joinPiece (twoPiece hu0 u0ok) (twoPiece hv0 v0ok)
theorem hu2 : validCell 2 0 u2 := by
  rw [u2ck]; exact joinPiece (onePiece hu1) (onePiece hv1)
theorem hv2 : validCell 2 1 v2 := by
  rw [v2ck, u1tok, v1tok]
  exact joinPiece (twoPiece hu1 u1ok) (twoPiece hv1 v1ok)
theorem hu3 : validCell 3 0 u3 := by
  rw [u3ck]; exact joinPiece (onePiece hu2) (onePiece hv2)
theorem hv3 : validCell 3 1 v3 := by
  rw [v3ck, u2tok, v2tok]
  exact joinPiece (twoPiece hu2 u2ok) (twoPiece hv2 v2ok)
theorem hu4 : validCell 4 0 u4 := by
  rw [u4ck]; exact joinPiece (onePiece hu3) (onePiece hv3)
theorem hv4 : validCell 4 1 v4 := by
  rw [v4ck, u3tok, v3tok]
  exact joinPiece (twoPiece hu3 u3ok) (twoPiece hv3 v3ok)
theorem hu5 : validCell 5 0 u5 := by
  rw [u5ck]; exact joinPiece (onePiece hu4) (onePiece hv4)
theorem hv5 : validCell 5 1 v5 := by
  rw [v5ck, u4tok, v4tok]
  exact joinPiece (twoPiece hu4 u4ok) (twoPiece hv4 v4ok)
theorem hu6 : validCell 6 0 u6 := by
  rw [u6ck]; exact joinPiece (onePiece hu5) (onePiece hv5)
theorem hv6 : validCell 6 1 v6 := by
  rw [v6ck, u5tok, v5tok]
  exact joinPiece (twoPiece hu5 u5ok) (twoPiece hv5 v5ok)
theorem hu7 : validCell 7 0 u7 := by
  rw [u7ck]; exact joinPiece (onePiece hu6) (onePiece hv6)
theorem hv7 : validCell 7 1 v7 := by
  rw [v7ck, u6tok, v6tok]
  exact joinPiece (twoPiece hu6 u6ok) (twoPiece hv6 v6ok)
theorem hu8 : validCell 8 0 u8 := by
  rw [u8ck]; exact joinPiece (onePiece hu7) (onePiece hv7)
theorem hv8 : validCell 8 1 v8 := by
  rw [v8ck, u7tok, v7tok]
  exact joinPiece (twoPiece hu7 u7ok) (twoPiece hv7 v7ok)
theorem hu9 : validCell 9 0 u9 := by
  rw [u9ck]; exact joinPiece (onePiece hu8) (onePiece hv8)
theorem hv9 : validCell 9 1 v9 := by
  rw [v9ck, u8tok, v8tok]
  exact joinPiece (twoPiece hu8 u8ok) (twoPiece hv8 v8ok)
theorem hu10 : validCell 10 0 u10 := by
  rw [u10ck]; exact joinPiece (onePiece hu9) (onePiece hv9)
theorem hv10 : validCell 10 1 v10 := by
  rw [v10ck, u9tok, v9tok]
  exact joinPiece (twoPiece hu9 u9ok) (twoPiece hv9 v9ok)
theorem hu11 : validCell 11 0 u11 := by
  rw [u11ck]; exact joinPiece (onePiece hu10) (onePiece hv10)
theorem hv11 : validCell 11 1 v11 := by
  rw [v11ck, u10tok, v10tok]
  exact joinPiece (twoPiece hu10 u10ok) (twoPiece hv10 v10ok)
theorem hu12 : validCell 12 0 u12 := by
  rw [u12ck]; exact joinPiece (onePiece hu11) (onePiece hv11)
theorem hv12 : validCell 12 1 v12 := by
  rw [v12ck, u11tok, v11tok]
  exact joinPiece (twoPiece hu11 u11ok) (twoPiece hv11 v11ok)
theorem hu13 : validCell 13 0 u13 := by
  rw [u13ck]; exact joinPiece (onePiece hu12) (onePiece hv12)
theorem hv13 : validCell 13 1 v13 := by
  rw [v13ck, u12tok, v12tok]
  exact joinPiece (twoPiece hu12 u12ok) (twoPiece hv12 v12ok)
theorem hu14 : validCell 14 0 u14 := by
  rw [u14ck]; exact joinPiece (onePiece hu13) (onePiece hv13)
theorem hv14 : validCell 14 1 v14 := by
  rw [v14ck, u13tok, v13tok]
  exact joinPiece (twoPiece hu13 u13ok) (twoPiece hv13 v13ok)
theorem hu15 : validCell 15 0 u15 := by
  rw [u15ck]; exact joinPiece (onePiece hu14) (onePiece hv14)
theorem hv15 : validCell 15 1 v15 := by
  rw [v15ck, u14tok, v14tok]
  exact joinPiece (twoPiece hu14 u14ok) (twoPiece hv14 v14ok)
theorem hu16 : validCell 16 0 u16 := by
  rw [u16ck]; exact joinPiece (onePiece hu15) (onePiece hv15)
theorem hv16 : validCell 16 1 v16 := by
  rw [v16ck, u15tok, v15tok]
  exact joinPiece (twoPiece hu15 u15ok) (twoPiece hv15 v15ok)
theorem hu17 : validCell 17 0 u17 := by
  rw [u17ck]; exact joinPiece (onePiece hu16) (onePiece hv16)
theorem hv17 : validCell 17 1 v17 := by
  rw [v17ck, u16tok, v16tok]
  exact joinPiece (twoPiece hu16 u16ok) (twoPiece hv16 v16ok)
theorem hu18 : validCell 18 0 u18 := by
  rw [u18ck]; exact joinPiece (onePiece hu17) (onePiece hv17)
theorem hv18 : validCell 18 1 v18 := by
  rw [v18ck, u17tok, v17tok]
  exact joinPiece (twoPiece hu17 u17ok) (twoPiece hv17 v17ok)
theorem hu19 : validCell 19 0 u19 := by
  rw [u19ck]; exact joinPiece (onePiece hu18) (onePiece hv18)
theorem hv19 : validCell 19 1 v19 := by
  rw [v19ck, u18tok, v18tok]
  exact joinPiece (twoPiece hu18 u18ok) (twoPiece hv18 v18ok)
theorem hu20 : validCell 20 0 u20 := by
  rw [u20ck]; exact joinPiece (onePiece hu19) (onePiece hv19)
theorem hv20 : validCell 20 1 v20 := by
  rw [v20ck, u19tok, v19tok]
  exact joinPiece (twoPiece hu19 u19ok) (twoPiece hv19 v19ok)
theorem hu21 : validCell 21 0 u21 := by
  rw [u21ck]; exact joinPiece (onePiece hu20) (onePiece hv20)
theorem hv21 : validCell 21 1 v21 := by
  rw [v21ck, u20tok, v20tok]
  exact joinPiece (twoPiece hu20 u20ok) (twoPiece hv20 v20ok)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart0 : (bits (flags 21 u21) (basis (21+1))).take 4 = (u21.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart1 : ((bits (flags 21 u21) (basis (21+1))).drop 4).take 4 = ((u21.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart2 : (((bits (flags 21 u21) (basis (21+1))).drop 4).drop 4).take 4 = (((u21.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart3 : ((((bits (flags 21 u21) (basis (21+1))).drop 4).drop 4).drop 4).take 4 = ((((u21.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart4 : (((((bits (flags 21 u21) (basis (21+1))).drop 4).drop 4).drop 4).drop 4).take 4 = (((((u21.1).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart5 : ((((((bits (flags 21 u21) (basis (21+1))).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((u21.1).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem u21Index : bits (flags 21 u21) (basis (21+1)) = u21.1 :=
  joinRows 4 u21IndexPart0 (joinRows 4 u21IndexPart1 (joinRows 4 u21IndexPart2 (joinRows 4 u21IndexPart3 (joinRows 4 u21IndexPart4 (u21IndexPart5)))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ok : accurate 21 u21 := ⟨by decide +kernel, u21Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart0 : (bits (flags 21 v21) (basis (21+1))).take 4 = (v21.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart1 : ((bits (flags 21 v21) (basis (21+1))).drop 4).take 4 = ((v21.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart2 : (((bits (flags 21 v21) (basis (21+1))).drop 4).drop 4).take 4 = (((v21.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart3 : ((((bits (flags 21 v21) (basis (21+1))).drop 4).drop 4).drop 4).take 4 = ((((v21.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart4 : (((((bits (flags 21 v21) (basis (21+1))).drop 4).drop 4).drop 4).drop 4).take 4 = (((((v21.1).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart5 : ((((((bits (flags 21 v21) (basis (21+1))).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((v21.1).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem v21Index : bits (flags 21 v21) (basis (21+1)) = v21.1 :=
  joinRows 4 v21IndexPart0 (joinRows 4 v21IndexPart1 (joinRows 4 v21IndexPart2 (joinRows 4 v21IndexPart3 (joinRows 4 v21IndexPart4 (v21IndexPart5)))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ok : accurate 21 v21 := ⟨by decide +kernel, v21Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def potential : Rows := eval% search 21 u21 v21 64 (List.replicate 30 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def valLeft : Rows := eval% bits (flags 21 u21) potential
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkLeftPart0 : (valLeft).take 4 = (bits (flags 21 u21) potential).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkLeftPart1 : ((valLeft).drop 4).take 4 = ((bits (flags 21 u21) potential).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkLeftPart2 : (((valLeft).drop 4).drop 4).take 4 = (((bits (flags 21 u21) potential).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkLeftPart3 : ((((valLeft).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 21 u21) potential).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkLeftPart4 : (((((valLeft).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 21 u21) potential).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkLeftPart5 : ((((((valLeft).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 21 u21) potential).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkLeftPart6 : (((((((valLeft).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = (((((((bits (flags 21 u21) potential).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkLeftPart7 : ((((((((valLeft).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((((bits (flags 21 u21) potential).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem checkLeft : valLeft = bits (flags 21 u21) potential :=
  joinRows 4 checkLeftPart0 (joinRows 4 checkLeftPart1 (joinRows 4 checkLeftPart2 (joinRows 4 checkLeftPart3 (joinRows 4 checkLeftPart4 (joinRows 4 checkLeftPart5 (joinRows 4 checkLeftPart6 (checkLeftPart7)))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedLeft : verify 21 u21 potential := makeCheck checkLeft (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def valRight : Rows := eval% bits (flags 21 v21) potential
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkRightPart0 : (valRight).take 4 = (bits (flags 21 v21) potential).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkRightPart1 : ((valRight).drop 4).take 4 = ((bits (flags 21 v21) potential).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkRightPart2 : (((valRight).drop 4).drop 4).take 4 = (((bits (flags 21 v21) potential).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkRightPart3 : ((((valRight).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 21 v21) potential).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkRightPart4 : (((((valRight).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 21 v21) potential).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkRightPart5 : ((((((valRight).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 21 v21) potential).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkRightPart6 : (((((((valRight).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = (((((((bits (flags 21 v21) potential).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkRightPart7 : ((((((((valRight).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((((bits (flags 21 v21) potential).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
theorem checkRight : valRight = bits (flags 21 v21) potential :=
  joinRows 4 checkRightPart0 (joinRows 4 checkRightPart1 (joinRows 4 checkRightPart2 (joinRows 4 checkRightPart3 (joinRows 4 checkRightPart4 (joinRows 4 checkRightPart5 (joinRows 4 checkRightPart6 (checkRightPart7)))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedRight : verify 21 v21 potential := makeCheck checkRight (by decide +kernel)
theorem finiteProof : Feasible 21 :=
  certificate hu21 hv21 u21ok v21ok (by decide +kernel) checkedLeft checkedRight

end SignBound

namespace SignBound

open OeisA2
open scoped BigOperators

-- The run expansion and prefix lemmas through `rle_seq_eq_seq_L` are adapted from the following proof.
-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d3a34c3650b511e01da7f62c48ea824b374ef22/proofs/OeisA2.density_one.R2.H2.R1.H1.lean

/-- Run-length expansion operator on words over `{1, 2}`. -/
def rle : ℕ → List ℕ → List ℕ
  | _, [] => []
  | p, c :: w => List.replicate c (p + 1) ++ rle (1 - p) w

@[simp] lemma rle_nil (p : ℕ) : rle p [] = [] := rfl
@[simp] lemma rle_cons (p c : ℕ) (w : List ℕ) :
    rle p (c :: w) = List.replicate c (p + 1) ++ rle (1 - p) w := rfl

lemma rle_append (p : ℕ) (hp : p ≤ 1) (w₁ w₂ : List ℕ) :
    rle p (w₁ ++ w₂) = rle p w₁ ++ rle ((p + w₁.length) % 2) w₂ := by
  induction w₁ generalizing p with
  | nil =>
    simp only [List.nil_append, rle_nil, List.length_nil, add_zero, Nat.mod_eq_of_lt (by omega : p < 2)]
  | cons c w₁ ih =>
    simp only [List.cons_append, rle_cons, List.length_cons, List.append_assoc]
    congr 1
    rw [ih (1 - p) (by omega)]
    congr 2
    omega

lemma rle_length (p : ℕ) (w : List ℕ) : (rle p w).length = w.sum := by
  induction w generalizing p with
  | nil => simp
  | cons c w ih => simp [ih]

/-- The prefix `[a 1, a 2, ..., a m]` of positive-indexed Kolakoski digits. -/
def seq (m : ℕ) : List ℕ :=
  (List.range m).map (fun j => a (j + 1))

@[simp] lemma seq_length (m : ℕ) : (seq m).length = m := by simp [seq]

lemma seq_succ (m : ℕ) : seq (m + 1) = seq m ++ [a (m + 1)] := by
  simp [seq, List.range_succ]

lemma seq_mem_one_or_two (m x : ℕ) (hx : x ∈ seq m) : x = 1 ∨ x = 2 := by
  simp only [seq, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨j, _, rfl⟩
  exact a_one_or_two (by omega)

lemma wordPrefix_prefix_succ (n : ℕ) : wordPrefix n <+: wordPrefix (n + 1) :=
  ⟨_, rfl⟩

lemma wordPrefix_prefix_of_le {n m : ℕ} (h : n ≤ m) : wordPrefix n <+: wordPrefix m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (wordPrefix_prefix_succ _)

lemma wordPrefix_getD_eq_a {n k : ℕ} (hk : k < (wordPrefix n).length) :
    (wordPrefix n).getD k 0 = a (k + 1) := by
  rw [a]
  by_cases h : n ≤ k
  · have hp := wordPrefix_prefix_of_le h
    rw [List.getD_eq_getElem _ _ hk]
    have hk' : k < (wordPrefix k).length := lt_of_lt_of_le hk hp.length_le
    rw [List.getD_eq_getElem _ _ hk']
    exact (List.IsPrefix.getElem hp hk)
  · have hp := wordPrefix_prefix_of_le (le_of_not_ge h)
    have hk' : k < (wordPrefix k).length := by have := prefix_length k; omega
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']
    exact (List.IsPrefix.getElem hp hk').symm

lemma a_eq_getD_of_lt {n k : ℕ} (hk : k < (wordPrefix n).length) :
    a (k + 1) = (wordPrefix n).getD k 0 := (wordPrefix_getD_eq_a hk).symm

lemma wordPrefix_eq_rle_seq (n : ℕ) : wordPrefix n = rle 0 (seq (n + 2)) := by
  induction n with
  | zero =>
    have h1 : a 1 = 1 := a_1
    have h2 : a 2 = 2 := a_2
    simp [wordPrefix, seq, List.range_succ, h1, h2, rle]
  | succ n ih =>
    have hlen : n + 2 < (wordPrefix n).length := cursor_lt_prefix_length n
    have ha3 : a (n + 3) = (wordPrefix n).getD (n + 2) 0 := a_eq_getD_of_lt hlen
    have hrun : (if (wordPrefix n).getD (n + 2) 1 = 2 then 2 else 1) = a (n + 3) := by
      have hg : (wordPrefix n).getD (n + 2) 1 = (wordPrefix n).getD (n + 2) 0 := by
        rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
      rw [hg, ← ha3]
      rcases a_one_or_two (by omega : 0 < n + 3) with h | h <;> simp [h]
    have hsym : (if n % 2 = 0 then 1 else 2) = n % 2 + 1 := by
      by_cases h : n % 2 = 0
      · simp [h]
      · simp [h]; omega
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, seq_succ, rle_append 0 (by omega), seq_length,
      show (0 + (n + 2)) % 2 = n % 2 by omega, rle_cons, rle_nil, List.append_nil, ← ih]
    simp only [wordPrefix, hrun, hsym]

/-- `seq m` is a prefix of `wordPrefix n` whenever `m ≤ (wordPrefix n).length`. -/
lemma seq_prefix_wordPrefix {m n : ℕ} (hm : m ≤ (wordPrefix n).length) :
    seq m <+: wordPrefix n := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp [hm]
  · intro i h1 h2
    simp only [seq, List.getElem_map, List.getElem_range, List.getElem_take]
    have hi : i < (wordPrefix n).length := by simp at h1; omega
    rw [a_eq_getD_of_lt hi, List.getD_eq_getElem _ _ hi]

/-- The length of the 1-step expansion of `seq m`. -/
def L (m : ℕ) : ℕ := (seq m).sum

lemma rle_seq_eq_seq_L (m : ℕ) : rle 0 (seq m) = seq (L m) := by
  have hp : rle 0 (seq m) <+: wordPrefix m := by
    have := wordPrefix_eq_rle_seq m
    rw [this]
    have hpre : seq m <+: seq (m + 2) := by
      simp [seq, List.range_succ, List.append_assoc]
    rcases hpre with ⟨suf, hsuf⟩
    rw [← hsuf, rle_append 0 (by omega)]
    exact ⟨_, rfl⟩
  have hlen : (rle 0 (seq m)).length = L m := rle_length 0 (seq m)
  have hseq := seq_prefix_wordPrefix (m := L m) (n := m) (by rw [← hlen]; exact hp.length_le)
  have h1 := List.prefix_iff_eq_take.mp hp
  have h2 := List.prefix_iff_eq_take.mp hseq
  rw [hlen] at h1
  rw [seq_length] at h2
  rw [h1, h2]

/-- Total weight of the transitions. The incoming symbols are one-based digits. -/
def gain (d : ℕ) : List ℕ → ℕ → ℤ
  | [], _ => 0
  | c :: w, s =>
      (tr d (c - 1) s).2 + gain d w (tr d (c - 1) s).1

lemma tr_range (d b s : ℕ) : (tr d b s).1 < 2 ^ (d + 1) := by
  induction d generalizing b s with
  | zero =>
    exact Nat.mod_lt _ (by decide)
  | succ d ih =>
    let n := 2 ^ (d + 1)
    let p := s / n
    have h := Nat.mul_le_mul_right n (Nat.sub_le 1 p)
    rw [one_mul] at h
    have hx := ih p (s % n)
    have hy := ih p (tr d p (s % n)).1
    rw [pow_succ 2 (d+1)]
    simp only [tr]
    dsimp only [p, n] at h hx hy
    split <;> omega

/-- A feasible potential pays for every word, by telescoping one letter at a time. -/
lemma gain_le {d : ℕ} (p : ℕ → ℤ)
    (hp : ∀ s < 2^(d+1), 0 ≤ p s)
    (ht : ∀ b < 2, ∀ s < 2^(d+1), let z := tr d b s; z.2 + p z.1 ≤ p s)
    (w : List ℕ) (hw : ∀ c ∈ w, c = 1 ∨ c = 2)
    (s : ℕ) (hs : s < 2^(d+1)) : gain d w s ≤ p s := by
  induction w generalizing s with
  | nil => exact hp s hs
  | cons c w ih =>
    have hc := hw c (by simp)
    have hrest := ih (fun x hx => hw x (by simp [hx])) _ (tr_range d (c-1) s)
    have hstep := ht (c-1) (by omega) s hs
    dsimp only at hstep
    rw [gain]
    omega

/-- The extra high bit is the digit emitted at the next run. One or two copies
    of this digit are passed to the lower levels, then the bit is toggled. -/
lemma gain_step (d : ℕ) (w : List ℕ) (hw : ∀ c ∈ w, c = 1 ∨ c = 2)
    (s : ℕ) (hs : s < 2^(d+1)) (p : ℕ) :
    gain (d+1) w (p * 2^(d+1) + s) = gain d (rle p w) s := by
  induction w generalizing s p with
  | nil => rfl
  | cons c w ih =>
    have hdiv : (p * 2^(d+1) + s) / 2^(d+1) = p := by
      rw [Nat.mul_comm p, Nat.mul_add_div (by omega : 0 < 2^(d+1)), Nat.div_eq_of_lt hs, Nat.add_zero]
    have hmod : (p * 2^(d+1) + s) % 2^(d+1) = s := by
      rw [Nat.mul_comm p, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have hrest : ∀ x ∈ w, x = 1 ∨ x = 2 := fun x hx => hw x (by simp [hx])
    rcases hw c (by simp) with rfl | rfl
    · have h := ih hrest _ (tr_range d p s) (1-p)
      simp only [gain, tr, hdiv, hmod, Nat.sub_self, if_true, h, rle_cons,
        List.replicate_one, List.singleton_append, Nat.add_sub_cancel]
    · have h := ih hrest _ (tr_range d p (tr d p s).1) (1-p)
      simp only [gain, tr, hdiv, hmod, show 2 - 1 = 1 by rfl, Nat.one_ne_zero, if_false, h,
        rle_cons, show List.replicate 2 (p+1) = [p+1,p+1] by rfl, List.cons_append,
        List.nil_append, Nat.add_sub_cancel, add_assoc]

/-- At input phase 0 or 1 all higher bits vanish. The scan is then the depth-zero
    scan of an expanded prefix of the same infinite word. -/
lemma gain_seq (d m s : ℕ) (hs : s < 2) :
    gain d (seq m) s = gain 0 (seq (L^[d] m)) s := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    have hs' : s < 2 ^ (d+1) := by
      have hh := Nat.pow_pos (by decide : 0 < 2) (n := d)
      rw [pow_succ]
      omega
    have h := gain_step d (seq m) (seq_mem_one_or_two m) s hs' 0
    rw [zero_mul, zero_add, rle_seq_eq_seq_L, ih] at h
    rw [h, Function.iterate_succ_apply]

/-- Count the twos strictly before the next digit. -/
def twos (m : ℕ) := ((Finset.range m).filter (fun i => a (i + 1) = 2)).card

def signedSum (m : ℕ) : ℤ := ∑ j ∈ Finset.range m, (-1 : ℤ) ^ twos j

def spin (s : ℕ) : ℤ := if s = 0 then 1 else -1

lemma twos_succ (m : ℕ) : twos (m+1) = twos m + (a (m+1) - 1) := by
  rcases a_one_or_two (by omega : 0 < m + 1) with h | h <;>
    simp [twos, Finset.range_add_one, Finset.filter_insert, h]

lemma signedSum_succ (m : ℕ) :
    signedSum (m+1) = signedSum m + (-1 : ℤ) ^ twos m :=
  Finset.sum_range_succ _ _

lemma spin_add (s : ℕ) (hs : s < 2) (n : ℕ) :
    spin ((s + n) % 2) = spin s * (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hs]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ← ih]
    unfold spin
    split <;> split <;> first | decide | omega

/-- Keep the remaining input explicit to identify the phase at the end of the prefix. -/
lemma gain_zero_append (s : ℕ) (hs : s < 2) (m : ℕ) (u : List ℕ) :
    gain 0 (seq m ++ u) s =
      151 * spin s * signedSum m - m + gain 0 u ((s + twos m) % 2) := by
  induction m generalizing u with
  | zero =>
    simp [seq, twos, signedSum, Nat.mod_eq_of_lt hs]
  | succ m ih =>
    have hmod : ((s + twos m) % 2 + (a (m+1)-1)) % 2 =
        (s + (twos m + (a (m+1)-1))) % 2 := by omega
    have hc : (if (s + twos m) % 2 = 0 then (150 : ℤ) else -152) =
        151 * (spin s * (-1 : ℤ) ^ twos m) - 1 := by
      rw [← spin_add s hs]
      unfold spin
      split <;> decide
    rw [seq_succ, List.append_assoc, ih, List.singleton_append, gain,
      signedSum_succ, twos_succ]
    simp only [tr, hc, hmod, Int.mul_add, Int.mul_assoc]
    omega

lemma gain_formula (d m s : ℕ) (hs : s < 2) :
    gain d (seq m) s = 151 * spin s * signedSum (L^[d] m) - (L^[d] m : ℤ) := by
  rw [gain_seq d m s hs]
  simpa only [List.append_nil, gain, add_zero] using gain_zero_append s hs (L^[d] m) []

lemma signedSum_gap {m n : ℕ} (h : m ≤ n) :
    signedSum m + (m : ℤ) ≤ signedSum n + n ∧
    signedSum n + (m : ℤ) ≤ signedSum m + n := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step n hn ih =>
    have hs := spin_add 0 (by decide) (twos n)
    rw [show spin 0 = 1 by rfl, one_mul] at hs
    unfold spin at hs
    rw [signedSum_succ]
    split at hs <;> omega

/-- Two consecutive expansion lengths stay within a single depth-d block. -/
lemma L_iter_step (d m : ℕ) :
    L^[d] m < L^[d] (m+1) ∧ L^[d] (m+1) ≤ L^[d] m + 2^d := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    have hx : L (m+1) = L m + a (m+1) := by simp [L, seq_succ]
    have h₁ := ih (L m)
    have h₂ := ih (L m + 1)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hx, pow_succ]
    rcases a_one_or_two (by omega : 0 < m+1) with h | h
    · rw [h]
      omega
    · rw [h, show L m + 2 = L m + 1 + 1 by rfl]
      omega

lemma L_iter_zero (d : ℕ) : L^[d] 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, show L 0 = 0 by rfl, ih]

lemma expansion_cover (d b : ℕ) :
    ∃ m : ℕ, b ≤ L^[d] m ∧ L^[d] m ≤ b + 2 ^ d := by
  induction b with
  | zero =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [L_iter_zero]
    exact Nat.zero_le _
  | succ b ih =>
    obtain ⟨m, hm, hm'⟩ := ih
    by_cases h : L^[d] m = b
    · have hstep := L_iter_step d m
      exact ⟨m+1, by omega, by omega⟩
    · exact ⟨m, by omega, by omega⟩

/-- The two incoming phases bound opposite signs at the next expanded endpoint.
    At most `2^d` digits lie between that endpoint and any prescribed cutoff. -/
theorem enough (d : ℕ) (h : Feasible d) :
    OMA.R_OeisA2_density_one_R3_H2_R1_H1_R1.H1 := by
  obtain ⟨p, C, hp, ht⟩ := h
  have hbound (m s : ℕ) (hs : s < 2) :
      151 * spin s * signedSum (L^[d] m) - (L^[d] m : ℤ) ≤ (C : ℤ) := by
    have hs' : s < 2 ^ (d+1) := by
      have hh := Nat.pow_pos (by decide : 0 < 2) (n := d)
      rw [pow_succ]
      omega
    rw [← gain_formula d m s hs]
    exact (gain_le p (fun x hx => (hp x hx).1) ht (seq m)
      (seq_mem_one_or_two m) s hs').trans (hp s hs').2
  intro k hk
  refine ⟨C + 152 * 2^d, ?_⟩
  intro b
  change ((k : ℤ) + 1) * |signedSum b| ≤ (b : ℤ) + ((C + 152 * 2^d : ℕ) : ℤ)
  obtain ⟨m, hm, hm'⟩ := expansion_cover d b
  have hg := signedSum_gap hm
  have hpos := hbound m 0 (by decide)
  have hneg := hbound m 1 (by decide)
  rw [show spin 0 = 1 by rfl, mul_one] at hpos
  rw [show spin 1 = -1 by rfl, mul_neg_one, neg_mul] at hneg
  apply le_trans (mul_le_mul_of_nonneg_right
    (by omega : (k : ℤ) + 1 ≤ 151) (abs_nonneg _))
  rcases le_total 0 (signedSum b) with h | h
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_nonpos h]
    omega

end SignBound


theorem OMA.solution : OMA.R_OeisA2_density_one_R3_H2_R1_H1_R1.H1 :=
  SignBound.enough 21 SignBound.finiteProof
