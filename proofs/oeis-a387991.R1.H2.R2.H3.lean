import OMAReductions.R_oeis_a387991_R1_H2_R2

-- Step oeis-a387991.R1.H2.R2.H3
-- Polynomial multiplication counts triples in base 2^35.
-- A bit test of a padded coefficient detects the presence of a sum.
namespace BitCover
def isP (n : ℕ) : Bool :=
  if n ≤ 109 then decide (Nat.Prime n) else decide (n.gcd (Nat.factorial 109) = 1)

theorem isP_iff (n : ℕ) (hn : n < 12000) : isP n = true ↔ Nat.Prime n := by
  unfold isP
  split
  · exact decide_eq_true_iff
  rw [decide_eq_true_iff]
  constructor
  · intro h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hs hdn
    have r : Nat.sqrt n ≤ 109 := by
      by_contra! h'
      have c := Nat.mul_self_le_mul_self (show 110 ≤ Nat.sqrt n by omega)
      have t := Nat.sqrt_le n
      omega
    have dvd : d ∣ Nat.gcd n (Nat.factorial 109) :=
      Nat.dvd_gcd hdn (Nat.dvd_factorial (by omega) (hs.trans r))
    rw [h] at dvd
    have := Nat.eq_one_of_dvd_one dvd
    omega
  · intro h
    exact h.coprime_factorial_of_lt (by omega)

def weights (n : ℕ) :=
  ((List.range n).filter fun p => decide (Nat.Prime p)).map
    fun p => (Nat.count Nat.Prime p + 1)*p

def scanW (n len k : ℕ) : ℕ × List ℕ :=
  (List.range' n len).foldl (fun s i =>
    if isP i then (s.1 + 1, (s.1+1)*i :: s.2) else s) (k, [])

theorem scan_succ (n m k : ℕ) :
    scanW n (m+1) k =
      let s := scanW n m k
      if isP (n+m) then (s.1 + 1, (s.1+1)*(n+m) :: s.2) else s := by
  simp only [scanW, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.one_mul]

theorem scan_ok (n m : ℕ) (h : n + m ≤ 12000) :
    let s := scanW n m (Nat.count Nat.Prime n)
    Nat.count Nat.Prime (n+m) = s.1 ∧
    weights (n+m) = weights n ++ s.2.reverse := by
  induction m with
  | zero => simp [scanW]
  | succ m ih =>
    obtain ⟨ihc,ihw⟩ := ih (by omega)
    rw [scan_succ, ← Nat.add_assoc, Nat.count_succ]
    have w : weights (n + m + 1) = weights (n + m) ++
        (if Nat.Prime (n+m) then [(Nat.count Nat.Prime (n+m) + 1)*(n+m)] else []) := by
      simp only [weights, List.range_succ, List.filter_append, List.map_append]
      by_cases hp : Nat.Prime (n+m) <;> simp [hp]
    rw [w, ihc, ihw]
    by_cases hp : Nat.Prime (n+m)
    · simp [hp, (isP_iff (n+m) (by omega)).2 hp]
    · have hq : isP (n+m) = false := Bool.eq_false_iff.mpr (mt (isP_iff (n+m) (by omega)).1 hp)
      simp [hp, hq]

theorem extend (n m k k' : ℕ) (as bs : List ℕ)
    (lt : n+m ≤ 12000)
    (h : Nat.count Nat.Prime n = k ∧ weights n = as)
    (e : scanW n m k = (k',bs)) :
    Nat.count Nat.Prime (n+m) = k' ∧ weights (n+m) = as ++ bs.reverse := by
  have t := scan_ok n m lt
  rw [h.1, e, h.2] at t
  exact t

theorem prefix0 : Nat.count Nat.Prime 0 = 0 ∧ weights 0 = [] := by
  simp [weights]

def base : ℕ := 34359738368
def u (i : ℕ) := (1 : ℕ) <<< (35*i)
theorem upow (i : ℕ) : u i = base ^ i := by
  rw [u, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]
  rfl
theorem uadd (i j : ℕ) : u (i+j) = u i * u j := by rw [upow, upow, upow, Nat.pow_add]
theorem ubits (i : ℕ) : u i = 2^(35*i) := by rw [u, Nat.shiftLeft_eq, Nat.one_mul]
theorem u_dvd {i j : ℕ} (h : i ≤ j) : u i ∣ u j := by rw [upow, upow]; exact Nat.pow_dvd_pow _ h
theorem u_pos (i : ℕ) : 0 < u i := by rw [upow]; exact Nat.pow_pos (by decide : 0 < base)

def poly (l : List ℕ) := l.foldr (fun w z => u w + z) 0
def step (l : List ℕ) (s : ℕ) := l.foldr (fun w z => (s <<< w) ||| z) 0

def Bound (x s k : ℕ) : Prop :=
  ∀ i : ℕ, s.testBit i = false → x % u (i+1) * base ≤ k * u i

theorem single : Bound 1 1 1 := by
  intro i hi
  cases i with
  | zero => contradiction
  | succ i =>
    have h := u_pos i
    rw [uadd i 1, Nat.one_mul]
    change _ ≤ u i * base
    exact Nat.mul_le_mul_right _ ((Nat.mod_le _ _).trans h)

theorem shiftBound {x s k : ℕ} (h : Bound x s k) (w : ℕ) :
    Bound (u w * x) (s <<< w) k := by
  intro i hi
  by_cases hw : w ≤ i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hw
    rw [Nat.testBit_shiftLeft, decide_eq_true hw, Bool.true_and, Nat.add_sub_cancel_left] at hi
    rw [Nat.add_assoc, uadd w, Nat.mul_mod_mul_left, uadd w, mul_assoc,
        mul_left_comm k]
    exact Nat.mul_le_mul_left _ (h j hi)
  · have hd : u (i+1) ∣ u w * x := dvd_mul_of_dvd_left (u_dvd (by omega)) _
    rw [Nat.mod_eq_zero_of_dvd hd, Nat.zero_mul]
    exact Nat.zero_le _

theorem plusBound {a b s t k m : ℕ} (ha : Bound a s k) (hb : Bound b t m) :
    Bound (a+b) (s ||| t) (k+m) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hi
  rw [Nat.add_mod, add_mul]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _))
  rw [add_mul]
  exact Nat.add_le_add (ha i hi.1) (hb i hi.2)

theorem stepBound {x s k : ℕ} (h : Bound x s k) (l : List ℕ) :
    Bound (poly l * x) (step l s) (l.length*k) := by
  induction l with
  | nil => simp [poly, Bound]
  | cons w l ih =>
    change Bound ((u w + poly l)*x) ((s <<< w) ||| step l s) ((l.length+1)*k)
    rw [add_mul, add_mul, one_mul, add_comm (l.length*k)]
    exact plusBound (shiftBound h w) ih
theorem calcAux1 : ∀ x y : ℕ, x * 34359738367 + 1 = y →
        x * 34359738367 + y * 34359738367 + 1 = y * 34359738368 := by
  intro x y he
  rw [add_right_comm, he, add_comm, ← Nat.mul_succ]

theorem calcAux2 : ∀ x y : ℕ, x * 34359738367 + 1 = y → x < y := by intros; omega

theorem calcAux3 : ∀ x y z : ℕ, x * 34359738367 + 1 = y →
    z * 34359738367 + 1 = y * 34359738368 → z = x + y := by intros; omega

theorem calcAux4 : ∀ r m t : ℕ, 0 < t → r * 34359738368 ≤ 8920679016 * t →
        m * 34359738367 + 1 = t * 34359738368 →
        r + m * 17179869183 < t * 17179869184 := by intros; omega


def ones (i : ℕ) := (u i - 1) / (base - 1)
set_option maxRecDepth 8192 in
theorem series (i : ℕ) :
    ones i * (base-1) + 1 = u i ∧ ones i < u i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have t : (ones i + u i) * (base-1) + 1 = u (i+1) := by
      rw [uadd, add_mul]
      change _ = u i * base
      have h := ih.1
      exact calcAux1 _ _ h
    have e : ones (i+1) = ones i + u i := by
      change (u (i+1) - 1) / (base-1) = _
      rw [← t, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide : 0 < base-1)]
    rw [e]
    refine ⟨t, ?_⟩
    exact calcAux2 _ _ t

theorem ones_succ (i : ℕ) : ones (i+1) = ones i + u i := by
  have a := (series i).1
  have b := (series (i+1)).1
  rw [uadd] at b
  change _ = u i * base at b
  exact calcAux3 _ _ _ a b

theorem ones_mod {i n : ℕ} (h : i ≤ n) : ones n % u i = ones i := by
  induction n, h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (series i).2
  | succ n hn ih =>
    rw [ones_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd (u_dvd hn), Nat.add_zero,
      ih, Nat.mod_eq_of_lt (series i).2]

theorem ones_bit {i n : ℕ} (h : i < n) :
    (ones n).testBit (35*i) = true := by
  have t := congrArg (fun x : ℕ => x.testBit (35*i)) (ones_mod (show i+1 ≤ n from h))
  rw [ubits (i+1), Nat.testBit_mod_two_pow, decide_eq_true (by omega : 35*i < 35*(i+1)),
    Bool.true_and, ones_succ] at t
  rw [t, Nat.testBit_eq_decide_div_mod_eq]
  have e : (ones i + u i) / u i = 1 :=
    Nat.div_eq_of_lt_le (by rw [one_mul]; omega)
      (by have := (series i).2; omega)
  rw [← ubits, e]
  decide

def mask (n : ℕ) := ones n <<< 34
def padded (x n : ℕ) := x + ones n * 17179869183

set_option maxRecDepth 8192 in

theorem pad_bound (x n i : ℕ) (hi : i < n)
    (small : x % u (i+1) * base ≤ 8920679016 * u i) :
    padded x n % u (i+1) < 2^(35*i+34) := by
  have a := (series (i+1)).1
  rw [uadd] at a
  change _ = u i * base at a
  have h := calcAux4 _ _ _ (u_pos i) small a
  rw [Nat.pow_add, ← ubits]
  have mm : (x + ones n * 17179869183) % u (i+1) =
      (x % u (i+1) + ones (i+1) * 17179869183) % u (i+1) := by
    conv => lhs; rw [Nat.add_mod]
    rw [← Nat.mod_mul_mod (ones n) 17179869183 (u (i+1)), ones_mod (show i + 1 ≤ n from hi)]
    exact Nat.add_mod_mod _ _ _
  unfold padded
  rw [mm]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

theorem mask_test (i n : ℕ) (hi : i < n) :
    (mask n).testBit (35*i+34) = true := by
  unfold mask
  rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel, ones_bit hi,
      decide_eq_true (by omega : 35*i+34 ≥ 34)]
  rfl

theorem cert_sound (x n low : ℕ)
    (cert : ((padded x n &&& mask n) >>> (35*low)) = mask n >>> (35*low))
    (i : ℕ) (lo : low ≤ i) (hi : i < n) :
    ¬ x % u (i+1) * base ≤ 8920679016 * u i := by
  have less : 35*i+34 < 35*(i+1) := by omega
  have off : 35*low ≤ 35*i+34 := by omega
  intro small
  have q := Nat.testBit_lt_two_pow (pad_bound x n i hi small)
  rw [ubits (i+1), Nat.testBit_mod_two_pow, decide_eq_true less, Bool.true_and] at q
  have t := congrArg (fun z : ℕ => z.testBit (35*i+34 - 35*low)) cert
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    Nat.add_sub_of_le off, Nat.testBit_and, q, Bool.false_and, mask_test i n hi] at t
  contradiction

inductive Shape where
  | leaf
  | branch (n : ℕ) (l r : Shape)

def leaves : Shape → ℕ → List ℕ
  | .leaf, o => [o]
  | .branch n a b, o => leaves a o ++ leaves b (o+n)

def encode : Shape → ℕ
  | .leaf => 1
  | .branch n a b => encode a + (encode b <<< (35*n))

theorem poly_app (l r : List ℕ) : poly (l++r) = poly l + poly r := by
  induction l with
  | nil => simp [poly]
  | cons w l ih =>
    change u w + poly (l++r) = (u w + poly l) + poly r
    rw [ih, add_assoc]

theorem eval_code (a : Shape) (o : ℕ) : poly (leaves a o) = encode a <<< (35*o) := by
  induction a generalizing o with
  | leaf => simp [leaves, poly, encode, ubits, Nat.shiftLeft_eq]
  | branch n l r hl hr =>
    rw [leaves, poly_app, hl, hr, encode]
    simp only [Nat.shiftLeft_eq, ← ubits, uadd]
    ring

def splitMul (r x y : ℕ) :=
  (x%r*(y%r) + ((x/r*(y%r) + (x%r)*(y/r))%r)*r)%(r*r)

theorem split_eq (r x y : ℕ) : splitMul r x y = x*y%(r*r) := by
  let c := x/r*(y%r) + (x%r)*(y/r)
  have e : x*y = x%r*(y%r) + c%r*r + (c/r + x/r*(y/r))*(r*r) := by
    calc
      _ = (x%r + r*(x/r)) * (y%r + r*(y/r)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
      _ = x%r*(y%r) + c*r + (x/r*(y/r))*(r*r) := by unfold c; ring
      _ = x%r*(y%r) + (c%r+r*(c/r))*r + (x/r*(y/r))*(r*r) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [e, Nat.add_mul_mod_self_right]
  rfl

def conv (a d r : ℕ) := splitMul r (splitMul r a a) a * d % (r*r)

theorem conv_eq (a d r : ℕ) : conv a d r = d * (a * (a * (a * 1))) % (r*r) := by
  unfold conv
  rw [split_eq, split_eq, Nat.mod_mul_mod, mul_assoc (a*a % (r*r)) a d, Nat.mod_mul_mod]
  congr 1
  ring

def raw (l : List ℕ) :=
  let t := step l (step l (step l 1))
  (t <<< 2) ||| (t <<< 6) ||| (t <<< 15)

def d : ℕ := u 2 + u 6 + u 15
def half : ℕ := u 8388608

theorem raw_bound (l : List ℕ) (h : l.length = 1438) :
    Bound (d * (poly l * (poly l * (poly l * 1)))) (raw l) 8920679016 := by
  have t := stepBound (stepBound (stepBound single l) l) l
  rw [h] at t
  unfold d
  rw [add_mul, add_mul]
  exact plusBound (plusBound (shiftBound t 2) (shiftBound t 6)) (shiftBound t 15)

def Check (a : ℕ) :=
  let x := conv a d half
  ((padded x 16777216 &&& mask 16777216) >>> (35*200001)) =
    mask 16777216 >>> (35*200001)

theorem finish (l : List ℕ) (hl : l.length = 1438) (cert : Check (poly l)) :
    (raw l ||| (2^200001-1)) % (2^(2^24)) = 2^(2^24)-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 2^24
  · rw [decide_eq_true hi, Bool.true_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one]
    by_cases lo : i < 200001
    · rw [decide_eq_true lo, Bool.or_true]
    · have hbit : (raw l).testBit i = true := by
        apply Bool.eq_true_of_not_eq_false
        intro h
        have noCarry := raw_bound l hl i h
        apply cert_sound (conv (poly l) d half) 16777216 200001 cert i (by omega) hi
        have div : u (i+1) ∣ half * half := by
          unfold half
          rw [← uadd]
          apply u_dvd
          exact hi
        rw [conv_eq, Nat.mod_mod_of_dvd _ div]
        exact noCarry
      rw [hbit, Bool.true_or]
  · rw [decide_eq_false hi, Bool.false_and]
def block300 : List ℕ := [18166,17263,16860,16343,15718,15333,14728,14135,13554,12773,12428,11883,11450,11123,10704,9917,9154,8865,8492,8213,7602,7339,6920,6513,6194,5809,5436,5215,4726,4521,4192,3937,3390,3161,2996,2781,2626,2425,2136,1909,1738,1533,1420,1273,1098,1003,848,705,602,533,444,341,290,207,152,119,78,55,28,15,6,2]
def partialW300 := [] ++ block300.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part300 : scanW 0 300 0 = (62,block300) := by decide +kernel
theorem prefix300 : Nat.count Nat.Prime 300 = 62 ∧ weights 300 = partialW300 :=
  extend 0 300 0 62 [] block300 (by decide) prefix0 part300

def block600 : List ℕ := [65291,64044,62809,61162,59955,59176,57989,56814,55247,54100,51777,51058,49373,48288,47405,46154,45291,44068,42497,41670,41029,40216,39063,38098,37315,36372,35773,34522,33939,32720,31679,30966,29953,29108,28425,27602,26791,25848,25063,24430,23943,22916,22177,20922,20345,19904,19341]
def partialW600 := partialW300 ++ block600.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part600 : scanW 300 300 62 = (109,block600) := by decide +kernel
theorem prefix600 : Nat.count Nat.Prime 600 = 109 ∧ weights 600 = partialW600 :=
  extend 300 300 62 109 partialW300 block600 (by decide) prefix300 part600

def block900 : List ℕ := [136598,135099,133912,132427,129450,127991,126836,125391,122494,120205,119088,117689,116582,114351,113260,110783,108606,105901,104584,102735,101438,99883,98076,96809,95290,93783,92032,90043,88326,86375,84692,83271,82106,79981,79080,77707,76346,75231,74356,72565,70566,69721,68656,67377,66110]
def partialW900 := partialW600 ++ block900.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part900 : scanW 600 300 109 = (154,block900) := by decide +kernel
theorem prefix900 : Nat.count Nat.Prime 900 = 154 ∧ weights 900 = partialW900 :=
  extend 600 300 109 154 partialW600 block900 (by decide) prefix600 part900

def block1200 : List ℕ := [233828,231465,229114,226003,223296,220223,218690,213381,211124,208879,206274,204055,201848,200019,198562,196747,192420,190277,188858,186027,184624,181825,179742,178363,175612,174249,172210,170521,167496,165497,163178,161205,159244,157621,154386,152467,150560,148983,146782,144283,142116,140585]
def partialW1200 := partialW900 ++ block1200.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part1200 : scanW 900 300 154 = (196,block1200) := by decide +kernel
theorem prefix1200 : Nat.count Nat.Prime 1200 = 196 ∧ weights 1200 = partialW1200 :=
  extend 900 300 154 196 partialW900 block1200 (by decide) prefix900 part1200

def block1500 : List ℕ := [358261,355334,352893,350932,348505,346554,342743,338488,335643,333730,331363,328092,325291,322954,321075,318752,314207,310578,305201,302060,299373,296698,287959,285336,283585,279698,277539,275812,273667,271110,269401,266864,264753,263062,258095,254796,251111,248662,247029,244600,242183,240174,236597]
def partialW1500 := partialW1200 ++ block1500.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part1500 : scanW 1200 300 196 = (239,block1500) := by decide +kernel
theorem prefix1500 : Nat.count Nat.Prime 1500 = 239 ∧ weights 1500 = partialW1500 :=
  extend 1200 300 196 239 partialW1200 block1500 (by decide) prefix1200 part1500

def block1800 : List ℕ := [497342,494999,492108,488675,481966,478569,475184,471811,467910,463487,461228,456303,451934,449705,446952,438947,436754,434043,430820,423983,419766,416597,414464,411315,408686,406571,403452,400847,395750,393171,389608,387049,383514,380485,377956,374949,370502,367043,362640]
def partialW1800 := partialW1500 ++ block1800.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part1800 : scanW 1500 300 239 = (278,block1800) := by decide +kernel
theorem prefix1800 : Nat.count Nat.Prime 1800 = 278 ∧ weights 1800 = partialW1800 :=
  extend 1500 300 239 278 partialW1500 block1800 (by decide) prefix1500 part1800

def block2100 : List ℕ := [665383,660124,657405,654062,651353,645528,641593,636430,630051,624932,622289,617202,613355,608912,605697,603094,599893,596100,591721,587954,579447,576904,570235,567714,560509,556844,553191,547810,543031,540576,537551,535106,532095,528524,522701,516342,512263,507080,502479]
def partialW2100 := partialW1800 ++ block2100.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part2100 : scanW 1800 300 278 = (317,block2100) := by decide +kernel
theorem prefix2100 : Nat.count Nat.Prime 2100 = 317 ∧ weights 2100 = partialW2100 :=
  extend 1800 300 278 317 partialW1800 block2100 (by decide) prefix1800 part2100

def block2400 : List ℕ := [856443,851908,848095,843582,840493,836704,832221,824950,820499,816756,812327,809294,804885,794984,791987,785574,781913,777580,773259,768274,764653,761712,754085,749162,745587,742684,735151,730290,726103,722584,712533,704486,699725,694332,691543,688114,684051,681280,674047,671298]
def partialW2400 := partialW2100 ++ block2400.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part2400 : scanW 2100 300 317 = (357,block2400) := by decide +kernel
theorem prefix2400 : Nat.count Nat.Prime 2400 = 357 ∧ weights 2400 = partialW2400 :=
  extend 2100 300 317 357 partialW2100 block2400 (by decide) prefix2100 part2400

def block2700 : List ℕ := [1060707,1055656,1051399,1047930,1043687,1038676,1033677,1027918,1023715,1020288,1013801,1005806,998601,994460,988811,980154,976807,969704,958875,954074,950777,945996,941969,936470,930249,921104,909059,905118,900455,895076,888261,883642,879757,872280,867703,863138]
def partialW2700 := partialW2400 ++ block2700.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part2700 : scanW 2400 300 357 = (393,block2700) := by decide +kernel
theorem prefix2700 : Nat.count Nat.Prime 2700 = 393 ∧ weights 2700 = partialW2700 :=
  extend 2400 300 357 393 partialW2400 block2700 (by decide) prefix2400 part2700

def block3000 : List ℕ := [1289570,1274559,1270732,1265201,1259682,1255025,1246136,1238121,1230974,1224689,1219260,1213843,1206766,1200543,1190176,1185655,1180314,1174159,1168844,1164363,1155790,1146427,1142808,1138379,1133146,1129545,1121908,1115101,1106706,1102349,1096400,1089669,1086142,1079443,1074348,1070845,1066558]
def partialW3000 := partialW2700 ++ block3000.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part3000 : scanW 2700 300 393 = (430,block3000) := by decide +kernel
theorem prefix3000 : Nat.count Nat.Prime 3000 = 430 ∧ weights 3000 = partialW3000 :=
  extend 2700 300 393 430 partialW2700 block3000 (by decide) prefix2700 part3000

def block3300 : List ℕ := [1527437,1511202,1502399,1498220,1493127,1488958,1475653,1468776,1463735,1456886,1450959,1442332,1437337,1431450,1422881,1418816,1413861,1399102,1388845,1384836,1377287,1365338,1359603,1354760,1346413,1340718,1332413,1325876,1321095,1311982,1307227,1300752,1293431]
def partialW3300 := partialW3000 ++ block3300.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part3300 : scanW 3000 300 430 = (463,block3300) := by decide +kernel
theorem prefix3300 : Nat.count Nat.Prime 3300 = 463 ∧ weights 3300 = partialW3300 :=
  extend 3000 300 430 463 partialW3000 block3300 (by decide) prefix3000 part3300

def block3600 : List ℕ := [1807279,1798666,1794081,1785500,1775941,1771386,1762859,1756336,1751805,1745302,1739797,1735284,1726847,1720390,1711011,1703608,1689403,1684962,1679555,1675124,1669731,1662418,1651273,1638240,1631953,1620898,1616553,1605548,1601225,1593114,1588807,1579784,1574553,1565570,1561301,1555164,1549973,1543858,1537755,1531664]
def partialW3600 := partialW3300 ++ block3600.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part3600 : scanW 3300 300 463 = (503,block3600) := by decide +kernel
theorem prefix3600 : Nat.count Nat.Prime 3600 = 503 ∧ weights 3600 = partialW3600 :=
  extend 3300 300 463 503 partialW3300 block3600 (by decide) prefix3300 part3600

def block3900 : List ℕ := [2096171,2087978,2081949,2070568,2061355,2056434,2050451,2039156,2030013,2025130,2011787,2004816,1998911,1987754,1978725,1973908,1967003,1951758,1944893,1938040,1930161,1921262,1913417,1907652,1900865,1889978,1884249,1879552,1869749,1857930,1851233,1844548,1836861,1830202,1824565,1817928]
def partialW3900 := partialW3600 ++ block3900.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part3900 : scanW 3600 300 503 = (539,block3900) := by decide +kernel
theorem prefix3900 : Nat.count Nat.Prime 3900 = 539 ∧ weights 3900 = partialW3900 :=
  extend 3600 300 503 539 partialW3600 block3900 (by decide) prefix3600 part3900

def block4200 : List ℕ := [2397598,2383107,2377804,2371363,2359230,2351677,2345272,2340009,2326826,2315935,2308452,2303233,2292398,2284953,2271920,2264509,2259342,2243039,2235676,2230545,2223202,2215871,2209656,2204551,2193950,2177883,2162956,2156821,2146326,2141305,2134112,2128017,2123014,2115851,2109780]
def partialW4200 := partialW3900 ++ block4200.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part4200 : scanW 3900 300 539 = (574,block4200) := by decide +kernel
theorem prefix4200 : Nat.count Nat.Prime 4200 = 574 ∧ weights 4200 = partialW4200 :=
  extend 3900 300 539 574 partialW3900 block4200 (by decide) prefix3900 part4200

def block4500 : List ℕ := [2740730,2730147,2724448,2709041,2700942,2692855,2685988,2677923,2662646,2657021,2645400,2633803,2625818,2610681,2600348,2592415,2583306,2573027,2567504,2557257,2535230,2526221,2518404,2508251,2502806,2492685,2487256,2479499,2469426,2464021,2453980,2448591,2438582,2433209,2425536,2415575]
def partialW4500 := partialW4200 ++ block4500.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part4500 : scanW 4200 300 574 = (610,block4500) := by decide +kernel
theorem prefix4500 : Nat.count Nat.Prime 4500 = 610 ∧ weights 4500 = partialW4500 :=
  extend 4200 300 574 610 partialW4200 block4500 (by decide) prefix4200 part4500

def block4800 : List ℕ := [3100154,3091485,3084116,3078041,3070686,3050519,3040640,3024387,3017102,3008551,3002556,2986405,2974094,2961807,2953336,2942353,2933910,2925479,2919572,2911161,2904014,2898125,2883504,2867669,2859334,2851011,2841460,2826973,2818698,2806733,2800952,2781645,2774666,2768921,2761956,2753777]
def partialW4800 := partialW4500 ++ block4800.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part4800 : scanW 4500 300 610 = (646,block4800) := by decide +kernel
theorem prefix4800 : Nat.count Nat.Prime 4800 = 646 ∧ weights 4800 = partialW4800 :=
  extend 4500 300 610 646 partialW4500 block4800 (by decide) prefix4500 part4800

def block5100 : List ℕ := [3472419,3459160,3449999,3442206,3424943,3414476,3401325,3385502,3379133,3367392,3361039,3352010,3344331,3335324,3326329,3312018,3304385,3298088,3286491,3277562,3267323,3258420,3250847,3244598,3231783,3220304,3211465,3197406,3184681,3175892,3164511,3140150,3126233,3118824,3106247]
def partialW5100 := partialW4800 ++ block5100.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part5100 : scanW 4800 300 646 = (681,block5100) := by decide +kernel
theorem prefix5100 : Nat.count Nat.Prime 5100 = 681 ∧ weights 5100 = partialW5100 :=
  extend 4800 300 646 681 partialW4800 block5100 (by decide) prefix4800 part5100

def block5400 : List ℕ := [3844088,3834423,3824770,3815129,3788508,3780329,3765098,3752715,3737536,3728009,3718494,3701981,3695300,3685827,3672178,3650189,3642168,3635545,3627538,3609837,3596324,3585599,3573510,3562819,3554896,3540111,3530842,3506515,3497292,3488081,3478882]
def partialW5400 := partialW5100 ++ block5400.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part5400 : scanW 5100 300 681 = (712,block5400) := by decide +kernel
theorem prefix5400 : Nat.count Nat.Prime 5400 = 712 ∧ weights 5400 = partialW5400 :=
  extend 5100 300 681 712 partialW5100 block5400 (by decide) prefix5100 part5400

def block5700 : List ℕ := [4269750,4261061,4250884,4234743,4221614,4214465,4205832,4198693,4190074,4179981,4172860,4155397,4126158,4113197,4101728,4093215,4083242,4073281,4048692,4040237,4030330,4023351,4009096,4000681,3993726,3975175,3966796,3959871,3950062,3928729,3918960,3912079,3903766,3894027,3880004,3873155,3864882,3855191]
def partialW5700 := partialW5400 ++ block5700.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part5700 : scanW 5400 300 712 = (750,block5700) := by decide +kernel
theorem prefix5700 : Nat.count Nat.Prime 5700 = 750 ∧ weights 5700 = partialW5700 :=
  extend 5400 300 712 750 partialW5400 block5700 (by decide) prefix5400 part5700

def block6000 : List ℕ := [4687821,4677142,4649293,4632420,4617133,4608094,4586631,4576072,4557775,4550346,4536737,4529324,4518831,4509890,4499419,4492032,4481581,4472674,4457655,4447244,4435319,4424934,4414561,4401160,4389297,4380482,4351993,4341708,4334455,4325698,4304901,4294672,4281451]
def partialW6000 := partialW5700 ++ block6000.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part6000 : scanW 5700 300 750 = (783,block6000) := by decide +kernel
theorem prefix6000 : Nat.count Nat.Prime 6000 = 783 ∧ weights 6000 = partialW6000 :=
  extend 5700 300 750 783 partialW5700 block6000 (by decide) prefix5700 part6000

def block6300 : List ℕ := [5158881,5142766,5128309,5117136,5109235,5098082,5086941,5072564,5051719,5039010,5029553,5018488,5005821,4996394,4988585,4963092,4948889,4933102,4920543,4906400,4898669,4884558,4872061,4856396,4842345,4834666,4820647,4809816,4798997,4781870,4771083,4761884,4751119,4738794,4718635,4709488]
def partialW6300 := partialW6000 ++ block6300.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part6300 : scanW 6000 300 783 = (819,block6300) := by decide +kernel
theorem prefix6300 : Nat.count Nat.Prime 6300 = 819 ∧ weights 6300 = partialW6300 :=
  extend 6000 300 783 819 partialW6000 block6300 (by decide) prefix6000 part6300

def block6600 : List ℕ := [5628947,5607012,5597027,5585350,5577081,5565424,5550391,5542146,5532215,5510476,5497203,5465422,5450521,5437320,5427491,5405938,5397813,5372972,5361535,5335098,5322037,5307328,5295963,5284610,5273269,5265252,5253931,5239318,5228025,5215096,5203829,5192574,5181331,5166820]
def partialW6600 := partialW6300 ++ block6600.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part6600 : scanW 6300 300 819 = (853,block6600) := by decide +kernel
theorem prefix6600 : Nat.count Nat.Prime 6600 = 853 ∧ weights 6600 = partialW6600 :=
  extend 6300 300 819 853 partialW6300 block6600 (by decide) prefix6300 part6600

def block6900 : List ℕ := [6119413,6098338,6080835,6072196,6060029,6047874,6026921,6013040,6002691,5994106,5983771,5959428,5943875,5935334,5919813,5911288,5890573,5882070,5854453,5844244,5825373,5809994,5798095,5789664,5774333,5765918,5750619,5738780,5721799,5713422,5701621,5681272,5659245,5642378]
def partialW6900 := partialW6600 ++ block6900.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part6900 : scanW 6600 300 853 = (887,block6900) := by decide +kernel
theorem prefix6900 : Nat.count Nat.Prime 6900 = 887 ∧ weights 6900 = partialW6900 :=
  extend 6600 300 853 887 partialW6600 block6900 (by decide) prefix6600 part6900

def block7200 : List ℕ := [6610367,6597666,6581309,6557644,6543165,6515906,6506951,6494352,6476299,6463730,6434811,6418652,6400699,6380958,6370295,6352408,6338157,6325726,6307901,6297300,6284909,6270734,6258369,6246016,6235465,6223134,6214387,6198508,6189777,6156130,6143879,6133416]
def partialW7200 := partialW6900 ++ block7200.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part7200 : scanW 6900 300 887 = (919,block7200) := by decide +kernel
theorem prefix7200 : Nat.count Nat.Prime 7200 = 919 ∧ weights 7200 = partialW7200 :=
  extend 6900 300 887 919 partialW6900 block7200 (by decide) prefix6900 part7200

def block7500 : List ℕ := [7124050,7107061,7097676,7084507,7073242,7048755,7039408,7026293,7001886,6979397,6966340,6942027,6912122,6887887,6878664,6856355,6847154,6830493,6811988,6802817,6786210,6765907,6730784,6717969,6707018,6694225,6679596,6663137,6650386,6641331,6630440]
def partialW7500 := partialW7200 ++ block7500.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part7500 : scanW 7200 300 919 = (950,block7500) := by decide +kernel
theorem prefix7500 : Nat.count Nat.Prime 7500 = 950 ∧ weights 7500 = partialW7500 :=
  extend 7200 300 919 950 partialW7200 block7500 (by decide) prefix7200 part7500

def block7800 : List ℕ := [7691691,7679954,7642615,7632888,7621199,7601662,7580187,7568540,7554943,7533534,7521923,7506416,7494825,7481294,7465829,7454268,7427179,7413710,7402191,7377128,7355969,7344498,7325315,7315796,7302429,7289074,7277653,7258560,7249081,7231942,7222479,7209196,7197835,7182666,7169419,7156184,7139157]
def partialW7800 := partialW7500 ++ block7800.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part7800 : scanW 7500 300 950 = (987,block7800) := by decide +kernel
theorem prefix7800 : Nat.count Nat.Prime 7800 = 987 ∧ weights 7800 = partialW7800 :=
  extend 7500 300 950 987 partialW7500 block7800 (by decide) prefix7500 part7800

def block8100 : List ℕ := [8238674,8226513,8216392,8202215,8181966,8163767,8149636,8127429,8097170,8083099,8073072,8048951,8010778,7990755,7980796,7960811,7948866,7934927,7919000,7899093,7885198,7859351,7847484,7837615,7825762,7811931,7790176,7770431,7750710,7736947,7723196]
def partialW8100 := partialW7800 ++ block8100.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part8100 : scanW 7800 300 987 = (1018,block8100) := by decide +kernel
theorem prefix8100 : Nat.count Nat.Prime 8100 = 1018 ∧ weights 8100 = partialW8100 :=
  extend 7800 300 987 1018 partialW7800 block8100 (by decide) prefix7800 part8100

def block8400 : List ℕ := [8816839,8806350,8787473,8770712,8756061,8737238,8703805,8682948,8668373,8645474,8633013,8622640,8610193,8587374,8574953,8560468,8531505,8517058,8504689,8494392,8475851,8465570,8447061,8420348,8399833,8383446,8371175,8356864,8334381,8301706,8287457,8273220,8254919]
def partialW8400 := partialW8100 ++ block8400.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part8400 : scanW 8100 300 1018 = (1051,block8400) := by decide +kernel
theorem prefix8400 : Nat.count Nat.Prime 8400 = 1051 ∧ weights 8400 = partialW8400 :=
  extend 8100 300 1018 1051 partialW8100 block8400 (by decide) prefix8100 part8400

def block8700 : List ℕ := [9429716,9414519,9401498,9384161,9371160,9353851,9338714,9312819,9297716,9276175,9265398,9252479,9228848,9209529,9198790,9173089,9155964,9136721,9106838,9094035,9083368,9064201,9049302,9032293,9011060,8966553,8951738,8928479,8915808,8894705,8884166,8869419,8856788]
def partialW8700 := partialW8400 ++ block8700.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part8700 : scanW 8400 300 1051 = (1084,block8700) := by decide +kernel
theorem prefix8700 : Nat.count Nat.Prime 8700 = 1084 ∧ weights 8700 = partialW8700 :=
  extend 8400 300 1051 1084 partialW8400 block8700 (by decide) prefix8400 part8700

def block9000 : List ℕ := [10051883,10011636,10000435,9984782,9962463,9942392,9924563,9911190,9895607,9853444,9837909,9806902,9793615,9782544,9760447,9740578,9729537,9714100,9694279,9683262,9661279,9648088,9617385,9604226,9575773,9558276,9542977,9527690,9514593,9499328,9477553,9462318,9447095]
def partialW9000 := partialW8700 ++ block9000.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part9000 : scanW 8700 300 1084 = (1117,block9000) := by decide +kernel
theorem prefix9000 : Nat.count Nat.Prime 9000 = 1117 ∧ weights 9000 = partialW9000 :=
  extend 8700 300 1084 1117 partialW8700 block9000 (by decide) prefix8700 part9000

def block9300 : List ℕ := [10696243,10675450,10663869,10649996,10617779,10590186,10578655,10555688,10539603,10516678,10500623,10486860,10463993,10447978,10429701,10406896,10393195,10377234,10352221,10338556,10322637,10293170,10277287,10254648,10218509,10200434,10180125,10164332,10153043,10130538,10103573,10092320,10078833,10063118]
def partialW9300 := partialW9000 ++ block9300.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part9300 : scanW 9000 300 1117 = (1151,block9300) := by decide +kernel
theorem prefix9300 : Nat.count Nat.Prime 9300 = 1151 ∧ weights 9300 = partialW9300 :=
  extend 9000 300 1117 1151 partialW9000 block9300 (by decide) prefix9000 part9300

def block9600 : List ℕ := [11351008,11298833,11284554,11265559,11248940,11225259,11203958,11177969,11161416,11137825,11121302,11104791,11090636,11078831,11043630,11031853,11017744,11005977,10984886,10973135,10956732,10935689,10919314,10902951,10877320,10860989,10826142,10809851,10798196,10784235,10758742,10744807,10726272]
def partialW9600 := partialW9300 ++ block9600.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part9600 : scanW 9300 300 1151 = (1184,block9600) := by decide +kernel
theorem prefix9600 : Nat.count Nat.Prime 9600 = 1184 ∧ weights 9600 = partialW9600 :=
  extend 9300 300 1151 1184 partialW9300 block9600 (by decide) prefix9300 part9600

def block9900 : List ℕ := [12062140,12047377,12022878,11998403,11986112,11968965,11944546,11927429,11912748,11888387,11871310,11851827,11827528,11812909,11795886,11771645,11759468,11728047,11711086,11696539,11679600,11655479,11643362,11607309,11588044,11566405,11554338,11525573,11501608,11484813,11460890,11448881,11432124,11417753,11401018,11377185]
def partialW9900 := partialW9600 ++ block9900.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part9900 : scanW 9600 300 1184 = (1220,block9900) := by decide +kernel
theorem prefix9900 : Nat.count Nat.Prime 9900 = 1220 ∧ weights 9900 = partialW9900 :=
  extend 9600 300 1184 1220 partialW9600 block9900 (by decide) prefix9600 part9900

def block10200 : List ℕ := [12761636,12736431,12721250,12701081,12683424,12668273,12648146,12625545,12612916,12595319,12557862,12537823,12522760,12505227,12492658,12467723,12445284,12432745,12415274,12378087,12365584,12321079,12308610,12256817,12239476,12207423,12187666,12165475,12153096,12135829,12106354,12089121]
def partialW10200 := partialW9900 ++ block10200.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part10200 : scanW 9900 300 1220 = (1252,block10200) := by decide +kernel
theorem prefix10200 : Nat.count Nat.Prime 10200 = 1252 ∧ weights 10200 = partialW10200 :=
  extend 9900 300 1220 1252 partialW9900 block10200 (by decide) prefix9900 part10200

def block10500 : List ℕ := [13480716,13454821,13431514,13403103,13387520,13374503,13358934,13322941,13307404,13294425,13248326,13227743,13189368,13163747,13135610,13117653,13102244,13089377,13066386,13045945,13022992,13010163,12984718,12954253,12941460,12926153,12905822,12888021,12870232,12854965,12819642,12794383]
def partialW10500 := partialW10200 ++ block10500.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part10500 : scanW 10200 300 1252 = (1284,block10500) := by decide +kernel
theorem prefix10500 : Nat.count Nat.Prime 10500 = 1284 ∧ weights 10500 = partialW10500 :=
  extend 10200 300 1252 1284 partialW10200 block10500 (by decide) prefix10200 part10500

def block10800 : List ℕ := [14200685,14176746,14155453,14131552,14097183,14068090,14049497,14033532,14014961,13988566,13975245,13941064,13925161,13888434,13872563,13854100,13835649,13809422,13788407,13772592,13743835,13725458,13707093,13691324,13670399,13631430,13610551,13563928,13550823,13519718,13493785]
def partialW10800 := partialW10500 ++ block10800.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part10800 : scanW 10500 300 1284 = (1315,block10800) := by decide +kernel
theorem prefix10800 : Nat.count Nat.Prime 10800 = 1315 ∧ weights 10800 = partialW10800 :=
  extend 10500 300 1284 1315 partialW10500 block10800 (by decide) prefix10500 part10800

def block11100 : List ℕ := [14920085,14900928,14884469,14857282,14843529,14819060,14805323,14780886,14743099,14700008,14675655,14656658,14635007,14616036,14583767,14562170,14537931,14524336,14476243,14457378,14430575,14417036,14398209,14366174,14347381,14333880,14315107,14296346,14272329,14253596]
def partialW11100 := partialW10800 ++ block11100.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part11100 : scanW 10800 300 1315 = (1345,block11100) := by decide +kernel
theorem prefix11100 : Nat.count Nat.Prime 11100 = 1345 ∧ weights 11100 = partialW11100 :=
  extend 10800 300 1315 1345 partialW10800 block11100 (by decide) prefix10800 part11100

def block11400 : List ℕ := [15685024,15665375,15640242,15609637,15576316,15562221,15520730,15498449,15481656,15462137,15434434,15406755,15384556,15365099,15337482,15320777,15301360,15279237,15262562,15216041,15183132,15144835,15128242,15114363,15089672,15075809,15051150,15015719,14988412,14974599,14958098]
def partialW11400 := partialW11100 ++ block11400.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part11400 : scanW 11100 300 1345 = (1376,block11400) := by decide +kernel
theorem prefix11400 : Nat.count Nat.Prime 11400 = 1376 ∧ weights 11400 = partialW11400 :=
  extend 11100 300 1345 1376 partialW11100 block11400 (by decide) prefix11100 part11400

def block11700 : List ℕ := [16425396,16399667,16376762,16359477,16319800,16274567,16246158,16228949,16189412,16172235,16152278,16129547,16078992,16064659,16022530,15999891,15966164,15946339,15926526,15912265,15892472,15864393,15847394,15808307,15791340,15771623,15740894,15712947]
def partialW11700 := partialW11400 ++ block11700.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part11700 : scanW 11400 300 1376 = (1404,block11700) := by decide +kernel
theorem prefix11700 : Nat.count Nat.Prime 11700 = 1404 ∧ weights 11700 = partialW11700 :=
  extend 11400 300 1376 1404 partialW11400 block11700 (by decide) prefix11400 part11700

def block12000 : List ℕ := [17237306,17216697,17190356,17175515,17149206,17128649,17099512,17084709,17064190,17043683,17026044,16994143,16973678,16953225,16927088,16886741,16869186,16823219,16802860,16788189,16770686,16750357,16727208,16706905,16686614,16657857,16637596,16620169,16605570,16545887,16517248,16488633,16474102,16439905]
def partialW12000 := partialW11700 ++ block12000.reverse
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem part12000 : scanW 11700 300 1404 = (1438,block12000) := by decide +kernel
theorem prefix12000 : Nat.count Nat.Prime 12000 = 1438 ∧ weights 12000 = partialW12000 :=
  extend 11700 300 1404 1438 partialW11700 block12000 (by decide) prefix11700 part12000


-- Relative offsets keep intermediate integers small.
def dataTree : Shape :=
  (.branch 3918958 (.branch 872278 (.branch 192418 (.branch 41668 (.branch 8863 (.branch 1907 (.branch 442 (.branch 76 (.branch 13 (.branch 4 .leaf .leaf) (.branch 13 .leaf (.branch 27 .leaf .leaf))) (.branch 129 (.branch 41 .leaf (.branch 33 .leaf .leaf)) (.branch 83 .leaf (.branch 51 .leaf .leaf)))) (.branch 559 (.branch 158 (.branch 89 .leaf .leaf) (.branch 103 .leaf (.branch 143 .leaf .leaf))) (.branch 417 (.branch 95 .leaf (.branch 175 .leaf .leaf)) (.branch 113 .leaf (.branch 205 .leaf .leaf))))) (.branch 2817 (.branch 1087 (.branch 516 (.branch 227 .leaf .leaf) (.branch 201 .leaf (.branch 155 .leaf .leaf))) (.branch 941 (.branch 165 .leaf (.branch 229 .leaf .leaf)) (.branch 255 .leaf (.branch 329 .leaf .leaf)))) (.branch 1787 (.branch 710 (.branch 489 .leaf .leaf) (.branch 373 .leaf (.branch 385 .leaf .leaf))) (.branch 1089 (.branch 407 .leaf (.branch 419 .leaf .leaf)) (.branch 611 .leaf (.branch 279 .leaf .leaf)))))) (.branch 13312 (.branch 5863 (.branch 2585 (.branch 1052 (.branch 289 .leaf .leaf) (.branch 787 .leaf (.branch 419 .leaf .leaf))) (.branch 1323 (.branch 433 .leaf (.branch 545 .leaf .leaf)) (.branch 781 .leaf (.branch 581 .leaf .leaf)))) (.branch 2535 (.branch 990 (.branch 605 .leaf .leaf) (.branch 625 .leaf (.branch 517 .leaf .leaf))) (.branch 2641 (.branch 903 .leaf (.branch 1175 .leaf .leaf)) (.branch 441 .leaf (.branch 577 .leaf .leaf))))) (.branch 8789 (.branch 3671 (.branch 1766 (.branch 739 .leaf .leaf) (.branch 487 .leaf (.branch 633 .leaf .leaf))) (.branch 2577 (.branch 943 .leaf (.branch 811 .leaf .leaf)) (.branch 683 .leaf (.branch 845 .leaf .leaf)))) (.branch 5406 (.branch 2973 (.branch 713 .leaf (.branch 1041 .leaf .leaf)) (.branch 583 .leaf (.branch 1251 .leaf .leaf))) (.branch 2691 (.branch 943 .leaf (.branch 783 .leaf .leaf)) (.branch 1153 .leaf (.branch 813 .leaf .leaf))))))) (.branch 61065 (.branch 26986 (.branch 13577 (.branch 5735 (.branch 2398 (.branch 827 .leaf .leaf) (.branch 1223 .leaf (.branch 863 .leaf .leaf))) (.branch 3653 (.branch 883 .leaf (.branch 1085 .leaf .leaf)) (.branch 719 .leaf (.branch 2323 .leaf .leaf)))) (.branch 5915 (.branch 2742 (.branch 1567 .leaf .leaf) (.branch 1187 .leaf (.branch 779 .leaf .leaf))) (.branch 4129 (.branch 1647 .leaf (.branch 1235 .leaf .leaf)) (.branch 819 .leaf (.branch 1267 .leaf .leaf))))) (.branch 14615 (.branch 6575 (.branch 1910 (.branch 1065 .leaf .leaf) (.branch 1999 .leaf (.branch 1791 .leaf .leaf))) (.branch 3849 (.branch 1115 .leaf (.branch 1361 .leaf .leaf)) (.branch 901 .leaf (.branch 2125 .leaf .leaf)))) (.branch 10512 (.branch 5055 (.branch 1421 .leaf (.branch 1683 .leaf .leaf)) (.branch 1717 .leaf (.branch 1989 .leaf .leaf))) (.branch 4293 (.branch 1507 .leaf (.branch 1519 .leaf .leaf)) (.branch 1807 .leaf (.branch 1555 .leaf .leaf)))))) (.branch 41548 (.branch 19759 (.branch 10525 (.branch 3166 (.branch 1849 .leaf .leaf) (.branch 2705 .leaf (.branch 2177 .leaf .leaf))) (.branch 4429 (.branch 1091 .leaf (.branch 2231 .leaf .leaf)) (.branch 1399 .leaf (.branch 1117 .leaf .leaf)))) (.branch 9933 (.branch 4342 (.branch 2897 .leaf .leaf) (.branch 1155 .leaf (.branch 1459 .leaf .leaf))) (.branch 4171 (.branch 1485 .leaf (.branch 1187 .leaf .leaf)) (.branch 3987 .leaf (.branch 1531 .leaf .leaf))))) (.branch 23213 (.branch 10103 (.branch 4700 (.branch 2499 .leaf .leaf) (.branch 1577 .leaf (.branch 1907 .leaf .leaf))) (.branch 6819 (.branch 3235 .leaf (.branch 1623 .leaf .leaf)) (.branch 1973 .leaf (.branch 2319 .leaf .leaf)))) (.branch 12246 (.branch 6753 (.branch 3025 .leaf (.branch 1689 .leaf .leaf)) (.branch 1363 .leaf (.branch 2751 .leaf .leaf))) (.branch 6285 (.branch 2083 .leaf (.branch 2799 .leaf .leaf)) (.branch 2831 .leaf (.branch 1419 .leaf .leaf)))))))) (.branch 275490 (.branch 128655 (.branch 56242 (.branch 27803 (.branch 11635 (.branch 6142 (.branch 4327 .leaf .leaf) (.branch 1457 .leaf (.branch 1829 .leaf .leaf))) (.branch 7069 (.branch 2219 .leaf (.branch 2605 .leaf .leaf)) (.branch 2257 .leaf (.branch 5309 .leaf .leaf)))) (.branch 13605 (.branch 5780 (.branch 3073 .leaf .leaf) (.branch 3111 .leaf (.branch 2351 .leaf .leaf))) (.branch 8355 (.branch 2769 .leaf (.branch 3577 .leaf .leaf)) (.branch 2417 .leaf (.branch 2429 .leaf .leaf))))) (.branch 28877 (.branch 16091 (.branch 6134 (.branch 2449 .leaf .leaf) (.branch 3299 .leaf (.branch 4967 .leaf .leaf))) (.branch 6357 (.branch 2111 .leaf (.branch 2537 .leaf .leaf)) (.branch 2557 .leaf (.branch 2145 .leaf .leaf)))) (.branch 21834 (.branch 7797 (.branch 2159 .leaf (.branch 3887 .leaf .leaf)) (.branch 2623 .leaf (.branch 8739 .leaf .leaf))) (.branch 11205 (.branch 2687 .leaf (.branch 3141 .leaf .leaf)) (.branch 3629 .leaf (.branch 4545 .leaf .leaf)))))) (.branch 65974 (.branch 29857 (.branch 12655 (.branch 4216 (.branch 1879 .leaf .leaf) (.branch 2801 .leaf (.branch 3271 .leaf .leaf))) (.branch 9013 (.branch 1913 .leaf (.branch 2845 .leaf .leaf)) (.branch 3811 .leaf (.branch 1951 .leaf .leaf)))) (.branch 16111 (.branch 4402 (.branch 1961 .leaf .leaf) (.branch 2927 .leaf (.branch 4379 .leaf .leaf))) (.branch 10913 (.branch 3459 .leaf (.branch 4447 .leaf .leaf)) (.branch 2529 .leaf (.branch 3029 .leaf .leaf))))) (.branch 32717 (.branch 16403 (.branch 6122 (.branch 2559 .leaf .leaf) (.branch 2579 .leaf (.branch 5097 .leaf .leaf))) (.branch 7863 (.branch 3119 .leaf (.branch 2115 .leaf .leaf)) (.branch 3149 .leaf (.branch 2133 .leaf .leaf)))) (.branch 27186 (.branch 14277 (.branch 4217 .leaf (.branch 6837 .leaf .leaf)) (.branch 2711 .leaf (.branch 2193 .leaf .leaf))) (.branch 9351 (.branch 2753 .leaf (.branch 2229 .leaf .leaf)) (.branch 4925 .leaf (.branch 2259 .leaf .leaf))))))) (.branch 189495 (.branch 88934 (.branch 44353 (.branch 20765 (.branch 7274 (.branch 3901 .leaf .leaf) (.branch 3385 .leaf (.branch 3397 .leaf .leaf))) (.branch 8667 (.branch 3433 .leaf (.branch 2891 .leaf .leaf)) (.branch 5137 .leaf (.branch 4601 .leaf .leaf)))) (.branch 22843 (.branch 10438 (.branch 4079 .leaf .leaf) (.branch 5823 .leaf (.branch 3571 .leaf .leaf))) (.branch 7925 (.branch 2445 .leaf (.branch 3025 .leaf .leaf)) (.branch 4779 .leaf (.branch 5381 .leaf .leaf))))) (.branch 48853 (.branch 22603 (.branch 10870 (.branch 3665 .leaf .leaf) (.branch 2521 .leaf (.branch 6669 .leaf .leaf))) (.branch 16653 (.branch 8507 .leaf (.branch 3767 .leaf .leaf)) (.branch 3793 .leaf (.branch 3201 .leaf .leaf)))) (.branch 24354 (.branch 11505 (.branch 3215 .leaf (.branch 4443 .leaf .leaf)) (.branch 5087 .leaf (.branch 2643 .leaf .leaf))) (.branch 15477 (.branch 6379 .leaf (.branch 5163 .leaf .leaf)) (.branch 5825 .leaf (.branch 2709 .leaf .leaf)))))) (.branch 107248 (.branch 47081 (.branch 23875 (.branch 7978 (.branch 2719 .leaf .leaf) (.branch 5915 .leaf (.branch 2749 .leaf .leaf))) (.branch 10263 (.branch 2771 .leaf (.branch 4063 .leaf .leaf)) (.branch 2789 .leaf (.branch 5393 .leaf .leaf)))) (.branch 30665 (.branch 18098 (.branch 8047 .leaf .leaf) (.branch 3519 .leaf (.branch 4187 .leaf .leaf))) (.branch 14011 (.branch 7533 .leaf (.branch 2903 .leaf .leaf)) (.branch 4923 .leaf (.branch 7627 .leaf .leaf))))) (.branch 52103 (.branch 20921 (.branch 8606 (.branch 3621 .leaf .leaf) (.branch 4321 .leaf (.branch 4333 .leaf .leaf))) (.branch 19311 (.branch 6413 .leaf (.branch 2997 .leaf .leaf)) (.branch 4409 .leaf (.branch 3033 .leaf .leaf)))) (.branch 26826 (.branch 15465 (.branch 3743 .leaf (.branch 4451 .leaf .leaf)) (.branch 4483 .leaf (.branch 3789 .leaf .leaf))) (.branch 12861 (.branch 4513 .leaf (.branch 3813 .leaf .leaf)) (.branch 6695 .leaf (.branch 4565 .leaf .leaf))))))))) (.branch 1237500 (.branch 559170 (.branch 257265 (.branch 133526 (.branch 69689 (.branch 28175 (.branch 11362 (.branch 7477 .leaf .leaf) (.branch 4619 .leaf (.branch 6815 .leaf .leaf))) (.branch 20649 (.branch 4663 .leaf (.branch 3941 .leaf .leaf)) (.branch 9145 .leaf (.branch 6221 .leaf .leaf)))) (.branch 27735 (.branch 8808 (.branch 4027 .leaf .leaf) (.branch 3297 .leaf (.branch 4801 .leaf .leaf))) (.branch 19107 (.branch 7103 .leaf (.branch 3347 .leaf .leaf)) (.branch 5649 .leaf (.branch 4141 .leaf .leaf))))) (.branch 54901 (.branch 27871 (.branch 14482 (.branch 7995 .leaf .leaf) (.branch 3427 .leaf (.branch 4203 .leaf .leaf))) (.branch 14253 (.branch 4999 .leaf (.branch 5011 .leaf .leaf)) (.branch 3469 .leaf (.branch 4257 .leaf .leaf)))) (.branch 28962 (.branch 13641 (.branch 5851 .leaf (.branch 4287 .leaf .leaf)) (.branch 5095 .leaf (.branch 6699 .leaf .leaf))) (.branch 17037 (.branch 6731 .leaf (.branch 5949 .leaf .leaf)) (.branch 8395 .leaf (.branch 6807 .leaf .leaf)))))) (.branch 135656 (.branch 60631 (.branch 26245 (.branch 8834 (.branch 3601 .leaf .leaf) (.branch 4429 .leaf (.branch 3619 .leaf .leaf))) (.branch 18369 (.branch 8573 .leaf (.branch 4481 .leaf .leaf)) (.branch 6155 .leaf (.branch 5341 .leaf .leaf)))) (.branch 34513 (.branch 16590 (.branch 10367 .leaf .leaf) (.branch 7077 .leaf (.branch 5417 .leaf .leaf))) (.branch 21447 (.branch 6285 .leaf (.branch 7147 .leaf .leaf)) (.branch 8889 .leaf (.branch 4657 .leaf .leaf))))) (.branch 75517 (.branch 35551 (.branch 9358 (.branch 5531 .leaf .leaf) (.branch 15011 .leaf (.branch 3861 .leaf .leaf))) (.branch 20343 (.branch 6475 .leaf (.branch 4755 .leaf .leaf)) (.branch 4781 .leaf (.branch 6537 .leaf .leaf)))) (.branch 44118 (.branch 18885 (.branch 5695 .leaf (.branch 8347 .leaf .leaf)) (.branch 5735 .leaf (.branch 11949 .leaf .leaf))) (.branch 29025 (.branch 4009 .leaf (.branch 10257 .leaf .leaf)) (.branch 4955 .leaf (.branch 4065 .leaf .leaf))))))) (.branch 320355 (.branch 148334 (.branch 70949 (.branch 32285 (.branch 10882 (.branch 5887 .leaf .leaf) (.branch 8627 .leaf (.branch 5927 .leaf .leaf))) (.branch 25223 (.branch 5041 .leaf (.branch 6877 .leaf .leaf)) (.branch 4169 .leaf (.branch 5093 .leaf .leaf)))) (.branch 41459 (.branch 25038 (.branch 8803 .leaf .leaf) (.branch 4227 .leaf (.branch 6091 .leaf .leaf))) (.branch 17443 (.branch 6115 .leaf (.branch 5191 .leaf .leaf)) (.branch 4269 .leaf (.branch 8983 .leaf .leaf))))) (.branch 89947 (.branch 36769 (.branch 13330 (.branch 9023 .leaf .leaf) (.branch 8111 .leaf (.branch 4323 .leaf .leaf))) (.branch 21687 (.branch 4345 .leaf (.branch 11055 .leaf .leaf)) (.branch 13033 .leaf (.branch 11145 .leaf .leaf)))) (.branch 41280 (.branch 15231 (.branch 5393 .leaf (.branch 4431 .leaf .leaf)) (.branch 4441 .leaf (.branch 14205 .leaf .leaf))) (.branch 24273 (.branch 9379 .leaf (.branch 6457 .leaf .leaf)) (.branch 4513 .leaf (.branch 5505 .leaf .leaf)))))) (.branch 161612 (.branch 78397 (.branch 33695 (.branch 11054 (.branch 4531 .leaf .leaf) (.branch 8527 .leaf (.branch 4555 .leaf .leaf))) (.branch 21779 (.branch 8581 .leaf (.branch 4585 .leaf .leaf)) (.branch 10649 .leaf (.branch 6637 .leaf .leaf)))) (.branch 39547 (.branch 14346 (.branch 6659 .leaf .leaf) (.branch 6685 .leaf (.branch 6697 .leaf .leaf))) (.branch 20229 (.branch 9803 .leaf (.branch 4697 .leaf .leaf)) (.branch 10887 .leaf (.branch 6787 .leaf .leaf))))) (.branch 91399 (.branch 38341 (.branch 16744 (.branch 7845 .leaf .leaf) (.branch 7879 .leaf (.branch 6853 .leaf .leaf))) (.branch 26967 (.branch 15245 .leaf (.branch 6905 .leaf .leaf)) (.branch 9029 .leaf (.branch 11157 .leaf .leaf)))) (.branch 51618 (.branch 25197 (.branch 6971 .leaf (.branch 13343 .leaf .leaf)) (.branch 9143 .leaf (.branch 11295 .leaf .leaf))) (.branch 25515 (.branch 4921 .leaf (.branch 9213 .leaf .leaf)) (.branch 6029 .leaf (.branch 8193 .leaf .leaf)))))))) (.branch 824130 (.branch 382905 (.branch 182618 (.branch 94771 (.branch 31525 (.branch 13234 (.branch 6071 .leaf .leaf) (.branch 5003 .leaf (.branch 6095 .leaf .leaf))) (.branch 21651 (.branch 5021 .leaf (.branch 10495 .leaf .leaf)) (.branch 14927 .leaf (.branch 16067 .leaf .leaf)))) (.branch 31125 (.branch 11320 (.branch 5105 .leaf .leaf) (.branch 7331 .leaf (.branch 7343 .leaf .leaf))) (.branch 28833 (.branch 7363 .leaf (.branch 16303 .leaf .leaf)) (.branch 7411 .leaf (.branch 13033 .leaf .leaf))))) (.branch 90709 (.branch 47611 (.branch 16054 (.branch 10835 .leaf .leaf) (.branch 7483 .leaf (.branch 10891 .leaf .leaf))) (.branch 19221 (.branch 5263 .leaf (.branch 6405 .leaf .leaf)) (.branch 12133 .leaf (.branch 6441 .leaf .leaf)))) (.branch 65484 (.branch 42429 (.branch 14491 .leaf (.branch 17977 .leaf .leaf)) (.branch 7673 .leaf (.branch 5373 .leaf .leaf))) (.branch 20835 (.branch 5389 .leaf (.branch 10041 .leaf .leaf)) (.branch 10073 .leaf (.branch 7757 .leaf .leaf)))))) (.branch 216356 (.branch 107663 (.branch 42545 (.branch 15566 (.branch 10121 .leaf .leaf) (.branch 10153 .leaf (.branch 7817 .leaf .leaf))) (.branch 37797 (.branch 22027 .leaf (.branch 10247 .leaf .leaf)) (.branch 10279 .leaf (.branch 9109 .leaf .leaf)))) (.branch 56673 (.branch 25470 (.branch 10333 .leaf .leaf) (.branch 7985 .leaf (.branch 11597 .leaf .leaf))) (.branch 28967 (.branch 5625 .leaf (.branch 15277 .leaf .leaf)) (.branch 6867 .leaf (.branch 8087 .leaf .leaf))))) (.branch 109657 (.branch 52915 (.branch 21106 (.branch 15407 .leaf .leaf) (.branch 10583 .leaf (.branch 13047 .leaf .leaf))) (.branch 19689 (.branch 6965 .leaf (.branch 5745 .leaf .leaf)) (.branch 19307 .leaf (.branch 5781 .leaf .leaf)))) (.branch 64806 (.branch 32313 (.branch 8275 .leaf (.branch 14487 .leaf .leaf)) (.branch 8323 .leaf (.branch 8335 .leaf .leaf))) (.branch 27657 (.branch 14621 .leaf (.branch 5889 .leaf .leaf)) (.branch 8411 .leaf (.branch 5907 .leaf .leaf))))))) (.branch 467415 (.branch 241982 (.branch 116609 (.branch 52495 (.branch 19426 (.branch 8443 .leaf .leaf) (.branch 8471 .leaf (.branch 12287 .leaf .leaf))) (.branch 30697 (.branch 16151 .leaf (.branch 5995 .leaf .leaf)) (.branch 7285 .leaf (.branch 16253 .leaf .leaf)))) (.branch 49635 (.branch 27522 (.branch 20167 .leaf .leaf) (.branch 6075 .leaf (.branch 7369 .leaf .leaf))) (.branch 26079 (.branch 6093 .leaf (.branch 12577 .leaf .leaf)) (.branch 13917 .leaf (.branch 24361 .leaf .leaf))))) (.branch 110599 (.branch 55891 (.branch 21514 (.branch 8789 .leaf .leaf) (.branch 14059 .leaf (.branch 8839 .leaf .leaf))) (.branch 26637 (.branch 12815 .leaf (.branch 6249 .leaf .leaf)) (.branch 8903 .leaf (.branch 10239 .leaf .leaf)))) (.branch 57840 (.branch 25527 (.branch 11597 .leaf (.branch 6297 .leaf .leaf)) (.branch 14311 .leaf (.branch 8995 .leaf .leaf))) (.branch 23061 (.branch 7679 .leaf (.branch 9029 .leaf .leaf)) (.branch 11741 .leaf (.branch 6369 .leaf .leaf)))))) (.branch 248864 (.branch 129517 (.branch 57835 (.branch 23618 (.branch 13151 .leaf .leaf) (.branch 17263 .leaf (.branch 7793 .leaf .leaf))) (.branch 28921 (.branch 13259 .leaf (.branch 6463 .leaf .leaf)) (.branch 9211 .leaf (.branch 9223 .leaf .leaf)))) (.branch 54757 (.branch 24054 (.branch 9269 .leaf .leaf) (.branch 7923 .leaf (.branch 10691 .leaf .leaf))) (.branch 41939 (.branch 10725 .leaf (.branch 13513 .leaf .leaf)) (.branch 8007 .leaf (.branch 6623 .leaf .leaf))))) (.branch 138319 (.branch 68305 (.branch 35638 (.branch 21989 .leaf .leaf) (.branch 9473 .leaf (.branch 6681 .leaf .leaf))) (.branch 34221 (.branch 9515 .leaf (.branch 9527 .leaf .leaf)) (.branch 12383 .leaf (.branch 15231 .leaf .leaf)))) (.branch 76374 (.branch 45915 (.branch 26621 .leaf (.branch 9641 .leaf .leaf)) (.branch 9665 .leaf (.branch 11103 .leaf .leaf))) (.branch 29145 (.branch 8273 .leaf (.branch 6849 .leaf .leaf)) (.branch 9739 .leaf (.branch 8313 .leaf .leaf)))))))))) (.branch 5434891 (.branch 2365949 (.branch 1110593 (.branch 528284 (.branch 271114 (.branch 121277 (.branch 56215 (.branch 31102 (.branch 9769 .leaf .leaf) (.branch 9809 .leaf (.branch 6925 .leaf .leaf))) (.branch 33921 (.branch 18551 .leaf (.branch 6955 .leaf .leaf)) (.branch 14255 .leaf (.branch 6979 .leaf .leaf)))) (.branch 61491 (.branch 33044 (.branch 8455 .leaf .leaf) (.branch 9961 .leaf (.branch 9973 .leaf .leaf))) (.branch 53669 (.branch 11469 .leaf (.branch 12961 .leaf .leaf)) (.branch 17463 .leaf (.branch 7121 .leaf .leaf))))) (.branch 114827 (.branch 44669 (.branch 15758 (.branch 8619 .leaf .leaf) (.branch 8633 .leaf (.branch 7149 .leaf .leaf))) (.branch 35007 (.branch 16141 .leaf (.branch 10177 .leaf .leaf)) (.branch 11701 .leaf (.branch 13221 .leaf .leaf)))) (.branch 75581 (.branch 29554 (.branch 20797 .leaf .leaf) (.branch 7253 .leaf (.branch 10285 .leaf .leaf))) (.branch 34079 (.branch 8815 .leaf (.branch 11863 .leaf .leaf)) (.branch 10373 .leaf (.branch 10385 .leaf .leaf)))))) (.branch 291550 (.branch 110531 (.branch 52175 (.branch 25430 (.branch 10411 .leaf .leaf) (.branch 8907 .leaf (.branch 10451 .leaf .leaf))) (.branch 29905 (.branch 10471 .leaf (.branch 8941 .leaf .leaf)) (.branch 7413 .leaf (.branch 13609 .leaf .leaf)))) (.branch 74645 (.branch 28856 (.branch 18297 .leaf .leaf) (.branch 21463 .leaf (.branch 9039 .leaf .leaf))) (.branch 55401 (.branch 16873 .leaf (.branch 27849 .leaf .leaf)) (.branch 21667 .leaf (.branch 9147 .leaf .leaf))))) (.branch 133267 (.branch 60203 (.branch 23090 (.branch 12325 .leaf .leaf) (.branch 9199 .leaf (.branch 10787 .leaf .leaf))) (.branch 35669 (.branch 10819 .leaf (.branch 10831 .leaf .leaf)) (.branch 7679 .leaf (.branch 14051 .leaf .leaf)))) (.branch 76828 (.branch 34339 (.branch 12497 .leaf (.branch 14111 .leaf .leaf)) (.branch 14143 .leaf (.branch 12559 .leaf .leaf))) (.branch 47505 (.branch 14203 .leaf (.branch 25493 .leaf .leaf)) (.branch 9427 .leaf (.branch 12667 .leaf .leaf))))))) (.branch 612825 (.branch 266410 (.branch 137267 (.branch 68529 (.branch 22166 (.branch 9457 .leaf .leaf) (.branch 20845 .leaf (.branch 14377 .leaf .leaf))) (.branch 30227 (.branch 11153 .leaf (.branch 7901 .leaf .leaf)) (.branch 14457 .leaf (.branch 16115 .leaf .leaf)))) (.branch 61205 (.branch 25754 (.branch 14511 .leaf .leaf) (.branch 11255 .leaf (.branch 11267 .leaf .leaf))) (.branch 37227 (.branch 11293 .leaf (.branch 14613 .leaf .leaf)) (.branch 8017 .leaf (.branch 11341 .leaf .leaf))))) (.branch 169459 (.branch 77009 (.branch 26074 (.branch 11365 .leaf .leaf) (.branch 13061 .leaf (.branch 26437 .leaf .leaf))) (.branch 54519 (.branch 24841 .leaf (.branch 8125 .leaf .leaf)) (.branch 9829 .leaf (.branch 13201 .leaf .leaf)))) (.branch 100002 (.branch 66793 (.branch 31781 .leaf (.branch 13273 .leaf .leaf)) (.branch 9931 .leaf (.branch 8245 .leaf .leaf))) (.branch 31603 (.branch 11657 .leaf (.branch 8269 .leaf .leaf)) (.branch 9985 .leaf (.branch 21935 .leaf .leaf)))))) (.branch 317050 (.branch 155717 (.branch 79421 (.branch 38894 (.branch 16867 .leaf .leaf) (.branch 20349 .leaf (.branch 11801 .leaf .leaf))) (.branch 44119 (.branch 16981 .leaf (.branch 11839 .leaf .leaf)) (.branch 8415 .leaf (.branch 15331 .leaf .leaf)))) (.branch 83975 (.branch 27278 (.branch 11899 .leaf .leaf) (.branch 18871 .leaf (.branch 10209 .leaf .leaf))) (.branch 37743 (.branch 8503 .leaf (.branch 20715 .leaf .leaf)) (.branch 15521 .leaf (.branch 8541 .leaf .leaf))))) (.branch 159985 (.branch 67493 (.branch 34678 (.branch 24343 .leaf .leaf) (.branch 8585 .leaf (.branch 10349 .leaf .leaf))) (.branch 45275 (.branch 20953 .leaf (.branch 12155 .leaf .leaf)) (.branch 8639 .leaf (.branch 17503 .leaf .leaf)))) (.branch 94974 (.branch 36717 (.branch 14003 .leaf (.branch 10463 .leaf .leaf)) (.branch 33647 .leaf (.branch 8731 .leaf .leaf))) (.branch 31629 (.branch 8747 .leaf (.branch 12331 .leaf .leaf)) (.branch 12353 .leaf (.branch 12365 .leaf .leaf)))))))) (.branch 1452038 (.branch 754499 (.branch 356422 (.branch 178821 (.branch 67499 (.branch 22992 (.branch 12391 .leaf .leaf) (.branch 17825 .leaf (.branch 12431 .leaf .leaf))) (.branch 48291 (.branch 17887 .leaf (.branch 10663 .leaf .leaf)) (.branch 17953 .leaf (.branch 16159 .leaf .leaf)))) (.branch 79435 (.branch 30622 (.branch 12569 .leaf .leaf) (.branch 12599 .leaf (.branch 8955 .leaf .leaf))) (.branch 54501 (.branch 14479 .leaf (.branch 23665 .leaf .leaf)) (.branch 12701 .leaf (.branch 20073 .leaf .leaf))))) (.branch 170657 (.branch 65687 (.branch 21806 (.branch 9055 .leaf .leaf) (.branch 16459 .leaf (.branch 14629 .leaf .leaf))) (.branch 58889 (.branch 10951 .leaf (.branch 12815 .leaf .leaf)) (.branch 20303 .leaf (.branch 16607 .leaf .leaf)))) (.branch 100134 (.branch 44367 (.branch 18505 .leaf (.branch 16661 .leaf .leaf)) (.branch 22309 .leaf (.branch 9223 .leaf .leaf))) (.branch 67275 (.branch 29905 .leaf (.branch 24313 .leaf .leaf)) (.branch 22489 .leaf (.branch 24407 .leaf .leaf)))))) (.branch 305090 (.branch 158427 (.branch 67653 (.branch 33834 (.branch 9347 .leaf .leaf) (.branch 11265 .leaf (.branch 13169 .leaf .leaf))) (.branch 49123 (.branch 16989 .leaf (.branch 15107 .leaf .leaf)) (.branch 13235 .leaf (.branch 13247 .leaf .leaf)))) (.branch 60725 (.branch 24644 (.branch 11361 .leaf .leaf) (.branch 9463 .leaf (.branch 17139 .leaf .leaf))) (.branch 43869 (.branch 19093 .leaf (.branch 11421 .leaf .leaf)) (.branch 13367 .leaf (.branch 9519 .leaf .leaf))))) (.branch 177425 (.branch 82681 (.branch 32630 (.branch 11471 .leaf .leaf) (.branch 25063 .leaf (.branch 11519 .leaf .leaf))) (.branch 54115 (.branch 27089 .leaf (.branch 11561 .leaf .leaf)) (.branch 13531 .leaf (.branch 11591 .leaf .leaf)))) (.branch 99276 (.branch 46617 (.branch 11611 .leaf (.branch 21409 .leaf .leaf)) (.branch 11647 .leaf (.branch 21475 .leaf .leaf))) (.branch 58755 (.branch 11689 .leaf (.branch 9727 .leaf .leaf)) (.branch 11737 .leaf (.branch 31505 .leaf .leaf))))))) (.branch 780111 (.branch 390482 (.branch 182053 (.branch 88815 (.branch 33484 (.branch 13763 .leaf .leaf) (.branch 19745 .leaf (.branch 21755 .leaf .leaf))) (.branch 33589 (.branch 11853 .leaf (.branch 9869 .leaf .leaf)) (.branch 25847 .leaf (.branch 13895 .leaf .leaf)))) (.branch 71755 (.branch 29866 (.branch 15927 .leaf .leaf) (.branch 11945 .leaf (.branch 19985 .leaf .leaf))) (.branch 82317 (.branch 20023 .leaf (.branch 38173 .leaf .leaf)) (.branch 10027 .leaf (.branch 14071 .leaf .leaf))))) (.branch 174277 (.branch 88963 (.branch 36338 (.branch 22207 .leaf .leaf) (.branch 18199 .leaf (.branch 20249 .leaf .leaf))) (.branch 38527 (.branch 10121 .leaf (.branch 12161 .leaf .leaf)) (.branch 18301 .leaf (.branch 14237 .leaf .leaf)))) (.branch 118642 (.branch 69469 (.branch 32675 .leaf (.branch 22483 .leaf .leaf)) (.branch 12271 .leaf (.branch 16387 .leaf .leaf))) (.branch 55503 (.branch 26713 .leaf (.branch 18509 .leaf .leaf)) (.branch 18541 .leaf (.branch 10297 .leaf .leaf)))))) (.branch 398750 (.branch 186747 (.branch 93135 (.branch 43410 (.branch 14447 .leaf .leaf) (.branch 14485 .leaf (.branch 12421 .leaf .leaf))) (.branch 35281 (.branch 12447 .leaf (.branch 10373 .leaf .leaf)) (.branch 22899 .leaf (.branch 14575 .leaf .leaf)))) (.branch 102545 (.branch 52256 (.branch 33433 .leaf .leaf) (.branch 14651 .leaf (.branch 16761 .leaf .leaf))) (.branch 63069 (.branch 10489 .leaf (.branch 39949 .leaf .leaf)) (.branch 14747 .leaf (.branch 10539 .leaf .leaf))))) (.branch 220913 (.branch 116485 (.branch 35930 (.branch 12671 .leaf .leaf) (.branch 14815 .leaf (.branch 44507 .leaf .leaf))) (.branch 51075 (.branch 17009 .leaf (.branch 14899 .leaf .leaf)) (.branch 10667 .leaf (.branch 12803 .leaf .leaf)))) (.branch 115758 (.branch 62069 (.branch 19243 .leaf (.branch 17125 .leaf .leaf)) (.branch 10739 .leaf (.branch 19319 .leaf .leaf))) (.branch 45237 (.branch 12919 .leaf (.branch 10777 .leaf .leaf)) (.branch 15103 .leaf (.branch 25895 .leaf .leaf))))))))) (.branch 3572302 (.branch 1678002 (.branch 810481 (.branch 375686 (.branch 173839 (.branch 75865 (.branch 30310 (.branch 17309 .leaf .leaf) (.branch 17337 .leaf (.branch 13021 .leaf .leaf))) (.branch 47837 (.branch 17379 .leaf (.branch 15223 .leaf .leaf)) (.branch 21775 .leaf (.branch 15265 .leaf .leaf)))) (.branch 89695 (.branch 30586 (.branch 15287 .leaf .leaf) (.branch 17497 .leaf (.branch 28453 .leaf .leaf))) (.branch 65877 (.branch 30703 .leaf (.branch 13191 .leaf .leaf)) (.branch 11017 .leaf (.branch 19821 .leaf .leaf))))) (.branch 212855 (.branch 77365 (.branch 30910 (.branch 11041 .leaf .leaf) (.branch 22097 .leaf (.branch 11071 .leaf .leaf))) (.branch 88705 (.branch 31007 .leaf (.branch 15535 .leaf .leaf)) (.branch 15583 .leaf (.branch 13373 .leaf .leaf)))) (.branch 120726 (.branch 58043 (.branch 20071 .leaf (.branch 22319 .leaf .leaf)) (.branch 11201 .leaf (.branch 40247 .leaf .leaf))) (.branch 40455 (.branch 15715 .leaf (.branch 13487 .leaf .leaf)) (.branch 26965 .leaf (.branch 22505 .leaf .leaf)))))) (.branch 425854 (.branch 228863 (.branch 112955 (.branch 36102 (.branch 15793 .leaf .leaf) (.branch 18075 .leaf (.branch 36139 .leaf .leaf))) (.branch 61269 (.branch 15883 .leaf (.branch 29467 .leaf .leaf)) (.branch 13665 .leaf (.branch 25013 .leaf .leaf)))) (.branch 93665 (.branch 36506 (.branch 13701 .leaf .leaf) (.branch 18277 .leaf (.branch 16015 .leaf .leaf))) (.branch 52743 (.branch 13763 .leaf (.branch 16055 .leaf .leaf)) (.branch 16085 .leaf (.branch 22967 .leaf .leaf))))) (.branch 219665 (.branch 106057 (.branch 59810 (.branch 27593 .leaf .leaf) (.branch 13873 .leaf (.branch 11581 .leaf .leaf))) (.branch 62499 (.branch 30029 .leaf (.branch 18535 .leaf .leaf)) (.branch 25493 .leaf (.branch 13961 .leaf .leaf)))) (.branch 125838 (.branch 67469 (.branch 16291 .leaf (.branch 34847 .leaf .leaf)) (.branch 25631 .leaf (.branch 16363 .leaf .leaf))) (.branch 49197 (.branch 21043 .leaf (.branch 16403 .leaf .leaf)) (.branch 21091 .leaf (.branch 11767 .leaf .leaf))))))) (.branch 912693 (.branch 452960 (.branch 217087 (.branch 89449 (.branch 46978 (.branch 11777 .leaf .leaf) (.branch 11805 .leaf (.branch 14155 .leaf .leaf))) (.branch 56667 (.branch 16523 .leaf (.branch 23591 .leaf .leaf)) (.branch 25989 .leaf (.branch 21301 .leaf .leaf)))) (.branch 128245 (.branch 35614 (.branch 16619 .leaf .leaf) (.branch 14279 .leaf (.branch 52175 .leaf .leaf))) (.branch 54939 (.branch 23833 .leaf (.branch 16735 .leaf .leaf)) (.branch 16757 .leaf (.branch 12009 .leaf .leaf))))) (.branch 226273 (.branch 103231 (.branch 40760 (.branch 16795 .leaf .leaf) (.branch 28765 .leaf (.branch 12067 .leaf .leaf))) (.branch 67435 (.branch 19265 .leaf (.branch 36053 .leaf .leaf)) (.branch 24121 .leaf (.branch 16939 .leaf .leaf)))) (.branch 116442 (.branch 60559 (.branch 16961 .leaf (.branch 31421 .leaf .leaf)) (.branch 24241 .leaf (.branch 17023 .leaf .leaf))) (.branch 60859 (.branch 24299 .leaf (.branch 19483 .leaf .leaf)) (.branch 24361 .leaf (.branch 14681 .leaf .leaf)))))) (.branch 500738 (.branch 220929 (.branch 102831 (.branch 41566 (.branch 24419 .leaf .leaf) (.branch 12291 .leaf (.branch 24475 .leaf .leaf))) (.branch 58977 (.branch 14763 .leaf (.branch 26981 .leaf .leaf)) (.branch 29475 .leaf (.branch 17267 .leaf .leaf)))) (.branch 143135 (.branch 41948 (.branch 22191 .leaf .leaf) (.branch 32053 .leaf (.branch 17341 .leaf .leaf))) (.branch 69477 (.branch 12469 .leaf (.branch 44505 .leaf .leaf)) (.branch 37187 .leaf (.branch 17471 .leaf .leaf))))) (.branch 222989 (.branch 92539 (.branch 47374 (.branch 22439 .leaf .leaf) (.branch 12569 .leaf (.branch 17533 .leaf .leaf))) (.branch 75093 (.branch 20039 .leaf (.branch 37457 .leaf .leaf)) (.branch 12629 .leaf (.branch 22601 .leaf .leaf)))) (.branch 126110 (.branch 52977 (.branch 15151 .leaf (.branch 17657 .leaf .leaf)) (.branch 15181 .leaf (.branch 25205 .leaf .leaf))) (.branch 75849 (.branch 25259 .leaf (.branch 35323 .leaf .leaf)) (.branch 17789 .leaf (.branch 17801 .leaf .leaf)))))))) (.branch 2089566 (.branch 1014911 (.branch 476950 (.branch 209457 (.branch 96839 (.branch 28100 (.branch 15307 .leaf .leaf) (.branch 30465 .leaf (.branch 25445 .leaf .leaf))) (.branch 66385 (.branch 22953 .leaf (.branch 20441 .leaf .leaf)) (.branch 12867 .leaf (.branch 15409 .leaf .leaf)))) (.branch 158815 (.branch 53758 (.branch 28137 .leaf .leaf) (.branch 38375 .leaf (.branch 20583 .leaf .leaf))) (.branch 64509 (.branch 12979 .leaf (.branch 15537 .leaf .leaf)) (.branch 15569 .leaf (.branch 13017 .leaf .leaf))))) (.branch 288221 (.branch 116615 (.branch 51718 (.branch 28411 .leaf .leaf) (.branch 25895 .leaf (.branch 13069 .leaf .leaf))) (.branch 90833 (.branch 31105 .leaf (.branch 13105 .leaf .leaf)) (.branch 20879 .leaf (.branch 38969 .leaf .leaf)))) (.branch 118098 (.branch 52511 (.branch 15769 .leaf (.branch 18365 .leaf .leaf)) (.branch 28757 .leaf (.branch 15815 .leaf .leaf))) (.branch 63141 (.branch 26227 .leaf (.branch 18451 .leaf .leaf)) (.branch 15871 .leaf (.branch 36727 .leaf .leaf)))))) (.branch 516314 (.branch 259621 (.branch 108433 (.branch 47502 (.branch 34181 .leaf .leaf) (.branch 26395 .leaf (.branch 18571 .leaf .leaf))) (.branch 82055 (.branch 18593 .leaf (.branch 29093 .leaf .leaf)) (.branch 23901 .leaf (.branch 21293 .leaf .leaf)))) (.branch 133195 (.branch 71644 (.branch 52911 .leaf .leaf) (.branch 24017 .leaf (.branch 18761 .leaf .leaf))) (.branch 64329 (.branch 13501 .leaf (.branch 18793 .leaf .leaf)) (.branch 18827 .leaf (.branch 13539 .leaf .leaf))))) (.branch 285721 (.branch 126389 (.branch 66958 (.branch 18865 .leaf .leaf) (.branch 13595 .leaf (.branch 24239 .leaf .leaf))) (.branch 72891 (.branch 32269 .leaf (.branch 18971 .leaf .leaf)) (.branch 18997 .leaf (.branch 24353 .leaf .leaf)))) (.branch 141370 (.branch 75961 (.branch 37787 .leaf (.branch 24437 .leaf .leaf)) (.branch 24469 .leaf (.branch 13753 .leaf .leaf))) (.branch 73629 (.branch 16459 .leaf (.branch 19157 .leaf .leaf)) (.branch 16501 .leaf (.branch 13813 .leaf .leaf))))))) (.branch 1136559 (.branch 546502 (.branch 285641 (.branch 112523 (.branch 60090 (.branch 35431 .leaf .leaf) (.branch 13863 .leaf (.branch 24691 .leaf .leaf))) (.branch 87799 (.branch 16593 .leaf (.branch 38297 .leaf .leaf)) (.branch 46521 .leaf (.branch 16675 .leaf .leaf)))) (.branch 105395 (.branch 36122 (.branch 19417 .leaf .leaf) (.branch 27617 .leaf (.branch 19457 .leaf .leaf))) (.branch 74901 (.branch 27679 .leaf (.branch 27703 .leaf .leaf)) (.branch 16793 .leaf (.branch 22281 .leaf .leaf))))) (.branch 285173 (.branch 122803 (.branch 47416 (.branch 14095 .leaf .leaf) (.branch 30605 .leaf (.branch 25133 .leaf .leaf))) (.branch 86599 (.branch 27923 .leaf (.branch 27947 .leaf .leaf)) (.branch 19717 .leaf (.branch 16967 .leaf .leaf)))) (.branch 118770 (.branch 64871 (.branch 16999 .leaf (.branch 28079 .leaf .leaf)) (.branch 14261 .leaf (.branch 19813 .leaf .leaf))) (.branch 98495 (.branch 33727 .leaf (.branch 22639 .leaf .leaf)) (.branch 14333 .leaf (.branch 50555 .leaf .leaf)))))) (.branch 574930 (.branch 287627 (.branch 122289 (.branch 37134 (.branch 19957 .leaf .leaf) (.branch 39537 .leaf (.branch 17209 .leaf .leaf))) (.branch 102195 (.branch 45233 .leaf (.branch 39677 .leaf .leaf)) (.branch 22905 .leaf (.branch 25729 .leaf .leaf)))) (.branch 165665 (.branch 48728 (.branch 34197 .leaf .leaf) (.branch 28615 .leaf (.branch 28639 .leaf .leaf))) (.branch 52287 (.branch 14599 .leaf (.branch 17427 .leaf .leaf)) (.branch 28757 .leaf (.branch 20291 .leaf .leaf))))) (.branch 266935 (.branch 96011 (.branch 43478 (.branch 23149 .leaf .leaf) (.branch 17503 .leaf (.branch 14671 .leaf .leaf))) (.branch 103869 (.branch 45967 .leaf (.branch 17555 .leaf .leaf)) (.branch 26137 .leaf (.branch 20453 .leaf .leaf)))) (.branch 134506 (.branch 70047 (.branch 31901 .leaf (.branch 17639 .leaf .leaf)) (.branch 20519 .leaf (.branch 14803 .leaf .leaf))) (.branch 61707 (.branch 20557 .leaf (.branch 26309 .leaf .leaf)) (.branch 26341 .leaf (.branch 20609 .leaf .leaf)))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 24000 in
theorem aligned : leaves dataTree 2 = partialW12000 := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem weightCount : partialW12000.length = 1438 := by decide +kernel

-- One digit per possible sum, with 35 bits per digit.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
theorem verified : Check (encode dataTree <<< (35*2)) := by
  unfold Check
  decide +kernel

theorem doneWeights :
    (raw (weights 12000) ||| (2^200001-1)) % (2^(2^24)) = 2^(2^24)-1 := by
  rw [prefix12000.2]
  apply finish _ weightCount
  rw [← aligned, eval_code]
  exact verified

-- Keep the bound abstract while unfolding the list definition.
theorem transfer (n : ℕ)
    (h : (raw (weights n) ||| (2^200001-1)) % (2^(2^24)) = 2^(2^24)-1) :
  let L := ((List.range n).filter fun p => decide (Nat.Prime p)).map
    fun p => (Nat.count Nat.Prime p + 1)*p
  let step (x : ℕ) := L.foldr (fun w r => (x <<< w) ||| r) 0
  let T := step (step (step 1))
  let cover := (T <<< 2) ||| (T <<< 6) ||| (T <<< 15) ||| (2^200001-1)
  cover % (2^(2^24)) = 2^(2^24)-1 := by
  simpa only [weights, raw, step] using h

end BitCover

theorem OMA.solution : OMA.R_oeis_a387991_R1_H2_R2.H3 := by
  exact BitCover.transfer 12000 BitCover.doneWeights
