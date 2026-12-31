import OMAReductions.R_arxiv_2603_18802_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Adapted from verified finite Shanks field certificate (Apache-2.0).

section ShanksH1
open Classical

private def D (m : ℕ) := m * m + 3 * m + 9

private def Listed (m : ℕ) : Prop := (m : ℤ) ∈
  ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911,
    1259, 1283, 1598, 2389, 7837, 12745, 263135, 506370} : Finset ℤ)

private def SplitAt (m q : ℕ) : Prop := q.Prime ∧ (D m : ZMod q) ≠ 0 ∧
  ∃ x : ZMod q, x ^ 3 = m * x ^ 2 + (m + 3 : ZMod q) * x + 1

private def disc (t s q : ℤ) := t * t * s * s - 4 * s ^ 3 - 4 * t ^ 3 * q - 27 * q * q + 18 * t * s * q

private def Evidence (m p q : ℕ) : Prop :=
  p ≤ 4 * (m + 6) * q ∧ ∃ t s v : ℤ,
    t.natAbs ^ 3 ≤ 27 * q * (m + 6) ^ 2 ∧ s.natAbs ^ 3 ≤ 27 * q * q * (m + 6) ^ 2 ∧
    (t : ZMod p) ^ 3 = 27 * q ∧ 3 * (s : ZMod p) = (t : ZMod p) ^ 2 ∧
    0 < disc t s q ∧ disc t s q = v ^ 2

def block (f : ℕ → Bool) (n : ℕ) : ℕ → ℕ → Bool
  | 0, i => if i < n then f i else true
  | k+1, i => if i < n then block f n k i && block f n k (i+2^k) else true

theorem block_ok {f : ℕ → Bool} {n k i j : ℕ} (h : block f n k i)
    (lo : i ≤ j) (hi : j < i+2^k) (hj : j < n) : f j := by
  induction k generalizing i with
  | zero =>
    have : i = j := by simp at hi; omega
    subst i
    simpa [block,hj] using h
  | succ k ih =>
    rw [block, if_pos (lo.trans_lt hj), Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases a : j < i+2^k
    · exact ih h.1 lo a
    · exact ih h.2 (by omega) (by omega)

def allN (n : ℕ) (f : ℕ → Bool) : Bool := decide (n ≤ 2^24) && block f n 24 0

theorem allN_ok {f : ℕ → Bool} {n j : ℕ} (h : allN n f) (hj : j < n) : f j := by
  simp only [allN, Bool.and_eq_true, decide_eq_true_eq] at h
  exact block_ok h.2 (Nat.zero_le _) (by simpa using hj.trans_le h.1) hj

def period (p : ℕ) (f : ℤ → Bool) (a b r : ℤ) : Bool :=
  let x := a + (r-a) % (p : ℤ)
  allN (((b-x) / (p : ℤ) + 1).toNat) (fun i => f (x + (i : ℤ)*p))

theorem period_ok {p : ℕ} (hp : 0 < p) {f : ℤ → Bool} {a b r t : ℤ}
    (h : period p f a b r) (lo : a ≤ t) (hi : t ≤ b)
    (hr : (t : ZMod p) = (r : ZMod p)) : f t := by
  let x := a + (r-a) % (p : ℤ)
  have pos : (0:ℤ) < p := by exact_mod_cast hp
  have hx : (x : ZMod p) = r := by
    dsimp [x]; rw [Int.cast_add,ZMod.intCast_mod,Int.cast_sub]; ring
  have dv : (p : ℤ) ∣ t-x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hr, hx, sub_self]
  obtain ⟨u, hu⟩ := dv
  have lt : x < a + p := by dsimp [x]; linarith [Int.emod_lt_of_pos (r-a) pos]
  have un : 0 ≤ u := by
    by_contra! neg
    have := mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) pos.le
    nlinarith
  have ub : u ≤ (b-x) / (p : ℤ) := (Int.le_ediv_iff_mul_le pos).mpr (by nlinarith)
  unfold period at h
  have z := allN_ok (j := u.toNat) h (by change u.toNat < ((b-x)/(p:ℤ)+1).toNat; omega)
  change f (x + (u.toNat : ℤ)*p) = true at z
  rwa [Int.toNat_of_nonneg un, mul_comm u, ← hu, show x+(t-x)=t by omega] at z

def pm (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let y := pm p a k (n/2)
    (y*y*a^(n%2))%p

theorem pm_ok {p a k n : ℕ} (h : n < 2^k) :
    (pm p a k n : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at h
    have : n = 0 := by omega
    simp [this,pm]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [pm, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih (show n/2 < 2^k by omega),
      ← pow_add]
    congr 1; omega

-- Cheap necessary conditions before Newton iteration.
def gateSquare (n : ℕ) :=
  (19490925428450701459659500161946287415214734648104010957879742902801746008044598621371508326710949532761732280299117868154581357283450410705868787345491920729455943937291464384850672250809864437221834334137546764450735712911944677104503655946539350268530339873551682890073238261510285885971 : ℕ).testBit (n%1008) &&
  (168324835916203641913134266065499751027887101539253283869262559470543367286454287613763383214445206827413890703655452837648467182872287889987040285228961993419695911696860860536917966183844411778385354845679862291 : ℕ).testBit (n%715) &&
  (4341437005659545356311106875435249476073376895144305954155417450284306736590537326127758294319635 : ℕ).testBit (n%323)

theorem gateSquare_ok (x : ℕ) : gateSquare (x^2) := by
  have one (a p : ℕ) (hp : 0 < p) (h : allN p fun i => a.testBit (i^2%p)) :
      a.testBit (x^2%p) := by
    rw [Nat.pow_mod]
    exact allN_ok (f := fun i => a.testBit (i^2%p)) h (Nat.mod_lt _ hp)
  simp only [gateSquare,Bool.and_eq_true]
  exact ⟨⟨one _ _ (by decide) (by decide +kernel), one _ _ (by decide) (by decide +kernel)⟩,
    one _ _ (by decide) (by decide +kernel)⟩

def nonsq (d : ℤ) : Bool := decide (d ≤ 0) || !gateSquare d.toNat || decide (d.toNat.sqrt^2 ≠ d.toNat)

theorem nonsq_ok {v d : ℤ} (h : nonsq d) (hd : 0 < d) (hv : d = v^2) : False := by
  have : d.toNat = v.natAbs^2 := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hd.le, Int.natCast_pow, Int.natCast_natAbs, sq_abs, hv]
  simp [nonsq, not_le.mpr hd, this, gateSquare_ok, Nat.sqrt_eq'] at h

def testT (p q B i : ℕ) (t : ℤ) :=
  period p (fun s => nonsq (disc t s q)) (-(B : ℤ)) B (i*t^2)

def testRoots (p q A B i a b c : ℕ) :=
  let f := period p (testT p q B i) (-(A : ℤ)) A
  decide (3*i%p = 1) && decide ((a+b+c)%p = 0) &&
    decide ((a*b+a*c+b*c)%p = 0) && decide ((a*b*c)%p = (27*q)%p) &&
    f a && f b && f c

theorem testRoots_ok {p q A B i a b c : ℕ} (hp : p.Prime)
    (h : testRoots p q A B i a b c) {t s v : ℤ}
    (ht : t.natAbs ≤ A) (hs : s.natAbs ≤ B)
    (h1 : (t : ZMod p)^3 = 27*q) (h2 : 3*(s : ZMod p) = (t : ZMod p)^2)
    (hd : 0 < disc t s q) (hv : disc t s q = v^2) : False := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [testRoots, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hi,hx⟩,hy⟩,hz⟩,ha⟩,hb⟩,hc⟩ := h
  have cast {x y : ℕ} (e : x%p = y%p) : (x : ZMod p) = y :=
    (ZMod.natCast_eq_natCast_iff' x y p).mpr e
  have ii : 3*(i : ZMod p) = 1 := by
    simpa using cast (x := 3*i) (y := 1) (hi.trans (Nat.mod_eq_of_lt hp.one_lt).symm)
  have xx : (a : ZMod p)+b+c = 0 := by simpa using cast (y := 0) (hx.trans (Nat.zero_mod p).symm)
  have yy : (a : ZMod p)*b+(a : ZMod p)*c+(b : ZMod p)*c = 0 := by
    simpa using cast (y := 0) (hy.trans (Nat.zero_mod p).symm)
  have zz : (a : ZMod p)*b*c = 27*q := by simpa using cast hz
  have prod : ((t : ZMod p)-a)*((t : ZMod p)-b)*((t : ZMod p)-c) = 0 := by
    linear_combination h1 - (t : ZMod p)^2 * xx + (t : ZMod p)*yy - zz
  have val : testT p q B i t := by
    simp only [mul_eq_zero,sub_eq_zero] at prod
    rcases prod with (e|e)|e
    · exact period_ok (f := testT p q B i) (a := -(A : ℤ)) (b := (A : ℤ))
        (r := (a : ℤ)) hp.pos ha (by omega) (by omega) (by simpa using e)
    · exact period_ok (f := testT p q B i) (a := -(A : ℤ)) (b := (A : ℤ))
        (r := (b : ℤ)) hp.pos hb (by omega) (by omega) (by simpa using e)
    · exact period_ok (f := testT p q B i) (a := -(A : ℤ)) (b := (A : ℤ))
        (r := (c : ℤ)) hp.pos hc (by omega) (by omega) (by simpa using e)
  have eqs : (s : ZMod p) = ((i*t^2 : ℤ) : ZMod p) := by
    push_cast
    rw [← h2, ← mul_assoc,mul_comm (i : ZMod p),ii,one_mul]
  unfold testT at val
  exact nonsq_ok (period_ok (f := fun s => nonsq (disc t s q)) (a := -(B : ℤ)) (b := (B : ℤ))
    (r := (i : ℤ)*t^2) hp.pos val (by omega) (by omega) eqs) hd hv

-- A zero code proves a noncube using Fermat. Other codes pack
-- two upper bounds, the inverse of three, and three linear factors.
def traceCheck (m p q z : ℕ) :=
  if z = 0 then
    decide (3*((p-1)/3) = p-1) && decide (p < 2^40) &&
      decide ((27*q)%p ≠ 0) && decide (pm p (27*q) 40 ((p-1)/3) % p ≠ 1)
  else
    let A := z % 100000000
    let B := z / 100000000 % 100000000
    let w := z / 10000000000000000
    decide (27*q*(m+6)^2 ≤ A^3) && decide (27*q*q*(m+6)^2 ≤ B^3) &&
      testRoots p q A B (w%p) (w/p%p) (w/p/p%p) (w/p/p/p)

theorem traceCheck_ok {m p q z : ℕ} (hp : p.Prime) (h : traceCheck m p q z)
    (he : Evidence m p q) : False := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,t,s,v,ht,hs,ht',hs',hd,hv⟩ := he
  unfold traceCheck at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
    have e : (t : ZMod p)^3 = ((↑(27*q : ℕ)) : ZMod p) := by simpa using ht'
    have tn : (t : ZMod p) ≠ 0 := by
      intro h0
      apply h3
      apply Nat.mod_eq_zero_of_dvd
      rw [← ZMod.natCast_eq_zero_iff]
      rw [← e,h0]; norm_num
    have e1 := pm_ok (p := p) (a := 27*q) (k := 40) (n := (p-1)/3) (by omega)
    rw [← e,← pow_mul,h1,ZMod.pow_card_sub_one_eq_one tn] at e1
    apply h4
    exact ((ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa using e1)).trans
      (Nat.mod_eq_of_lt hp.one_lt)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact testRoots_ok hp h.2
      ((pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 3 ≠ 0)).mp
        (ht.trans h.1.1))
      ((pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 3 ≠ 0)).mp
        (hs.trans h.1.2)) ht' hs' hd hv

def rootCheck (m q x : ℕ) :=
  decide (D m % q ≠ 0) && decide (x^3%q = (m*x^2+(m+3)*x+1)%q)

theorem rootCheck_ok {m q x : ℕ} (hp : q.Prime) (h : rootCheck m q x) : SplitAt m q := by
  simp only [rootCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨hp, ?_, x, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]; exact h.1
  · simpa using (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h.2

abbrev Mask := ℕ × ℕ × ℕ
def validMask (u : Mask) :=
  let q := u.1
  decide (Nat.Prime q) && decide (q ≤ 269) && decide (u.2.1 < 2^q) &&
    allN q (fun j => !u.2.1.testBit j || rootCheck j q ((u.2.2 >>> (9*j))%512))

theorem validMask_ok {u : Mask} (h : validMask u) {m : ℕ}
    (hm : u.2.1.testBit (m%u.1)) : SplitAt m u.1 ∧ u.1 ≤ 269 := by
  simp only [validMask,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hl⟩,_⟩,hf⟩ := h
  have h0 := allN_ok hf (Nat.mod_lt m hp.pos)
  simp only [hm,Bool.not_true,Bool.false_or] at h0
  obtain ⟨_,hn,x,hx⟩ := rootCheck_ok hp h0
  simp only [D, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod] at hn hx
  exact ⟨⟨hp,by simpa only [D,Nat.cast_add,Nat.cast_mul] using hn,x,hx⟩,hl⟩

def ones (n : ℕ) : ℕ := (1 <<< n) - 1

theorem testBit_ones (n j : ℕ) : (ones n).testBit j = decide (j < n) := by
  unfold ones
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

theorem ones_lt (n : ℕ) : ones n < 2^n := by
  unfold ones
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.sub_lt (Nat.two_pow_pos n) (by decide)

def rotMask (q a s : ℕ) : ℕ :=
  ((a >>> s) ||| (a <<< (q - s))) &&& ones q

theorem rotMask_lt (q a s : ℕ) : rotMask q a s < 2^q := by
  unfold rotMask
  exact lt_of_le_of_lt Nat.and_le_right (ones_lt q)

theorem rotMask_testBit {q a s j : ℕ} (ha : a < 2^q) (hs : s < q) (hj : j < q) :
    (rotMask q a s).testBit j = a.testBit ((j + s) % q) := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le s) hs
  unfold rotMask
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      testBit_ones]
  rw [decide_eq_true hj, Bool.and_true]
  by_cases hjs : j + s < q
  · have hlt : ¬ (j ≥ q - s) := by omega
    have hmod : (j + s) % q = j + s := Nat.mod_eq_of_lt hjs
    have hfalse : decide (j ≥ q - s) = false := decide_eq_false hlt
    rw [hfalse, hmod]
    simp only [Bool.false_and, Bool.or_false]
    rw [Nat.add_comm s j]
  · have hge : j ≥ q - s := by omega
    have hbit : a.testBit (s + j) = false := by
      apply Nat.testBit_lt_two_pow
      calc a < 2^q := ha
        _ ≤ 2^(s+j) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hmod : (j + s) % q = j - (q - s) := by
      have h1 : j + s = (j + s - q) + q := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [decide_eq_true hge, hmod, Bool.true_and, hbit, Bool.false_or]

def tile (q a W : ℕ) : ℕ → ℕ
  | 0 => a &&& ones W
  | k+1 =>
      let w := tile q a W k
      if 2^k * q < W then (w ||| (w <<< (2^k * q))) &&& ones W else w

theorem tile_testBit {q a W : ℕ} (ha : a < 2^q) (k j : ℕ)
    (h : (tile q a W k).testBit j) : a.testBit (j % q) := by
  induction k generalizing j with
  | zero =>
    simp only [tile, Nat.testBit_and, testBit_ones, Bool.and_eq_true,
      decide_eq_true_eq] at h
    have hb : a.testBit j = true := h.1
    have hjq : j < q := by
      by_contra! hj
      have hh : a.testBit j = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hj)
      rw [hh] at hb
      exact Bool.noConfusion hb
    rwa [Nat.mod_eq_of_lt hjq]
  | succ k ih =>
    rw [tile] at h
    split at h
    · simp only [Nat.testBit_and, testBit_ones, Nat.testBit_or,
        Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      rcases h with ⟨hbit, hjW⟩
      rcases hbit with hw | hshift
      · exact ih j hw
      · have e : (j - 2^k * q) % q = j % q := by
          conv => rhs; rw [← Nat.sub_add_cancel hshift.1, Nat.add_mul_mod_self_right]
        rw [← e]
        exact ih (j - 2^k * q) hshift.2
    · exact ih j h

def W : ℕ := 20001

def windowMask (u : Mask) (k : ℕ) : ℕ :=
  let q := u.1
  tile q (rotMask q u.2.1 ((k * W) % q)) W 15 &&& ones W

def windowUnion (k : ℕ) : List Mask → ℕ
  | [] => 0
  | u::us => windowMask u k ||| windowUnion k us

theorem windowMask_ok {u : Mask} (hu : validMask u) {k j : ℕ} (_hj : j < W)
    (h : (windowMask u k).testBit j) :
    u.2.1.testBit ((k * W + j) % u.1) = true := by
  simp only [validMask, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨⟨⟨hp,hl⟩,ha⟩,hf⟩ := hu
  have h1 : (tile u.1 (rotMask u.1 u.2.1 ((k * W) % u.1)) W 15).testBit j = true := by
    unfold windowMask at h
    simp only [Nat.testBit_and, testBit_ones, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1
  have ht := tile_testBit (rotMask_lt u.1 u.2.1 ((k * W) % u.1)) 15 j h1
  have hjq : j % u.1 < u.1 := Nat.mod_lt j hp.pos
  have hs : (k * W) % u.1 < u.1 := Nat.mod_lt _ hp.pos
  have hr := rotMask_testBit ha hs hjq
  have hbit : u.2.1.testBit (((j % u.1) + (k * W) % u.1) % u.1) = true := by
    rw [← hr]
    exact ht
  have hidx : ((j % u.1) + (k * W) % u.1) % u.1 = (k * W + j) % u.1 := by
    calc ((j % u.1) + (k * W) % u.1) % u.1
        = (((k * W) % u.1) + (j % u.1)) % u.1 := by rw [Nat.add_comm]
      _ = (k * W + j) % u.1 := (Nat.add_mod (k * W) j u.1).symm
  rwa [hidx] at hbit

theorem windowUnion_ok {us : List Mask} (h : us.all validMask) {k j : ℕ} (hj : j < W)
    (ht : (windowUnion k us).testBit j) : ∃ q, q ≤ 269 ∧ SplitAt (k * W + j) q := by
  induction us with
  | nil => simp [windowUnion] at ht
  | cons u us ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [windowUnion, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with a | a
    · have hbit := windowMask_ok h.1 hj a
      have hmm := validMask_ok h.1 hbit
      exact ⟨u.1, hmm.2, hmm.1⟩
    · exact ih h.2 a

theorem mod_three {m p : ℕ} (hp : p.Prime) (h : p ∣ D m) (hn : p ≠ 3) :
    p%3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : (3 : ZMod p) ≠ 0 := by
    have := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hn
    intro h3
    exact this ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3))
  have hm : (m : ZMod p)^2+3*m+9 = 0 := by
    simpa [D,sq] using (ZMod.natCast_eq_zero_iff _ _).mpr h
  let a : ZMod p := m/3
  have ha : a^2+a+1 = 0 := by
    dsimp [a]
    field_simp
    linear_combination hm
  have ha3 : a^3 = 1 := by linear_combination (a-1)*ha
  have haa : a ≠ 1 := by
    intro e; rw [e] at ha; apply ht; linear_combination ha
  have h0 : a ≠ 0 := by intro e; simp [e] at ha3
  have E := ZMod.pow_card_sub_one_eq_one h0
  rw [← Nat.mod_add_div (p-1) 3,pow_add,pow_mul,ha3,one_pow,mul_one] at E
  have := hp.two_le
  rcases (show (p-1)%3 = 0 ∨ (p-1)%3 = 1 ∨ (p-1)%3 = 2 by omega) with H|H|H
  · omega
  · simp [H,haa] at E
  · rw [H] at E; exact (haa (by linear_combination ha3 - a*E)).elim

def roots2 (p k x y : ℕ) :=
  decide (D x % k = 0) && decide ((x+y+3)%k = 0) && decide (x%p ≠ y%p)

theorem roots2_ok {m p e x y : ℕ} (hp : p.Prime) (_he : 0 < e)
    (h : roots2 p (p^e) x y) (hd : p^e ∣ D m) :
    m ≡ x [MOD p^e] ∨ m ≡ y [MOD p^e] := by
  simp only [roots2,Bool.and_eq_true,decide_eq_true_eq,← Nat.dvd_iff_mod_eq_zero] at h
  have pp := Nat.prime_iff_prime_int.mp hp
  have div : (p : ℤ)^e ∣ ((m : ℤ)-x)*(m-y) := by
    have a : (p : ℤ)^e ∣ (D m : ℤ) := by exact_mod_cast hd
    have b : (p : ℤ)^e ∣ (D x : ℤ) := by exact_mod_cast h.1.1
    have c : (p : ℤ)^e ∣ (↑x+↑y+3 : ℤ) := by exact_mod_cast h.1.2
    have h1 : (p : ℤ)^e ∣ (D m : ℤ) - (D x : ℤ) := dvd_sub a b
    have h2 : (p : ℤ)^e ∣ ((x : ℤ)+y+3) * ((m : ℤ)-x) := dvd_mul_of_dvd_left c _
    have h3 : (p : ℤ)^e ∣ ((D m : ℤ) - (D x : ℤ)) - ((x : ℤ)+y+3) * ((m : ℤ)-x) := dvd_sub h1 h2
    convert h3 using 1
    unfold D
    push_cast
    ring
  have conv' (r : ℕ) (d : (p : ℤ)^e ∣ (m : ℤ)-r) : m ≡ r [MOD p^e] := by
    symm
    rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd,Int.natCast_pow]
    exact d
  by_cases d : (p : ℤ) ∣ (m : ℤ)-x
  · left
    apply conv'
    refine pp.pow_dvd_of_dvd_mul_right _ ?_ div
    intro h'
    have dd : (p : ℤ) ∣ (y : ℤ)-x := by
      have e : ((y : ℤ)-x) = ((m : ℤ)-x) - ((m : ℤ)-y) := by ring
      rw [e]
      exact dvd_sub d h'
    exact h.2 (show x ≡ y [MOD p] from Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr dd))
  · exact Or.inr (conv' _ (pp.pow_dvd_of_dvd_mul_left _ d div))

def level (p c : ℕ) : ℕ :=
  if c%p^5 = 0 then 5 else if c%p^4 = 0 then 4 else
  if c%p^3 = 0 then 3 else if c%p^2 = 0 then 2 else 1

def fact215 : ℕ := 46390896773824573120118197131626654133535460698098654227814792228582687993471515675675303519130505957081396442809128779129984947682780134232434682183959939102665927776439857317019738245619747364381030569622906549543129198965152594576297260803180404842596116964782060639065966089166712338842834343045860606296811709288710361986642298681053856193817242616463360000000000000000000000000000000000000000000000000000

def smallFactor (c : ℕ) :=
  if 1 < c ∧ c ≤ 46416 ∧ c.gcd fact215 = 1 then c else c.minFac

theorem smallFactor_eq (c : ℕ) : smallFactor c = c.minFac := by
  unfold smallFactor
  split
  · rename_i h
    have hf : Nat.factorial 215 = fact215 := by decide +kernel
    have hcop : c.Coprime (Nat.factorial 215) := by
      rw [hf]
      exact Nat.coprime_iff_gcd_eq_one.mpr h.2.2
    have h1 := (Nat.coprime_factorial_iff h.1.ne').mp hcop
    have hp : c.Prime := by
      by_contra hnp
      have l := Nat.minFac_sq_le_self (by omega : 0 < c) hnp
      have := Nat.pow_le_pow_left (show 216 ≤ c.minFac by omega) 2
      omega
    exact (Nat.prime_def_minFac.mp hp).2.symm
  · rfl

-- Fuel-bounded extended Euclidean algorithm (structural on fuel, no strongRec).
def egcdOrd : ℕ → ℕ → ℕ → ℕ × ℤ × ℤ
  | 0, a, _ => (a, 1, 0)
  | f+1, a, b =>
    if b = 0 then (a, 1, 0)
    else
      let q := a / b
      let r := a % b
      let z := egcdOrd f b r
      (z.1, z.2.2, z.2.1 - (q : ℤ) * z.2.2)

def egcd (f a b : ℕ) : ℕ × ℤ × ℤ :=
  if a < b then
    let z := egcdOrd f b a
    (z.1, z.2.2, z.2.1)
  else egcdOrd f a b

theorem egcdOrd_spec : ∀ (f a b : ℕ), b ≤ a → a + b ≤ f →
    (egcdOrd f a b).1 = Nat.gcd a b ∧
    ((egcdOrd f a b).1 : ℤ) =
      (a : ℤ) * (egcdOrd f a b).2.1 + (b : ℤ) * (egcdOrd f a b).2.2 := by
  intro f
  induction f with
  | zero =>
    intro a b hba hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha
    subst hb
    simp [egcdOrd]
  | succ f ih =>
    intro a b hba hab
    by_cases hb : b = 0
    · subst hb
      simp [egcdOrd]
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
      have hmodlt : a % b < b := Nat.mod_lt a hbpos
      have hcall_le : a % b ≤ b := Nat.le_of_lt hmodlt
      have hsum : b + a % b ≤ f := by omega
      have hcall := ih b (a % b) hcall_le hsum
      have hstep : egcdOrd (f+1) a b =
          (let z := egcdOrd f b (a % b)
           (z.1, z.2.2, z.2.1 - ((a / b : ℕ) : ℤ) * z.2.2)) := by
        rw [egcdOrd]
        simp [hb]
      rw [hstep]
      dsimp only
      constructor
      · rw [hcall.1, Nat.gcd_comm b (a % b), Nat.gcd_comm a b, Nat.gcd_rec b a]
      · rw [hcall.2]
        have hdivmod : (a : ℤ) =
            (b : ℤ) * ((a / b : ℕ) : ℤ) + ((a % b : ℕ) : ℤ) := by
          have h := Nat.div_add_mod a b
          exact_mod_cast h.symm
        rw [hdivmod]
        ring

theorem egcd_spec (a b : ℕ) :
    (egcd (a + b + 1) a b).1 = Nat.gcd a b ∧
    ((egcd (a + b + 1) a b).1 : ℤ) =
      (a : ℤ) * (egcd (a + b + 1) a b).2.1 +
      (b : ℤ) * (egcd (a + b + 1) a b).2.2 := by
  unfold egcd
  split
  · rename_i hlt
    have hba : a ≤ b := Nat.le_of_lt hlt
    have h := egcdOrd_spec (a + b + 1) b a hba (by omega)
    constructor
    · rw [h.1, Nat.gcd_comm]
    · rw [h.2]
      ring
  · rename_i hge
    exact egcdOrd_spec (a + b + 1) a b (by omega) (by omega)

def modInv (a m : ℕ) : ℕ :=
  if m = 0 then 0 else
  let z := egcd (a + m + 1) a m
  Int.toNat (z.2.1 % (m : ℤ))

theorem modInv_spec {a m : ℕ} (hc : Nat.Coprime a m) (hm : 0 < m) :
    (a * modInv a m) % m = 1 % m := by
  have hspec := egcd_spec a m
  have hg : (egcd (a + m + 1) a m).1 = 1 := by
    rw [hspec.1]
    exact Nat.coprime_iff_gcd_eq_one.mp hc
  have hbez : (1 : ℤ) = (a : ℤ) * (egcd (a + m + 1) a m).2.1 +
      (m : ℤ) * (egcd (a + m + 1) a m).2.2 := by
    have h := hspec.2
    rw [hg] at h
    exact h
  set s := (egcd (a + m + 1) a m).2.1
  have hbez' : (1 : ℤ) = (a : ℤ) * s + (m : ℤ) * (egcd (a + m + 1) a m).2.2 := by
    simpa [s] using hbez
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hz : (a : ZMod m) * (s : ZMod m) = 1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod m)) hbez'
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at h
    rw [ZMod.natCast_self, zero_mul, add_zero] at h
    exact h.symm
  have hinv : (modInv a m : ZMod m) = (s : ZMod m) := by
    unfold modInv
    rw [if_neg hm.ne']
    dsimp only
    have hnonneg : 0 ≤ s % (m : ℤ) := Int.emod_nonneg s hm0
    rw [← Int.cast_natCast]
    rw [Int.toNat_of_nonneg hnonneg]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.mod_modEq s (m : ℤ))
  have hmain : ((a * modInv a m : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    push_cast
    rw [hinv, hz]
  exact (ZMod.natCast_eq_natCast_iff' (a * modInv a m) 1 m).mp hmain

def crtVal (m1 m2 x y : ℕ) : ℕ :=
  (x + m1 * (((y + m2 - x % m2) * modInv m1 m2) % m2)) % (m1 * m2)

theorem crtVal_mod (m1 m2 x y : ℕ) (hc : Nat.Coprime m1 m2) (hm2 : 0 < m2) :
    crtVal m1 m2 x y % m1 = x % m1 ∧
    crtVal m1 m2 x y % m2 = y % m2 := by
  constructor
  · unfold crtVal
    rw [Nat.mod_mul_right_mod]
    exact Nat.add_mul_mod_self_left x m1 _
  · set t := ((y + m2 - x % m2) * modInv m1 m2) % m2
    unfold crtVal
    rw [Nat.mod_mul_left_mod]
    change (x + m1 * t) % m2 = y % m2
    have ht : t ≡ (y + m2 - x % m2) * modInv m1 m2 [MOD m2] := Nat.mod_mod _ _
    have hmul1 : m1 * t ≡ m1 * ((y + m2 - x % m2) * modInv m1 m2) [MOD m2] :=
      Nat.ModEq.mul_left m1 ht
    have hmul1' : m1 * t ≡ (y + m2 - x % m2) * (m1 * modInv m1 m2) [MOD m2] := by
      refine hmul1.trans ?_
      change (m1 * ((y + m2 - x % m2) * modInv m1 m2)) % m2 =
        ((y + m2 - x % m2) * (m1 * modInv m1 m2)) % m2
      congr 1
      ring
    have hdiv : m1 * modInv m1 m2 ≡ 1 [MOD m2] := modInv_spec hc hm2
    have hmul2 : (y + m2 - x % m2) * (m1 * modInv m1 m2) ≡
        (y + m2 - x % m2) * 1 [MOD m2] :=
      Nat.ModEq.mul_left (y + m2 - x % m2) hdiv
    have hmul : m1 * t ≡ y + m2 - x % m2 [MOD m2] := by
      have := hmul1'.trans hmul2
      simpa using this
    have hadd : x + m1 * t ≡ x + (y + m2 - x % m2) [MOD m2] :=
      Nat.ModEq.add_left x hmul
    have hmod : x + (y + m2 - x % m2) ≡ y [MOD m2] := by
      change (x + (y + m2 - x % m2)) % m2 = y % m2
      have hx := Nat.div_add_mod x m2
      have hrlt := Nat.mod_lt x hm2
      have hle : x % m2 ≤ y + m2 := by omega
      have hcancel : m2 * (x / m2) + x % m2 + (y + m2 - x % m2) =
          m2 * (x / m2) + (y + m2) := by
        rw [Nat.add_assoc, Nat.add_sub_of_le hle]
      nth_rewrite 1 [← hx]
      rw [hcancel]
      have hsplit : m2 * (x / m2) + (y + m2) = m2 * (x / m2 + 1) + y := by ring
      rw [hsplit, Nat.mul_add_mod]
    exact hadd.trans hmod

-- Combine all solutions modulo the prime-power factors of the cube.
def residues (z : ℕ → ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => false
  | fuel+1, c, f =>
    if c = 1 then f 0 else
    if c%9 = 0 then true else
    let p := smallFactor c
    if p ≠ 3 ∧ p%3 ≠ 1 then true else
    let e := level p c
    let a := p^e
    let b := c/a
    if _co : Nat.Coprime (a^3) (b^3) then
      let x := z a
      let y := (2*a^3-x-3)%a^3
      let g := fun r => residues z fuel b fun t =>
        f (crtVal (a^3) (b^3) r t % (a^3*b^3))
      decide (a*b=c) && decide (0 < e) &&
        (if p = 3 then decide (a=3) && g 3 && g 12 && g 21
         else roots2 p (a^3) x y && g x && g y)
    else false

theorem Dmod {m n : ℕ} (h : n ∣ D m) : n ∣ D (m%n) := by
  rw [← ZMod.natCast_eq_zero_iff] at *
  simpa only [D,Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod] using h

theorem residues_ok {z : ℕ → ℕ} {fuel c m : ℕ} {f : ℕ → Bool}
    (h : residues z fuel c f) (hd : c^3 ∣ D m) : f (m%c^3) := by
  induction fuel generalizing c f with
  | zero => simp [residues] at h
  | succ fuel ih =>
    rw [residues] at h
    split at h
    · rename_i hc1
      subst c
      simpa [Nat.mod_one] using h
    rename_i hc
    split at h
    · rename_i hn
      have hd' : 729 ∣ D m := (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero hn) 3).trans hd
      have check : allN 729 (fun j => decide (¬729 ∣ D j)) := by decide +kernel
      exact (of_decide_eq_true (allN_ok check (Nat.mod_lt m (by decide : 0 < 729))) (Dmod hd')).elim
    let p := smallFactor c
    have hp_eq : p = c.minFac := smallFactor_eq c
    have hp : p.Prime := by rw [hp_eq]; exact Nat.minFac_prime hc
    have dp : p ∣ D m := by
      rw [hp_eq]
      exact dvd_trans (Nat.minFac_dvd _) ((dvd_pow_self c (by decide : 3 ≠ 0)).trans hd)
    dsimp only at h
    split at h
    · rename_i bad
      exact (bad.2 (mod_three hp dp bad.1)).elim
    split at h
    case isFalse => simp at h
    rename_i co
    let e := level p c
    let a := p^e
    let b := c/a
    let x := z a
    let y := (2*a^3-x-3)%a^3
    let g := fun r => residues z fuel b fun t =>
      f (crtVal (a^3) (b^3) r t % (a^3*b^3))
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have eq : a*b=c := h.1.1
    have he : 0 < e := h.1.2
    have hcpos : 0 < c := by
      have hc3pos : 0 < c^3 := Nat.pos_of_dvd_of_pos hd (by unfold D; positivity)
      rcases Nat.eq_zero_or_pos c with h | h
      · exfalso
        rw [h] at hc3pos
        simp at hc3pos
      · exact h
    have hbpos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with hb0 | hbpos
      · exfalso
        rw [hb0, Nat.mul_zero] at eq
        omega
      · exact hbpos
    have hb3pos : 0 < b^3 := pow_pos hbpos 3
    have ab : a^3*b^3 = c^3 := by rw [← mul_pow,eq]
    rw [← ab] at hd ⊢
    have da := dvd_trans (dvd_mul_right (a^3) (b^3)) hd
    have db := dvd_trans (dvd_mul_left (b^3) (a^3)) hd
    have useRoot (r : ℕ) (hr : m ≡ r [MOD a^3]) (hg : g r) : f (m%(a^3*b^3)) := by
      have u := ih hg db
      have qt : m ≡ m%b^3 [MOD b^3] := by simp [Nat.ModEq]
      have hcr := crtVal_mod (a^3) (b^3) r (m%b^3) co hb3pos
      have hcr1 : crtVal (a^3) (b^3) r (m%b^3) ≡ r [MOD a^3] := hcr.1
      have hcr2 : crtVal (a^3) (b^3) r (m%b^3) ≡ m%b^3 [MOD b^3] := hcr.2
      have hm1 : m ≡ crtVal (a^3) (b^3) r (m%b^3) [MOD a^3] := hr.trans hcr1.symm
      have hm2 : m ≡ crtVal (a^3) (b^3) r (m%b^3) [MOD b^3] := qt.trans hcr2.symm
      have E : m ≡ crtVal (a^3) (b^3) r (m%b^3) [MOD a^3 * b^3] :=
        (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨hm1, hm2⟩
      rw [show m%(a^3*b^3) = crtVal (a^3) (b^3) r (m%b^3) % (a^3*b^3) from E]
      exact u
    have hh := h.2
    split at hh <;> simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    · have a3 : a=3 := hh.1.1.1
      rw [a3] at da
      have spec : allN 27 (fun j => decide (27 ∣ D j → j=3 ∨ j=12 ∨ j=21)) := by decide +kernel
      have r := of_decide_eq_true (allN_ok spec (Nat.mod_lt m (by decide : 0<27))) (Dmod da)
      rcases r with r|r|r
      · exact useRoot 3 (by rw [a3]; exact r) (by simpa only [g, a, b, p, e, x, y] using hh.1.1.2)
      · exact useRoot 12 (by rw [a3]; exact r) (by simpa only [g, a, b, p, e, x, y] using hh.1.2)
      · exact useRoot 21 (by rw [a3]; exact r) (by simpa only [g, a, b, p, e, x, y] using hh.2)
    · have test : roots2 p (a^3) x y := hh.1.1
      have r : m ≡ x [MOD a^3] ∨ m ≡ y [MOD a^3] := by
        unfold a at test da ⊢
        rw [← pow_mul] at test da ⊢
        exact roots2_ok hp (by positivity) test da
      exact r.elim (fun l => useRoot x l (by simpa only [g, a, b, p, e, x, y] using hh.1.2))
        (fun l => useRoot y l (by simpa only [g, a, b, p, e, x, y] using hh.2))

inductive Dict where
  | e
  | n (key value : ℕ) (left right : Dict)

def Dict.get (x : ℕ) : Dict → ℕ
  | .e => 0
  | .n k v l r => if x < k then get x l else if x = k then v else get x r

structure Data where
  masks : List Mask
  lifts : Dict
  extra : Dict

def bound (m p : ℕ) (u : Mask) :=
  u.2.1.testBit (m%u.1) && decide (4*(m+6)*u.1 < p)

-- The same key for m = 939 occurs in both branches.
-- In the linear branch 32761 has the proper divisor 181.
def lookup (d : Data) (c m p : ℕ) :=
  if p=32761 then 181 else Dict.get (m*50000+c) d.extra

def primeCheck (d : Data) (c m p : ℕ) :=
  let w := lookup d c m p
  if w = 0 ∨ (1000000 ≤ w ∧ 4*(m+6)*(w%512) < p) then d.masks.any (bound m p) else
  if w < 1000000 then decide (2 ≤ w ∧ w < p ∧ p%w = 0) else
  let q := w%512
  decide (Nat.Prime q) && rootCheck m q (w/512%512) && traceCheck m p q (w/262144-4)

theorem primeCheck_ok {d : Data} {c m p : ℕ} (hm : d.masks.all validMask)
    (h : primeCheck d c m p) (hp : p.Prime)
    (he : ∀ q, SplitAt m q → Evidence m p q) : False := by
  unfold primeCheck at h
  dsimp only at h
  split at h
  · obtain ⟨u,hu,hb⟩ := List.any_eq_true.mp h
    simp only [bound,Bool.and_eq_true,decide_eq_true_eq] at hb
    exact (not_lt.mpr (he _ (validMask_ok (List.all_eq_true.mp hm u hu) hb.1).1).1) hb.2
  split at h
  · obtain ⟨a,b,e⟩ := of_decide_eq_true h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero e) a b hp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact traceCheck_ok hp h.2 (he _ (rootCheck_ok h.1.1 h.1.2))

def known (m : ℕ) := decide (m ≤ 506370) && [0,1,2,3,4,5,7,8,10,12,39,54,66,93,286,397,911,1259,1283,
  1598,2389,7837,12745,263135,506370].contains m

theorem known_ok {m : ℕ} (h : known m) : Listed m := by
  unfold known at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have low := h.2
  simp at low
  clear h
  simp only [Listed, Finset.mem_insert,Finset.mem_singleton]
  omega

def point (d : Data) (c m : ℕ) (square : Bool) :=
  let n := D m / c^3
  if square then !gateSquare n || n.sqrt^2 != n || known m || primeCheck d c m n.sqrt
  else known m || (decide (1 < n) && primeCheck d c m n)

def walk (d : Data) (c r limit : ℕ) (sq : Bool) :=
  allN ((limit+c^3-r)/c^3) (fun j => point d c (r+c^3*j) sq)

theorem walk_ok {d : Data} {m c l : ℕ} {sq : Bool} (hc : 0 < c) (hl : m ≤ l)
    (h : walk d c (m%c^3) l sq) : point d c m sq := by
  unfold walk at h
  have pos : 0 < c^3 := by positivity
  have eq := Nat.mod_add_div m (c^3)
  have lt : m/c^3 < (l+c^3-m%c^3)/c^3 := by
    change (m/c^3).succ ≤ _
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.succ_mul,mul_comm (m/c^3)]
    omega
  simpa only [eq] using allN_ok h lt

-- Positive solutions of X²+27 = 3Y², compressed by descent.
def chain (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,x,_ => decide (20000003 < x)
  | k+1,x,y => if x > 20000003 then true else
    f ((x-3)/2) && chain f k (2*x+3*y) (x+2*y)

theorem chain_ok {f : ℕ → Bool} {x y : ℕ} (h : chain f 20 0 3)
    (eq : x^2+27=3*y^2) (lt : x ≤ 20000003) : f ((x-3)/2) := by
  suffices ∃ k, chain f k x y = true by
    obtain ⟨k,hk⟩ := this
    cases k with
    | zero => simp only [chain,decide_eq_true_eq] at hk; omega
    | succ k =>
      rw [chain,if_neg (not_lt.mpr lt),Bool.and_eq_true] at hk
      exact hk.1
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hy : y ≤ 5
    · have hx : x ≤ 7 := by nlinarith
      interval_cases y <;> interval_cases x <;> first | exact ⟨20,h⟩ | norm_num at eq
    have a : 3*y ≤ 2*x := by nlinarith
    have b : x < 2*y := by nlinarith
    have c : x < 3*y := by nlinarith
    let X := 2*x-3*y
    let Y := 2*y-x
    have dx : X+3*y=2*x := Nat.sub_add_cancel a
    have dy : Y+x=2*y := Nat.sub_add_cancel b.le
    have e : X^2+27=3*Y^2 := by
      zify at dx dy eq ⊢
      linear_combination (X+2*x-3*y)*dx - 3*(Y+2*y-x)*dy + eq
    obtain ⟨k,hk⟩ := ih X (by omega) e (by omega)
    cases k with
    | zero => simp only [chain,decide_eq_true_eq] at hk; omega
    | succ k =>
      rw [chain,if_neg (by omega),Bool.and_eq_true,
        show 2*X+3*Y=x by omega,show X+2*Y=y by omega] at hk
      exact ⟨k,hk.2⟩

def checkC (d : Data) (c : ℕ) :=
  residues (fun j => Dict.get j d.lifts) 6 c fun r =>
    walk d c r (min 10000000 (1076*c^3+24)) false &&
    (if c = 1 then true else if c = 3 then chain (fun m => point d 3 m true) 20 0 3
     else walk d c r 10000000 true)



theorem finite_ok_range (d : Data) (hm : d.masks.all validMask)
    (full : ∀ m ≤ 10000000, ∃ q, q ≤ 269 ∧ SplitAt m q)
    {lo hi : ℕ} (hlo1 : 1 ≤ lo)
    (table : ∀ c, lo ≤ c → c < hi → checkC d c)
    {m c : ℕ} (hn : ¬ Listed m) (hl : m ≤ 10000000) (hlo : lo ≤ c) (hhi : c < hi)
    (h : D m = c ^ 3 ∨ ∃ p : ℕ, p.Prime ∧ (D m = c ^ 3 * p ∨ D m = c ^ 3 * p ^ 2) ∧
      ∀ q, SplitAt m q → Evidence m p q) : False := by
  have hc : 0 < c := by omega
  have hk : known m = false := by cases h : known m <;> first | rfl | exact (hn (known_ok h)).elim
  have hd : c ^ 3 ∣ D m := by
    rcases h with h | ⟨p, _, h | h, _⟩ <;> rw [h] <;> simp
  have ch := table c hlo hhi
  unfold checkC at ch
  have hh := residues_ok ch hd
  rw [Bool.and_eq_true] at hh
  have lin (le : m ≤ 1076 * c ^ 3 + 24) : 1 < D m / c ^ 3 ∧ primeCheck d c m (D m / c ^ 3) := by
    have a := walk_ok hc (le_min hl le) hh.1
    simpa [point, hk] using a
  have pos : 0 < c ^ 3 := by positivity
  rcases h with h | ⟨p, hp, h | h, he⟩
  · have l : m ≤ 1076 * c ^ 3 + 24 := by unfold D at h; nlinarith
    have := (lin l).1
    simp [h, Nat.div_self pos] at this
  · obtain ⟨q, hq, sp⟩ := full m hl
    have eq := (he q sp).1
    have l : m ≤ 1076 * c ^ 3 + 24 := by
      have z : D m ≤ c ^ 3 * (4 * (m + 6) * 269) := by
        rw [h]; exact Nat.mul_le_mul_left _ (eq.trans (Nat.mul_le_mul_left _ hq))
      unfold D at z
      by_contra! a
      nlinarith [Nat.mul_le_mul_left (m + 6) a.le]
    have w := (lin l).2
    rw [h, Nat.mul_div_cancel_left _ pos] at w
    exact primeCheck_ok hm w hp he
  · have w : point d c m true := by
      by_cases one : c = 1
      · subst c
        have m6 : 6 ≤ m := by
          by_contra! u; interval_cases m <;> simp [known] at hk
        unfold D at h
        have : m + 1 < p := by nlinarith
        nlinarith [show m + 2 ≤ p by omega]
      rw [if_neg one] at hh
      by_cases three : c = 3
      · subst c
        have a : (2 * m + 3) ^ 2 + 27 = 3 * (6 * p) ^ 2 := by
          have hD : D m = 27 * p ^ 2 := by simpa using h
          calc (2 * m + 3) ^ 2 + 27 = 4 * D m := by unfold D; ring
            _ = 4 * (27 * p ^ 2) := by rw [hD]
            _ = 3 * (6 * p) ^ 2 := by ring
        have b := chain_ok (f := fun j => point d 3 j true) (by simpa using hh.2) a (by omega)
        rwa [show (2 * m + 3 - 3) / 2 = m by omega] at b
      exact walk_ok hc hl (by simpa [three] using hh.2)
    simp [point, hk, h, Nat.mul_div_cancel_left _ pos, gateSquare_ok, Nat.sqrt_eq'] at w
    exact primeCheck_ok hm w hp he


def splitMasks : List Mask := [
  (5,2,1536),
  (7,4,1310720),
  (11,84,144115806552981504),
  (13,6176,3248354663084837841722330056753152),
  (17,18569,1105917701366604207991923865184467157002),
  (19,73993,178405964080547477229083288106033915921170448),
  (23,85584,446016435241274408126581897015186483518111744),
  (29,408973360,130619469804936406379462863828870845774039002696527167923207000510149173444608),
  (31,218253334,367890690112756087176466267543542963934908658769256590271062974753175251968),
  (37,23632947213,2868157114979606598904153895125304333518830763805573322633181267247467737729428636431260844064),
  (41,1660611596960,87015337490663313159426614075037257162855710932939076999829922819659020557196298986953271893529425302788243456),
  (43,6702633079344,11738354018835538591095525802715790365749564008996947572401616034308781251857066147794084994966188495087388172746752),
  (47,9964525060370,11662993874057989755493495617052000529728428135981069714479530401401570521564274855419816508771277940719827693569323520),
  (53,1832499370207755,99105596631333472810240354355591157874795274302741774474032891641194273274213801199959416697084157618167872658423487279176716847895560753),
  (59,112329889467392,2373438823958276516981492332405126221098516081248145899038147603552683782218172222287869481915477258047462686986401241913884672),
  (61,2962245204249216,43168706471150360156470165834320358576939289739844477906178451293792200834455751906620965748679519450068736570392920862834423749190229164032),
  (67,255756614379398016,1691063764608813517527607174531552432961881764106592170454512900854331231942027109051434438389588473683083769532376054426262886131184692444560301229743276032),
  (71,2119164305614439534825,232261698301791247068061131280841951530050582724348368423001944891056804776772711364250042349985250134264282760266742666458701108048670408762420684011804384136262806292749801799006420346077214),
  (73,1994717512367942476315,258872002375724195471450842038141147441945561444950200236227674151478877638549149239059494898755163815901375852814343280518493049353925768150166972230251699433802876999726972638159561539224610),
  (79,38158892491219049587970,11443791413695551933984912184209361914132265234325161894820390730542412396151127529894212297274356894759940029403877174732529758961221950923712942194663484439191568700114281214448172320632968898420160887808),
  (83,8198438841235489929089062,82619353173951267909270495850251959274594226136139509972103048439200017167261544028693280199833550654125202782765736084950076843868665611693881028554925514434995853286098347442158783645152381252116488434974962741145954966528),
  (89,87956438566452672029835657,7551448043887950542584435290958454622728026315822661838146924886851439371245546799075780540817066962032253895637334733392544837361232683125712110305625997431064857377873010269195421384799391608727411318535821403110547845804328027684905),
  (97,120901346679141600900203770544,5060186462883629438900609923740156658386924835101252933023433857286566559866393475824234856199816773277296438345695488729252931415664479346401535810145520253940167532715307591548741615844195760773483564110385003241606077144550246150800100402532688330198486089728),
  (101,27257339388848852635698741456,30968666554838630309245463665635505015554428956404873805331966607557517358228965003435166610864012056997579891079045262835945009002932541610064646463525232145474852964191677094843970613472314229015945155944955761776429529327672566082202758838109301815377920),
  (103,1051125960283384459303296386134,1355689419091693059008015735333783498455026392144837736154939558921544188225606989009588123568799515618973419352302381286316196142282228467840984107710592049240272057467691161360770886643836411023659579616801877007279351839288145597023872098893195363278949822062362649088),
  (107,27890876817847242505604657586189,57505945094876366364777649424702171463254482506492767161011088993823272195850447760039527390042780425831085067003706934152489019161919519778612056016761002995307535663814415796626893872688407592706926433276278381169099940484683525974215419098357181101656293897172166016363159438229564),
  (109,132313674285524451671813785158411,15704088273695534862117928794820716711778761146200650432362040650760563145373233739470333262351355991782053844174605777205423180090752732459352713315179486215530198351167906108637459195687463326049042945299365386560447420489856267447075325389928841901813797883156288227907636488780493408854),
  (113,8153867891999058999603489468387364,217253727654282812137119377068343366582942548675017485417655677187446596344672564164725442177348631857855480667748088105427942288047980310128148863754217377353587820881293749072406953782984593612812382528384057611791959220193983404398641260822658152094691872211511015557024394995612555105340805455633711104),
  (127,152629110234294580005261672656113391977,15447911544728291230466646338214691391876686175551418943587137100581958734793977918888351083538048993123863039353816458980293944611896218378224880508583944906775717354762132612450096095398621594694125947193573226718736236819530402067896653376774764140329918826598030713861430268599529473450423684159667632170023310523305463217694281262740537458),
  (131,179832860662343269087174185756720801218,11589288607043686671847869042644104747205362823769610326071214653159926578322139003222863922592353845014968041350572722705084301305163570583583454808768058015841317607927400998839107750098269067219343421763644269921867092453092612408208393911475708406077380654384834579703179819848206055889478598861003608912470482983783519300304792123419385723904),
  (137,1917466715846543374983946877308129288912,1747926657308353375495608378083217983185119144571299526709283078979878233513561340487271058983238196002567993383529413875680960513290319672901495959468511460360824450574431673931948717098107854821246811514180196351466801571452390021798569099051598092153304034392383805190708759401149834044734193027606614961306323677047551949119449206098760946658584821760),
  (139,525768927884842224679337940975350740824352,8349715531400495953959761460523846616309330725597673751129916549270065712935669941575096225240289816916469780989879137959847667377358813738449555573139363925844520691973604091195996798070434592067533584037860703433515881059380114958443170279432683871702581447102821748323464305268605501898258402674666819524310980249679507849213520371265664521613788373389363860625801904914432),
  (149,7423668248364037390661656142488544458368336,473563495566832958613765575118360053775370705974730592611374319963371043905488884787383521062855830035955869680833754854183263899470544349845347448927197618184286404558131170621730452826510138781877706199480421466662158350786341795731250262737884061188638217380153735389389764902709384392927488294770118619243820769884811783627788743221510038878778758065512336333066280379711086168899584),
  (151,273211847488830702942117820003990919252623430,24575222202473906427179597681508135124383530038641196016264807821508280986774885233425132716136848739897207222163577946650715759371606455746475848662956637056836213394811479540512838444646488310606176224660758389801347203690617192581841686136626863834234061759833827159229043979566416777115033617262895944170922509472205110190555210927548382318522374909551536986990049108432762454073111326818203897344),
  (157,11607660664639551538332637647722903364816865410,336437348089376496821478580563765690139558005804868209699208848682622588064183309197107648855420275369066854809746288504780322240272869730563738482958583643159202083766741414156461305634180587543838290453105105820300347826760948961396574635883886309352448952467636497785774927022952144604640732301995380793369288622385764336537308000282469785560537616650033551375792130155725551425817698712263600967147870496074306048),
  (163,2009645039043068701379361999137175750006241722381,2798879950908892492385792118613362986815387830051047217041375516853052538972437312869558584148768676396708607262384569967385294785115632750490970940693611031287289363902208185436934770197998602893902498754298630056747409095824032165219952752637121679355759364635404154770655226041409934176712807505250099344663013811677311875238364668343765292307877020000322808369036765507350374366226814429167452236442998814710705334174531821271777435),
  (167,141179955664704943478790202758214098398948928705312,67018422527965869149373368820838801840832004618750827778420845337990800536872720174501511930117595669049582711956574291646813989965276791896151767935840614280341610739441048295127022850392034280709062814524009214649078537125474468280620168923769154813779563406986824256617129646288701908397053098590857459901616439828482194719863894859443467599296863462914681705050329467113128407818591195760718787818158360414688743029262233791680371380753257193275392),
  (173,16216396665638988521090107413963715942500664919680,428741428240017469538714676670133546215876224847783943327753481496548533160079348302069065321731212008592387657645733679223065756325341783646349388501799017244016416110110800217484475987506680197561430568188036426962030745564520442704074099336451035673753500597576351618478074439917889707355848031218746251970652727702766861238472305910854455027272368991072671571496672178807081551016013333147636098518938228890497093960683282444578912580141056),
  (179,138435698106279575946218178467954542416272442674839709,97695952384789706541802967218918064062757937616431861035184788432652577793491790065262667172266492523274451048987967818102042979055762194576834818535470915863054231085855204708268068072715247004786679176969900623263948871422354291779409454916295112819536804550433355308573080424723031613482803286996297524998760819160543706693656289310656089069630897124774642288204516876585388142703054100276664518821006681864656411552875574296442577665944848940688779554390691993328960534216803),
  (181,2940123319204624123343309179613279980094755296321344107,4675267584161572812000117450003728778564654205324503957926534968015171035155685462435126600853654579607317177752865865614012285776939735554081881363899705704299149201688935102635185325250244646410816676746230636800548562522503428156582498118964704843948638752636358946134447182094351903115823539192629429495037746238092107818271609007112624009355311374206702883780741426079171712207756456264369443270467700611328487654257935629617708246062573872257605897628885804597877642066575736287867469),
  (191,127019165898340939143873793871015053498641198623708450452,67190159049399690656170686203880412966205711203734951124158171933150080802052399836530178999654081072875518761132035980901684682306849723213948079821801015165141952310488484660927963233959113195141698661243130893891728710837048138521351851875798182607122698747649272514875225539129448922276237132149290737892333148756670028676109782304662851879085754238033093051283867359485296763748719395935498596026522560295006475988448944440387311570709190753972524004112849132769144047274438549523866702631671107420160),
  (193,108089788972249374107924781241706153006965583913158740752,129340180398254382756197057358989568523052780079148387350619001492803562556804048865631537127202569541870657756239164334071439498829781046585030377309942947610701235298924552085769929205292229405312730785531090118983109032963110799613107820014083134113559285321835253803031160835292560026816918609261300887441205839392824094436819936955198317084633715354572528703911422713330620522986249756181835343136017615262464157145386282645760030363898414030603082772941355329530770198615684500157219380807469331644416),
  (197,186357607958360656450209996840787195750004213589790158753901,164480081929330885718254571900135924526897364588639616681952299060756189032016522358898398461381967436094250559922134086947983926748140591552010254556882871317031837576039676345235398143231335527195119625146280354904587952544179426830064244004812275214816170843425788301416425538217108027472882370801097647775114082193231703141884013874178299537135239154549178375322356123475792044890959301677484167002147001214229577234053058992122364455855365979268838247714402163282440542020004729924278272889732037177367907088060804509369109053603),
  (199,120211153691377318953794303880417337597911245371591664413849,164274230559894520149103497735812311633424195279797926558317286066646807441067907594086619078038233586022424999248367478305820602766001172981466329626018062941645010291574759382107457800209133299718765807962639142957401833350419841894788036028091092025778240608145875605328199257579115947174514639432256228850202750565854563797565026820466763165187288500015711554930749731586898868235236764903153773057676774126813414547509020357551432738967675698093071939838741583285880216086789572288473381849923320917465436333398511347691966955713),
  (211,2507941655858067553951666374089117767961508058265689185812257328,9850981919570259309518665551561441040464796065294201025728927685510847672405259132970245386476996702667781914937368315520476170342008120353326392191416288772367657935451968782613086436185554641000434511723640003715711471603233494087214181710853606370481122518031011111927596075332907758756802796605092209937405880621367519348119238997566309802827118523907132263634682800103127510947006569226986608668698299450800986953072179580874133826115872025492100067022076506055873282262510683722309076792211491336756305084293136223854271841785765912907804094408170178539031155965952),
  (223,10283184184672516617643275149714757174475366074405127297375409411248,6063677356555367255158925496911182977113529811040272753108401101951821428613639523099173221424476068751393694600654943728093960930414216221317137692507235789664813146066445277750170515754433001466558989934115013812244571378369148086016431594050116074705011029345669721339576862938401839456592668877592410150230917916835312539551347573291427815381294575875066477075765298944477376470548436641173031084078143269205884447592681925749435212638730214886468843583480554591179142495490724370343479468537871899978902241554921939990600085197298784142087165805743727393973202102285036064815966763900522861539885056),
  (227,7547216602190490548952469888545091113359906028469035492445908151236,4420303176858656496047197928039425905377876109204124712021754085612041932114817913819003723558598068364103479037986901975290087911176129372228996209143385522387903840115802830993233983944011096572979429561552355282769580221507356336404728948305251557796015718624735268762207088945587653857983749032196718923536288394729965084265275503284388990473108025675273227992368089997575615301863370257568300018834119466770112997622693271267280836474005079278566392590014834314811076900953525015682679578387080636619083490393003034019514396414688013039475875696097581191849127305673427274122458792660862769838161920),
  (229,83430783470535917515799288861240260858837201132441950930422802473158,702717767798334791989885814055714527741701216255828326164927739235292546496788169487991425613277310554950588200564582736753254567543225177410507704462309050464674607517402994043413865190685044323261533640407545868880409183656637877085972334137380017434556926541970501482959765981967202877998186614391049827855224089539510372405561081582930411982120319331069454458130381821365508592711012720622053834482424771010663238831593912080121738518375068046420032101718405130803327499607952967732471265722947452966125924147470082285471230628129641509309021652604375821350909205599728201814030188163501299140184534632742400),
  (233,2916783533965896732826363480056456647804404370717256315330775894492699,14155432100607354965225976909154704217237453802056164482018589157634745744229993374785997031216332540124370799027019814119465813188365559490774154438058922290393689058548305577158885049990704147751657376737434580539961196589141144073980124622262913009591334890826706330362626970464526966667933776068252344875889113788277655887297806369908419254978780481559341831849198675571260928680209058473780497161360427818173369519362559441259300747420892168178203243253698867754490060340375270916734030688920388051939297003041620748987165634095786174812492386235386617314122589766653841066718860722759969782004889092095893557906302368945),
  (239,749413226883645780079000366028533626836312864391307786244598699145712934,127030689920544043856104400499778855352142201885202036177687580090629308858430670367944534551268331488840821300450031217011865847181125210136826549102527828018252994076279054741720454101071378939265894377133704236429369442044113887196070583223281852196773069586702673165571525486386647484135358728221710721859816254085610069021278821100886081454984492257719417206304521187158967195881548408788261637953824115499248771292978260755197656551999497456243763750534543495329440192994741333631992944860231249809316513416495094515396576515864546244595974439196750956151692106382370256520508656019807454597948016055986381749536599109562945453183749001417216),
  (241,9705796816942974277456185992138548885187803289097166975550725027793728,4512712427832947221633637668732798205840991153577926502578265684596001604443048832739748335537794461868388143057655851984994717407887222050969957433719096210184859884737674783477328173434017243846465949532135245443093986236265566273679727423782848604052228370183970226322755244494867311390274997119289543484683379218921945876593045685123493113340571201371572805322611076121091610444220389227166807024625103841278975612489886028791074406328505479233050675169332692536549186056354406113232258888475347688017446703395733459101223258896843369567278912912296526689899070014581611610840506578675340598565288670647616040490982360697798656),
  (251,3276290109763587719878747159222449879203583918535010894461574476356091254009,42642288493224361138432577823161569348059773564110060448611864265368301614547717204607165425053285509881331544396545276981932705552577374935088245282007207379926761244983911009055256492010805345111301129638092551150268991227399246678138063337134778832240388204797790654206157893076508161421663826647227953598611497422994438447934799967772456178809893200166829690720221577682424505833175605965209720931229902282392300432563311881606496695203310018676471934962858838671422562616543561832887118550947745017574875314320017997437412134670495076446900531350937108444845787296181212164507104937473071115121762983021714473924515040835922618963658658579645816713818483875711782985154953411),
  (257,624387443894924441449994392676346472930992374029299070426417895460442424128,186217131136574261217725662583110986636582685081946984332391250728858862118789446387246457590981866684054363905025220872262631020843746263061842040720243867526054932127294587377122324798409161049432919256691013090658104714957904187150563608269405435194648393398863010923344461189877662898661282854783766479779941983368929181051081505810250646890033258487564227861254140805365046016381861736986551890405874948204390560513008534032472394110234538928595575647701953808965877271015196706253430409570904982348335005663763594439603853487015026871764760761681944544127354791860885687195906999303167835515542941168593686433958896555866186246139612714187758909435263983302428699131904),
  (263,36206232020313310339583070938774047838845671654994469633014308494037657977152,1413217469956693432709944347546384202078955085537613897237724222610503199239450852548379067414904218477886778732272466097260813576648856229588055064901356624440050554461150851393782256650188123825450156711369030905832709515970807733243685930001369319455155087315254523360976605955240048873777912348987284283452506088801366450149690173667036409871102178504559282061219596249291879646679400977246287207535713071606035737038288430659827654816021565541878261340632361466592372533750375360339313782417174081146538781145864955360754744860133294426023623610286906558703322600109593822965519804187820247428886506451636355060677601982141074407009410118839006047570969373119668513854997530289087971328),
  (269,141291226188815070909464393717648508089127944737810120536761378249607049329991961,676335959731349867210001832451786688806364855220443528283156203257208083411715810755575646024719609328827665667261521453722081652853214853878359038673974192866313178334365792778741505298290563109173688190436456138425981074796541932124601045317082165780106978992873370807430082523075626568775068786543051921705858791085521941945974365940950337374226082947110536102230437209674012823000759759852135237628196513554852854979432020723138739668878532598091132358880318563958257655448329633417692965665423577788805420368928473767593899968090972766550857645164707403132125127545145929976565847854743382666260739642767571647231922031306333803857994577819718553349875858455206640964222393940249271451529650716182827345983861558345962)]

def cubeTreeaaaaa : Dict := (.n 367 34931909 (.n 163 1565438 (.n 73 297156 (.n 37 42813 (.n 19 1598 (.n 13 1283 (.n 7 54 .e .e) .e) (.n 31 18861 .e .e)) (.n 61 225719 (.n 49 12745 (.n 43 54890 .e .e) .e) (.n 67 2389 .e .e))) (.n 127 468951 (.n 103 402868 (.n 97 729448 (.n 79 100952 .e .e) .e) (.n 109 607428 .e .e)) (.n 151 388015 (.n 139 1604487 .e .e) (.n 157 620186 .e .e)))) (.n 277 5047143 (.n 211 8096658 (.n 193 6682684 (.n 181 3602768 (.n 169 2890338 .e .e) .e) (.n 199 6930891 .e .e)) (.n 241 1808027 (.n 229 6440111 (.n 223 6987808 .e .e) .e) (.n 271 2083361 .e .e))) (.n 337 5379915 (.n 313 2790724 (.n 307 25624929 (.n 283 13198419 .e .e) .e) (.n 331 10345640 .e .e)) (.n 349 38466062 (.n 343 4365758 .e .e) (.n 361 40017004 .e .e))))) (.n 613 109159557 (.n 487 71859494 (.n 421 67334256 (.n 397 35386697 (.n 379 36929604 (.n 373 36595509 .e .e) .e) (.n 409 12072291 .e .e)) (.n 457 29909791 (.n 439 44836310 (.n 433 57078654 .e .e) .e) (.n 463 9237839 .e .e))) (.n 571 157459772 (.n 541 15758635 (.n 523 94471399 (.n 499 57471245 .e .e) .e) (.n 547 54589079 .e .e)) (.n 601 199353428 (.n 577 65765241 .e .e) (.n 607 191360366 .e .e)))) (.n 739 392971600 (.n 673 232057035 (.n 643 168296136 (.n 631 60685292 (.n 619 166662515 .e .e) .e) (.n 661 125536025 .e .e)) (.n 727 20922941 (.n 709 337223060 (.n 691 317888951 .e .e) .e) (.n 733 298606417 .e .e))) (.n 811 35675497 (.n 769 243372806 (.n 757 31559411 (.n 751 195906827 .e .e) .e) (.n 787 364493104 .e .e)) (.n 829 175764126 (.n 823 248111754 .e .e) (.n 853 146635155 .e .e))))))

def cubeTreeaaaab : Dict := (.n 1423 27965710 (.n 1117 745113476 (.n 1009 462395552 (.n 937 450038257 (.n 907 507739752 (.n 883 586627100 (.n 877 652508199 .e .e) .e) (.n 919 22248227 .e .e)) (.n 991 695291885 (.n 967 886641759 (.n 961 121119276 .e .e) .e) (.n 997 145928811 .e .e))) (.n 1063 1121763669 (.n 1039 715872459 (.n 1033 889946473 (.n 1021 271028448 .e .e) .e) (.n 1051 1048654676 .e .e)) (.n 1087 1240530825 (.n 1069 1137199251 .e .e) (.n 1093 337872985 .e .e)))) (.n 1279 1557334465 (.n 1201 384345730 (.n 1153 224816196 (.n 1129 953811973 (.n 1123 84570983 .e .e) .e) (.n 1171 856268077 .e .e)) (.n 1237 262374785 (.n 1231 1372420120 (.n 1213 829832146 .e .e) .e) (.n 1249 1291605606 .e .e))) (.n 1327 252976340 (.n 1303 1806424186 (.n 1297 797455060 (.n 1291 1641551432 .e .e) .e) (.n 1321 134056828 .e .e)) (.n 1381 1229584079 (.n 1369 2145602587 .e .e) (.n 1399 871247062 .e .e))))) (.n 1669 3122664695 (.n 1549 3422912765 (.n 1471 2339752721 (.n 1453 1228795659 (.n 1447 1141139707 (.n 1429 1355144427 .e .e) .e) (.n 1459 1574725979 .e .e)) (.n 1531 2429370487 (.n 1489 2797920300 (.n 1483 3092086026 .e .e) .e) (.n 1543 3547732989 .e .e))) (.n 1621 2594058188 (.n 1597 3199840895 (.n 1579 660191291 (.n 1567 3310185683 .e .e) .e) (.n 1609 1638389241 .e .e)) (.n 1657 1064610688 (.n 1627 3491612793 .e .e) (.n 1663 1452935783 .e .e)))) (.n 1783 4090083118 (.n 1747 1704849497 (.n 1723 4868572425 (.n 1699 420050058 (.n 1693 1336117684 .e .e) .e) (.n 1741 2257841292 .e .e)) (.n 1759 1571819765 (.n 1753 4483654563 .e .e) (.n 1777 227370591 .e .e))) (.n 1861 5249639566 (.n 1831 2714100267 (.n 1801 1549646815 (.n 1789 4657450854 .e .e) .e) (.n 1849 948493893 .e .e)) (.n 1873 6514090185 (.n 1867 1312163708 .e .e) (.n 1879 3791784832 .e .e))))))

def cubeTreeaaaa : Dict := (.n 859 216875087 cubeTreeaaaaa cubeTreeaaaab)

def cubeTreeaaaba : Dict := (.n 2521 6285544247 (.n 2221 4000993206 (.n 2089 6618984355 (.n 2011 7059854191 (.n 1993 7564237122 (.n 1987 159967363 (.n 1951 5242309914 .e .e) .e) (.n 1999 3806240353 .e .e)) (.n 2053 4684103676 (.n 2029 2951656182 (.n 2017 7772697963 .e .e) .e) (.n 2083 7605484275 .e .e))) (.n 2161 660637528 (.n 2137 8980171315 (.n 2131 7694040834 (.n 2113 418660569 .e .e) .e) (.n 2143 2344020922 .e .e)) (.n 2197 9786832181 (.n 2179 4606579948 .e .e) (.n 2203 8961888569 .e .e)))) (.n 2371 8773445886 (.n 2287 11448740168 (.n 2269 4035191620 (.n 2251 7203357694 (.n 2239 5798704608 .e .e) .e) (.n 2281 10487709825 .e .e)) (.n 2341 4265874181 (.n 2311 1791173239 (.n 2293 8446588136 .e .e) .e) (.n 2347 12699618505 .e .e))) (.n 2437 5331943723 (.n 2389 12167260293 (.n 2383 3791888246 (.n 2377 4949805586 .e .e) .e) (.n 2401 125426579 .e .e)) (.n 2473 1397627740 (.n 2467 9565293515 .e .e) (.n 2503 1979774205 .e .e))))) (.n 2797 1222498269 (.n 2683 11750489036 (.n 2617 9196024891 (.n 2557 13137996355 (.n 2551 15943364646 (.n 2539 8612121344 .e .e) .e) (.n 2593 3770650663 .e .e)) (.n 2671 10628190491 (.n 2659 13155184512 (.n 2647 5795711822 .e .e) .e) (.n 2677 10390593039 .e .e))) (.n 2731 9786337796 (.n 2713 5901753470 (.n 2707 4935271031 (.n 2689 1370928665 .e .e) .e) (.n 2719 393861821 .e .e)) (.n 2767 3209978315 (.n 2749 6069108460 .e .e) (.n 2791 12831137139 .e .e)))) (.n 3019 7647082432 (.n 2887 12158579498 (.n 2851 22108031224 (.n 2833 3460048788 (.n 2803 3213453260 .e .e) .e) (.n 2857 7496795517 .e .e)) (.n 2971 25262094938 (.n 2953 21535856369 (.n 2917 20766485449 .e .e) .e) (.n 3001 20103491732 .e .e))) (.n 3079 2004442954 (.n 3061 4992076387 (.n 3049 26592498289 (.n 3037 19970040296 .e .e) .e) (.n 3067 13496802896 .e .e)) (.n 3121 24978623639 (.n 3109 2516471086 .e .e) (.n 3163 24872653753 .e .e))))))

def cubeTreeaaabb : Dict := (.n 3709 34350571184 (.n 3463 34265527277 (.n 3313 24546752542 (.n 3253 14171807288 (.n 3217 16203080597 (.n 3187 27319511403 (.n 3181 14096501566 .e .e) .e) (.n 3229 23060216226 .e .e)) (.n 3301 30896433840 (.n 3271 30399421949 (.n 3259 20367690122 .e .e) .e) (.n 3307 1258049111 .e .e))) (.n 3373 23547396747 (.n 3343 3472239448 (.n 3331 35139484069 (.n 3319 29523146829 .e .e) .e) (.n 3361 35706191156 .e .e)) (.n 3433 39791169142 (.n 3391 33958326864 .e .e) (.n 3457 27464449796 .e .e)))) (.n 3583 36902312605 (.n 3529 36645282033 (.n 3511 24441697833 (.n 3499 16425531118 (.n 3469 5908940381 .e .e) .e) (.n 3517 2953700469 .e .e)) (.n 3559 35112400741 (.n 3547 12861273084 (.n 3541 42906944823 .e .e) .e) (.n 3571 21778268125 .e .e))) (.n 3643 44437664994 (.n 3631 19529317968 (.n 3613 35902361520 (.n 3607 15252975595 .e .e) .e) (.n 3637 32965358568 .e .e)) (.n 3691 14199973174 (.n 3673 31833869179 .e .e) (.n 3697 17146048556 .e .e))))) (.n 4027 53983653093 (.n 3877 33361674843 (.n 3769 5767653092 (.n 3733 3964161403 (.n 3727 9747237845 (.n 3721 47555695972 .e .e) .e) (.n 3739 1413078185 .e .e)) (.n 3847 49874068050 (.n 3823 8485378148 (.n 3793 42749291561 .e .e) .e) (.n 3853 19665512077 .e .e))) (.n 3943 36525747325 (.n 3919 16008166190 (.n 3907 57730413954 (.n 3889 45032980947 .e .e) .e) (.n 3931 59053119373 .e .e)) (.n 4003 59392177214 (.n 3967 7131125501 .e .e) (.n 4021 7299408344 .e .e)))) (.n 4177 46625955510 (.n 4111 68494317473 (.n 4093 64225610995 (.n 4057 63457975087 (.n 4051 4296553756 .e .e) .e) (.n 4099 34368018264 .e .e)) (.n 4153 69945577180 (.n 4129 35274866860 .e .e) (.n 4159 26388872289 .e .e))) (.n 4261 23413910193 (.n 4231 6288901534 (.n 4219 36047769186 (.n 4201 12479893067 .e .e) .e) (.n 4243 3851838724 .e .e)) (.n 4297 56168828550 (.n 4273 3881008356 .e .e) (.n 4327 14465453352 .e .e))))))

def cubeTreeaaab : Dict := (.n 3169 17626548711 cubeTreeaaaba cubeTreeaaabb)

def cubeTreeaaa : Dict := (.n 1933 1032119708 cubeTreeaaaa cubeTreeaaab)

def cubeTreeaabaa : Dict := (.n 4993 44580087414 (.n 4651 45232493516 (.n 4519 64092293280 (.n 4447 41116989027 (.n 4423 2602458014 (.n 4363 50470953997 (.n 4357 61838360329 .e .e) .e) (.n 4441 69732850195 .e .e)) (.n 4507 77538538299 (.n 4489 24464064809 (.n 4483 64228014243 .e .e) .e) (.n 4513 5823771327 .e .e))) (.n 4597 80960190750 (.n 4567 18833710951 (.n 4561 90587776253 (.n 4549 21999383191 .e .e) .e) (.n 4591 33642700155 .e .e)) (.n 4621 68851171075 (.n 4603 17383459110 .e .e) (.n 4639 20961506501 .e .e)))) (.n 4831 3244731695 (.n 4759 22070586049 (.n 4723 88359581708 (.n 4663 75227187394 (.n 4657 78433737113 .e .e) .e) (.n 4729 74433227110 .e .e)) (.n 4801 1556280336 (.n 4789 94189228041 (.n 4783 45317949720 .e .e) .e) (.n 4813 26303815931 .e .e))) (.n 4951 42864843897 (.n 4909 15479415435 (.n 4903 73560505631 (.n 4861 111642884478 .e .e) .e) (.n 4933 9488261918 .e .e)) (.n 4969 39467872019 (.n 4957 91336336761 .e .e) (.n 4987 57050962408 .e .e))))) (.n 5347 57331997638 (.n 5167 78114163090 (.n 5077 91357071441 (.n 5023 19636481360 (.n 5011 78762275335 (.n 4999 57905823531 .e .e) .e) (.n 5059 110137839086 .e .e)) (.n 5113 3739147339 (.n 5107 128051624993 (.n 5101 121293950221 .e .e) .e) (.n 5119 116490139645 .e .e))) (.n 5233 18137692130 (.n 5209 3418944407 (.n 5197 70489234496 (.n 5179 51214078975 .e .e) .e) (.n 5227 109169659793 .e .e)) (.n 5323 85198446083 (.n 5281 145322120746 .e .e) (.n 5329 101484718014 .e .e)))) (.n 5521 101546167450 (.n 5437 112126020859 (.n 5419 91733866645 (.n 5413 75136124512 (.n 5407 143181358051 .e .e) .e) (.n 5431 4675796894 .e .e)) (.n 5479 102936764660 (.n 5449 106115971879 (.n 5443 57855358423 .e .e) .e) (.n 5503 28374054031 .e .e))) (.n 5581 102885072654 (.n 5563 44943590393 (.n 5557 75542208015 (.n 5527 9197516490 .e .e) .e) (.n 5569 107997117676 .e .e)) (.n 5641 134534549521 (.n 5623 72954270019 .e .e) (.n 5647 57909547093 .e .e))))))

def cubeTreeaabab : Dict := (.n 6301 28516823729 (.n 6007 211162923429 (.n 5821 140597908309 (.n 5737 45152259384 (.n 5689 93607063573 (.n 5683 167237456643 (.n 5659 159731863340 .e .e) .e) (.n 5701 4908572627 .e .e)) (.n 5779 144591513193 (.n 5749 93693487153 (.n 5743 79832679781 .e .e) .e) (.n 5791 3920222166 .e .e))) (.n 5869 25376092285 (.n 5851 127890348828 (.n 5839 54930071078 (.n 5827 153372803189 .e .e) .e) (.n 5857 5424251760 .e .e)) (.n 5923 197809967719 (.n 5881 22058277539 .e .e) (.n 5953 134137147848 .e .e)))) (.n 6163 228122341586 (.n 6079 133031880177 (.n 6067 21791179580 (.n 6043 33139998435 (.n 6037 21657956359 .e .e) .e) (.n 6073 126878870550 .e .e)) (.n 6133 216899962965 (.n 6121 129870006424 (.n 6091 142604359702 .e .e) .e) (.n 6151 71222964758 .e .e))) (.n 6241 144863833854 (.n 6217 191897050311 (.n 6211 144811172614 (.n 6199 44859241532 .e .e) .e) (.n 6229 139467089192 .e .e)) (.n 6271 59597752657 (.n 6247 49837492217 .e .e) (.n 6277 207187776851 .e .e))))) (.n 6619 241774872128 (.n 6451 61277062633 (.n 6373 22538791907 (.n 6361 69704525772 (.n 6343 15192767957 (.n 6337 143469928941 .e .e) .e) (.n 6367 103921757835 .e .e)) (.n 6421 171779250116 (.n 6397 239407520781 (.n 6379 248271959537 .e .e) .e) (.n 6427 10377827893 .e .e))) (.n 6553 273858447156 (.n 6529 32336232005 (.n 6481 265460197836 (.n 6469 123709457770 .e .e) .e) (.n 6547 142900753130 .e .e)) (.n 6577 229393330529 (.n 6571 188032908101 .e .e) (.n 6607 161008689817 .e .e)))) (.n 6763 149979081414 (.n 6691 195261109084 (.n 6673 92510505744 (.n 6661 185172085776 (.n 6637 59296467123 .e .e) .e) (.n 6679 99680524598 .e .e)) (.n 6709 46388746862 (.n 6703 31830801957 .e .e) (.n 6733 36833790328 .e .e))) (.n 6841 214841647629 (.n 6823 251856322198 (.n 6793 59949091215 (.n 6781 169312702449 .e .e) .e) (.n 6829 164528845632 .e .e)) (.n 6871 229519692305 (.n 6859 248630452208 .e .e) (.n 6883 285227871350 .e .e))))))

def cubeTreeaaba : Dict := (.n 5653 177153146477 cubeTreeaabaa cubeTreeaabab)

def cubeTreeaabba : Dict := (.n 7639 235045041601 (.n 7309 258346534989 (.n 7129 267389687659 (.n 6997 53065099333 (.n 6967 194918133598 (.n 6961 128872541586 (.n 6949 77772505028 .e .e) .e) (.n 6991 154496062334 .e .e)) (.n 7057 130435632327 (.n 7039 183331642820 (.n 7027 130171666955 .e .e) .e) (.n 7069 72355895624 .e .e))) (.n 7219 50497829988 (.n 7207 79558672871 (.n 7177 145106438726 (.n 7159 365848444467 .e .e) .e) (.n 7213 340071930722 .e .e)) (.n 7243 243509358829 (.n 7237 165094856823 .e .e) (.n 7297 376826307394 .e .e)))) (.n 7489 205649550047 (.n 7393 153223175678 (.n 7351 144447988458 (.n 7333 287829905705 (.n 7321 296976078554 .e .e) .e) (.n 7369 352722888914 .e .e)) (.n 7459 414079954655 (.n 7417 406780336752 (.n 7411 386944926644 .e .e) .e) (.n 7477 160661075894 .e .e))) (.n 7573 314810391418 (.n 7549 295148048199 (.n 7537 209041153710 (.n 7507 406427968373 .e .e) .e) (.n 7561 180161818000 .e .e)) (.n 7603 69372054218 (.n 7591 98961422927 .e .e) (.n 7621 348442021430 .e .e))))) (.n 8011 502625945433 (.n 7789 443209008845 (.n 7717 150813907172 (.n 7687 280574945671 (.n 7681 91851973187 (.n 7669 367417657865 .e .e) .e) (.n 7699 369601665357 .e .e)) (.n 7753 421014672318 (.n 7741 304988247698 (.n 7723 438680937437 .e .e) .e) (.n 7759 326473578358 .e .e))) (.n 7933 277888216249 (.n 7879 277913126459 (.n 7873 180528744466 (.n 7867 99748317106 .e .e) .e) (.n 7927 208542656531 .e .e)) (.n 7963 357626871205 (.n 7951 167272644072 .e .e) (.n 7993 320921637387 .e .e)))) (.n 8209 461839572936 (.n 8101 352129830099 (.n 8059 183326502475 (.n 8053 509366433771 (.n 8017 237538531106 .e .e) .e) (.n 8089 455427327134 .e .e)) (.n 8179 510377626887 (.n 8167 488097595480 (.n 8161 240763520047 .e .e) .e) (.n 8191 12145221902 .e .e))) (.n 8287 390506562434 (.n 8263 480903923508 (.n 8233 241855176299 (.n 8221 320968706143 .e .e) .e) (.n 8269 371549330995 .e .e)) (.n 8311 366349415702 (.n 8293 446705515550 .e .e) (.n 8317 129184047551 .e .e))))))

def cubeTreeaabbb : Dict := (.n 9001 232443891834 (.n 8677 633988566704 (.n 8527 520700743781 (.n 8431 551499075036 (.n 8389 370272501224 (.n 8377 84092717987 (.n 8353 420805317546 .e .e) .e) (.n 8419 213839970736 .e .e)) (.n 8467 152162408780 (.n 8461 603589112008 (.n 8443 191195199735 .e .e) .e) (.n 8521 56665666445 .e .e))) (.n 8623 181896912359 (.n 8581 399688693907 (.n 8563 462457804977 (.n 8539 613003751112 .e .e) .e) (.n 8599 12837615462 .e .e)) (.n 8641 549526596377 (.n 8629 123006577498 .e .e) (.n 8647 178059830553 .e .e)))) (.n 8821 426726867476 (.n 8731 211137383550 (.n 8713 451137558998 (.n 8707 267018327974 (.n 8689 510575542480 .e .e) .e) (.n 8719 41236351682 .e .e)) (.n 8779 542667920255 (.n 8761 415956277212 (.n 8737 545120172795 .e .e) .e) (.n 8803 624752551475 .e .e))) (.n 8923 649564425022 (.n 8887 589478198794 (.n 8863 690126814490 (.n 8839 85862377320 .e .e) .e) (.n 8893 527135581581 .e .e)) (.n 8941 45123399015 (.n 8929 383881795601 .e .e) (.n 8971 96173039301 .e .e))))) (.n 9319 303001031853 (.n 9133 308531825709 (.n 9067 624041237892 (.n 9043 459232748474 (.n 9013 205639851870 (.n 9007 13006408513 .e .e) .e) (.n 9049 197485758593 .e .e)) (.n 9109 639846593420 (.n 9103 453217801254 (.n 9091 115248642308 .e .e) .e) (.n 9127 190922373799 .e .e))) (.n 9199 157217461790 (.n 9181 404124477726 (.n 9157 385439671146 (.n 9151 651737380620 .e .e) .e) (.n 9187 57393351121 .e .e)) (.n 9277 609147058692 (.n 9241 255941287014 .e .e) (.n 9283 260969897795 .e .e)))) (.n 9433 247379582682 (.n 9397 588681212160 (.n 9349 337562148696 (.n 9343 129579506169 (.n 9337 133607347847 .e .e) .e) (.n 9391 99000788921 .e .e)) (.n 9409 8367202839 (.n 9403 58472274237 .e .e) (.n 9421 17981285735 .e .e))) (.n 9601 561827864657 (.n 9511 253444371538 (.n 9463 244915453446 (.n 9439 805047328407 .e .e) .e) (.n 9547 779400840810 .e .e)) (.n 9619 796568951384 (.n 9613 543126588146 .e .e) (.n 9631 179675545894 .e .e))))))

def cubeTreeaabb : Dict := (.n 8329 248379447330 cubeTreeaabba cubeTreeaabbb)

def cubeTreeaab : Dict := (.n 6907 115008907291 cubeTreeaaba cubeTreeaabb)

def cubeTreeaa : Dict := (.n 4339 40937693369 cubeTreeaaa cubeTreeaab)

def cubeTreeabaaa : Dict := (.n 10357 929435242177 (.n 9931 691308363205 (.n 9787 909606012127 (.n 9721 857770525824 (.n 9679 51902651179 (.n 9661 724827060449 (.n 9649 264142117374 .e .e) .e) (.n 9697 45041705688 .e .e)) (.n 9769 351159003385 (.n 9739 559941556723 (.n 9733 101012359101 .e .e) .e) (.n 9781 393181678355 .e .e))) (.n 9871 70999755655 (.n 9829 795642926692 (.n 9817 344139742462 (.n 9811 809458211250 .e .e) .e) (.n 9859 247773968151 .e .e)) (.n 9901 19509900995 (.n 9883 475686695721 .e .e) (.n 9907 740353508199 .e .e)))) (.n 10141 522016439149 (.n 10039 400011625950 (.n 9973 575155859661 (.n 9967 509626951469 (.n 9949 944123200109 .e .e) .e) (.n 10009 289345153347 .e .e)) (.n 10099 8642954732 (.n 10093 652571882890 (.n 10069 74547960036 .e .e) .e) (.n 10111 289361302347 .e .e))) (.n 10273 653162400373 (.n 10243 284077680456 (.n 10177 537390568018 (.n 10159 1017575642155 .e .e) .e) (.n 10267 749252630533 .e .e)) (.n 10321 697305808497 (.n 10303 21550909039 .e .e) (.n 10333 154414739684 .e .e))))) (.n 10711 652317388271 (.n 10567 25217884880 (.n 10459 1040965544400 (.n 10429 1025300892449 (.n 10399 155544798596 (.n 10369 766028075094 .e .e) .e) (.n 10453 529896677326 .e .e)) (.n 10513 1109239098314 (.n 10501 962550026890 (.n 10477 459234634290 .e .e) .e) (.n 10531 1163374234971 .e .e))) (.n 10651 1052284591940 (.n 10627 967292938420 (.n 10609 336508960699 (.n 10597 1087017088185 .e .e) .e) (.n 10639 712072626308 .e .e)) (.n 10663 146305474444 (.n 10657 884626871664 .e .e) (.n 10687 881490690965 .e .e)))) (.n 10891 344761680850 (.n 10789 1073601587207 (.n 10753 246713311069 (.n 10729 538500038446 (.n 10723 213111629407 .e .e) .e) (.n 10771 643289628323 .e .e)) (.n 10861 288439572112 (.n 10837 1055164644 (.n 10831 533287691518 .e .e) .e) (.n 10867 366244163309 .e .e))) (.n 10987 969482627039 (.n 10939 1060160708780 (.n 10909 895839624227 (.n 10903 918293902732 .e .e) .e) (.n 10957 1297138702010 .e .e)) (.n 11047 930930695073 (.n 10993 1159998370803 .e .e) (.n 11059 375577362357 .e .e))))))

def cubeTreeabaab : Dict := (.n 11827 247823147836 (.n 11437 1331460421156 (.n 11251 210980510384 (.n 11149 239018329221 (.n 11119 66937043086 (.n 11113 1124755564374 (.n 11083 318650478521 .e .e) .e) (.n 11131 26145071927 .e .e)) (.n 11197 792633090290 (.n 11173 214785829336 (.n 11161 369291518072 .e .e) .e) (.n 11239 531533731174 .e .e))) (.n 11317 8861571680 (.n 11299 43047027391 (.n 11287 1097906299989 (.n 11257 1425250558154 .e .e) .e) (.n 11311 1289495394897 .e .e)) (.n 11353 394875557133 (.n 11329 316607227674 .e .e) (.n 11383 1211513329794 .e .e)))) (.n 11617 936109957132 (.n 11503 522599799728 (.n 11491 559449965333 (.n 11467 660536423143 (.n 11443 350560335583 .e .e) .e) (.n 11497 262402542652 .e .e)) (.n 11587 1130138564153 (.n 11551 809671653134 (.n 11527 653160758877 .e .e) .e) (.n 11593 847310558551 .e .e))) (.n 11731 698051206057 (.n 11701 32339293533 (.n 11689 452183243090 (.n 11677 316949516820 .e .e) .e) (.n 11719 463518677811 .e .e)) (.n 11779 995237204506 (.n 11743 259601958550 .e .e) (.n 11821 496831195484 .e .e))))) (.n 12163 494303816392 (.n 11971 176354733223 (.n 11887 1335176034249 (.n 11863 90362478032 (.n 11839 989189509689 (.n 11833 117315158567 .e .e) .e) (.n 11881 136043403878 .e .e)) (.n 11953 942327379979 (.n 11941 547112895598 (.n 11923 1288473351710 .e .e) .e) (.n 11959 647051037274 .e .e))) (.n 12073 274403758859 (.n 12043 1228932658407 (.n 12037 898911901523 (.n 12007 1693638698506 .e .e) .e) (.n 12049 118819468450 .e .e)) (.n 12109 1077513538758 (.n 12097 1268438833768 .e .e) (.n 12157 550070628345 .e .e)))) (.n 12379 418732380782 (.n 12289 944251324955 (.n 12253 793092923730 (.n 12241 1664886606234 (.n 12211 1787808467826 .e .e) .e) (.n 12277 2284073265 .e .e)) (.n 12343 268940180792 (.n 12301 797445002076 .e .e) (.n 12373 1540829070606 .e .e))) (.n 12451 727019002446 (.n 12421 626234706547 (.n 12409 1378866310638 (.n 12391 60053774228 .e .e) .e) (.n 12433 34473998939 .e .e)) (.n 12487 98891368287 (.n 12457 381499812010 .e .e) (.n 12511 714259535579 .e .e))))))

def cubeTreeabaa : Dict := (.n 11071 1175753689692 cubeTreeabaaa cubeTreeabaab)

def cubeTreeababa : Dict := (.n 13177 159139357858 (.n 12823 955536346741 (.n 12637 1513287568395 (.n 12583 61715580948 (.n 12553 1851258159339 (.n 12547 986517253713 (.n 12541 652353579777 .e .e) .e) (.n 12577 465683382831 .e .e)) (.n 12613 1225646274113 (.n 12601 67589662174 (.n 12589 1084983704326 .e .e) .e) (.n 12619 1935170467784 .e .e))) (.n 12757 383763848669 (.n 12721 1318113334705 (.n 12703 475661920206 (.n 12697 338351620135 .e .e) .e) (.n 12739 1956239736183 .e .e)) (.n 12781 1194755511101 (.n 12763 1752697847813 .e .e) (.n 12799 542833345486 .e .e)))) (.n 13003 1000123022309 (.n 12907 1945548670231 (.n 12853 1090311293882 (.n 12841 1349159499927 (.n 12829 1062787181586 .e .e) .e) (.n 12889 1568607901144 .e .e)) (.n 12973 1595651505525 (.n 12967 1827404964601 (.n 12919 1065840111891 .e .e) .e) (.n 12979 602552386715 .e .e))) (.n 13099 1601252266819 (.n 13063 2057485368175 (.n 13033 1823821331393 (.n 13009 911476351555 .e .e) .e) (.n 13093 2200772592648 .e .e)) (.n 13159 1685476527751 (.n 13147 1045129881553 .e .e) (.n 13171 976095688916 .e .e))))) (.n 13591 391244723227 (.n 13381 475234908441 (.n 13291 1972410626693 (.n 13249 443813117017 (.n 13219 1886001608527 (.n 13183 682368603510 .e .e) .e) (.n 13267 632079601995 .e .e)) (.n 13327 2172964448612 (.n 13309 1576252508338 (.n 13297 895592050377 .e .e) .e) (.n 13339 421213314545 .e .e))) (.n 13477 2243556412358 (.n 13417 672832327389 (.n 13411 1888428329770 (.n 13399 1632097066585 .e .e) .e) (.n 13441 737452026195 .e .e)) (.n 13537 1303861976485 (.n 13513 886868219918 .e .e) (.n 13567 1736597192361 .e .e)))) (.n 13729 1796273701176 (.n 13681 1447810984175 (.n 13633 1632223503752 (.n 13627 1154669219274 (.n 13597 1988520105785 .e .e) .e) (.n 13669 681054098286 .e .e)) (.n 13711 441206780571 (.n 13693 1404635206314 (.n 13687 1342148500916 .e .e) .e) (.n 13723 736827645704 .e .e))) (.n 13873 645412919725 (.n 13807 44802058511 (.n 13789 505246258684 (.n 13759 2564742200644 .e .e) .e) (.n 13831 1705914716842 .e .e)) (.n 13903 652765826640 (.n 13879 627699962276 .e .e) (.n 13921 150764285773 .e .e))))))

def cubeTreeababb : Dict := (.n 14731 3109636782702 (.n 14389 2503820118570 (.n 14173 1884969510388 (.n 14071 917595572462 (.n 14011 821187053260 (.n 13999 1937836995818 (.n 13963 558113482841 .e .e) .e) (.n 14029 2710891919490 .e .e)) (.n 14143 1318377477151 (.n 14107 2186788929452 (.n 14083 516375750208 .e .e) .e) (.n 14149 492261122460 .e .e))) (.n 14293 2023498449397 (.n 14251 1390962011221 (.n 14221 2151984917807 (.n 14197 1807252660148 .e .e) .e) (.n 14281 48746737195 .e .e)) (.n 14341 918359282564 (.n 14323 263807201103 .e .e) (.n 14347 179100888339 .e .e)))) (.n 14533 1289256370095 (.n 14437 2555606988205 (.n 14419 2134198717102 (.n 14407 1523539914177 (.n 14401 479754310109 .e .e) .e) (.n 14431 1940842205799 .e .e)) (.n 14479 2566561221080 (.n 14461 1641743572544 (.n 14449 734956626732 .e .e) .e) (.n 14503 2708976383952 .e .e))) (.n 14629 1355623209193 (.n 14563 1826744213750 (.n 14557 2518324763518 (.n 14551 2915336797063 .e .e) .e) (.n 14593 2856126380132 .e .e)) (.n 14683 1352383554045 (.n 14653 805023185540 .e .e) (.n 14713 1217004228115 .e .e))))) (.n 15121 692183151756 (.n 14923 2026216170677 (.n 14821 309965747909 (.n 14779 11828308246 (.n 14767 1535420502633 (.n 14737 2932226447560 .e .e) .e) (.n 14797 1080883179391 .e .e)) (.n 14869 311576617552 (.n 14851 2320763476597 (.n 14827 1343924922509 .e .e) .e) (.n 14887 2063751679163 .e .e))) (.n 15031 1163367262673 (.n 14983 2531797545825 (.n 14947 2046688253502 (.n 14929 2730225251385 .e .e) .e) (.n 15013 1782176625498 .e .e)) (.n 15073 216487927656 (.n 15061 2441271614674 .e .e) (.n 15091 684302643535 .e .e)))) (.n 15277 2878927380696 (.n 15217 1784943673763 (.n 15193 749300405433 (.n 15187 2273174991073 (.n 15139 2961202087467 .e .e) .e) (.n 15199 88350388246 .e .e)) (.n 15259 643553208002 (.n 15241 2833017864801 .e .e) (.n 15271 3455248492374 .e .e))) (.n 15331 1876364115425 (.n 15313 669932443859 (.n 15307 1873794987641 (.n 15289 812292133542 .e .e) .e) (.n 15319 2058930646336 .e .e)) (.n 15361 2120459481878 (.n 15349 687257057741 .e .e) (.n 15373 2301473389921 .e .e))))))

def cubeTreeabab : Dict := (.n 13933 1335178637358 cubeTreeababa cubeTreeababb)

def cubeTreeaba : Dict := (.n 12517 142032633727 cubeTreeabaa cubeTreeabab)

def cubeTreeabbaa : Dict := (.n 16111 3358777650522 (.n 15739 1118293770117 (.n 15607 942871319081 (.n 15511 3592334663495 (.n 15451 1348283173492 (.n 15439 712086149130 (.n 15427 861079809067 .e .e) .e) (.n 15493 881999189301 .e .e)) (.n 15583 1360312533157 (.n 15559 2327778920220 (.n 15541 2587140899423 .e .e) .e) (.n 15601 2420352005298 .e .e))) (.n 15667 2591142589185 (.n 15649 748398761189 (.n 15643 3682329084643 (.n 15619 2225161868435 .e .e) .e) (.n 15661 814941814632 .e .e)) (.n 15727 3409632583514 (.n 15679 3809422436246 .e .e) (.n 15733 3179400650086 .e .e)))) (.n 15919 3749074784935 (.n 15877 2234107328374 (.n 15823 1368599977791 (.n 15817 3655799302784 (.n 15787 795481278325 .e .e) .e) (.n 15859 648493945586 .e .e)) (.n 15907 1987512686346 (.n 15901 4161237745 (.n 15889 228550777245 .e .e) .e) (.n 15913 2670519220733 .e .e))) (.n 16057 2241170710000 (.n 15991 422300182288 (.n 15973 1897369851293 (.n 15937 3282023219739 .e .e) .e) (.n 16033 2167582760961 .e .e)) (.n 16069 439590451745 (.n 16063 3299714039594 .e .e) (.n 16087 1622253650641 .e .e))))) (.n 16519 1483714906942 (.n 16339 2650493866842 (.n 16231 1497537809877 (.n 16183 2908101413017 (.n 16141 2800823625980 (.n 16129 2797794631416 .e .e) .e) (.n 16189 3890825356268 .e .e)) (.n 16273 388453302898 (.n 16267 218620067570 (.n 16249 3294512883318 .e .e) .e) (.n 16333 4085297059239 .e .e))) (.n 16417 1936946166464 (.n 16381 1833619743882 (.n 16369 116633283740 (.n 16363 764348408245 .e .e) .e) (.n 16411 1427794868317 .e .e)) (.n 16453 1232301224858 (.n 16447 527705205856 .e .e) (.n 16477 2598892625090 .e .e)))) (.n 16729 1402838653583 (.n 16633 3876602175555 (.n 16573 2701035830368 (.n 16567 1505692621831 (.n 16561 2907193634135 .e .e) .e) (.n 16603 3088772549513 .e .e)) (.n 16693 2013111430558 (.n 16657 3828528194847 (.n 16651 1115422417083 .e .e) .e) (.n 16699 3533451987207 .e .e))) (.n 16831 1522289753297 (.n 16759 658650051307 (.n 16747 491486913103 (.n 16741 2895361091283 .e .e) .e) (.n 16807 1896381773116 .e .e)) (.n 16879 1588419364379 (.n 16843 3437908930580 .e .e) (.n 16903 4223385498294 .e .e))))))

def cubeTreeabbab : Dict := (.n 17551 132539220111 (.n 17257 2496886100755 (.n 17053 71746301424 (.n 16993 682557692317 (.n 16981 3053976206801 (.n 16963 3266393538349 (.n 16927 2158051286566 .e .e) .e) (.n 16987 3738942109837 .e .e)) (.n 17041 2162629982828 (.n 17029 2716223842003 (.n 17011 4368605323644 .e .e) .e) (.n 17047 1710986250473 .e .e))) (.n 17191 2832629891036 (.n 17137 4021182669257 (.n 17107 423318784698 (.n 17077 151426759075 .e .e) .e) (.n 17167 2366702602226 .e .e)) (.n 17209 449486971365 (.n 17203 715823191068 .e .e) (.n 17239 2565245596228 .e .e)))) (.n 17419 3954441554527 (.n 17359 3922642017123 (.n 17317 4541221926765 (.n 17299 4559333539404 (.n 17293 5092780320015 .e .e) .e) (.n 17341 3275589809834 .e .e)) (.n 17389 3425830289131 (.n 17383 364009970940 (.n 17377 2742453400777 .e .e) .e) (.n 17401 3373273084140 .e .e))) (.n 17491 3734081619599 (.n 17449 4882622817537 (.n 17443 4750566531226 (.n 17431 4172939905265 .e .e) .e) (.n 17467 576774904269 .e .e)) (.n 17509 352470784887 (.n 17497 5071517887027 .e .e) (.n 17539 4304875463276 .e .e))))) (.n 17923 4659357550291 (.n 17749 2623651834366 (.n 17659 3544645150595 (.n 17599 2794235781620 (.n 17581 1921115425242 (.n 17569 3761051117230 .e .e) .e) (.n 17623 1751992564072 .e .e)) (.n 17713 1715808980683 (.n 17707 3582472002440 (.n 17683 3425383130630 .e .e) .e) (.n 17737 3017886667926 .e .e))) (.n 17851 2988822394233 (.n 17827 213896730339 (.n 17791 2277962855895 (.n 17761 1910602303169 .e .e) .e) (.n 17839 3384895375267 .e .e)) (.n 17881 2776055094530 (.n 17863 4219048025650 .e .e) (.n 17911 664644650566 .e .e)))) (.n 18061 1451943773854 (.n 17989 3660504402090 (.n 17971 2346267819633 (.n 17959 2174791268809 (.n 17929 1893781023070 .e .e) .e) (.n 17977 4369592426937 .e .e)) (.n 18043 182992376058 (.n 18013 2458553977867 .e .e) (.n 18049 3385951582942 .e .e))) (.n 18169 4711265706871 (.n 18127 384878259517 (.n 18121 3000793962382 (.n 18097 2316696268103 .e .e) .e) (.n 18133 345429305623 .e .e)) (.n 18199 2058966938275 (.n 18181 2649068933676 .e .e) (.n 18211 3292171024782 .e .e))))))

def cubeTreeabba : Dict := (.n 16921 3176431030476 cubeTreeabbaa cubeTreeabbab)

def cubeTreeabbba : Dict := (.n 19081 3767042970154 (.n 18523 601539602245 (.n 18397 5906738009499 (.n 18301 768377290463 (.n 18253 5365072064678 (.n 18229 5243914912840 (.n 18223 2771107179988 .e .e) .e) (.n 18289 6079970973397 .e .e)) (.n 18367 1734249535346 (.n 18313 1104087299864 (.n 18307 3755495107977 .e .e) .e) (.n 18379 3971231437951 .e .e))) (.n 18457 2168770990569 (.n 18439 2979055442444 (.n 18433 3631538612722 (.n 18427 3784875787112 .e .e) .e) (.n 18451 104644059778 .e .e)) (.n 18493 3546198417831 (.n 18481 5307940545720 .e .e) (.n 18517 4717728154905 .e .e)))) (.n 18793 4009840691754 (.n 18661 752384826982 (.n 18583 3035376990456 (.n 18553 1610997653659 (.n 18541 442145438862 .e .e) .e) (.n 18637 4040123749304 .e .e)) (.n 18757 4595158742209 (.n 18691 4100318160321 (.n 18679 2963506091009 .e .e) .e) (.n 18787 828544542843 .e .e))) (.n 18979 5771956795744 (.n 18919 4911093206209 (.n 18913 1281061993420 (.n 18859 2623023073751 .e .e) .e) (.n 18973 5377354896993 .e .e)) (.n 19051 4978498392765 (.n 19009 4390388531215 .e .e) (.n 19069 1985840922326 .e .e))))) (.n 19429 556417479608 (.n 19267 6165519536356 (.n 19213 3460029522125 (.n 19183 101937848558 (.n 19141 5547305552359 (.n 19087 4250346534666 .e .e) .e) (.n 19207 2080751985580 .e .e)) (.n 19237 5956915148873 (.n 19231 6937080502831 (.n 19219 6915192585291 .e .e) .e) (.n 19249 4512852152515 .e .e))) (.n 19381 5387063953561 (.n 19321 4476477293495 (.n 19309 2778237264338 (.n 19273 4067606424252 .e .e) .e) (.n 19333 5433712279293 .e .e)) (.n 19417 14232589390 (.n 19387 4013734744253 .e .e) (.n 19423 6631393038487 .e .e)))) (.n 19543 2774891009571 (.n 19483 2415328791485 (.n 19471 2368764956563 (.n 19447 7117405717683 (.n 19441 1642987605639 .e .e) .e) (.n 19477 5485375220666 .e .e)) (.n 19507 6600663206090 (.n 19501 5390851878275 (.n 19489 3232260075244 .e .e) .e) (.n 19531 5691050539683 .e .e))) (.n 19687 761700164064 (.n 19609 5005388185455 (.n 19603 1886611607699 (.n 19597 4710337490370 .e .e) .e) (.n 19681 4782066590012 .e .e)) (.n 19717 7007598385079 (.n 19699 34007425192 .e .e) (.n 19753 6744174703999 .e .e))))))

def cubeTreeabbbb : Dict := (.n 20509 6775778536250 (.n 20107 7609505290066 (.n 19963 4268267309328 (.n 19843 5906116532585 (.n 19813 3944557452771 (.n 19801 5361227629243 (.n 19777 5272136841284 .e .e) .e) (.n 19819 4283532448167 .e .e)) (.n 19891 919593486686 (.n 19867 3215692075872 (.n 19861 4723779923263 .e .e) .e) (.n 19927 6165117584410 .e .e))) (.n 20047 3164154428302 (.n 20023 113466176639 (.n 20011 7311131400266 (.n 19993 4702086115763 .e .e) .e) (.n 20029 7109491496747 .e .e)) (.n 20089 2276477058300 (.n 20071 2422747964906 .e .e) (.n 20101 2696096253207 .e .e)))) (.n 20341 2835163126086 (.n 20173 1082490533426 (.n 20149 3429112494305 (.n 20143 1414711052784 (.n 20113 6241648239292 .e .e) .e) (.n 20161 7370151406975 .e .e)) (.n 20287 1501006202975 (.n 20269 3815159945101 (.n 20233 4071267416336 .e .e) .e) (.n 20323 7488578059440 .e .e))) (.n 20407 5049171565191 (.n 20359 735606318230 (.n 20353 6008296444140 (.n 20347 2935341883867 .e .e) .e) (.n 20389 2095778227886 .e .e)) (.n 20443 449662318313 (.n 20431 3156851165759 .e .e) (.n 20479 7096596411500 .e .e))))) (.n 20929 1046836848752 (.n 20719 3300421760516 (.n 20593 121714473883 (.n 20551 3206900368518 (.n 20533 177684948605 (.n 20521 4383624567426 .e .e) .e) (.n 20563 6726599475384 .e .e)) (.n 20641 1795681098580 (.n 20611 1143199882271 (.n 20599 2086721504864 .e .e) .e) (.n 20707 7274868122209 .e .e))) (.n 20809 2387922211587 (.n 20749 8054627418084 (.n 20743 5595975008753 (.n 20731 3778559191607 .e .e) .e) (.n 20773 825813743064 .e .e)) (.n 20887 6899332515622 (.n 20857 1918615455135 .e .e) (.n 20899 9014060519433 .e .e)))) (.n 21067 1645381585464 (.n 21013 858675698257 (.n 20983 1053739481828 (.n 20959 394372995370 (.n 20947 1747928923871 .e .e) .e) (.n 21001 861066767703 .e .e)) (.n 21031 8409638897547 (.n 21019 522233695168 .e .e) (.n 21061 4332490438150 .e .e))) (.n 21169 2308071851110 (.n 21157 6369975741469 (.n 21139 1489022878224 (.n 21121 4566926834571 .e .e) .e) (.n 21163 6759555642794 .e .e)) (.n 21193 7486281978417 (.n 21187 339145060865 .e .e) (.n 21211 4588443821835 .e .e))))))

def cubeTreeabbb : Dict := (.n 19759 2984461960378 cubeTreeabbba cubeTreeabbbb)

def cubeTreeabb : Dict := (.n 18217 4622410114796 cubeTreeabba cubeTreeabbb)

def cubeTreeab : Dict := (.n 15391 734328305641 cubeTreeaba cubeTreeabb)

def cubeTreea : Dict := (.n 9643 79574474080 cubeTreeaa cubeTreeab)

def cubeTreebaaaa : Dict := (.n 21997 1161246653407 (.n 21601 5562043381842 (.n 21487 2458072000800 (.n 21379 506233033755 (.n 21313 6218027293098 (.n 21283 3508638941315 (.n 21277 1278412122836 .e .e) .e) (.n 21319 1215333139275 .e .e)) (.n 21433 8103420571998 (.n 21397 8541915437466 (.n 21391 4190430487317 .e .e) .e) (.n 21481 9743984973602 .e .e))) (.n 21529 4053054910331 (.n 21517 1467374866277 (.n 21499 9123432554569 (.n 21493 5986509153332 .e .e) .e) (.n 21523 6068061019612 .e .e)) (.n 21577 3456764364834 (.n 21559 9325361752220 .e .e) (.n 21589 505428043645 .e .e)))) (.n 21799 4724564556648 (.n 21727 10030644709465 (.n 21661 4869336998443 (.n 21649 8404540077182 (.n 21613 8848776319760 .e .e) .e) (.n 21673 2430677273536 .e .e)) (.n 21757 139649698211 (.n 21751 5546353506657 (.n 21739 1836710869565 .e .e) .e) (.n 21787 6419327902600 .e .e))) (.n 21937 2818106230272 (.n 21859 7780431977115 (.n 21841 2188939903823 (.n 21817 260801283357 .e .e) .e) (.n 21871 4413373445673 .e .e)) (.n 21961 6013379710736 (.n 21943 1556365210678 .e .e) (.n 21991 6158104894070 .e .e))))) (.n 22369 6909154864592 (.n 22147 5350078654591 (.n 22063 4798092432115 (.n 22039 3339531215902 (.n 22027 6109497254650 (.n 22003 3952739004652 .e .e) .e) (.n 22051 3538295305822 .e .e)) (.n 22123 1487301507699 (.n 22111 4154801175738 (.n 22093 4892068917543 .e .e) .e) (.n 22129 10443181735946 .e .e))) (.n 22273 4093184076194 (.n 22171 10073123217159 (.n 22159 7306607183379 (.n 22153 4442330909231 .e .e) .e) (.n 22189 6756538373323 .e .e)) (.n 22291 4669901500356 (.n 22279 1064014463097 .e .e) (.n 22303 7278460114722 .e .e)))) (.n 22567 3026037323733 (.n 22483 4074466530529 (.n 22447 2353601486595 (.n 22441 3919029102606 (.n 22381 1816558282381 .e .e) .e) (.n 22453 2107369882644 .e .e)) (.n 22543 5606060464559 (.n 22531 2381226705267 (.n 22501 589194606159 .e .e) .e) (.n 22549 906560642185 .e .e))) (.n 22669 2903869616094 (.n 22639 10448001483182 (.n 22621 4149693255491 (.n 22573 1127469542898 .e .e) .e) (.n 22651 11467058533946 .e .e)) (.n 22717 7304925334320 (.n 22699 4546400582257 .e .e) (.n 22741 8938786236809 .e .e))))))

def cubeTreebaaab : Dict := (.n 23623 1716794075828 (.n 23197 8683754257192 (.n 23029 8654133382650 (.n 22921 11369523527863 (.n 22807 7170555330976 (.n 22801 11596207094066 (.n 22783 10271398414345 .e .e) .e) (.n 22861 3272283544879 .e .e)) (.n 23011 10703885239003 (.n 22993 11224601410277 (.n 22963 9235440767098 .e .e) .e) (.n 23017 7978102264706 .e .e))) (.n 23131 8505353209031 (.n 23059 7190832553944 (.n 23053 9711459865670 (.n 23041 2744766579486 .e .e) .e) (.n 23071 3830706387760 .e .e)) (.n 23167 6899010882673 (.n 23143 9335334494570 .e .e) (.n 23173 6280697162124 .e .e)))) (.n 23473 6431715030805 (.n 23269 3523643305821 (.n 23227 45525104166 (.n 23209 2838970037949 (.n 23203 1167494184857 .e .e) .e) (.n 23251 10539940835376 .e .e)) (.n 23371 2042404271904 (.n 23311 3386259332466 (.n 23293 10142244122899 .e .e) .e) (.n 23431 11932333823560 .e .e))) (.n 23563 170458229783 (.n 23539 1368525195211 (.n 23509 9726777249168 (.n 23497 10334338998943 .e .e) .e) (.n 23557 2945483979571 .e .e)) (.n 23593 9387036607501 (.n 23581 7225476508100 .e .e) (.n 23599 10068647324827 .e .e))))) (.n 23929 2650614030364 (.n 23827 6410620654203 (.n 23719 4998619775071 (.n 23677 10808074436786 (.n 23671 3795177036914 (.n 23629 11199703372359 .e .e) .e) (.n 23689 12503418411120 .e .e)) (.n 23767 710625070875 (.n 23761 11209248235936 (.n 23743 3559621231115 .e .e) .e) (.n 23773 3375464536554 .e .e))) (.n 23893 8213474374357 (.n 23869 5966979799726 (.n 23857 3403553689397 (.n 23833 1275796770422 .e .e) .e) (.n 23887 446637535438 .e .e)) (.n 23911 6726704149132 (.n 23899 697476152993 .e .e) (.n 23917 9846259783668 .e .e)))) (.n 24091 7272968263425 (.n 24019 12720203003030 (.n 24001 13702119854083 (.n 23977 6904569393594 (.n 23971 12317750019399 .e .e) .e) (.n 24007 3387967574791 .e .e)) (.n 24049 808769501254 (.n 24043 7662623600693 .e .e) (.n 24061 10259183754648 .e .e))) (.n 24133 12043469027449 (.n 24109 9964304663178 (.n 24103 9905120105799 (.n 24097 13765094909484 .e .e) .e) (.n 24121 11454159284217 .e .e)) (.n 24169 15825616296 (.n 24151 9415487939820 .e .e) (.n 24181 181855677427 .e .e))))))

def cubeTreebaaa : Dict := (.n 22777 4772015630003 cubeTreebaaaa cubeTreebaaab)

def cubeTreebaaba : Dict := (.n 25111 11514356609120 (.n 24709 15017638806274 (.n 24481 3899628461302 (.n 24379 11368367663365 (.n 24337 9087281321911 (.n 24247 12415367238754 (.n 24229 12378968660470 .e .e) .e) (.n 24373 545706961674 .e .e)) (.n 24439 9815324467970 (.n 24421 4539793339996 (.n 24391 3651079860438 .e .e) .e) (.n 24469 7767423036321 .e .e))) (.n 24631 1345976237047 (.n 24547 8797191500617 (.n 24517 6828741846285 (.n 24499 7502667836002 .e .e) .e) (.n 24571 11883860836069 .e .e)) (.n 24691 3766501343596 (.n 24649 14268087136964 .e .e) (.n 24697 8360255545504 .e .e)))) (.n 24889 5536433522777 (.n 24799 10792898627291 (.n 24781 11934833708186 (.n 24763 13079265341757 (.n 24733 10213404001374 .e .e) .e) (.n 24793 3203408640229 .e .e)) (.n 24859 14856824001953 (.n 24847 11711669397191 (.n 24841 292227029060 .e .e) .e) (.n 24877 4311150863639 .e .e))) (.n 24979 12568964124526 (.n 24943 15089684219797 (.n 24919 11627950529757 (.n 24907 3630200980114 .e .e) .e) (.n 24967 13623962387616 .e .e)) (.n 25057 11719942760677 (.n 25033 1702737659472 .e .e) (.n 25087 7659387039553 .e .e))))) (.n 25453 8213252584343 (.n 25261 12495505367144 (.n 25183 9526835743126 (.n 25153 13880262434787 (.n 25147 1710856413673 (.n 25117 3117138855870 .e .e) .e) (.n 25171 275345151382 .e .e)) (.n 25237 14528250238135 (.n 25219 1181181725098 (.n 25189 15717713394482 .e .e) .e) (.n 25243 3013907859423 .e .e))) (.n 25357 1212338910362 (.n 25321 13381436452065 (.n 25309 6261693371966 (.n 25303 8208130682690 .e .e) .e) (.n 25339 3114678496777 .e .e)) (.n 25423 7986959638260 (.n 25411 10579324883501 .e .e) (.n 25447 15190631436878 .e .e)))) (.n 25657 13907420866874 (.n 25603 8385001305162 (.n 25561 2851163048562 (.n 25537 8579160030077 (.n 25471 14439387083753 .e .e) .e) (.n 25579 11345382906933 .e .e)) (.n 25633 84661522219 (.n 25621 10054804327094 (.n 25609 11368768455888 .e .e) .e) (.n 25639 11689439187000 .e .e))) (.n 25759 14612299153002 (.n 25741 4461398016380 (.n 25717 7651113819401 (.n 25693 9644273059921 .e .e) .e) (.n 25747 5046640396084 .e .e)) (.n 25801 4311940607096 (.n 25771 13692114816193 .e .e) (.n 25819 6561959298626 .e .e))))))

def cubeTreebaabb : Dict := (.n 26647 13074572768451 (.n 26203 14213687290563 (.n 26017 3703992423385 (.n 25939 7682434847380 (.n 25903 10966202125779 (.n 25873 16325263255376 (.n 25867 7451361405151 .e .e) .e) (.n 25933 6165268403514 .e .e)) (.n 25981 3080180048336 (.n 25969 9183109714686 (.n 25951 14169081412478 .e .e) .e) (.n 25999 1845731235176 .e .e))) (.n 26107 11616974377377 (.n 26053 14535703223742 (.n 26041 16835216088548 (.n 26029 441524831862 .e .e) .e) (.n 26083 17525109195345 .e .e)) (.n 26119 14898690537588 (.n 26113 13316616755182 .e .e) (.n 26161 6604439868433 .e .e)))) (.n 26431 15401495971974 (.n 26293 2360624132747 (.n 26251 6211677925366 (.n 26227 14567360252278 (.n 26209 8604734705803 .e .e) .e) (.n 26263 402699540730 .e .e)) (.n 26371 5220692944931 (.n 26347 9227157174526 (.n 26317 12891161837402 .e .e) .e) (.n 26407 226640718686 .e .e))) (.n 26539 18246364236877 (.n 26479 16173485702383 (.n 26449 15339279382537 (.n 26437 2992829291905 .e .e) .e) (.n 26497 9124747695873 .e .e)) (.n 26569 12987353152075 (.n 26557 14278863202486 .e .e) (.n 26641 10088587417707 .e .e))))) (.n 27073 1452579334844 (.n 26881 9291546257236 (.n 26737 12923533022084 (.n 26713 15800710287968 (.n 26701 15649602226117 (.n 26683 2888908705369 .e .e) .e) (.n 26731 5128795422772 .e .e)) (.n 26839 5723514582994 (.n 26833 16117399386907 (.n 26821 16579921523803 .e .e) .e) (.n 26863 18494124919622 .e .e))) (.n 27031 3257732084783 (.n 26953 13387073321095 (.n 26947 12568463748093 (.n 26893 6871315406383 .e .e) .e) (.n 26959 14341389785335 .e .e)) (.n 27061 19575773774208 (.n 27043 8380330604886 .e .e) (.n 27067 5058486614900 .e .e)))) (.n 27271 12006432918150 (.n 27211 8356654219440 (.n 27109 9508225374311 (.n 27103 12173065993240 (.n 27091 6687720483945 .e .e) .e) (.n 27127 9451624941139 .e .e)) (.n 27253 3720085373130 (.n 27241 1892649074456 .e .e) (.n 27259 17402144887525 .e .e))) (.n 27367 136500744762 (.n 27337 7972086784673 (.n 27283 9273056161335 (.n 27277 17172501002277 .e .e) .e) (.n 27361 16622407389064 .e .e)) (.n 27409 4882641556972 (.n 27397 11594756506465 .e .e) (.n 27427 15959565883452 .e .e))))))

def cubeTreebaab : Dict := (.n 25849 2312399390299 cubeTreebaaba cubeTreebaabb)

def cubeTreebaa : Dict := (.n 24223 2821103649405 cubeTreebaaa cubeTreebaab)

def cubeTreebabaa : Dict := (.n 28279 15121749354346 (.n 27883 3070618712413 (.n 27733 10434932502000 (.n 27583 4868640203131 (.n 27529 1403473555426 (.n 27487 11972971058459 (.n 27481 10916776617460 .e .e) .e) (.n 27541 7416799509498 .e .e)) (.n 27691 9503588621060 (.n 27673 7164498558463 (.n 27631 15785342745630 .e .e) .e) (.n 27697 14601887491802 .e .e))) (.n 27799 4011872587238 (.n 27763 17390147592996 (.n 27751 8083749611863 (.n 27739 14464857385290 .e .e) .e) (.n 27793 21402006646736 .e .e)) (.n 27823 15698177267810 (.n 27817 15174808133118 .e .e) (.n 27847 20211922933964 .e .e)))) (.n 28069 6677781091484 (.n 27967 2950056347787 (.n 27943 13252809661585 (.n 27919 8538202814904 (.n 27901 20489487334204 .e .e) .e) (.n 27961 21825593830213 .e .e)) (.n 28051 18565164700681 (.n 28027 9275898322283 (.n 27997 8138517775556 .e .e) .e) (.n 28057 21822617293179 .e .e))) (.n 28123 13259264297464 (.n 28099 12130879066584 (.n 28087 16536774717225 (.n 28081 15837910833020 .e .e) .e) (.n 28111 20814961302850 .e .e)) (.n 28201 18528273514248 (.n 28183 2625447032784 .e .e) (.n 28219 21234366831687 .e .e))))) (.n 28621 4956080694059 (.n 28513 10888388083305 (.n 28393 22617684100196 (.n 28351 17612857688306 (.n 28309 7993852047361 (.n 28297 19893742689998 .e .e) .e) (.n 28387 22143596311106 .e .e)) (.n 28447 19549071853285 (.n 28429 16770010560836 (.n 28411 18654476098729 .e .e) .e) (.n 28477 7861539409774 .e .e))) (.n 28579 8617434933363 (.n 28561 4272795580127 (.n 28549 7471060661776 (.n 28537 8892545613085 .e .e) .e) (.n 28573 22735434515967 .e .e)) (.n 28597 11517112387910 (.n 28591 16424618067743 .e .e) (.n 28603 6605379427536 .e .e)))) (.n 28759 904288314392 (.n 28687 3782964066708 (.n 28663 12307593883064 (.n 28657 3568677540673 (.n 28627 5638044164848 .e .e) .e) (.n 28669 8347825623000 .e .e)) (.n 28729 7138043402849 (.n 28723 3395588531166 (.n 28711 16192765588442 .e .e) .e) (.n 28753 22031832013547 .e .e))) (.n 28837 14312301977303 (.n 28807 569379086952 (.n 28789 9526987567121 (.n 28771 15629176952577 .e .e) .e) (.n 28813 20792906563865 .e .e)) (.n 28867 5976979251888 (.n 28843 21798078212109 .e .e) (.n 28879 19532415752617 .e .e))))))

def cubeTreebabab : Dict := (.n 29761 5692317687132 (.n 29287 16347914612121 (.n 29137 4270621874510 (.n 29023 18404060851884 (.n 28933 17202451615841 (.n 28927 4420167020996 (.n 28921 11130475646603 .e .e) .e) (.n 29017 3691275180135 .e .e)) (.n 29101 10983833165745 (.n 29077 21446397152486 (.n 29059 3078746048238 .e .e) .e) (.n 29131 2168205929631 .e .e))) (.n 29209 23050409425096 (.n 29179 18276107543725 (.n 29173 20171632604940 (.n 29167 12838814769212 .e .e) .e) (.n 29191 17424433569698 .e .e)) (.n 29251 12914928695535 (.n 29221 3357837176875 .e .e) (.n 29269 21326707319076 .e .e)))) (.n 29569 19816822404931 (.n 29401 11157035357714 (.n 29383 14453847410860 (.n 29347 13994962504254 (.n 29311 21516743704675 .e .e) .e) (.n 29389 14231222188263 .e .e)) (.n 29473 8328898817244 (.n 29443 9787280819848 (.n 29437 16891269762411 .e .e) .e) (.n 29527 9963198060734 .e .e))) (.n 29629 16791978477936 (.n 29599 5066827055286 (.n 29587 19415723852635 (.n 29581 5380450291431 .e .e) .e) (.n 29611 20006707313147 .e .e)) (.n 29671 22991810730016 (.n 29641 6804631341794 .e .e) (.n 29683 8854544580825 .e .e))))) (.n 30169 2222839389455 (.n 29983 9222739050382 (.n 29863 25459730044437 (.n 29833 10955601014401 (.n 29803 6086039279500 (.n 29791 2346680851840 .e .e) .e) (.n 29851 15548504780683 .e .e)) (.n 29947 6798586309784 (.n 29917 7202004900693 (.n 29881 13724135696393 .e .e) .e) (.n 29959 8668194718151 .e .e))) (.n 30103 314458587583 (.n 30091 13880300591634 (.n 30013 19931489813973 (.n 29989 7026334732851 .e .e) .e) (.n 30097 17499762362404 .e .e)) (.n 30133 9652933764477 (.n 30109 25387112838648 .e .e) (.n 30139 10377748328902 .e .e)))) (.n 30307 3882280063406 (.n 30241 14902392338351 (.n 30211 15527271704120 (.n 30187 18502130012994 (.n 30181 16428480309981 .e .e) .e) (.n 30223 20400772338542 .e .e)) (.n 30259 18952989122719 (.n 30253 25663025342958 .e .e) (.n 30271 27298827026189 .e .e))) (.n 30403 8717794723947 (.n 30367 6293608110958 (.n 30319 9320026255736 (.n 30313 21654350708956 .e .e) .e) (.n 30391 26542151400843 .e .e)) (.n 30469 25986993579602 (.n 30427 16981210755947 .e .e) (.n 30493 12772483708038 .e .e))))))

def cubeTreebaba : Dict := (.n 28909 5666340348742 cubeTreebabaa cubeTreebabab)

def cubeTreebabba : Dict := (.n 31219 95584872138 (.n 30853 21397971044848 (.n 30697 19293326499869 (.n 30631 1557219394621 (.n 30559 23661926905411 (.n 30553 10392367715414 (.n 30529 12972570714063 .e .e) .e) (.n 30577 12646814204476 .e .e)) (.n 30649 2261890332437 (.n 30643 17547929650192 (.n 30637 25443240891793 .e .e) .e) (.n 30661 10484772739521 .e .e))) (.n 30781 17117837785971 (.n 30757 13203673006036 (.n 30727 4510737196380 (.n 30703 4869808529965 .e .e) .e) (.n 30763 14155370636317 .e .e)) (.n 30829 11028299783586 (.n 30817 8201790979290 .e .e) (.n 30841 8228278951182 .e .e)))) (.n 31069 4510804424141 (.n 30949 12711307708520 (.n 30931 26253020426449 (.n 30871 1880750319191 (.n 30859 2174664580291 .e .e) .e) (.n 30937 23420354890053 .e .e)) (.n 31051 28726370247769 (.n 31039 24216682694534 (.n 31033 9621733924208 .e .e) .e) (.n 31063 26669233332471 .e .e))) (.n 31159 2488445358930 (.n 31147 9448477517531 (.n 31123 18883366527129 (.n 31081 5567434109659 .e .e) .e) (.n 31153 29891678799660 .e .e)) (.n 31183 28266302053203 (.n 31177 6107768582719 .e .e) (.n 31189 19423472718315 .e .e))))) (.n 31657 16031816043764 (.n 31393 18644126802060 (.n 31321 7182786071540 (.n 31249 27213633896006 (.n 31237 2656647721573 (.n 31231 25204383308115 .e .e) .e) (.n 31267 29866327033432 .e .e)) (.n 31357 29368461164625 (.n 31333 8815290263268 (.n 31327 6734298899752 .e .e) .e) (.n 31387 17240432675395 .e .e))) (.n 31543 12107725016370 (.n 31513 9145137611495 (.n 31489 18776536261267 (.n 31477 17309970177174 .e .e) .e) (.n 31531 27151240439452 .e .e)) (.n 31573 5948880591212 (.n 31567 30708349589488 .e .e) (.n 31627 12052264983243 .e .e)))) (.n 31891 11019554456767 (.n 31729 16007474297480 (.n 31699 6384836484547 (.n 31687 27827686920495 (.n 31663 30276114195298 .e .e) .e) (.n 31723 20444107164295 .e .e)) (.n 31849 14523314905076 (.n 31771 26234689019901 (.n 31741 14721681594172 .e .e) .e) (.n 31873 10826686951278 .e .e))) (.n 32059 30170490714923 (.n 31981 27595459067852 (.n 31963 10569662512985 (.n 31957 4220478870946 .e .e) .e) (.n 32029 18111290206192 .e .e)) (.n 32083 32992870618590 (.n 32077 9986045045900 .e .e) (.n 32089 23920492714203 .e .e))))))

def cubeTreebabbb : Dict := (.n 32833 1029853947960 (.n 32479 19627296855537 (.n 32341 8640220061020 (.n 32233 19348244580601 (.n 32191 12451039468353 (.n 32173 26927378996454 (.n 32143 26059163645318 .e .e) .e) (.n 32203 20097085028340 .e .e)) (.n 32299 8582621513130 (.n 32257 6727927404170 (.n 32251 246568732201 .e .e) .e) (.n 32323 16175359026908 .e .e))) (.n 32401 28542004812898 (.n 32371 18968934270943 (.n 32359 28228085451019 (.n 32353 8790556546943 .e .e) .e) (.n 32377 21889192713983 .e .e)) (.n 32443 19627972919547 (.n 32413 2048873907562 .e .e) (.n 32467 9736900069751 .e .e)))) (.n 32653 26746317323725 (.n 32563 11347681717761 (.n 32503 10249126995295 (.n 32497 23453530036874 (.n 32491 17142278204969 .e .e) .e) (.n 32533 19960977241553 .e .e)) (.n 32611 8600412540402 (.n 32587 19792791287233 (.n 32569 12425129804440 .e .e) .e) (.n 32647 1772860646319 .e .e))) (.n 32761 29105230050895 (.n 32719 13593024816733 (.n 32713 30366697180403 (.n 32707 6728839112264 .e .e) .e) (.n 32749 8498438903571 .e .e)) (.n 32797 1737286823341 (.n 32779 34964192604887 .e .e) (.n 32803 8805763662087 .e .e))))) (.n 33247 13122446487625 (.n 33037 32817805830066 (.n 32917 6450592961235 (.n 32887 34653233360577 (.n 32869 2548506781366 (.n 32839 28075812260138 .e .e) .e) (.n 32911 15642772248764 .e .e)) (.n 32983 20535656583369 (.n 32971 10726345406876 (.n 32941 14048657772991 .e .e) .e) (.n 33013 10311080908699 .e .e))) (.n 33181 15157299746018 (.n 33091 2156515258911 (.n 33073 33604615009734 (.n 33049 18763080983028 .e .e) .e) (.n 33151 17335408587727 .e .e)) (.n 33211 35786677572693 (.n 33199 15088686046439 .e .e) (.n 33223 36630293669198 .e .e)))) (.n 33427 27341223796038 (.n 33349 29238673991243 (.n 33331 2988044427484 (.n 33301 108334090262 (.n 33289 24673388353267 .e .e) .e) (.n 33343 29868009106628 .e .e)) (.n 33403 18097503901216 (.n 33391 30877607839954 .e .e) (.n 33409 30995963306751 .e .e))) (.n 33529 32053517401618 (.n 33487 21766428836397 (.n 33469 21490932627243 (.n 33457 24815906040637 .e .e) .e) (.n 33493 33177058872346 .e .e)) (.n 33577 30509331256880 (.n 33547 16006469175485 .e .e) (.n 33589 36604548279675 .e .e))))))

def cubeTreebabb : Dict := (.n 32119 10237247929398 cubeTreebabba cubeTreebabbb)

def cubeTreebab : Dict := (.n 30517 25472238768033 cubeTreebaba cubeTreebabb)

def cubeTreeba : Dict := (.n 27457 15081198961523 cubeTreebaa cubeTreebab)

def cubeTreebbaaa : Dict := (.n 34351 5785903514468 (.n 33997 6522740068295 (.n 33769 34038555498062 (.n 33703 2683162901923 (.n 33637 1987939559370 (.n 33619 20648437565452 (.n 33613 28747822552937 .e .e) .e) (.n 33679 27198487594799 .e .e)) (.n 33751 3567147731437 (.n 33739 35185507493733 (.n 33721 7104574054708 .e .e) .e) (.n 33757 11250725907845 .e .e))) (.n 33931 15576078119352 (.n 33871 5845148963317 (.n 33829 29491017060344 (.n 33811 2086179071134 .e .e) .e) (.n 33889 9394361937359 .e .e)) (.n 33961 2643425886409 (.n 33937 23501992682309 .e .e) (.n 33967 16416582777497 .e .e)))) (.n 34183 34423427138175 (.n 34129 31877419990456 (.n 34057 16814718978692 (.n 34039 7692571156184 (.n 34033 11312569996179 .e .e) .e) (.n 34123 2742265682625 .e .e)) (.n 34159 32232922409410 (.n 34147 12288276166920 (.n 34141 29049983675564 .e .e) .e) (.n 34171 16253196643460 .e .e))) (.n 34273 22583926162044 (.n 34261 9125264156889 (.n 34231 38063530760467 (.n 34213 8935884329805 .e .e) .e) (.n 34267 27625228110640 .e .e)) (.n 34303 31954624805423 (.n 34297 29186468093992 .e .e) (.n 34327 30038037031396 .e .e))))) (.n 34759 12542678716162 (.n 34543 7219886673646 (.n 34483 6992856192679 (.n 34429 31355758795300 (.n 34381 4677605679810 (.n 34369 2974785755667 .e .e) .e) (.n 34471 38401920282781 .e .e)) (.n 34519 24111345153770 (.n 34513 1086676897522 (.n 34501 2298776955460 .e .e) .e) (.n 34537 25558130180875 .e .e))) (.n 34687 17821923367741 (.n 34603 35591748155976 (.n 34591 36292554938367 (.n 34549 21876136859413 .e .e) .e) (.n 34651 16346457098935 .e .e)) (.n 34729 15670517389150 (.n 34693 34697414639861 .e .e) (.n 34747 9190924705697 .e .e)))) (.n 35053 26011160305069 (.n 34897 7030631826139 (.n 34843 19489421155816 (.n 34819 31325294150559 (.n 34807 32279962690324 .e .e) .e) (.n 34849 4270571619953 .e .e)) (.n 34981 30850297833019 (.n 34963 1504162831302 (.n 34939 2318421166765 .e .e) .e) (.n 35023 19714018175427 .e .e))) (.n 35149 4727914291791 (.n 35089 28683981257416 (.n 35083 38440208196090 (.n 35059 11144679838464 .e .e) .e) (.n 35107 3017558485127 .e .e)) (.n 35227 2519418422445 (.n 35221 35067114516291 .e .e) (.n 35251 12934050132000 .e .e))))))

def cubeTreebbaab : Dict := (.n 36061 13865299207995 (.n 35617 44080962767657 (.n 35449 34848968489554 (.n 35353 28999254168113 (.n 35317 7307943950127 (.n 35311 14870363352450 (.n 35281 40280112479732 .e .e) .e) (.n 35323 16108381826341 .e .e)) (.n 35419 26173005424902 (.n 35407 12381636517658 (.n 35401 27923536637835 .e .e) .e) (.n 35437 40824316628323 .e .e))) (.n 35527 2026712443014 (.n 35509 12417299325321 (.n 35491 21716049421719 (.n 35461 37787571899719 .e .e) .e) (.n 35521 37073575423848 .e .e)) (.n 35569 24132074019758 (.n 35533 44387744396376 .e .e) (.n 35593 27012547178496 .e .e)))) (.n 35869 9106862526371 (.n 35803 22774832501800 (.n 35731 42764493647374 (.n 35677 41622292740454 (.n 35671 27217044696112 .e .e) .e) (.n 35797 41269272395205 .e .e)) (.n 35851 32724739049719 (.n 35839 9998816632300 (.n 35809 14731646278403 .e .e) .e) (.n 35863 44145268150630 .e .e))) (.n 35983 3057121380593 (.n 35923 42591231570665 (.n 35911 488771980895 (.n 35899 552361580106 .e .e) .e) (.n 35977 1209456804891 .e .e)) (.n 36013 25423436563757 (.n 36007 25105505841058 .e .e) (.n 36037 29571531405428 .e .e))))) (.n 36469 5837115569976 (.n 36277 7241375989632 (.n 36151 1246649516301 (.n 36097 474857908483 (.n 36073 4253119066064 (.n 36067 31393707977933 .e .e) .e) (.n 36109 26362934408552 .e .e)) (.n 36229 10557743173242 (.n 36217 44697028957457 (.n 36187 43709018721642 .e .e) .e) (.n 36241 8606937652292 .e .e))) (.n 36373 1337599569528 (.n 36319 22901788911959 (.n 36313 367407746014 (.n 36307 33051901487309 .e .e) .e) (.n 36343 7524320244873 .e .e)) (.n 36451 33204507751574 (.n 36433 737494402602 .e .e) (.n 36457 20930331032650 .e .e)))) (.n 36637 39197197450649 (.n 36559 40310667748022 (.n 36529 34894308067779 (.n 36523 26413600094347 (.n 36493 34455543177826 .e .e) .e) (.n 36541 7024788840681 .e .e)) (.n 36583 42269470746369 (.n 36571 37391478433624 .e .e) (.n 36607 33618499389833 .e .e))) (.n 36721 31784854172796 (.n 36697 15837901192056 (.n 36691 4141400480017 (.n 36643 10251296749729 .e .e) .e) (.n 36709 29002775387965 .e .e)) (.n 36781 9951434104486 (.n 36739 15248835764454 .e .e) (.n 36787 29629626463753 .e .e))))))

def cubeTreebbaa : Dict := (.n 35257 35458766177531 cubeTreebbaaa cubeTreebbaab)

def cubeTreebbaba : Dict := (.n 37507 11731528063138 (.n 37159 7977490304956 (.n 36979 48168455645836 (.n 36913 28258434178490 (.n 36877 2603085612931 (.n 36871 10549210794874 (.n 36847 12445195558070 .e .e) .e) (.n 36901 23790066366438 .e .e)) (.n 36943 17539723768686 (.n 36931 12052079967404 (.n 36919 10741106012744 .e .e) .e) (.n 36973 9646714910681 .e .e))) (.n 37057 528704448386 (.n 37021 41362220944883 (.n 37003 44228044996650 (.n 36997 2716997110256 .e .e) .e) (.n 37039 6906592953732 .e .e)) (.n 37117 31761425199435 (.n 37087 13657171059156 .e .e) (.n 37123 22011826898717 .e .e)))) (.n 37357 19545410305668 (.n 37249 46873772626519 (.n 37201 42677412190940 (.n 37189 47602656560597 (.n 37171 10912081026812 .e .e) .e) (.n 37243 7047692285774 .e .e)) (.n 37321 47522775726760 (.n 37309 13219279842849 (.n 37273 44045783123450 .e .e) .e) (.n 37339 29318770437013 .e .e))) (.n 37447 13820648098915 (.n 37423 5586525533490 (.n 37369 28414536191238 (.n 37363 38316828077402 .e .e) .e) (.n 37441 48808162456294 .e .e)) (.n 37489 19395116530558 (.n 37483 8414600002712 .e .e) (.n 37501 28662876732725 .e .e))))) (.n 37879 41043882754776 (.n 37663 19319781153647 (.n 37573 34782283819147 (.n 37561 26637664310159 (.n 37549 17283932368447 (.n 37537 23498662744757 .e .e) .e) (.n 37567 49560093070395 .e .e)) (.n 37633 26916409909808 (.n 37591 42809668233178 (.n 37579 36779703396429 .e .e) .e) (.n 37657 51511203627170 .e .e))) (.n 37783 41607903530450 (.n 37717 25757447636870 (.n 37699 21397826589281 (.n 37693 34018825085213 .e .e) .e) (.n 37747 5019780810650 .e .e)) (.n 37831 53586397616118 (.n 37813 48315434541854 .e .e) (.n 37861 34723024973909 .e .e)))) (.n 38083 23263916834199 (.n 37987 15904993776120 (.n 37957 5195923008561 (.n 37951 6115779887993 (.n 37897 43677138188548 .e .e) .e) (.n 37963 36616024317664 .e .e)) (.n 38047 38432700137602 (.n 38011 20282030050226 (.n 37993 16428779199373 .e .e) .e) (.n 38053 1969026036798 .e .e))) (.n 38197 14216569839737 (.n 38149 21830477084418 (.n 38119 21674190633313 (.n 38113 18908948005776 .e .e) .e) (.n 38167 26154768755683 .e .e)) (.n 38281 19281797187066 (.n 38239 37019274258237 .e .e) (.n 38287 12808221402509 .e .e))))))

def cubeTreebbabb : Dict := (.n 39133 38980048226949 (.n 38749 17521250083518 (.n 38593 46392385207471 (.n 38431 20214785559342 (.n 38371 56457747079360 (.n 38329 31445299854933 (.n 38317 50588909224925 .e .e) .e) (.n 38377 45709021873495 .e .e)) (.n 38557 2231911604417 (.n 38461 31609987164878 (.n 38449 9624793264383 .e .e) .e) (.n 38569 17046948109938 .e .e))) (.n 38677 19761955545974 (.n 38653 3563689659008 (.n 38629 2376363081461 (.n 38611 31362147575819 .e .e) .e) (.n 38671 23142244644599 .e .e)) (.n 38713 43551371400373 (.n 38707 8885932052694 .e .e) (.n 38737 49312082089695 .e .e)))) (.n 38953 13815430023184 (.n 38833 14582613222238 (.n 38803 54454407963031 (.n 38791 45394202204076 (.n 38767 38337062550985 .e .e) .e) (.n 38821 56791343979311 .e .e)) (.n 38917 22367727813503 (.n 38851 48219795476232 (.n 38839 29812834668828 .e .e) .e) (.n 38923 39195112410079 .e .e))) (.n 39043 9490137277791 (.n 38977 7830285879060 (.n 38971 10763924137315 (.n 38959 25156745740733 .e .e) .e) (.n 39019 10542887646645 .e .e)) (.n 39097 48487089542206 (.n 39079 13430503209978 .e .e) (.n 39103 19520633790237 .e .e))))) (.n 39511 3761812410456 (.n 39313 16570818873677 (.n 39199 13299448763244 (.n 39163 48140474268646 (.n 39157 54536438922235 (.n 39139 516109320886 .e .e) .e) (.n 39181 19632625336555 .e .e)) (.n 39241 59146669845619 (.n 39229 45764264812277 (.n 39217 24724412164351 .e .e) .e) (.n 39301 14066110907024 .e .e))) (.n 39409 59943009163916 (.n 39373 55414299636974 (.n 39367 1316465535744 (.n 39343 46907528047141 .e .e) .e) (.n 39397 24841793935712 .e .e)) (.n 39451 60565591525876 (.n 39439 47964092530524 .e .e) (.n 39499 4039182068765 .e .e)))) (.n 39709 15735362778775 (.n 39631 51704945226410 (.n 39607 53765145028116 (.n 39601 3609707422242 (.n 39541 15455161414043 .e .e) .e) (.n 39619 39867891235336 .e .e)) (.n 39679 33056437283048 (.n 39667 56248644042028 .e .e) (.n 39703 44174037365190 .e .e))) (.n 39829 23296692737926 (.n 39769 38646021375628 (.n 39733 38071743568135 (.n 39727 7857910627295 .e .e) .e) (.n 39799 55895278787026 .e .e)) (.n 39847 56263417043102 (.n 39841 4056867418544 .e .e) (.n 39877 42448385313436 .e .e))))))

def cubeTreebbab : Dict := (.n 38299 52813875473836 cubeTreebbaba cubeTreebbabb)

def cubeTreebba : Dict := (.n 36793 39346456854629 cubeTreebbaa cubeTreebbab)

def cubeTreebbbaa : Dict := (.n 40759 10973970705261 (.n 40351 38069691152871 (.n 40111 44065712040588 (.n 40039 46655389361113 (.n 39979 41640397758409 (.n 39937 15929536429008 (.n 39901 385086320578 .e .e) .e) (.n 40009 11920959271457 .e .e)) (.n 40093 57713099495261 (.n 40087 34242090325323 (.n 40063 49071857484315 .e .e) .e) (.n 40099 52560103428473 .e .e))) (.n 40189 41160089960421 (.n 40153 46015806595938 (.n 40129 5463835002469 (.n 40123 21281260185641 .e .e) .e) (.n 40177 8012143059859 .e .e)) (.n 40231 59844842651645 (.n 40213 32504889227565 .e .e) (.n 40237 17263777050124 .e .e)))) (.n 40531 15615070450230 (.n 40459 49133873279664 (.n 40423 50414178620511 (.n 40387 19415675536943 (.n 40357 42117725665002 .e .e) .e) (.n 40429 14849217065568 .e .e)) (.n 40507 36778713626569 (.n 40483 13479959502092 (.n 40471 31661254623103 .e .e) .e) (.n 40519 22841092894161 .e .e))) (.n 40627 12425261995480 (.n 40597 35307344795991 (.n 40591 34396094923877 (.n 40543 49994221230141 .e .e) .e) (.n 40609 12955380722343 .e .e)) (.n 40693 61962262702727 (.n 40639 49453773267055 .e .e) (.n 40699 53776942847921 .e .e))))) (.n 41113 46037838709404 (.n 40927 58710276766057 (.n 40849 55676528762719 (.n 40813 19269134214673 (.n 40801 12895422585606 (.n 40771 18209419599382 .e .e) .e) (.n 40819 21616226975379 .e .e)) (.n 40897 29952589653126 (.n 40879 59516672969069 (.n 40867 39895798844863 .e .e) .e) (.n 40903 64047189611594 .e .e))) (.n 41017 44931144368188 (.n 40993 18276258805337 (.n 40939 45858321586917 (.n 40933 19080835206834 .e .e) .e) (.n 41011 64978369041298 .e .e)) (.n 41047 64462506111687 (.n 41023 42879775620731 .e .e) (.n 41077 32884338905799 .e .e)))) (.n 41257 39968888030183 (.n 41179 24129070401415 (.n 41149 58894691960030 (.n 41143 18474445750007 (.n 41131 45664986733747 .e .e) .e) (.n 41161 69259254567225 .e .e)) (.n 41227 60641441026817 (.n 41221 43638476970534 (.n 41203 28807261041329 .e .e) .e) (.n 41233 27190767370767 .e .e))) (.n 41341 14384097537446 (.n 41281 46931040532639 (.n 41269 35718364398014 (.n 41263 30292191155280 .e .e) .e) (.n 41299 770248975846 .e .e)) (.n 41413 70326772692711 (.n 41389 26871567162885 .e .e) (.n 41443 31171212433722 .e .e))))))

def cubeTreebbbab : Dict := (.n 42307 72061841174009 (.n 41911 26142568824273 (.n 41659 39168201946326 (.n 41593 29898643275874 (.n 41521 25283238092658 (.n 41491 54305602401722 (.n 41479 13044439830195 .e .e) .e) (.n 41539 17938024736804 .e .e)) (.n 41641 54269687303401 (.n 41617 19253662841874 (.n 41611 3889216682732 .e .e) .e) (.n 41647 13912257393552 .e .e))) (.n 41851 57542526342100 (.n 41761 56801719236783 (.n 41737 59077541658736 (.n 41719 44901848289927 .e .e) .e) (.n 41809 30598007851761 .e .e)) (.n 41887 18591369155755 (.n 41863 55540081907586 .e .e) (.n 41893 42993168074172 .e .e)))) (.n 42073 968189024605 (.n 41983 5600616901710 (.n 41953 592516232039 (.n 41947 47643652775086 (.n 41941 13650819360366 .e .e) .e) (.n 41959 36969595555743 .e .e)) (.n 42043 874293888254 (.n 42019 27008132498289 (.n 42013 44121255828428 .e .e) .e) (.n 42061 58991219247228 .e .e))) (.n 42187 47878268886956 (.n 42169 28893027267246 (.n 42157 44630110511950 (.n 42139 54667705698357 .e .e) .e) (.n 42181 27741001000814 .e .e)) (.n 42223 16983363935790 (.n 42193 35440685404096 .e .e) (.n 42283 13286295612941 .e .e))))) (.n 42643 76792089099090 (.n 42433 8867760692914 (.n 42379 2413511848595 (.n 42349 58300273210317 (.n 42337 58789105373605 (.n 42331 39150137186770 .e .e) .e) (.n 42373 51430546195857 .e .e)) (.n 42403 56884491976258 (.n 42397 3302299768393 (.n 42391 2623672013375 .e .e) .e) (.n 42409 41762860908784 .e .e))) (.n 42499 52692641296650 (.n 42463 13272799464545 (.n 42457 4648799999301 (.n 42451 22585845057220 .e .e) .e) (.n 42487 75058783711071 .e .e)) (.n 42577 52782508939154 (.n 42571 9401502184215 .e .e) (.n 42589 67350624950497 .e .e)))) (.n 42793 64102672316954 (.n 42709 37580966312431 (.n 42697 71109460534172 (.n 42667 14302499448856 (.n 42649 53310353986951 .e .e) .e) (.n 42703 22271069932182 .e .e)) (.n 42751 29851582276215 (.n 42727 32204469761429 .e .e) (.n 42787 32310126045465 .e .e))) (.n 42901 22828630810583 (.n 42853 59680511889533 (.n 42841 11843613968358 (.n 42829 29665455708920 .e .e) .e) (.n 42859 3607021731918 .e .e)) (.n 42943 1328739162925 (.n 42937 62891757710035 .e .e) (.n 42961 59512842179803 .e .e))))))

def cubeTreebbba : Dict := (.n 41467 70291782024406 cubeTreebbbaa cubeTreebbbab)

def cubeTreebbbba : Dict := (.n 43891 807188321095 (.n 43543 78572230768472 (.n 43201 80249224088587 (.n 43093 69434702120944 (.n 43051 20120023782961 (.n 43003 70127442866880 (.n 42979 59488566935017 .e .e) .e) (.n 43063 25307640684519 .e .e)) (.n 43177 6934966817126 (.n 43159 23000947711429 (.n 43117 13481109010633 .e .e) .e) (.n 43189 29113737541262 .e .e))) (.n 43321 6043643965528 (.n 43261 65636259447921 (.n 43237 67115931150725 (.n 43207 13007590132249 .e .e) .e) (.n 43291 63269803145271 .e .e)) (.n 43411 79839757466872 (.n 43399 52462462189718 .e .e) (.n 43441 51245050582451 .e .e)))) (.n 43711 73129428450754 (.n 43609 19535933306279 (.n 43591 25371986865255 (.n 43579 15413428291568 (.n 43573 12738004209155 .e .e) .e) (.n 43597 49209016885961 .e .e)) (.n 43651 64356930855954 (.n 43633 8526033710984 (.n 43627 33843440470838 .e .e) .e) (.n 43669 64156556072238 .e .e))) (.n 43783 58610691000092 (.n 43759 77011904331152 (.n 43753 4861426317623 (.n 43717 47599104251798 .e .e) .e) (.n 43777 62016328931564 .e .e)) (.n 43801 44458226789102 (.n 43789 11852710238987 .e .e) (.n 43867 32926414579905 .e .e))))) (.n 44257 74430349623984 (.n 44059 64176632365955 (.n 43987 56447398430794 (.n 43963 34823480419158 (.n 43951 81106836112859 (.n 43933 35219448995146 .e .e) .e) (.n 43969 50828303913285 .e .e)) (.n 44041 49243563434045 (.n 44029 36479701552600 (.n 44017 41812084420534 .e .e) .e) (.n 44053 84812002234430 .e .e))) (.n 44131 16754202412492 (.n 44101 171693857277 (.n 44089 28689999070341 (.n 44071 2947870942371 .e .e) .e) (.n 44119 58458966238611 .e .e)) (.n 44203 44857881709534 (.n 44179 27344788543038 .e .e) (.n 44221 58127253607907 .e .e)))) (.n 44497 56455028794285 (.n 44371 83432158163514 (.n 44281 64773453733506 (.n 44269 72253637189445 (.n 44263 8161064798950 .e .e) .e) (.n 44293 37488053343170 .e .e)) (.n 44449 86133852521995 (.n 44389 20374900307618 (.n 44383 53370476551024 .e .e) .e) (.n 44491 13903155650990 .e .e))) (.n 44617 65594585652322 (.n 44563 25068510786566 (.n 44533 51231760171561 (.n 44521 43157483775755 .e .e) .e) (.n 44587 50016227493396 .e .e)) (.n 44641 78834757244581 (.n 44623 14878965054479 .e .e) (.n 44647 47408085719696 .e .e))))))

def cubeTreebbbbb : Dict := (.n 45613 39351013170332 (.n 45139 75635961213897 (.n 44953 47160264050632 (.n 44839 34234487797939 (.n 44797 11211809950331 (.n 44773 30121031938238 (.n 44701 31894217189014 .e .e) .e) (.n 44809 56360573428387 .e .e)) (.n 44893 56928099464415 (.n 44887 77268780570641 (.n 44851 82552724942315 .e .e) .e) (.n 44917 15167789755562 .e .e))) (.n 45013 29047767528854 (.n 44983 65624419749201 (.n 44971 88048193277635 (.n 44959 77692591274345 .e .e) .e) (.n 45007 24342426404268 .e .e)) (.n 45121 83883387395827 (.n 45061 69851080160480 .e .e) (.n 45127 44886093629382 .e .e)))) (.n 45403 43901738380607 (.n 45307 31862853861624 (.n 45259 67858879209447 (.n 45247 48693261583772 (.n 45181 85666973591740 .e .e) .e) (.n 45289 14506370318850 .e .e)) (.n 45343 62582025683961 (.n 45337 60434411764633 (.n 45319 58395930181319 .e .e) .e) (.n 45361 68052265448922 .e .e))) (.n 45523 74034112803561 (.n 45439 17868603930986 (.n 45433 14297200653058 (.n 45427 54415332425569 .e .e) .e) (.n 45481 70014692139685 .e .e)) (.n 45553 93118836085598 (.n 45541 67432596071774 .e .e) (.n 45589 3123001411634 .e .e))))) (.n 46093 56434379686887 (.n 45823 2128366198313 (.n 45697 29168378253761 (.n 45673 68105318189847 (.n 45667 66932145936887 (.n 45631 58807578701810 .e .e) .e) (.n 45691 16933290371761 .e .e)) (.n 45763 70910189721178 (.n 45757 81838563060388 (.n 45751 84256207417873 .e .e) .e) (.n 45817 91496120171699 .e .e))) (.n 45979 65699427592217 (.n 45943 87302104064679 (.n 45853 51724210994576 (.n 45841 62134660878790 .e .e) .e) (.n 45949 18133623924788 .e .e)) (.n 46027 81504885965751 (.n 46021 7181525694901 .e .e) (.n 46051 64100511733689 .e .e)))) (.n 46261 90265375812503 (.n 46171 95016953487903 (.n 46147 54592848843738 (.n 46141 58332994699843 (.n 46099 69120695180050 .e .e) .e) (.n 46153 21069758915430 .e .e)) (.n 46219 65374139147842 (.n 46183 81206643564411 .e .e) (.n 46237 22201343503596 .e .e))) (.n 46351 34962372975978 (.n 46309 30515767224361 (.n 46279 92932367338246 (.n 46273 97005106338619 .e .e) .e) (.n 46327 29690432001002 .e .e)) (.n 46399 42324038583298 (.n 46381 34050363473129 .e .e) (.n 46411 98668784352703 .e .e))))))

def cubeTreebbbb : Dict := (.n 44683 74354575619647 cubeTreebbbba cubeTreebbbbb)

def cubeTreebbb : Dict := (.n 42967 43946939360552 cubeTreebbba cubeTreebbbb)

def cubeTreebb : Dict := (.n 39883 17293596956452 cubeTreebba cubeTreebbb)

def cubeTreeb : Dict := (.n 33601 25668512016709 cubeTreeba cubeTreebb)

def cubeTree : Dict := (.n 21247 4622803878972 cubeTreea cubeTreeb)

def pointTreeaaaaaa : Dict := (.n 1500003 1049095 (.n 1000001 7 (.n 750001 3 (.n 550001 301876741406721520435209961989 (.n 450001 3 (.n 300001 3 .e .e) .e) (.n 700001 13 (.n 650001 7 .e .e) .e)) (.n 900001 3 (.n 850001 25878812420997123171942415205899 (.n 800001 9822952221573121808793611796997 .e .e) .e) (.n 950001 7 .e .e))) (.n 1250001 87613240545116164299161619402253 (.n 1100001 13 (.n 1050003 1049093 (.n 1050001 3 .e .e) .e) (.n 1200001 3 (.n 1150001 304626279443333122726297615467015 .e .e) .e)) (.n 1450001 860037785832652806815744025167895 (.n 1400001 1307829792604160004089446419662347 (.n 1350001 3 .e .e) .e) (.n 1500001 3 .e .e)))) (.n 2400003 7 (.n 2000001 7 (.n 1700001 7 (.n 1650001 3 (.n 1600001 314907929655377926343884824905747 .e .e) .e) (.n 1900001 14732561363404062725426380824120845 (.n 1750001 13 .e .e) .e)) (.n 2250001 3 (.n 2150001 35890461548743229449961472033560093 (.n 2100001 3 .e .e) .e) (.n 2350001 7 .e .e))) (.n 3000001 3 (.n 2650001 13 (.n 2600001 19 (.n 2450001 13451350252671467536069427243787829 .e .e) .e) (.n 2850003 1049611 (.n 2750001 7 .e .e) .e)) (.n 3450001 3 (.n 3350001 37 (.n 3100001 7 .e .e) .e) (.n 3650001 1080247787284222443530328473639846931 .e .e)))))

def pointTreeaaaaa : Dict := (.n 3700001 13 pointTreeaaaaaa (.n 9150003 13 (.n 5900001 7 (.n 4850001 7 (.n 4000001 61 (.n 3900001 3 (.n 3750003 7 .e .e) .e) (.n 4350001 3 (.n 4200003 1060395 .e .e) .e)) (.n 5500001 7 (.n 5200001 7 (.n 5100003 1049613 .e .e) .e) (.n 5550003 7 .e .e))) (.n 7350003 19 (.n 6600001 3 (.n 6450003 1052173 (.n 6000003 72254539872337938664652861868061 .e .e) .e) (.n 7000001 213056509464484202414105952256076299817 (.n 6900003 7 .e .e) .e)) (.n 8250003 13 (.n 8100001 3 (.n 7800003 1049093 .e .e) .e) (.n 8700003 7 .e .e)))) (.n 13200003 7 (.n 11400003 17343166288502456341286092880745491 (.n 10050003 7 (.n 9950001 31 (.n 9600003 19 .e .e) .e) (.n 10950003 1049095 (.n 10500003 1052191 .e .e) .e)) (.n 12300003 1049093 (.n 12100001 19 (.n 11850003 7 .e .e) .e) (.n 12750003 7843520343834624015912140872614923 .e .e))) (.n 15450003 185827489169389649944091033694897169 (.n 14550003 1049093 (.n 14100003 13 (.n 13650003 1052701 .e .e) .e) (.n 15000003 7 .e .e)) (.n 16800003 502910305976642437131245977666847237 (.n 16350003 7 (.n 15900003 19 .e .e) .e) (.n 17250003 1049095 .e .e))))))

def pointTreeaaaaba : Dict := (.n 27600003 7 (.n 22650003 7 (.n 20400003 1049095 (.n 19050003 1049093 (.n 18600003 1049623 (.n 18150003 7 .e .e) .e) (.n 19950003 13 (.n 19500003 7 .e .e) .e)) (.n 21750003 1050123 (.n 21300003 7 (.n 20850003 13 .e .e) .e) (.n 22200003 7020856648695422648342858956903809547 .e .e))) (.n 25350003 61 (.n 24000003 31 (.n 23550003 8410715305857942814734050918483362309 (.n 23100003 73 .e .e) .e) (.n 24900003 12962001325982962155567028633754141725 (.n 24450003 7 .e .e) .e)) (.n 26700003 13 (.n 26250003 13698063904891333509148521267322421773 (.n 25800003 7 .e .e) .e) (.n 27150003 79 .e .e)))) (.n 33450003 34212441043562012344387213721802909221 (.n 31200003 43 (.n 29400003 61 (.n 28950003 7 (.n 28500003 1049613 .e .e) .e) (.n 30750003 7 (.n 29850003 1049095 .e .e) .e)) (.n 32100003 7 (.n 31650003 13 (.n 31450007 19 .e .e) .e) (.n 33000003 19 .e .e))) (.n 36600003 1050123 (.n 35250003 7 (.n 34350003 97 (.n 33900003 7 .e .e) .e) (.n 36150003 1049095 (.n 35700003 67 .e .e) .e)) (.n 37950003 31 (.n 37500003 13 (.n 37000007 7 .e .e) .e) (.n 38400003 7 .e .e)))))

def pointTreeaaaab : Dict := (.n 38850003 1056799 pointTreeaaaaba (.n 53250003 103 (.n 46500003 7 (.n 42900003 1057709329793031347896370803507391628819 (.n 40650003 874924605431047685406765534412978261009 (.n 40200003 7 (.n 39750003 445154743390530686156848313139382191123 .e .e) .e) (.n 42000003 1049099 (.n 41100003 29542307096709515182165118157044057643 .e .e) .e)) (.n 44700003 7 (.n 44250003 13 (.n 43350003 7 .e .e) .e) (.n 45150003 157 .e .e))) (.n 49650003 7 (.n 47850003 7 (.n 47400003 1049611 (.n 46950003 1049099 .e .e) .e) (.n 49200003 13 (.n 48600007 3 .e .e) .e)) (.n 51450003 37 (.n 51000003 7 (.n 50100003 13 .e .e) .e) (.n 52350003 19 .e .e)))) (.n 58650003 19 (.n 55500003 1049101 (.n 54150007 3 (.n 54150003 7 (.n 53700003 6698808979339030096773174735667413910545 .e .e) .e) (.n 54600003 67 (.n 54150021 1064489 .e .e) .e)) (.n 56850003 61 (.n 56400003 1050123 (.n 55950003 7 .e .e) .e) (.n 57750003 1049613 .e .e))) (.n 62700003 79 (.n 60450003 7 (.n 60000003 127 (.n 59100003 7 .e .e) .e) (.n 60900003 13 .e .e)) (.n 64950003 37 (.n 63600003 7 (.n 63150003 1051689 .e .e) .e) (.n 65400003 7 .e .e))))))

def pointTreeaaaa : Dict := (.n 17700003 31 pointTreeaaaaa pointTreeaaaab)

def pointTreeaaabaa : Dict := (.n 87450003 7 (.n 74850003 7 (.n 70350003 1049623 (.n 69000003 16471538402719812778721344644710652445713 (.n 68100003 37 (.n 65850003 31 .e .e) .e) (.n 69900003 7 (.n 69450003 19 .e .e) .e)) (.n 73500003 13 (.n 72600003 13 (.n 71300007 13 .e .e) .e) (.n 74400003 1052183 .e .e))) (.n 82900007 7 (.n 78450003 13 (.n 78000003 7 (.n 75750003 19 .e .e) .e) (.n 80700003 1049623 (.n 79350003 7 .e .e) .e)) (.n 85200003 13 (.n 83850003 304157764622886494915788873583821087312401 (.n 82950003 51508568034320645942149242683392369361957 .e .e) .e) (.n 85650003 7 .e .e)))) (.n 100050007 3 (.n 93750003 7 (.n 89250003 43 (.n 88450007 13 (.n 87900003 193419046109262133911879755916902696485393 .e .e) .e) (.n 92400003 618378071158583454707220592040345965695517 (.n 90150003 13 .e .e) .e)) (.n 97350003 1050653 (.n 95100003 7 (.n 94650003 307 .e .e) .e) (.n 98250003 7 .e .e))) (.n 105600007 3 (.n 103650003 19 (.n 100500003 277 (.n 100050021 1049093 .e .e) .e) (.n 105000003 1052701 (.n 104100003 43 .e .e) .e)) (.n 112650003 7 (.n 109950003 19 (.n 107700003 7 .e .e) .e) (.n 113100003 1049641 .e .e)))))

def pointTreeaaaba : Dict := (.n 117200007 43 pointTreeaaabaa (.n 159900003 7 (.n 138750003 5563719801057229277238395052700467719314469 (.n 132900003 7 (.n 123000003 349 (.n 122750007 73 (.n 118950003 7 .e .e) .e) (.n 132000003 13 (.n 128850003 5545497615805739118341652626119066066355743 .e .e) .e)) (.n 134350007 13 (.n 134250003 9416799667799245470871060648951808508303909 (.n 133350003 1050141 .e .e) .e) (.n 134700003 7 .e .e))) (.n 151500007 3 (.n 143700003 13 (.n 139900007 73 (.n 139200003 7 .e .e) .e) (.n 144600003 1053213 (.n 144150003 7 .e .e) .e)) (.n 155400039 1050123 (.n 155400013 3 (.n 154500003 13 .e .e) .e) (.n 157050007 3 .e .e)))) (.n 186900003 19 (.n 174200007 325669656663049825157266354995715638807 (.n 167100003 13 (.n 164850003 37 (.n 163950003 35986273644931575677302866091520819747098143 .e .e) .e) (.n 174000013 3 (.n 168650007 1849653577588723647774837099725256393233 .e .e) .e)) (.n 182850003 337 (.n 177450003 31 (.n 177000003 7 .e .e) .e) (.n 185800007 43 .e .e))) (.n 202950007 3 (.n 194100003 61 (.n 193200003 1069629 (.n 191350007 151 .e .e) .e) (.n 197250003 181 .e .e)) (.n 208500003 7 (.n 207150003 7 (.n 204450003 159558498000886024165738414327070720706489387 .e .e) .e) (.n 208500007 3 .e .e))))))

def pointTreeaaabba : Dict := (.n 305850007 3 (.n 259950007 3 (.n 238200003 19 (.n 225650007 18871762823712284871229703847936754200107 (.n 220100007 23551853985882275533291624595456471335947 (.n 213000003 13 .e .e) .e) (.n 237250007 19 (.n 232350003 7 .e .e) .e)) (.n 254400007 3 (.n 245850003 136725840315911123499776737601126400856171061 (.n 242800007 16541311881931833742458946007859587187205 .e .e) .e) (.n 254400021 148884006226422661248738918948667917 .e .e))) (.n 283850013 13 (.n 265650003 13 (.n 265250013 7 (.n 262900019 37 .e .e) .e) (.n 277100007 7 (.n 271550007 139 .e .e) .e)) (.n 294250007 13 (.n 292200003 7 (.n 288700007 79 .e .e) .e) (.n 296700003 7 .e .e)))) (.n 391600007 1141421261949592166462914997859124366811701 (.n 362850007 3 (.n 328550007 183028929594995507310100560740352473170437 (.n 323000007 7 (.n 311400007 3 .e .e) .e) (.n 345700007 630736749817896069987041421269402236225035 (.n 340150007 699523902086151001381273786803815127712785 .e .e) .e)) (.n 375100013 7 (.n 374450007 13 (.n 362850021 1050671 .e .e) .e) (.n 380000007 83755366822064363609784536583373612913683 .e .e))) (.n 422850019 3 (.n 408750007 3 (.n 397150007 7 (.n 393700013 7 .e .e) .e) (.n 420000003 19 (.n 408750021 1049611 .e .e) .e)) (.n 448600007 31 (.n 431450007 397 (.n 425900007 61 .e .e) .e) (.n 460200007 3 .e .e)))))

def pointTreeaaabb : Dict := (.n 465750007 3 pointTreeaaabba (.n 613400013 31208163627405359246213396666778677152273 (.n 546350031 19 (.n 511650007 3 (.n 484950013 3 (.n 482900007 5523550064654081665662976197289575240175117 (.n 477350007 9199331985526722413815398595769140033618445 .e .e) .e) (.n 503550013 3 (.n 494500007 109 .e .e) .e)) (.n 534350007 13 (.n 517200021 7 (.n 517200007 3 .e .e) .e) (.n 545950007 37 .e .e))) (.n 594800013 19 (.n 563100021 7 (.n 563100007 3 (.n 551500007 37 .e .e) .e) (.n 580250007 13 (.n 568650007 3 .e .e) .e)) (.n 605850019 3 (.n 602950007 199 (.n 597400007 13 .e .e) .e) (.n 605850057 13 .e .e)))) (.n 705850007 234941523406082822143300075747278849023148555 (.n 666000007 3 (.n 648850007 71917086426064305222923059509329921160516627 (.n 631700007 69120670181660038386013962451078349750273547 (.n 620100007 3 .e .e) .e) (.n 654900003 1050135 (.n 654400007 39899348932273035433292595511086285967066131 .e .e) .e)) (.n 688700007 67199774066751629673318318303582618606371851 (.n 683150007 7 (.n 671550021 365199489524033490780289970995961266693 .e .e) .e) (.n 704650013 19 .e .e))) (.n 734600007 313 (.n 723000007 3 (.n 717450021 37 (.n 717450007 3 .e .e) .e) (.n 723250013 52265275788747170219295275299636811664425 .e .e)) (.n 765800019 79 (.n 751750007 235922076352649502816162283836827239633388049 (.n 740150007 13 .e .e) .e) (.n 768900007 3 .e .e))))))

def pointTreeaaab : Dict := (.n 208500021 6458146946081095922509415104390185 pointTreeaaaba pointTreeaaabb)

def pointTreeaaa : Dict := (.n 65750007 31 pointTreeaaaa pointTreeaaab)

def pointTreeaabaaa : Dict := (.n 980250021 13 (.n 871800021 1049093 (.n 833100013 3 (.n 814500013 3 (.n 808750007 822640018128175926656449905046899918232094743 (.n 791600007 67 .e .e) .e) (.n 825900021 79 (.n 825900007 3 .e .e) .e)) (.n 854650007 43 (.n 837500007 57310882433374271460537794976494388665649175 (.n 833100039 31 .e .e) .e) (.n 860200007 691 .e .e))) (.n 943050031 3 (.n 924350013 157 (.n 906100007 523 (.n 888950007 19 .e .e) .e) (.n 942950013 889353509346154898055496229978113751914015 (.n 940400007 1197373572081278295533672202964539803608810543 .e .e) .e)) (.n 963100007 13 (.n 948800019 7 (.n 945950007 19 .e .e) .e) (.n 980250007 3 .e .e)))) (.n 1111900007 73 (.n 1048850007 9902242101307362040951603911380174864129577 (.n 1026150021 13 (.n 1026150007 3 (.n 997400007 7 .e .e) .e) (.n 1034200013 7 (.n 1031700007 3 .e .e) .e)) (.n 1094750007 2771045704985265987125190329121767426222724143 (.n 1060450007 568181196784288510747161395916623054879331881 (.n 1052800013 3968750057055867427825909935400551426818565 .e .e) .e) (.n 1108750019 7 .e .e))) (.n 1162650013 3 (.n 1134600021 766675243601484290458016835176022150161 (.n 1134600007 3 (.n 1117450007 7 .e .e) .e) (.n 1144050039 7 (.n 1144050013 3 .e .e) .e)) (.n 1220350007 151 (.n 1203200007 13 (.n 1180500021 37 .e .e) .e) (.n 1230700043 4936724272429198213363557991674282503 .e .e)))))

def pointTreeaabaa : Dict := (.n 1231950007 3 pointTreeaabaaa (.n 1511900007 31 (.n 1340400007 3 (.n 1288950021 43 (.n 1266250007 13 (.n 1253900013 67 (.n 1249100007 13 .e .e) .e) (.n 1283400007 3 (.n 1272500013 7 .e .e) .e)) (.n 1323250007 28955256451427335064247048602457341954448425515 (.n 1317700007 10786036561133211956090372096657509582941194781 (.n 1291750019 7 .e .e) .e) (.n 1334850021 19 .e .e))) (.n 1443300021 1049093 (.n 1391850007 3 (.n 1382350013 19 (.n 1363750013 73 .e .e) .e) (.n 1420600007 79215990748340296069410531574451299944651297309 (.n 1403450007 7 .e .e) .e)) (.n 1489200021 13 (.n 1473600013 3 (.n 1451700019 3 .e .e) .e) (.n 1492200013 3 .e .e)))) (.n 1711900013 13 (.n 1609250007 41030424459065149508841656812403661212253162021 (.n 1583450013 79 (.n 1563350007 77732634747648568455472661135991347611821146647 (.n 1546200007 3 .e .e) .e) (.n 1602050013 81292738427816304994193244392023655757906437 (.n 1597650021 7 .e .e) .e)) (.n 1693300013 69647809290829410190900592880753051009024517 (.n 1643550021 7 (.n 1634700019 3 .e .e) .e) (.n 1695000007 3 .e .e))) (.n 1803150013 3 (.n 1794650019 907970965640868611133277004549327489598495 (.n 1752000021 1049101 (.n 1712150007 13 .e .e) .e) (.n 1797900021 744864092122516431608218166519400604369937 .e .e)) (.n 1821750039 302766355346902540616990064643366466107 (.n 1821750013 3 (.n 1803450007 3 .e .e) .e) (.n 1832200007 411948555046819369697171155190616293378727092255 .e .e))))))

def pointTreeaababa : Dict := (.n 2249350007 19 (.n 2060700021 31 (.n 1952250021 193 (.n 1913000013 7 (.n 1906350021 1049613 (.n 1889200007 765980561136334879669988960502633961884383183903 .e .e) .e) (.n 1940650007 67 (.n 1931600013 7 .e .e) .e)) (.n 2035900031 7 (.n 2022850013 97 (.n 1977650019 5083509142439883986438718043665205548812817 .e .e) .e) (.n 2041450013 7 .e .e))) (.n 2132700039 37 (.n 2106600021 2653331369444457186711306711020341319173131 (.n 2095000007 13 (.n 2077850007 7 .e .e) .e) (.n 2132700013 3 (.n 2112150007 3 .e .e) .e)) (.n 2151300013 3 (.n 2140650037 3 (.n 2137600019 7804928741639031804164833755634075739883019 .e .e) .e) (.n 2215050021 1049093 .e .e)))) (.n 2438000007 7 (.n 2369400021 19 (.n 2320600019 127 (.n 2261150013 707119459288931966823227720173800655021409291 (.n 2260950021 1049101 .e .e) .e) (.n 2369400007 3 (.n 2352400013 643 .e .e) .e)) (.n 2415300021 1049093 (.n 2398150007 43 (.n 2371000013 49196408943630693335496130937067931572371975 .e .e) .e) (.n 2432600031 181 .e .e))) (.n 2506600007 5640719420809038992812166487737507355037164374053 (.n 2480550019 3 (.n 2462250013 3 (.n 2449600007 37 .e .e) .e) (.n 2480850013 3 (.n 2480550057 4204596616162238791990509569816920581 .e .e) .e)) (.n 2535350007 2055833310768463143149691341374636399005191635493 (.n 2523750021 13 (.n 2523750007 3 .e .e) .e) (.n 2569650021 223 .e .e)))))

def pointTreeaabab : Dict := (.n 2572100013 7 pointTreeaababa (.n 3141150021 67 (.n 2878350021 1049099 (.n 2744500043 1715452035038942787011311042562922122257 (.n 2678100021 7 (.n 2663550019 3 (.n 2590700013 31 .e .e) .e) (.n 2724000021 7 (.n 2681950013 7 .e .e) .e)) (.n 2823500019 3018209167284061519169454720050793123152909 (.n 2810400039 7 (.n 2810400013 3 .e .e) .e) (.n 2832450021 43 .e .e))) (.n 3011500013 13785878073545822712771685908922236930312897031 (.n 2924500037 7 (.n 2920250013 829 (.n 2901650013 241 .e .e) .e) (.n 3006500019 98777792510790146894127432277059177085665803 (.n 2986800021 13 .e .e) .e)) (.n 3121350013 3 (.n 3032700021 13 (.n 3030100013 15052152213713664120466044355362265500721351697 .e .e) .e) (.n 3121350039 1049611 .e .e)))) (.n 3495750021 13 (.n 3349450019 7 (.n 3231200013 31865565246702946949658582713157392796857926161 (.n 3187050021 1049093 (.n 3166450019 547 .e .e) .e) (.n 3341400021 277 (.n 3295500021 1051165 .e .e) .e)) (.n 3450900013 3 (.n 3449850021 439 (.n 3359650013 28271891659539149918716302459931302301297803799 .e .e) .e) (.n 3469500013 3 .e .e))) (.n 3579350013 7 (.n 3525450093 7 (.n 3525450031 3 (.n 3509400019 3 .e .e) .e) (.n 3560750013 11655493668807006340581792154562147126806840851 .e .e)) (.n 3670600013 37 (.n 3650100021 1050123 (.n 3604200021 1052173 .e .e) .e) (.n 3689200013 151 .e .e))))))

def pointTreeaaba : Dict := (.n 1866500007 19 pointTreeaabaa pointTreeaabab)

def pointTreeaabbaa : Dict := (.n 4329700013 68963282512484201896254090773241397251424650251 (.n 4035350019 811 (.n 3912900021 379989673296134843216735765191720963201303051 (.n 3799050039 1049093 (.n 3758550021 7 (.n 3692400057 7 .e .e) .e) (.n 3852350019 7 (.n 3804450021 7 .e .e) .e)) (.n 4000150013 13 (.n 3958800021 151 (.n 3922150031 13 .e .e) .e) (.n 4018750013 103 .e .e))) (.n 4195300019 2060629788269731300751572992440768924178711045 (.n 4110000039 7 (.n 4110000013 3 (.n 4067250021 129077997345427314656490292176198045397681681 .e .e) .e) (.n 4128600013 3 (.n 4113150021 1052173 .e .e) .e)) (.n 4238450013 7 (.n 4221600021 1049117 (.n 4219850013 7 .e .e) .e) (.n 4267500021 19 .e .e)))) (.n 4673300037 13 (.n 4538250019 3 (.n 4421850021 989181799816557071639676191583135338071852045 (.n 4378300019 43 (.n 4375950021 223 .e .e) .e) (.n 4530300021 13 (.n 4458150013 3 .e .e) .e)) (.n 4592900073 109 (.n 4576200021 433 (.n 4568000013 13 .e .e) .e) (.n 4659250013 292330680243108186696379696415519539203596354059 .e .e))) (.n 4787700039 851552747868995794454447252072042793535507 (.n 4730550021 1049093 (.n 4721250019 3 (.n 4684650021 1050123 .e .e) .e) (.n 4787700013 3 (.n 4769100013 3 .e .e) .e)) (.n 4881200019 643 (.n 4878950013 7 (.n 4839000021 7 .e .e) .e) (.n 4884900021 7 .e .e)))))

def pointTreeaabba : Dict := (.n 4993350021 13 pointTreeaabbaa (.n 5457150037 3 (.n 5206050043 3 (.n 5098650013 3 (.n 5047600079 7 (.n 5039250021 13 (.n 5015000031 37 .e .e) .e) (.n 5073550007 101920948172488704500301826926838277 (.n 5064200019 13 .e .e) .e)) (.n 5147700021 73 (.n 5117250013 3 (.n 5098650039 736707971949687724454708334926238015029777 .e .e) .e) (.n 5193600021 1049623 .e .e))) (.n 5347950021 43 (.n 5227100013 409 (.n 5224150019 31 (.n 5208500013 751 .e .e) .e) (.n 5302050021 19 (.n 5245050049 3 .e .e) .e)) (.n 5428200013 3 (.n 5411700031 3 (.n 5407150019 13 .e .e) .e) (.n 5456400021 541 .e .e)))) (.n 5757750013 3 (.n 5610750021 1049099 (.n 5556650013 19 (.n 5502300021 13 (.n 5468000007 499 .e .e) .e) (.n 5567100057 1066045 (.n 5567100019 3 .e .e) .e)) (.n 5666500013 19 (.n 5656650021 61 (.n 5647900013 7 .e .e) .e) (.n 5750100019 3 .e .e))) (.n 5910050019 7 (.n 5776350039 7 (.n 5776350013 3 (.n 5765100021 31 .e .e) .e) (.n 5811000021 109 .e .e)) (.n 5977450013 31 (.n 5965350021 7 (.n 5919450021 7 .e .e) .e) (.n 6073800021 1049093 .e .e))))))

def pointTreeaabbb : Dict := (.n 7295650013 7 (.n 6719850043 3 (.n 6428400021 19 (.n 6274050021 18338648787424029927268372972096402230571958789 (.n 6119700021 73 (.n 6105900013 3 (.n 6093050019 7 .e .e) .e) (.n 6253000019 7 (.n 6228150021 14951450237021637596670480877698075859337615909 .e .e) .e)) (.n 6382500021 73 (.n 6325600013 1382032845294957617631307062314830816876490397213 (.n 6307000013 2431716947339079665921525489337627810206687430161 .e .e) .e) (.n 6416850013 3 .e .e))) (.n 6536850021 13 (.n 6504550031 61 (.n 6436000019 31704053664897478727475116116146257926682052645 (.n 6435450013 3 .e .e) .e) (.n 6526700013 7 (.n 6519700049 43 .e .e) .e)) (.n 6655150013 7 (.n 6595950019 3 (.n 6582750021 1213 .e .e) .e) (.n 6691200021 32343993342971188100703807079760396293291902481 .e .e)))) (.n 6966100013 19 (.n 6845550021 31 (.n 6765000039 43 (.n 6765000013 3 (.n 6737100021 157 .e .e) .e) (.n 6778950057 105000422447666326331720706608337417142795 (.n 6778950019 3 .e .e) .e)) (.n 6901250031 7 (.n 6891450021 37 (.n 6874850013 8054020711642344569443175238206931782866391795731 .e .e) .e) (.n 6938900019 19 .e .e))) (.n 7154250021 331 (.n 7075950039 31399524278306258553308447776361681551098379 (.n 7045800021 7 (.n 6999900021 7 .e .e) .e) (.n 7121900019 43 .e .e)) (.n 7205950037 13 (.n 7204400013 4470356788350211905316359980975828159698948328983 (.n 7200150021 19 .e .e) .e) (.n 7281850019 218820081793513471464808468972316629405765468679 .e .e))))) (.n 8064600039 7 (.n 7753650039 19 (.n 7508850021 13 (.n 7354500021 61 (.n 7314250013 7 (.n 7308600021 409 .e .e) .e) (.n 7464850019 487 (.n 7462950021 19 .e .e) .e)) (.n 7617300021 4297860271276984945381406147215962935037264389 (.n 7533950013 127 (.n 7515350013 43 .e .e) .e) (.n 7663200021 75617718513803958318602951067726014061321127453 .e .e))) (.n 7967750019 13 (.n 7844900013 15663122621510130642019527169150654008534093274691 (.n 7817550021 229 (.n 7771650021 1049101 .e .e) .e) (.n 7954750091 1916907728975376180839542108984336450571 (.n 7926000021 43 .e .e) .e)) (.n 7994100031 3 (.n 7989800037 144740296895671417710318715557170384761258501 (.n 7971900021 109 .e .e) .e) (.n 8064600013 3 .e .e)))) (.n 8493700019 7 (.n 8310700019 7 (.n 8150750019 7 (.n 8126250021 7 (.n 8080350021 7 .e .e) .e) (.n 8280600021 241 (.n 8234700021 19 .e .e) .e)) (.n 8412750013 3 (.n 8390800031 7 (.n 8389050021 241 .e .e) .e) (.n 8434950021 1049613 .e .e))) (.n 8653650057 7 (.n 8589300021 31 (.n 8543400021 13 (.n 8504000013 19154659384622415368586962219829582417108385137183 .e .e) .e) (.n 8653650019 3 .e .e)) (.n 8743650021 1050123 (.n 8742300039 1049093 (.n 8697750021 1051 .e .e) .e) (.n 8836650019 3 .e .e))))))

def pointTreeaabb : Dict := (.n 6087300039 79 pointTreeaabba pointTreeaabbb)

def pointTreeaab : Dict := (.n 3692400019 3 pointTreeaaba pointTreeaabb)

def pointTreeaa : Dict := (.n 774450007 3 pointTreeaaa pointTreeaab)

def pointTreeabaaaa : Dict := (.n 9623850021 409 (.n 9161100097 3 (.n 9053250013 3 (.n 8996600019 535761747089556391167955155027305824261894835725 (.n 8898000021 271 (.n 8852150013 7 .e .e) .e) (.n 9052350021 13 (.n 9006450021 13 .e .e) .e)) (.n 9122550003 13 (.n 9071850013 3 (.n 9053250039 19 .e .e) .e) (.n 9160800021 7 .e .e))) (.n 9469500021 43 (.n 9206700021 7 (.n 9181400043 31 (.n 9179600019 298671795232336169389884369798376534840851039243 .e .e) .e) (.n 9401400013 3 (.n 9315150021 757 .e .e) .e)) (.n 9602500013 7 (.n 9515400021 13 (.n 9483650031 2505751256873668059027087034770626977577566749 .e .e) .e) (.n 9621100013 7 .e .e)))) (.n 9880350093 43 (.n 9778200021 1050123 (.n 9730950039 7 (.n 9712350013 3 (.n 9669750021 1049099 .e .e) .e) (.n 9738600111 1050123 (.n 9738600037 3 .e .e) .e)) (.n 9865500057 13 (.n 9865500019 3 (.n 9824100021 1291 .e .e) .e) (.n 9880350031 3 .e .e))) (.n 10241250021 7 (.n 10041900039 319222094438332360676065937143208352536331793 (.n 10025450019 79 (.n 9978450021 858898692036142856462748622524390388541656673851 .e .e) .e) (.n 10208450019 67 (.n 10086900021 877 .e .e) .e)) (.n 10368400019 43 (.n 10287150021 7 (.n 10280200013 13 .e .e) .e) (.n 10390050091 3 .e .e)))))

def pointTreeabaaa : Dict := (.n 10395600021 19 pointTreeabaaaa (.n 11285950061 6230615923525232405344422591987720958513181 (.n 10894350019 3 (.n 10695200043 7 (.n 10549950021 13 (.n 10522450037 877 (.n 10441500021 43 .e .e) .e) (.n 10595850021 313 (.n 10551400019 7 .e .e) .e)) (.n 10750200021 402408782100157312117853595895769726983532712979 (.n 10719600039 331 (.n 10711350019 3 .e .e) .e) (.n 10858650021 421 .e .e))) (.n 11140400013 7 (.n 11030550039 7 (.n 11013000021 13 (.n 10973200031 19 .e .e) .e) (.n 11127500049 73 (.n 11058900021 13 .e .e) .e)) (.n 11250250013 636668450958583634203172531976278428352523453859389 (.n 11213250021 1325699401737668152188711600130067031662147404307 (.n 11167350021 19 .e .e) .e) (.n 11268850013 7 .e .e)))) (.n 11740200019 3 (.n 11521950021 13 (.n 11369900031 997 (.n 11367600021 7 (.n 11321700021 7 .e .e) .e) (.n 11412000061 3 (.n 11397250019 109 .e .e) .e)) (.n 11689650013 3 (.n 11630400021 31 (.n 11580250019 5126762333234800769386227886983080968199627607057 .e .e) .e) (.n 11708250039 13 .e .e))) (.n 11985000021 43 (.n 11830650021 1534814240834398640274022814189509122465337180689 (.n 11784750021 1562687914514036509507218689230459083168656917005 (.n 11740200057 463 .e .e) .e) (.n 11939100021 1049613 .e .e)) (.n 12139350021 37 (.n 12093450021 3584166530784839321120915235802429941360574340133 (.n 12019200039 1050135 .e .e) .e) (.n 12266150019 1621 .e .e))))))

def pointTreeabaaba : Dict := (.n 13065450021 13 (.n 12696900039 7 (.n 12462750031 3 (.n 12402150049 3 (.n 12402150021 7 (.n 12293700021 19 .e .e) .e) (.n 12426100019 13 (.n 12402150147 7 .e .e) .e)) (.n 12602400021 37 (.n 12556500021 13 (.n 12477200013 3673 .e .e) .e) (.n 12609100019 19 .e .e))) (.n 12911100021 97 (.n 12806750013 7 (.n 12756750021 151 (.n 12710850021 691 .e .e) .e) (.n 12865200021 1050143 (.n 12859450031 19597922623777808088801211843723866937285411335 .e .e) .e)) (.n 13055100037 3 (.n 13007850039 2282242427795044157260229510292806047732072967 (.n 12952050057 7 .e .e) .e) (.n 13055100111 79 .e .e)))) (.n 13636950021 10518375820556887889611322066208548664122978078221 (.n 13356000013 3 (.n 13295000019 7 (.n 13173900021 61 (.n 13112000019 7 .e .e) .e) (.n 13337400013 3 (.n 13328250021 19 .e .e) .e)) (.n 13482600021 7 (.n 13454950019 7 (.n 13374150021 31 .e .e) .e) (.n 13528500021 7 .e .e))) (.n 13945650021 1049613 (.n 13685550039 1021 (.n 13682850021 7088963988026074478054269743270200344584846578707 (.n 13637950019 907 .e .e) .e) (.n 13837200021 79 (.n 13797900019 3 .e .e) .e)) (.n 13996500039 13 (.n 13980900019 3 (.n 13952300031 7 .e .e) .e) (.n 14015100013 3 .e .e)))))

def pointTreeabaab : Dict := (.n 14100000021 19 pointTreeabaaba (.n 14918550067 3 (.n 14674200039 73 (.n 14408700021 1933 (.n 14254350021 199 (.n 14145900021 67 (.n 14140850019 631 .e .e) .e) (.n 14349000031 3 (.n 14300250021 1049101 .e .e) .e)) (.n 14608950021 7 (.n 14454600021 1049613 (.n 14454500013 31 .e .e) .e) (.n 14670550043 7 .e .e))) (.n 14857800073 3 (.n 14803900037 7 (.n 14765450013 73 (.n 14717400021 1867 .e .e) .e) (.n 14826750057 457 (.n 14826750019 3 .e .e) .e)) (.n 14893900013 779158510806541031678450238100608196123047256663611 (.n 14871750021 2287 (.n 14857800219 7 .e .e) .e) (.n 14917650021 103 .e .e)))) (.n 15380700021 1050655 (.n 15157600067 3770333808946929102440368042174062746141197 (.n 15009750019 3 (.n 14985150039 7 (.n 14918550201 19 .e .e) .e) (.n 15072000021 13 (.n 15026100021 13 .e .e) .e)) (.n 15226350021 19 (.n 15180450021 10417032191160368201483298566310369584751880962579 (.n 15169700019 53377231116227649882991384138878822829272633443365 .e .e) .e) (.n 15352700019 7 .e .e))) (.n 15643500021 7 (.n 15512650019 7 (.n 15489150021 17970599208184619090078384038874438644542263264285 (.n 15441850031 13 .e .e) .e) (.n 15587750037 37 .e .e)) (.n 15754100013 7 (.n 15689400021 7 (.n 15662850039 1050141 .e .e) .e) (.n 15797850021 139 .e .e))))))

def pointTreeabaa : Dict := (.n 12271250037 7 pointTreeabaaa pointTreeabaab)

def pointTreeababaa : Dict := (.n 17032650021 13 (.n 16541500019 139 (.n 16038600057 31 (.n 15973800039 61 (.n 15952200021 37 (.n 15843750021 307 .e .e) .e) (.n 16038600019 3 (.n 15998100021 19 .e .e) .e)) (.n 16415250021 31 (.n 16260900021 19 (.n 16152450021 73 .e .e) .e) (.n 16461150021 103 .e .e))) (.n 16924200021 56660788332024363841804484914711005390448222538769 (.n 16651500039 7 (.n 16615500021 1609 (.n 16569600021 13 .e .e) .e) (.n 16769850021 7 (.n 16723950021 7 .e .e) .e)) (.n 16962450039 43 (.n 16931400093 37 (.n 16931400031 3 .e .e) .e) (.n 17009950049 811 .e .e)))) (.n 17410400019 84637594401095852629498383811217933520086809709585 (.n 17328100031 7 (.n 17132100129 7 (.n 17132100043 3 (.n 17067450019 3 .e .e) .e) (.n 17232900021 181 (.n 17187000021 49430752957879014160465084250851831447561923986961 .e .e) .e)) (.n 17387250021 73 (.n 17341350021 7041188051050271945356615703596099751127841505815 (.n 17336550037 3 .e .e) .e) (.n 17401850013 19 .e .e))) (.n 17753350019 7 (.n 17570350019 859 (.n 17541600021 13 (.n 17495700021 157 .e .e) .e) (.n 17695950021 3001 (.n 17640150039 181 .e .e) .e)) (.n 17951100039 7 (.n 17913300057 7 (.n 17804400021 7 .e .e) .e) (.n 17958750021 367 .e .e)))))

def pointTreeababa : Dict := (.n 18004650021 787 pointTreeababaa (.n 18939750039 67 (.n 18599200019 31 (.n 18313350021 37 (.n 18159000021 19 (.n 18120400037 19 (.n 18113100021 9929529314284777460751399195773725677988265591315 .e .e) .e) (.n 18284600049 337 (.n 18267450021 3331 .e .e) .e)) (.n 18467700021 3631 (.n 18439250019 13 (.n 18420950031 1741 .e .e) .e) (.n 18576150021 13 .e .e))) (.n 18782200019 13 (.n 18645900129 37084464796260722045096364212237578275365 (.n 18645900043 3 (.n 18628800039 283 .e .e) .e) (.n 18776400021 21513018796489486475150021461283587253876516460585 (.n 18730500021 8899046131728359844728304540060905268850023467543 .e .e) .e)) (.n 18930750021 7 (.n 18884850021 7 (.n 18817650031 3 .e .e) .e) (.n 18939750013 3 .e .e)))) (.n 19617450013 3 (.n 19347900021 151 (.n 19085100021 13 (.n 19039200021 13 (.n 18942150019 3 .e .e) .e) (.n 19239450021 8690176965754338195910157480757950729431499147793 (.n 19125150057 19 .e .e) .e)) (.n 19548150021 13 (.n 19502250021 97 (.n 19400750151 7 .e .e) .e) (.n 19604200079 19521927986047783372065344439792446443099155 .e .e))) (.n 19856850021 523 (.n 19702500021 172156583230196565857040478154263274690980470063633 (.n 19656600021 127 (.n 19617450039 7 .e .e) .e) (.n 19810950021 1049101 .e .e)) (.n 19928400039 37 (.n 19910500031 493046846721940879330420077366230935153759748627 (.n 19869200037 93901848654723814833027072659554828301354664991 .e .e) .e) (.n 19971000019 3 .e .e))))))

def pointTreeababb : Dict := (.n 22743600021 43 (.n 21246000021 2389 (.n 20582700021 13 (.n 20313950019 7 (.n 20154000019 3 (.n 20143400103 508688622885219179123181641793545541779979 (.n 20119650021 31 .e .e) .e) (.n 20307200031 2239 (.n 20274000021 34014879416291467131003203766194863892084757628965 .e .e) .e)) (.n 20474250021 1049613 (.n 20428350021 174085067755553014824363806409364168140404830244389 (.n 20319900021 2311 .e .e) .e) (.n 20496950133 61 .e .e))) (.n 21045750021 7 (.n 20807200013 547 (.n 20653050037 3 (.n 20606100039 139 .e .e) .e) (.n 20999850057 1176857212167034230000705865861536163410216459 (.n 20917050039 277 .e .e) .e)) (.n 21182850019 3 (.n 21107450043 661 (.n 21091650021 7 .e .e) .e) (.n 21200100021 31 .e .e)))) (.n 22172100021 7 (.n 21863400021 19 (.n 21400350021 1231 (.n 21400050031 3 (.n 21354450021 1056799 .e .e) .e) (.n 21796750031 3385737030574547252853838378438216777740859739671 (.n 21594750039 307 .e .e) .e)) (.n 22017750021 197027790231780715790991318007158227022659148583979 (.n 21971850021 285832337735470280380956814205258193200753089446925 (.n 21905700039 7 .e .e) .e) (.n 22126200021 7 .e .e))) (.n 22583400039 201905994947528561532794267241696460812354851859 (.n 22434900021 472838530291864778871279707973225447450226253104657 (.n 22401850037 485850703685082354613653526283925035426409873927 (.n 22211700057 277 .e .e) .e) (.n 22554650019 7 .e .e)) (.n 22635150021 109 (.n 22635000061 3 (.n 22621250043 35901201804424681506710248491252423075908814347 .e .e) .e) (.n 22714600019 7 .e .e))))) (.n 23883000039 134995209681985569373077826440297211506757732881 (.n 23206650021 7 (.n 22897600019 7 (.n 22889600031 7 (.n 22789500021 414200298654543154575121625925553159458008777622545 (.n 22761050061 580654624455059241367864608080815726359216645 .e .e) .e) (.n 22894350039 601 (.n 22892400049 3 .e .e) .e)) (.n 23098200021 13 (.n 22943850021 31 (.n 22897950021 19 .e .e) .e) (.n 23185700037 7 .e .e))) (.n 23572050039 7 (.n 23406900021 666128338241530219354728410715262256126374253429779 (.n 23286300093 13 (.n 23286300031 3 .e .e) .e) (.n 23561250021 13 (.n 23447550127 3 .e .e) .e)) (.n 23715600021 43 (.n 23669700021 457 (.n 23583500019 1521551037885678775847424224243224333988672753109527 .e .e) .e) (.n 23869950021 944598973617759481966744130344718125131380062684695 .e .e)))) (.n 24750150021 337 (.n 24379150031 7 (.n 24086400057 1049095 (.n 24043750073 102619820230405919812385507948809432151360013 (.n 23978400021 1049613 .e .e) .e) (.n 24167050049 13 (.n 24132750021 307 .e .e) .e)) (.n 24612350019 950719242327463442622377052869760897751466778040363 (.n 24560700039 13 (.n 24441450021 1074377859371250333274790287583480986547007749622289 .e .e) .e) (.n 24641700021 1052703 .e .e))) (.n 25082800043 187289844610519801959644853700011832123691631109 (.n 24904500021 31 (.n 24871650039 7 (.n 24775850031 13 .e .e) .e) (.n 24934500037 3 .e .e)) (.n 25298250057 7 (.n 25259100021 43 (.n 25104750021 13 .e .e) .e) (.n 25413450021 7 .e .e))))))

def pointTreeabab : Dict := (.n 20011200021 7 pointTreeababa pointTreeababb)

def pointTreeaba : Dict := (.n 15838550031 73 pointTreeabaa pointTreeabab)

def pointTreeabbaaa : Dict := (.n 27355950019 3 (.n 26538000039 7 (.n 26030850021 79 (.n 25860300039 139 (.n 25718350037 13 (.n 25549350039 43 .e .e) .e) (.n 25984150019 109 (.n 25868700031 3 .e .e) .e)) (.n 26293650021 1049641 (.n 26265400031 9227945288828924786685804467982380879067361838615 (.n 26144100019 3 .e .e) .e) (.n 26448000021 7 .e .e))) (.n 27065400021 13 (.n 26802600021 397 (.n 26602350021 13 (.n 26596600043 241 .e .e) .e) (.n 26956950021 19 (.n 26848950039 13 .e .e) .e)) (.n 27265650021 151 (.n 27219750021 67 (.n 27172950057 1049099 .e .e) .e) (.n 27288350091 7 .e .e)))) (.n 28037400021 346915781285355201446380356643065295719642551813137 (.n 27698900019 7 (.n 27467150037 43 (.n 27374100021 37 (.n 27358250031 211 .e .e) .e) (.n 27528450021 7 (.n 27526650039 1288488225228831130919371522707121478055697580563 .e .e) .e)) (.n 27837600039 19 (.n 27754950031 3 (.n 27728700021 19 .e .e) .e) (.n 27858850019 7 .e .e))) (.n 28763250021 19 (.n 28300200021 1597 (.n 28251000037 3 (.n 28145850021 349 .e .e) .e) (.n 28515300039 19 (.n 28384800057 1049093 .e .e) .e)) (.n 28826250039 7 (.n 28809150021 241 (.n 28774850049 7 .e .e) .e) (.n 28847800031 19 .e .e)))))

def pointTreeabbaa : Dict := (.n 28917600021 73 pointTreeabbaaa (.n 30442500019 3 (.n 29814900013 3 (.n 29535000021 3733 (.n 29071950021 13 (.n 29058150043 3 (.n 28963500021 4392699590970951363679881522868393232957457168598559 .e .e) .e) (.n 29503950039 1669 (.n 29244500031 7 .e .e) .e)) (.n 29723650091 52122904992796612586795175516097755097859601 (.n 29699550079 3 (.n 29580900021 13 .e .e) .e) (.n 29735250021 7 .e .e))) (.n 30195750067 3 (.n 29956700067 37 (.n 29889600021 19 (.n 29814900039 19 .e .e) .e) (.n 30049500049 3 (.n 29999800037 7 .e .e) .e)) (.n 30337350093 1049613 (.n 30337350031 3 (.n 30259500057 7 .e .e) .e) (.n 30371400109 3 .e .e)))) (.n 31009300157 151639194974723103583110792347657781117445 (.n 30615450021 13 (.n 30571950043 3 (.n 30492600039 7 (.n 30461100021 4940074282302871888135772022838401155517663633998373 .e .e) .e) (.n 30602450247 953242091055145431867791926908471218235 (.n 30602450019 13 .e .e) .e)) (.n 30803550039 73 (.n 30783650037 31 (.n 30661350021 19 .e .e) .e) (.n 30924150021 19 .e .e))) (.n 31433100021 31 (.n 31278750021 457 (.n 31232850021 103 (.n 31124400021 13 .e .e) .e) (.n 31387200021 1322070364319007597043740477441970185410984986281491 .e .e)) (.n 31481250039 31 (.n 31471350057 1051159 (.n 31471350019 3 .e .e) .e) (.n 31587450021 13 .e .e))))))

def pointTreeabbaba : Dict := (.n 33748350021 1447 (.n 32532450111 7 (.n 32223600031 3 (.n 32050500021 1050667 (.n 31896150021 7 (.n 31826900031 53777419986895340802353418456272647513717364490769 .e .e) .e) (.n 32158950021 10089364265136692966925538733491493687472967407113769 (.n 32157250019 7 .e .e) .e)) (.n 32500200019 3 (.n 32469900039 1049611 (.n 32467650021 1054237 .e .e) .e) (.n 32532450037 3 .e .e))) (.n 33346050057 1049093 (.n 33130950021 13 (.n 33033500043 19 (.n 32780850039 1050123 .e .e) .e) (.n 33316450031 7 (.n 33316300037 15432593567325477982967057673094874293872660316677 .e .e) .e)) (.n 33594000021 13 (.n 33458550039 7 (.n 33393750021 1049629 .e .e) .e) (.n 33713150031 52851894228242477053549546008742052836158768939527 .e .e)))) (.n 34492800103 3 (.n 34308650073 7 (.n 33984050061 10465787585399603355971220932337677117596893701 (.n 33902700021 61 (.n 33769500039 109 .e .e) .e) (.n 34165500021 67 (.n 34110100061 13 .e .e) .e)) (.n 34379900109 67 (.n 34374900019 3 (.n 34319850021 1129 .e .e) .e) (.n 34447200039 37 .e .e))) (.n 34782900021 1069 (.n 34657300049 538855240362926949148674545420041060362533732869 (.n 34557900057 7 (.n 34547300043 13 .e .e) .e) (.n 34758150039 373 (.n 34674450021 577 .e .e) .e)) (.n 35091600021 7 (.n 35065100037 7434521377246472039191606581007260581905655138839 (.n 34806000031 3 .e .e) .e) (.n 35202700031 147343807506553519243288769428199154909203123147293 .e .e)))))

def pointTreeabbab : Dict := (.n 35403750019 3 pointTreeabbaba (.n 37406850021 79 (.n 36472400097 7 (.n 35931950049 19 (.n 35754900021 19 (.n 35746800039 7 (.n 35435850039 61 .e .e) .e) (.n 35848950111 19 (.n 35848950037 3 .e .e) .e)) (.n 36432600019 3 (.n 36424500039 1049099 (.n 36326400021 21029120828506306507655664508964705300250642076140567 .e .e) .e) (.n 36432600057 853 .e .e))) (.n 36735450039 9773829812296313717842292040011913573187666052113 (.n 36681000021 13067115529128900572171000920738372543080059717556773 (.n 36635100021 13 (.n 36480750021 157 .e .e) .e) (.n 36692250093 193 (.n 36692250031 3 .e .e) .e)) (.n 37008850043 13 (.n 36989700021 43 (.n 36789450021 19 .e .e) .e) (.n 37298400021 7 .e .e)))) (.n 38401800039 127 (.n 37724100039 2383 (.n 37597750037 13 (.n 37452750021 2689 (.n 37413150039 7 .e .e) .e) (.n 37644450057 109 (.n 37644450019 3 .e .e) .e)) (.n 38332950021 7 (.n 37987400019 115874820910279975902888617709412032847911345231762479 (.n 37785100031 223670293488594944464982172109376667202369712030731 .e .e) .e) (.n 38381600037 7 .e .e))) (.n 39274650031 3 (.n 38841900021 2713 (.n 38712750039 7 (.n 38522650043 7 .e .e) .e) (.n 38950350021 73 .e .e)) (.n 39519150057 7 (.n 39413400021 7 (.n 39390450039 103 .e .e) .e) (.n 39613650021 13 .e .e))))))

def pointTreeabba : Dict := (.n 31792200039 7 pointTreeabbaa pointTreeabbab)

def pointTreeabbbaa : Dict := (.n 42253750031 40741015648901299069105891919795765195591192152599 (.n 40914250037 7 (.n 40539750049 3 (.n 39922350021 73 (.n 39768000021 1052191 (.n 39701400039 13 .e .e) .e) (.n 40379100039 7 (.n 40130400037 3 .e .e) .e)) (.n 40731000057 13 (.n 40690050039 1597 (.n 40539750147 499331736046236940951883460666998479913997 .e .e) .e) (.n 40764200031 61 .e .e))) (.n 41419950021 61 (.n 41160900031 3 (.n 40984200043 3 (.n 40956900021 41669561872241002891809198247111562688279366781111831 .e .e) .e) (.n 41367750039 73 (.n 41311500021 1050153 .e .e) .e)) (.n 41678700039 31 (.n 41620200021 7 (.n 41465850021 8089 .e .e) .e) (.n 41814400049 61 .e .e)))) (.n 43494600073 3 (.n 42654750021 7 (.n 42500400021 109 (.n 42498000043 3 (.n 42356400039 1049095 .e .e) .e) (.n 42650450031 13 (.n 42605700057 37 .e .e) .e)) (.n 43345050039 51878596568957875932973204370884650703269827707397 (.n 42667350039 7 (.n 42663050037 107688713035444385658243781081171988709388098994693 .e .e) .e) (.n 43446900037 3 .e .e))) (.n 44333700039 7 (.n 43817550057 193 (.n 43743300093 7 (.n 43656000039 1050123 .e .e) .e) (.n 44256150079 3 (.n 43977500019 13 .e .e) .e)) (.n 44815650021 7 (.n 44707200021 72677903961605054645941139475957029922930710930265631 (.n 44644650039 97 .e .e) .e) (.n 44846400019 3 .e .e)))))

def pointTreeabbba : Dict := (.n 44959550043 7 pointTreeabbbaa (.n 46667850021 13 (.n 45459150183 19 (.n 45233900067 7 (.n 45189350019 13 (.n 45124350021 13 (.n 44994850067 7 .e .e) .e) (.n 45232850031 7 (.n 45195700037 133525737067793866608235998847963104857310088659981 .e .e) .e)) (.n 45333100061 661 (.n 45322350039 19 (.n 45278700021 2311 .e .e) .e) (.n 45459150061 3 .e .e))) (.n 46311000039 80133643173352438167018605125309640789216741032467 (.n 45633300273 228514949515745474644083657945454215685 (.n 45633300091 3 (.n 45633300039 7 .e .e) .e) (.n 45979550037 409 (.n 45692250057 97 .e .e) .e)) (.n 46513500021 751 (.n 46473350043 14993355367915328340037938011183017676002101824535 (.n 46422200049 151 .e .e) .e) (.n 46621950039 19 .e .e)))) (.n 47610600039 709 (.n 47299650039 7 (.n 46822200021 1049629 (.n 46722400031 1674832092133869408022552810626750399276667777844247 (.n 46713750021 103 .e .e) .e) (.n 47119100031 103 (.n 46904100057 7 .e .e) .e)) (.n 47485500021 19 (.n 47485250199 181008652886656714282111903675206738904593 (.n 47331150021 1049629 .e .e) .e) (.n 47593950021 1052701 .e .e))) (.n 48211350021 1049135 (.n 47728350037 3 (.n 47696850049 3 (.n 47639850021 13 .e .e) .e) (.n 48068600091 5529712494424451014605933124670875261936601629 .e .e)) (.n 48512200037 61 (.n 48288300039 109 (.n 48211950031 3 .e .e) .e) (.n 48599250039 19 .e .e))))))

def pointTreeabbbb : Dict := (.n 53542500039 183075905367272710311600546179978562292961966818321 (.n 51254250039 7 (.n 49990650057 13 (.n 49446150021 97 (.n 49137450021 7 (.n 48934900043 3307 (.n 48778800057 109 .e .e) .e) (.n 49276950039 43 (.n 49183350021 7 .e .e) .e)) (.n 49600500021 79 (.n 49587900039 7 (.n 49464700019 7 .e .e) .e) (.n 49955100021 73 .e .e))) (.n 50265600039 13 (.n 50150600019 37186428896086491898924007765893457049655732773594153 (.n 50098200093 7 (.n 50098200031 3 .e .e) .e) (.n 50261000037 7 (.n 50217900021 7 .e .e) .e)) (.n 51019500019 3 (.n 50576550039 1049093 (.n 50448700043 27123695880301469258353078965375254003730603311629 .e .e) .e) (.n 51044850037 3 .e .e)))) (.n 52687500021 13 (.n 52242900039 223 (.n 51587750031 73 (.n 51565200039 1039 (.n 51522400019 7 .e .e) .e) (.n 51961650021 1050667 (.n 51865350057 7 .e .e) .e)) (.n 52553850039 7 (.n 52533150021 811 (.n 52304650049 13 .e .e) .e) (.n 52680600031 3 .e .e))) (.n 53077200057 440829646064660020519600332480044806988344329757 (.n 52910250129 1049101 (.n 52910250043 3 (.n 52793650037 31 .e .e) .e) (.n 52996200021 442981185946375442425583854701851452920797621792017449 .e .e)) (.n 53459250021 7 (.n 53231550039 37 (.n 53196450021 13 .e .e) .e) (.n 53505150021 7 .e .e))))) (.n 56163750057 7 (.n 54531150039 350473601323775040704257180185398249154166340715015 (.n 54220200039 7 (.n 53759500073 43 (.n 53579300049 7 (.n 53577500037 109 .e .e) .e) (.n 54170150031 7 (.n 54056450139 2755976424451571718218061157079470902086673 .e .e) .e)) (.n 54424050043 3 (.n 54351500079 13 (.n 54266000019 7 .e .e) .e) (.n 54424050129 1049093 .e .e))) (.n 55326300111 211 (.n 54951900057 79 (.n 54794750097 79 (.n 54539700021 7 .e .e) .e) (.n 55311450021 338235549249421189627320040707415090300295605631329829 (.n 55208850039 158222523408620944042378835137665674772503893904919 .e .e) .e)) (.n 56056400031 19 (.n 55659700031 7 (.n 55519800039 1051 .e .e) .e) (.n 56110150037 7 .e .e)))) (.n 57363900021 4969 (.n 56885600043 96324146485562654528650109517827136290832396321287 (.n 56682150061 3 (.n 56508450039 7 (.n 56197500039 1049095 .e .e) .e) (.n 56808200061 19 (.n 56682150183 2640152992666455351760000968137136416752147 .e .e) .e)) (.n 57163650021 13 (.n 57149250093 19 (.n 57149250031 3 .e .e) .e) (.n 57186150039 409 .e .e))) (.n 58038450057 7290525282395821127311081734148802373242825215501 (.n 57826950021 7 (.n 57545950031 1550389733329424104595361168847017989819619847964691 (.n 57497100039 73 .e .e) .e) (.n 57858950037 457 .e .e)) (.n 58399400043 67 (.n 58187100049 3 (.n 58174800039 7 .e .e) .e) (.n 58485750039 1049623 .e .e))))))

def pointTreeabbb : Dict := (.n 48608650031 7 pointTreeabbba pointTreeabbbb)

def pointTreeabb : Dict := (.n 39671350031 7 pointTreeabba pointTreeabbb)

def pointTreeab : Dict := (.n 25521900021 1009 pointTreeaba pointTreeabb)

def pointTreea : Dict := (.n 8852100021 109 pointTreeaa pointTreeab)

def pointTreebaaaaa : Dict := (.n 61617900031 3 (.n 60152100039 202869456486358325360817927571379961436592474686481 (.n 59250300057 67 (.n 59035500031 3 (.n 58642800111 7 (.n 58564400133 13 .e .e) .e) (.n 59163450039 79 (.n 59067300133 3 .e .e) .e)) (.n 60033000067 3 (.n 59474400039 7 (.n 59461750049 31 .e .e) .e) (.n 60142200021 31 .e .e))) (.n 60913950021 1360659444736803828878688394384326010600816669893591589 (.n 60405000021 574872309295722178541786628057480570545268356126871077 (.n 60391600037 19 (.n 60272050067 7 .e .e) .e) (.n 60860950043 37 (.n 60525050217 900303867806019474693818931897973675655685 .e .e) .e)) (.n 61175450037 13 (.n 61140750039 7 (.n 61125000057 7 .e .e) .e) (.n 61451700039 1049095 .e .e)))) (.n 63429000039 7 (.n 62720250021 13 (.n 62336850057 61 (.n 62129400039 31 (.n 62014600031 13 .e .e) .e) (.n 62440350039 103 (.n 62374750043 341150876172379149893080982002082593531523030322719 .e .e) .e)) (.n 62945450073 991 (.n 62924250037 3 (.n 62874600021 229 .e .e) .e) (.n 63107450031 4519 .e .e))) (.n 64211550057 79 (.n 63708100037 245479109502804102638778172875741621361074265130515 (.n 63504150093 13 (.n 63504150031 3 .e .e) .e) (.n 64106700039 19 (.n 64069550049 44886149676155607512172238431849112902057466266117 .e .e) .e)) (.n 64836300043 3 (.n 64597000031 7 (.n 64417650039 3643 .e .e) .e) (.n 64863500211 31 .e .e)))))

def pointTreebaaaa : Dict := (.n 64966900091 37344796900623455050789822142511238372879501841 pointTreebaaaaa (.n 68372250039 1049095 (.n 66483250031 97 (.n 65456900037 7 (.n 65344200049 3 (.n 65189850021 13 (.n 65095350039 7 .e .e) .e) (.n 65423400057 1049101 (.n 65344200147 1050141 .e .e) .e)) (.n 66350100043 3 (.n 66240750037 3 (.n 66084000039 19 .e .e) .e) (.n 66394950039 7 .e .e))) (.n 67551000021 7 (.n 67298100057 22657009925636134751176313177378228194527140643335 (.n 67196400021 13 (.n 67072650039 709 .e .e) .e) (.n 67402200091 3 (.n 67383600039 19 .e .e) .e)) (.n 68031200427 7 (.n 68031200061 7 (.n 67576100031 19 .e .e) .e) (.n 68157250061 31 .e .e)))) (.n 69952000049 7 (.n 68894250021 1050153 (.n 68773400037 97 (.n 68739900021 13 (.n 68509950057 7 .e .e) .e) (.n 68811650559 7 (.n 68811650043 7 .e .e) .e)) (.n 69065650031 337 (.n 69049950039 1049099 (.n 68908100079 4999257486916993844815074430443926341831885319 .e .e) .e) (.n 69360900039 181 .e .e))) (.n 70555200093 1231 (.n 70384650057 13 (.n 70325450043 7 (.n 70038600039 151 .e .e) .e) (.n 70522200037 3 .e .e)) (.n 71226650049 35477004278167556162914335583116209474791369343507 (.n 71027250039 37 (.n 70951900031 7 .e .e) .e) (.n 71338200039 3573975379347718798792509171829316536867252197131283 .e .e))))))

def pointTreebaaaba : Dict := (.n 75310200067 3 (.n 73838700037 3 (.n 73054850037 13 (.n 72326850039 31 (.n 72044750031 13 (.n 72015900039 7 .e .e) .e) (.n 72787000043 7 (.n 72441450031 3 .e .e) .e)) (.n 73315500039 7 (.n 73210350073 3 (.n 73061700021 37 .e .e) .e) (.n 73471200057 7 .e .e))) (.n 74683050057 1049093 (.n 73993200039 109 (.n 73931000031 19 (.n 73879350021 19 .e .e) .e) (.n 74304150039 1192153615991962411348046160629602931074688734726673 (.n 74300800043 43 .e .e) .e)) (.n 75023850031 3 (.n 74981850039 7 (.n 74779750103 859 .e .e) .e) (.n 75071150067 13 .e .e)))) (.n 76959150039 1049095 (.n 76513400031 7 (.n 75970500039 13 (.n 75834450049 3 (.n 75577200021 31 .e .e) .e) (.n 76371350037 7 (.n 76281450039 61 .e .e) .e)) (.n 76762350043 3 (.n 76611750021 6277 (.n 76557750057 439 .e .e) .e) (.n 76910100093 65310418994799869757135475184703242263307224587 .e .e))) (.n 78258750039 13 (.n 77769600057 7 (.n 77270100039 7 (.n 77109100049 433 .e .e) .e) (.n 78120150111 19 (.n 78120150037 3 .e .e) .e)) (.n 78463950021 127 (.n 78276150043 3 (.n 78271900163 571 .e .e) .e) (.n 78904000037 14657026140027952362282447340932963750169833245770771 .e .e)))))

def pointTreebaaab : Dict := (.n 78936450039 7 pointTreebaaaba (.n 82213350039 67 (.n 80224350417 13 (.n 79506300061 3 (.n 79247400039 151 (.n 79003450079 844519247914963659459660810823510366650379012125 (.n 78971450127 7 .e .e) .e) (.n 79492500031 3 (.n 79380250061 7 .e .e) .e)) (.n 79925100039 1049099 (.n 79889200031 7 (.n 79644300057 13 .e .e) .e) (.n 80224350139 3 .e .e))) (.n 81436650037 3 (.n 80913750039 31 (.n 80856150057 13 (.n 80737700043 1831 .e .e) .e) (.n 81396600021 9133 (.n 81224700039 1021 .e .e) .e)) (.n 81902400039 7 (.n 81716900049 343145641912769108238311955827266836994481868506123 (.n 81436650111 43 .e .e) .e) (.n 82106050097 7 .e .e)))) (.n 84190650039 7 (.n 83202000039 1483 (.n 82730850057 7 (.n 82396300073 313 (.n 82251500043 31 .e .e) .e) (.n 83185450037 7 (.n 82991550049 3 .e .e) .e)) (.n 83961150031 3 (.n 83942700057 919 (.n 83311850091 379 .e .e) .e) (.n 83961150093 227906898815098836743909545090225720553369504785 .e .e))) (.n 85718100037 3 (.n 84946650021 37 (.n 84868350039 19 (.n 84357850031 19 .e .e) .e) (.n 85450700031 7 .e .e)) (.n 85857000039 7 (.n 85817400057 78503483512388915263099656971230493592809788934673 (.n 85747150091 37 .e .e) .e) (.n 86167950039 19 .e .e))))))

def pointTreebaaa : Dict := (.n 71596500057 37 pointTreebaaaa pointTreebaaab)

def pointTreebaabaa : Dict := (.n 90202200043 3 (.n 88688400129 13 (.n 87336950031 103 (.n 87029250057 73 (.n 86845650039 73 (.n 86501950037 229 .e .e) .e) (.n 87261900021 13 (.n 87156600039 7 .e .e) .e)) (.n 88250750037 1297 (.n 88145250039 829 (.n 87599350049 601 .e .e) .e) (.n 88688400043 3 .e .e))) (.n 89129150103 7 (.n 88874000049 787 (.n 88826500031 1597 (.n 88822950039 7 .e .e) .e) (.n 89034600037 3 (.n 88903950057 1459 .e .e) .e)) (.n 90109300067 13 (.n 89919350031 127 (.n 89811600039 37 .e .e) .e) (.n 90115800057 7 .e .e)))) (.n 91788900039 43 (.n 90783400037 163 (.n 90348350067 35626403629753002913379178394426913692087600546833 (.n 90316050093 7 (.n 90202200129 9745251879512750716068851884138430495099979795 .e .e) .e) (.n 90729300061 3 (.n 90401350241 409 .e .e) .e)) (.n 91120650021 1054267 (.n 91111200039 7 (.n 90855350061 7 .e .e) .e) (.n 91567250037 7 .e .e))) (.n 92898450031 3 (.n 92247000021 19 (.n 92099850039 5281 (.n 91990500057 1049613 .e .e) .e) (.n 92663750043 73 (.n 92661200073 13 .e .e) .e)) (.n 93481800049 3 (.n 93202350057 2437 (.n 93088500039 37 .e .e) .e) (.n 93481800147 601 .e .e)))))

def pointTreebaaba : Dict := (.n 93560050079 823 pointTreebaabaa (.n 98381350037 20827547947825370886743561576697042907824155464565771 (.n 96288900057 2593 (.n 94784700031 3 (.n 94099900037 7 (.n 94077150039 7 (.n 93766200039 223 .e .e) .e) (.n 94756450049 7 (.n 94754850039 97 .e .e) .e)) (.n 95743500039 7 (.n 95122850109 1093 (.n 95077050057 7 .e .e) .e) (.n 95848700037 49142545225258888341676759238220191602547124591133195 .e .e))) (.n 97367100031 3 (.n 96823400169 13 (.n 96732150039 2341 (.n 96639100043 7 .e .e) .e) (.n 97134750133 3 (.n 97043100039 79 .e .e) .e)) (.n 98152900043 7 (.n 98031750039 7 (.n 97367100093 7 .e .e) .e) (.n 98163600057 19 .e .e)))) (.n 100614450043 3 (.n 99364250049 13 (.n 99131350109 193 (.n 99020400039 18460648162488859144512804488182506110818746695160851 (.n 98709450039 1291 .e .e) .e) (.n 99253350031 3 (.n 99165200037 8317 .e .e) .e)) (.n 100346200031 545463039105653676607881255361469496317784927038081579 (.n 99698100039 7 (.n 99375450057 7 .e .e) .e) (.n 100428400097 19 .e .e))) (.n 100914000111 7 (.n 100742900031 7 (.n 100686750039 1069 (.n 100638900049 3 .e .e) .e) (.n 100914000037 3 .e .e)) (.n 101675400039 13 (.n 101250150057 37 (.n 100997700039 7 .e .e) .e) (.n 101847150073 3 .e .e))))))

def pointTreebaabba : Dict := (.n 105386500067 13 (.n 103722000093 1052701 (.n 103446650037 7 (.n 102204400061 283134447691211984299370618906220665058127371568139 (.n 102128250043 3 (.n 102078350061 97 .e .e) .e) (.n 102645450091 3 (.n 102462000057 1050123 .e .e) .e)) (.n 103655400237 1049095 (.n 103655400079 3 (.n 103652700039 19 .e .e) .e) (.n 103722000031 3 .e .e))) (.n 104814850031 1177140769534082407198686254001403995092051592773894675 (.n 104230500037 3 (.n 104168050271 3074880027930642818088308391044732337521157 (.n 103963650039 13 .e .e) .e) (.n 104336700057 7 (.n 104230500111 31 .e .e) .e)) (.n 105246700049 37 (.n 105147450067 3 (.n 105080750091 7 .e .e) .e) (.n 105320850021 7 .e .e)))) (.n 107918250039 7 (.n 106618650039 7 (.n 105940950039 3637 (.n 105630000039 9988551064500294821915545118630222084256591997568523 (.n 105548550057 1327 .e .e) .e) (.n 106521350049 19 (.n 106103600043 14702251304957560134303737110842582047077205855179795 .e .e) .e)) (.n 107018700021 11317 (.n 106929600039 3457 (.n 106763150037 61 .e .e) .e) (.n 107423250057 3109 .e .e))) (.n 108906900039 2473 (.n 108565150043 19 (.n 108511950037 3 (.n 108190650031 3 .e .e) .e) (.n 108635100057 544137245373703036785760581782083965157405341254155 (.n 108595950039 77222961003143890281996246588302301563584541334176779 .e .e) .e)) (.n 110509800057 13 (.n 110078950043 79 (.n 109584600039 7 .e .e) .e) (.n 110573250039 43 .e .e)))))

def pointTreebaabb : Dict := (.n 110773050093 13 pointTreebaabba (.n 116348500181 13 (.n 113553450061 3 (.n 112112050073 13 (.n 111721650057 7 (.n 111129150049 3 (.n 110884200039 823 .e .e) .e) (.n 111872850039 7 (.n 111828450037 3 .e .e) .e)) (.n 113427400061 13 (.n 112861500039 1049111 (.n 112403800049 37 .e .e) .e) (.n 113539200039 7 .e .e))) (.n 114527850039 13 (.n 113752150031 19 (.n 113596350057 43 (.n 113577250037 67 .e .e) .e) (.n 114361100037 19 (.n 113850150039 6691 .e .e) .e)) (.n 115827450039 4999 (.n 115516500039 2371 (.n 114808200057 1049611 .e .e) .e) (.n 116109900037 3 .e .e)))) (.n 118212000079 3 (.n 117127950093 151 (.n 116682900057 7 (.n 116515850043 97 (.n 116505150039 7 .e .e) .e) (.n 117011600049 19 (.n 116893750037 67 .e .e) .e)) (.n 117894750057 277 (.n 117804750039 62044620365731736963753471178183812086418672605989905 (.n 117714750021 97 .e .e) .e) (.n 118029650043 13 .e .e))) (.n 119471100039 1049611 (.n 118286250147 10143502982635689184115042557479721402432226317 (.n 118286250049 3 (.n 118212000237 286155712519186712588461777852862843848723 .e .e) .e) (.n 118793400039 7 .e .e)) (.n 120424650067 3 (.n 120185600067 218327434290165120211785304765898362139476382715405 (.n 119769450057 13 .e .e) .e) (.n 120424650201 13 .e .e))))))

def pointTreebaab : Dict := (.n 101986350039 43 pointTreebaaba pointTreebaabb)

def pointTreebaa : Dict := (.n 86226850043 13 pointTreebaaa pointTreebaab)

def pointTreebabaaa : Dict := (.n 124776450061 3 (.n 123086150031 7 (.n 121448400039 5023 (.n 120981300057 7 (.n 120770700039 43 (.n 120491200043 13 .e .e) .e) (.n 121298000073 7 (.n 120990400091 619 .e .e) .e)) (.n 122748000039 727 (.n 122005000043 7 (.n 121759350039 7 .e .e) .e) (.n 122856000057 2908613434723833280465014198304775082868767848924683 .e .e))) (.n 124168700049 307 (.n 123425700273 31 (.n 123425700091 3 (.n 123425700039 7 .e .e) .e) (.n 124067850057 2505454438925063462867126583597475129878155464016913 (.n 123707850111 558892070035336736093779525639115558124795724299 .e .e) .e)) (.n 124414350039 193 (.n 124179000093 19 (.n 124179000031 3 .e .e) .e) (.n 124466550129 7 .e .e)))) (.n 127154400057 37 (.n 125980350129 7 (.n 125866700127 13 (.n 125713950039 7 (.n 124902500061 13 .e .e) .e) (.n 125980350043 3 (.n 125942550057 7 .e .e) .e)) (.n 127024350111 7 (.n 126702600039 223 (.n 126391650039 37 .e .e) .e) (.n 127061700003 39786254810950504132908165307852429480166931 .e .e))) (.n 128679900039 7 (.n 128307350079 331 (.n 127739700097 3 (.n 127691250039 145078569356375994968149335443617883634532389782029841 .e .e) .e) (.n 128441900043 7 (.n 128368950039 1049623 .e .e) .e)) (.n 129357600039 357885210096423517013524701864271554118890329309970961 (.n 129029100057 1049099 (.n 128776500049 3 .e .e) .e) (.n 129416100103 3 .e .e)))))

def pointTreebabaa : Dict := (.n 129416100309 13 pointTreebabaaa (.n 135289500039 2851 (.n 132023450031 7 (.n 130533900093 19 (.n 130137200031 13 (.n 130051150049 13 (.n 129955700043 6451 .e .e) .e) (.n 130346250039 7 (.n 130240950057 13 .e .e) .e)) (.n 131562900073 3 (.n 131334900039 460106381783247281730496387541670307498478835297421841 (.n 130788600021 349 .e .e) .e) (.n 131645850039 6709 .e .e))) (.n 133458450021 7 (.n 132634500039 7 (.n 132417250043 31 (.n 132115650057 691 .e .e) .e) (.n 133327500057 7 (.n 133312200039 661 .e .e) .e)) (.n 135202200057 1049611 (.n 134658950049 79 (.n 133838450037 605383060937735744568062617916358010663862310985008657 .e .e) .e) (.n 135223750067 808317509644367569643534718114209150559880351842827 .e .e)))) (.n 137584950093 7 (.n 136278150039 1063 (.n 135933600049 3 (.n 135600450039 7 (.n 135462800067 767179191355710775820806032465596789004723736019461 .e .e) .e) (.n 136251550061 547 (.n 136125500061 379 .e .e) .e)) (.n 136414050057 19 (.n 136392600043 3 (.n 136371100037 7 .e .e) .e) (.n 136589100039 61 .e .e))) (.n 138903750037 3 (.n 138288750057 7 (.n 138265300163 7 (.n 138128800133 109 .e .e) .e) (.n 138566400039 1052207 .e .e)) (.n 139500600057 2287 (.n 139471200031 3 (.n 139074500031 7 .e .e) .e) (.n 139536200313 7 .e .e))))))

def pointTreebababa : Dict := (.n 145486950039 61 (.n 142587150057 7 (.n 141375300057 4136236686292274176717658020650684918110644490994181 (.n 140541400049 67 (.n 140324000091 37 (.n 140232750039 13 .e .e) .e) (.n 140748850073 13 (.n 140543700039 19 .e .e) .e)) (.n 142053600031 3 (.n 141881750043 155073962459853302623085839442779845068298694428459543 (.n 141436400037 127 .e .e) .e) (.n 142521000039 7 .e .e))) (.n 143939850093 7 (.n 143198700039 277 (.n 142863950079 7 (.n 142759300091 139 .e .e) .e) (.n 143765500103 13 (.n 143509650039 349 .e .e) .e)) (.n 144516900169 3 (.n 144461850057 229 (.n 144187350039 7 .e .e) .e) (.n 144752900037 7 .e .e)))) (.n 147548400057 7 (.n 146423850147 1049611 (.n 146062050097 3 (.n 145857100043 7207 (.n 145673700057 761139882574130352570097023131329189484991322259981 .e .e) .e) (.n 146423850049 3 (.n 146062050291 1049093 .e .e) .e)) (.n 147464250039 6247 (.n 146501700111 1049095 (.n 146475600039 7 .e .e) .e) (.n 147474550061 7 .e .e))) (.n 148760250057 151 (.n 147698500049 19 (.n 147600600183 37 (.n 147600600061 3 .e .e) .e) (.n 148318650043 3 (.n 148141950039 7 .e .e) .e)) (.n 149832450043 3 (.n 149818200111 571 (.n 149818200037 3 .e .e) .e) (.n 150119250039 79 .e .e)))))

def pointTreebabab : Dict := (.n 150261900067 3 pointTreebababa (.n 156808050057 19 (.n 152877150031 3 (.n 151013750073 7 (.n 150500950067 7 (.n 150430200039 211 (.n 150261900201 7 .e .e) .e) (.n 150990900093 13 (.n 150634950057 13 .e .e) .e)) (.n 152294000043 7 (.n 151846800057 43 (.n 151107900039 7 .e .e) .e) (.n 152746650151 3 .e .e))) (.n 154366700031 7 (.n 153580950049 3 (.n 153396150039 7 (.n 152959300079 31 .e .e) .e) (.n 154073850039 31 (.n 153721500057 1049095 .e .e) .e)) (.n 156269350043 7 (.n 155062500039 7 (.n 154933350057 7 .e .e) .e) (.n 156362100039 7 .e .e)))) (.n 159017100039 73 (.n 158188750049 54188370734092947455608806408092396485528824380654097 (.n 157783150043 35120327269688970604740301200246718050598963983418909 (.n 157350750039 1051165 (.n 157345800093 21829757841532212789273731892515658163843279618565 .e .e) .e) (.n 158028450039 7 (.n 158019900057 1051671 .e .e) .e)) (.n 158823600183 7 (.n 158823600061 3 (.n 158668950091 3 .e .e) .e) (.n 158949650061 7 .e .e))) (.n 160199700073 3 (.n 159874300109 7 (.n 159463400049 98490786523588553262526213211296902145638443814487569 (.n 159164950037 2985586347245797571728069409035835162303712513086460957 .e .e) .e) (.n 159894600057 7 .e .e)) (.n 160244700129 2137 (.n 160244700043 3 (.n 160199700219 13 .e .e) .e) (.n 160316700039 7 .e .e))))))

def pointTreebaba : Dict := (.n 139687600037 808355295188492837468083991614099304776518905164989975 pointTreebabaa pointTreebabab)

def pointTreebabbaa : Dict := (.n 165937650039 13 (.n 162981150057 379 (.n 161758500043 3 (.n 161106450057 13 (.n 161104250091 21530319068690838654758334494157902787423314379281 (.n 160994400039 127 .e .e) .e) (.n 161697600037 3 (.n 161305350039 19 .e .e) .e)) (.n 162481450037 7 (.n 162294000039 79 (.n 161758500129 19 .e .e) .e) (.n 162485200157 43 .e .e))) (.n 164949000039 7 (.n 164071200049 3 (.n 163960350039 127 (.n 163882800109 3 .e .e) .e) (.n 164396850093 1609 (.n 164193000057 7 .e .e) .e)) (.n 165475550307 31 (.n 165345850049 3181 (.n 165300050067 7 .e .e) .e) (.n 165539100067 3 .e .e)))) (.n 169154250057 7 (.n 167515900079 7 (.n 167237250039 7 (.n 166762900037 757 (.n 166067700057 1052183 .e .e) .e) (.n 167375950031 47287229636389758507305585650633893499325041929484766249 (.n 167279550057 1049093 .e .e) .e)) (.n 168225900039 13 (.n 167914950039 367 (.n 167546750037 613571281062041593133898084484765461883204448482757649 .e .e) .e) (.n 168903600039 7 .e .e))) (.n 170172650061 13 (.n 169892250039 199 (.n 169709200043 13 (.n 169295550111 13 .e .e) .e) (.n 170079400037 7080562594056103133233314640464484773360225530538099217 (.n 169953650049 35381731380869959539432260781877510541646288223211549 .e .e) .e)) (.n 170464600073 7 (.n 170366100057 13 (.n 170298700061 7 .e .e) .e) (.n 170751750093 43 .e .e)))))

def pointTreebabba : Dict := (.n 171191850039 8269 pointTreebabbaa (.n 177110750049 7 (.n 173730850031 7 (.n 172612050111 1049093 (.n 171844600031 1291 (.n 171828200037 7 (.n 171228300147 631 .e .e) .e) (.n 172240800057 1049093 (.n 172170750043 3 .e .e) .e)) (.n 173373350097 63271196776185578030632016504434311587476726614545 (.n 173169150039 3566445564085842814002591395676102340222228935890174481 (.n 172858200039 31 .e .e) .e) (.n 173452650057 3037 .e .e))) (.n 176135100039 577926544928703873215329447922635916066134481539700253 (.n 175327350057 31 (.n 175146450039 73 (.n 174835500039 2364470139243167112614655833137904365258460411386661905 .e .e) .e) (.n 175836100049 13 (.n 175824150039 7 .e .e) .e)) (.n 176539200057 7 (.n 176196250133 7 (.n 176146100043 37 .e .e) .e) (.n 176699150133 1245443663182975876366290785411904726670980154379 .e .e)))) (.n 180089700039 19 (.n 178413900057 13331409838199097151768697874161346473046878381149709 (.n 177802800093 31 (.n 177659900043 7 (.n 177611250079 3 .e .e) .e) (.n 178112400039 19 (.n 178002550091 19 .e .e) .e)) (.n 179650550073 1591920122409150593306930492305577234477906748244485 (.n 179625750057 79 (.n 178790100039 7 .e .e) .e) (.n 179778750039 67 .e .e))) (.n 181390600127 7 (.n 180437850091 3 (.n 180338200067 37 (.n 180138400181 37 .e .e) .e) (.n 180577250067 43 .e .e)) (.n 181635250043 7 (.n 181521700061 109 (.n 181500450057 7 .e .e) .e) (.n 181647750061 3 .e .e))))))

def pointTreebabbb : Dict := (.n 194758100049 307 (.n 189915450073 3 (.n 185710650039 7 (.n 184052450103 37 (.n 182993200049 109 (.n 182744700039 7 (.n 182712300057 3021732807313343731908691557042099535583673505546757 .e .e) .e) (.n 183733350039 691 (.n 183055650039 31 .e .e) .e)) (.n 184587000057 43 (.n 184491450037 3 (.n 184157700093 7 .e .e) .e) (.n 185610600043 3 .e .e))) (.n 188875650049 3 (.n 187601000049 19 (.n 187010250039 43 (.n 185798850057 7 .e .e) .e) (.n 188337400139 7 (.n 187807950037 3 .e .e) .e)) (.n 189585950043 13 (.n 189556750037 7 (.n 188885400057 61 .e .e) .e) (.n 189665250039 7 .e .e)))) (.n 192089400037 3 (.n 191208750093 7 (.n 190653900039 97 (.n 189976200039 3433 (.n 189915450219 8128147108061993918491616884031959910287676435 .e .e) .e) (.n 190964850039 7 (.n 190760100057 7 .e .e) .e)) (.n 191971950057 4603 (.n 191695700097 166298012038336004509563782422873863985620787663901 (.n 191548300151 7 .e .e) .e) (.n 192047500043 13 .e .e))) (.n 192996800061 607 (.n 192870750061 3 (.n 192167850079 3 (.n 192089400111 7 .e .e) .e) (.n 192873250037 13 .e .e)) (.n 193846650057 1054239 (.n 193619850039 1053725 (.n 193483450049 7 .e .e) .e) (.n 194187850031 283 .e .e))))) (.n 200471200037 7 (.n 197563650093 13 (.n 196022850129 97 (.n 195376350067 3 (.n 195058500057 19 (.n 194919450039 7 .e .e) .e) (.n 195615400067 31 (.n 195405900111 18034637418744262764371744679540293422336867566099 .e .e) .e)) (.n 196933200057 577 (.n 196896750039 19 (.n 196347500091 43 .e .e) .e) (.n 197536650129 73 .e .e))) (.n 199101400073 2029 (.n 198401850103 3 (.n 197885400039 7 (.n 197574450039 19 .e .e) .e) (.n 198782800091 13 (.n 198563100039 229 .e .e) .e)) (.n 199998200043 10903 (.n 199365900147 193 (.n 199365900049 3 .e .e) .e) (.n 200019750057 13 .e .e)))) (.n 204219800061 73 (.n 202263200079 7 (.n 201231600057 13 (.n 200851350039 1049629 (.n 200540400039 283 .e .e) .e) (.n 202124200349 7 (.n 201512000043 227972330026232018632154653812803534934795959293445187 .e .e) .e)) (.n 203125150031 79 (.n 203003850037 3 (.n 202517700039 1051177 .e .e) .e) (.n 203521850031 37 .e .e))) (.n 205087800223 3 (.n 204495000039 13 (.n 204345850061 127 (.n 204318150057 1050123 .e .e) .e) (.n 204614700093 325543899654265111703299443636317044211759311225869 .e .e)) (.n 205794600039 43 (.n 205483650039 1049111 (.n 205248350049 13 .e .e) .e) (.n 206032900247 157 .e .e))))))

def pointTreebabb : Dict := (.n 182067000039 271 pointTreebabba pointTreebabbb)

def pointTreebab : Dict := (.n 160324900031 13 pointTreebaba pointTreebabb)

def pointTreeba : Dict := (.n 120459750039 7 pointTreebaa pointTreebab)

def pointTreebbaaaa : Dict := (.n 214692450039 67 (.n 210653550067 3 (.n 209366300073 151 (.n 207460950039 1052191 (.n 207404700057 7 (.n 206523000049 3 .e .e) .e) (.n 209279400057 181 (.n 207771900039 199 .e .e) .e)) (.n 210414500067 2847216569187220662356139883883404621224384814383623 (.n 209462700043 3 (.n 209438250039 19976354845659694463027467148797392997209368229185586205 .e .e) .e) (.n 210491250057 13 .e .e))) (.n 212365950057 7 (.n 211924250043 7 (.n 210969600093 97 (.n 210737850039 7369 .e .e) .e) (.n 212350600037 25314924891601079497051152930600698528040248993054461463 (.n 212062450217 22401381567935747463306855066752542358852341261 .e .e) .e)) (.n 212715150039 127 (.n 212405450049 271 (.n 212404200039 20045206180874036115703506342932489197944727211138360869 .e .e) .e) (.n 214505300139 37 .e .e)))) (.n 216669750039 499 (.n 215681100091 3 (.n 215452500057 19 (.n 214883250111 45522786984833205505656140409091504105115853523985 (.n 214766600133 8416256182437291160191170938165794255736446918181 .e .e) .e) (.n 215681100039 7 (.n 215568850061 571 .e .e) .e)) (.n 215899600043 19 (.n 215694900061 3 (.n 215681100273 19 .e .e) .e) (.n 216664350057 1049611 .e .e))) (.n 218199750111 7 (.n 217413400043 1609 (.n 217013250049 3 (.n 216819800079 43 .e .e) .e) (.n 218116400091 1069 (.n 218020650093 877 .e .e) .e)) (.n 218552250073 3 (.n 218287900343 19 (.n 218287900049 7 .e .e) .e) (.n 219007000097 103 .e .e)))))

def pointTreebbaaa : Dict := (.n 219324750039 43 pointTreebbaaaa (.n 225924000057 31 (.n 224170350049 3 (.n 222481200037 3 (.n 219874950043 3 (.n 219750900057 7 (.n 219635700039 13 .e .e) .e) (.n 221625600057 4507 (.n 220313400039 7 .e .e) .e)) (.n 222895700049 43 (.n 222837450057 1049613 (.n 222601650039 7 .e .e) .e) (.n 223279350039 157 .e .e))) (.n 224625750327 7 (.n 224375550093 4027 (.n 224268000039 7 (.n 224170350147 2058320698902648580007730709804857294902982609937 .e .e) .e) (.n 224625750109 3 (.n 224503950157 3 .e .e) .e)) (.n 225452650067 97 (.n 225364100043 9737845870984188976170176396873954780074921238795658281 (.n 224712150057 7 .e .e) .e) (.n 225691700067 103 .e .e)))) (.n 228447500031 13 (.n 227546500037 7 (.n 226917900061 3 (.n 226915150079 2131 (.n 226556250039 867463327963946936559010924088949490696113418042081815 .e .e) .e) (.n 227233950039 7 (.n 227043950061 9318280079213429316466948280465500586377263961867275 .e .e) .e)) (.n 228285850127 277 (.n 227825650043 67 (.n 227798700057 12787536628219344743922857264383293215316458786005557 .e .e) .e) (.n 228330350037 19 .e .e))) (.n 230333750031 300576860840910428390369451987615998306403850725881024555 (.n 228817150073 14656775843285352734369953555708649212425052668559879 (.n 228778150049 19 (.n 228634250109 7 .e .e) .e) (.n 229522200039 7 .e .e)) (.n 231801000129 9626070855226631710547062510070334855626229547531 (.n 231426600093 7 (.n 230885250057 13 .e .e) .e) (.n 232097100057 10453 .e .e))))))

def pointTreebbaaba : Dict := (.n 238688800103 283 (.n 237120450039 3307 (.n 235183650057 1049095 (.n 233395650037 3 (.n 233314800129 7 (.n 233165850039 19 .e .e) .e) (.n 234660600049 3 (.n 234026050091 1832973914386668780802494732689742114350732029460997 .e .e) .e)) (.n 236461350091 3 (.n 236442750039 7 (.n 235935250049 3060131782412734514571437434480893635263070257206002699 .e .e) .e) (.n 237058350057 163 .e .e))) (.n 237781500093 7 (.n 237431400039 859 (.n 237329350097 7 (.n 237290150043 7 .e .e) .e) (.n 237781500031 3 (.n 237677100111 13 .e .e) .e)) (.n 238270200057 223 (.n 238266950061 7 (.n 238003100073 7 .e .e) .e) (.n 238393000061 7 .e .e)))) (.n 243231450057 2383 (.n 240729850067 84987172956482764341872155893482143326299810235941907 (.n 240209750037 1153 (.n 240144900057 13 (.n 240086400039 1049119 .e .e) .e) (.n 240490800067 3 (.n 240363900031 3 .e .e) .e)) (.n 241471750079 5323 (.n 241356750057 7 (.n 240993600111 397 .e .e) .e) (.n 241817700049 3 .e .e))) (.n 246318000057 7 (.n 244351950039 31 (.n 244041000039 397 (.n 243739700031 19 .e .e) .e) (.n 245240850043 3 (.n 244832550093 229 .e .e) .e)) (.n 247529850057 97 (.n 247317900039 73 (.n 246425500049 43 .e .e) .e) (.n 247700150049 4534902878466060299848734292977461510033034505785447443 .e .e)))))

def pointTreebbaab : Dict := (.n 247702400043 223 pointTreebbaaba (.n 255653100043 3 (.n 252307950147 13 (.n 250616400057 7 (.n 249301200031 3 (.n 248268000073 3 (.n 247807700037 307 .e .e) .e) (.n 249742050183 7 (.n 249616000061 8563 .e .e) .e)) (.n 251567100079 3 (.n 251272500039 1050153 (.n 251187450093 130355682898501847873238160643210131511764916111889 .e .e) .e) (.n 252307950049 3 .e .e))) (.n 253702950057 19 (.n 253038200103 1117 (.n 252491100057 31 (.n 252357150277 3 .e .e) .e) (.n 253582600049 13 (.n 253359650091 367129674002978496887791145855237099330005257421841 .e .e) .e)) (.n 255528950067 7 (.n 255405650037 157 (.n 254916150039 7 .e .e) .e) (.n 255577650057 7 .e .e)))) (.n 259859400039 8731 (.n 256789500057 163 (.n 255768000201 7 (.n 255768000067 3 (.n 255760650133 3 .e .e) .e) (.n 256215750039 31 (.n 255794950091 307 .e .e) .e)) (.n 258238500093 1049095 (.n 258190400049 4984393838345875500997293650623612861613683567613444625 (.n 257453950073 7 .e .e) .e) (.n 258664200057 1050123 .e .e))) (.n 261142250043 7 (.n 260965050183 13 (.n 260470950111 7 (.n 260170350039 7 .e .e) .e) (.n 261091100061 19 .e .e)) (.n 263787450111 1050123 (.n 262962600057 7 (.n 262825350039 541 .e .e) .e) (.n 264072850049 109 .e .e))))))

def pointTreebbaa : Dict := (.n 232488150039 7 pointTreebbaaa pointTreebbaab)

def pointTreebbabaa : Dict := (.n 270806150067 7 (.n 267579150129 7 (.n 265686250031 13 (.n 265113600039 12393224213489102103506239527701478135851909193469789725 (.n 264640650291 19 (.n 264640650097 3 .e .e) .e) (.n 265347500049 157 (.n 265117600043 7 .e .e) .e)) (.n 266123700079 3 (.n 266102250039 61 (.n 266049150057 67 .e .e) .e) (.n 267090900039 7 .e .e))) (.n 269092950129 19 (.n 268995750337 3 (.n 267923850057 7 (.n 267718850073 127 .e .e) .e) (.n 269092950043 3 (.n 268995751011 37 .e .e) .e)) (.n 270056850039 1049643 (.n 269745900039 631 (.n 269135700057 1052173 .e .e) .e) (.n 270567100067 7 .e .e)))) (.n 274139900091 2520126866989623051138281393941393214616425583870987 (.n 272222250057 7 (.n 271554500043 46277783367220975722398000772667531608981713780040270867 (.n 271045500039 7 (.n 271010400057 13 .e .e) .e) (.n 271704600091 3 (.n 271644450093 4142905228560432900795568807642425706728733788341285 .e .e) .e)) (.n 272711850039 7 (.n 272440150061 13 (.n 272314100061 37 .e .e) .e) (.n 274096950057 19 .e .e))) (.n 277112400147 8148184943115120618205678990818636306930484118575 (.n 276450700037 19 (.n 276219050079 17524905816065700057470830184602016786179728426140165 (.n 274689150039 11311 .e .e) .e) (.n 277112400049 3 (.n 276904800073 3 .e .e) .e)) (.n 278443750229 79 (.n 277999350093 7 (.n 277183500057 7 .e .e) .e) (.n 279943350039 186837768223565451818751360169806824765155049558873999403 .e .e)))))

def pointTreebbaba : Dict := (.n 280732150037 7 pointTreebbabaa (.n 287655000057 103 (.n 283897950039 13 (.n 283264800111 31 (.n 281609700039 13 (.n 281516000037 79 (.n 281481900057 13 .e .e) .e) (.n 282994850049 13 (.n 282963000097 3 .e .e) .e)) (.n 283809750127 3 (.n 283789200061 3 (.n 283663150061 31 .e .e) .e) (.n 283809750381 19 .e .e))) (.n 286443150057 1050655 (.n 285605250067 3 (.n 285050400093 7 (.n 284568450057 7 .e .e) .e) (.n 285844300067 19 (.n 285605250201 13 .e .e) .e)) (.n 287169700073 7 (.n 286936650031 3 (.n 286581300111 7 .e .e) .e) (.n 287602650049 3 .e .e)))) (.n 293325150103 3 (.n 290775650079 50759528407642391089013647416924586414597799794968081 (.n 289377200109 13 (.n 288969700043 7 (.n 288530250039 181 .e .e) .e) (.n 289529700057 7 (.n 289518900039 7 .e .e) .e)) (.n 291431250043 3 (.n 291405300093 67 (.n 291038200091 7 .e .e) .e) (.n 292616250057 4957 .e .e))) (.n 293828100057 7 (.n 293473500273 79 (.n 293473500091 3 (.n 293385700109 7 .e .e) .e) (.n 293485100049 139 .e .e)) (.n 294331000133 73 (.n 293828100399 6100397391844782111200399592338300032781847 (.n 293828100133 3 .e .e) .e) (.n 294759750049 3 .e .e))))))

def pointTreebbabb : Dict := (.n 315433950057 7 (.n 305250000049 3 (.n 299716350039 1053725 (.n 298456350093 577 (.n 296355650073 2332000442410033356430094237701274493281984637043755 (.n 295138250061 157 (.n 295012200061 3 .e .e) .e) (.n 296920400043 42912436480031043781319275127645386859369699818615609375 (.n 296914650057 1053213 .e .e) .e)) (.n 298853050217 43 (.n 298789350057 7 (.n 298727700039 7 .e .e) .e) (.n 299381950043 82112805243565363959706043961538361454713870832011585061 .e .e))) (.n 303087750057 31 (.n 300882450067 3 (.n 300871000079 36912761361109622051964112605263966788570374663832587 (.n 300643400067 19 .e .e) .e) (.n 301875900057 1069635 (.n 301693650039 7 .e .e) .e)) (.n 304811250093 1049095 (.n 303360000039 7 (.n 303357300129 1049093 .e .e) .e) (.n 304871100129 67 .e .e)))) (.n 310274300097 13 (.n 307674550103 181 (.n 306361250061 7 (.n 306058650111 823 (.n 305250000147 31 .e .e) .e) (.n 307314600039 7 (.n 306620550073 3 .e .e) .e)) (.n 309375150111 43 (.n 309260850057 241 (.n 308049000057 79 .e .e) .e) (.n 309383150091 7540828566956712416387901572550509684483754555868177 .e .e))) (.n 312407100049 3 (.n 311862300093 19 (.n 311818450091 2137 (.n 311269200039 853 .e .e) .e) (.n 312347400057 19 .e .e)) (.n 315283350043 3 (.n 314222100057 61 (.n 313557450039 7069 .e .e) .e) (.n 315427600079 7 .e .e))))) (.n 324693600057 907 (.n 320395200057 7 (.n 317308650057 43 (.n 316523400039 331 (.n 315920600067 13 (.n 315806500073 172017070541090945095525481386999817833204992204866055 .e .e) .e) (.n 317201100039 7 (.n 317014900049 7 .e .e) .e)) (.n 318217200093 349 (.n 318189750039 577 (.n 317836350061 3 .e .e) .e) (.n 318520500057 193 .e .e))) (.n 322144350039 163 (.n 321466650039 337 (.n 321155700039 7 (.n 320478000039 544358937327335299597542196445158212924851093594424479269 .e .e) .e) (.n 322005551603 23859288978228025783826776154711793189 (.n 322005550229 7 .e .e) .e)) (.n 323481750057 1297 (.n 322897350049 3 (.n 322618350139 3 .e .e) .e) (.n 324172000049 37 .e .e)))) (.n 328852500111 139 (.n 327087600039 19 (.n 325522950079 3 (.n 325268250093 7 (.n 324894200151 27574398954921331046880617530676867681562679840279 .e .e) .e) (.n 326071400073 37 (.n 325522950237 19 .e .e) .e)) (.n 328596650097 37 (.n 328387200039 19 (.n 327780150057 7 .e .e) .e) (.n 328716750091 3 .e .e))) (.n 330054450147 13 (.n 329654850057 37 (.n 329185400061 7 (.n 329059350061 3 .e .e) .e) (.n 330054450049 3 .e .e)) (.n 330866700057 13 (.n 330719700067 3 (.n 330705000127 3 .e .e) .e) (.n 330958750067 73 .e .e))))))

def pointTreebbab : Dict := (.n 294809250163 3 pointTreebbaba pointTreebbabb)

def pointTreebba : Dict := (.n 264593400093 3027847808115967711135079806174521237674473180627493 pointTreebbaa pointTreebbab)

def pointTreebbbaaa : Dict := (.n 340408400061 181 (.n 335307750039 13 (.n 333953250057 727 (.n 332169000111 4759 (.n 331623150093 7 (.n 331184750043 271 .e .e) .e) (.n 332741400057 7 (.n 332398450133 157 .e .e) .e)) (.n 335257350073 3 (.n 334662250049 241 (.n 334134200193 1361575990234531101264497509685285643957749679639 .e .e) .e) (.n 335257350219 241 .e .e))) (.n 338951400039 97 (.n 338163850169 43 (.n 337962750039 7 (.n 335827950057 4729 .e .e) .e) (.n 338914500057 859 (.n 338674200093 18850446164264963413035581050461900366518756726801939 .e .e) .e)) (.n 340079550237 7 (.n 340079550079 3 (.n 339135450129 140131380769642241985221226654612699716059860042765 .e .e) .e) (.n 340126350057 1723 .e .e)))) (.n 347061700091 19 (.n 345522250073 13 (.n 343894650039 271 (.n 340649250129 240050053462695926924619350023883006122466273659921 (.n 340534450061 368418290159755405084387079163651045016050136443520523 .e .e) .e) (.n 345087600057 97 (.n 345029100093 157 .e .e) .e)) (.n 346299450057 43 (.n 345996900067 3 (.n 345757850067 1129 .e .e) .e) (.n 346544550199 3 .e .e))) (.n 349390400223 13 (.n 348786250139 37 (.n 348599950043 7 (.n 347961500103 7 .e .e) .e) (.n 349386000057 7 (.n 348837900039 7 .e .e) .e)) (.n 351260700057 13 (.n 350174900079 7 (.n 349497000091 3 .e .e) .e) (.n 351443700361 3 .e .e)))))

def pointTreebbbaa : Dict := (.n 351646350111 7 pointTreebbbaaa (.n 358435050093 673 (.n 354962850111 13 (.n 354128650109 757 (.n 352080150093 727 (.n 351883500183 3675529578893963624047894336649164855769832096779 (.n 351883500061 3 .e .e) .e) (.n 353584250049 30763435458075204369919179699660002455472439387019808799 (.n 352309600049 103 .e .e) .e)) (.n 354802650163 3 (.n 354708200073 438917848133623788221877963893563735733069482673311245 (.n 354347250057 7 .e .e) .e) (.n 354802650489 7 .e .e))) (.n 357495500037 7 (.n 355979850157 3 (.n 355907950097 7 (.n 355559100057 37 .e .e) .e) (.n 356550650043 673 (.n 355979850471 31 .e .e) .e)) (.n 358137150327 43 (.n 358137150109 3 (.n 357735750039 361805976648827388109699104445427566545920065638301963819 .e .e) .e) (.n 358192050147 7 .e .e)))) (.n 363106500183 1753 (.n 361012650039 7 (.n 359466700049 13 (.n 359012200043 397 (.n 358645650057 7 .e .e) .e) (.n 360796000067 7 (.n 360520350057 13 .e .e) .e)) (.n 362310900309 15723035679308743812284421259161632837245338125 (.n 362310900103 3 (.n 361732200057 13 .e .e) .e) (.n 363106500061 3 .e .e))) (.n 364210100421 79 (.n 363695850151 3 (.n 363667650039 37 (.n 363606900057 7 .e .e) .e) (.n 364074500049 1291 .e .e)) (.n 364967250039 1051689 (.n 364731500079 169342655199348002093487995271048083750492635386348555 (.n 364501350043 3 .e .e) .e) (.n 364973100073 3 .e .e))))))

def pointTreebbbaba : Dict := (.n 376073200067 7 (.n 373392500133 7 (.n 368830600091 7 (.n 366395300091 43 (.n 365486100093 1879 (.n 365093450037 727 .e .e) .e) (.n 367933200039 7 (.n 366693450057 31 .e .e) .e)) (.n 371576850039 13 (.n 370991850057 7 (.n 369956950049 1039 .e .e) .e) (.n 371841000093 7 .e .e))) (.n 374581600061 421 (.n 374159050073 7 (.n 374078400057 109 (.n 373865100039 13 .e .e) .e) (.n 374440200111 1049099 (.n 374230300097 307 .e .e) .e)) (.n 375834150067 3 (.n 374913600129 7 (.n 374826850079 7 .e .e) .e) (.n 375953100057 7 .e .e)))) (.n 382996500147 7 (.n 378892050093 7 (.n 377756700111 7 (.n 377164950057 61 (.n 376427400129 7 .e .e) .e) (.n 378888950043 7 (.n 377819700039 7 .e .e) .e)) (.n 382126200057 8818470388789783925667470981295607674271144441454266399 (.n 380251500057 7 (.n 379039650057 43 .e .e) .e) (.n 382452000039 37 .e .e))) (.n 385212750057 7 (.n 384740250091 3 (.n 384740250039 7 (.n 384423950073 61 .e .e) .e) (.n 384771350193 7 (.n 384740250273 19 .e .e) .e)) (.n 385857350169 67 (.n 385804600061 7 (.n 385246950093 19 .e .e) .e) (.n 385930650061 3 .e .e)))))

def pointTreebbbab : Dict := (.n 386228900127 19 pointTreebbbaba (.n 398017900037 349 (.n 393486750049 3 (.n 391111350067 3 (.n 389383450079 181 (.n 388878950049 367 (.n 387175550091 127 .e .e) .e) (.n 390361200039 7 (.n 389511150057 1052173 .e .e) .e)) (.n 392338500039 1798998477214581339063790202259132391130801792717881084453 (.n 392298000093 6883 (.n 391111350201 1050123 .e .e) .e) (.n 392597700057 7 .e .e))) (.n 397153650061 3 (.n 394761400049 122478371332924382480066929606651845038215974172979102737 (.n 394472400057 73 (.n 393609900073 3 .e .e) .e) (.n 395684250057 1021 (.n 394790350043 901913409428744299928609664034831689349172795899560591903 .e .e) .e)) (.n 397558950057 7 (.n 397279700061 7 (.n 397234050111 19 .e .e) .e) (.n 397592700039 31 .e .e)))) (.n 404943900057 10064122104580138287158034063894301932098184906033071647 (.n 401541600097 3 (.n 399478800079 3 (.n 399369200049 7 (.n 398652900093 79967484892784309009182378933412179165341346441724423 .e .e) .e) (.n 400645500057 13 (.n 400550550111 1741 .e .e) .e)) (.n 404073850091 133853353853936943484718983701381796298935582235035153 (.n 402597850103 3391 (.n 401857350057 7 .e .e) .e) (.n 404832900211 3 .e .e))) (.n 406509150091 3 (.n 405910450067 223 (.n 405703950093 43 (.n 405190950039 1704395019812537922881480121258882480247646270368609208873 .e .e) .e) (.n 406149500067 151 .e .e)) (.n 408628750061 7 (.n 408502700061 13 (.n 406818600057 7 .e .e) .e) (.n 409905150057 7317242267767703732544499007404376089859640615732250647 .e .e))))))

def pointTreebbba : Dict := (.n 364973100219 13 pointTreebbbaa pointTreebbbab)

def pointTreebbbbaa : Dict := (.n 419109900093 7 (.n 412835550181 3 (.n 412058850093 13 (.n 411134100147 19 (.n 411117000057 13 (.n 410691750129 19 .e .e) .e) (.n 411962850133 3 (.n 411459950133 109 .e .e) .e)) (.n 412408750049 229 (.n 412205550129 37 (.n 412111500039 127 .e .e) .e) (.n 412422450039 7 .e .e))) (.n 416947250103 7 (.n 414035400079 3 (.n 413060750073 13 (.n 412835550543 19 .e .e) .e) (.n 416078250057 17599 (.n 414962600037 19 .e .e) .e)) (.n 418279100037 31 (.n 417998600157 7 (.n 417290100057 31 .e .e) .e) (.n 418880100109 3 .e .e)))) (.n 423463200057 7 (.n 422251350057 2953 (.n 420027900111 7 (.n 419863950097 3 (.n 419851750061 17833864987631208609367318163245894231716292290797372951 .e .e) .e) (.n 420948600201 1049095 (.n 420948600067 3 .e .e) .e)) (.n 423325650073 3 (.n 422888600109 2161 (.n 422418800091 7 .e .e) .e) (.n 423344400111 13 .e .e))) (.n 426549750057 1049101 (.n 424963950039 7 (.n 424854100091 31 (.n 424130750079 79 .e .e) .e) (.n 425464800093 7 (.n 425337900057 1054237 .e .e) .e)) (.n 428781450049 3 (.n 428409700259 371866159884617497703205156964126084378229998605 (.n 428106950043 7 .e .e) .e) (.n 429229500039 1053743 .e .e)))))

def pointTreebbbba : Dict := (.n 430895850039 4497541220882870328059137963353696402191922338325772635189 pointTreebbbbaa (.n 441515200199 907 (.n 434663900049 13 (.n 432722850057 79 (.n 431511000057 13 (.n 431326850061 277 (.n 430942350259 3 .e .e) .e) (.n 432515850093 164143562686131722613010688779922986390336392412791825 (.n 432511600073 2346184852491338627387672861273203692950179106012267537 .e .e) .e)) (.n 434543850043 3 (.n 433184100039 7 (.n 433124150127 163 .e .e) .e) (.n 434543850301 3 .e .e))) (.n 437816400039 6185095393198355463342847727796131416021805144588806003753 (.n 435986750067 139 (.n 435938550147 13 (.n 435809400057 7 .e .e) .e) (.n 437756450259 1447 (.n 437684100057 1447 .e .e) .e)) (.n 438895950057 61 (.n 438870750093 1237 (.n 438687350079 859 .e .e) .e) (.n 440289100259 31 .e .e)))) (.n 447175250097 84312224085938491448685424616656095533937538874740237 (.n 444187700091 61 (.n 442776500073 7 (.n 442549850061 1727549791998342647588750885626005440684543259924499981 (.n 441752400091 3 .e .e) .e) (.n 443857200057 31 (.n 442821750111 577 .e .e) .e)) (.n 446469900129 639157469670461049664170881282224226304064751665671 (.n 446138250111 7 (.n 445921800093 37 .e .e) .e) (.n 446943750057 337 .e .e))) (.n 450030300399 7 (.n 448782700079 1605203371841347675324241590456310837389059751375012359 (.n 447983700129 13 (.n 447703450049 138200462789223293333311453181155260535573866199400319525 .e .e) .e) (.n 450030300133 3 .e .e)) (.n 451263950067 1213 (.n 451024900067 5113671998519307672559925355117687647582709473384863279 (.n 450390450217 3 .e .e) .e) (.n 451962450073 3 .e .e))))))

def pointTreebbbbb : Dict := (.n 476625450181 3 (.n 464076150049 3 (.n 459289950057 1052173 (.n 454420600043 367668764853610415351760427891388380655165191086801420847 (.n 453898900061 61 (.n 453116850057 1049613 (.n 452311250049 19 .e .e) .e) (.n 454024950183 691 (.n 454024950061 3 .e .e) .e)) (.n 457415250057 7 (.n 457234200103 3 (.n 456899300139 109 .e .e) .e) (.n 457900350039 7 .e .e))) (.n 462532650039 7 (.n 461854950039 19 (.n 460097350091 2617 (.n 459327750093 13 .e .e) .e) (.n 462227350073 19 (.n 461891950463 255937418210953211458622599549917659834089991 .e .e) .e)) (.n 463339300079 13 (.n 462532650273 79 (.n 462532650091 3 .e .e) .e) (.n 463588350057 373 .e .e)))) (.n 468932100111 19 (.n 465615600111 13 (.n 465247950183 7 (.n 465247950061 3 (.n 464076150147 1050135 .e .e) .e) (.n 465497600097 43 (.n 465374000061 3453092840376294653698905185518380663611221683790415371 .e .e) .e)) (.n 466487250039 7 (.n 466302100067 7 (.n 465682650093 7 .e .e) .e) (.n 466674900057 7 .e .e))) (.n 472733700093 7 (.n 471583600103 7 (.n 470680900037 16693 (.n 469761450057 37 .e .e) .e) (.n 471636150057 7 .e .e)) (.n 476373750039 7 (.n 473434650079 3 (.n 473338250283 13 .e .e) .e) (.n 476597000061 7 .e .e))))) (.n 487991250079 3 (.n 481866250091 127 (.n 479430950091 181 (.n 479021100057 7 (.n 478272700043 1039 (.n 477115700049 73 .e .e) .e) (.n 479339700039 19 (.n 479088600093 37 .e .e) .e)) (.n 481678200073 3 (.n 481340250067 3 (.n 481101200067 7 .e .e) .e) (.n 481723500049 3 .e .e))) (.n 483982350057 7 (.n 483067200139 3 (.n 482998150049 13 (.n 482248050129 13 .e .e) .e) (.n 483761850129 7 (.n 483631550109 127 .e .e) .e)) (.n 487068900057 613 (.n 486139650093 9601 (.n 485194200057 1054251 .e .e) .e) (.n 487640050109 31 .e .e)))) (.n 492808900097 149777901112657911338506442430310008281156893202711563 (.n 490155450057 241 (.n 488548500039 7 (.n 488409450111 1049611 (.n 488072100061 3 .e .e) .e) (.n 488880600147 1321 (.n 488648050127 139 .e .e) .e)) (.n 491725950111 29343952560598547101610638526977160089777016256332295 (.n 491024350133 13 (.n 490864150073 19 .e .e) .e) (.n 492494550093 67 .e .e))) (.n 497775900091 3 (.n 497041750151 1753725534564973577912024652471350264830431153095175 (.n 496378400067 13 (.n 496139350067 61 .e .e) .e) (.n 497540400057 409 .e .e)) (.n 499421150061 58234936942342194239032715921640718365499274138930645015 (.n 499295100061 3 (.n 498086600079 13 .e .e) .e) (.n 499545600093 13 .e .e))))))

def pointTreebbbb : Dict := (.n 452276700093 19 pointTreebbbba pointTreebbbbb)

def pointTreebbb : Dict := (.n 410681150037 7 pointTreebbba pointTreebbbb)

def pointTreebb : Dict := (.n 331152050091 19 pointTreebba pointTreebbb)

def pointTreeb : Dict := (.n 206192850057 8781332818317086798426494681287242810995559202294801 pointTreeba pointTreebb)

def pointTree : Dict := (.n 58564400019 7 pointTreea pointTreeb)

def cert : Data := ⟨splitMasks,cubeTree,pointTree⟩

theorem maskOK : cert.masks.all validMask = true := by
  change splitMasks.all validMask = true
  rw [List.all_eq_true]
  intro u hu
  simp only [splitMasks, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

def windowCheck (us : List Mask) (k : ℕ) : Bool :=
  if k = 499 then
    decide ((windowUnion k us &&& ones 19502) = ones 19502)
  else decide (windowUnion k us = ones W)


def Covers (lo hi : ℕ) := ∀ c, lo ≤ c → c < hi → checkC cert c = true

theorem verify {lo hi : ℕ}
    (h : allN (hi-lo) (fun i => checkC cert (lo+i))) : Covers lo hi := by
  intro c l r
  simpa only [Nat.add_sub_of_le l] using allN_ok h (show c-lo < hi-lo by omega)

theorem join {a b c : ℕ} (h : Covers a b) (k : Covers b c) : Covers a c := by
  intro i l r
  rcases lt_or_ge i b with e|e
  · exact h i l e
  · exact k i e r


theorem block_all_true {f : ℕ → Bool} {n k i : ℕ}
    (h : ∀ j, i ≤ j → j < i + 2^k → j < n → f j = true) :
    block f n k i = true := by
  induction k generalizing i with
  | zero =>
    by_cases hi : i < n
    · simp [block, hi, h i (le_refl _) (by omega) hi]
    · simp [block, hi]
  | succ k ih =>
    by_cases hi : i < n
    · simp only [block, if_pos hi, Bool.and_eq_true]
      constructor
      · apply ih
        intro j hj1 hj2 hjn
        apply h j hj1 (by omega) hjn
      · apply ih
        intro j hj1 hj2 hjn
        apply h j (by omega) (by omega) hjn
    · simp [block, hi]

theorem allN_eq_true {f : ℕ → Bool} {n : ℕ} (hn : n ≤ 2^24)
    (h : ∀ j < n, f j = true) : allN n f = true := by
  simp only [allN, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hn, ?_⟩
  apply block_all_true
  intro j _ hj2 hjn
  exact h j hjn

theorem allN_add {f : ℕ → Bool} {a b : ℕ} (hab : a + b ≤ 2^24)
    (h1 : allN a f = true) (h2 : allN b (fun j => f (a + j)) = true) :
    allN (a + b) f = true := by
  apply allN_eq_true hab
  intro j hj
  by_cases hja : j < a
  · exact allN_ok h1 hja
  · have hjb : j - a < b := by omega
    have hh := allN_ok h2 hjb
    have e : a + (j - a) = j := by omega
    simpa [e] using hh


def R6 (c : ℕ) : (ℕ → Bool) → Bool :=
  residues (fun j => Dict.get j cert.lifts) 6 c

theorem hR6_1 (f : ℕ → Bool) :
    R6 1 f = f 0 := by with_unfolding_all rfl
theorem hwc_1_0_lin_0 :
    allN 1024 (fun j => point cert 1 (0 + 1 * j) false) = true := by decide +kernel
theorem hwc_1_0_lin_1 :
    allN 77 (fun j => point cert 1 (0 + 1 * (1024 + j)) false) = true := by decide +kernel
theorem hwalk_1_0_lin : walk cert 1 0 1100 false = true := by
  let F : ℕ → Bool := fun j => point cert 1 (0 + 1 * j) false
  have h0 : allN 1024 F = true := hwc_1_0_lin_0
  have h1 : allN 1101 F = true := allN_add (a := 1024) (b := 77) (f := F) (by decide) h0 hwc_1_0_lin_1
  rw [walk]
  exact h1

theorem hskel_1 : checkC cert 1 = R6 1 (fun r => walk cert 1 r 1100 false && true) := by
  unfold checkC
  rfl
theorem hcheckC_1 : checkC cert 1 = true := by
  rw [hskel_1, hR6_1]
  simp only [hwalk_1_0_lin, Bool.and_true]

theorem hR6_3 (f : ℕ → Bool) :
    R6 3 f = ((f 3 && f 12) && f 21) := by with_unfolding_all rfl

theorem hchain3 : chain (fun m => point cert 3 m true) 20 0 3 = true := by decide +kernel
theorem hwc_3_3_lin_0 :
    allN 1024 (fun j => point cert 3 (3 + 27 * j) false) = true := by decide +kernel
theorem hwc_3_3_lin_1 :
    allN 53 (fun j => point cert 3 (3 + 27 * (1024 + j)) false) = true := by decide +kernel
theorem hwalk_3_3_lin : walk cert 3 3 29076 false = true := by
  let F : ℕ → Bool := fun j => point cert 3 (3 + 27 * j) false
  have h0 : allN 1024 F = true := hwc_3_3_lin_0
  have h1 : allN 1077 F = true := allN_add (a := 1024) (b := 53) (f := F) (by decide) h0 hwc_3_3_lin_1
  rw [walk]
  exact h1
theorem hwc_3_12_lin_0 :
    allN 1024 (fun j => point cert 3 (12 + 27 * j) false) = true := by decide +kernel
theorem hwc_3_12_lin_1 :
    allN 53 (fun j => point cert 3 (12 + 27 * (1024 + j)) false) = true := by decide +kernel
theorem hwalk_3_12_lin : walk cert 3 12 29076 false = true := by
  let F : ℕ → Bool := fun j => point cert 3 (12 + 27 * j) false
  have h0 : allN 1024 F = true := hwc_3_12_lin_0
  have h1 : allN 1077 F = true := allN_add (a := 1024) (b := 53) (f := F) (by decide) h0 hwc_3_12_lin_1
  rw [walk]
  exact h1
theorem hwc_3_21_lin_0 :
    allN 1024 (fun j => point cert 3 (21 + 27 * j) false) = true := by decide +kernel
theorem hwc_3_21_lin_1 :
    allN 53 (fun j => point cert 3 (21 + 27 * (1024 + j)) false) = true := by decide +kernel
theorem hwalk_3_21_lin : walk cert 3 21 29076 false = true := by
  let F : ℕ → Bool := fun j => point cert 3 (21 + 27 * j) false
  have h0 : allN 1024 F = true := hwc_3_21_lin_0
  have h1 : allN 1077 F = true := allN_add (a := 1024) (b := 53) (f := F) (by decide) h0 hwc_3_21_lin_1
  rw [walk]
  exact h1

theorem hskel_3 : checkC cert 3 = R6 3 (fun r => walk cert 3 r 29076 false && chain (fun m => point cert 3 m true) 20 0 3) := by
  unfold checkC
  rfl
theorem hcheckC_3 : checkC cert 3 = true := by
  rw [hskel_3, hR6_3]
  simp only [hwalk_3_3_lin, hwalk_3_12_lin, hwalk_3_21_lin, hchain3, Bool.and_true]

theorem hR6_7 (f : ℕ → Bool) :
    R6 7 f = (f 54 && f 286) := by with_unfolding_all rfl
theorem hwc_7_54_lin_0 :
    allN 1024 (fun j => point cert 7 (54 + 343 * j) false) = true := by decide +kernel
theorem hwc_7_54_lin_1 :
    allN 52 (fun j => point cert 7 (54 + 343 * (1024 + j)) false) = true := by decide +kernel
theorem hwalk_7_54_lin : walk cert 7 54 369092 false = true := by
  let F : ℕ → Bool := fun j => point cert 7 (54 + 343 * j) false
  have h0 : allN 1024 F = true := hwc_7_54_lin_0
  have h1 : allN 1076 F = true := allN_add (a := 1024) (b := 52) (f := F) (by decide) h0 hwc_7_54_lin_1
  rw [walk]
  exact h1
theorem hwc_7_286_lin_0 :
    allN 1024 (fun j => point cert 7 (286 + 343 * j) false) = true := by decide +kernel
theorem hwc_7_286_lin_1 :
    allN 52 (fun j => point cert 7 (286 + 343 * (1024 + j)) false) = true := by decide +kernel
theorem hwalk_7_286_lin : walk cert 7 286 369092 false = true := by
  let F : ℕ → Bool := fun j => point cert 7 (286 + 343 * j) false
  have h0 : allN 1024 F = true := hwc_7_286_lin_0
  have h1 : allN 1076 F = true := allN_add (a := 1024) (b := 52) (f := F) (by decide) h0 hwc_7_286_lin_1
  rw [walk]
  exact h1
theorem hwc_7_54_sq_0 :
    allN 1024 (fun j => point cert 7 (54 + 343 * j) true) = true := by decide +kernel
theorem hwc_7_54_sq_1 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (1024 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_2 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (2048 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_3 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (3072 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_4 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (4096 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_5 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (5120 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_6 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (6144 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_7 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (7168 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_8 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (8192 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_9 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (9216 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_10 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (10240 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_11 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (11264 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_12 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (12288 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_13 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (13312 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_14 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (14336 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_15 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (15360 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_16 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (16384 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_17 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (17408 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_18 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (18432 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_19 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (19456 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_20 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (20480 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_21 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (21504 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_22 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (22528 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_23 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (23552 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_24 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (24576 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_25 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (25600 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_26 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (26624 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_27 :
    allN 1024 (fun j => point cert 7 (54 + 343 * (27648 + j)) true) = true := by decide +kernel
theorem hwc_7_54_sq_28 :
    allN 483 (fun j => point cert 7 (54 + 343 * (28672 + j)) true) = true := by decide +kernel
theorem hwalk_7_54_sq : walk cert 7 54 10000000 true = true := by
  let F : ℕ → Bool := fun j => point cert 7 (54 + 343 * j) true
  have h0 : allN 1024 F = true := hwc_7_54_sq_0
  have h1 : allN 2048 F = true := allN_add (a := 1024) (b := 1024) (f := F) (by decide) h0 hwc_7_54_sq_1
  have h2 : allN 3072 F = true := allN_add (a := 2048) (b := 1024) (f := F) (by decide) h1 hwc_7_54_sq_2
  have h3 : allN 4096 F = true := allN_add (a := 3072) (b := 1024) (f := F) (by decide) h2 hwc_7_54_sq_3
  have h4 : allN 5120 F = true := allN_add (a := 4096) (b := 1024) (f := F) (by decide) h3 hwc_7_54_sq_4
  have h5 : allN 6144 F = true := allN_add (a := 5120) (b := 1024) (f := F) (by decide) h4 hwc_7_54_sq_5
  have h6 : allN 7168 F = true := allN_add (a := 6144) (b := 1024) (f := F) (by decide) h5 hwc_7_54_sq_6
  have h7 : allN 8192 F = true := allN_add (a := 7168) (b := 1024) (f := F) (by decide) h6 hwc_7_54_sq_7
  have h8 : allN 9216 F = true := allN_add (a := 8192) (b := 1024) (f := F) (by decide) h7 hwc_7_54_sq_8
  have h9 : allN 10240 F = true := allN_add (a := 9216) (b := 1024) (f := F) (by decide) h8 hwc_7_54_sq_9
  have h10 : allN 11264 F = true := allN_add (a := 10240) (b := 1024) (f := F) (by decide) h9 hwc_7_54_sq_10
  have h11 : allN 12288 F = true := allN_add (a := 11264) (b := 1024) (f := F) (by decide) h10 hwc_7_54_sq_11
  have h12 : allN 13312 F = true := allN_add (a := 12288) (b := 1024) (f := F) (by decide) h11 hwc_7_54_sq_12
  have h13 : allN 14336 F = true := allN_add (a := 13312) (b := 1024) (f := F) (by decide) h12 hwc_7_54_sq_13
  have h14 : allN 15360 F = true := allN_add (a := 14336) (b := 1024) (f := F) (by decide) h13 hwc_7_54_sq_14
  have h15 : allN 16384 F = true := allN_add (a := 15360) (b := 1024) (f := F) (by decide) h14 hwc_7_54_sq_15
  have h16 : allN 17408 F = true := allN_add (a := 16384) (b := 1024) (f := F) (by decide) h15 hwc_7_54_sq_16
  have h17 : allN 18432 F = true := allN_add (a := 17408) (b := 1024) (f := F) (by decide) h16 hwc_7_54_sq_17
  have h18 : allN 19456 F = true := allN_add (a := 18432) (b := 1024) (f := F) (by decide) h17 hwc_7_54_sq_18
  have h19 : allN 20480 F = true := allN_add (a := 19456) (b := 1024) (f := F) (by decide) h18 hwc_7_54_sq_19
  have h20 : allN 21504 F = true := allN_add (a := 20480) (b := 1024) (f := F) (by decide) h19 hwc_7_54_sq_20
  have h21 : allN 22528 F = true := allN_add (a := 21504) (b := 1024) (f := F) (by decide) h20 hwc_7_54_sq_21
  have h22 : allN 23552 F = true := allN_add (a := 22528) (b := 1024) (f := F) (by decide) h21 hwc_7_54_sq_22
  have h23 : allN 24576 F = true := allN_add (a := 23552) (b := 1024) (f := F) (by decide) h22 hwc_7_54_sq_23
  have h24 : allN 25600 F = true := allN_add (a := 24576) (b := 1024) (f := F) (by decide) h23 hwc_7_54_sq_24
  have h25 : allN 26624 F = true := allN_add (a := 25600) (b := 1024) (f := F) (by decide) h24 hwc_7_54_sq_25
  have h26 : allN 27648 F = true := allN_add (a := 26624) (b := 1024) (f := F) (by decide) h25 hwc_7_54_sq_26
  have h27 : allN 28672 F = true := allN_add (a := 27648) (b := 1024) (f := F) (by decide) h26 hwc_7_54_sq_27
  have h28 : allN 29155 F = true := allN_add (a := 28672) (b := 483) (f := F) (by decide) h27 hwc_7_54_sq_28
  rw [walk]
  exact h28
theorem hwc_7_286_sq_0 :
    allN 1024 (fun j => point cert 7 (286 + 343 * j) true) = true := by decide +kernel
theorem hwc_7_286_sq_1 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (1024 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_2 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (2048 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_3 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (3072 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_4 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (4096 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_5 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (5120 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_6 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (6144 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_7 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (7168 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_8 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (8192 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_9 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (9216 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_10 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (10240 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_11 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (11264 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_12 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (12288 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_13 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (13312 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_14 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (14336 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_15 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (15360 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_16 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (16384 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_17 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (17408 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_18 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (18432 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_19 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (19456 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_20 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (20480 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_21 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (21504 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_22 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (22528 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_23 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (23552 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_24 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (24576 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_25 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (25600 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_26 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (26624 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_27 :
    allN 1024 (fun j => point cert 7 (286 + 343 * (27648 + j)) true) = true := by decide +kernel
theorem hwc_7_286_sq_28 :
    allN 482 (fun j => point cert 7 (286 + 343 * (28672 + j)) true) = true := by decide +kernel
theorem hwalk_7_286_sq : walk cert 7 286 10000000 true = true := by
  let F : ℕ → Bool := fun j => point cert 7 (286 + 343 * j) true
  have h0 : allN 1024 F = true := hwc_7_286_sq_0
  have h1 : allN 2048 F = true := allN_add (a := 1024) (b := 1024) (f := F) (by decide) h0 hwc_7_286_sq_1
  have h2 : allN 3072 F = true := allN_add (a := 2048) (b := 1024) (f := F) (by decide) h1 hwc_7_286_sq_2
  have h3 : allN 4096 F = true := allN_add (a := 3072) (b := 1024) (f := F) (by decide) h2 hwc_7_286_sq_3
  have h4 : allN 5120 F = true := allN_add (a := 4096) (b := 1024) (f := F) (by decide) h3 hwc_7_286_sq_4
  have h5 : allN 6144 F = true := allN_add (a := 5120) (b := 1024) (f := F) (by decide) h4 hwc_7_286_sq_5
  have h6 : allN 7168 F = true := allN_add (a := 6144) (b := 1024) (f := F) (by decide) h5 hwc_7_286_sq_6
  have h7 : allN 8192 F = true := allN_add (a := 7168) (b := 1024) (f := F) (by decide) h6 hwc_7_286_sq_7
  have h8 : allN 9216 F = true := allN_add (a := 8192) (b := 1024) (f := F) (by decide) h7 hwc_7_286_sq_8
  have h9 : allN 10240 F = true := allN_add (a := 9216) (b := 1024) (f := F) (by decide) h8 hwc_7_286_sq_9
  have h10 : allN 11264 F = true := allN_add (a := 10240) (b := 1024) (f := F) (by decide) h9 hwc_7_286_sq_10
  have h11 : allN 12288 F = true := allN_add (a := 11264) (b := 1024) (f := F) (by decide) h10 hwc_7_286_sq_11
  have h12 : allN 13312 F = true := allN_add (a := 12288) (b := 1024) (f := F) (by decide) h11 hwc_7_286_sq_12
  have h13 : allN 14336 F = true := allN_add (a := 13312) (b := 1024) (f := F) (by decide) h12 hwc_7_286_sq_13
  have h14 : allN 15360 F = true := allN_add (a := 14336) (b := 1024) (f := F) (by decide) h13 hwc_7_286_sq_14
  have h15 : allN 16384 F = true := allN_add (a := 15360) (b := 1024) (f := F) (by decide) h14 hwc_7_286_sq_15
  have h16 : allN 17408 F = true := allN_add (a := 16384) (b := 1024) (f := F) (by decide) h15 hwc_7_286_sq_16
  have h17 : allN 18432 F = true := allN_add (a := 17408) (b := 1024) (f := F) (by decide) h16 hwc_7_286_sq_17
  have h18 : allN 19456 F = true := allN_add (a := 18432) (b := 1024) (f := F) (by decide) h17 hwc_7_286_sq_18
  have h19 : allN 20480 F = true := allN_add (a := 19456) (b := 1024) (f := F) (by decide) h18 hwc_7_286_sq_19
  have h20 : allN 21504 F = true := allN_add (a := 20480) (b := 1024) (f := F) (by decide) h19 hwc_7_286_sq_20
  have h21 : allN 22528 F = true := allN_add (a := 21504) (b := 1024) (f := F) (by decide) h20 hwc_7_286_sq_21
  have h22 : allN 23552 F = true := allN_add (a := 22528) (b := 1024) (f := F) (by decide) h21 hwc_7_286_sq_22
  have h23 : allN 24576 F = true := allN_add (a := 23552) (b := 1024) (f := F) (by decide) h22 hwc_7_286_sq_23
  have h24 : allN 25600 F = true := allN_add (a := 24576) (b := 1024) (f := F) (by decide) h23 hwc_7_286_sq_24
  have h25 : allN 26624 F = true := allN_add (a := 25600) (b := 1024) (f := F) (by decide) h24 hwc_7_286_sq_25
  have h26 : allN 27648 F = true := allN_add (a := 26624) (b := 1024) (f := F) (by decide) h25 hwc_7_286_sq_26
  have h27 : allN 28672 F = true := allN_add (a := 27648) (b := 1024) (f := F) (by decide) h26 hwc_7_286_sq_27
  have h28 : allN 29154 F = true := allN_add (a := 28672) (b := 482) (f := F) (by decide) h27 hwc_7_286_sq_28
  rw [walk]
  exact h28

theorem hskel_7 : checkC cert 7 = R6 7 (fun r => walk cert 7 r 369092 false && walk cert 7 r 10000000 true) := by
  unfold checkC
  rfl
theorem hcheckC_7 : checkC cert 7 = true := by
  rw [hskel_7, hR6_7]
  simp only [hwalk_7_54_lin, hwalk_7_286_lin, hwalk_7_54_sq, hwalk_7_286_sq, Bool.and_true]

theorem hR6_13 (f : ℕ → Bool) :
    R6 13 f = (f 1283 && f 911) := by with_unfolding_all rfl
theorem hwc_13_1283_lin_0 :
    allN 1024 (fun j => point cert 13 (1283 + 2197 * j) false) = true := by decide +kernel
theorem hwc_13_1283_lin_1 :
    allN 52 (fun j => point cert 13 (1283 + 2197 * (1024 + j)) false) = true := by decide +kernel
theorem hwalk_13_1283_lin : walk cert 13 1283 2363996 false = true := by
  let F : ℕ → Bool := fun j => point cert 13 (1283 + 2197 * j) false
  have h0 : allN 1024 F = true := hwc_13_1283_lin_0
  have h1 : allN 1076 F = true := allN_add (a := 1024) (b := 52) (f := F) (by decide) h0 hwc_13_1283_lin_1
  rw [walk]
  exact h1
theorem hwc_13_911_lin_0 :
    allN 1024 (fun j => point cert 13 (911 + 2197 * j) false) = true := by decide +kernel
theorem hwc_13_911_lin_1 :
    allN 52 (fun j => point cert 13 (911 + 2197 * (1024 + j)) false) = true := by decide +kernel
theorem hwalk_13_911_lin : walk cert 13 911 2363996 false = true := by
  let F : ℕ → Bool := fun j => point cert 13 (911 + 2197 * j) false
  have h0 : allN 1024 F = true := hwc_13_911_lin_0
  have h1 : allN 1076 F = true := allN_add (a := 1024) (b := 52) (f := F) (by decide) h0 hwc_13_911_lin_1
  rw [walk]
  exact h1
theorem hwc_13_1283_sq_0 :
    allN 1024 (fun j => point cert 13 (1283 + 2197 * j) true) = true := by decide +kernel
theorem hwc_13_1283_sq_1 :
    allN 1024 (fun j => point cert 13 (1283 + 2197 * (1024 + j)) true) = true := by decide +kernel
theorem hwc_13_1283_sq_2 :
    allN 1024 (fun j => point cert 13 (1283 + 2197 * (2048 + j)) true) = true := by decide +kernel
theorem hwc_13_1283_sq_3 :
    allN 1024 (fun j => point cert 13 (1283 + 2197 * (3072 + j)) true) = true := by decide +kernel
theorem hwc_13_1283_sq_4 :
    allN 456 (fun j => point cert 13 (1283 + 2197 * (4096 + j)) true) = true := by decide +kernel
theorem hwalk_13_1283_sq : walk cert 13 1283 10000000 true = true := by
  let F : ℕ → Bool := fun j => point cert 13 (1283 + 2197 * j) true
  have h0 : allN 1024 F = true := hwc_13_1283_sq_0
  have h1 : allN 2048 F = true := allN_add (a := 1024) (b := 1024) (f := F) (by decide) h0 hwc_13_1283_sq_1
  have h2 : allN 3072 F = true := allN_add (a := 2048) (b := 1024) (f := F) (by decide) h1 hwc_13_1283_sq_2
  have h3 : allN 4096 F = true := allN_add (a := 3072) (b := 1024) (f := F) (by decide) h2 hwc_13_1283_sq_3
  have h4 : allN 4552 F = true := allN_add (a := 4096) (b := 456) (f := F) (by decide) h3 hwc_13_1283_sq_4
  rw [walk]
  exact h4
theorem hwc_13_911_sq_0 :
    allN 1024 (fun j => point cert 13 (911 + 2197 * j) true) = true := by decide +kernel
theorem hwc_13_911_sq_1 :
    allN 1024 (fun j => point cert 13 (911 + 2197 * (1024 + j)) true) = true := by decide +kernel
theorem hwc_13_911_sq_2 :
    allN 1024 (fun j => point cert 13 (911 + 2197 * (2048 + j)) true) = true := by decide +kernel
theorem hwc_13_911_sq_3 :
    allN 1024 (fun j => point cert 13 (911 + 2197 * (3072 + j)) true) = true := by decide +kernel
theorem hwc_13_911_sq_4 :
    allN 456 (fun j => point cert 13 (911 + 2197 * (4096 + j)) true) = true := by decide +kernel
theorem hwalk_13_911_sq : walk cert 13 911 10000000 true = true := by
  let F : ℕ → Bool := fun j => point cert 13 (911 + 2197 * j) true
  have h0 : allN 1024 F = true := hwc_13_911_sq_0
  have h1 : allN 2048 F = true := allN_add (a := 1024) (b := 1024) (f := F) (by decide) h0 hwc_13_911_sq_1
  have h2 : allN 3072 F = true := allN_add (a := 2048) (b := 1024) (f := F) (by decide) h1 hwc_13_911_sq_2
  have h3 : allN 4096 F = true := allN_add (a := 3072) (b := 1024) (f := F) (by decide) h2 hwc_13_911_sq_3
  have h4 : allN 4552 F = true := allN_add (a := 4096) (b := 456) (f := F) (by decide) h3 hwc_13_911_sq_4
  rw [walk]
  exact h4

theorem hskel_13 : checkC cert 13 = R6 13 (fun r => walk cert 13 r 2363996 false && walk cert 13 r 10000000 true) := by
  unfold checkC
  rfl
theorem hcheckC_13 : checkC cert 13 = true := by
  rw [hskel_13, hR6_13]
  simp only [hwalk_13_1283_lin, hwalk_13_911_lin, hwalk_13_1283_sq, hwalk_13_911_sq, Bool.and_true]

theorem part1x2 : Covers 1 2 := by
  refine verify (allN_eq_true (by decide) ?_)
  intro i hi
  have hi1 : i < 1 := by simpa using hi
  have e : i = 0 := by omega
  subst e
  simpa using hcheckC_1
theorem part2x3 : Covers 2 3 := verify (by decide +kernel)
theorem part1x3 : Covers 1 3 := join part1x2 part2x3
theorem part3x4 : Covers 3 4 := by
  refine verify (allN_eq_true (by decide) ?_)
  intro i hi
  have hi1 : i < 1 := by simpa using hi
  have e : i = 0 := by omega
  subst e
  simpa using hcheckC_3
theorem part4x7 : Covers 4 7 := verify (by decide +kernel)
theorem part3x7 : Covers 3 7 := join part3x4 part4x7
theorem part1x7 : Covers 1 7 := join part1x3 part3x7
theorem part7x8 : Covers 7 8 := by
  refine verify (allN_eq_true (by decide) ?_)
  intro i hi
  have hi1 : i < 1 := by simpa using hi
  have e : i = 0 := by omega
  subst e
  simpa using hcheckC_7
theorem part8x13 : Covers 8 13 := verify (by decide +kernel)
theorem part7x13 : Covers 7 13 := join part7x8 part8x13
theorem part13x14 : Covers 13 14 := by
  refine verify (allN_eq_true (by decide) ?_)
  intro i hi
  have hi1 : i < 1 := by simpa using hi
  have e : i = 0 := by omega
  subst e
  simpa using hcheckC_13
theorem part7x14 : Covers 7 14 := join part7x13 part13x14
theorem part1x14 : Covers 1 14 := join part1x7 part7x14

theorem solve_H1 : OMA.R_arxiv_2603_18802_R1_H2_R1.H1 := by
  intro full m c hn hl hlo hhi h
  exact finite_ok_range cert maskOK full (by omega) part1x14 hn hl hlo hhi h

end ShanksH1

theorem OMA.solution : OMA.R_arxiv_2603_18802_R1_H2_R1.H1 := by
  exact solve_H1
