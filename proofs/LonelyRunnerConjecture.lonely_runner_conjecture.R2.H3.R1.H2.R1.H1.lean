import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1
import Mathlib

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H1:
-- hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1
-- Credit: @waltcf

/-!
# Seven speeds at separation `1/11`: a prime sieve checked by the kernel

The step asks, for seven positive integer speeds `z` with the arithmetic conditions of the
reduction and `11 * (sum of the gcds of all nonempty subsets) <= 55^9`, for a time `t >= 0` at
which every `z r * t` is at distance at least `1/11` from the integers.

Outline. Suppose there is no such time. For each prime `p` of a list of 43 primes (31, 41, 43 and
every prime from 53 to 257), some speed is divisible by `p`: otherwise multiplying by the inverse
of `z 0` modulo `p` and folding signs turns the speeds into seven residues in `[1, p/2]`, one of
them `1`, and `Sieve p` gives a time `s / p` with every `s z r mod p` in `[p/11, 10p/11]`. The
hypotheses also give speeds divisible by 8, 9, 5, 7, 11, 17 and 19. So the product of the speeds
is at least `8 * 9 * 5 * 7 * 11 * 17 * 19` times the product of the 43 primes, which contradicts
AM-GM and `sum z <= 55^9 / 11`.

`Sieve p` is proved by a search over the residue tuples, checked by `decide +kernel`: a time is a
bit; `R p a` holds the times `s` in `((p-1)/11, p/2]` that are good for the residue `a`. The search
keeps the set `U` of times good for the residues chosen so far, takes the lowest time left and
branches on the residues that are bad at that time; a residue tried earlier is never used again
below it. With two residues left, one big-number test settles all pairs at once (`node4`,
`fast_sound`). No tuple needs a finer level: at every prime of the list each tuple has a good
time `s / p` (checked independently in C before writing this file).

The search, its bit-level lemmas and their proofs are adapted, with this threshold, one level and
no lift step, from the kernel sieve of the merged file
`proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.lean` (Apache-2.0).
The pieces `root p lo n` are `def`s of type `PLift _` so that the kernel checks run one at a time.
-/

namespace LR11

/- ## Kernel helpers and the search -/

/-- The bits `s < n` with `f s`. -/
def bitsR (f : Nat → Bool) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (bif f k then Nat.pow 2 k else 0)) n

/-- The values `f i`, `i < n`, side by side in slots of `W` bits. -/
def slotsR (W : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun k ih => Nat.add ih (Nat.mul (f k) (Nat.pow 2 (Nat.mul W k)))) n

/-- The values of a list side by side in slots of `S` bits. -/
def slotsL (S : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun v _ ih => Nat.add v (Nat.mul (Nat.pow 2 S) ih)) l

/-- `n` slots of `W` bits, each holding `1`. -/
def rep (W n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (Nat.sub (Nat.pow 2 W) 1)

/-- Residues `y0 + i`, `i < n`, with bit `W i` of `C` set. -/
def scan (W n y0 C : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat) (fun _ _ => [])
    (fun _ ih y C =>
      Nat.rec (motive := fun _ => List Nat) (ih 1 (Nat.shiftRight C W))
        (fun m _ => bif Nat.beq (Nat.mod C 2) 1 then
            Nat.succ m :: ih (Nat.succ (Nat.succ m)) (Nat.shiftRight C W)
          else ih (Nat.succ (Nat.succ m)) (Nat.shiftRight C W)) y)
    n y0 C

/-- Run `sub x F` on the entries `x` of `l` outside `F`, adding each of them to `F` afterwards. -/
def iter (sub : Nat → Nat → Bool) (l : List Nat) (F : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ ih F => bif Nat.beq (Nat.land F (Nat.pow 2 x)) 0 then
        (bif sub x F then ih (Nat.lor F (Nat.pow 2 x)) else false)
      else ih F) l F

/-- `s * a mod p` lies in `[p/11, 10p/11]`. -/
def good (p a s : Nat) : Bool :=
  Nat.ble p (Nat.mul 11 (Nat.mod (Nat.mul s a) p)) &&
    Nat.ble (Nat.mul 11 (Nat.mod (Nat.mul s a) p)) (Nat.mul 10 p)

def hh (p : Nat) : Nat := Nat.div p 2
def mm (p : Nat) : Nat := Nat.div (Nat.sub p 1) 11
def dd (p : Nat) : Nat := Nat.sub (hh p) (mm p)
def ww (p : Nat) : Nat := Nat.add (dd p) 1
def BIG (p : Nat) : Nat := Nat.pow 2 (dd p)

/-- Bit `r` is set iff the time `r + (p - 1) / 11 + 1` is good for the residue `a`. -/
def R (p a : Nat) : Nat :=
  Nat.shiftRight (bitsR (good p a) (Nat.add (hh p) 1)) (Nat.add (mm p) 1)

def RALL (p : Nat) : Nat := slotsR (ww p) (fun i => R p (Nat.succ i)) (hh p)
def REPH (p : Nat) : Nat := rep (ww p) (hh p)

/-- The residues in `[1, p/2]` that are bad at the time with bit value `v`. -/
def cl (p v : Nat) : List Nat :=
  scan (ww p) (hh p) 1 (Nat.xor (REPH p) (Nat.land (Nat.div (RALL p) v) (REPH p)))

def rowvec (p x : Nat) : Nat := Nat.land (Nat.mul (R p x) (REPH p)) (RALL p)
def PT (p v : Nat) : Nat := slotsL (Nat.mul (ww p) (hh p)) ((cl p v).map (rowvec p))
def REPv (p v : Nat) : Nat := rep (ww p) (Nat.mul (cl p v).length (hh p))
def ONESv (p v : Nat) : Nat := Nat.mul (REPv p v) (Nat.sub (Nat.pow 2 (dd p)) 1)
def GUARDv (p v : Nat) : Nat := Nat.mul (REPv p v) (Nat.pow 2 (dd p))

/-- Two residues left: the pair test at the lowest time left in `U`. -/
def node4 (p : Nat) (U _F : Nat) : Bool :=
  bif Nat.beq U 0 then false else
  Nat.rec (motive := fun _ => Bool) false
    (fun m _ =>
      Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p (Nat.succ m))) (PT p (Nat.succ m)))
        (ONESv p (Nat.succ m))) (GUARDv p (Nat.succ m))) (GUARDv p (Nat.succ m)))
    (Nat.gcd U (BIG p))

/-- Branch on the residues that are bad at the lowest time left in `U`. -/
def node (p : Nat) (sub : Nat → Nat → Bool) (U F : Nat) : Bool :=
  bif Nat.beq U 0 then false else
  Nat.rec (motive := fun _ => Bool) false
    (fun m _ => iter (fun x F => sub (Nat.land U (R p x)) F) (cl p (Nat.succ m)) F)
    (Nat.gcd U (BIG p))

def node1 (p : Nat) : Nat → Nat → Bool := node p (node p (node p (node4 p)))

def rootLoop (p lo n cnt x F : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih x' F => Nat.rec (motive := fun _ => Bool) false
      (fun m _ =>
        bif Nat.beq (Nat.mod (R p (Nat.succ m)) 2) 1 then ih (Nat.succ (Nat.succ m)) F
        else bif Nat.ble lo (Nat.succ m) && Nat.blt (Nat.succ m) (Nat.add lo n) then
          (bif node1 p (Nat.land (R p 1) (R p (Nat.succ m))) F then
            ih (Nat.succ (Nat.succ m)) (Nat.lor F (Nat.pow 2 (Nat.succ m))) else false)
        else ih (Nat.succ (Nat.succ m)) (Nat.lor F (Nat.pow 2 (Nat.succ m)))) x')
    cnt x F

/-- The tuples whose smallest residue that is bad at the first time lies in `[lo, lo + n)`. -/
def root (p lo n : Nat) : Bool :=
  Nat.beq (Nat.mod (R p 1) 2) 1 && rootLoop p lo n (hh p) 1 0

/- ## Bit lemmas -/

theorem bitsR_succ (f : ℕ → Bool) (n : ℕ) :
    bitsR f (n + 1) = bitsR f n + (bif f n then 2 ^ n else 0) := rfl

theorem bitsR_lt (f : ℕ → Bool) (n : ℕ) : bitsR f n < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [bitsR_succ, pow_succ]
    cases f n
    · simp only [cond_false]; omega
    · simp only [cond_true]; omega

theorem testBit_bitsR (f : ℕ → Bool) (n s : ℕ) :
    (bitsR f n).testBit s = (decide (s < n) && f s) := by
  induction n with
  | zero =>
    have : bitsR f 0 = 0 := rfl
    simp [this]
  | succ n ih =>
    have hlt := bitsR_lt f n
    have e : bitsR f (n + 1) = 2 ^ n * (bif f n then 1 else 0) + bitsR f n := by
      rw [bitsR_succ]; cases f n <;> simp [Nat.add_comm]
    rw [e, Nat.testBit_two_pow_mul_add _ hlt, ih]
    by_cases h : s < n
    · simp [h, Nat.lt_succ_of_lt h]
    · rcases Nat.eq_or_lt_of_le (not_lt.mp h) with h1 | h1
      · subst h1; cases f n <;> simp
      · have h3 : ¬ s < n + 1 := by omega
        have h4 : (bif f n then 1 else 0 : ℕ).testBit (s - n) = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ^ 1 ≤ 2 ^ (s - n) := Nat.pow_le_pow_right (by norm_num) (by omega)
          cases f n <;> simp <;> omega
        simp [h, h3, h4]

theorem slotsR_succ (W : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    slotsR W f (n + 1) = slotsR W f n + f n * 2 ^ (W * n) := rfl

theorem slotsR_lt {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) :
    slotsR W f n < 2 ^ (W * n) := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f n + 1 ≤ 2 ^ W := hf n (by omega)
    have h3 : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slotsR_succ, h3]
    calc slotsR W f n + f n * 2 ^ (W * n) < 2 ^ (W * n) + f n * 2 ^ (W * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (W * n) := by ring
      _ ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ h2

theorem testBit_slotsR {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) (i r : ℕ)
    (hi : i < n) (hr : r < W) : (slotsR W f n).testBit (W * i + r) = (f i).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := slotsR_lt (fun a (ha : a < n) => hf a (by omega))
    rw [slotsR_succ, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge i n with h | h
    · have h4 : W * (i + 1) ≤ W * n := Nat.mul_le_mul_left W h
      have : W * i + r < W * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a ha => hf a (by omega)) h]
    · have hn : i = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem testBit_slotsR_ge {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) (j : ℕ)
    (hj : W * n ≤ j) : (slotsR W f n).testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (slotsR_lt hf) (Nat.pow_le_pow_right (by norm_num) hj))

theorem slotsR_const_mul (W c n : ℕ) :
    slotsR W (fun _ => c) n = c * slotsR W (fun _ => 1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slotsR_succ, slotsR_succ, ih]; ring

theorem slotsR_add (W : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    slotsR W f n + slotsR W g n = slotsR W (fun a => f a + g a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slotsR_succ, slotsR_succ, slotsR_succ, ← ih]; ring

theorem rep_eq (W n : ℕ) (hW : 0 < W) : rep W n = slotsR W (fun _ => 1) n := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have key : slotsR W (fun _ => 1) n * (2 ^ W - 1) = 2 ^ (W * n) - 1 := by
    induction n with
    | zero =>
      show 0 * (2 ^ W - 1) = 2 ^ (W * 0) - 1
      simp
    | succ n ih =>
      have h1 : 1 ≤ 2 ^ (W * n) := Nat.one_le_two_pow
      have h3 : 2 ^ (W * (n + 1)) = 2 ^ (W * n) * 2 ^ W := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have h4 : 2 ^ (W * n) * (2 ^ W - 1) = 2 ^ (W * n) * 2 ^ W - 2 ^ (W * n) := by
        rw [Nat.mul_sub, Nat.mul_one]
      have h5 : 2 ^ (W * n) ≤ 2 ^ (W * n) * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
      rw [slotsR_succ, Nat.add_mul, ih, Nat.one_mul, h4, h3]
      omega
  show (2 ^ (W * n) - 1) / (2 ^ W - 1) = _
  rw [← key]
  exact Nat.mul_div_cancel _ (by omega)

theorem mul_rep (W n c : ℕ) (hW : 0 < W) : c * rep W n = slotsR W (fun _ => c) n := by
  rw [rep_eq W n hW, slotsR_const_mul W c n]

theorem testBit_mul_rep {W n c : ℕ} (hW : 0 < W) (hc : c < 2 ^ W) (i r : ℕ) (hi : i < n)
    (hr : r < W) : (c * rep W n).testBit (W * i + r) = c.testBit r := by
  rw [mul_rep _ _ _ hW]
  exact testBit_slotsR (fun _ _ => hc) i r hi hr

theorem mul_rep_lt {W n c : ℕ} (hW : 0 < W) (hc : c < 2 ^ W) : c * rep W n < 2 ^ (W * n) := by
  rw [mul_rep _ _ _ hW]
  exact slotsR_lt (fun _ _ => hc)

theorem block_decomp (W n X : ℕ) (hW : 0 < W) (hX : X < 2 ^ (W * n)) :
    X = slotsR W (fun b => (X >>> (W * b)) % 2 ^ W) n := by
  have hf : ∀ i < n, (fun b => (X >>> (W * b)) % 2 ^ W) i < 2 ^ W :=
    fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos W)
  apply Nat.eq_of_testBit_eq
  intro j
  rcases Nat.lt_or_ge j (W * n) with h | h
  · have hb : j / W < n := (Nat.div_lt_iff_lt_mul hW).mpr (by rwa [Nat.mul_comm] at h)
    have h1 := testBit_slotsR hf (j / W) (j % W) hb (Nat.mod_lt _ hW)
    rw [Nat.div_add_mod] at h1
    rw [h1, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.div_add_mod]
    simp [Nat.mod_lt _ hW]
  · rw [testBit_slotsR_ge hf j h]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) h))

/-- Zero detection: if adding `2^D - 1` to every block sets the guard bit of block `b`, that block
is not zero. -/
theorem nz_block {D n X : ℕ} (hX : X < 2 ^ ((D + 1) * n))
    (hg : ∀ b < n, X.testBit ((D + 1) * b + D) = false) {b : ℕ} (hb : b < n)
    (h : (X + rep (D + 1) n * (2 ^ D - 1)).testBit ((D + 1) * b + D) = true) :
    ∃ r < D, X.testBit ((D + 1) * b + r) = true := by
  have hW : 0 < D + 1 := Nat.succ_pos D
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun b => (X >>> ((D + 1) * b)) % 2 ^ (D + 1) := ⟨_, rfl⟩
  have hfb : ∀ a r, r < D + 1 → (f a).testBit r = X.testBit ((D + 1) * a + r) := by
    intro a r hr
    rw [hf]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hr, decide_true, Bool.true_and]
  have hflt : ∀ a < n, f a < 2 ^ D := by
    intro a ha
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with h1 | h1
    · rw [← h1, hfb a D (by omega)]; exact hg a ha
    · apply Nat.testBit_lt_two_pow
      have h2 : f a < 2 ^ (D + 1) := by rw [hf]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h1)
  have hXeq : X = slotsR (D + 1) f n := by rw [hf]; exact block_decomp _ _ _ hW hX
  have hpos : 0 < 2 ^ D := Nat.two_pow_pos D
  have hsum : X + rep (D + 1) n * (2 ^ D - 1) = slotsR (D + 1) (fun a => f a + (2 ^ D - 1)) n := by
    rw [Nat.mul_comm, mul_rep _ _ _ hW, ← slotsR_add, ← hXeq]
  have hbd : ∀ a < n, (fun a => f a + (2 ^ D - 1)) a < 2 ^ (D + 1) := by
    intro a ha
    have := hflt a ha
    rw [pow_succ]
    show f a + (2 ^ D - 1) < 2 ^ D * 2
    omega
  rw [hsum, testBit_slotsR hbd b D hb (by omega)] at h
  have hne : f b ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_add, Nat.testBit_lt_two_pow (by omega : 2 ^ D - 1 < 2 ^ D)] at h
    cases h
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero hne
  have hrD : r < D := by
    by_contra hc
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hflt b hb)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))
    rw [this] at hr
    cases hr
  exact ⟨r, hrD, by rw [← hfb b r (by omega)]; exact hr⟩

theorem testBit_guard {D n b : ℕ} (hb : b < n) :
    (rep (D + 1) n * 2 ^ D).testBit ((D + 1) * b + D) = true := by
  rw [Nat.mul_comm, testBit_mul_rep (Nat.succ_pos D) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    b D hb (by omega), Nat.testBit_two_pow_self]

/-- The lowest set bit, by a gcd with a power of two. -/
theorem lowbit {Z N : ℕ} (hZ : Z ≠ 0) (hlt : Z < 2 ^ N) :
    ∃ r < N, Nat.gcd Z (2 ^ N) = 2 ^ r ∧ Z.testBit r = true := by
  obtain ⟨r, hr, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right Z (2 ^ N))
  have hdz : 2 ^ r ∣ Z := hg ▸ Nat.gcd_dvd_left Z (2 ^ N)
  have hrN : r < N := by
    rcases Nat.lt_or_ge r N with h | h
    · exact h
    · have : r = N := le_antisymm hr h
      subst this
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hZ) hdz) (not_le.mpr hlt)
  refine ⟨r, hrN, hg, ?_⟩
  obtain ⟨q, hq⟩ := hdz
  have hq2 : q % 2 = 1 := by
    by_contra hc
    have hq0 : q % 2 = 0 := by omega
    obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hq0
    have h1 : 2 ^ (r + 1) ∣ Z := ⟨q', by rw [hq, hq', pow_succ]; ring⟩
    have h2 : 2 ^ (r + 1) ∣ 2 ^ N := Nat.pow_dvd_pow 2 (by omega)
    have h3 : 2 ^ (r + 1) ∣ 2 ^ r := hg ▸ Nat.dvd_gcd h1 h2
    have h4 := Nat.le_of_dvd (Nat.two_pow_pos r) h3
    rw [pow_succ] at h4
    have : 0 < 2 ^ r := Nat.two_pow_pos r
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
  simp [hq2]

theorem beq_zero_false {Z : ℕ} (hZ : Z ≠ 0) : Nat.beq Z 0 = false := by
  cases h : Nat.beq Z 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) hZ

theorem scan_succ (W n m C : ℕ) :
    scan W (n + 1) (m + 1) C = (bif Nat.beq (C % 2) 1 then
      (m + 1) :: scan W n (m + 2) (C >>> W) else scan W n (m + 2) (C >>> W)) := rfl

theorem mem_scan (W : ℕ) : ∀ n y C, 1 ≤ y → ∀ i < n, C.testBit (W * i) = true →
    y + i ∈ scan W n y C := by
  intro n
  induction n with
  | zero => intro y C _ i hi; omega
  | succ n ih =>
    intro y C hy i hi hbit
    obtain ⟨m, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
    rw [scan_succ]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have h1 : C % 2 = 1 := by
        rw [Nat.mul_zero, Nat.testBit_zero] at hbit
        simpa using hbit
      have h2 : Nat.beq (C % 2) 1 = true := by rw [h1]; rfl
      rw [h2]
      simp
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h2 : (C >>> W).testBit (W * i') = true := by
        rw [Nat.testBit_shiftRight, ← hbit]
        congr 1
        ring
      have h3 := ih (m + 2) (C >>> W) (by omega) i' (by omega) h2
      have e : m + 1 + (i' + 1) = m + 2 + i' := by omega
      rw [e]
      cases Nat.beq (C % 2) 1
      · exact h3
      · exact List.mem_cons_of_mem _ h3

theorem slotsL_cons (S v : ℕ) (vs : List ℕ) : slotsL S (v :: vs) = v + 2 ^ S * slotsL S vs := rfl

theorem slotsL_lt (S : ℕ) : ∀ l : List ℕ, (∀ v ∈ l, v < 2 ^ S) → slotsL S l < 2 ^ (S * l.length) := by
  intro l
  induction l with
  | nil => intro _; exact Nat.one_pos
  | cons v vs ih =>
    intro h
    have h1 := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have h2 : v < 2 ^ S := h v (List.mem_cons_self ..)
    have h3 : 2 ^ (S * (vs.length + 1)) = 2 ^ S * 2 ^ (S * vs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slotsL_cons, List.length_cons, h3]
    calc v + 2 ^ S * slotsL S vs < 2 ^ S + 2 ^ S * slotsL S vs := Nat.add_lt_add_right h2 _
      _ = 2 ^ S * (slotsL S vs + 1) := by ring
      _ ≤ 2 ^ S * 2 ^ (S * vs.length) := Nat.mul_le_mul_left _ h1

theorem testBit_slotsL (S : ℕ) : ∀ (l : List ℕ), (∀ v ∈ l, v < 2 ^ S) → ∀ j r, j < l.length →
    r < S → (slotsL S l).testBit (S * j + r) = (l.getD j 0).testBit r := by
  intro l
  induction l with
  | nil => intro _ j r hj; simp at hj
  | cons v vs ih =>
    intro h j r hj hr
    have h2 : v < 2 ^ S := h v (List.mem_cons_self ..)
    rw [slotsL_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ h2]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [Nat.mul_zero, Nat.zero_add, if_pos hr]
      rfl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e : S * (j' + 1) + r - S = S * j' + r := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hge : ¬ S * (j' + 1) + r < S := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [if_neg hge, e, ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) j' r
        (by simpa using hj) hr]
      rfl

theorem and_pow_eq_zero_iff (F x : ℕ) : F &&& 2 ^ x = 0 ↔ F.testBit x = false := by
  constructor
  · intro h
    have := congrArg (fun z => z.testBit x) h
    simpa using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : x = j
    · subst hj; simp [h]
    · simp [hj]

theorem iter_cons (sub : ℕ → ℕ → Bool) (x : ℕ) (xs : List ℕ) (F : ℕ) :
    iter sub (x :: xs) F = (bif Nat.beq (Nat.land F (Nat.pow 2 x)) 0 then
      (bif sub x F then iter sub xs (Nat.lor F (Nat.pow 2 x)) else false) else iter sub xs F) := rfl

/-- `iter` reaches the first entry of `l` with the property `P`, with a set `F'` that still avoids
`P`. -/
theorem iter_sound {sub : ℕ → ℕ → Bool} {P : ℕ → Prop} : ∀ (l : List ℕ) (F : ℕ),
    iter sub l F = true → (∃ x ∈ l, P x) → (∀ x, P x → F.testBit x = false) →
    ∃ x F', P x ∧ sub x F' = true ∧ ∀ z, P z → F'.testBit z = false := by
  intro l
  induction l with
  | nil =>
    intro F _ hex
    obtain ⟨x, hx, _⟩ := hex
    simp at hx
  | cons x xs ih =>
    intro F h hex hF
    rw [iter_cons] at h
    by_cases hx : F.testBit x = true
    · have hb : Nat.beq (Nat.land F (Nat.pow 2 x)) 0 = false := by
        apply beq_zero_false
        intro h0
        have := (and_pow_eq_zero_iff F x).1 h0
        rw [this] at hx
        cases hx
      rw [hb, cond_false] at h
      have hnP : ¬ P x := fun hp => by rw [hF x hp] at hx; cases hx
      obtain ⟨z, hz, hPz⟩ := hex
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact absurd hPz hnP
      · exact ih F h ⟨z, hz', hPz⟩ hF
    · have hx' : F.testBit x = false := by simpa using hx
      have hb : Nat.beq (Nat.land F (Nat.pow 2 x)) 0 = true := by
        have h0 : F &&& 2 ^ x = 0 := (and_pow_eq_zero_iff F x).2 hx'
        show Nat.beq (F &&& 2 ^ x) 0 = true
        rw [h0]
        rfl
      rw [hb, cond_true] at h
      cases hs : sub x F with
      | false => rw [hs] at h; cases h
      | true =>
        rw [hs, cond_true] at h
        by_cases hP : P x
        · exact ⟨x, F, hP, hs, hF⟩
        · obtain ⟨z, hz, hPz⟩ := hex
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact absurd hPz hP
          · refine ih _ h ⟨z, hz', hPz⟩ (fun w hw => ?_)
            show (F ||| 2 ^ x).testBit w = false
            rw [Nat.testBit_or, hF w hw, Nat.testBit_two_pow]
            have : x ≠ w := fun e => hP (e ▸ hw)
            simp [this]

/- ## Soundness of the search -/

/-- The speed `y` is at distance at least `1/11` from `0` at the time `s / p`. -/
def In (p s y : ℕ) : Prop := p ≤ 11 * (s * y % p) ∧ 11 * (s * y % p) ≤ 10 * p

/-- One time `s / p` works for every speed of the list. -/
def Goal (p : ℕ) (ys : List ℕ) : Prop := ∃ s, ∀ y ∈ ys, In p s y

theorem Goal_perm {p : ℕ} {l l' : List ℕ} (h : l.Perm l') (hg : Goal p l) : Goal p l' := by
  obtain ⟨s, hs⟩ := hg
  exact ⟨s, fun y hy => hs y (h.mem_iff.mpr hy)⟩

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 11 * (s * a % p) ∧ 11 * (s * a % p) ≤ 10 * p := by
  show (Nat.ble p (11 * (s * a % p)) && Nat.ble (11 * (s * a % p)) (10 * p)) = true ↔ _
  simp [Nat.ble_eq]

theorem good_In {p a s y : ℕ} (h : good p a s = true) (hy : y % p = a) : In p s y := by
  obtain ⟨h1, h2⟩ := good_iff.mp h
  have e2 : s * y % p = s * a % p := by rw [← hy, Nat.mul_mod_mod]
  unfold In
  rw [e2]
  exact ⟨h1, h2⟩

theorem dd_def (p : ℕ) : dd p = p / 2 - (p - 1) / 11 := rfl

theorem R_def (p a : ℕ) : R p a = bitsR (good p a) (p / 2 + 1) >>> ((p - 1) / 11 + 1) := rfl

theorem testBit_R (p a r : ℕ) : (R p a).testBit r =
    (decide ((p - 1) / 11 + 1 + r < p / 2 + 1) && good p a ((p - 1) / 11 + 1 + r)) := by
  rw [R_def, Nat.testBit_shiftRight, testBit_bitsR]

theorem R_lt (p a : ℕ) : R p a < 2 ^ dd p := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_R]
  have : ¬ ((p - 1) / 11 + 1 + i < p / 2 + 1) := by rw [dd_def] at hi; omega
  simp [this]

theorem R_lt' (p a : ℕ) : R p a < 2 ^ (dd p + 1) :=
  lt_trans (R_lt p a) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

theorem good_of_R {p a r : ℕ} (h : (R p a).testBit r = true) :
    good p a ((p - 1) / 11 + 1 + r) = true := by
  rw [testBit_R, Bool.and_eq_true] at h
  exact h.2

theorem RALL_def (p : ℕ) : RALL p = slotsR (dd p + 1) (fun i => R p (i + 1)) (p / 2) := rfl

theorem testBit_RALL (p i r : ℕ) (hi : i < p / 2) (hr : r < dd p + 1) :
    (RALL p).testBit ((dd p + 1) * i + r) = (R p (i + 1)).testBit r := by
  rw [RALL_def]
  exact testBit_slotsR (fun a _ => R_lt' p (a + 1)) i r hi hr

theorem RALL_lt (p : ℕ) : RALL p < 2 ^ ((dd p + 1) * (p / 2)) := by
  rw [RALL_def]
  exact slotsR_lt (fun a _ => R_lt' p (a + 1))

theorem REPH_def (p : ℕ) : REPH p = rep (dd p + 1) (p / 2) := rfl

theorem cl_def (p v : ℕ) :
    cl p v = scan (dd p + 1) (p / 2) 1 (REPH p ^^^ ((RALL p / v) &&& REPH p)) := rfl

theorem mem_cl {p r x : ℕ} (hr : r < dd p) (hx1 : 1 ≤ x) (hxh : x ≤ p / 2)
    (hbad : (R p x).testBit r = false) : x ∈ cl p (2 ^ r) := by
  rw [cl_def]
  have hrep : (REPH p).testBit ((dd p + 1) * (x - 1)) = true := by
    have h1 := testBit_mul_rep (W := dd p + 1) (n := p / 2) (c := 1) (Nat.succ_pos _)
      (Nat.one_lt_two_pow (by omega)) (x - 1) 0 (by omega) (Nat.succ_pos _)
    rw [Nat.one_mul] at h1
    rw [REPH_def]
    exact h1
  have hrall : (RALL p / 2 ^ r).testBit ((dd p + 1) * (x - 1)) = false := by
    rw [Nat.testBit_div_two_pow, testBit_RALL p (x - 1) r (by omega) (by omega),
      show x - 1 + 1 = x by omega]
    exact hbad
  have h := mem_scan (dd p + 1) (p / 2) 1 (REPH p ^^^ ((RALL p / 2 ^ r) &&& REPH p)) le_rfl (x - 1)
    (by omega) (by rw [Nat.testBit_xor, Nat.testBit_and, hrep, hrall]; rfl)
  rwa [show 1 + (x - 1) = x by omega] at h

/-- A set guard bit after the addition gives a common bit of `U` and of block `b` of `P`. -/
theorem block_nz {D n U P : ℕ} (hU : U < 2 ^ D) {b : ℕ} (hb : b < n)
    (h : (((U * rep (D + 1) n) &&& P) + rep (D + 1) n * (2 ^ D - 1)).testBit ((D + 1) * b + D) = true) :
    ∃ r < D, U.testBit r = true ∧ P.testBit ((D + 1) * b + r) = true := by
  have hU' : U < 2 ^ (D + 1) :=
    lt_trans hU (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  have hX : (U * rep (D + 1) n) &&& P < 2 ^ ((D + 1) * n) :=
    lt_of_le_of_lt Nat.and_le_left (mul_rep_lt (Nat.succ_pos D) hU')
  have hg : ∀ b' < n, ((U * rep (D + 1) n) &&& P).testBit ((D + 1) * b' + D) = false := by
    intro b' hb'
    rw [Nat.testBit_and, testBit_mul_rep (Nat.succ_pos D) hU' b' D hb' (Nat.lt_succ_self D),
      Nat.testBit_lt_two_pow hU]
    rfl
  obtain ⟨r, hr, hbit⟩ := nz_block hX hg hb h
  rw [Nat.testBit_and, testBit_mul_rep (Nat.succ_pos D) hU' b r hb (by omega),
    Bool.and_eq_true] at hbit
  exact ⟨r, hr, hbit.1, hbit.2⟩

theorem PT_def (p v : ℕ) :
    PT p v = slotsL ((dd p + 1) * (p / 2)) ((cl p v).map (rowvec p)) := rfl
theorem rowvec_def (p x : ℕ) : rowvec p x = (R p x * REPH p) &&& RALL p := rfl
theorem REPv_def (p v : ℕ) : REPv p v = rep (dd p + 1) ((cl p v).length * (p / 2)) := rfl
theorem ONESv_def (p v : ℕ) : ONESv p v = REPv p v * (2 ^ dd p - 1) := rfl
theorem GUARDv_def (p v : ℕ) : GUARDv p v = REPv p v * 2 ^ dd p := rfl

theorem testBit_rowvec (p x i r : ℕ) (hi : i < p / 2) (hr : r < dd p + 1) :
    (rowvec p x).testBit ((dd p + 1) * i + r) = ((R p x).testBit r && (R p (i + 1)).testBit r) := by
  rw [rowvec_def, Nat.testBit_and, REPH_def,
    testBit_mul_rep (Nat.succ_pos _) (R_lt' p x) i r hi hr, testBit_RALL p i r hi hr]

theorem rowvec_lt (p x : ℕ) : rowvec p x < 2 ^ ((dd p + 1) * (p / 2)) :=
  lt_of_le_of_lt Nat.and_le_right (RALL_lt p)

/-- The pair test: if no block is zero, every pair `(x, i + 1)` with `x` in the list shares a time
with `U`. -/
theorem fast_sound {p v U : ℕ} (hU : U < 2 ^ dd p)
    (h : Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p v)) (PT p v)) (ONESv p v))
      (GUARDv p v)) (GUARDv p v) = true) :
    ∀ x ∈ cl p v, ∀ i < p / 2, ∃ r < dd p, U.testBit r = true ∧ (R p x).testBit r = true ∧
      (R p (i + 1)).testBit r = true := by
  intro x hx i hi
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
  have heq : (((U * REPv p v) &&& PT p v) + ONESv p v) &&& GUARDv p v = GUARDv p v :=
    Nat.eq_of_beq_eq_true h
  have hb : j * (p / 2) + i < (cl p v).length * (p / 2) := by
    have h1 : (j + 1) * (p / 2) ≤ (cl p v).length * (p / 2) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hbit := congrArg (fun z => z.testBit ((dd p + 1) * (j * (p / 2) + i) + dd p)) heq
  simp only [Nat.testBit_and] at hbit
  have hG : (GUARDv p v).testBit ((dd p + 1) * (j * (p / 2) + i) + dd p) = true := by
    rw [GUARDv_def, REPv_def]
    exact testBit_guard hb
  rw [hG, Bool.and_true, ONESv_def, REPv_def] at hbit
  obtain ⟨r, hr, hUr, hPr⟩ := block_nz hU hb hbit
  refine ⟨r, hr, hUr, ?_⟩
  have e : (dd p + 1) * (j * (p / 2) + i) + r =
      (dd p + 1) * (p / 2) * j + ((dd p + 1) * i + r) := by ring
  have hlt : (dd p + 1) * i + r < (dd p + 1) * (p / 2) := by
    have h1 : (dd p + 1) * (i + 1) ≤ (dd p + 1) * (p / 2) := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  have hjm : j < ((cl p v).map (rowvec p)).length := by simpa using hj
  rw [e, PT_def, testBit_slotsL _ _ (by
      intro w hw
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
      exact rowvec_lt p z) j _ hjm hlt,
    List.getD_eq_getElem _ _ hjm, List.getElem_map, hjx, testBit_rowvec p x i r hi (by omega),
    Bool.and_eq_true] at hPr
  exact hPr


/-- `sub` settles every tuple made of the chosen speeds `yc` (all good at every time of `U`) and
`k` more speeds whose residues lie outside `F`. -/
def Sound (p k : ℕ) (sub : ℕ → ℕ → Bool) : Prop :=
  ∀ (U F : ℕ), sub U F = true → ∀ yc yr : List ℕ, yr.length = k →
    (∀ y ∈ yr, 1 ≤ y % p ∧ y % p ≤ p / 2 ∧ F.testBit (y % p) = false) → U < 2 ^ dd p →
    (∀ r, U.testBit r = true → ∀ y ∈ yc, good p (y % p) ((p - 1) / 11 + 1 + r) = true) →
    Goal p (yc ++ yr)

theorem witness {p r : ℕ} {l : List ℕ}
    (h : ∀ y ∈ l, good p (y % p) ((p - 1) / 11 + 1 + r) = true) : Goal p l :=
  ⟨(p - 1) / 11 + 1 + r, fun y hy => good_In (h y hy) rfl⟩

theorem lowbit_rec {D U : ℕ} {F : ℕ → Bool} (hU : U < 2 ^ D)
    (h : (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => F (Nat.succ m)) (Nat.gcd U (2 ^ D))) = true) :
    ∃ r < D, U.testBit r = true ∧ F (2 ^ r) = true := by
  have hU0 : U ≠ 0 := by
    rintro rfl
    cases h
  rw [beq_zero_false hU0, cond_false] at h
  obtain ⟨r, hr, hg, hbit⟩ := lowbit hU0 hU
  rw [hg] at h
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ r = m + 1 := ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩
  rw [hm] at h
  exact ⟨r, hr, hbit, by rw [hm]; exact h⟩

theorem node4_def (p : ℕ) (U F : ℕ) : node4 p U F =
    (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => (fun v => Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p v)) (PT p v))
          (ONESv p v)) (GUARDv p v)) (GUARDv p v)) (Nat.succ m)) (Nat.gcd U (2 ^ dd p))) := rfl

theorem node4_sound {p : ℕ} : Sound p 2 (node4 p) := by
  intro U F h yc yr hlen hyr hU hgood
  rw [node4_def] at h
  obtain ⟨r, hr, hUr, h⟩ := lowbit_rec (F := fun v => Nat.beq (Nat.land (Nat.add (Nat.land
    (Nat.mul U (REPv p v)) (PT p v)) (ONESv p v)) (GUARDv p v)) (GUARDv p v)) hU h
  obtain ⟨y1, y2, rfl⟩ := List.length_eq_two.mp hlen
  have hy1 := hyr y1 (by simp)
  have hy2 := hyr y2 (by simp)
  -- a time that is good for the chosen speeds and for both remaining ones
  have fin : ∀ ya yb r', U.testBit r' = true → (R p (ya % p)).testBit r' = true →
      (R p (yb % p)).testBit r' = true → Goal p (yc ++ [ya, yb]) := by
    intro ya yb r' h0 h1 h2
    apply witness (r := r')
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hgood r' h0 y hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact good_of_R h1
      · exact good_of_R h2
  -- the case of a speed `ya` whose residue is bad at the time `r`
  have key : ∀ ya yb, 1 ≤ ya % p → ya % p ≤ p / 2 → 1 ≤ yb % p → yb % p ≤ p / 2 →
      (R p (ya % p)).testBit r = false → Goal p (yc ++ [ya, yb]) := by
    intro ya yb ha1 ha2 hb1 hb2 hbad
    have hmem : ya % p ∈ cl p (2 ^ r) := mem_cl hr ha1 ha2 hbad
    obtain ⟨r', _, h0, h1, h2⟩ := fast_sound hU h (ya % p) hmem (yb % p - 1) (by omega)
    rw [show yb % p - 1 + 1 = yb % p by omega] at h2
    exact fin ya yb r' h0 h1 h2
  by_cases hb1 : (R p (y1 % p)).testBit r = true
  · by_cases hb2 : (R p (y2 % p)).testBit r = true
    · exact fin y1 y2 r hUr hb1 hb2
    · refine Goal_perm ?_ (key y2 y1 hy2.1 hy2.2.1 hy1.1 hy1.2.1 (by simpa using hb2))
      exact (List.Perm.swap y1 y2 []).append_left yc
  · exact key y1 y2 hy1.1 hy1.2.1 hy2.1 hy2.2.1 (by simpa using hb1)

theorem node_def (p : ℕ) (sub : ℕ → ℕ → Bool) (U F : ℕ) :
    node p sub U F = (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => (fun v => iter (fun x F => sub (Nat.land U (R p x)) F) (cl p v) F)
        (Nat.succ m)) (Nat.gcd U (2 ^ dd p))) := rfl

theorem node_sound {p k : ℕ} {sub : ℕ → ℕ → Bool} (hs : Sound p k sub) :
    Sound p (k + 1) (node p sub) := by
  intro U F h yc yr hlen hyr hU hgood
  rw [node_def] at h
  obtain ⟨r, hr, hUr, h⟩ := lowbit_rec
    (F := fun v => iter (fun x F => sub (Nat.land U (R p x)) F) (cl p v) F) hU h
  by_cases hall : ∀ y ∈ yr, (R p (y % p)).testBit r = true
  · apply witness (r := r)
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hgood r hUr y hy
    · exact good_of_R (hall y hy)
  · obtain ⟨yb, hall⟩ := not_forall.mp hall
    obtain ⟨hyb, hbad⟩ := Classical.not_imp.mp hall
    have hbad' : (R p (yb % p)).testBit r = false := by simpa using hbad
    obtain ⟨x, F', ⟨y, hy, hyx⟩, hsub, hF'⟩ := iter_sound (P := fun x => ∃ y ∈ yr, y % p = x) _ F h
      ⟨yb % p, mem_cl hr (hyr yb hyb).1 (hyr yb hyb).2.1 hbad', yb, hyb, rfl⟩
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := hx; exact (hyr y hy).2.2)
    subst hyx
    have hG := hs (U &&& R p (y % p)) F' hsub (y :: yc) (yr.erase y)
      (by rw [List.length_erase_of_mem hy, hlen]; rfl)
      (fun y' hy' => ⟨(hyr y' (List.mem_of_mem_erase hy')).1, (hyr y' (List.mem_of_mem_erase hy')).2.1,
        hF' _ ⟨y', List.mem_of_mem_erase hy', rfl⟩⟩)
      (lt_of_le_of_lt Nat.and_le_left hU)
      (fun r' hr' y' hy' => by
        rw [Nat.testBit_and, Bool.and_eq_true] at hr'
        rcases List.mem_cons.mp hy' with rfl | hy'
        · exact good_of_R hr'.2
        · exact hgood r' hr'.1 y' hy')
    exact Goal_perm ((List.perm_middle (a := y) (l₁ := yc) (l₂ := yr.erase y)).symm.trans
      ((List.perm_cons_erase hy).symm.append_left yc)) hG

theorem rootLoop_succ (p lo n c m F : ℕ) : rootLoop p lo n (c + 1) (m + 1) F =
    (bif Nat.beq (R p (m + 1) % 2) 1 then rootLoop p lo n c (m + 2) F
     else bif Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n) then
       (bif node1 p (R p 1 &&& R p (m + 1)) F then
         rootLoop p lo n c (m + 2) (F ||| 2 ^ (m + 1)) else false)
     else rootLoop p lo n c (m + 2) (F ||| 2 ^ (m + 1))) := rfl

theorem mod_two_of_testBit_zero {x : ℕ} (b : Bool) (h : x.testBit 0 = b) :
    Nat.beq (x % 2) 1 = b := by
  rw [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h0
  · have hb : b = false := by rw [← h, h0]; rfl
    rw [h0, hb]; rfl
  · have hb : b = true := by rw [← h, h0]; rfl
    rw [h0, hb]; rfl

theorem rootLoop_sound {p lo n : ℕ} (hS : Sound p 5 (node1 p)) (y0 : ℕ) (ys : List ℕ)
    (hy0 : y0 % p = 1) (hlen : ys.length = 6) (hys : ∀ y ∈ ys, 1 ≤ y % p ∧ y % p ≤ p / 2)
    (hR1 : (R p 1).testBit 0 = true)
    (hrange : ∀ y ∈ ys, (R p (y % p)).testBit 0 = false →
      (∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → y % p ≤ y' % p) →
      lo ≤ y % p ∧ y % p < lo + n) :
    ∀ c x F, rootLoop p lo n c x F = true → 1 ≤ x → x + c = p / 2 + 1 →
      (∀ y ∈ ys, F.testBit (y % p) = false) →
      (∀ y ∈ ys, (R p (y % p)).testBit 0 = false → x ≤ y % p) → Goal p (y0 :: ys) := by
  intro c
  induction c with
  | zero =>
    intro x F _ hx hxc _ hmin
    apply witness (r := 0)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hy0]; exact good_of_R hR1
    · apply good_of_R
      by_contra hb
      have h1 := hmin y hy (by simpa using hb)
      have h2 := (hys y hy).2
      omega
  | succ c ih =>
    intro x F h hx hxc hF hmin
    obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
    rw [rootLoop_succ] at h
    by_cases hodd : (R p (m + 1)).testBit 0 = true
    · rw [mod_two_of_testBit_zero true hodd, cond_true] at h
      exact ih (m + 2) F h (by omega) (by omega) hF (fun y hy hbad => by
        have h1 := hmin y hy hbad
        rcases Nat.eq_or_lt_of_le h1 with h2 | h2
        · rw [← h2, hodd] at hbad; cases hbad
        · omega)
    · have hev : (R p (m + 1)).testBit 0 = false := by simpa using hodd
      rw [mod_two_of_testBit_zero false hev, cond_false] at h
      by_cases hex : ∃ y ∈ ys, y % p = m + 1
      · obtain ⟨y, hy, hyx⟩ := hex
        have hbady : (R p (y % p)).testBit 0 = false := by rw [hyx]; exact hev
        have hr := hrange y hy hbady (fun y' hy' hb' => by rw [hyx]; exact hmin y' hy' hb')
        rw [hyx] at hr
        have hb2 : (Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n)) = true := by
          rw [Bool.and_eq_true]
          exact ⟨Nat.ble_eq.mpr hr.1, Nat.ble_eq.mpr hr.2⟩
        rw [hb2, cond_true] at h
        cases hnode : node1 p (R p 1 &&& R p (m + 1)) F with
        | false => rw [hnode] at h; cases h
        | true =>
          have hG := hS (R p 1 &&& R p (m + 1)) F hnode [y, y0] (ys.erase y)
            (by rw [List.length_erase_of_mem hy, hlen])
            (fun y' hy' => ⟨(hys y' (List.mem_of_mem_erase hy')).1,
              (hys y' (List.mem_of_mem_erase hy')).2, hF y' (List.mem_of_mem_erase hy')⟩)
            (lt_of_le_of_lt Nat.and_le_left (R_lt p 1))
            (fun r hr y' hy' => by
              rw [Nat.testBit_and, Bool.and_eq_true] at hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
              rcases hy' with rfl | rfl
              · rw [hyx]; exact good_of_R hr.2
              · rw [hy0]; exact good_of_R hr.1)
          exact Goal_perm ((List.Perm.swap y0 y (ys.erase y)).trans
            ((List.perm_cons_erase hy).symm.cons y0)) hG
      · have hex : ∀ y ∈ ys, y % p ≠ m + 1 := fun y hy e => hex ⟨y, hy, e⟩
        have hrest : rootLoop p lo n c (m + 2) (F ||| 2 ^ (m + 1)) = true := by
          cases hb2 : (Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n)) with
          | false => rw [hb2, cond_false] at h; exact h
          | true =>
            rw [hb2, cond_true] at h
            cases hnode : node1 p (R p 1 &&& R p (m + 1)) F with
            | false => rw [hnode] at h; cases h
            | true => rw [hnode, cond_true] at h; exact h
        exact ih (m + 2) _ hrest (by omega) (by omega)
          (fun y hy => by
            rw [Nat.testBit_or, hF y hy, Nat.testBit_two_pow]
            have : m + 1 ≠ y % p := fun e => hex y hy e.symm
            simp [this])
          (fun y hy hbad => by
            have h1 := hmin y hy hbad
            have h2 := hex y hy
            omega)

theorem root_def (p lo n : ℕ) :
    root p lo n = (Nat.beq (R p 1 % 2) 1 && rootLoop p lo n (p / 2) 1 0) := rfl

/-- The sieve for the prime `p`: seven residues in `[1, p/2]`, one of them `1`. -/
def Sieve (p : ℕ) : Prop :=
  ∀ (y0 : ℕ) (ys : List ℕ), y0 % p = 1 → ys.length = 6 →
    (∀ y ∈ ys, 1 ≤ y % p ∧ y % p ≤ p / 2) → Goal p (y0 :: ys)

theorem sieve_of_cover {p : ℕ} (hp : 11 ≤ p)
    (hc : ∀ x, 1 ≤ x → x ≤ p / 2 → ∃ lo n, lo ≤ x ∧ x < lo + n ∧ root p lo n = true) :
    Sieve p := by
  intro y0 ys hy0 hlen hys
  have hS : Sound p 5 (node1 p) := node_sound (node_sound (node_sound node4_sound))
  have fin : ∀ lo n, root p lo n = true →
      (∀ y ∈ ys, (R p (y % p)).testBit 0 = false →
        (∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → y % p ≤ y' % p) →
        lo ≤ y % p ∧ y % p < lo + n) → Goal p (y0 :: ys) := by
    intro lo n hroot hrange
    rw [root_def, Bool.and_eq_true] at hroot
    have hR1 : (R p 1).testBit 0 = true := by
      rw [Nat.testBit_zero, Nat.eq_of_beq_eq_true hroot.1]
      rfl
    exact rootLoop_sound hS y0 ys hy0 hlen hys hR1 hrange (p / 2) 1 0 hroot.2 le_rfl (by omega)
      (fun _ _ => Nat.zero_testBit _) (fun y' hy' _ => (hys y' hy').1)
  by_cases hex : ∃ x, ∃ y ∈ ys, (R p (y % p)).testBit 0 = false ∧ y % p = x
  · classical
    obtain ⟨y, hy, hbad, hyx⟩ := Nat.find_spec hex
    have hmin : ∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → Nat.find hex ≤ y' % p :=
      fun y' hy' hb' => Nat.find_min' hex ⟨y', hy', hb', rfl⟩
    obtain ⟨lo, n, hlo, hhi, hroot⟩ := hc (Nat.find hex) (by rw [← hyx]; exact (hys y hy).1)
      (by rw [← hyx]; exact (hys y hy).2)
    refine fin lo n hroot (fun y' hy' hb' hmin' => ?_)
    have h1 := hmin y' hy' hb'
    have h2 := hmin' y hy hbad
    rw [hyx] at h2
    have h3 : y' % p = Nat.find hex := le_antisymm h2 h1
    rw [h3]
    exact ⟨hlo, hhi⟩
  · obtain ⟨lo, n, _, _, hroot⟩ := hc 1 le_rfl (by omega)
    refine fin lo n hroot (fun y' hy' hb' _ => ?_)
    exact absurd ⟨y' % p, y', hy', hb', rfl⟩ hex

/- ## From the sieve to a time for the speeds -/

theorem dist_ge (x : ℝ) (n : ℤ) (f : ℝ) (hx : x = n + f) (h1 : 1 / 11 ≤ f) (h2 : f ≤ 10 / 11) :
    (1 : ℝ) / 11 ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hx]
  generalize round ((n : ℝ) + f) = m
  rcases le_or_gt (m - n) 0 with h | h
  · have h' : ((m : ℝ) - n) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - n := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

/-- A residue `s x mod p` in `[p/11, 10p/11]` makes `s / p` a good time for the speed `x`. -/
theorem lonely {p s x : ℕ} (hp : 0 < p) (h : In p s x) :
    (1 : ℝ) / 11 ≤ dist ((((s : ℝ) / (p : ℝ)) * (x : ℝ) : ℝ) : UnitAddCircle) 0 := by
  obtain ⟨h1, h2⟩ := h
  have hN : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hdm : ((s : ℝ) * x) = (p : ℝ) * ((s * x / p : ℕ) : ℝ) + ((s * x % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (s * x) p).symm
  have h1' : (p : ℝ) ≤ 11 * ((s * x % p : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : 11 * ((s * x % p : ℕ) : ℝ) ≤ 10 * (p : ℝ) := by exact_mod_cast h2
  refine dist_ge _ ((s * x / p : ℕ) : ℤ) (((s * x % p : ℕ) : ℝ) / (p : ℝ)) ?_ ?_ ?_
  · rw [Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN]
    linarith
  · rw [div_le_iff₀ hN]
    linarith

theorem sum_eq_mul {N a b k : ℕ} (hk : a + b = N * k) (ha : 0 < a) (ha' : a < N)
    (hb : b < N) : a + b = N := by
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 1 with h0 | h0
    · have : k = 0 := by omega
      subst this
      omega
    · rcases Nat.lt_or_ge k 2 with h3 | h3
      · omega
      · have : N * 2 ≤ N * k := Nat.mul_le_mul_left _ h3
        omega
  subst hk1
  omega

theorem In_neg {p s m : ℕ} (hp : 0 < p) (h : In p s ((p - 1) * m)) : In p s m := by
  obtain ⟨h1, h2⟩ := h
  have hsum : (s * ((p - 1) * m) + s * m) % p = 0 := by
    have h8 : p - 1 + 1 = p := by omega
    have e : s * ((p - 1) * m) + s * m = p * (s * m) := by
      calc s * ((p - 1) * m) + s * m = (p - 1 + 1) * (s * m) := by ring
        _ = p * (s * m) := by rw [h8]
    rw [e]
    exact Nat.mul_mod_right _ _
  have hb := Nat.mod_lt (s * m) hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have h3 := sum_eq_mul hk (by omega) (by omega) hb
  unfold In
  omega

theorem neg_mod {p m : ℕ} (hp : 0 < p) (hm : m % p ≠ 0) :
    ((p - 1) * m) % p = p - m % p := by
  have hsum : ((p - 1) * m + m) % p = 0 := by
    have h8 : p - 1 + 1 = p := by omega
    have e : (p - 1) * m + m = p * m := by
      calc (p - 1) * m + m = (p - 1 + 1) * m := by ring
        _ = p * m := by rw [h8]
    rw [e]
    exact Nat.mul_mod_right _ _
  have h1 := Nat.mod_lt ((p - 1) * m) hp
  have h2 := Nat.mod_lt m hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have h3 := sum_eq_mul (by rw [Nat.add_comm]; exact hk) (by omega) h2 h1
  omega

/-- Scaling by a unit mod `p` and folding signs reduce speeds not divisible by `p` to the sieve. -/
theorem norm_prime {p : ℕ} (hP : p.Prime) (hS : Sieve p) (w : Fin 7 → ℕ)
    (hnd : ∀ i, ¬ p ∣ w i) : ∃ s, ∀ i, In p s (w i) := by
  have hp0 : 0 < p := hP.pos
  have hp2 : 2 ≤ p := hP.two_le
  obtain ⟨u, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hP).mpr (hnd 0)).symm hP.one_lt
  have hb0 : u * w 0 % p = 1 := by rw [Nat.mul_comm]; exact hv
  have hpu : ¬ p ∣ u := fun h => by
    have : u * w 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
    omega
  have hbne : ∀ i, u * w i % p ≠ 0 := fun i h =>
    (Nat.Prime.not_dvd_mul hP hpu (hnd i)) (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨z, hzdef⟩ : ∃ z : Fin 7 → ℕ, z = fun i =>
      if u * w i % p ≤ p / 2 then u * w i else (p - 1) * (u * w i) := ⟨_, rfl⟩
  have hz : ∀ i, 1 ≤ z i % p ∧ z i % p ≤ p / 2 ∧ (∀ s, In p s (z i) → In p (s * u) (w i)) := by
    intro i
    have hlt := Nat.mod_lt (u * w i) hp0
    have hne := hbne i
    by_cases hc : u * w i % p ≤ p / 2
    · have hzi : z i = u * w i := by rw [hzdef]; exact if_pos hc
      rw [hzi]
      refine ⟨by omega, hc, ?_⟩
      intro s hs
      unfold In at hs ⊢
      rw [Nat.mul_assoc]
      exact hs
    · have hzi : z i = (p - 1) * (u * w i) := by rw [hzdef]; exact if_neg hc
      rw [hzi]
      have hm := neg_mod hp0 hne
      refine ⟨by rw [hm]; omega, by rw [hm]; omega, ?_⟩
      intro s hs
      have h3 := In_neg hp0 hs
      unfold In at h3 ⊢
      rw [Nat.mul_assoc]
      exact h3
  have hz0 : z 0 % p = 1 := by
    have : z 0 = u * w 0 := by rw [hzdef]; exact if_pos (by rw [hb0]; omega)
    rw [this]
    exact hb0
  have hG := hS (z 0) (List.ofFn (fun i : Fin 6 => z i.succ)) hz0 (by simp) (fun y hy => by
    have hy' : ∃ i : Fin 6, z i.succ = y := by
      rw [List.mem_ofFn] at hy
      exact hy
    obtain ⟨i, rfl⟩ := hy'
    exact ⟨(hz _).1, (hz _).2.1⟩)
  have hlist : z 0 :: List.ofFn (fun i : Fin 6 => z i.succ) = List.ofFn z :=
    (List.ofFn_succ (f := z)).symm
  rw [hlist] at hG
  have hmem : ∀ i, z i ∈ List.ofFn z := fun i => by
    rw [List.mem_ofFn]
    exact ⟨i, rfl⟩
  obtain ⟨s, hs⟩ := hG
  exact ⟨s * u, fun i => (hz i).2.2 s (hs (z i) (hmem i))⟩

theorem amgm7 (x : Fin 7 → ℝ) (hx : ∀ i, 0 ≤ x i) : ∏ i, x i ≤ ((∑ i, x i) / 7) ^ 7 := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin 7 => (1 : ℝ) / 7) x
    (fun _ _ => by norm_num) (by simp) (fun i _ => hx i)
  have h2 : ∑ i : Fin 7, (1 : ℝ) / 7 * x i = (∑ i, x i) / 7 := by
    rw [← Finset.mul_sum]
    ring
  rw [h2] at h
  have h3 : (∏ i, x i ^ ((1 : ℝ) / 7)) ^ 7 = ∏ i, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i)]
    norm_num
  rw [← h3]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hx i) _)) h 7

/- ## The product argument -/

/-- The primes of the sieve. -/
def PL : List ℕ := [31, 41, 43, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257]

theorem PL_prime : ∀ p ∈ PL, p.Prime := by
  intro p hp
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

/-- The step, from the sieves of all the primes of the list. -/
theorem main_of_sieves (hS : ∀ p ∈ PL, Sieve p) (z : Fin 7 → ℕ) (hpos : ∀ i, 0 < z i)
    (hsmall : ∀ d : ℕ, 2 ≤ d → d ≤ 11 → ∃ r : Fin 7, d ∣ z r)
    (h17 : ∃ r : Fin 7, 17 ∣ z r) (h19 : ∃ r : Fin 7, 19 ∣ z r)
    (hsum : 11 * Finset.sum ((Finset.univ : Finset (Fin 7)).powerset.erase {}) (fun T => T.gcd z) ≤
      55 ^ 9) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ r : Fin 7, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (11 : ℝ) := by
  by_contra hcon
  have key : ∀ p ∈ PL, ∃ i, p ∣ z i := by
    intro p hp
    by_contra hnd
    have hnd' : ∀ i, ¬ p ∣ z i := fun i h => hnd ⟨i, h⟩
    have hP := PL_prime p hp
    obtain ⟨s, hs⟩ := norm_prime hP (hS p hp) z hnd'
    refine hcon ⟨(s : ℝ) / (p : ℝ), by positivity, fun i => ?_⟩
    rw [ge_iff_le]
    exact lonely hP.pos (hs i)
  have hd : ∀ i, z i ∣ ∏ i, z i := fun i => Finset.dvd_prod_of_mem z (Finset.mem_univ i)
  have hdp : ∀ p ∈ PL, p ∣ ∏ i, z i := fun p hp => by
    obtain ⟨i, hi⟩ := key p hp
    exact hi.trans (hd i)
  obtain ⟨_, q8⟩ := hsmall 8 (by norm_num) (by norm_num)
  obtain ⟨_, q9⟩ := hsmall 9 (by norm_num) (by norm_num)
  obtain ⟨_, q5⟩ := hsmall 5 (by norm_num) (by norm_num)
  obtain ⟨_, q7⟩ := hsmall 7 (by norm_num) (by norm_num)
  obtain ⟨_, q11⟩ := hsmall 11 (by norm_num) (by norm_num)
  obtain ⟨_, q17⟩ := h17
  obtain ⟨_, q19⟩ := h19
  have d0 : 8 * 9 ∣ ∏ i, z i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (q8.trans (hd _)) (q9.trans (hd _))
  have d1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d0 (q5.trans (hd _))
  have d2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d1 (q7.trans (hd _))
  have d3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 (q11.trans (hd _))
  have d4 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 (q17.trans (hd _))
  have d5 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 (q19.trans (hd _))
  have d6 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d5 (hdp 31 (by decide))
  have d7 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d6 (hdp 41 (by decide))
  have d8 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d7 (hdp 43 (by decide))
  have d9 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d8 (hdp 53 (by decide))
  have d10 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d9 (hdp 59 (by decide))
  have d11 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d10 (hdp 61 (by decide))
  have d12 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d11 (hdp 67 (by decide))
  have d13 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d12 (hdp 71 (by decide))
  have d14 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d13 (hdp 73 (by decide))
  have d15 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d14 (hdp 79 (by decide))
  have d16 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d15 (hdp 83 (by decide))
  have d17 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d16 (hdp 89 (by decide))
  have d18 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d17 (hdp 97 (by decide))
  have d19 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d18 (hdp 101 (by decide))
  have d20 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d19 (hdp 103 (by decide))
  have d21 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d20 (hdp 107 (by decide))
  have d22 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d21 (hdp 109 (by decide))
  have d23 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d22 (hdp 113 (by decide))
  have d24 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d23 (hdp 127 (by decide))
  have d25 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d24 (hdp 131 (by decide))
  have d26 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d25 (hdp 137 (by decide))
  have d27 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d26 (hdp 139 (by decide))
  have d28 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d27 (hdp 149 (by decide))
  have d29 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d28 (hdp 151 (by decide))
  have d30 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d29 (hdp 157 (by decide))
  have d31 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d30 (hdp 163 (by decide))
  have d32 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d31 (hdp 167 (by decide))
  have d33 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d32 (hdp 173 (by decide))
  have d34 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d33 (hdp 179 (by decide))
  have d35 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d34 (hdp 181 (by decide))
  have d36 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d35 (hdp 191 (by decide))
  have d37 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d36 (hdp 193 (by decide))
  have d38 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d37 (hdp 197 (by decide))
  have d39 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d38 (hdp 199 (by decide))
  have d40 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d39 (hdp 211 (by decide))
  have d41 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d40 (hdp 223 (by decide))
  have d42 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d41 (hdp 227 (by decide))
  have d43 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d42 (hdp 229 (by decide))
  have d44 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d43 (hdp 233 (by decide))
  have d45 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d44 (hdp 239 (by decide))
  have d46 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d45 (hdp 241 (by decide))
  have d47 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d46 (hdp 251 (by decide))
  have d48 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d47 (hdp 257 (by decide))
  have hPpos : 0 < ∏ i, z i := Finset.prod_pos (fun i _ => hpos i)
  have hQ : 13144047113270249962796790597721958049423633526395301784525804672213141166923334138812912234474280 ≤ ∏ i, z i := by
    have h1 := Nat.le_of_dvd hPpos d48
    norm_num at h1
    exact h1
  have hSb : ∑ i, z i ≤ 418669689453125 := by
    have h1 : ∑ i : Fin 7, z i ≤
        Finset.sum ((Finset.univ : Finset (Fin 7)).powerset.erase {}) (fun T => T.gcd z) := by
      calc ∑ i : Fin 7, z i
          = ∑ T ∈ Finset.univ.image (fun i : Fin 7 => ({i} : Finset (Fin 7))), T.gcd z := by
            rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
            exact Finset.sum_congr rfl (fun i _ => by simp)
        _ ≤ _ := Finset.sum_le_sum_of_subset (by
            intro T hT
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hT
            simp)
    have h3 : (55 : ℕ) ^ 9 = 4605366583984375 := by norm_num
    rw [h3] at hsum
    omega
  have hA := amgm7 (fun i => (z i : ℝ)) (fun i => by positivity)
  have hQ' : (13144047113270249962796790597721958049423633526395301784525804672213141166923334138812912234474280 : ℝ) ≤ ∏ i, (z i : ℝ) := by exact_mod_cast hQ
  have hS' : ∑ i, (z i : ℝ) ≤ 418669689453125 := by exact_mod_cast hSb
  have hS0 : (0 : ℝ) ≤ ∑ i, (z i : ℝ) := Finset.sum_nonneg (fun i _ => by positivity)
  have hB : ((∑ i, (z i : ℝ)) / 7) ^ 7 ≤ ((418669689453125 : ℝ) / 7) ^ 7 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 7
  norm_num at hB
  linarith

/- ## The kernel checks -/

def c31_1 : PLift (root 31 1 15 = true) := ⟨by decide +kernel⟩
theorem s31 : Sieve 31 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 15, by omega, by omega, c31_1.down⟩)

def c41_1 : PLift (root 41 1 20 = true) := ⟨by decide +kernel⟩
theorem s41 : Sieve 41 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 20, by omega, by omega, c41_1.down⟩)

def c43_1 : PLift (root 43 1 21 = true) := ⟨by decide +kernel⟩
theorem s43 : Sieve 43 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 21, by omega, by omega, c43_1.down⟩)

def c53_1 : PLift (root 53 1 26 = true) := ⟨by decide +kernel⟩
theorem s53 : Sieve 53 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 26, by omega, by omega, c53_1.down⟩)

def c59_1 : PLift (root 59 1 29 = true) := ⟨by decide +kernel⟩
theorem s59 : Sieve 59 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 29, by omega, by omega, c59_1.down⟩)

def c61_1 : PLift (root 61 1 30 = true) := ⟨by decide +kernel⟩
theorem s61 : Sieve 61 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 30, by omega, by omega, c61_1.down⟩)

def c67_1 : PLift (root 67 1 33 = true) := ⟨by decide +kernel⟩
theorem s67 : Sieve 67 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 33, by omega, by omega, c67_1.down⟩)

def c71_1 : PLift (root 71 1 35 = true) := ⟨by decide +kernel⟩
theorem s71 : Sieve 71 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 35, by omega, by omega, c71_1.down⟩)

def c73_1 : PLift (root 73 1 36 = true) := ⟨by decide +kernel⟩
theorem s73 : Sieve 73 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 36, by omega, by omega, c73_1.down⟩)

def c79_1 : PLift (root 79 1 39 = true) := ⟨by decide +kernel⟩
theorem s79 : Sieve 79 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 39, by omega, by omega, c79_1.down⟩)

def c83_1 : PLift (root 83 1 41 = true) := ⟨by decide +kernel⟩
theorem s83 : Sieve 83 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 41, by omega, by omega, c83_1.down⟩)

def c89_1 : PLift (root 89 1 44 = true) := ⟨by decide +kernel⟩
theorem s89 : Sieve 89 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 44, by omega, by omega, c89_1.down⟩)

def c97_1 : PLift (root 97 1 48 = true) := ⟨by decide +kernel⟩
theorem s97 : Sieve 97 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 48, by omega, by omega, c97_1.down⟩)

def c101_1 : PLift (root 101 1 50 = true) := ⟨by decide +kernel⟩
theorem s101 : Sieve 101 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 50, by omega, by omega, c101_1.down⟩)

def c103_1 : PLift (root 103 1 51 = true) := ⟨by decide +kernel⟩
theorem s103 : Sieve 103 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 51, by omega, by omega, c103_1.down⟩)

def c107_1 : PLift (root 107 1 53 = true) := ⟨by decide +kernel⟩
theorem s107 : Sieve 107 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 53, by omega, by omega, c107_1.down⟩)

def c109_1 : PLift (root 109 1 54 = true) := ⟨by decide +kernel⟩
theorem s109 : Sieve 109 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 54, by omega, by omega, c109_1.down⟩)

def c113_1 : PLift (root 113 1 56 = true) := ⟨by decide +kernel⟩
theorem s113 : Sieve 113 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 56, by omega, by omega, c113_1.down⟩)

def c127_1 : PLift (root 127 1 63 = true) := ⟨by decide +kernel⟩
theorem s127 : Sieve 127 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 63, by omega, by omega, c127_1.down⟩)

def c131_1 : PLift (root 131 1 65 = true) := ⟨by decide +kernel⟩
theorem s131 : Sieve 131 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 65, by omega, by omega, c131_1.down⟩)

def c137_1 : PLift (root 137 1 68 = true) := ⟨by decide +kernel⟩
theorem s137 : Sieve 137 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 68, by omega, by omega, c137_1.down⟩)

def c139_1 : PLift (root 139 1 69 = true) := ⟨by decide +kernel⟩
theorem s139 : Sieve 139 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    exact ⟨1, 69, by omega, by omega, c139_1.down⟩)

def c149_1 : PLift (root 149 1 62 = true) := ⟨by decide +kernel⟩
def c149_63 : PLift (root 149 63 12 = true) := ⟨by decide +kernel⟩
theorem s149 : Sieve 149 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 63 with h | h
    · exact ⟨1, 62, by omega, by omega, c149_1.down⟩
    exact ⟨63, 12, by omega, by omega, c149_63.down⟩)

def c151_1 : PLift (root 151 1 53 = true) := ⟨by decide +kernel⟩
def c151_54 : PLift (root 151 54 22 = true) := ⟨by decide +kernel⟩
theorem s151 : Sieve 151 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨1, 53, by omega, by omega, c151_1.down⟩
    exact ⟨54, 22, by omega, by omega, c151_54.down⟩)

def c157_1 : PLift (root 157 1 52 = true) := ⟨by decide +kernel⟩
def c157_53 : PLift (root 157 53 26 = true) := ⟨by decide +kernel⟩
theorem s157 : Sieve 157 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 53 with h | h
    · exact ⟨1, 52, by omega, by omega, c157_1.down⟩
    exact ⟨53, 26, by omega, by omega, c157_53.down⟩)

def c163_1 : PLift (root 163 1 53 = true) := ⟨by decide +kernel⟩
def c163_54 : PLift (root 163 54 28 = true) := ⟨by decide +kernel⟩
theorem s163 : Sieve 163 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨1, 53, by omega, by omega, c163_1.down⟩
    exact ⟨54, 28, by omega, by omega, c163_54.down⟩)

def c167_1 : PLift (root 167 1 41 = true) := ⟨by decide +kernel⟩
def c167_42 : PLift (root 167 42 42 = true) := ⟨by decide +kernel⟩
theorem s167 : Sieve 167 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 42 with h | h
    · exact ⟨1, 41, by omega, by omega, c167_1.down⟩
    exact ⟨42, 42, by omega, by omega, c167_42.down⟩)

def c173_1 : PLift (root 173 1 43 = true) := ⟨by decide +kernel⟩
def c173_44 : PLift (root 173 44 43 = true) := ⟨by decide +kernel⟩
theorem s173 : Sieve 173 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 44 with h | h
    · exact ⟨1, 43, by omega, by omega, c173_1.down⟩
    exact ⟨44, 43, by omega, by omega, c173_44.down⟩)

def c179_1 : PLift (root 179 1 31 = true) := ⟨by decide +kernel⟩
def c179_32 : PLift (root 179 32 31 = true) := ⟨by decide +kernel⟩
def c179_63 : PLift (root 179 63 27 = true) := ⟨by decide +kernel⟩
theorem s179 : Sieve 179 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨1, 31, by omega, by omega, c179_1.down⟩
    rcases Nat.lt_or_ge x 63 with h | h
    · exact ⟨32, 31, by omega, by omega, c179_32.down⟩
    exact ⟨63, 27, by omega, by omega, c179_63.down⟩)

def c181_1 : PLift (root 181 1 30 = true) := ⟨by decide +kernel⟩
def c181_31 : PLift (root 181 31 23 = true) := ⟨by decide +kernel⟩
def c181_54 : PLift (root 181 54 32 = true) := ⟨by decide +kernel⟩
def c181_86 : PLift (root 181 86 5 = true) := ⟨by decide +kernel⟩
theorem s181 : Sieve 181 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨1, 30, by omega, by omega, c181_1.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨31, 23, by omega, by omega, c181_31.down⟩
    rcases Nat.lt_or_ge x 86 with h | h
    · exact ⟨54, 32, by omega, by omega, c181_54.down⟩
    exact ⟨86, 5, by omega, by omega, c181_86.down⟩)

def c191_1 : PLift (root 191 1 30 = true) := ⟨by decide +kernel⟩
def c191_31 : PLift (root 191 31 22 = true) := ⟨by decide +kernel⟩
def c191_53 : PLift (root 191 53 22 = true) := ⟨by decide +kernel⟩
def c191_75 : PLift (root 191 75 21 = true) := ⟨by decide +kernel⟩
theorem s191 : Sieve 191 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨1, 30, by omega, by omega, c191_1.down⟩
    rcases Nat.lt_or_ge x 53 with h | h
    · exact ⟨31, 22, by omega, by omega, c191_31.down⟩
    rcases Nat.lt_or_ge x 75 with h | h
    · exact ⟨53, 22, by omega, by omega, c191_53.down⟩
    exact ⟨75, 21, by omega, by omega, c191_75.down⟩)

def c193_1 : PLift (root 193 1 31 = true) := ⟨by decide +kernel⟩
def c193_32 : PLift (root 193 32 22 = true) := ⟨by decide +kernel⟩
def c193_54 : PLift (root 193 54 31 = true) := ⟨by decide +kernel⟩
def c193_85 : PLift (root 193 85 12 = true) := ⟨by decide +kernel⟩
theorem s193 : Sieve 193 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨1, 31, by omega, by omega, c193_1.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨32, 22, by omega, by omega, c193_32.down⟩
    rcases Nat.lt_or_ge x 85 with h | h
    · exact ⟨54, 31, by omega, by omega, c193_54.down⟩
    exact ⟨85, 12, by omega, by omega, c193_85.down⟩)

def c197_1 : PLift (root 197 1 31 = true) := ⟨by decide +kernel⟩
def c197_32 : PLift (root 197 32 23 = true) := ⟨by decide +kernel⟩
def c197_55 : PLift (root 197 55 33 = true) := ⟨by decide +kernel⟩
def c197_88 : PLift (root 197 88 11 = true) := ⟨by decide +kernel⟩
theorem s197 : Sieve 197 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨1, 31, by omega, by omega, c197_1.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨32, 23, by omega, by omega, c197_32.down⟩
    rcases Nat.lt_or_ge x 88 with h | h
    · exact ⟨55, 33, by omega, by omega, c197_55.down⟩
    exact ⟨88, 11, by omega, by omega, c197_88.down⟩)

def c199_1 : PLift (root 199 1 20 = true) := ⟨by decide +kernel⟩
def c199_21 : PLift (root 199 21 20 = true) := ⟨by decide +kernel⟩
def c199_41 : PLift (root 199 41 12 = true) := ⟨by decide +kernel⟩
def c199_53 : PLift (root 199 53 21 = true) := ⟨by decide +kernel⟩
def c199_74 : PLift (root 199 74 21 = true) := ⟨by decide +kernel⟩
def c199_95 : PLift (root 199 95 5 = true) := ⟨by decide +kernel⟩
theorem s199 : Sieve 199 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 21 with h | h
    · exact ⟨1, 20, by omega, by omega, c199_1.down⟩
    rcases Nat.lt_or_ge x 41 with h | h
    · exact ⟨21, 20, by omega, by omega, c199_21.down⟩
    rcases Nat.lt_or_ge x 53 with h | h
    · exact ⟨41, 12, by omega, by omega, c199_41.down⟩
    rcases Nat.lt_or_ge x 74 with h | h
    · exact ⟨53, 21, by omega, by omega, c199_53.down⟩
    rcases Nat.lt_or_ge x 95 with h | h
    · exact ⟨74, 21, by omega, by omega, c199_74.down⟩
    exact ⟨95, 5, by omega, by omega, c199_95.down⟩)

def c211_1 : PLift (root 211 1 21 = true) := ⟨by decide +kernel⟩
def c211_22 : PLift (root 211 22 20 = true) := ⟨by decide +kernel⟩
def c211_42 : PLift (root 211 42 11 = true) := ⟨by decide +kernel⟩
def c211_53 : PLift (root 211 53 20 = true) := ⟨by decide +kernel⟩
def c211_73 : PLift (root 211 73 21 = true) := ⟨by decide +kernel⟩
def c211_94 : PLift (root 211 94 12 = true) := ⟨by decide +kernel⟩
theorem s211 : Sieve 211 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 22 with h | h
    · exact ⟨1, 21, by omega, by omega, c211_1.down⟩
    rcases Nat.lt_or_ge x 42 with h | h
    · exact ⟨22, 20, by omega, by omega, c211_22.down⟩
    rcases Nat.lt_or_ge x 53 with h | h
    · exact ⟨42, 11, by omega, by omega, c211_42.down⟩
    rcases Nat.lt_or_ge x 73 with h | h
    · exact ⟨53, 20, by omega, by omega, c211_53.down⟩
    rcases Nat.lt_or_ge x 94 with h | h
    · exact ⟨73, 21, by omega, by omega, c211_73.down⟩
    exact ⟨94, 12, by omega, by omega, c211_94.down⟩)

def c223_1 : PLift (root 223 1 20 = true) := ⟨by decide +kernel⟩
def c223_21 : PLift (root 223 21 10 = true) := ⟨by decide +kernel⟩
def c223_31 : PLift (root 223 31 11 = true) := ⟨by decide +kernel⟩
def c223_42 : PLift (root 223 42 12 = true) := ⟨by decide +kernel⟩
def c223_54 : PLift (root 223 54 20 = true) := ⟨by decide +kernel⟩
def c223_74 : PLift (root 223 74 11 = true) := ⟨by decide +kernel⟩
def c223_85 : PLift (root 223 85 21 = true) := ⟨by decide +kernel⟩
def c223_106 : PLift (root 223 106 6 = true) := ⟨by decide +kernel⟩
theorem s223 : Sieve 223 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 21 with h | h
    · exact ⟨1, 20, by omega, by omega, c223_1.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨21, 10, by omega, by omega, c223_21.down⟩
    rcases Nat.lt_or_ge x 42 with h | h
    · exact ⟨31, 11, by omega, by omega, c223_31.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨42, 12, by omega, by omega, c223_42.down⟩
    rcases Nat.lt_or_ge x 74 with h | h
    · exact ⟨54, 20, by omega, by omega, c223_54.down⟩
    rcases Nat.lt_or_ge x 85 with h | h
    · exact ⟨74, 11, by omega, by omega, c223_74.down⟩
    rcases Nat.lt_or_ge x 106 with h | h
    · exact ⟨85, 21, by omega, by omega, c223_85.down⟩
    exact ⟨106, 6, by omega, by omega, c223_106.down⟩)

def c227_1 : PLift (root 227 1 20 = true) := ⟨by decide +kernel⟩
def c227_21 : PLift (root 227 21 11 = true) := ⟨by decide +kernel⟩
def c227_32 : PLift (root 227 32 11 = true) := ⟨by decide +kernel⟩
def c227_43 : PLift (root 227 43 12 = true) := ⟨by decide +kernel⟩
def c227_55 : PLift (root 227 55 20 = true) := ⟨by decide +kernel⟩
def c227_75 : PLift (root 227 75 12 = true) := ⟨by decide +kernel⟩
def c227_87 : PLift (root 227 87 21 = true) := ⟨by decide +kernel⟩
def c227_108 : PLift (root 227 108 6 = true) := ⟨by decide +kernel⟩
theorem s227 : Sieve 227 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 21 with h | h
    · exact ⟨1, 20, by omega, by omega, c227_1.down⟩
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨21, 11, by omega, by omega, c227_21.down⟩
    rcases Nat.lt_or_ge x 43 with h | h
    · exact ⟨32, 11, by omega, by omega, c227_32.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨43, 12, by omega, by omega, c227_43.down⟩
    rcases Nat.lt_or_ge x 75 with h | h
    · exact ⟨55, 20, by omega, by omega, c227_55.down⟩
    rcases Nat.lt_or_ge x 87 with h | h
    · exact ⟨75, 12, by omega, by omega, c227_75.down⟩
    rcases Nat.lt_or_ge x 108 with h | h
    · exact ⟨87, 21, by omega, by omega, c227_87.down⟩
    exact ⟨108, 6, by omega, by omega, c227_108.down⟩)

def c229_1 : PLift (root 229 1 20 = true) := ⟨by decide +kernel⟩
def c229_21 : PLift (root 229 21 11 = true) := ⟨by decide +kernel⟩
def c229_32 : PLift (root 229 32 11 = true) := ⟨by decide +kernel⟩
def c229_43 : PLift (root 229 43 11 = true) := ⟨by decide +kernel⟩
def c229_54 : PLift (root 229 54 12 = true) := ⟨by decide +kernel⟩
def c229_66 : PLift (root 229 66 11 = true) := ⟨by decide +kernel⟩
def c229_77 : PLift (root 229 77 21 = true) := ⟨by decide +kernel⟩
def c229_98 : PLift (root 229 98 12 = true) := ⟨by decide +kernel⟩
def c229_110 : PLift (root 229 110 5 = true) := ⟨by decide +kernel⟩
theorem s229 : Sieve 229 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 21 with h | h
    · exact ⟨1, 20, by omega, by omega, c229_1.down⟩
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨21, 11, by omega, by omega, c229_21.down⟩
    rcases Nat.lt_or_ge x 43 with h | h
    · exact ⟨32, 11, by omega, by omega, c229_32.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨43, 11, by omega, by omega, c229_43.down⟩
    rcases Nat.lt_or_ge x 66 with h | h
    · exact ⟨54, 12, by omega, by omega, c229_54.down⟩
    rcases Nat.lt_or_ge x 77 with h | h
    · exact ⟨66, 11, by omega, by omega, c229_66.down⟩
    rcases Nat.lt_or_ge x 98 with h | h
    · exact ⟨77, 21, by omega, by omega, c229_77.down⟩
    rcases Nat.lt_or_ge x 110 with h | h
    · exact ⟨98, 12, by omega, by omega, c229_98.down⟩
    exact ⟨110, 5, by omega, by omega, c229_110.down⟩)

def c233_1 : PLift (root 233 1 20 = true) := ⟨by decide +kernel⟩
def c233_21 : PLift (root 233 21 10 = true) := ⟨by decide +kernel⟩
def c233_31 : PLift (root 233 31 11 = true) := ⟨by decide +kernel⟩
def c233_42 : PLift (root 233 42 10 = true) := ⟨by decide +kernel⟩
def c233_52 : PLift (root 233 52 11 = true) := ⟨by decide +kernel⟩
def c233_63 : PLift (root 233 63 11 = true) := ⟨by decide +kernel⟩
def c233_74 : PLift (root 233 74 10 = true) := ⟨by decide +kernel⟩
def c233_84 : PLift (root 233 84 12 = true) := ⟨by decide +kernel⟩
def c233_96 : PLift (root 233 96 20 = true) := ⟨by decide +kernel⟩
def c233_116 : PLift (root 233 116 1 = true) := ⟨by decide +kernel⟩
theorem s233 : Sieve 233 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 21 with h | h
    · exact ⟨1, 20, by omega, by omega, c233_1.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨21, 10, by omega, by omega, c233_21.down⟩
    rcases Nat.lt_or_ge x 42 with h | h
    · exact ⟨31, 11, by omega, by omega, c233_31.down⟩
    rcases Nat.lt_or_ge x 52 with h | h
    · exact ⟨42, 10, by omega, by omega, c233_42.down⟩
    rcases Nat.lt_or_ge x 63 with h | h
    · exact ⟨52, 11, by omega, by omega, c233_52.down⟩
    rcases Nat.lt_or_ge x 74 with h | h
    · exact ⟨63, 11, by omega, by omega, c233_63.down⟩
    rcases Nat.lt_or_ge x 84 with h | h
    · exact ⟨74, 10, by omega, by omega, c233_74.down⟩
    rcases Nat.lt_or_ge x 96 with h | h
    · exact ⟨84, 12, by omega, by omega, c233_84.down⟩
    rcases Nat.lt_or_ge x 116 with h | h
    · exact ⟨96, 20, by omega, by omega, c233_96.down⟩
    exact ⟨116, 1, by omega, by omega, c233_116.down⟩)

def c239_1 : PLift (root 239 1 20 = true) := ⟨by decide +kernel⟩
def c239_21 : PLift (root 239 21 11 = true) := ⟨by decide +kernel⟩
def c239_32 : PLift (root 239 32 11 = true) := ⟨by decide +kernel⟩
def c239_43 : PLift (root 239 43 11 = true) := ⟨by decide +kernel⟩
def c239_54 : PLift (root 239 54 11 = true) := ⟨by decide +kernel⟩
def c239_65 : PLift (root 239 65 11 = true) := ⟨by decide +kernel⟩
def c239_76 : PLift (root 239 76 10 = true) := ⟨by decide +kernel⟩
def c239_86 : PLift (root 239 86 11 = true) := ⟨by decide +kernel⟩
def c239_97 : PLift (root 239 97 12 = true) := ⟨by decide +kernel⟩
def c239_109 : PLift (root 239 109 11 = true) := ⟨by decide +kernel⟩
theorem s239 : Sieve 239 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 21 with h | h
    · exact ⟨1, 20, by omega, by omega, c239_1.down⟩
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨21, 11, by omega, by omega, c239_21.down⟩
    rcases Nat.lt_or_ge x 43 with h | h
    · exact ⟨32, 11, by omega, by omega, c239_32.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨43, 11, by omega, by omega, c239_43.down⟩
    rcases Nat.lt_or_ge x 65 with h | h
    · exact ⟨54, 11, by omega, by omega, c239_54.down⟩
    rcases Nat.lt_or_ge x 76 with h | h
    · exact ⟨65, 11, by omega, by omega, c239_65.down⟩
    rcases Nat.lt_or_ge x 86 with h | h
    · exact ⟨76, 10, by omega, by omega, c239_76.down⟩
    rcases Nat.lt_or_ge x 97 with h | h
    · exact ⟨86, 11, by omega, by omega, c239_86.down⟩
    rcases Nat.lt_or_ge x 109 with h | h
    · exact ⟨97, 12, by omega, by omega, c239_97.down⟩
    exact ⟨109, 11, by omega, by omega, c239_109.down⟩)

def c241_1 : PLift (root 241 1 20 = true) := ⟨by decide +kernel⟩
def c241_21 : PLift (root 241 21 11 = true) := ⟨by decide +kernel⟩
def c241_32 : PLift (root 241 32 11 = true) := ⟨by decide +kernel⟩
def c241_43 : PLift (root 241 43 11 = true) := ⟨by decide +kernel⟩
def c241_54 : PLift (root 241 54 11 = true) := ⟨by decide +kernel⟩
def c241_65 : PLift (root 241 65 11 = true) := ⟨by decide +kernel⟩
def c241_76 : PLift (root 241 76 11 = true) := ⟨by decide +kernel⟩
def c241_87 : PLift (root 241 87 11 = true) := ⟨by decide +kernel⟩
def c241_98 : PLift (root 241 98 11 = true) := ⟨by decide +kernel⟩
def c241_109 : PLift (root 241 109 12 = true) := ⟨by decide +kernel⟩
theorem s241 : Sieve 241 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 21 with h | h
    · exact ⟨1, 20, by omega, by omega, c241_1.down⟩
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨21, 11, by omega, by omega, c241_21.down⟩
    rcases Nat.lt_or_ge x 43 with h | h
    · exact ⟨32, 11, by omega, by omega, c241_32.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨43, 11, by omega, by omega, c241_43.down⟩
    rcases Nat.lt_or_ge x 65 with h | h
    · exact ⟨54, 11, by omega, by omega, c241_54.down⟩
    rcases Nat.lt_or_ge x 76 with h | h
    · exact ⟨65, 11, by omega, by omega, c241_65.down⟩
    rcases Nat.lt_or_ge x 87 with h | h
    · exact ⟨76, 11, by omega, by omega, c241_76.down⟩
    rcases Nat.lt_or_ge x 98 with h | h
    · exact ⟨87, 11, by omega, by omega, c241_87.down⟩
    rcases Nat.lt_or_ge x 109 with h | h
    · exact ⟨98, 11, by omega, by omega, c241_98.down⟩
    exact ⟨109, 12, by omega, by omega, c241_109.down⟩)

def c251_1 : PLift (root 251 1 10 = true) := ⟨by decide +kernel⟩
def c251_11 : PLift (root 251 11 10 = true) := ⟨by decide +kernel⟩
def c251_21 : PLift (root 251 21 11 = true) := ⟨by decide +kernel⟩
def c251_32 : PLift (root 251 32 11 = true) := ⟨by decide +kernel⟩
def c251_43 : PLift (root 251 43 11 = true) := ⟨by decide +kernel⟩
def c251_54 : PLift (root 251 54 11 = true) := ⟨by decide +kernel⟩
def c251_65 : PLift (root 251 65 11 = true) := ⟨by decide +kernel⟩
def c251_76 : PLift (root 251 76 11 = true) := ⟨by decide +kernel⟩
def c251_87 : PLift (root 251 87 11 = true) := ⟨by decide +kernel⟩
def c251_98 : PLift (root 251 98 11 = true) := ⟨by decide +kernel⟩
def c251_109 : PLift (root 251 109 11 = true) := ⟨by decide +kernel⟩
def c251_120 : PLift (root 251 120 6 = true) := ⟨by decide +kernel⟩
theorem s251 : Sieve 251 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 11 with h | h
    · exact ⟨1, 10, by omega, by omega, c251_1.down⟩
    rcases Nat.lt_or_ge x 21 with h | h
    · exact ⟨11, 10, by omega, by omega, c251_11.down⟩
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨21, 11, by omega, by omega, c251_21.down⟩
    rcases Nat.lt_or_ge x 43 with h | h
    · exact ⟨32, 11, by omega, by omega, c251_32.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨43, 11, by omega, by omega, c251_43.down⟩
    rcases Nat.lt_or_ge x 65 with h | h
    · exact ⟨54, 11, by omega, by omega, c251_54.down⟩
    rcases Nat.lt_or_ge x 76 with h | h
    · exact ⟨65, 11, by omega, by omega, c251_65.down⟩
    rcases Nat.lt_or_ge x 87 with h | h
    · exact ⟨76, 11, by omega, by omega, c251_76.down⟩
    rcases Nat.lt_or_ge x 98 with h | h
    · exact ⟨87, 11, by omega, by omega, c251_87.down⟩
    rcases Nat.lt_or_ge x 109 with h | h
    · exact ⟨98, 11, by omega, by omega, c251_98.down⟩
    rcases Nat.lt_or_ge x 120 with h | h
    · exact ⟨109, 11, by omega, by omega, c251_109.down⟩
    exact ⟨120, 6, by omega, by omega, c251_120.down⟩)

def c257_1 : PLift (root 257 1 10 = true) := ⟨by decide +kernel⟩
def c257_11 : PLift (root 257 11 10 = true) := ⟨by decide +kernel⟩
def c257_21 : PLift (root 257 21 1 = true) := ⟨by decide +kernel⟩
def c257_22 : PLift (root 257 22 10 = true) := ⟨by decide +kernel⟩
def c257_32 : PLift (root 257 32 1 = true) := ⟨by decide +kernel⟩
def c257_33 : PLift (root 257 33 9 = true) := ⟨by decide +kernel⟩
def c257_42 : PLift (root 257 42 1 = true) := ⟨by decide +kernel⟩
def c257_43 : PLift (root 257 43 11 = true) := ⟨by decide +kernel⟩
def c257_54 : PLift (root 257 54 11 = true) := ⟨by decide +kernel⟩
def c257_65 : PLift (root 257 65 10 = true) := ⟨by decide +kernel⟩
def c257_75 : PLift (root 257 75 11 = true) := ⟨by decide +kernel⟩
def c257_86 : PLift (root 257 86 11 = true) := ⟨by decide +kernel⟩
def c257_97 : PLift (root 257 97 11 = true) := ⟨by decide +kernel⟩
def c257_108 : PLift (root 257 108 10 = true) := ⟨by decide +kernel⟩
def c257_118 : PLift (root 257 118 11 = true) := ⟨by decide +kernel⟩
theorem s257 : Sieve 257 := sieve_of_cover (by norm_num) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 11 with h | h
    · exact ⟨1, 10, by omega, by omega, c257_1.down⟩
    rcases Nat.lt_or_ge x 21 with h | h
    · exact ⟨11, 10, by omega, by omega, c257_11.down⟩
    rcases Nat.lt_or_ge x 22 with h | h
    · exact ⟨21, 1, by omega, by omega, c257_21.down⟩
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨22, 10, by omega, by omega, c257_22.down⟩
    rcases Nat.lt_or_ge x 33 with h | h
    · exact ⟨32, 1, by omega, by omega, c257_32.down⟩
    rcases Nat.lt_or_ge x 42 with h | h
    · exact ⟨33, 9, by omega, by omega, c257_33.down⟩
    rcases Nat.lt_or_ge x 43 with h | h
    · exact ⟨42, 1, by omega, by omega, c257_42.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨43, 11, by omega, by omega, c257_43.down⟩
    rcases Nat.lt_or_ge x 65 with h | h
    · exact ⟨54, 11, by omega, by omega, c257_54.down⟩
    rcases Nat.lt_or_ge x 75 with h | h
    · exact ⟨65, 10, by omega, by omega, c257_65.down⟩
    rcases Nat.lt_or_ge x 86 with h | h
    · exact ⟨75, 11, by omega, by omega, c257_75.down⟩
    rcases Nat.lt_or_ge x 97 with h | h
    · exact ⟨86, 11, by omega, by omega, c257_86.down⟩
    rcases Nat.lt_or_ge x 108 with h | h
    · exact ⟨97, 11, by omega, by omega, c257_97.down⟩
    rcases Nat.lt_or_ge x 118 with h | h
    · exact ⟨108, 10, by omega, by omega, c257_108.down⟩
    exact ⟨118, 11, by omega, by omega, c257_118.down⟩)

theorem allSieves : ∀ p ∈ PL, Sieve p := by
  intro p hp
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [s31, s41, s43, s53, s59, s61, s67, s71, s73, s79, s83, s89, s97, s101, s103, s107, s109, s113, s127, s131, s137, s139, s149, s151, s157, s163, s167, s173, s179, s181, s191, s193, s197, s199, s211, s223, s227, s229, s233, s239, s241, s251, s257]

end LR11

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1.H1 := by
  intro z hpos _ _ hsmall _ _ h17 h19 _ _ hsum
  exact LR11.main_of_sieves LR11.allSieves z hpos hsmall h17 h19 hsum
