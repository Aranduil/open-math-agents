import OMAReductions.R_oeis_a338869_R1

-- Step oeis-a338869.R1.H1: hypothesis H1 of reduction oeis-a338869.R1
-- Credit: @Aranduil
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 60000 →   ∃ k : ℕ, champion n = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i


/-!
## A338869 through 60000 primes, with the minimum-distance tie convention

Source: https://oeis.org/A338869. Credit to @jarrettbranch for the
formal definitions and @kkvirani for the reduction and its empirical
search, alongside the earlier computations in the problem notes.

Funkhouser, Goldston, Sengupta and Sengupta, arXiv:1612.02938, pp. 3–5,
report a search over a much larger range of prime difference champions.
Their exceptional distances include 3 and 4. We need to exclude both
as *shortest* winners here. In Funkhouser, Cartwright, Sengupta and
Williams, Periodicity in the intervals between primes (2012), eq. (11),
λ can retain the previous winner in a tie. For instance, at the 38th
prime 163, distances 6 and 30 tie and we must select 6.

The kernel checks an independent finite proof. A sieved string of bits
with one prime flag in each base-2^21 digit is multiplied by the reverse
string. Removing primes at and above u from just the forward string
suffices to count differences d ≥ 0 in [0,u). No digit carries occur.

For each interval of prefix lengths [a,b], the zero differences certify
the endpoint prime counts. A primorial t attains frequency at least h
on the left. On the right every positive nonprimorial distance has
frequency at most h, strictly less when smaller than t. A single bit
test per digit checks these two thresholds simultaneously. Monotonicity
then excludes every nonprimorial as the shortest mode on this interval.
-/

namespace A338869Check
open Finset
open OMA.S_oeis_a338869

def B : ℕ := 2097152
def half : ℕ := 1048576
def unit (i : ℕ) := 1 <<< (21 * i)
def geom (d t : ℕ) := (unit (t*d)-1)/(unit d - 1)
def mask (a d t : ℕ) := geom d t <<< (21*a)
def row (x d : ℕ) (rev : Bool) :=
  mask (if rev then (x-1)%d else 2*d) d ((x-1)/d - 1)
def bad (x : ℕ) (rev : Bool) : ℕ → ℕ
  | 0 => mask (if rev then x-2 else 0) 1 2
  | j+1 =>
    let d := j+2
    let old := bad x rev j
    if d.minFac == d then old ||| row x d rev else old
def flags (x k : ℕ) (rev : Bool) := geom 1 x ^^^ bad x rev k
def corr (x k u : ℕ) :=
  let v := flags x k true
  let w := flags x k false % unit u
  (v*w) >>> (21*(x-1))
def single (s d : ℕ) := (s >>> (21*d)) % B
def exempt : ℕ := 1 ||| unit 1 ||| unit 2 ||| unit 6 ||| unit 30 |||
    unit 210 ||| unit 2310 ||| unit 30030
def check (x k a b u v t h : ℕ) : Bool :=
  let lo := corr x k u
  let hi := corr x k v
  let bias := (half-h-1)*geom 1 v + geom 1 t
  let watch := (geom 1 v) ^^^ (geom 1 v &&& exempt)
  single lo 0 ≤ a && b ≤ single hi 0 && h ≤ single lo t &&
    ((hi+bias) &&& (half*watch) == 0)

-- Adapted from @Aranduil's packed multiplication in the complementary Bell proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-270785.R1.H3.R1.H1.R1.H1.lean
def digit (B X i : ℕ) := X / B^i % B

def pack (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => pack B f t + f t * B^t

lemma digits_exact (B Y t : ℕ) : pack B (digit B Y) t + Y / B^t * B^t = Y := by
  induction t with
  | zero => simp [pack]
  | succ t ih =>
    rw [pack, digit, pow_succ, ← Nat.div_div_eq_div_mul]
    have h := Nat.mod_add_div (Y / B^t) B
    calc
      _ = pack B (digit B Y) t + ((Y / B^t % B) + B * (Y / B^t / B)) * B^t := by ring
      _ = Y := by rw [h, ih]

lemma digits_spec (B Y t : ℕ) : Y ≡ pack B (digit B Y) t [MOD B^t] := by
  have h : Y / B^t * B^t ≡ 0 [MOD B^t] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have he := h.add_left (pack B (digit B Y) t)
  rw [digits_exact, add_zero] at he
  exact he

def conv (B X Y i : ℕ) := ∑ k ∈ range (i+1), digit B X k * digit B Y (i-k)

lemma conv_succ (B X Y i : ℕ) :
    conv B X Y (i+1) = X % B * digit B Y (i+1) + conv B (X/B) Y i := by
  unfold conv
  rw [sum_range_succ', add_comm]
  simp only [Nat.add_sub_add_right, Nat.sub_zero]
  congr 1
  · simp [digit]
  · apply sum_congr rfl
    intro k _
    simp only [digit, pow_succ', Nat.div_div_eq_div_mul]

lemma conv_pack (B X Y n : ℕ) :
    pack B (conv B X Y) (n+1) =
      X % B * pack B (digit B Y) (n+1) + B * pack B (conv B (X/B) Y) n := by
  induction n with
  | zero => simp [pack, conv, digit]
  | succ n ih =>
    rw [pack, ih, conv_succ, pack.eq_2 B (digit B Y) (n+1),
        pack.eq_2 B (conv B (X/B) Y) n, pow_succ]
    ring

lemma product_spec (B X Y t : ℕ) : X*Y ≡ pack B (conv B X Y) t [MOD B^t] := by
  induction t generalizing X with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ t ih =>
    rw [conv_pack]
    have h := (ih (X/B)).mul_left' B
    rw [← pow_succ'] at h
    have e := ((digits_spec B Y (t+1)).mul_left (X%B)).add h
    apply Eq.trans _ (show (X%B * Y + B * (X/B*Y)) % B^(t+1) = _ from e)
    rw [← mul_assoc, ← add_mul, Nat.mod_add_div]

lemma pack_lt {B : ℕ} (f : ℕ → ℕ) {n : ℕ} (h : ∀ i < n, f i < B) :
    pack B f n < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pow_succ, mul_comm (B^n)]
    have hi := Nat.mul_le_mul_right (B^n) (h n (by omega))
    rw [Nat.succ_mul] at hi
    have := ih (fun i hi => h i (by omega))
    omega

theorem digit_product {X Y i : ℕ} (hi : i+1 < B)
    (hx : ∀ k, digit B X k ≤ 1) (hy : ∀ k, digit B Y k ≤ 1) :
    digit B (X*Y) i = conv B X Y i := by
  have hc : ∀ j < i+1, conv B X Y j < B := by
    intro j hj
    apply lt_of_le_of_lt _ hi
    calc
      _ ≤ ∑ _k ∈ range (j+1), 1 * 1 := by
        apply sum_le_sum
        intro k _
        exact Nat.mul_le_mul (hx k) (hy (j-k))
      _ = j+1 := by simp
      _ ≤ i+1 := by omega
  have hm := product_spec B X Y (i+1)
  have hd : digit B (X*Y) i = X*Y % B^(i+1) / B^i := by
    unfold digit
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [hd, show X*Y % B^(i+1) = _ from hm, Nat.mod_eq_of_lt (pack_lt _ hc), pack]
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_add_left _ _
  · rw [Nat.succ_mul, add_comm]
    exact Nat.add_lt_add_left (pack_lt _ (fun j hj => hc j (by omega))) _

theorem bpow (i : ℕ) : B^i = 2^(21*i) := by rw [pow_mul];rfl
theorem bgt : 1 < B := by decide
theorem bpos (i : ℕ) : 0 < B^i := pow_pos (by decide : 0 < B) _
theorem unit_eq (i : ℕ) : unit i = B^i := by rw [unit,Nat.shiftLeft_eq,one_mul,bpow]

theorem d_or (x y i : ℕ) : digit B (x ||| y) i = digit B x i ||| digit B y i := by
  simp only [digit,bpow,Nat.or_div_two_pow]
  exact Nat.or_mod_two_pow (n := 21)

theorem d_and (x y i : ℕ) : digit B (x &&& y) i = digit B x i &&& digit B y i := by
  simp only [digit,bpow,Nat.and_div_two_pow]
  exact Nat.and_mod_two_pow (n := 21)

theorem d_xor (x y i : ℕ) : digit B (x ^^^ y) i = digit B x i ^^^ digit B y i := by
  simp only [digit,bpow,Nat.xor_div_two_pow]
  exact Nat.xor_mod_two_pow (n := 21)

theorem d_alt (x i : ℕ) : digit B x i = x % B^(i+1) / B^i := by
  rw [digit,pow_succ,Nat.mod_mul_right_div_self]

theorem d_lt {x i j : ℕ} (hi : j ≤ i) (hx : x < B^j) : digit B x i = 0 := by
  rw [digit,Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) hi)),Nat.zero_mod]

theorem d_trunc (x u i : ℕ) :
    digit B (x % B^u) i = if i < u then digit B x i else 0 := by
  split
  next h =>
    rw [d_alt,d_alt,Nat.mod_mod_of_dvd _ (pow_dvd_pow B h)]
  next h => exact d_lt (by omega : u ≤ i) (Nat.mod_lt _ (bpos u))

theorem d_append {x n : ℕ} (hx : x < B^n) (i : ℕ) :
    digit B (x+B^n) i = if i = n then 1 else digit B x i := by
  rcases lt_trichotomy i n with h|rfl|h
  · rw [if_neg h.ne,d_alt,d_alt,Nat.add_mod, Nat.mod_eq_zero_of_dvd (pow_dvd_pow B h),
      Nat.add_zero,Nat.mod_mod]
  · rw [if_pos rfl,digit,Nat.add_div_right _ (bpos i),Nat.div_eq_of_lt hx,zero_add,Nat.mod_eq_of_lt bgt]
  · have hb : x+B^n < B^(n+1) := by
      have hh := Nat.mul_le_mul_left (B^n) (by decide : 2 ≤ B)
      rw [pow_succ];omega
    rw [if_neg h.ne',d_lt h hb,d_lt h.le hx]

theorem d_unit (i j : ℕ) : digit B (unit j) i = if i = j then 1 else 0 := by
  simpa [digit,unit_eq] using d_append (bpos j) i

theorem geom_succ (d t : ℕ) (hd : 0 < d) :
    geom d (t+1) = geom d t + B^(t*d) := by
  have he : B^(t*d) * (B^d - 1) + (B^(t*d) - 1) = B^((t+1)*d)-1 := by
    rw [Nat.mul_sub,mul_one,Nat.succ_mul,pow_add]
    have := bpos (t*d)
    have := Nat.le_mul_of_pos_right (B^(t*d)) (bpos d)
    omega
  have ht := one_lt_pow₀ bgt hd.ne'
  simp only [geom,unit_eq]
  rw [←he,add_comm _ (B^(t*d) - 1),mul_comm (B^(t*d)),Nat.add_mul_div_left _ _ (by omega)]

theorem mask_add (a d t : ℕ) (hd : 0 < d) :
    mask a d (t+1) = mask a d t + B^(a+t*d) := by
  simp only [mask,Nat.shiftLeft_eq,geom_succ d t hd,←bpow,pow_add]
  ring

theorem mask_lt (a d t : ℕ) (hd : 0 < d) : mask a d t < B^(a+t*d) := by
  induction t with
  | zero => simp [mask,geom,unit,bpos]
  | succ t ih =>
    rw [mask_add _ _ _ hd,Nat.succ_mul,←add_assoc,pow_add B (a+t*d) d]
    have := Nat.mul_le_mul_left (B^(a+t*d)) (show 2 ≤ B^d from one_lt_pow₀ bgt hd.ne')
    omega

def InMask (a d t i : ℕ) : Prop := ∃ j < t, i = a+j*d

open Classical in
theorem d_mask (a d t i : ℕ) (hd : 0 < d) :
    digit B (mask a d t) i = if InMask a d t i then 1 else 0 := by
  induction t with
  | zero => simp [mask,geom,unit,digit,InMask]
  | succ t ih =>
    have e : InMask a d (t+1) i ↔ i = a+t*d ∨ InMask a d t i := by
      unfold InMask
      constructor
      · rintro ⟨j,hj,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with u|rfl
        · exact Or.inr ⟨j,u,h⟩
        · exact Or.inl h
      · rintro (h|⟨j,hj,h⟩)
        · exact ⟨t,by omega,h⟩
        · exact ⟨j,by omega,h⟩
    rw [mask_add _ _ _ hd,d_append (mask_lt _ _ _ hd),ih]
    split_ifs <;> tauto

theorem d_geom (t i : ℕ) : digit B (geom 1 t) i = if i < t then 1 else 0 := by
  simpa [InMask,mask] using d_mask 0 1 t i (by decide)


def addr (x i : ℕ) (rev : Bool) := if rev then x-1-i else i

def strikes (d n : ℕ) : Prop := ∃ q, 2 ≤ q ∧ n = q*d

theorem row_mem {x d i : ℕ} (hx : 2 ≤ x) (hd : 2 ≤ d) (rev : Bool) :
    InMask (if rev then (x-1)%d else 2*d) d ((x-1)/d - 1) i ↔
      i < x ∧ strikes d (addr x i rev) := by
  let q := (x-1)/d
  let r := (x-1)%d
  have eq : r + q*d = x-1 := Nat.mod_add_div' _ _
  have lt : r < d := Nat.mod_lt _ (by omega)
  change InMask (if rev then r else 2*d) d (q-1) i ↔ _
  constructor
  · rintro ⟨j,hj,h⟩
    have big := Nat.mul_le_mul_right d (show j+2 ≤ q by omega)
    rw [add_mul] at big
    cases rev with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at h
      refine ⟨by omega,j+2,by omega,?_⟩
      simp only [addr,Bool.false_eq_true,↓reduceIte,add_mul]
      omega
    | true =>
      simp only [↓reduceIte] at h
      refine ⟨by omega,q-j,by omega,?_⟩
      simp only [addr,↓reduceIte,Nat.sub_mul]
      omega
  · rintro ⟨hi,v,hv,he⟩
    have vd : v*d ≤ x-1 := by rw [←he];unfold addr;split <;> omega
    have hq : v ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr vd
    cases rev with
    | false =>
      refine ⟨v-2,by omega,?_⟩
      simp [addr] at he
      simp only [Bool.false_eq_true,↓reduceIte,Nat.sub_mul]
      have := Nat.mul_le_mul_right d hv
      omega
    | true =>
      refine ⟨q-v,by omega,?_⟩
      simp [addr] at he
      simp only [↓reduceIte,Nat.sub_mul]
      have := Nat.mul_le_mul_right d hq
      omega

def composite (k n : ℕ) : Prop :=
  n < 2 ∨ ∃ d : ℕ, d ≤ k+1 ∧ d.Prime ∧ strikes d n

open Classical in
theorem d_row (x d i : ℕ) (rev : Bool) (hx : 2 ≤ x) (hd : 2 ≤ d) :
    digit B (row x d rev) i =
      if i < x ∧ strikes d (addr x i rev) then 1 else 0 := by
  rw [row,d_mask _ _ _ _ (by omega),if_congr (row_mem hx hd rev) rfl rfl]

open Classical in
theorem d_bad (x k i : ℕ) (rev : Bool) (hx : 2 ≤ x) :
    digit B (bad x rev k) i =
      if i < x ∧ composite k (addr x i rev) then 1 else 0 := by
  induction k with
  | zero =>
    have h : (InMask (if rev then x-2 else 0) 1 2 i) ↔ i < x ∧ composite 0 (addr x i rev) := by
      have hp : ¬∃ d : ℕ, d ≤ 0+1 ∧ d.Prime ∧ strikes d (addr x i rev) := by
        rintro ⟨d,h,hp,_⟩
        have := hp.two_le
        omega
      simp only [composite,hp,or_false,InMask,mul_one]
      cases rev <;> simp only [addr,Bool.false_eq_true,↓reduceIte]
      · constructor
        · rintro ⟨j,hj,rfl⟩;omega
        · intro hi;exact ⟨i,by omega,by omega⟩
      · constructor
        · rintro ⟨j,hj,rfl⟩;omega
        · intro hi;exact ⟨i-(x-2),by omega,by omega⟩
    rw [bad,d_mask _ _ _ _ (by decide),if_congr h rfl rfl]
  | succ k ih =>
    have h : composite (k+1) (addr x i rev) ↔
        composite k (addr x i rev) ∨ (k+2).minFac = k+2 ∧ strikes (k+2) (addr x i rev) := by
      have prime : (k+2).Prime ↔ (k+2).minFac = k+2 := by rw [Nat.prime_def_minFac];omega
      unfold composite
      constructor
      · rintro (hn|⟨d,hd,hp,hs⟩)
        · exact Or.inl (Or.inl hn)
        rcases Nat.lt_or_eq_of_le hd with g|rfl
        · exact Or.inl (Or.inr ⟨d,by omega,hp,hs⟩)
        · exact Or.inr ⟨prime.mp hp,hs⟩
      · rintro ((hn|⟨d,hd,hp,hs⟩)|⟨hp,hs⟩)
        · exact Or.inl hn
        · exact Or.inr ⟨d,by omega,hp,hs⟩
        · exact Or.inr ⟨k+2,by omega,prime.mpr hp,hs⟩
    rw [bad]
    simp only [beq_iff_eq]
    split
    · rw [d_or,ih,d_row _ _ _ _ hx (by omega)]
      split_ifs <;> first | rfl | tauto
    · rw [ih]
      split_ifs <;> first | rfl | tauto

theorem composite_iff {k n : ℕ} (hn : n < (k+2)^2) :
    composite k n ↔ ¬n.Prime := by
  constructor
  · rintro (hl|⟨d,_,hd,q,hq,h⟩) hp
    · exact (not_lt.mpr hp.two_le) hl
    have hm := Nat.minFac_le_of_dvd hd.two_le (show d ∣ n by rw [h];exact dvd_mul_left _ _)
    rw [hp.minFac_eq] at hm
    have := Nat.mul_le_mul_right d hq
    have := hd.two_le
    omega
  · intro hn'
    by_cases h : n < 2
    · exact Or.inl h
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) hn'
    have hlt : n.minFac < k+2 := by
      by_contra! h
      exact (not_lt.mpr ((Nat.pow_le_pow_left h 2).trans sq)) hn
    refine Or.inr ⟨n.minFac,by omega,Nat.minFac_prime (by omega),n/n.minFac,?_,?_⟩
    · exact (Nat.minFac_prime (n:=n) (by omega)).two_le.trans (Nat.minFac_le_div (by omega) hn')
    · exact (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm

theorem d_flags (x k i : ℕ) (rev : Bool) (hx : 2 ≤ x) (hk : x ≤ (k+2)^2) :
    digit B (flags x k rev) i =
      if i < x ∧ (addr x i rev).Prime then 1 else 0 := by
  rw [flags,d_xor,d_geom,d_bad _ _ _ _ hx]
  by_cases hi : i < x
  · have hlt : addr x i rev < (k+2)^2 := by unfold addr;split <;> omega
    rw [if_pos hi]
    simp only [hi,true_and,composite_iff hlt]
    split_ifs <;> rfl
  · simp [hi]

def pairs (u d : ℕ) := ((range u).filter fun p => p.Prime ∧ p+d < u ∧ (p+d).Prime).card

theorem pairs_le (u d : ℕ) : pairs u d ≤ u := by
  unfold pairs
  simpa using card_le_card (filter_subset (fun p : ℕ => p.Prime ∧ p+d < u ∧ (p+d).Prime) (range u))

theorem pairs_zero (u : ℕ) : pairs u 0 = Nat.count Nat.Prime u := by
  rw [Nat.count_eq_card_filter_range,pairs]
  congr 1
  ext p
  simp
  tauto

theorem pairs_ge {u d : ℕ} (h : u ≤ d) : pairs u d = 0 := by
  simp only [pairs,card_eq_zero,filter_eq_empty_iff]
  intro p hp
  omega

theorem single_digit (s i : ℕ) : single s i = digit B s i := by
  rw [single,Nat.shiftRight_eq_div_pow,digit,bpow]

theorem corr_digit {x k u d : ℕ} (hx : 2 ≤ x) (hk : x ≤ (k+2)^2)
    (hb : x < half) (hu : u ≤ x) (hd : d < x) :
    digit B (corr x k u) d = pairs u d := by
  have hw : x-1+d+1 < B := by unfold B;unfold half at hb;omega
  have hp : ∀ i, digit B (flags x k true) i ≤ 1 := by
    intro i;rw [d_flags _ _ _ _ hx hk];split <;> omega
  have hq : ∀ i, digit B (flags x k false % B^u) i ≤ 1 := by
    intro i;rw [d_trunc,d_flags _ _ _ _ hx hk];split_ifs <;> omega
  unfold corr
  dsimp only
  rw [unit_eq,Nat.shiftRight_eq_div_pow,←bpow]
  have hs : ∀ s, digit B (s/B^(x-1)) d = digit B s (x-1+d) := by
    intro s;rw [digit,Nat.div_div_eq_div_mul,←pow_add,digit]
  rw [hs,digit_product hw hp hq,conv]
  let good := fun j : ℕ => j < x ∧ (x-1-j).Prime ∧ x-1-j+d < u ∧ (x-1-j+d).Prime
  calc
    _ = ∑ j ∈ range (x-1+d+1), if good j then 1 else 0 := by
      apply sum_congr rfl
      intro j _
      rw [d_trunc,d_flags _ _ _ _ hx hk,d_flags _ _ _ _ hx hk]
      simp only [addr,Bool.false_eq_true,↓reduceIte]
      by_cases hj : j < x
      · rw [show x-1+d-j = x-1-j+d by omega]
        simp only [good,hj,true_and]
        by_cases ht : x-1-j+d < u
        · simp only [ht, show x-1-j+d < x by omega,true_and]
          split_ifs <;> first | rfl | tauto
        · simp [ht]
      · simp [good,hj]
    _ = ((range (x-1+d+1)).filter good).card := by simp
    _ = pairs u d := by
      unfold pairs
      refine card_bij (fun j _ => x-1-j) ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter,mem_range,good] at *
        exact ⟨by omega,hj.2.2⟩
      · intro i hi j hj he
        simp only [mem_filter,mem_range,good] at hi hj
        omega
      · intro p hp'
        simp only [mem_filter,mem_range,good] at *
        refine ⟨x-1-p,?_,by omega⟩
        rw [show x-1-(x-1-p) = p by omega]
        exact ⟨by omega,by omega,hp'.2⟩

theorem count_prime (i : ℕ) : Nat.count Nat.Prime (Nat.nth Nat.Prime i) = i :=
  Nat.count_nth fun hf => False.elim (Nat.infinite_setOfPred_prime hf)

theorem index_lt {p u : ℕ} (h : p < u) (hp : p.Prime) :
    Nat.count Nat.Prime p < Nat.count Nat.Prime u := by
  have hc := Nat.count_monotone Nat.Prime (show p+1 ≤ u from h)
  simpa [Nat.count_succ,hp] using hc

theorem prime_lt {i u : ℕ} (hi : i < Nat.count Nat.Prime u) :
    Nat.nth Nat.Prime i < u := by
  by_contra! h
  have := Nat.count_monotone Nat.Prime h
  rw [count_prime] at this
  omega

theorem freq_pairs (u d : ℕ) (hd : 1 ≤ d) :
    freq (Nat.count Nat.Prime u) d = pairs u d := by
  unfold freq pairs
  refine card_bij' (fun ij _ => Nat.nth Nat.Prime ij.1)
    (fun p _ => (Nat.count Nat.Prime p,Nat.count Nat.Prime (p+d))) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_filter,mem_product,mem_range] at *
    obtain ⟨⟨hi,hj⟩,_,he⟩ := hij
    rw [show Nat.nth Nat.Prime i + d = Nat.nth Nat.Prime j by omega]
    exact ⟨prime_lt hi,Nat.prime_nth_prime _,prime_lt hj,Nat.prime_nth_prime _⟩
  · intro p hp
    simp only [mem_filter,mem_product,mem_range] at *
    obtain ⟨hl,ha,hr,hb⟩ := hp
    rw [Nat.nth_count ha,Nat.nth_count hb]
    exact ⟨⟨index_lt hl ha,index_lt hr hb⟩,index_lt (by omega) ha,by omega⟩
  · rintro ⟨i,j⟩ hij
    simp only [mem_filter,mem_product,mem_range] at *
    obtain ⟨⟨hi,hj⟩,_,he⟩ := hij
    rw [show Nat.nth Nat.Prime i + d = Nat.nth Nat.Prime j by omega,count_prime,count_prime]
  · intro p hp
    exact Nat.nth_count (mem_filter.mp hp).2.1

theorem freq_mono (d : ℕ) : Monotone (fun n => freq n d) := by
  intro i j hij
  apply card_le_card
  apply filter_subset_filter
  exact product_subset_product (range_mono hij) (range_mono hij)

theorem champion_spec (n : ℕ) :
    1 ≤ champion n ∧ ∀ e : ℕ, 1 ≤ e → freq n e ≤ freq n (champion n) := by
  let s := Set.range fun i => freq n (i+1)
  have ub : BddAbove s := by
    refine ⟨n*n,?_⟩
    rintro _ ⟨i,rfl⟩
    unfold freq
    apply (card_filter_le _ _).trans
    simp
  obtain ⟨m,hm⟩ := Nat.sSup_mem (Set.range_nonempty _) ub
  unfold champion
  apply Nat.sInf_mem (s := {d | 1 ≤ d ∧ ∀ e : ℕ, 1 ≤ e → freq n e ≤ freq n d})
  refine ⟨m+1,by omega,?_⟩
  intro e he
  change freq n (m+1) = sSup s at hm
  rw [hm]
  exact le_csSup ub ⟨e-1,by simp [Nat.sub_add_cancel he]⟩

theorem shortest {n t : ℕ} (ht : 1 ≤ t) (h : freq n (champion n) ≤ freq n t) :
    champion n ≤ t :=
  Nat.sInf_le (s := {d | 1 ≤ d ∧ ∀ e : ℕ, 1 ≤ e → freq n e ≤ freq n d})
    ⟨ht,fun e he => ((champion_spec n).2 e he).trans h⟩

def Prim (t : ℕ) := t=1 ∨ t=2 ∨ t=6 ∨ t=30 ∨ t=210 ∨ t=2310 ∨ t=30030

theorem prim_implies {t : ℕ} (h : Prim t) : ∃ k : ℕ, t = ∏ i ∈ range k, Nat.nth Nat.Prime i := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    convert Nat.nth_count (p:=Nat.Prime) (n:=2) (by decide) using 2;decide
  have h1 : Nat.nth Nat.Prime 1 = 3 := by
    convert Nat.nth_count (p:=Nat.Prime) (n:=3) (by decide) using 2;decide
  have h2 : Nat.nth Nat.Prime 2 = 5 := by
    convert Nat.nth_count (p:=Nat.Prime) (n:=5) (by decide) using 2;decide
  have h3 : Nat.nth Nat.Prime 3 = 7 := by
    convert Nat.nth_count (p:=Nat.Prime) (n:=7) (by decide) using 2;decide
  have h4 : Nat.nth Nat.Prime 4 = 11 := by
    convert Nat.nth_count (p:=Nat.Prime) (n:=11) (by decide) using 2;decide
  have h5 : Nat.nth Nat.Prime 5 = 13 := by
    convert Nat.nth_count (p:=Nat.Prime) (n:=13) (by decide) using 2;decide
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp [h0]⟩
  · exact ⟨2,by norm_num [Finset.prod_range_succ,h0,h1]⟩
  · exact ⟨3,by norm_num [Finset.prod_range_succ,h0,h1,h2]⟩
  · exact ⟨4,by norm_num [Finset.prod_range_succ,h0,h1,h2,h3]⟩
  · exact ⟨5,by norm_num [Finset.prod_range_succ,h0,h1,h2,h3,h4]⟩
  · exact ⟨6,by norm_num [Finset.prod_range_succ,h0,h1,h2,h3,h4,h5]⟩

theorem read_pack {X i : ℕ} (f : ℕ → ℕ) (h : ∀ j ≤ i, f j < B)
    (hm : X ≡ pack B f (i+1) [MOD B^(i+1)]) : digit B X i = f i := by
  rw [d_alt,show X % B^(i+1) = _ from hm,
    Nat.mod_eq_of_lt (pack_lt _ (fun j hj => h j (by omega))),pack]
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_add_left _ _
  · rw [Nat.succ_mul, add_comm]
    exact Nat.add_lt_add_left (pack_lt _ (fun j hj => h j (by omega))) _

theorem d_add {X Y i : ℕ} (h : ∀ j ≤ i, digit B X j + digit B Y j < B) :
    digit B (X+Y) i = digit B X i + digit B Y i := by
  have he : ∀ n, pack B (fun j => digit B X j + digit B Y j) n =
      pack B (digit B X) n + pack B (digit B Y) n := by
    intro n
    induction n with
    | zero => simp [pack]
    | succ n ih => simp only [pack,ih];ring
  apply read_pack (fun j => digit B X j + digit B Y j) h
  rw [he]
  exact (digits_spec B X _).add (digits_spec B Y _)

theorem d_scale {c X i : ℕ} (h : ∀ j ≤ i, c * digit B X j < B) :
    digit B (c*X) i = c * digit B X i := by
  have he : ∀ n, pack B (fun j => c * digit B X j) n = c * pack B (digit B X) n := by
    intro n
    induction n with
    | zero => simp [pack]
    | succ n ih => simp only [pack,ih];ring
  apply read_pack (fun j => c * digit B X j) h
  rw [he]
  exact (digits_spec B X _).mul_left c

def watch (v : ℕ) := geom 1 v ^^^ (geom 1 v &&& exempt)
def bias (v t h : ℕ) := (half-h-1)*geom 1 v + geom 1 t

theorem d_exempt (i : ℕ) (hi : 1 ≤ i) (hp : ¬Prim i) : digit B exempt i = 0 := by
  unfold Prim at hp
  push Not at hp
  obtain ⟨h1,h2,h6,h30,h210,h2310,h30030⟩ := hp
  have hz : digit B 1 i = 0 := d_lt hi (by simp [bgt])
  simp only [exempt,d_or,d_unit,hz,if_neg h1,if_neg h2,if_neg h6,if_neg h30,
    if_neg h210,if_neg h2310,if_neg h30030]
  rfl

theorem d_watch {v i : ℕ} (hi : i < v) (hp : ¬Prim i) (hd : 1 ≤ i) :
    digit B (half*watch v) i = half := by
  have hw : ∀ j ≤ i, half * digit B (watch v) j < B := by
    intro j hj
    rw [watch,d_xor,d_and,d_geom,if_pos (by omega : j < v)]
    have hh : 1 &&& digit B exempt j ≤ 1 := Nat.and_le_left
    interval_cases w : 1 &&& digit B exempt j <;> decide
  rw [d_scale hw,watch,d_xor,d_and,d_geom,if_pos hi,d_exempt _ hd hp]
  rfl

theorem d_bias {v t h i : ℕ} (hi : i < v) :
    digit B (bias v t h) i = half-h-1+(if i<t then 1 else 0) := by
  have he : ∀ j ≤ i, digit B ((half-h-1)*geom 1 v) j = half-h-1 := by
    intro j hj
    have hg : ∀ q ≤ j, (half-h-1)*digit B (geom 1 v) q < B := by
      intro q hq
      rw [d_geom,if_pos (by omega : q < v),mul_one]
      unfold half B
      omega
    rw [d_scale hg,d_geom,if_pos (by omega : j < v),mul_one]
  rw [bias,d_add,he i le_rfl,d_geom]
  intro j hj
  rw [he j hj,d_geom]
  unfold half B
  split <;> omega

theorem high_clear {z : ℕ} (h : z < B) (hc : z &&& half = 0) : z < half := by
  by_contra! hge
  have ht : z / half = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using hge
    · exact h
  have hz : (z &&& half) / half = z / half &&& half / half :=
    Nat.and_div_two_pow (n:=20)
  rw [hc,ht] at hz
  exact (by decide : ¬ (0 / half = 1 &&& half / half)) hz

theorem upper {x k v t h d : ℕ} (hx : 2 ≤ x) (hk : x ≤ (k+2)^2)
    (hb : x < half) (hv : v ≤ x) (hd : 1 ≤ d) (hp : ¬Prim d)
    (hh : 1 ≤ h) (hh' : h < half)
    (he : (corr x k v + bias v t h) &&& (half*watch v) = 0) :
    pairs v d ≤ h ∧ (d < t → pairs v d < h) := by
  by_cases hdv : v ≤ d
  · rw [pairs_ge hdv];omega
  have hi : d < v := by omega
  have bound : ∀ j ≤ d, digit B (corr x k v) j + digit B (bias v t h) j < B := by
    intro j hj
    rw [corr_digit hx hk hb hv (by omega),d_bias (by omega)]
    have := pairs_le v j
    unfold B half at *
    split <;> omega
  have hz := congrArg (fun z => digit B z d) he
  rw [d_and,d_watch hi hp hd,d_add bound,show digit B 0 d = 0 by simp [digit]] at hz
  have ht := high_clear (bound d le_rfl) hz
  rw [corr_digit hx hk hb hv (by omega),d_bias hi] at ht
  split at ht <;> omega

def Covers (a b : ℕ) := ∀ n : ℕ, a ≤ n → n ≤ b → Prim (champion n)

theorem join {a b c : ℕ} (h : Covers a b) (h' : Covers (b+1) c) : Covers a c := by
  intro n ha hc
  by_cases hn : n ≤ b
  · exact h n ha hn
  · exact h' n (by omega) hc

theorem interval {x k a b u v t h : ℕ}
    (hw : 2 ≤ x ∧ x ≤ (k+2)^2 ∧ x < half ∧ u ≤ v ∧ v ≤ x ∧ 1 ≤ t ∧ t < x ∧
      Prim t ∧ 1 ≤ h ∧ h < half)
    (hc : check x k a b u v t h = true) : Covers a b := by
  obtain ⟨hx,hk,hb,hu,hv,ht,htx,htp,hh,hh'⟩ := hw
  have hux : u ≤ x := hu.trans hv
  have hx0 : 0 < x := by omega
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    single_digit,corr_digit hx hk hb hux hx0,corr_digit hx hk hb hv hx0,
    corr_digit hx hk hb hux htx,pairs_zero] at hc
  obtain ⟨⟨⟨ha,hb'⟩,hl⟩,he⟩ := hc
  intro n hna hnb
  by_contra hp
  obtain ⟨hd,hbest⟩ := champion_spec n
  have lo : h ≤ freq n t := by
    rw [←freq_pairs u _ ht] at hl
    exact hl.trans (freq_mono t (ha.trans hna))
  have hi : freq n (champion n) ≤ pairs v (champion n) := by
    rw [←freq_pairs v _ hd]
    exact freq_mono _ (hnb.trans hb')
  obtain ⟨h1,h2⟩ := upper hx hk hb hv hd hp hh hh' he
  have hs := shortest ht (hi.trans (h1.trans lo))
  have hs' : champion n < t := lt_of_le_of_ne hs (by intro h;rw [h] at hp;exact hp htp)
  exact (not_lt.mpr (lo.trans ((hbest t ht).trans hi))) (h2 hs')



-- Each group reuses the same pair of prime masks. Check it as a definition
-- so the large integer intermediates from different groups can be released.
private structure Checked (P : Prop) : Type where
  proof : P

private theorem split_checks {u v : Bool} (h : (u && v) = true) :
    u = true ∧ v = true := by simpa only [Bool.and_eq_true] using h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test0 : Checked ((check 740 27 2 4 4 8 1 1 &&
    check 740 27 5 6 12 14 2 2 &&
    check 740 27 7 8 18 20 2 3 &&
    check 740 27 9 12 24 38 6 5 &&
    check 740 27 13 15 42 48 6 7 &&
    check 740 27 16 20 54 72 6 10 &&
    check 740 27 21 25 74 98 6 13 &&
    check 740 27 26 29 102 110 6 15 &&
    check 740 27 30 37 114 158 6 19 &&
    check 740 27 38 42 164 182 6 22 &&
    check 740 27 43 47 192 212 30 25 &&
    check 740 27 48 54 224 252 30 29 &&
    check 740 27 55 61 258 284 30 33 &&
    check 740 27 62 72 294 360 30 38 &&
    check 740 27 73 84 368 434 30 44 &&
    check 740 27 85 95 440 500 30 52 &&
    check 740 27 96 103 504 564 30 58 &&
    check 740 27 104 110 570 602 30 60 &&
    check 740 27 111 121 608 662 30 67 &&
    check 740 27 122 131 674 740 30 73) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block0 : Covers 2 131 := by
  obtain ⟨r18, h19⟩ := split_checks test0.proof
  obtain ⟨r17, h18⟩ := split_checks r18
  obtain ⟨r16, h17⟩ := split_checks r17
  obtain ⟨r15, h16⟩ := split_checks r16
  obtain ⟨r14, h15⟩ := split_checks r15
  obtain ⟨r13, h14⟩ := split_checks r14
  obtain ⟨r12, h13⟩ := split_checks r13
  obtain ⟨r11, h12⟩ := split_checks r12
  obtain ⟨r10, h11⟩ := split_checks r11
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join (join
    (interval (by unfold Prim; decide) h0)
    (interval (by unfold Prim; decide) h1)) (join
    (interval (by unfold Prim; decide) h2) (join
    (interval (by unfold Prim; decide) h3)
    (interval (by unfold Prim; decide) h4)))) (join (join
    (interval (by unfold Prim; decide) h5)
    (interval (by unfold Prim; decide) h6)) (join
    (interval (by unfold Prim; decide) h7) (join
    (interval (by unfold Prim; decide) h8)
    (interval (by unfold Prim; decide) h9))))) (join (join (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)) (join
    (interval (by unfold Prim; decide) h12) (join
    (interval (by unfold Prim; decide) h13)
    (interval (by unfold Prim; decide) h14)))) (join (join
    (interval (by unfold Prim; decide) h15)
    (interval (by unfold Prim; decide) h16)) (join
    (interval (by unfold Prim; decide) h17) (join
    (interval (by unfold Prim; decide) h18)
    (interval (by unfold Prim; decide) h19))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test20 : Checked ((check 3878 62 132 137 744 774 30 77 &&
    check 3878 62 138 147 788 854 30 81 &&
    check 3878 62 148 156 858 912 30 85 &&
    check 3878 62 157 163 920 968 30 90 &&
    check 3878 62 164 176 972 1050 30 94 &&
    check 3878 62 177 190 1052 1152 30 102 &&
    check 3878 62 191 209 1154 1290 30 110 &&
    check 3878 62 210 234 1292 1482 30 119 &&
    check 3878 62 235 245 1484 1554 30 129 &&
    check 3878 62 246 254 1560 1610 210 134 &&
    check 3878 62 255 264 1614 1694 30 139 &&
    check 3878 62 265 282 1698 1832 30 145 &&
    check 3878 62 283 309 1848 2040 210 157 &&
    check 3878 62 310 335 2054 2252 210 170 &&
    check 3878 62 336 361 2268 2438 210 185 &&
    check 3878 62 362 395 2442 2712 210 197 &&
    check 3878 62 396 427 2714 2964 210 216 &&
    check 3878 62 428 461 2970 3260 210 234 &&
    check 3878 62 462 497 3272 3548 210 251 &&
    check 3878 62 498 537 3558 3878 210 270) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block20 : Covers 132 537 := by
  obtain ⟨r18, h19⟩ := split_checks test20.proof
  obtain ⟨r17, h18⟩ := split_checks r18
  obtain ⟨r16, h17⟩ := split_checks r17
  obtain ⟨r15, h16⟩ := split_checks r16
  obtain ⟨r14, h15⟩ := split_checks r15
  obtain ⟨r13, h14⟩ := split_checks r14
  obtain ⟨r12, h13⟩ := split_checks r13
  obtain ⟨r11, h12⟩ := split_checks r12
  obtain ⟨r10, h11⟩ := split_checks r11
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join (join
    (interval (by unfold Prim; decide) h0)
    (interval (by unfold Prim; decide) h1)) (join
    (interval (by unfold Prim; decide) h2) (join
    (interval (by unfold Prim; decide) h3)
    (interval (by unfold Prim; decide) h4)))) (join (join
    (interval (by unfold Prim; decide) h5)
    (interval (by unfold Prim; decide) h6)) (join
    (interval (by unfold Prim; decide) h7) (join
    (interval (by unfold Prim; decide) h8)
    (interval (by unfold Prim; decide) h9))))) (join (join (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)) (join
    (interval (by unfold Prim; decide) h12) (join
    (interval (by unfold Prim; decide) h13)
    (interval (by unfold Prim; decide) h14)))) (join (join
    (interval (by unfold Prim; decide) h15)
    (interval (by unfold Prim; decide) h16)) (join
    (interval (by unfold Prim; decide) h17) (join
    (interval (by unfold Prim; decide) h18)
    (interval (by unfold Prim; decide) h19))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test40 : Checked ((check 12908 113 538 581 3882 4242 210 293 &&
    check 12908 113 582 625 4244 4638 210 317 &&
    check 12908 113 626 664 4640 4968 210 337 &&
    check 12908 113 665 709 4970 5382 210 356 &&
    check 12908 113 710 755 5388 5742 210 380 &&
    check 12908 113 756 802 5744 6152 210 404 &&
    check 12908 113 803 847 6164 6554 210 428 &&
    check 12908 113 848 902 6564 7014 210 451 &&
    check 12908 113 903 966 7020 7604 210 479 &&
    check 12908 113 967 1017 7608 8090 210 504 &&
    check 12908 113 1018 1074 8094 8628 210 529 &&
    check 12908 113 1075 1133 8630 9138 210 556 &&
    check 12908 113 1134 1184 9152 9588 210 582 &&
    check 12908 113 1185 1235 9602 10068 210 607 &&
    check 12908 113 1236 1291 10070 10590 210 633 &&
    check 12908 113 1292 1350 10598 11150 210 660 &&
    check 12908 113 1351 1400 11160 11658 210 684 &&
    check 12908 113 1401 1446 11678 12074 210 704 &&
    check 12908 113 1447 1494 12098 12512 210 725 &&
    check 12908 113 1495 1536 12518 12908 210 747) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block40 : Covers 538 1536 := by
  obtain ⟨r18, h19⟩ := split_checks test40.proof
  obtain ⟨r17, h18⟩ := split_checks r18
  obtain ⟨r16, h17⟩ := split_checks r17
  obtain ⟨r15, h16⟩ := split_checks r16
  obtain ⟨r14, h15⟩ := split_checks r15
  obtain ⟨r13, h14⟩ := split_checks r14
  obtain ⟨r12, h13⟩ := split_checks r13
  obtain ⟨r11, h12⟩ := split_checks r12
  obtain ⟨r10, h11⟩ := split_checks r11
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join (join
    (interval (by unfold Prim; decide) h0)
    (interval (by unfold Prim; decide) h1)) (join
    (interval (by unfold Prim; decide) h2) (join
    (interval (by unfold Prim; decide) h3)
    (interval (by unfold Prim; decide) h4)))) (join (join
    (interval (by unfold Prim; decide) h5)
    (interval (by unfold Prim; decide) h6)) (join
    (interval (by unfold Prim; decide) h7) (join
    (interval (by unfold Prim; decide) h8)
    (interval (by unfold Prim; decide) h9))))) (join (join (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)) (join
    (interval (by unfold Prim; decide) h12) (join
    (interval (by unfold Prim; decide) h13)
    (interval (by unfold Prim; decide) h14)))) (join (join
    (interval (by unfold Prim; decide) h15)
    (interval (by unfold Prim; decide) h16)) (join
    (interval (by unfold Prim; decide) h17) (join
    (interval (by unfold Prim; decide) h18)
    (interval (by unfold Prim; decide) h19))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test60 : Checked ((check 21962 148 1537 1581 12912 13314 210 767 &&
    check 21962 148 1582 1627 13328 13758 210 789 &&
    check 21962 148 1628 1677 13760 14294 210 806 &&
    check 21962 148 1678 1741 14304 14868 210 831 &&
    check 21962 148 1742 1792 14870 15332 210 855 &&
    check 21962 148 1793 1836 15350 15740 210 878 &&
    check 21962 148 1837 1882 15750 16190 210 895 &&
    check 21962 148 1883 1924 16194 16634 210 914 &&
    check 21962 148 1925 1962 16650 17022 210 925 &&
    check 21962 148 1963 1994 17028 17342 210 938 &&
    check 21962 148 1995 2036 17352 17738 210 953 &&
    check 21962 148 2037 2067 17748 18044 210 970 &&
    check 21962 148 2068 2105 18048 18372 210 984 &&
    check 21962 148 2106 2164 18380 19052 210 1006 &&
    check 21962 148 2165 2225 19070 19610 210 1030 &&
    check 21962 148 2226 2265 19662 20024 210 1051 &&
    check 21962 148 2266 2312 20030 20480 210 1072 &&
    check 21962 148 2313 2362 20484 21012 210 1096 &&
    check 21962 148 2363 2408 21014 21482 210 1120 &&
    check 21962 148 2409 2461 21488 21962 210 1142) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block60 : Covers 1537 2461 := by
  obtain ⟨r18, h19⟩ := split_checks test60.proof
  obtain ⟨r17, h18⟩ := split_checks r18
  obtain ⟨r16, h17⟩ := split_checks r17
  obtain ⟨r15, h16⟩ := split_checks r16
  obtain ⟨r14, h15⟩ := split_checks r15
  obtain ⟨r13, h14⟩ := split_checks r14
  obtain ⟨r12, h13⟩ := split_checks r13
  obtain ⟨r11, h12⟩ := split_checks r12
  obtain ⟨r10, h11⟩ := split_checks r11
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join (join
    (interval (by unfold Prim; decide) h0)
    (interval (by unfold Prim; decide) h1)) (join
    (interval (by unfold Prim; decide) h2) (join
    (interval (by unfold Prim; decide) h3)
    (interval (by unfold Prim; decide) h4)))) (join (join
    (interval (by unfold Prim; decide) h5)
    (interval (by unfold Prim; decide) h6)) (join
    (interval (by unfold Prim; decide) h7) (join
    (interval (by unfold Prim; decide) h8)
    (interval (by unfold Prim; decide) h9))))) (join (join (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)) (join
    (interval (by unfold Prim; decide) h12) (join
    (interval (by unfold Prim; decide) h13)
    (interval (by unfold Prim; decide) h14)))) (join (join
    (interval (by unfold Prim; decide) h15)
    (interval (by unfold Prim; decide) h16)) (join
    (interval (by unfold Prim; decide) h17) (join
    (interval (by unfold Prim; decide) h18)
    (interval (by unfold Prim; decide) h19))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test80 : Checked ((check 33620 183 2462 2519 21978 22542 210 1167 &&
    check 33620 183 2520 2573 22544 23054 210 1190 &&
    check 33620 183 2574 2611 23058 23460 210 1210 &&
    check 33620 183 2612 2658 23474 23894 210 1226 &&
    check 33620 183 2659 2701 23900 24318 210 1246 &&
    check 33620 183 2702 2742 24330 24794 210 1264 &&
    check 33620 183 2743 2775 24800 25148 210 1277 &&
    check 33620 183 2776 2806 25154 25454 2310 1291 &&
    check 33620 183 2807 2838 25458 25772 2310 1305 &&
    check 33620 183 2839 2865 25794 26042 2310 1317 &&
    check 33620 183 2866 2914 26054 26558 2310 1334 &&
    check 33620 183 2915 2971 26562 27092 2310 1359 &&
    check 33620 183 2972 3020 27104 27692 2310 1384 &&
    check 33620 183 3021 3087 27698 28352 2310 1404 &&
    check 33620 183 3088 3167 28388 29138 2310 1433 &&
    check 33620 183 3168 3259 29148 30134 2310 1468 &&
    check 33620 183 3260 3346 30138 31064 2310 1506 &&
    check 33620 183 3347 3441 31070 32070 2310 1542 &&
    check 33620 183 3442 3526 32078 32910 2310 1581 &&
    check 33620 183 3527 3602 32912 33620 2310 1616) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block80 : Covers 2462 3602 := by
  obtain ⟨r18, h19⟩ := split_checks test80.proof
  obtain ⟨r17, h18⟩ := split_checks r18
  obtain ⟨r16, h17⟩ := split_checks r17
  obtain ⟨r15, h16⟩ := split_checks r16
  obtain ⟨r14, h15⟩ := split_checks r15
  obtain ⟨r13, h14⟩ := split_checks r14
  obtain ⟨r12, h13⟩ := split_checks r13
  obtain ⟨r11, h12⟩ := split_checks r12
  obtain ⟨r10, h11⟩ := split_checks r11
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join (join
    (interval (by unfold Prim; decide) h0)
    (interval (by unfold Prim; decide) h1)) (join
    (interval (by unfold Prim; decide) h2) (join
    (interval (by unfold Prim; decide) h3)
    (interval (by unfold Prim; decide) h4)))) (join (join
    (interval (by unfold Prim; decide) h5)
    (interval (by unfold Prim; decide) h6)) (join
    (interval (by unfold Prim; decide) h7) (join
    (interval (by unfold Prim; decide) h8)
    (interval (by unfold Prim; decide) h9))))) (join (join (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)) (join
    (interval (by unfold Prim; decide) h12) (join
    (interval (by unfold Prim; decide) h13)
    (interval (by unfold Prim; decide) h14)))) (join (join
    (interval (by unfold Prim; decide) h15)
    (interval (by unfold Prim; decide) h16)) (join
    (interval (by unfold Prim; decide) h17) (join
    (interval (by unfold Prim; decide) h18)
    (interval (by unfold Prim; decide) h19))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test100 : Checked ((check 58440 241 3603 3703 33624 34674 2310 1656 &&
    check 58440 241 3704 3802 34680 35798 2310 1701 &&
    check 58440 241 3803 3913 35802 36902 2310 1746 &&
    check 58440 241 3914 4042 36914 38300 2310 1800 &&
    check 58440 241 4043 4138 38304 39314 2310 1847 &&
    check 58440 241 4139 4225 39318 40232 2310 1889 &&
    check 58440 241 4226 4309 40238 41180 2310 1922 &&
    check 58440 241 4310 4406 41184 42158 2310 1962 &&
    check 58440 241 4407 4527 42170 43412 2310 2010 &&
    check 58440 241 4528 4630 43428 44538 2310 2058 &&
    check 58440 241 4631 4745 44544 45822 2310 2112 &&
    check 58440 241 4746 4845 45824 46890 2310 2158 &&
    check 58440 241 4846 4947 46902 48018 2310 2203 &&
    check 58440 241 4948 5057 48024 49200 2310 2244 &&
    check 58440 241 5058 5171 49202 50384 2310 2295 &&
    check 58440 241 5172 5303 50388 51830 2310 2344 &&
    check 58440 241 5304 5444 51840 53382 2310 2402 &&
    check 58440 241 5445 5579 53402 54870 2310 2466 &&
    check 58440 241 5580 5741 54878 56612 2310 2525 &&
    check 58440 241 5742 5917 56630 58440 2310 2597) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block100 : Covers 3603 5917 := by
  obtain ⟨r18, h19⟩ := split_checks test100.proof
  obtain ⟨r17, h18⟩ := split_checks r18
  obtain ⟨r16, h17⟩ := split_checks r17
  obtain ⟨r15, h16⟩ := split_checks r16
  obtain ⟨r14, h15⟩ := split_checks r15
  obtain ⟨r13, h14⟩ := split_checks r14
  obtain ⟨r12, h13⟩ := split_checks r13
  obtain ⟨r11, h12⟩ := split_checks r12
  obtain ⟨r10, h11⟩ := split_checks r11
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join (join
    (interval (by unfold Prim; decide) h0)
    (interval (by unfold Prim; decide) h1)) (join
    (interval (by unfold Prim; decide) h2) (join
    (interval (by unfold Prim; decide) h3)
    (interval (by unfold Prim; decide) h4)))) (join (join
    (interval (by unfold Prim; decide) h5)
    (interval (by unfold Prim; decide) h6)) (join
    (interval (by unfold Prim; decide) h7) (join
    (interval (by unfold Prim; decide) h8)
    (interval (by unfold Prim; decide) h9))))) (join (join (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)) (join
    (interval (by unfold Prim; decide) h12) (join
    (interval (by unfold Prim; decide) h13)
    (interval (by unfold Prim; decide) h14)))) (join (join
    (interval (by unfold Prim; decide) h15)
    (interval (by unfold Prim; decide) h16)) (join
    (interval (by unfold Prim; decide) h17) (join
    (interval (by unfold Prim; decide) h18)
    (interval (by unfold Prim; decide) h19))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test120 : Checked ((check 104244 322 5918 6085 58442 60294 2310 2673 &&
    check 104244 322 6086 6251 60318 62192 2310 2744 &&
    check 104244 322 6252 6443 62202 64374 2310 2814 &&
    check 104244 322 6444 6637 64382 66570 2310 2889 &&
    check 104244 322 6638 6847 66572 68900 2310 2972 &&
    check 104244 322 6848 7074 68904 71420 2310 3068 &&
    check 104244 322 7075 7313 71430 74144 2310 3168 &&
    check 104244 322 7314 7552 74150 76820 2310 3263 &&
    check 104244 322 7553 7798 76830 79610 2310 3359 &&
    check 104244 322 7799 8047 79614 82280 2310 3469 &&
    check 104244 322 8048 8298 82302 85224 2310 3572 &&
    check 104244 322 8299 8544 85230 88002 2310 3680 &&
    check 104244 322 8545 8752 88004 90398 2310 3779 &&
    check 104244 322 8753 8945 90402 92628 2310 3859 &&
    check 104244 322 8946 9145 92640 94842 2310 3937 &&
    check 104244 322 9146 9311 94848 96738 2310 4015 &&
    check 104244 322 9312 9479 96740 98732 2310 4085 &&
    check 104244 322 9480 9668 98738 100938 2310 4164 &&
    check 104244 322 9669 9810 100944 102452 2310 4226 &&
    check 104244 322 9811 9957 102462 104244 2310 4290) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block120 : Covers 5918 9957 := by
  obtain ⟨r18, h19⟩ := split_checks test120.proof
  obtain ⟨r17, h18⟩ := split_checks r18
  obtain ⟨r16, h17⟩ := split_checks r17
  obtain ⟨r15, h16⟩ := split_checks r16
  obtain ⟨r14, h15⟩ := split_checks r15
  obtain ⟨r13, h14⟩ := split_checks r14
  obtain ⟨r12, h13⟩ := split_checks r13
  obtain ⟨r11, h12⟩ := split_checks r12
  obtain ⟨r10, h11⟩ := split_checks r11
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join (join
    (interval (by unfold Prim; decide) h0)
    (interval (by unfold Prim; decide) h1)) (join
    (interval (by unfold Prim; decide) h2) (join
    (interval (by unfold Prim; decide) h3)
    (interval (by unfold Prim; decide) h4)))) (join (join
    (interval (by unfold Prim; decide) h5)
    (interval (by unfold Prim; decide) h6)) (join
    (interval (by unfold Prim; decide) h7) (join
    (interval (by unfold Prim; decide) h8)
    (interval (by unfold Prim; decide) h9))))) (join (join (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)) (join
    (interval (by unfold Prim; decide) h12) (join
    (interval (by unfold Prim; decide) h13)
    (interval (by unfold Prim; decide) h14)))) (join (join
    (interval (by unfold Prim; decide) h15)
    (interval (by unfold Prim; decide) h16)) (join
    (interval (by unfold Prim; decide) h17) (join
    (interval (by unfold Prim; decide) h18)
    (interval (by unfold Prim; decide) h19))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test140 : Checked ((check 136320 369 9958 10097 104282 105908 2310 4350 &&
    check 136320 369 10098 10207 105914 107100 2310 4398 &&
    check 136320 369 10208 10356 107102 108924 2310 4451 &&
    check 136320 369 10357 10474 108930 110292 2310 4504 &&
    check 136320 369 10475 10600 110312 111782 2310 4551 &&
    check 136320 369 10601 10739 111792 113358 2310 4604 &&
    check 136320 369 10740 10885 113360 115152 2310 4659 &&
    check 136320 369 10886 11035 115154 116912 2310 4721 &&
    check 136320 369 11036 11188 116924 118682 2310 4781 &&
    check 136320 369 11189 11335 118688 120402 2310 4843 &&
    check 136320 369 11336 11504 120414 122280 2310 4903 &&
    check 136320 369 11505 11625 122300 123708 2310 4959 &&
    check 136320 369 11626 11756 123720 125244 2310 5012 &&
    check 136320 369 11757 11873 125262 126614 2310 5065 &&
    check 136320 369 11874 11998 126632 128160 2310 5113 &&
    check 136320 369 11999 12146 128174 129794 2310 5173 &&
    check 136320 369 12147 12267 129804 131298 2310 5224 &&
    check 136320 369 12268 12420 131304 133074 2310 5280 &&
    check 136320 369 12421 12571 133088 134922 2310 5338 &&
    check 136320 369 12572 12692 134924 136320 2310 5387) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block140 : Covers 9958 12692 := by
  obtain ⟨r18, h19⟩ := split_checks test140.proof
  obtain ⟨r17, h18⟩ := split_checks r18
  obtain ⟨r16, h17⟩ := split_checks r17
  obtain ⟨r15, h16⟩ := split_checks r16
  obtain ⟨r14, h15⟩ := split_checks r15
  obtain ⟨r13, h14⟩ := split_checks r14
  obtain ⟨r12, h13⟩ := split_checks r13
  obtain ⟨r11, h12⟩ := split_checks r12
  obtain ⟨r10, h11⟩ := split_checks r11
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join (join
    (interval (by unfold Prim; decide) h0)
    (interval (by unfold Prim; decide) h1)) (join
    (interval (by unfold Prim; decide) h2) (join
    (interval (by unfold Prim; decide) h3)
    (interval (by unfold Prim; decide) h4)))) (join (join
    (interval (by unfold Prim; decide) h5)
    (interval (by unfold Prim; decide) h6)) (join
    (interval (by unfold Prim; decide) h7) (join
    (interval (by unfold Prim; decide) h8)
    (interval (by unfold Prim; decide) h9))))) (join (join (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)) (join
    (interval (by unfold Prim; decide) h12) (join
    (interval (by unfold Prim; decide) h13)
    (interval (by unfold Prim; decide) h14)))) (join (join
    (interval (by unfold Prim; decide) h15)
    (interval (by unfold Prim; decide) h16)) (join
    (interval (by unfold Prim; decide) h17) (join
    (interval (by unfold Prim; decide) h18)
    (interval (by unfold Prim; decide) h19))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test160 : Checked ((check 165314 406 12693 12813 136328 137640 2310 5435 &&
    check 165314 406 12814 12945 137654 139298 2310 5482 &&
    check 165314 406 12946 13081 139302 140814 2310 5540 &&
    check 165314 406 13082 13202 140828 142190 2310 5593 &&
    check 165314 406 13203 13338 142194 143948 2310 5645 &&
    check 165314 406 13339 13469 143954 145548 2310 5699 &&
    check 165314 406 13470 13595 145550 147048 2310 5751 &&
    check 165314 406 13596 13706 147074 148404 2310 5795 &&
    check 165314 406 13707 13832 148412 149804 2310 5842 &&
    check 165314 406 13833 13949 149828 151190 2310 5894 &&
    check 165314 406 13950 14040 151202 152198 2310 5932 &&
    check 165314 406 14041 14155 152204 153530 2310 5972 &&
    check 165314 406 14156 14241 153534 154620 2310 6010 &&
    check 165314 406 14242 14352 154622 155862 2310 6051 &&
    check 165314 406 14353 14502 155864 157770 2310 6102 &&
    check 165314 406 14503 14627 157772 159362 2310 6157 &&
    check 165314 406 14628 14725 159390 160508 2310 6199 &&
    check 165314 406 14726 14855 160542 162018 2310 6243 &&
    check 165314 406 14856 14979 162054 163574 2310 6289 &&
    check 165314 406 14980 15116 163602 165314 2310 6339) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block160 : Covers 12693 15116 := by
  obtain ⟨r18, h19⟩ := split_checks test160.proof
  obtain ⟨r17, h18⟩ := split_checks r18
  obtain ⟨r16, h17⟩ := split_checks r17
  obtain ⟨r15, h16⟩ := split_checks r16
  obtain ⟨r14, h15⟩ := split_checks r15
  obtain ⟨r13, h14⟩ := split_checks r14
  obtain ⟨r12, h13⟩ := split_checks r13
  obtain ⟨r11, h12⟩ := split_checks r12
  obtain ⟨r10, h11⟩ := split_checks r11
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join (join
    (interval (by unfold Prim; decide) h0)
    (interval (by unfold Prim; decide) h1)) (join
    (interval (by unfold Prim; decide) h2) (join
    (interval (by unfold Prim; decide) h3)
    (interval (by unfold Prim; decide) h4)))) (join (join
    (interval (by unfold Prim; decide) h5)
    (interval (by unfold Prim; decide) h6)) (join
    (interval (by unfold Prim; decide) h7) (join
    (interval (by unfold Prim; decide) h8)
    (interval (by unfold Prim; decide) h9))))) (join (join (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)) (join
    (interval (by unfold Prim; decide) h12) (join
    (interval (by unfold Prim; decide) h13)
    (interval (by unfold Prim; decide) h14)))) (join (join
    (interval (by unfold Prim; decide) h15)
    (interval (by unfold Prim; decide) h16)) (join
    (interval (by unfold Prim; decide) h17) (join
    (interval (by unfold Prim; decide) h18)
    (interval (by unfold Prim; decide) h19))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test180 : Checked ((check 188300 433 15117 15252 165318 166974 2310 6393 &&
    check 188300 433 15253 15380 166980 168560 2310 6446 &&
    check 188300 433 15381 15513 168600 170198 2310 6499 &&
    check 188300 433 15514 15643 170208 171714 2310 6548 &&
    check 188300 433 15644 15817 171720 173808 2310 6599 &&
    check 188300 433 15818 15995 173820 176042 2310 6663 &&
    check 188300 433 15996 16144 176048 177824 2310 6728 &&
    check 188300 433 16145 16280 177840 179382 2310 6783 &&
    check 188300 433 16281 16455 179384 181550 2310 6846 &&
    check 188300 433 16456 16627 181554 183512 2310 6917 &&
    check 188300 433 16628 16816 183524 185798 2310 6985 &&
    check 188300 433 16817 17021 185814 188300 2310 7065) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block180 : Covers 15117 17021 := by
  obtain ⟨r10, h11⟩ := split_checks test180.proof
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join
    (interval (by unfold Prim; decide) h0) (join
    (interval (by unfold Prim; decide) h1)
    (interval (by unfold Prim; decide) h2))) (join
    (interval (by unfold Prim; decide) h3) (join
    (interval (by unfold Prim; decide) h4)
    (interval (by unfold Prim; decide) h5)))) (join (join
    (interval (by unfold Prim; decide) h6) (join
    (interval (by unfold Prim; decide) h7)
    (interval (by unfold Prim; decide) h8))) (join
    (interval (by unfold Prim; decide) h9) (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test192 : Checked ((check 230612 480 17022 17248 188304 191034 2310 7151 &&
    check 230612 480 17249 17496 191040 193952 2310 7242 &&
    check 230612 480 17497 17741 193958 197078 2310 7343 &&
    check 230612 480 17742 18025 197084 200484 2310 7449 &&
    check 230612 480 18026 18279 200514 203664 2310 7559 &&
    check 230612 480 18280 18587 203670 207470 2310 7661 &&
    check 230612 480 18588 18909 207480 211214 2310 7774 &&
    check 230612 480 18910 19202 211218 214832 2310 7900 &&
    check 230612 480 19203 19511 214850 218820 2310 8025 &&
    check 230612 480 19512 19833 218834 222714 2310 8141 &&
    check 230612 480 19834 20177 222732 226914 2310 8267 &&
    check 230612 480 20178 20491 226938 230612 2310 8390) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block192 : Covers 17022 20491 := by
  obtain ⟨r10, h11⟩ := split_checks test192.proof
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join
    (interval (by unfold Prim; decide) h0) (join
    (interval (by unfold Prim; decide) h1)
    (interval (by unfold Prim; decide) h2))) (join
    (interval (by unfold Prim; decide) h3) (join
    (interval (by unfold Prim; decide) h4)
    (interval (by unfold Prim; decide) h5)))) (join (join
    (interval (by unfold Prim; decide) h6) (join
    (interval (by unfold Prim; decide) h7)
    (interval (by unfold Prim; decide) h8))) (join
    (interval (by unfold Prim; decide) h9) (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test204 : Checked ((check 282300 531 20492 20785 230648 234464 2310 8508 &&
    check 282300 531 20786 21132 234468 238878 2310 8634 &&
    check 282300 531 21133 21464 238880 242924 2310 8757 &&
    check 282300 531 21465 21752 242928 246512 2310 8870 &&
    check 282300 531 21753 22054 246524 250074 2310 8976 &&
    check 282300 531 22055 22337 250092 253742 2310 9088 &&
    check 282300 531 22338 22680 253752 258068 2310 9203 &&
    check 282300 531 22681 23059 258102 262884 2310 9338 &&
    check 282300 531 23060 23473 262898 267804 2310 9484 &&
    check 282300 531 23474 23847 267812 272450 2310 9641 &&
    check 282300 531 23848 24217 272454 277178 2310 9782 &&
    check 282300 531 24218 24627 277184 282300 2310 9924) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block204 : Covers 20492 24627 := by
  obtain ⟨r10, h11⟩ := split_checks test204.proof
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join
    (interval (by unfold Prim; decide) h0) (join
    (interval (by unfold Prim; decide) h1)
    (interval (by unfold Prim; decide) h2))) (join
    (interval (by unfold Prim; decide) h3) (join
    (interval (by unfold Prim; decide) h4)
    (interval (by unfold Prim; decide) h5)))) (join (join
    (interval (by unfold Prim; decide) h6) (join
    (interval (by unfold Prim; decide) h7)
    (interval (by unfold Prim; decide) h8))) (join
    (interval (by unfold Prim; decide) h9) (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test216 : Checked ((check 334488 578 24628 25007 282308 287180 2310 10064 &&
    check 334488 578 25008 25379 287192 291900 2310 10203 &&
    check 334488 578 25380 25771 291902 296982 2310 10333 &&
    check 334488 578 25772 26129 296984 301592 2310 10471 &&
    check 334488 578 26130 26452 301602 305490 2310 10593 &&
    check 334488 578 26453 26799 305498 309978 2310 10715 &&
    check 334488 578 26800 27098 309990 313764 2310 10834 &&
    check 334488 578 27099 27403 313778 317588 2310 10939 &&
    check 334488 578 27404 27722 317592 321398 2310 11063 &&
    check 334488 578 27723 28043 321404 325454 2310 11195 &&
    check 334488 578 28044 28389 325460 329790 2310 11325 &&
    check 334488 578 28390 28755 329802 334488 2310 11453) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block216 : Covers 24628 28755 := by
  obtain ⟨r10, h11⟩ := split_checks test216.proof
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join
    (interval (by unfold Prim; decide) h0) (join
    (interval (by unfold Prim; decide) h1)
    (interval (by unfold Prim; decide) h2))) (join
    (interval (by unfold Prim; decide) h3) (join
    (interval (by unfold Prim; decide) h4)
    (interval (by unfold Prim; decide) h5)))) (join (join
    (interval (by unfold Prim; decide) h6) (join
    (interval (by unfold Prim; decide) h7)
    (interval (by unfold Prim; decide) h8))) (join
    (interval (by unfold Prim; decide) h9) (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test228 : Checked ((check 391022 625 28756 29105 334494 338840 2310 11586 &&
    check 391022 625 29106 29442 338852 343290 2310 11709 &&
    check 391022 625 29443 29807 343304 347900 2310 11839 &&
    check 391022 625 29808 30145 347930 352134 2310 11977 &&
    check 391022 625 30146 30470 352182 356198 2310 12091 &&
    check 391022 625 30471 30784 356220 360324 2310 12206 &&
    check 391022 625 30785 31158 360338 365214 2310 12324 &&
    check 391022 625 31159 31525 365232 370022 2310 12459 &&
    check 391022 625 31526 31929 370034 375248 2310 12604 &&
    check 391022 625 31930 32317 375252 380252 2310 12745 &&
    check 391022 625 32318 32730 380268 385590 2310 12890 &&
    check 391022 625 32731 33151 385592 391022 2310 13050) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block228 : Covers 28756 33151 := by
  obtain ⟨r10, h11⟩ := split_checks test228.proof
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join
    (interval (by unfold Prim; decide) h0) (join
    (interval (by unfold Prim; decide) h1)
    (interval (by unfold Prim; decide) h2))) (join
    (interval (by unfold Prim; decide) h3) (join
    (interval (by unfold Prim; decide) h4)
    (interval (by unfold Prim; decide) h5)))) (join (join
    (interval (by unfold Prim; decide) h6) (join
    (interval (by unfold Prim; decide) h7)
    (interval (by unfold Prim; decide) h8))) (join
    (interval (by unfold Prim; decide) h9) (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test240 : Checked ((check 483248 695 33152 33585 391032 396480 2310 13201 &&
    check 483248 695 33586 34032 396510 402372 2310 13363 &&
    check 483248 695 34033 34441 402380 407858 2310 13521 &&
    check 483248 695 34442 34898 407862 413780 2310 13679 &&
    check 483248 695 34899 35394 413784 420042 2310 13848 &&
    check 483248 695 35395 35919 420048 426920 30030 14057 &&
    check 483248 695 35920 36486 426932 434082 30030 14274 &&
    check 483248 695 36487 37094 434088 442008 30030 14497 &&
    check 483248 695 37095 37775 442010 450798 30030 14739 &&
    check 483248 695 37776 38558 450800 461310 30030 15018 &&
    check 483248 695 38559 39416 461318 472334 30030 15318 &&
    check 483248 695 39417 40259 472350 483248 30030 15638) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block240 : Covers 33152 40259 := by
  obtain ⟨r10, h11⟩ := split_checks test240.proof
  obtain ⟨r9, h10⟩ := split_checks r10
  obtain ⟨r8, h9⟩ := split_checks r9
  obtain ⟨r7, h8⟩ := split_checks r8
  obtain ⟨r6, h7⟩ := split_checks r7
  obtain ⟨r5, h6⟩ := split_checks r6
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join (join
    (interval (by unfold Prim; decide) h0) (join
    (interval (by unfold Prim; decide) h1)
    (interval (by unfold Prim; decide) h2))) (join
    (interval (by unfold Prim; decide) h3) (join
    (interval (by unfold Prim; decide) h4)
    (interval (by unfold Prim; decide) h5)))) (join (join
    (interval (by unfold Prim; decide) h6) (join
    (interval (by unfold Prim; decide) h7)
    (interval (by unfold Prim; decide) h8))) (join
    (interval (by unfold Prim; decide) h9) (join
    (interval (by unfold Prim; decide) h10)
    (interval (by unfold Prim; decide) h11)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test252 : Checked ((check 592602 769 40260 41187 483252 495438 30030 15963 &&
    check 592602 769 41188 42177 495450 508490 30030 16333 &&
    check 592602 769 42178 43262 508500 522570 30030 16708 &&
    check 592602 769 43263 44416 522602 537854 30030 17137 &&
    check 592602 769 44417 45666 537878 554574 30030 17576 &&
    check 592602 769 45667 47076 554598 573264 30030 18073 &&
    check 592602 769 47077 48538 573278 592602 30030 18603) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block252 : Covers 40260 48538 := by
  obtain ⟨r5, h6⟩ := split_checks test252.proof
  obtain ⟨r4, h5⟩ := split_checks r5
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join
    (interval (by unfold Prim; decide) h0) (join
    (interval (by unfold Prim; decide) h1)
    (interval (by unfold Prim; decide) h2))) (join (join
    (interval (by unfold Prim; decide) h3)
    (interval (by unfold Prim; decide) h4)) (join
    (interval (by unfold Prim; decide) h5)
    (interval (by unfold Prim; decide) h6))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def test259 : Checked ((check 746774 864 48539 50139 592610 613700 30030 19173 &&
    check 746774 864 50140 51937 613734 637842 30030 19809 &&
    check 746774 864 51938 54042 637874 666230 30030 20521 &&
    check 746774 864 54043 56293 666234 696504 30030 21333 &&
    check 746774 864 56294 58632 696518 727880 30030 22180 &&
    check 746774 864 58633 60000 727892 746774 30030 23055) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem block259 : Covers 48539 60000 := by
  obtain ⟨r4, h5⟩ := split_checks test259.proof
  obtain ⟨r3, h4⟩ := split_checks r4
  obtain ⟨r2, h3⟩ := split_checks r3
  obtain ⟨r1, h2⟩ := split_checks r2
  obtain ⟨h0, h1⟩ := split_checks r1
  exact (join (join
    (interval (by unfold Prim; decide) h0) (join
    (interval (by unfold Prim; decide) h1)
    (interval (by unfold Prim; decide) h2))) (join
    (interval (by unfold Prim; decide) h3) (join
    (interval (by unfold Prim; decide) h4)
    (interval (by unfold Prim; decide) h5))))

private theorem all_cases : Covers 2 60000 :=
  (join (join (join (join block0 block20) (join block40 block60)) (join (join block80 block100) (join block120 block140))) (join (join (join block160 block180) (join block192 block204)) (join (join block216 block228) (join block240 (join block252 block259)))))

end A338869Check

theorem OMA.solution : OMA.R_oeis_a338869_R1.H1 := by
  intro n hn h
  exact A338869Check.prim_implies (A338869Check.all_cases n hn h)
