import OMAReductions.R_oeis_a092950_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @yxchen-leo
/-!
# Two sharp first-prime bounds for A092950

For 2 ≤ n ≤ 2100001, use the zero-based time j in the statement.
* Even starts have first prime time at most 797, with equality only at 914428.
* Odd starts have first prime time at most 204, with equality only at 1726543.

The earlier reductions include @damred's odd-index prime sieve (#248031).
The balanced union and odd-time substitution below adapt those lemmas.
The geometric mask and factorial test adapt @Falcury and @huurou on
A247225 (including #374731), via my local PrimeStripes module. See
also the factorial sieve in the preceding step and the overlapping
range up to 2097152 in @PythonProgrammer77's #400913.

Here the key for odd starts is to combine both kinds of time. For
n = 2s+1 the shifts are triangular numbers in a sieve of 2i+1 and
pronic numbers in a sieve of 4i+3. For n = 2s only a sieve of 4i+1
is needed away from the short initial range. In each parity class
we leave out just the prospective maximizer and check it separately.

The short-range table packs one valid time per start 2, ..., 799
in seven bits. Each of the two extremal tables packs a proper divisor
at every earlier time in eleven bits. To regenerate, take the least
valid time or least prime factor, least significant field first.
The kernel checks all data. No assertion is made about the infinite tail.
-/

namespace PrimeTimes

/-- A bounded sieve flag. The proof uses only the elementary square-root test. -/
def small (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.beq (p.gcd p.sqrt.factorial) 1

theorem small_prime {p : ℕ} (h : small p = true) : p.Prime := by
  rw [small, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro k hk hs hd
  have t := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hs)
  rw [h.2, Nat.dvd_one] at t
  omega

/-- The bits up through position w are one precisely at multiples of p. -/
def stripe (w p : ℕ) : ℕ := (2^(p*(w/p+1))-1)/(2^p-1)

theorem geometric {p : ℕ} (hp : 0 < p) (n m : ℕ) (hm : m < p*n) :
    (∑ j ∈ Finset.range n, ((2:ℕ)^p)^j).testBit m = true ↔ p ∣ m := by
  induction n generalizing m with
  | zero => simp at hm
  | succ n ih =>
    rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _
      (Nat.one_lt_pow hp.ne' (by decide : 1 < (2:ℕ)))]
    split
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact dvd_zero _
      · intro hd
        by_contra h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
        omega
    · rw [Nat.mul_succ] at hm
      rw [ih (m-p) (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl p)]

theorem stripe_iff {w p m : ℕ} (hp : 0 < p) (hm : m ≤ w) :
    (stripe w p).testBit m = true ↔ p ∣ m := by
  have h : 1 < (2:ℕ)^p := Nat.one_lt_pow hp.ne' (by decide)
  rw [stripe, Nat.pow_mul, ← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega)]
  apply geometric hp
  have d := Nat.mod_add_div w p
  have r := Nat.mod_lt w hp
  rw [Nat.mul_succ]
  omega

/-- Balanced bitwise union over `[a, a + 2^k)`. -/
def combine (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | k+1 => combine f a k ||| combine f (a+2^k) k

theorem combine_bit (f : ℕ → ℕ) (a k j : ℕ) :
    (combine f a k).testBit j = true ↔
      ∃ i, a ≤ i ∧ i < a+2^k ∧ (f i).testBit j = true := by
  induction k generalizing a with
  | zero =>
    simp only [combine, pow_zero]
    constructor
    · exact fun h => ⟨a, le_rfl, by omega, h⟩
    · rintro ⟨i, h₁, h₂, h⟩
      rwa [show a = i by omega]
  | succ k ih =>
    rw [combine, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ]
    constructor
    · rintro (⟨i, h₁, h₂, h⟩ | ⟨i, h₁, h₂, h⟩) <;> exact ⟨i, by omega, by omega, h⟩
    · rintro ⟨i, h₁, h₂, h⟩
      by_cases hi : i < a+2^k
      · exact Or.inl ⟨i, h₁, hi, h⟩
      · exact Or.inr ⟨i, by omega, by omega, h⟩

end PrimeTimes

namespace PrimeTimes

/-- Keep odd primes by a small-prime prefilter. Extra divisors are harmless. -/
def pass (d : ℕ) : Bool :=
  let p := 2*d+1
  Nat.ble p 47 || Nat.beq (Nat.gcd p (Nat.factorial 47)) 1

/-- Mark bit f(d) and then every (2d+1)st bit through w. -/
def stamp (w : ℕ) (f : ℕ → ℕ) (d : ℕ) : ℕ :=
  if f d ≤ w ∧ pass d = true then stripe (w - f d) (2*d+1) <<< f d else 0

def sieve (w : ℕ) (f : ℕ → ℕ) : ℕ :=
  combine (stamp w f) 1 11 ^^^ (2^(w+1)-1)

def move (m : ℕ) (g : ℕ → ℕ) (r : ℕ) : ℕ :=
  combine (fun k => if k < r then m >>> g k else 0) 0 8

def double (d : ℕ) := 2*d*(d+1)
def plusOne (d : ℕ) := d*(d+1)
def plusThree (d : ℕ) := d*(d+2)
def triangle (k : ℕ) := k*(k+1)/2

def requested (s : ℕ) : ℕ :=
  (2^1050001-1) ^^^ (2^400-1) ^^^ (1 <<< s)

def both : ℕ :=
  move (sieve 1055300 double) triangle 102 |||
    move (sieve 1052600 plusThree) plusOne 51

def single : ℕ := move (sieve 1090000 plusOne) plusOne 199

end PrimeTimes


namespace PrimeTimes

lemma pass_prime {d : ℕ} (hp : (2*d+1).Prime) : pass d = true := by
  simp only [pass, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq]
  by_cases h : 2*d+1 ≤ 47
  · exact Or.inl h
  · exact Or.inr (hp.coprime_iff_not_dvd.mpr (fun ht => h (hp.dvd_factorial.mp ht)))

/-- Affine progressions with slope 2 or 4. Each odd divisor must have a
starting bit for which the corresponding term is divisible by it. -/
def Starts (a b : ℕ) (f : ℕ → ℕ) : Prop :=
  (a = 2 ∨ a = 4) ∧ (b = 1 ∨ b = 3) ∧
  ∀ d i : ℕ, (2*d+1)^2 ≤ a*i+b → 2*d+1 ∣ a*i+b →
    f d ≤ i ∧ 2*d+1 ∣ a*f d+b

lemma startD : Starts 2 1 double := by
  refine ⟨.inl rfl, .inl rfl, ?_⟩
  intro d i h _
  have e : 2*double d+1=(2*d+1)^2 := by unfold double; ring
  exact ⟨by omega, by rw [e]; exact dvd_pow_self _ (by decide)⟩

lemma startA : Starts 4 1 plusOne := by
  refine ⟨.inr rfl, .inl rfl, ?_⟩
  intro d i h _
  have e : 4*plusOne d+1=(2*d+1)^2 := by unfold plusOne; ring
  exact ⟨by omega, by rw [e]; exact dvd_pow_self _ (by decide)⟩

lemma startB : Starts 4 3 plusThree := by
  refine ⟨.inr rfl, .inr rfl, ?_⟩
  intro d i h hx
  have e : 4*plusThree d+3=(2*d+1)*(2*d+3) := by unfold plusThree; ring
  refine ⟨?_, by rw [e]; exact dvd_mul_right _ _⟩
  obtain ⟨q,hq⟩ := hx
  have qo : Odd q := (show Odd (4*i+3) from ⟨2*i+1, by omega⟩).of_dvd_nat
    ⟨2*d+1,by rw [hq, mul_comm]⟩
  have ge : 2*d+1 ≤ q := by
    rw [hq, pow_two] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have ne : q ≠ 2*d+1 := by
    intro he
    rw [he,show (2*d+1)*(2*d+1)=4*(d*(d+1))+1 by ring] at hq
    omega
  obtain ⟨k,hk⟩ := qo
  have := Nat.mul_le_mul_left (2*d+1) (show 2*d+3 ≤ q by omega)
  omega

lemma use_sieve {w a b i : ℕ} {f : ℕ → ℕ}
    (hs : Starts a b f) (hw : w ≤ 1090000) (hi : i ≤ w) (hl : 0 < i)
    (h : (sieve w f).testBit i = true) : (a*i+b).Prime := by
  obtain ⟨ha,hb,dvd⟩ := hs
  have hz : 1 < a*i+b ∧ a*i+b ≤ 4360003 ∧ Odd (a*i+b) := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rw [Nat.odd_iff] <;> omega
  by_contra hn
  let p := (a*i+b).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ a*i+b := Nat.minFac_dvd _
  obtain ⟨d,ed⟩ := hz.2.2.of_dvd_nat hd
  have sq : p^2 ≤ a*i+b := Nat.minFac_sq_le_self (by omega) hn
  have ld : 1 ≤ d := by have := hp.two_le; omega
  have ud : d < 1+2^11 := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show 4099 ≤ p by omega) 2
    omega
  rw [ed] at hp hd sq
  obtain ⟨fi,hf⟩ := dvd d i sq hd
  have hdiv : 2*d+1 ∣ a*(i-f d) := by
    rw [Nat.mul_sub_left_distrib, ← Nat.add_sub_add_right (a*i) b (a*f d)]
    exact Nat.dvd_sub hd hf
  have na : ¬ 2*d+1 ∣ a := by
    have ht : ¬ 2*d+1 ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
    rcases ha with rfl|rfl
    · exact ht
    · intro h4
      exact (hp.dvd_mul.mp (show 2*d+1 ∣ 2*2 from h4)).elim ht ht
  have mark : (combine (stamp w f) 1 11).testBit i = true := by
    refine (combine_bit _ _ _ _).mpr ⟨d,ld,ud,?_⟩
    rw [stamp, if_pos ⟨fi.trans hi,pass_prime hp⟩, Nat.testBit_shiftLeft, Bool.and_eq_true]
    exact ⟨decide_eq_true fi, (stripe_iff hp.pos (Nat.sub_le_sub_right hi _)).mpr
      ((hp.dvd_mul.mp hdiv).resolve_left na)⟩
  simp [sieve, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, mark, show i < w+1 by omega] at h

lemma moved {m i r : ℕ} {g : ℕ → ℕ} (h : (move m g r).testBit i = true) :
    ∃ k < r, m.testBit (g k+i) = true := by
  obtain ⟨k,_,_,hk⟩ := (combine_bit _ _ _ _).mp h
  by_cases l : k < r
  · rw [if_pos l, Nat.testBit_shiftRight] at hk
    exact ⟨k,l,hk⟩
  · simp [l] at hk

lemma required {m s i : ℕ} (h : m &&& requested s = requested s)
    (lo : 400 ≤ i) (hi : i ≤ 1050000) (ne : i ≠ s) : m.testBit i = true := by
  have bit : (requested s).testBit i = true := by
    rw [requested, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.shiftLeft_eq]
    simp [show i < 1050001 by omega, show ¬i < 400 by omega, Ne.symm ne]
  have hc := congrArg (fun x : ℕ => x.testBit i) h
  rwa [Nat.testBit_and, bit, Bool.and_true] at hc

end PrimeTimes

namespace PrimeTimes

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma odd_cover : both &&& requested 863271 = requested 863271 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma even_cover : single &&& requested 457214 = requested 457214 := by
  decide +kernel

end PrimeTimes


namespace PrimeTimes
open OMA.S_oeis_a092950

lemma val_even (n k : ℕ) : seqVal n (2*k) = n+k*(k+1) := by
  simp [seqVal]

lemma val_odd (n k : ℕ) : seqVal n (4*k+1) = 2*n+(2*k+1)^2 := by
  unfold seqVal
  simp only [show (4*k+1)/2 = 2*k by omega, show ¬ (4*k+1)%2 = 0 by omega, if_false]
  ring

lemma even_time {s : ℕ} (l : 400 ≤ s) (u : s ≤ 1050000) (ne : s ≠ 457214) :
    ∃ j < 797, (seqVal (2*s) j).Prime := by
  have hb := required even_cover l u ne
  unfold single at hb
  obtain ⟨k,hk,h⟩ := moved hb
  have h₁ : plusOne k ≤ 198*199 := Nat.mul_le_mul (by omega) (by omega)
  have hp := use_sieve startA (by decide : 1090000 ≤ 1090000) (by omega :
    plusOne k+s ≤ 1090000) (by omega) h
  refine ⟨4*k+1,by omega,?_⟩
  rw [val_odd, show 2*(2*s)+(2*k+1)^2 = 4*(plusOne k+s)+1 by unfold plusOne; ring]
  exact hp

lemma odd_time {s : ℕ} (l : 400 ≤ s) (u : s ≤ 1050000) (ne : s ≠ 863271) :
    ∃ j < 204, (seqVal (2*s+1) j).Prime := by
  have hb := required odd_cover l u ne
  rw [both, Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with ha | ha
  · obtain ⟨k,hk,h⟩ := moved ha
    have h₁ : k*(k+1) ≤ 101*102 := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : triangle k ≤ 5151 := by unfold triangle; omega
    have e : 2*triangle k=k*(k+1) := by
      apply Nat.mul_div_cancel'
      rcases Nat.even_or_odd k with he|ho
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
      · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (by
          obtain ⟨t,ht⟩ := ho
          exact ⟨t+1,by omega⟩)) _
    have hp := use_sieve startD (by decide : 1055300 ≤ 1090000) (by omega :
      triangle k+s ≤ 1055300) (by omega) h
    refine ⟨2*k,by omega,?_⟩
    rwa [val_even, show 2*s+1+k*(k+1) = 2*(triangle k+s)+1 by omega]
  · obtain ⟨k,hk,h⟩ := moved ha
    have h₁ : plusOne k ≤ 50*51 := Nat.mul_le_mul (by omega) (by omega)
    have hp := use_sieve startB (by decide : 1052600 ≤ 1090000) (by omega :
      plusOne k+s ≤ 1052600) (by omega) h
    refine ⟨4*k+1,by omega,?_⟩
    rw [val_odd, show 2*(2*s+1)+(2*k+1)^2 = 4*(plusOne k+s)+3 by unfold plusOne; ring]
    exact hp

end PrimeTimes

namespace PrimeTimes
open OMA.S_oeis_a092950

def pick (z i : ℕ) : ℕ := (z >>> (7*i)) % 128

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma early :
    ∀ i : Fin 798, let j := pick 0x281001410514240b5022400902d408d083409110042810014085005411102242090044111008409d103400d02746810804005020401504140890024129022400102a408508340290404281021408500941111a04209001409d0c9421d4a24001047448108540050404289001410900b41352a2420d0c4408d000404d041421501040810a04005020401900140810824205102401502744090804435101400101340810024085280400104144850004011040420900141010a24005022450d02a440900040911014021004410d080404102143010044101222408510040010214085003411d102420112740810cf4285020400900140890804091121428100441010a040050414001047408508240110404009021408d083401d040430d02144010a040050404019001408900240b50224215004410d0c3401d02040010414685006401102042010814405006401d042420102740810054105020420900141010094105022420d00441010c040050404001041408500240910224001044408508340110434281007410100c4005024420902444010004105101400102744010824085020428900140890034011020400104140850804091100428900141110a04211020400d00141010024105022400100441050834041020430900141011464005022428d02440890054011043422100d408100040050404019021408908040911014001027440508044411c0400100141010024005022420108440850034029040420100141050a0401d021400904444010004085021400d00741010824205020400100140810834005040400902144890804091100428100140850024011022400900440810004085101420100441010a24005024400104440810034005020400902140890054011040420100140810a0400504040090014089000409102140010044101082400502040010014081003400502040010014000 i.val
      j ≤ 2*(i.val+1) ∧ j < 204 ∧ small (seqVal (i.val+2) j) = true := by
  decide +kernel

lemma start {n : ℕ} (l : 2 ≤ n) (u : n < 800) :
    ∃ j < 204, j ≤ 2*(n-1) ∧ (seqVal n j).Prime := by
  obtain ⟨hl,hs,hp⟩ := early ⟨n-2,by omega⟩
  dsimp only at hl hp
  rw [Nat.sub_add_cancel l] at hp
  exact ⟨_,hs,by rwa [show n-1=n-2+1 by omega],small_prime hp⟩

def Divisors (n m z : ℕ) : Prop :=
  ∀ i : Fin m, let d := (z >>> (11*i.val)) % 2048; let x := seqVal n i.val
    2 ≤ d ∧ d < x ∧ x % d = 0

instance (n m z : ℕ) : Decidable (Divisors n m z) := by
  unfold Divisors
  infer_instance

lemma no_earlier {n m : ℕ} (z : ℕ) (h : Divisors n m z) :
    ∀ j < m, ¬ (seqVal n j).Prime := by
  intro j hj hp
  obtain ⟨h₁,h₂,h₃⟩ := h ⟨j,hj⟩
  exact (Nat.prime_def_lt'.mp hp).2 _ h₁ h₂ (Nat.dvd_of_mod_eq_zero h₃)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma endpoint₁ : (seqVal 914428 797).Prime ∧ ∀ j < 797, ¬ (seqVal 914428 j).Prime :=
  ⟨small_prime (by decide +kernel),no_earlier 0x200400801802004008018020040080280200400801802004008018020040080280200400801802004008018020040088080200400801802004008018020040082c8020040080180200400801802004009eb802004008018020040080180200400802802004008018020040080180200400802802004008018020040080180200400a4980200400801802004008018020040080680200400801802004008018020040080580200400801802004008018020040080280200400801802004008018020040080280200400801802004008018020040080580200400801802004008018020040081780200400801802004008018020040090e80200400801802004008018020040080280200400801802004008018020040080280200400801802004008018020040080880200400801802004008018020040080b80200400801802004008018020040080680200400801802004008018020040080280200400801802004008018020040080280200400801802004008018020040080e80200400801802004008018020040080580200400801802004008018020040081780200400801802004008018020040080280200400801802004008018020040080280200400801802004008018020040089980200400801802004008018020040081480200400801802004008018020040080880200400801802004008018020040080280200400801802004008018020040080280200400801802004008018020040080680200400801802004008018020040084180200400801802004008018020040080580200400801802004008018020040080280200400801802004008018020040080280200400801802004008018020040083280200400801802004008018020040081d8020040080180200400801802004008298020040080180200400801802004008028020040080180200400801802004008028020040080180200400801802004008058020040080180200400801802004008ad80200400801802004008018020040080b80200400801802004008018020040080280200400801802004008018020040080280200400801802004008018020040080680200400801802004008018020040080f80200400801802004008018020040091680200400801802004008018020040080280200400801802004008018020040080280200400801802004008018020040080f8020040080180200400801802004008058020040080180200400801802004008a88020040080180200400801802004008028020040080180200400801802004008028020040080180200400801802004008278020040080180200400801802004008068020040080180200400801802004009ef80200400801802004008018020040080280200400801802004008018020040080280200400801802004008018020040081480200400801802004008018020040080880200400801802004008018020040080580200400801802004008018020040080280200400801802 (by decide +kernel)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma endpoint₂ : (seqVal 1726543 204).Prime ∧ ∀ j < 204, ¬ (seqVal 1726543 j).Prime :=
  ⟨small_prime (by decide +kernel),no_earlier 0x40140180300414c1d80500400c018050040bc018030040140281300400c018070041240180300497c0280500400c01807004014018030040142784f00400c0180500401c0180300446db980b00400c018290040140180300401e4080500400c01805004034018030040140280700400c0181f00404c0180300402c0280500400c0181300401401803004016f982900400c018050041ac018030040bc0583b00400c01807004014018030040340680500400c0180500401c018030040140281700400c0180b00407c0180300401c0280500400c0180b004014018030040140380700400c018050040f4018030044047780700400c0180d0040140180300405c3880500400c01805004074018030040140280b00400c01807 (by decide +kernel)⟩

end PrimeTimes


namespace PrimeTimes
open OMA.S_oeis_a092950

def First (n j : ℕ) : Prop :=
  j ≤ 2*(n-1) ∧ (seqVal n j).Prime ∧ ∀ i < j, ¬ (seqVal n i).Prime

def limit (n : ℕ) := if n%2=0 then 797 else 204
def peak (n : ℕ) := if n%2=0 then 914428 else 1726543

lemma faster {n : ℕ} (l : 2 ≤ n) (u : n ≤ 2100001) (ne : n ≠ peak n) :
    ∃ j < limit n, j ≤ 2*(n-1) ∧ (seqVal n j).Prime := by
  unfold peak at ne
  unfold limit
  by_cases h : n < 800
  · obtain ⟨j,hj,t⟩ := start l h
    exact ⟨j,by split <;> omega,t⟩
  split
  next he =>
    rw [if_pos he] at ne
    obtain ⟨j,hj,hp⟩ := even_time (s := n/2) (by omega) (by omega) (by omega)
    rw [show 2*(n/2)=n by omega] at hp
    exact ⟨j,hj,by omega,hp⟩
  next ho =>
    rw [if_neg ho] at ne
    obtain ⟨j,hj,hp⟩ := odd_time (s := n/2) (by omega) (by omega) (by omega)
    rw [show 2*(n/2)+1=n by omega] at hp
    exact ⟨j,hj,by omega,hp⟩

/-- In each parity class the sharp bound on the first prime time
is attained at just one starting value. -/
theorem sharp (n : ℕ) (l : 2 ≤ n) (u : n ≤ 2100001) :
    ∃ j, First n j ∧ j ≤ limit n ∧ (j = limit n ↔ n = peak n) := by
  by_cases e : n = peak n
  · unfold peak at e
    split at e <;> subst n
    · exact ⟨797,⟨by decide,endpoint₁⟩,by decide,by decide⟩
    · exact ⟨204,⟨by decide,endpoint₂⟩,by decide,by decide⟩
  obtain ⟨k,hk,b,hp⟩ := faster l u e
  have ex : ∃ j : ℕ, (seqVal n j).Prime := ⟨k,hp⟩
  have hm := Nat.find_min' ex hp
  have lt := hm.trans_lt hk
  exact ⟨Nat.find ex,⟨hm.trans b,Nat.find_spec ex,fun _ hi => Nat.find_min ex hi⟩,
    lt.le,iff_of_false lt.ne e⟩

end PrimeTimes

theorem OMA.solution : OMA.R_oeis_a092950_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨j,⟨hj,hp,_⟩,_⟩ := PrimeTimes.sharp n (by omega) (by omega)
  exact ⟨j,hj,hp⟩

