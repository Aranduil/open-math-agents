import OMAReductions.R_oeis_a285549_R1_H1_R1_H2_R1
-- A285549, simultaneous existence for all indices through 604.
-- Pair pattern from Daniel Suteu's 2022 example on OEIS A285549.
-- The R22 witnesses have p = 2*q-1 and p congruent to 1 modulo every
-- prime up to 4447. Quadratic reciprocity replaces a table of roots.
namespace PairBridge285549
open OMA.S_oeis_a285549

theorem fermatAll {p : ℕ} (hp : p.Prime) (b : ℕ) : b^p ≡ b [MOD p] := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow]
  by_cases h : p ∣ b
  · rw [(ZMod.natCast_eq_zero_iff b p).mpr h, zero_pow hp.ne_zero]
  have hcop := (hp.coprime_iff_not_dvd.mpr h).symm
  have hu := pow_card_eq_one (x := ZMod.unitOfCoprime b hcop)
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hu
  have hv := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hu
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hv
  calc
    _ = (b : ZMod p) ^ (p-1+1) := by rw [Nat.sub_add_cancel hp.one_lt.le]
    _ = _ := by rw [pow_succ, hv, one_mul]

theorem pair_test {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (he : p+1 = q+q)
    (b : ℕ) : b^(q*p) ≡ b [MOD q*p] ↔ b^q ≡ b [MOD p] := by
  have h := hq.one_lt
  have hc := (Nat.coprime_primes hq hp).mpr (by omega)
  have hf := fermatAll hq b
  have left : b^(q*p) ≡ b [MOD q] := by
    rw [pow_mul]
    apply (hf.pow p).trans
    rw [show p = q + (q-1) by omega, pow_add]
    apply (hf.mul_right _).trans
    rw [← pow_succ', Nat.sub_add_cancel h.le]
    exact hf
  have right : b^(q*p) ≡ b^q [MOD p] := by
    rw [Nat.mul_comm q p, pow_mul]
    exact (fermatAll hp b).pow q
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc, and_iff_right left]
  exact ⟨fun t => right.symm.trans t, fun t => right.trans t⟩

theorem square_pass {q p b y : ℕ} (hq : q.Prime) (hp : p.Prime) (he : p+1 = q+q)
    (hy : b ≡ y^2 [MOD p]) : b^(q*p) ≡ b [MOD q*p] := by
  apply (pair_test hq hp he b).mpr
  apply (hy.pow q).trans
  rw [← pow_mul, two_mul, ← he, pow_succ]
  exact ((fermatAll hp y).mul_right y).trans (by rw [← pow_two]; exact hy.symm)

-- A generator of the multiplicative group has order p-1 > q-1.
theorem some_failure {q p : ℕ} (hq : 1 < q) (hp : p.Prime) (h : q < p) :
    ∃ b : ℕ, ¬ b^q ≡ b [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hu
  refine ⟨(u : ZMod p).val, fun he => ?_⟩
  have hx := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  rw [Nat.cast_pow, ZMod.natCast_zmod_val] at hx
  have hv : u ^ q = u := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val] using hx
  have ht : u ^ (q-1) = 1 := by
    have hh : u ^ (q-1) * u = 1 * u := by
      rw [← pow_succ, Nat.sub_add_cancel hq.le, hv, one_mul]
    exact mul_right_cancel hh
  have hb := orderOf_dvd_of_pow_eq_one ht
  rw [hu] at hb
  have := Nat.le_of_dvd (by omega : 0 < q-1) hb
  omega

theorem pair_term {q p n : ℕ} (hq : q.Prime) (hp : p.Prime) (he : p+1 = q+q)
    (hs : ∀ b : ℕ, b.Prime → b ≤ nthPrime n → ∃ y : ℕ, b ≡ y^2 [MOD p])
    : isTerm (q*p) n := by
  have h := hq.one_lt
  have hl : q < q*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hq.pos
  refine ⟨⟨fun t => ?_, by omega, ?_⟩, ?_⟩
  · exact (t.eq_one_or_self_of_dvd q (dvd_mul_right q p)).elim (by omega) (by omega)
  · intro b hb
    obtain ⟨hmem,hpr⟩ := Finset.mem_filter.mp hb
    obtain ⟨y,hy⟩ := hs b hpr (Finset.mem_Icc.mp hmem).2
    exact square_pass hq hp he hy
  · obtain ⟨b,hb⟩ := some_failure h hp (by omega)
    exact fun t => hb ((pair_test hq hp he b).mp (t b))

theorem reciprocity {p b : ℕ} (hp : p.Prime) (h8 : p % 8 = 1)
    (hb : b.Prime) (h1 : p % b = 1) : ∃ y : ℕ, b ≡ y^2 [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : IsSquare (b : ZMod p) := by
    by_cases h2 : b = 2
    · subst b
      rw [Nat.cast_ofNat]
      exact (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inl h8)
    let : Fact b.Prime := ⟨hb⟩
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p % 4 = 1) h2).mpr
    have e : p ≡ 1 [MOD b] := h1.trans (Nat.mod_eq_of_lt hb.one_lt).symm
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr e, Nat.cast_one]
    exact ⟨1, (one_mul _).symm⟩
  obtain ⟨y,hy⟩ := hs
  refine ⟨y.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_pow, ZMod.natCast_zmod_val, pow_two, hy]

end PairBridge285549

namespace Check285
open OMA.S_oeis_a285549
-- Truncated modular exponentiation in base 6.
def radixPow (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | j + 1, e =>
    ((radixPow b m j (e / 6))^6 * b^(e%6))%m

theorem radixPow_eq (b m j e : ℕ) (he : e < 6^j) :
    radixPow b m j e = b^e % m := by
  induction j generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this, radixPow]
  | succ j ih =>
    rw [pow_succ] at he
    have h := ih (e/6) (by omega)
    rw [radixPow, h, ← Nat.mod_mul_mod, Nat.pow_mod (b^(e/6)) 6 m |>.symm,
      Nat.mod_mul_mod, ← pow_mul, ← pow_add, show e/6 * 6 + e%6 = e by omega]

-- Above 66 and below 67^2, one gcd with 66! detects every composite.
def sift (b : ℕ) : Bool :=
  if b ≤ 66 then decide b.Prime else decide (b.Coprime (Nat.factorial 66))

theorem sift_spec (b : ℕ) (hb : b < 4489) : sift b = true ↔ b.Prime := by
  unfold sift
  split
  · exact decide_eq_true_iff
  rw [decide_eq_true_eq]
  constructor
  · intro h
    have hmin := (Nat.coprime_factorial_iff (by omega : b ≠ 1)).mp h
    by_contra hc
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < b) hc
    have hl := Nat.pow_le_pow_left (by omega : 67 ≤ b.minFac) 2
    omega
  · intro h
    exact h.coprime_factorial_of_lt (by omega)

def mp (x n e j : ℕ) := if e < 6^j then radixPow x n j e else x^e%n

theorem mp_eq (x n e j : ℕ) : mp x n e j = x^e%n := by
  unfold mp
  split
  · next h => exact radixPow_eq _ _ _ _ h
  · rfl

inductive Cert where
  | leaf (r : ℕ)
  | join (l r : Cert)

def weight : Cert → ℕ
  | .leaf r => r
  | .join l r => weight l * weight r

def fuel : Cert → ℕ
  | .leaf _ => 5
  | .join l r => fuel l + fuel r

def test (n : ℕ) : Cert → ℕ → Bool
  | .leaf r, x => decide (r < 4489) && sift r && mp x n r 5 == 1 && Nat.gcd (x+n-1) n == 1
  | .join l r, x => test n l (mp x n (weight r) (fuel r)) && test n r (mp x n (weight l) (fuel l))

theorem cast_mp {n d : ℕ} (hd : d ∣ n) (x e j : ℕ) :
    (mp x n e j : ZMod d) = (x : ZMod d)^e := by
  rw [mp_eq, ← Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod_of_dvd _ hd)

theorem weight_dvd {n d : ℕ} (hn : 1 < n) (hd : d ∣ n) (hp : d.Prime)
    (t : Cert) (x k : ℕ) (ht : test n t x = true) (hk : (x : ZMod d)^k = 1) :
    weight t ∣ k := by
  induction t generalizing x k with
  | leaf r =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨⟨hr,hs⟩,hv⟩,hg⟩ := ht
    have hrp := (sift_spec _ hr).mp hs
    have hpow := cast_mp hd x r 5
    rw [hv, Nat.cast_one] at hpow
    have hne : (x : ZMod d) ≠ 1 := by
      intro h
      have he : x ≡ 1 [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h)
      have ha : x+n ≡ 1 [MOD d] := by
        simpa using he.add (Nat.modEq_zero_iff_dvd.mpr hd)
      have hl := (Nat.modEq_iff_dvd' (by omega : 1 ≤ x+n)).mp ha.symm
      have co : (x+n-1).Coprime n := hg
      exact (hp.coprime_iff_not_dvd.mp (co.of_dvd_right hd).symm) hl
    have horder := hrp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow.symm)
    have e := horder.resolve_left (mt orderOf_eq_one_iff.mp hne)
    rw [weight, ← e]
    exact orderOf_dvd_of_pow_eq_one hk
  | join l r il ir =>
    rw [test,Bool.and_eq_true] at ht
    obtain ⟨u,hu⟩ := il _ k ht.1 (by
      rw [cast_mp hd, ← pow_mul, Nat.mul_comm, pow_mul, hk, one_pow])
    have hv := ir _ u ht.2 (by rw [cast_mp hd, ← pow_mul, ← hu, hk])
    rw [weight, hu]
    exact Nat.mul_dvd_mul_left _ hv

-- Each block proves a divisibility for every prime divisor of n.
-- The block witnesses are independent. Pairwise coprimality of the weights
-- allows their results to be combined without retaining a global power trace.
def covers (n w : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ n → d.Prime → w ∣ d-1

theorem verified (n x : ℕ) (t : Cert) (hn : 1 < n) (ht : test n t x = true)
    (hx : Nat.gcd x n = 1) : covers n (weight t) := by
  intro d hd hp
  have co : x.Coprime n := hx
  let : NeZero d := ⟨hp.ne_zero⟩
  have hu := pow_card_eq_one (x := ZMod.unitOfCoprime x (co.of_dvd_right hd))
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hu
  have hv := congrArg (fun u : (ZMod d)ˣ => (u : ZMod d)) hu
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hv
  exact weight_dvd hn hd hp t x _ ht hv


-- If a nontrivial divisor and n are both 1 mod w, write the factors as
-- 1+w*a and 1+w*b. For T = (n-1)/w one has T%w ≤ a+b ≤ a*b+1 ≤ T/w+1.
theorem residual_bound {n w a b : ℕ} (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (hn : n = (w*a+1)*(w*b+1)) :
    (n-1)/w%w ≤ (n-1)/w/w + 1 := by
  have h : (n-1)/w = a+b+w*(a*b) := by
    rw [hn, show (w*a+1)*(w*b+1) = w*(a+b+w*(a*b))+1 by ring,
      Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hw]
  have hsum : a+b ≤ a*b+1 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [Nat.succ_mul, Nat.mul_succ]
    omega
  rw [h, Nat.add_mul_mod_self_left]
  apply (Nat.mod_le _ _).trans
  apply hsum.trans
  apply Nat.add_le_add_right
  rw [Nat.le_div_iff_mul_le hw, Nat.mul_comm]
  exact Nat.le_add_left _ _

theorem conclude {n w : ℕ} (h : covers n w) (hn : 1 < n) (hw : 0 < w)
    (hr : w ∣ n-1) (ht : (n-1)/w/w + 1 < (n-1)/w%w) : n.Prime := by
  by_contra hc
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hd := h _ (Nat.minFac_dvd n) hp
  obtain ⟨c,hc'⟩ := Nat.minFac_dvd n
  have h1 := hp.one_lt
  have h2 : 1 < c := by
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
    rw [sq] at hs
    exact h1.trans_le (Nat.le_of_mul_le_mul_left (hs.trans_eq hc') hp.pos)
  have he := (Nat.modEq_iff_dvd' h1.le).mpr hd
  have hf := (Nat.modEq_iff_dvd' hn.le).mpr hr
  have hg : 1 ≡ c [MOD w] := hf.trans (by simpa only [← hc', one_mul] using (he.symm.mul_right c))
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' h2.le).mp hg
  have ha' : 0 < a := Nat.pos_of_mul_pos_left (show 0 < w*a by omega)
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (show 0 < w*b by omega)
  refine ht.not_ge (residual_bound hw ha' hb' ?_)
  exact hc'.trans (congrArg₂ (· * ·) (by omega) (by omega))

-- A bad prime residue would contribute 4490 and make the check fail.
def score (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => score p i + if sift i then (if p % i = 1 then 1 else 4490) else 0

def good (p a k : ℕ) : Prop :=
  Nat.count Nat.Prime a = k ∧ ∀ b : ℕ, b < a → b.Prime → p % b = 1

theorem scan_ok {p m : ℕ} (hb : m ≤ 4489) (hs : score p m ≤ 4489) :
    good p m (score p m) := by
  induction m with
  | zero => simp [good, score]
  | succ i ih =>
    rw [score] at hs ⊢
    have hi := ih (by omega) (by omega)
    by_cases h : i.Prime
    · rw [if_pos ((sift_spec i (by omega)).mpr h)] at hs ⊢
      have hr : p % i = 1 := by split at hs <;> omega
      rw [if_pos hr]
      refine ⟨?_, ?_⟩
      · rw [Nat.count_succ, hi.1, if_pos h]
      · intro b hl hpr
        rcases Nat.eq_or_lt_of_le (show b ≤ i by omega) with rfl|hlt
        · exact hr
        exact hi.2 b hlt hpr
    · rw [if_neg (mt (sift_spec i (by omega)).mp h)]
      refine ⟨?_, ?_⟩
      · rw [Nat.count_succ, hi.1, if_neg h]
      · intro b hl hpr
        have e : b ≠ i := by intro he; exact h (he ▸ hpr)
        exact hi.2 b (by omega) hpr

theorem validate {p m s : ℕ} (hb : m ≤ 4489) (hs : s ≤ 4489)
    (hv : score p m = s) : good p m s := by
  subst s
  exact scan_ok hb hs

theorem witness {p q B m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : p+1 = q+q) (h8 : p % 8 = 1) (hg : good p B m)
    (hn : n ≤ m) (hm : 0 < m) : isTerm (q*p) n := by
  apply PairBridge285549.pair_term hq hp he
  intro b h hb
  have ub : nthPrime n < B := Nat.nth_lt_of_lt_count (by rw [hg.1]; omega)
  exact PairBridge285549.reciprocity hp h8 h (hg.2 b (hb.trans_lt ub) h)

-- Q = 273480 * 4447# + 1 and P = 2*Q - 1. The order certificate
-- uses only the last 178 primes up to 4447, with separate roots for Q and P.
def Q : ℕ := 5288770523250426933380312744455233308926897373833006300978735788754253517692168222049497063832557254054912830541891323401712522376776420035450216067372682654747367429583039520253893648500104356997905407641228122213277890080994578669150852570047974523767217816507177951087592442550538921122307583761577763772243864092285932058090943176340109164931366242689849661730180471421015238295346536811337996820371745813980333029045528839219019756797558241460707473701280027612922466236673949346260572413409618906818504309530671362076945954013393413657341384793651101880407964634786510158822336334910357533231096982512761611159882382476571963430577962173293111350650634312706845465630548902972306268670781839511834677436366243535859363839297459072301231266741861407946582578692652865727567117428158468680366481511272675073309231746248961380131480328411003084705073452935749969901530979710146552914218447408607659414081151940841780072519637804127348267128034420576656545522381962957184872411192071902875458134584428073721555922203802761196924247213150814355627944518652801741570142656568976861347121179126845904650997335589240180124156599511874068435168334655815051778903262692459462013168066834416161873603970604497640345896576389569518486700168992740971234648530235800903695849551645687320091388887574312260626294733596047906852857950146334924020478810821683023101176922509780466546434769873789892065546509915053186510508909403337713390183892392460403897691823240092582960470041925956956684011004633305839573745688989495258316548488542100379121740706407256407044014875641681477496394643739101204660915023709279003212312052407067484119614869837099551519039017464950490933923731572858747288373863917171053283025169030512867120722670590751810767174813714594099507042868687219617514190057097214094421262911456824428447286040698725641682194911566700709944345647011655187439915702651746974929894592945530782363727601
private def tQ : Cert := (.join (.join (.join (.join (.join (.join (.join (.leaf 2963) (.leaf 2969)) (.join (.leaf 2971) (.join (.leaf 2999) (.leaf 3001)))) (.join (.join (.leaf 3011) (.join (.leaf 3019) (.leaf 3023))) (.join (.leaf 3037) (.join (.leaf 3041) (.leaf 3049))))) (.join (.join (.join (.leaf 3061) (.leaf 3067)) (.join (.leaf 3079) (.join (.leaf 3083) (.leaf 3089)))) (.join (.join (.leaf 3109) (.join (.leaf 3119) (.leaf 3121))) (.join (.leaf 3137) (.join (.leaf 3163) (.leaf 3167)))))) (.join (.join (.join (.join (.leaf 3169) (.leaf 3181)) (.join (.leaf 3187) (.join (.leaf 3191) (.leaf 3203)))) (.join (.join (.leaf 3209) (.join (.leaf 3217) (.leaf 3221))) (.join (.leaf 3229) (.join (.leaf 3251) (.leaf 3253))))) (.join (.join (.join (.leaf 3257) (.leaf 3259)) (.join (.leaf 3271) (.join (.leaf 3299) (.leaf 3301)))) (.join (.join (.leaf 3307) (.join (.leaf 3313) (.leaf 3319))) (.join (.leaf 3323) (.join (.leaf 3329) (.leaf 3331))))))) (.join (.join (.join (.join (.join (.leaf 3343) (.leaf 3347)) (.join (.leaf 3359) (.join (.leaf 3361) (.leaf 3371)))) (.join (.join (.leaf 3373) (.join (.leaf 3389) (.leaf 3391))) (.join (.leaf 3407) (.join (.leaf 3413) (.leaf 3433))))) (.join (.join (.join (.leaf 3449) (.leaf 3457)) (.join (.leaf 3461) (.join (.leaf 3463) (.leaf 3467)))) (.join (.join (.leaf 3469) (.join (.leaf 3491) (.leaf 3499))) (.join (.leaf 3511) (.join (.leaf 3517) (.leaf 3527)))))) (.join (.join (.join (.join (.leaf 3529) (.leaf 3533)) (.join (.leaf 3539) (.join (.leaf 3541) (.leaf 3547)))) (.join (.join (.leaf 3557) (.join (.leaf 3559) (.leaf 3571))) (.join (.leaf 3581) (.join (.leaf 3583) (.leaf 3593))))) (.join (.join (.join (.leaf 3607) (.join (.leaf 3613) (.leaf 3617))) (.join (.leaf 3623) (.join (.leaf 3631) (.leaf 3637)))) (.join (.join (.leaf 3643) (.join (.leaf 3659) (.leaf 3671))) (.join (.leaf 3673) (.join (.leaf 3677) (.leaf 3691)))))))) (.join (.join (.join (.join (.join (.join (.leaf 3697) (.leaf 3701)) (.join (.leaf 3709) (.join (.leaf 3719) (.leaf 3727)))) (.join (.join (.leaf 3733) (.join (.leaf 3739) (.leaf 3761))) (.join (.leaf 3767) (.join (.leaf 3769) (.leaf 3779))))) (.join (.join (.join (.leaf 3793) (.leaf 3797)) (.join (.leaf 3803) (.join (.leaf 3821) (.leaf 3823)))) (.join (.join (.leaf 3833) (.join (.leaf 3847) (.leaf 3851))) (.join (.leaf 3853) (.join (.leaf 3863) (.leaf 3877)))))) (.join (.join (.join (.join (.leaf 3881) (.leaf 3889)) (.join (.leaf 3907) (.join (.leaf 3911) (.leaf 3917)))) (.join (.join (.leaf 3919) (.join (.leaf 3923) (.leaf 3929))) (.join (.leaf 3931) (.join (.leaf 3943) (.leaf 3947))))) (.join (.join (.join (.leaf 3967) (.leaf 3989)) (.join (.leaf 4001) (.join (.leaf 4003) (.leaf 4007)))) (.join (.join (.leaf 4013) (.join (.leaf 4019) (.leaf 4021))) (.join (.leaf 4027) (.join (.leaf 4049) (.leaf 4051))))))) (.join (.join (.join (.join (.join (.leaf 4057) (.leaf 4073)) (.join (.leaf 4079) (.join (.leaf 4091) (.leaf 4093)))) (.join (.join (.leaf 4099) (.join (.leaf 4111) (.leaf 4127))) (.join (.leaf 4129) (.join (.leaf 4133) (.leaf 4139))))) (.join (.join (.join (.leaf 4153) (.leaf 4157)) (.join (.leaf 4159) (.join (.leaf 4177) (.leaf 4201)))) (.join (.join (.leaf 4211) (.join (.leaf 4217) (.leaf 4219))) (.join (.leaf 4229) (.join (.leaf 4231) (.leaf 4241)))))) (.join (.join (.join (.join (.leaf 4243) (.leaf 4253)) (.join (.leaf 4259) (.join (.leaf 4261) (.leaf 4271)))) (.join (.join (.leaf 4273) (.join (.leaf 4283) (.leaf 4289))) (.join (.leaf 4297) (.join (.leaf 4327) (.leaf 4337))))) (.join (.join (.join (.leaf 4339) (.join (.leaf 4349) (.leaf 4357))) (.join (.leaf 4363) (.join (.leaf 4373) (.leaf 4391)))) (.join (.join (.leaf 4397) (.join (.leaf 4409) (.leaf 4421))) (.join (.leaf 4423) (.join (.leaf 4441) (.leaf 4447)))))))))
private def aQ : ℕ := 1417739434472609611652746276534261979967710167156354863466766886454305399038116014943290715006126304154596978903050174591793059186623098767563918871810965230155078148156363549050027199050695187214421803590831581518396062955567934976089019706661758412746305338909565822835253653880511375665681710997155757288824513736766117572951021819514119345745220076805651820853641857303761157555617984033897148116135318697458874831709412884679784330254014234916415294020615576613398764482234377946506309906643754950557293466332779025684385688419592884127640776427892421042339123876693268699427101709159009766783992052616377407251914372930189595808130754273313797413323903085462203728501073607242863993612392800930008057569176932482526063935282788953406014040023488402907277837936192446820298457065943996517110490087594184479809275822195488457590508864574130394208025731918874952889527813080198910578321150780289746792561767588222030562915781476751579985726518693551751133701316149858921385841531935033074183320591037165831053449677505970621858608537681188507053117322701949782937349064149993214847871986889048147957342666989921838505068447505079976761652172210432837996103006410580397899230952638425555767739026054484129813697724438646887759099100300052978915293086140303528648158029789616309636062005915029880638518374267375191035716259364397108420738971538203204307609204465057130547610186856360377972700226870020748655229605218565607055201108096996668352306610437628966338461240622926748462410450788173155726128167951363940958573415406108075552845884158737993576419712340910360677930594862047109226967734710867443688522034613907460041231796140829106221407206365979145527155586769975208341878475670466101953588609135392052798813811496071490075490891774639621132114544729711244441869415938294198967264714592641191751607759468952753833773419349398825737460283343814414189128052562862598273912888838707830759443511
set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem primeQ : Q.Prime :=
  conclude (verified Q aQ tQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def P : ℕ := 10577541046500853866760625488910466617853794747666012601957471577508507035384336444098994127665114508109825661083782646803425044753552840070900432134745365309494734859166079040507787297000208713995810815282456244426555780161989157338301705140095949047534435633014355902175184885101077842244615167523155527544487728184571864116181886352680218329862732485379699323460360942842030476590693073622675993640743491627960666058091057678438039513595116482921414947402560055225844932473347898692521144826819237813637008619061342724153891908026786827314682769587302203760815929269573020317644672669820715066462193965025523222319764764953143926861155924346586222701301268625413690931261097805944612537341563679023669354872732487071718727678594918144602462533483722815893165157385305731455134234856316937360732963022545350146618463492497922760262960656822006169410146905871499939803061959420293105828436894817215318828162303881683560145039275608254696534256068841153313091044763925914369744822384143805750916269168856147443111844407605522393848494426301628711255889037305603483140285313137953722694242358253691809301994671178480360248313199023748136870336669311630103557806525384918924026336133668832323747207941208995280691793152779139036973400337985481942469297060471601807391699103291374640182777775148624521252589467192095813705715900292669848040957621643366046202353845019560933092869539747579784131093019830106373021017818806675426780367784784920807795383646480185165920940083851913913368022009266611679147491377978990516633096977084200758243481412814512814088029751283362954992789287478202409321830047418558006424624104814134968239229739674199103038078034929900981867847463145717494576747727834342106566050338061025734241445341181503621534349627429188199014085737374439235028380114194428188842525822913648856894572081397451283364389823133401419888691294023310374879831405303493949859789185891061564727455201
private def aP : ℕ := 6239398442687469000703913202695975321867597393268132885118248211932202929812769823074803646522093319763023674347611923530263365657867960565725501937656934566521383264655496253967729561152788635055210954608804450179935361463083078343738931081672677967743497262278467808438437483055650922216264599687280163897978095770042404162415151397618438006354294638025221786241994301380491799017933643029984213087548880379288143395481737658992578624517104470520521325342277578306002753552930204398260986043110063154800347269439701700415329306689078496021361355217416656268022020072658552980305310611167823779092440672112760405751148898757818517651122398960524271557155687911724347769342989481427299274663728872434980454359241067966209080290478301371957077975812299573441803067545583925772510787048064202798650154457780082602888874689902875038240511414540677921901888751517302497872757583525675935252312025145661148070987808202281906850196394807295539555152620839191259955703377153918792985965552052637340427020393056390622201462187783515206302327740501914610536957273731677086393684597708042742354956013498989919986800142310833502410115794374261724219113982162214222884551268360608439943138509136089857530369746980079602231886940616050931233389352852054373505461234998365555715248283174200658101077336232198359442527024276931709481287414995032560640249425680375433631131203847210896733005046317461359527750641604408189512889605827246947705877456811325930847199876617738557792232651091189274774201656521086237558733325387182718272688762250732738191296502731588593895614762699446783237114623028298391444464888643509420506479562479957446761422936855300383882989352673726246446435388997792881890272654573088287553280248995193813302901515023387820099687562992103750684982012738587168759417683514736392303750548077185949547692899540092300318159212621625029076517932839552140959593632221313515475617837199911914232118919
set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem primeP : P.Prime :=
  conclude (verified P aP tQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 24000000 in
theorem bases : good P 4448 604 :=
  validate (by decide) (by decide) (by decide +kernel)

theorem uniform (n : ℕ) (hn : n ≤ 604) : isTerm (Q*P) n :=
  witness primeP primeQ (by decide +kernel) (by decide +kernel) bases hn (by decide)

end Check285

theorem OMA.solution : OMA.R_oeis_a285549_R1_H1_R1_H2_R1.H1 := by
  intro n _ hn
  exact ⟨Check285.Q*Check285.P, Check285.uniform n hn⟩
