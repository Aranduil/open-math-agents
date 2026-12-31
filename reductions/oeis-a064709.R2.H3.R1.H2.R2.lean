import OMAReductions.R_oeis_a064709_R2_H3_R1

-- Reduction oeis-a064709.R2.H3.R1.H2.R2 of step oeis-a064709.R2.H3.R1.H2
-- Credit: @PythonProgrammer77

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405357
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403206
-- Credit: @PythonProgrammer77
-- Source problem: OEIS A064709, Eggleton and MacDougall.

/-!
# The offset-five window with unbounded exponents

The case b=1 forces a Mersenne prime. In the remaining cases
a common prime factor forces the center to be 6^p with p prime.
On this diagonal both (6^p-1)/5 and (6^p+1)/7 are prime powers.
A sieve using 11, 17, 19 and 23 excludes entire residue classes.
Only the far left position remains to test in this case.

The three residual hypotheses concern the binary edge, the
prime diagonal and the coprime interior respectively. This extends
the descent for a≤300 and does not use its finite cutoff.
-/
namespace OMA.R_oeis_a064709_R2_H3_R1_H2_R2

private theorem odd_mod (x : ℤ) {k : ℕ} (hk : Odd k) (m : ℤ) (hm : m=2 ∨ m=3) :
    x^k ≡ x [ZMOD m] := by
  have e : x ≡ x%m [ZMOD m] := (Int.emod_emod x m).symm
  refine (e.pow k).trans (Int.ModEq.trans ?_ e.symm)
  have step (h : x%m=m-1) : (x%m)^k ≡ x%m [ZMOD m] := by
    have f : x%m ≡ -1 [ZMOD m] := by
      rw [h]
      exact Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
    exact (f.pow k).trans (by rw [hk.neg_one_pow];exact f.symm)
  have s : x%m=0 ∨ x%m=1 ∨ x%m=m-1 := by rcases hm with rfl|rfl <;> omega
  rcases s with h|h|h
  · rw [h,zero_pow hk.pos.ne']
  · rw [h,one_pow]
  · exact step h

/-- An odd power k yielding a smooth neighbor forces the whole smooth
number to divide the much smaller linear expression k(x−y). -/
private theorem odd_div {x y : ℤ} {a b k : ℕ} (hk : Odd k) (hb : 0 < b)
    (e : x^k-y^k=2^a*3^b) (hy : y=1 ∨ y= -1) :
    (2:ℤ)^a*3^b ∣ (x-y)*k := by
  have co : IsCoprime (2:ℤ) 3 := Nat.Coprime.isCoprime (by decide : Nat.Coprime 2 3)
  apply co.pow.mul_dvd
  · by_cases ha : a=0
    · simp [ha]
    have d : (2:ℤ) ∣ x^k-y^k := by rw [e];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha) _
    have hxy := ((odd_mod y hk 2 (.inl rfl)).symm.trans
      ((Int.modEq_iff_dvd.mpr d).trans (odd_mod x hk 2 (.inl rfl)))).dvd
    have hx : ¬ (2:ℤ) ∣ x := by omega
    have he := emultiplicity_pow_sub_pow_of_prime Int.prime_two hxy hx
      (show ¬ (2:ℤ) ∣ (k:ℤ) by have := Nat.odd_iff.mp hk;omega)
    apply dvd_mul_of_dvd_left
    rw [pow_dvd_iff_le_emultiplicity,← he,← pow_dvd_iff_le_emultiplicity,e]
    exact dvd_mul_right _ _
  · have d : (3:ℤ) ∣ x^k-y^k := by rw [e];exact dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
    have hxy := ((odd_mod y hk 3 (.inr rfl)).symm.trans
      ((Int.modEq_iff_dvd.mpr d).trans (odd_mod x hk 3 (.inr rfl)))).dvd
    have hx : ¬ (3:ℤ) ∣ x := by omega
    have he := Int.emultiplicity_pow_sub_pow Nat.prime_three (by decide) hxy hx k
    rw [←Int.natCast_emultiplicity 3 k,←emultiplicity_mul (by exact Int.prime_three : Prime ((3:ℕ):ℤ))] at he
    norm_num only [Nat.cast_ofNat] at he
    rw [pow_dvd_iff_le_emultiplicity,←he,←pow_dvd_iff_le_emultiplicity,e]
    exact dvd_mul_left _ _

private theorem growth {x : ℤ} (hx : 3 ≤ x) {k : ℕ} (hk : 3 ≤ k) :
    (x+1)*k+1 < x^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num; nlinarith [mul_nonneg (show 0 ≤ x-3 by omega) (sq_nonneg x)]
  | succ k h ih =>
    rw [pow_succ]
    push_cast
    have := mul_lt_mul_of_pos_right ih (by omega : 0<x)
    nlinarith [mul_nonneg (show 0 ≤ (k:ℤ)-3 by omega) (show 0 ≤ x^2-1 by nlinarith)]

theorem odd_rigidity {x y : ℤ} {a b k : ℕ} (hx : 3 ≤ x) (hk : Odd k) (hb : 0<b)
    (e : x^k-y^k=2^a*3^b) (hy : y=1 ∨ y= -1) : k=1 := by
  by_contra h
  have k3 : 3 ≤ k := by have := Nat.odd_iff.mp hk;omega
  have le := Int.le_of_dvd (mul_pos (show 0<x-y by omega) (show (0:ℤ)<k by omega))
    (odd_div hk hb e hy)
  have g := growth hx k3
  rcases hy with rfl|rfl <;> simp [hk.neg_one_pow] at e le <;> nlinarith

private theorem no_adjacent {c b : ℕ} (hc : 4 ≤ c) (hb : 1 ≤ b) :
    2^c+1 ≠ 3^b ∧ 3^b+1 ≠ 2^c := by
  have div : 8 ∣ 2^c := pow_dvd_pow 2 (by omega : 3≤c)
  have m : (3:ℕ)^b%8=1 ∨ (3:ℕ)^b%8=3 := by
    clear hb
    induction b with
    | zero => decide
    | succ b ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  refine ⟨?_,by omega⟩
  intro e
  have h3 : 3 ∣ 2^c+1 := by rw [e]; exact dvd_pow_self _ (by omega)
  have hc' : Odd c := by
    rcases Nat.even_or_odd c with ⟨j,h⟩|h
    · rw [h,← two_mul,pow_mul] at h3
      have : ((2:ℕ)^2)^j%3=1 := by rw [Nat.pow_mod];norm_num
      omega
    · exact h
  have eq : (2:ℤ)^c - (-1:ℤ)^c=2^0*3^b := by
    rw [hc'.neg_one_pow,pow_zero,one_mul,sub_neg_eq_add]
    exact_mod_cast e
  have le := Int.le_of_dvd (show (0:ℤ)<(2 - -1)*c by omega)
    (odd_div hc' hb eq (.inr rfl))
  have hi : 3*c < 2^c+1 := by
    clear div m e h3 hc' eq le
    induction c, hc using Nat.le_induction with
    | base => decide
    | succ c h ih => rw [pow_succ];omega
  norm_num at le
  rw [e] at hi
  exact (not_le.mpr hi) (by exact_mod_cast (show (3:ℤ)^b ≤ 3*c by omega))

private theorem split_pow {x y u v : ℕ}
    (hx : 1<x) (hy : 1<y) (h : x*y=u*v)
    (hu : u ∣ x ∨ u ∣ y) (hv : v ∣ x ∨ v ∣ y) (cop : Nat.Coprime u v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have prod {r s : ℕ} (hr : r ∣ x) (hs : s ∣ y) (he : x*y = r*s) :
      x=r ∧ y=s := by
    have hx' := Nat.le_of_dvd (by omega : 0 < x) hr
    have hy' := Nat.le_of_dvd (by omega : 0 < y) hs
    have h0 : 0 < r ∧ 0 < s := by
      have h : 0 < r*s := by rw [←he]; positivity
      exact ⟨Nat.pos_of_mul_pos_right h,Nat.pos_of_mul_pos_left h⟩
    constructor <;> nlinarith [h0.1,h0.2]
  have unit {r s : ℕ} (hr : u ∣ r) (hs : v ∣ r) (he : r*s=u*v)
      (cop : Nat.Coprime u v) (hr' : 1<r) (hs' : 1<s) : False := by
    have := Nat.le_of_dvd (by omega : 0<r) (cop.mul_dvd_of_dvd_of_dvd hr hs)
    nlinarith
  rcases hu with a|a <;> rcases hv with b|b
  · exact (unit a b h cop hx hy).elim
  · exact .inl (prod a b h)
  · exact .inr (prod b a (h.trans (mul_comm _ _)))
  · exact (unit a b ((mul_comm _ _).trans h) cop hy hx).elim

private theorem powers {p t e : ℕ} (hp : p.Prime) (h : p^e ∣ t*(t+1)) :
    p^e ∣ t ∨ p^e ∣ t+1 := by
  by_cases a : p ∣ t
  · have b : ¬ p ∣ t+1 := by
      intro hb
      have : p ∣ 1 := (Nat.dvd_add_right a).mp hb
      exact hp.not_dvd_one this
    exact .inl (((hp.coprime_iff_not_dvd.mpr b).pow_left e).dvd_of_dvd_mul_right h)
  · exact .inr (((hp.coprime_iff_not_dvd.mpr a).pow_left e).dvd_of_dvd_mul_left h)

private theorem no_sq {x a b : ℕ} (ha : 6 ≤ a) (hb : 1 ≤ b)
    (e : x^2 = 2^a*3^b+1) : False := by
  obtain ⟨c,hc⟩ : ∃ c : ℕ, a=c+2 := ⟨a-2,by omega⟩
  subst a
  rw [pow_add] at e
  norm_num at e
  have odd : x%2=1 := by
    have u : x^2%2=1 := by rw [e]; ring_nf; omega
    rw [Nat.pow_mod] at u
    by_contra! h
    rw [show x%2=0 by omega] at u
    contradiction
  obtain ⟨t,ht⟩ := Nat.odd_iff.mpr odd
  rw [ht] at e
  have he : t*(t+1)=2^c*3^b := by nlinarith
  have tx : 1<t := by
    have hc' := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 4≤c)
    have hh : 0<3^b := by positivity
    nlinarith
  have h := split_pow tx (by omega) he (powers Nat.prime_two (by rw [he];exact dvd_mul_right _ _))
    (powers Nat.prime_three (by rw [he];exact dvd_mul_left _ _))
    (((by decide : Nat.Coprime 2 3).pow_left c).pow_right b)
  have := no_adjacent (by omega : 4≤c) hb
  omega

/-- No higher power can sit immediately to either side of this smooth number. -/
theorem rigid {a b r : ℕ} (ha : 1 ≤ a) (hb : 0<b) (extra : 6≤a ∨ a=1 ∨ r+1=2^a*3^b)
    (e : r+1 = 2^a*3^b ∨ r = 2^a*3^b+1) (h : IsPrimePow r) : r.Prime := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  have d : 2 ∣ 2^a*3^b := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have he : p^k%2=1 := by omega
  have hodd : p%2=1 := by
    by_contra! hh
    rw [Nat.pow_mod,show p%2=0 by omega,zero_pow hk.ne'] at he
    contradiction
  have p3 : 3 ≤ (p:ℤ) := by have := hp.two_le;omega
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|ho
  · rw [← two_mul,mul_comm 2 j,pow_mul] at e extra
    rcases e with e|e
    · have d3 : 3 ∣ 2^a*3^b := dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
      have e' : ((p^j)^2)%3=2 := by omega
      rw [Nat.pow_mod] at e'
      have : p^j%3<3 := by omega
      interval_cases (p^j%3) <;> contradiction
    · by_cases a1 : a=1
      · subst a
        have : 3^b%2=1 := by rw [Nat.pow_mod];simp
        have e' : ((p^j)^2)%4=3 := by omega
        rw [Nat.pow_mod] at e'
        have : p^j%4<4 := by omega
        interval_cases (p^j%4) <;> contradiction
      · exact (no_sq (by omega) hb e).elim
  · have h1 : k=1 := by
      rcases e with e|e
      · apply odd_rigidity (a:=a) (y:= -1) p3 ho hb _ (.inr rfl)
        rw [ho.neg_one_pow,sub_neg_eq_add]
        exact_mod_cast e
      · apply odd_rigidity (a:=a) (y:=1) p3 ho hb _ (.inl rfl)
        rw [one_pow,sub_eq_iff_eq_add]
        exact_mod_cast e
    rw [h1,pow_one];exact hp

private theorem single {c e r : ℕ} (hc : c.Prime) (he : 0<e) (hr : 0<r)
    (hd : ¬ c ∣ r) (h : (c^e*r).primeFactors.card = 2) : IsPrimePow r := by
  have := hc.pos
  rw [Nat.primeFactors_mul (by positivity) hr.ne', Nat.primeFactors_pow _ he.ne',
    hc.primeFactors] at h
  have hu : Disjoint ({c} : Finset ℕ) r.primeFactors := by
    rw [Finset.disjoint_singleton_left]
    exact fun e => hd (Nat.dvd_of_mem_primeFactors e)
  rw [Finset.card_union_of_disjoint hu, Finset.card_singleton] at h
  rw [isPrimePow_iff_card_primeFactors_eq_one]
  omega

/-- The two neighbors at distance two and the one at distance four
leave actual primes after the indicated powers of two are removed. -/
theorem even_positions {a b : ℕ} (ha : 7≤a) (hb : 0<b)
    (h : ∀ i : ℕ, i < 9 → (2^a*3^b-5+i).primeFactors.card=2) :
    let u := 2^(a-1)*3^b
    let v := 2^(a-2)*3^b
    (u-1).Prime ∧ (u+1).Prime ∧ (v-1).Prime := by
  let u := 2^(a-1)*3^b
  let v := 2^(a-2)*3^b
  have hu : 2^a*3^b = 2*u := by
    unfold u
    rw [← mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤a)]
  have hv : 2^a*3^b = 4*v := by
    unfold v
    rw [← mul_assoc,show (4:ℕ)=2^2 by decide,←pow_add,add_comm 2,Nat.sub_add_cancel (by omega : 2≤a)]
  have vu : 8 ∣ v := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3 ≤ a-2)) _
  have vv : 0<v := by unfold v;positivity
  have h₁ := h 3 (by decide)
  have h₂ := h 7 (by decide)
  have h₃ := h 1 (by decide)
  rw [show 2^a*3^b-5+3=2^1*(u-1) by omega] at h₁
  rw [show 2^a*3^b-5+7=2^1*(u+1) by omega] at h₂
  rw [show 2^a*3^b-5+1=2^2*(v-1) by omega] at h₃
  exact ⟨rigid (a:=a-1) (by omega) hb (.inl (by omega))
    (.inl (show u-1+1=u by omega)) (single Nat.prime_two (by decide) (by omega) (by omega) h₁),
    rigid (a:=a-1) (by omega) hb (.inl (by omega)) (.inr rfl)
      (single Nat.prime_two (by decide) (by omega) (by omega) h₂),
    rigid (a:=a-2) (by omega) hb (.inr (.inr (show v-1+1=v by omega)))
      (.inl (show v-1+1=v by omega)) (single Nat.prime_two (by decide) (by omega) (by omega) h₃)⟩

theorem odd_positions {a b : ℕ} (ha : a=1 ∨ 6≤a) (hb : 2≤b)
    (h : ∀ i : ℕ, i < 9 → (2^a*3^b-5+i).primeFactors.card=2) :
    let w := 2^a*3^(b-1)
    (w-1).Prime ∧ (w+1).Prime := by
  let w := 2^a*3^(b-1)
  have hw : 2^a*3^b = 3*w := by
    unfold w
    rw [mul_left_comm,←pow_succ',Nat.sub_add_cancel (by omega : 1≤b)]
  have hd : 3 ∣ w := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : b-1 ≠ 0)) _
  have pos : 0<w := by unfold w;positivity
  have h₁ := h 2 (by decide)
  have h₂ := h 8 (by decide)
  rw [show 2^a*3^b-5+2=3^1*(w-1) by omega] at h₁
  rw [show 2^a*3^b-5+8=3^1*(w+1) by omega] at h₂
  exact ⟨rigid (a:=a) (b:=b-1) (by omega) (by omega) (by omega)
    (.inl (show w-1+1=w by omega)) (single Nat.prime_three (by decide) (by omega) (by omega) h₁),
    rigid (a:=a) (b:=b-1) (by omega) (by omega) (by omega) (.inr rfl)
      (single Nat.prime_three (by decide) (by omega) (by omega) h₂)⟩

private theorem pow_rep (x k m d : ℕ) (_hd : 0<d) (h : x^d%m=1) :
    x^k%m = x^(k%d)%m := by
  conv_lhs => rw [←Nat.mod_add_div k d,pow_add,pow_mul,Nat.mul_mod,
    Nat.pow_mod (x^d),h,one_pow]
  simp

private theorem bad {p r : ℕ} (pr : r.Prime) (hp : 1 < p) (lu : p < r)
    (h : p ∣ r) : False := by
  have t := (Nat.dvd_prime pr).mp h
  omega

private theorem bar {u p : ℕ} (hm : (u-1).Prime) (hp : (u+1).Prime)
    (pl : 1<p) (pu : p+1<u) (e : u%p=1 ∨ u%p=p-1) : False := by
  rcases e with e|e
  · have hd := Nat.mod_add_div u p
    exact bad hm pl (by omega : p < u-1) (show p ∣ u-1 from ⟨u/p,by omega⟩)
  · have hd := Nat.mod_add_div u p
    exact bad hp pl (by omega : p < u+1) (show p ∣ u+1 from ⟨u/p+1,by rw [mul_add,mul_one];omega⟩)

theorem sieve {a b : ℕ} (ha : 7≤a) (hb : 2≤b) (ne : 2304 < 2^a*3^b)
    (h : ∀ i : ℕ, i < 9 → (2^a*3^b-5+i).primeFactors.card=2) :
    (a%20=15 → b%4 ≠ 3) ∧ (a%48=19 → b%4 ≠ 3) := by
  let u := 2^(a-1)*3^b
  let w := 2^a*3^(b-1)
  have hu : 2^a*3^b = 2*u := by
    unfold u
    rw [← mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤a)]
  have hw : 2^a*3^b = 3*w := by
    unfold w
    rw [mul_left_comm,←pow_succ',Nat.sub_add_cancel (by omega : 1≤b)]
  obtain ⟨m,pl,_⟩ := even_positions ha (by omega : 0<b) h
  obtain ⟨r,s⟩ := odd_positions (by omega : a=1 ∨ 6≤a) hb h
  constructor
  · intro e eb
    apply bar r s (by decide : 1<41) (show 41+1<w by omega)
    have g : (b-1)%8=2 ∨ (b-1)%8=6 := by omega
    rw [Nat.mul_mod,pow_rep 2 a 41 20 (by decide) (by decide),
      pow_rep 3 (b-1) 41 8 (by decide) (by decide),e]
    rcases g with h|h <;> rw [h] <;> decide
  · intro e eb
    rcases (show b%16=7 ∨ b%16=15 ∨ b%16=3 ∨ b%16=11 by omega) with g|g|g
    · apply bar r s (by decide : 1<17) (show 17+1<w by omega)
      rw [Nat.mul_mod,pow_rep 2 a 17 8 (by decide) (by decide),
        pow_rep 3 (b-1) 17 16 (by decide) (by decide),show a%8=3 by omega,
        show (b-1)%16=6 by omega]
      decide
    · apply bar r s (by decide : 1<17) (show 17+1<w by omega)
      rw [Nat.mul_mod,pow_rep 2 a 17 8 (by decide) (by decide),
        pow_rep 3 (b-1) 17 16 (by decide) (by decide),show a%8=3 by omega,
        show (b-1)%16=14 by omega]
      decide
    · apply bar m pl (by decide : 1<193) (show 193+1<u by omega)
      have hh : (a-1)%96=18 ∨ (a-1)%96=66 := by omega
      rw [Nat.mul_mod,pow_rep 2 (a-1) 193 96 (by decide) (by decide),
        pow_rep 3 b 193 16 (by decide) (by decide)]
      rcases hh with t|t <;> rcases g with z|z <;> rw [t,z] <;> decide

/-- If the smooth value minus one is prime, the two exponents
cannot have a common divisor exceeding one. -/
theorem primitive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (pr : (2^a*3^b-1).Prime) :
    a.Coprime b := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨s,hs⟩ := Nat.gcd_dvd_left a b
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_right a b
  change a=g*s at hs
  change b=g*t at ht
  have ps : 0<s := by by_contra! hh;rw [show s=0 by omega,mul_zero] at hs;omega
  have pt : 0<t := by by_contra! hh;rw [show t=0 by omega,mul_zero] at ht;omega
  let w := 2^s*3^t
  have h2 : 2 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ s by omega)
  have h3 : 3 ≤ 3^t := Nat.pow_le_pow_right (by decide : 0<3) (show 1 ≤ t by omega)
  have hw : 6 ≤ w := by unfold w;nlinarith
  have e : 2^a*3^b=w^g := by
    unfold w
    rw [mul_pow,←pow_mul,←pow_mul,mul_comm s g,mul_comm t g,←hs,←ht]
  rw [e] at pr
  change g=1
  by_contra ne
  have hi : w < w^g := by
    simpa using (Nat.pow_lt_pow_right (by omega : 1 < w) (by omega : 1 < g))
  have he : 1 ≡ w [MOD w-1] := (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)
  have hpow := he.pow g
  rw [one_pow] at hpow
  exact bad pr (show 1 < w-1 by omega) (by omega)
    ((Nat.modEq_iff_dvd' (by omega)).mp hpow)

private theorem repunit_growth {x k : ℕ} (hx : 9≤x) (hk : 2≤k) :
    2*(x-1)*k < x^k-1 := by
  suffices h : 2*x*k+1 < x^k by
    have t := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 (Nat.sub_le x 1))
    omega
  induction k, hk using Nat.le_induction with
  | base => nlinarith
  | succ k h ih =>
    rw [pow_succ]
    have hg := Nat.mul_lt_mul_of_pos_right ih (show 0<x by omega)
    nlinarith [Nat.mul_le_mul_left k (show 2*x≤x^2 by nlinarith)]

/-- A proper power with even base can have only two primes in its predecessor
    only if the predecessor of its base is itself a prime power. -/
theorem descend_minus {x k : ℕ} (hx : 9 ≤ x) (hk : 2 ≤ k) (he : 2 ∣ x)
    (h : (x^k-1).primeFactors.card = 2) : IsPrimePow (x-1) := by
  have big := repunit_growth hx hk
  have pos : 0 < x^k-1 := by omega
  have hd : x-1 ∣ x^k-1 := by
    have h0 : 1 ≡ x [MOD x-1] := (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)
    have hp := h0.pow k
    rw [one_pow] at hp
    exact (Nat.modEq_iff_dvd' (by omega)).mp hp
  by_contra hn
  have nt := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ x-1)).mp hn
  have cc := Finset.one_lt_card_iff_nontrivial.mpr nt
  have eq := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono hd pos.ne') (by omega)
  have dd : x^k-1 ∣ (x-1)*k := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p j hp hpj
    by_cases hj : j = 0
    · simp [hj]
    have pd : p ∣ x^k-1 := (dvd_pow_self p hj).trans hpj
    have dp : p ∣ x-1 := by
      apply Nat.dvd_of_mem_primeFactors
      rw [eq]
      exact Nat.mem_primeFactors.mpr ⟨hp, pd, pos.ne'⟩
    have pn : ¬p ∣ x := by
      intro px
      apply hp.not_dvd_one
      apply (Nat.dvd_add_right dp).mp
      rwa [Nat.sub_add_cancel (by omega)]
    have odd := hp.odd_of_ne_two (fun e => pn (e.symm ▸ he))
    have l := Nat.emultiplicity_pow_sub_pow hp odd dp pn k
    rw [one_pow, ← emultiplicity_mul hp.prime] at l
    rwa [pow_dvd_iff_le_emultiplicity, ← l, ← pow_dvd_iff_le_emultiplicity]
  have small := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<x-1) (by omega : 0<k)) dd
  rw [mul_assoc] at big
  omega

/-- In the congruence class s=t mod 4 the only possible base is 6.
    A power of five cannot be 7 mod 8. If it is -1 mod 9 it is also -1 mod 7. -/
lemma base_six {s t k : ℕ} (hs : 0<s) (ht : 0<t) (hk : 2≤k)
    (he : s%4=t%4) (h : ((2^s*3^t)^k-1).primeFactors.card=2) :
    s=1 ∧ t=1 := by
  by_contra hn
  let x := 2^s*3^t
  have hd : 2 ∣ x := dvd_mul_of_dvd_left (dvd_pow_self _ hs.ne') _
  have hx : 9 ≤ x := by
    have u : 2≤2^s := Nat.pow_le_pow_right (by decide : 0<2) hs
    have v : 3≤3^t := Nat.pow_le_pow_right (by decide : 0<3) ht
    dsimp [x]
    rcases (show 2≤ s ∨ 2≤ t by omega) with e|e
    · have : 4≤2^s := Nat.pow_le_pow_right (by decide : 0<2) e
      nlinarith
    · have : 9≤3^t := Nat.pow_le_pow_right (by decide : 0<3) e
      nlinarith
  have div5 : 5 ∣ x-1 := by
    have : x%5 = 1 := by
      unfold x
      rw [Nat.mul_mod, pow_rep 2 s 5 4 (by decide) (by decide),
        pow_rep 3 t 5 4 (by decide) (by decide), he]
      have aux : t%4<4 := by omega
      interval_cases t%4 <;> decide
    omega
  obtain ⟨q, j, hq, hj, eq⟩ :=
    (isPrimePow_nat_iff _).mp (descend_minus hx hk hd h)
  rw [← eq] at div5
  have p5 : Nat.Prime 5 := by decide
  have pq := (Nat.prime_dvd_prime_iff_eq p5 hq).mp (p5.dvd_of_dvd_pow div5)
  subst q
  have ht1 : t = 1 := by
    by_contra e
    have d9 : 9 ∣ x := dvd_mul_of_dvd_right
      (pow_dvd_pow (3:ℕ) (by omega : 2 ≤ t)) _
    have d7 : 7 ∣ x := by
      have e9 : 5^j%9 = 8 := by omega
      have e7 : 5^j%7 = 6 := by
        rw [pow_rep 5 j 9 6 (by decide) (by decide)] at e9
        rw [pow_rep 5 j 7 6 (by decide) (by decide)]
        have aux : j%6 < 6 := by omega
        interval_cases j%6 <;> norm_num at e9
        all_goals decide
      omega
    have p7 : Nat.Prime 7 := by decide
    rcases p7.dvd_mul.mp d7 with e2|e3
    · exact (by decide : ¬ 7 ∣ 2) (p7.dvd_of_dvd_pow e2)
    · exact (by decide : ¬ 7 ∣ 3) (p7.dvd_of_dvd_pow e3)
  have d8 : 8 ∣ x := dvd_mul_of_dvd_left
      (pow_dvd_pow (2:ℕ) (by omega : 3 ≤ s)) _
  have e8 : 5^j%8 = 7 := by omega
  rw [pow_rep 5 j 8 2 (by decide) (by decide)] at e8
  have aux : j%2 < 2 := by omega
  interval_cases j%2 <;> norm_num at e8

/-- A shared prime forces equality of the exponents and primality of their common value. -/
theorem common_prime {a b : ℕ} (ha : 7≤a) (hb : 7≤b)
    (e : a%12=b%12) (c : a%12=1 ∨ a%12=7)
    (h : (2^a*3^b-1).primeFactors.card=2) (hn : ¬ a.Coprime b) :
    b=a ∧ a.Prime := by
  obtain ⟨p, hp, ⟨s,hs⟩, ⟨t,ht⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have p2 : p ≠ 2 := by intro he; rw [he] at hs; omega
  have hc : Nat.Coprime 4 p := by
    apply Nat.Coprime.symm
    exact hp.coprime_iff_not_dvd.mpr fun h4 =>
      p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2^2 from h4)))
  have rem : s%4=t%4 := by
    have h0 : p*s ≡ p*t [MOD 4] := by
      change p*s%4 = p*t%4
      omega
    exact h0.cancel_left_of_coprime hc
  have hpow : 2^a*3^b = (2^s*3^t)^p := by
    rw [mul_pow, ←pow_mul, ←pow_mul, mul_comm s, mul_comm t, ←hs, ←ht]
  rw [hpow] at h
  have sp : 0<s := Nat.pos_of_mul_pos_left (show 0<p*s by omega)
  have tp : 0<t := Nat.pos_of_mul_pos_left (show 0<p*t by omega)
  obtain ⟨es,et⟩ := base_six sp tp hp.two_le rem h
  rw [es, mul_one] at hs
  rw [et, mul_one] at ht
  have ab : b = a := by omega
  exact ⟨ab, hs.symm ▸ hp⟩

/-- For a large power of two, the smaller neighbor cannot be a proper prime power. -/
lemma mersenne_rigid {a : ℕ} (ha : 300<a) (h : IsPrimePow (2^a-1)) :
    (2^a-1).Prime := by
  have h4 : 4 ∣ 2^a := pow_dvd_pow 2 (by omega : 2≤a)
  have pp : 0 < 2^a := by positivity
  obtain ⟨p,k,hp,hk,e⟩ := (isPrimePow_nat_iff _).mp h
  have ex : p^k + 1 = 2^a := by omega
  have po : ¬ 2 ∣ p := by
    intro hd
    have he : 2 ∣ p^k := dvd_pow hd hk.ne'
    omega
  rcases Nat.even_or_odd k with ⟨r,he⟩|ho
  · rw [he, ← two_mul, mul_comm 2, pow_mul] at ex
    have eq : (p^r)^2%4 = 3 := by omega
    rw [Nat.pow_mod] at eq
    have : p^r%4<4 := by omega
    interval_cases (p^r%4) <;> contradiction
  · have sub : (p:ℤ)^k - (-1:ℤ)^k = 2^a := by
      rw [ho.neg_one_pow, sub_neg_eq_add]
      exact_mod_cast ex
    have he := emultiplicity_pow_sub_pow_of_prime Int.prime_two
      (by omega : (2:ℤ) ∣ (p:ℤ) - (-1))
      (by omega : ¬ (2:ℤ) ∣ (p:ℤ))
      (show ¬ (2:ℤ) ∣ (k:ℤ) by have := Nat.odd_iff.mp ho; omega)
    have dvd : (2:ℤ)^a ∣ (p:ℤ)+1 := by
      rw [← sub_neg_eq_add, pow_dvd_iff_le_emultiplicity, ← he,
        ← pow_dvd_iff_le_emultiplicity, sub]
    have bound := Nat.le_of_dvd (by omega : 0<p+1) (show 2^a ∣ p+1 by exact_mod_cast dvd)
    have lower : p ≤ p^k := by simpa using Nat.pow_le_pow_right hp.pos (show 1≤k from hk)
    rwa [show 2^a-1 = p by omega]

/-- On the edge b=1, the positions at distance three impose a Mersenne prime
    and a prime power after removing the exact factor nine. -/
theorem binary_edge {a : ℕ} (ha : 300<a) (hc : a%12=1)
    (h : ∀ i : ℕ, i<9 → (2^a*3^1-5+i).primeFactors.card=2) :
    a.Prime ∧ (2^a-1).Prime ∧ IsPrimePow ((2^a+1)/3) := by
  have m : 2^a%9=2 := by
    rw [pow_rep 2 a 9 6 (by decide) (by decide), show a%6=1 by omega]
    decide
  have size : 1024 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤a)
  have mp := h 2 (by decide)
  have pp := h 8 (by decide)
  rw [show 2^a*3^1-5+2 = 3^1*(2^a-1) by omega] at mp
  rw [show 2^a*3^1-5+8 = 3^2*((2^a+1)/3) by omega] at pp
  have prime := mersenne_rigid ha
    (single Nat.prime_three (by decide) (by omega) (by omega) mp)
  exact ⟨(Nat.prime_of_pow_sub_one_prime (by omega) prime).2, prime,
    single Nat.prime_three (by decide) (by omega) (by omega) pp⟩

/-- On the prime diagonal the factors 5 and 7 occur exactly once. -/
theorem diagonal_factors {a : ℕ} (ha : 300<a) (hp : a.Prime)
    (h : ∀ i : ℕ, i<9 → (2^a*3^a-5+i).primeFactors.card=2) :
    IsPrimePow ((6^a-1)/5) ∧ IsPrimePow ((6^a+1)/7) := by
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h5 : ¬5 ∣ a := fun d => bad hp (by decide : 1<5) (by omega) d
  have h7 : ¬7 ∣ a := fun d => bad hp (by decide : 1<7) (by omega) d
  have m5 : 6^a%25=6 ∨ 6^a%25=11 ∨ 6^a%25=16 ∨ 6^a%25=21 := by
    rw [pow_rep 6 a 25 5 (by decide) (by decide)]
    rcases (show a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega) with e|e|e|e <;>
      rw [e] <;> decide
  have m7 : 6^a%49=6 ∨ 6^a%49=13 ∨ 6^a%49=20 ∨ 6^a%49=27 ∨ 6^a%49=34 ∨ 6^a%49=41 := by
    rw [pow_rep 6 a 49 14 (by decide) (by decide)]
    rcases (show a%14=1 ∨ a%14=3 ∨ a%14=5 ∨ a%14=9 ∨ a%14=11 ∨ a%14=13 by omega)
      with e|e|e|e|e|e <;> rw [e] <;> decide
  have size : 216 ≤ 6^a := Nat.pow_le_pow_right (by decide : 0<6) (by omega : 3≤a)
  have p := h 4 (by decide)
  have q := h 6 (by decide)
  rw [← mul_pow, show (2:ℕ)*3 = 6 by decide] at p q
  rw [show 6^a-5+4=5^1*((6^a-1)/5) by omega] at p
  rw [show 6^a-5+6=7^1*((6^a+1)/7) by omega] at q
  exact ⟨single (by decide : Nat.Prime 5) (by decide) (by omega) (by omega) p,
    single (by decide : Nat.Prime 7) (by decide) (by omega) (by omega) q⟩

/-- On the diagonal four small prime divisors eliminate entire residue classes
    of the exponent. -/
theorem diagonal_sieve {a : ℕ} (ha : 300<a) (hp : a.Prime)
    (up : (2^(a-1)*3^a-1).Prime) (uq : (2^(a-1)*3^a+1).Prime)
    (vp : (2^(a-2)*3^a-1).Prime)
    (wp : (2^a*3^(a-1)-1).Prime) (wq : (2^a*3^(a-1)+1).Prime) :
    (a%10=1 ∨ a%10=3) ∧ a%8 ≠ 7 ∧ a%9 ≠ 4 ∧
      a%11 ≠ 5 ∧ a%11 ≠ 7 ∧ a%11 ≠ 10 := by
  have u : 2^(a-1)*3^a = 3*6^(a-1) := by
    rw [show (6:ℕ)=2*3 by decide, mul_pow, mul_left_comm, ←pow_succ', Nat.sub_add_cancel (by omega : 1≤a)]
  have v : 2^(a-2)*3^a = 9*6^(a-2) := by
    rw [show (6:ℕ)=2*3 by decide, mul_pow, mul_left_comm, show (9:ℕ)=3^2 by decide,
      ← pow_add, Nat.add_sub_of_le (by omega : 2≤a)]
  have w : 2^a*3^(a-1) = 2*6^(a-1) := by
    rw [show (6:ℕ)=2*3 by decide, mul_pow, ←mul_assoc, ←pow_succ', Nat.sub_add_cancel (by omega : 1≤a)]
  rw [u] at up uq
  rw [v] at vp
  rw [w] at wp wq
  have l1 : 36 ≤ 6^(a-1) := Nat.pow_le_pow_right (by decide : 0<6) (by omega : 2 ≤ a-1)
  have l2 : 36 ≤ 6^(a-2) := Nat.pow_le_pow_right (by decide : 0<6) (by omega : 2 ≤ a-2)
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have no5 : ¬5 ∣ a := fun d => bad hp (by decide : 1<5) (by omega) d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hh
    rcases (show a%10=7 ∨ a%10=9 by omega) with e|e
    · apply bar wp wq (by decide : 1<11) (by omega)
      rw [Nat.mul_mod, pow_rep 6 (a-1) 11 10 (by decide) (by decide),
        show (a-1)%10=6 by omega]
      decide
    · apply bar up uq (by decide : 1<11) (by omega)
      rw [Nat.mul_mod, pow_rep 6 (a-1) 11 10 (by decide) (by decide),
        show (a-1)%10=8 by omega]
      decide
  · intro e
    apply bar wp wq (by decide : 1<17) (by omega)
    rw [Nat.mul_mod, pow_rep 6 (a-1) 17 16 (by decide) (by decide)]
    rcases (show (a-1)%16=6 ∨ (a-1)%16=14 by omega) with h|h <;> rw [h] <;> decide
  · intro e
    apply bad vp (by decide : 1<19) (by omega)
    apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ 9*6^(a-2))).mp
    change 1%19 = (9*6^(a-2))%19
    rw [Nat.mul_mod, pow_rep 6 (a-2) 19 9 (by decide) (by decide),
      show (a-2)%9=2 by omega]
    decide
  · intro e
    apply bar up uq (by decide : 1<23) (by omega)
    rw [Nat.mul_mod, pow_rep 6 (a-1) 23 11 (by decide) (by decide),
      show (a-1)%11=4 by omega]
    decide
  · intro e
    apply bar wp wq (by decide : 1<23) (by omega)
    rw [Nat.mul_mod, pow_rep 6 (a-1) 23 11 (by decide) (by decide),
      show (a-1)%11=6 by omega]
    decide
  · intro e
    apply bad vp (by decide : 1<23) (by omega)
    apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ 9*6^(a-2))).mp
    change 1%23 = (9*6^(a-2))%23
    rw [Nat.mul_mod, pow_rep 6 (a-2) 23 11 (by decide) (by decide),
      show (a-2)%11=8 by omega]
    decide

/-- The binary edge. -/
def H1 : Prop :=
  ∀ a : ℕ, 300 < a → a%12=1 → a.Prime →
    (2^a-1).Prime → IsPrimePow ((2^a+1)/3) →
    (2^(a-1)*3-1).Prime → (2^(a-1)*3+1).Prime → (2^(a-2)*3-1).Prime →
    ∃ i ∈ ({0,4,6} : Finset ℕ), (2^a*3-5+i).primeFactors.card ≠ 2

/-- The prime diagonal, with only the position N−5 left. -/
def H2 : Prop :=
  ∀ a : ℕ, 300 < a → a.Prime → a%6=1 →
    (a%10=1 ∨ a%10=3) → a%8≠7 → a%9≠4 →
    a%11≠5 → a%11≠7 → a%11≠10 →
    IsPrimePow ((6^a-1)/5) → IsPrimePow ((6^a+1)/7) →
    (2^(a-1)*3^a-1).Prime → (2^(a-1)*3^a+1).Prime →
    (2^(a-2)*3^a-1).Prime →
    (2^a*3^(a-1)-1).Prime → (2^a*3^(a-1)+1).Prime →
    (6^a-5).primeFactors.card ≠ 2

/-- The coprime interior. -/
def H3 : Prop :=
  ∀ a b : ℕ, 300 < a → 7 ≤ b →
    a%12=b%12 → (a%12=1 ∨ a%12=7) → a%20 ≠ 15 → a%48 ≠ 19 →
    a.Coprime b → (a-1).Coprime b → (a-2).Coprime b → a.Coprime (b-1) →
    (2^(a-1)*3^b-1).Prime → (2^(a-1)*3^b+1).Prime →
    (2^(a-2)*3^b-1).Prime →
    (2^a*3^(b-1)-1).Prime → (2^a*3^(b-1)+1).Prime →
    ∃ i ∈ ({0,4,6} : Finset ℕ), (2^a*3^b-5+i).primeFactors.card ≠ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064709_R2_H3_R1.H2 := by
  intro h1 h2 h3 a b ha e c ht
  by_contra! h
  have hal : 7≤a := by omega
  obtain ⟨up,uq,vp⟩ := even_positions hal (by omega : 0<b) h
  by_cases b1 : b=1
  · subst b
    obtain ⟨hp,hm,hq⟩ := binary_edge ha (by omega) h
    rw [pow_one] at up uq vp
    obtain ⟨i,hi,hbad⟩ := h1 a ha (by omega) hp hm hq up uq vp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    exact hbad (by simpa only [pow_one] using h i (by omega))
  have hbl : 7≤b := by omega
  obtain ⟨wp,wq⟩ := odd_positions (.inr (by omega : 6≤a)) (by omega : 2≤b) h
  by_cases c0 : a.Coprime b
  · obtain ⟨u,v⟩ := sieve hal (by omega : 2≤b) ht h
    have h20 : a%20≠15 := fun hh => u hh (by omega)
    have h48 : a%48≠19 := fun hh => v hh (by omega)
    have c1 := primitive (by omega : 0<a-1) (by omega : 0<b) up
    have c2 := primitive (by omega : 0<a-2) (by omega : 0<b) vp
    have c3 := primitive (by omega : 0<a) (by omega : 0<b-1) wp
    obtain ⟨i,hi,hbad⟩ := h3 a b ha hbl e c h20 h48 c0 c1 c2 c3 up uq vp wp wq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    exact hbad (h i (by omega))
  · have hm := h 4 (by decide)
    rw [show 2^a*3^b-5+4 = 2^a*3^b-1 by omega] at hm
    obtain ⟨ab, hp⟩ := common_prime hal hbl e c hm c0
    subst b
    obtain ⟨m5, m7⟩ := diagonal_factors ha hp h
    obtain ⟨r10,r8,r9,r5,r7,r11⟩ := diagonal_sieve ha hp up uq vp wp wq
    apply h2 a ha hp (by omega) r10 r8 r9 r5 r7 r11 m5 m7 up uq vp wp wq
    simpa only [Nat.add_zero, ← mul_pow, show (2:ℕ)*3=6 by decide] using h 0 (by decide)

end OMA.R_oeis_a064709_R2_H3_R1_H2_R2
