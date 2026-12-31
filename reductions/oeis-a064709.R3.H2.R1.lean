import OMAReductions.R_oeis_a064709_R3

-- Reduction oeis-a064709.R3.H2.R1 of step oeis-a064709.R3.H2
-- Credit: @PythonProgrammer77

-- Source: https://oeis.org/A064709 (Eggleton and MacDougall conjecture)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/285304
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405357
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403206
-- Credit: @PythonProgrammer77
-- The lifting lemmas, ternary repunit descent and period computations
-- are adapted from the last two submissions on the other reduction.

/-!
# The power-of-three case of the nine-term window

Write N = 2·3^b. Both N−3 and N+3 give actual primes after
division by three. The inner window forces b to be prime.
We exclude N+4 in every case. If N−4 is allowed, then b = 1 mod 12.

Set A = (3^b−1)/2, B = (3^b+1)/4, C = 3^b−2. These three odd
prime powers satisfy C+1 = 2A and A+1 = 2B. A common descent on
two Pell equations excludes squares for A and C. Lifting the exponent
then proves that A and C are prime. A divisor certificate eliminates
every b below 22573. The two remaining questions separate B prime
from B a proper odd power, leaving just N−5 and N±1 to test.
-/

namespace OMA.R_oeis_a064709_R3_H2_R1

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

/-- Here b is odd, so the ternary repunit itself is odd. -/
theorem repunit {b : ℕ} (hb : 2≤b) (ho : Odd b)
    (h : (2*3^b-2).primeFactors.card=2) : b.Prime := by
  have e : 3^b%4=3 := by
    rw [pow_rep 3 b 4 2 (by decide) (by decide),Nat.odd_iff.mp ho]
    decide
  have h3 : 9≤3^b := Nat.pow_le_pow_right (by decide : 0<3) hb
  let v := (3^b-1)/2
  have vodd : ¬2 ∣ v := by unfold v;omega
  have ve : 3^b-1=2*v := by unfold v;omega
  rw [show 2*3^b-2=2^2*v by omega] at h
  have hv := single Nat.prime_two (by decide : 0<2) (by omega : 0<v) vodd h
  obtain ⟨p,j,hp,hj,ep⟩ := (isPrimePow_nat_iff _).mp hv
  have podd : Odd p := hp.odd_of_ne_two (by
    intro pe
    apply vodd
    rw [← ep,pe]
    exact dvd_pow_self _ hj.ne')
  by_contra! hprime
  obtain ⟨m,⟨k,hk⟩,hm,mb⟩ := (Nat.not_prime_iff_exists_dvd_lt hb).mp hprime
  have kl : 2≤k := by
    by_contra! h
    interval_cases k <;> norm_num at hk <;> omega
  let x := 3^m
  have hx : 9≤x := Nat.pow_le_pow_right (by decide : 0<3) hm
  have ex : x^k-1=2*p^j := by unfold x;rw [← pow_mul,← hk,ve,ep]
  have xd : x-1 ∣ 2*p^j := by
    rw [←ex]
    have u : 1 ≡ x [MOD x-1] := (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)
    have h := u.pow k
    rw [one_pow] at h
    exact (Nat.modEq_iff_dvd' (by omega)).mp h
  have dp : p ∣ x-1 := by
    by_contra hpd
    have hc := hp.coprime_pow_of_not_dvd (m:=j) hpd
    have := Nat.le_of_dvd (by decide : 0<2) (hc.dvd_of_dvd_mul_right xd)
    omega
  have pn : ¬p ∣ x := by
    intro px
    have h1 : p ∣ 1 := by
      have hh := (Nat.dvd_add_right dp).mp (show p ∣ (x-1)+1 by rwa [Nat.sub_add_cancel (by omega)])
      exact hh
    exact hp.not_dvd_one h1
  have l := Nat.emultiplicity_pow_sub_pow hp podd dp pn k
  rw [one_pow,← emultiplicity_mul hp.prime] at l
  have dh : p^j ∣ (x-1)*k := by
    rw [pow_dvd_iff_le_emultiplicity,←l,←pow_dvd_iff_le_emultiplicity,ex]
    exact dvd_mul_left _ _
  have lower := Nat.le_of_dvd (Nat.mul_pos (show 0<x-1 by omega) (show 0<k by omega)) dh
  have big := repunit_growth hx kl
  rw [ex] at big
  nlinarith

private theorem prime_pair {a r : ℕ} (ha : 0 < a)
    (e : r+1 = 2*3^a ∨ r = 2*3^a+1)
    (h : ∃ p k : ℕ, p.Prime ∧ r = p^k) : r.Prime := by
  obtain ⟨p,k,hp,rfl⟩ := h
  have p3 : 3 ≤ (p:ℤ) := by
    have := hp.two_le
    by_contra! h
    have eq : p = 2 := by omega
    have hk : k ≠ 0 := by
      rintro rfl
      have := Nat.pow_le_pow_right (by decide : 0<3) ha
      norm_num at e this
      omega
    have d := dvd_pow_self p hk
    subst p
    omega
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|ho
  · rw [←two_mul,mul_comm 2 j,pow_mul] at e
    rcases e with e|e
    · have d3 : 3 ∣ 3^a := dvd_pow_self _ ha.ne'
      have t : ((p^j)^2)%3=2 := by omega
      rw [Nat.pow_mod] at t
      have : p^j%3<3 := by omega
      interval_cases (p^j%3) <;> contradiction
    · have : 3^a%2=1 := by rw [Nat.pow_mod];simp
      have t : ((p^j)^2)%4=3 := by omega
      rw [Nat.pow_mod] at t
      have : p^j%4<4 := by omega
      interval_cases (p^j%4) <;> contradiction
  · have h1 : k=1 := by
      rcases e with e|e
      · apply odd_rigidity (a:=1) (y:= -1) p3 ho ha _ (.inr rfl)
        rw [ho.neg_one_pow,sub_neg_eq_add,pow_one]
        exact_mod_cast e
      · apply odd_rigidity (a:=1) (y:=1) p3 ho ha _ (.inl rfl)
        rw [one_pow,sub_eq_iff_eq_add,pow_one]
        exact_mod_cast e
    rw [h1,pow_one];exact hp

private theorem twin_filter {a : ℕ} (ha : 3 ≤ a)
    (h : (2*3^a-1).Prime) (h' : (2*3^a+1).Prime) :
    a%2 = 0 ∧ a%6 ≠ 4 := by
  have high : 27 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0<3) ha
  constructor
  · by_contra hx
    apply bar h h' (by decide : 1 < 5) (by omega)
    rw [Nat.mul_mod,pow_rep 3 a 5 4 (by decide) (by decide)]
    rcases (show a%4=1 ∨ a%4=3 by omega) with he|he <;> rw [he] <;> decide
  · intro hx
    apply bar h h' (by decide : 1 < 7) (by omega)
    rw [Nat.mul_mod,pow_rep 3 a 7 6 (by decide) (by decide),hx]
    decide

private theorem identified {p x : ℕ} (hp : p.Prime) (hd : p ∣ x)
    (h : IsPrimePow x) : ∃ k : ℕ, x = p^k := by
  obtain ⟨q,k,hq,_,rfl⟩ := (isPrimePow_nat_iff _).mp h
  have e := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨k,by rw [e]⟩

private theorem side_power {b : ℕ} (hb : 7 ≤ b) :
    ((2*3^b-4).primeFactors.card=2 → IsPrimePow (3^b-2)) ∧
    ((2*3^b+4).primeFactors.card=2 → IsPrimePow (3^b+2)) := by
  have high : 3^7 ≤ 3^b := Nat.pow_le_pow_right (by decide) hb
  have odd : 3^b%2=1 := by rw [Nat.pow_mod];simp
  constructor
  · intro h
    apply single Nat.prime_two (by decide : 0<1) (by omega) (by omega)
    rwa [show 2^1*(3^b-2)=2*3^b-4 by omega]
  · intro h
    apply single Nat.prime_two (by decide : 0<1) (by omega) (by omega)
    rwa [show 2^1*(3^b+2)=2*3^b+4 by omega]

/-- A power of five at either extension has incompatible residues
modulo seven and nine. -/
private theorem five {b : ℕ} (hb : 7 ≤ b) (ho : b%6=1) (k : ℕ) :
    3^b-2 ≠ 5^k ∧ 3^b+2 ≠ 5^k := by
  have m : 3^b%7=3 := by rw [pow_rep 3 b 7 6 (by decide) (by decide),ho];decide
  have d : 9 ∣ 3^b := pow_dvd_pow 3 (by omega : 2 ≤ b)
  have h7 := pow_rep 5 k 7 6 (by decide) (by decide)
  have h9 := pow_rep 5 k 9 6 (by decide) (by decide)
  have : k%6<6 := by omega
  interval_cases (k%6) <;> norm_num at h7 h9 <;> omega

/- For b = 7 mod 12 the position N+1 has both 5 and 7.
A simple factor 5 would leave a power of 7, impossible mod 8.
A double factor 5 determines b mod 20, forcing 11 at N+4. -/
set_option maxHeartbeats 650000 in
private theorem wrong_side {b : ℕ} (he : b%12=7)
    (h : (2*3^b+1).primeFactors.card=2) (pp : IsPrimePow (3^b+2)) : False := by
  have m : 3^b%7=3 := by
    rw [pow_rep 3 b 7 6 (by decide) (by decide),show b%6=1 by omega];decide
  have f : 3^b%5=2 := by
    rw [pow_rep 3 b 5 4 (by decide) (by decide),show b%4=3 by omega];decide
  have g : 3^b%8=3 := by
    rw [pow_rep 3 b 8 2 (by decide) (by decide),show b%2=1 by omega];decide
  have d : 25 ∣ 2*3^b+1 := by
    by_contra nd
    obtain ⟨Y,eq⟩ : 5 ∣ 2*3^b+1 := by clear * - f;omega
    have not5 : ¬5 ∣ Y := by
      rintro ⟨w,hw⟩
      exact nd ⟨w,by rw [eq,hw];ring⟩
    have d7 : 7 ∣ 5*Y := by rw [←eq];clear * - m;omega
    have dy := ((show Nat.Prime 7 by decide).dvd_mul.mp d7).resolve_left (by decide)
    clear d7 m f nd
    have s := single (by decide : Nat.Prime 5) (by decide : 0<1)
      (by omega : 0<Y) not5 (by simpa only [pow_one,←eq] using h)
    obtain ⟨k,hk⟩ := identified (by decide : Nat.Prime 7) dy s
    have t := pow_rep 7 k 8 2 (by decide) (by decide)
    rcases (show k%2=0 ∨ k%2=1 by omega) with e|e <;> rw [e] at t <;> norm_num at t <;> omega
  clear g f h
  have t := pow_rep 3 b 25 20 (by decide) (by decide)
  have r : b%20=7 := by
    rcases (show b%20=3 ∨ b%20=7 ∨ b%20=11 ∨ b%20=15 ∨ b%20=19 by omega) with e|e|e|e|e <;>
      rw [e] at t <;> norm_num at t <;> omega
  have el : 3^b%11=9 := by
    rw [pow_rep 3 b 11 5 (by decide) (by decide),show b%5=2 by omega];decide
  obtain ⟨k,hk⟩ := identified (by decide : Nat.Prime 11) (by omega : 11 ∣ 3^b+2) pp
  have z := pow_rep 11 k 7 3 (by decide) (by decide)
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with e|e|e <;>
    rw [e] at z <;> norm_num at z <;> omega

/- The two conics used below share the same descent. Consecutive
coordinates y,z satisfy y²+z² = 2cyz-2(c-1), with c = 2 or 5.
Every third coordinate is a cubic in an earlier one. -/
set_option maxHeartbeats 1600000 in
private theorem tripleAux {c y z : ℤ} (f : ℕ → ℤ × ℤ)
    (f0 : f 0 = (1,1)) (fs : ∀ n, f (n+1) = (2*c*(f n).1-(f n).2,(f n).1))
    (hc : c = 2 ∨ c = 5)
    (h : y^2 + z^2 = 2*c*y*z-2*(c-1)) (hy : z ≤ y) (hz : 1 ≤ z)
    (hd : 3 ∣ y) : ∃ t : ℤ, 1 ≤ t ∧ y = t*(2*(c+1)*t^2-3) := by
  have Hc : 2 ≤ c := by omega
  have gen (u v : ℤ) (hu : v ≤ u) (hv : 1 ≤ v)
      (e : u^2+v^2 = 2*c*u*v-2*(c-1)) : ∃ i : ℕ, f i = (u,v) := by
    suffices G : ∀ N : ℕ, ∀ x w : ℤ, x ≤ N → w ≤ x → 1 ≤ w →
        x^2+w^2 = 2*c*x*w-2*(c-1) → ∃ i : ℕ, f i = (x,w) from
      G u.toNat u v (by omega) hu hv e
    intro N
    induction N with
    | zero => intros; omega
    | succ N ih =>
      intro x w b l r he
      by_cases eq : x = w
      · subst x
        have : w = 1 := by
          rcases hc with rfl|rfl <;> nlinarith
        exact ⟨0,by rw [f0,this]⟩
      let t := 2*c*w-x
      have hxt : x*t = w^2+2*(c-1) := by unfold t; linear_combination -he
      have ht : 1 ≤ t := by
        by_contra! ht
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by omega) (show t ≤ 0 by omega)]
      have tw : t ≤ w := by
        have hprod : (x-w)*(w-t)=2*(c-1)*(w^2-1) := by
          unfold t
          linear_combination he
        by_contra! gt
        have bad := mul_neg_of_pos_of_neg (show 0<x-w by omega) (show w-t<0 by omega)
        rw [hprod] at bad
        exact bad.not_ge (mul_nonneg (by omega) (by nlinarith))
      obtain ⟨i,hi⟩ := ih w t (by omega) tw ht (by unfold t; linear_combination he)
      exact ⟨i+1,by rw [fs,hi]; dsimp [t]; ring_nf⟩
  have inv (n : ℕ) : 1 ≤ (f n).2 ∧ (f n).2 ≤ (f n).1 ∧
      (f n).1^2+(f n).2^2 = 2*c*(f n).1*(f n).2-2*(c-1) := by
    induction n with
    | zero => rw [f0]; norm_num; ring
    | succ n ih =>
      obtain ⟨a,b,e⟩ := ih
      rw [fs]
      dsimp only
      refine ⟨by omega, by nlinarith, ?_⟩
      linear_combination e
  have stride (n : ℕ) : (f (3*n)).1 % 3 ≠ 0 ∧ (f (3*n+2)).1 % 3 ≠ 0 := by
    have step (i : ℕ) (hi : (f i).1 % 3 ≠ 0) : (f (i+3)).1 % 3 ≠ 0 := by
      rw [fs (i+2),fs (i+1),fs i]
      dsimp only
      rcases hc with rfl|rfl <;> omega
    induction n with
    | zero => rw [Nat.mul_zero,fs 1,fs 0,f0]; rcases hc with rfl|rfl <;> decide
    | succ n ih =>
      rw [Nat.mul_succ,show 3*n+3+2=3*n+2+3 by omega]
      exact ⟨step (3*n) ih.1,step (3*n+2) ih.2⟩
  have cube (n : ℕ) :
      f (3*n+1) = ((f n).1*(2*(c+1)*(f n).1^2-3),
        (2*(c+1)*(f n).1^2-1)*(f n).2 - 2*c*(f n).1) := by
    induction n with
    | zero => rw [Nat.mul_zero,fs,f0]; dsimp only; congr 1 <;> ring
    | succ n ih =>
      have e := (inv n).2.2
      rw [show 3*(n+1)+1=3*n+1+3 by omega,fs (3*n+1+2),fs (3*n+1+1),fs (3*n+1),ih,fs n]
      dsimp only
      apply Prod.ext
      · dsimp only
        linear_combination (2*(c+1)*((f n).2-4*c*(f n).1)) * e
      · dsimp only
        linear_combination (-2*(c+1)*(f n).1) * e
  obtain ⟨i,hi⟩ := gen y z hy hz h
  have m := stride (i/3)
  have rem : i = 3*(i/3)+1 := by
    by_contra hh
    rcases (show 3*(i/3)=i ∨ 3*(i/3)+2=i by omega) with e|e
    · have t := m.1
      rw [e,hi] at t
      exact t (Int.emod_eq_zero_of_dvd hd)
    · have t := m.2
      rw [e,hi] at t
      exact t (Int.emod_eq_zero_of_dvd hd)
  have v := inv (i/3)
  refine ⟨(f (i/3)).1, v.1.trans v.2.1, ?_⟩
  exact congrArg Prod.fst (hi.symm.trans ((congrArg f rem).trans (cube (i/3))))

private theorem triple {c y z : ℤ} (hc : c = 2 ∨ c = 5)
    (h : y^2 + z^2 = 2*c*y*z-2*(c-1)) (hy : z ≤ y) (hz : 1 ≤ z)
    (hd : 3 ∣ y) : ∃ t : ℤ, 1 ≤ t ∧ y = t*(2*(c+1)*t^2-3) := by
  let f : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (1,1)
    (fun _ p => (2*c*p.1-p.2,p.1))
  have f0 : f 0 = (1,1) := rfl
  have fs (n : ℕ) : f (n+1) = (2*c*(f n).1-(f n).2,(f n).1) := rfl
  exact tripleAux f f0 fs hc h hy hz hd

private theorem small_cubic {c t : ℤ} {d : ℕ} (hc : c = 2 ∨ c = 5) (ht : 1 ≤ t)
    (e : (3 : ℤ)^d = t*(2*(c+1)*t^2-3)) : (3 : ℤ)^d ≤ 9 := by
  have tpow : t.toNat ∣ 3^d := by
    have hh : (t.toNat : ℤ) ∣ (3:ℤ)^d := by
      rw [Int.toNat_of_nonneg (by omega)]
      exact ⟨_,e⟩
    exact_mod_cast hh
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp tpow
  by_cases h : i=0
  · rw [h,pow_zero] at hi
    rw [show t=1 by omega] at e
    rcases hc with rfl|rfl <;> linarith
  have h3 : (3:ℤ) ∣ t := by
    have := dvd_pow_self (3:ℕ) h
    rw [← hi] at this
    omega
  obtain ⟨r,hr⟩ := h3
  have rp : 1 ≤ r := by omega
  let w := 6*(c+1)*r^2-1
  have hw : 1 < w := by unfold w; rcases hc with rfl|rfl <;> nlinarith
  have dw : w ∣ (3:ℤ)^d := by
    refine ⟨3*t,?_⟩
    rw [e,hr]
    unfold w
    ring
  have wn : w.toNat ∣ 3^d := by
    have hh : (w.toNat : ℤ) ∣ (3:ℤ)^d := by
      rwa [Int.toNat_of_nonneg (by omega)]
    exact_mod_cast hh
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp wn
  have jn : j ≠ 0 := by intro h; rw [h,pow_zero] at hj; omega
  have := dvd_pow_self (3:ℕ) jn
  rw [← hj] at this
  have : (3:ℤ) ∣ w := by omega
  have : (3:ℤ) ∣ w+1 := ⟨2*(c+1)*r^2,by unfold w; ring⟩
  omega

private theorem no_squares {b : ℕ} (hb : 7 ≤ b) (ho : Odd b) (x : ℕ) :
    2*x^2+1 ≠ 3^b ∧ x^2+2 ≠ 3^b := by
  obtain ⟨d,rfl⟩ := ho
  let y := (3:ℤ)^d
  have high : 27 ≤ y := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (by omega : 3 ≤ d)
  have div : 3 ∣ y := dvd_pow_self _ (by omega : d ≠ 0)
  have pow : (3:ℤ)^(2*d+1) = 3*y^2 := by
    unfold y
    rw [pow_succ',mul_comm 2,pow_mul]
  constructor
  · intro h
    have e : 2*(x:ℤ)^2 + 1 = (3:ℤ)^(2*d+1) := by exact_mod_cast h
    rw [pow] at e
    have l : 5*y - 4*x ≤ y := by nlinarith
    have r : 1 ≤ 5*y - 4*x := by nlinarith
    obtain ⟨t,ht,et⟩ := triple (c:=5) (.inr rfl) (by nlinarith) l r div
    exact (by omega : 9 < y).not_ge (small_cubic (.inr rfl) ht et)
  · intro h
    have e : (x:ℤ)^2 + 2 = (3:ℤ)^(2*d+1) := by exact_mod_cast h
    rw [pow] at e
    have l : 2*y - x ≤ y := by nlinarith
    have r : 1 ≤ 2*y - x := by nlinarith
    obtain ⟨t,ht,et⟩ := triple (c:=2) (.inl rfl) (by nlinarith) l r div
    exact (by omega : 9 < y).not_ge (small_cubic (.inl rfl) ht et)

/-- If X and (X+1)/2 are odd prime powers and X is not a square,
the odd exponent on X cannot exceed one. -/
private theorem force_prime {X Q : ℕ} (hX : IsPrimePow X)
    (ns : ∀ t : ℕ, t^2 ≠ X) (e : X+1 = 2*Q) (hQ : IsPrimePow Q)
    (o : ¬ 2 ∣ Q) : X.Prime := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hX
  obtain ⟨q,j,hq,hj,rfl⟩ := (isPrimePow_nat_iff _).mp hQ
  have ho : Odd k := by
    rcases Nat.even_or_odd k with ⟨u,rfl⟩|hh
    · exact (ns (p^u) (by rw [pow_add,pow_two])).elim
    exact hh
  have qo := hq.odd_of_ne_two (by
    rintro rfl
    exact o (dvd_pow_self _ hj.ne'))
  have div : p+1 ∣ 2*q^j := by
    rw [←e]
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow p 1
  have dq : q ∣ p+1 := by
    by_contra h
    have cop := hq.coprime_pow_of_not_dvd (m:=j) h
    have t := Nat.le_of_dvd (by decide : 0<2) (cop.dvd_of_dvd_mul_right div)
    have := hp.two_le
    omega
  have pn : ¬q ∣ p := by
    intro dp
    exact hq.not_dvd_one ((Nat.dvd_add_right dp).mp dq)
  have l := Nat.emultiplicity_pow_add_pow hq qo dq pn ho
  rw [one_pow,←emultiplicity_mul hq.prime] at l
  have dh : q^j ∣ (p+1)*k := by
    rw [pow_dvd_iff_le_emultiplicity,←l,←pow_dvd_iff_le_emultiplicity,e]
    exact dvd_mul_left _ _
  have low := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos p) hk) dh
  by_cases one : k=1
  · rwa [one,pow_one]
  have kl : 3 ≤ k := by have := Nat.odd_iff.mp ho; omega
  have pl : 3 ≤ p := by
    have := hp.two_le
    by_contra! h
    have d := dvd_pow_self p hk.ne'
    rw [show p=2 by omega] at d e
    omega
  have gg : 2*(p+1)*k < p^k+1 := by
    clear hX hk ns e ho l dh low one
    induction k, kl using Nat.le_induction with
    | base =>
      nlinarith [Nat.mul_le_mul_left p (show 9 ≤ p^2 by nlinarith)]
    | succ u hu ih =>
      have t := Nat.mul_le_mul_right p (show 2*(p+1)*u ≤ p^u by omega)
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left u (show 6*(p+1) ≤ 2*(p+1)*p by nlinarith)]
  nlinarith

/- One proper divisor per exponent b = 12u+1, 1 ≤ u ≤ 1880.
It divides b or one of four numbers which must be prime. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem certificate : ∀ i : Fin 47, ∀ j : Fin 40,
    let b := 12*(40*i.val+j.val+1)+1
    let d : ℕ := ([[197, 5, 31, 7, 19, 23, 5, 19, 11, 11, 7, 5, 29, 11, 23, 179, 5, 7, 11, 19, 11, 5, 19, 11, 7, 19, 5, 23, 11, 19, 43, 5, 31, 11, 19, 127, 5, 19, 7, 13],
    [17, 5, 11, 11, 43, 7, 5, 23, 11, 19, 1777, 5, 7, 11, 29, 19, 5, 17, 11, 7, 23, 5, 31, 11, 11, 13, 5, 19, 11, 23, 19, 5, 31, 7, 17, 11, 5, 31, 11, 19],
    [7, 5, 19, 11, 2999, 19, 5, 7, 11, 23, 601, 5, 31, 11, 7, 223, 5, 11, 11, 59, 19, 5, 23, 11, 13, 19, 5, 31, 7, 19, 29, 5, 19, 11, 43, 7, 5, 13, 11, 11],
    [53, 5, 7, 11, 19, 17, 5, 19, 11, 7, 11, 5, 31, 11, 71, 23, 5, 23, 11, 19, 127, 5, 17, 7, 1979, 19, 5, 31, 11, 43, 7, 5, 11, 11, 19, 257, 5, 7, 11, 17],
    [19, 5, 19, 11, 7, 383, 5, 31, 11, 13, 23, 5, 19, 11, 11, 19, 5, 31, 7, 23, 29, 5, 13, 11, 19, 7, 5, 19, 11, 659, 19, 5, 7, 11, 29, 13, 5, 31, 11, 7],
    [19, 5, 19, 11, 23, 19, 5, 11, 11, 283, 17, 5, 23, 7, 19, 29, 5, 19, 11, 19, 7, 5, 29, 11, 37, 23, 5, 7, 11, 11, 47, 5, 19, 11, 7, 19, 5, 31, 11, 43],
    [11, 5, 31, 11, 17, 23, 5, 13, 7, 431, 19, 5, 31, 11, 43, 7, 5, 19, 11, 19, 13, 5, 7, 11, 29, 19, 5, 23, 11, 7, 117109, 5, 29, 11, 19, 43, 5, 19, 11, 6917],
    [19, 5, 31, 7, 11, 29, 5, 31, 11, 19, 7, 5, 19, 11, 197, 11, 5, 7, 11, 13, 23, 5, 23, 11, 7, 439, 5, 19, 11, 61, 19, 5, 13, 11, 19, 53, 5, 11, 7, 19],
    [29, 5, 19, 11, 23, 7, 5, 29, 11, 17, 29, 5, 7, 11, 19, 23, 5, 19, 11, 7, 19, 5, 23, 11, 23, 43, 5, 31, 11, 19, 11, 5, 19, 7, 53, 19, 5, 23, 11, 29],
    [7, 5, 29, 11, 13, 23, 5, 7, 11, 29, 19, 5, 11, 11, 7, 4567, 5, 13, 11, 19, 17, 5, 19, 11, 2731, 19, 5, 31, 7, 31, 13, 5, 31, 11, 11, 7, 5, 17, 11, 23],
    [19, 5, 7, 11, 29, 11, 5, 31, 11, 7, 23, 5, 19, 11, 17, 19, 5, 29, 11, 53, 31, 5, 31, 7, 19, 29, 5, 11, 11, 13, 7, 5, 23, 11, 23, 9479, 5, 7, 11, 19],
    [67, 5, 13, 11, 7, 19, 5, 19, 11, 11, 43, 5, 31, 11, 19, 13, 5, 19, 7, 2904329, 11, 5, 31, 11, 43, 7, 5, 23, 11, 19, 1489, 5, 7, 11, 29, 19, 5, 31, 11, 7],
    [23, 5, 11, 11, 19, 19, 5, 19, 11, 23, 19, 5, 31, 7, 13, 29, 5, 31, 11, 17, 7, 5, 19, 11, 11, 19, 5, 7, 11, 23, 53, 5, 31, 11, 7, 11, 5, 19, 11, 71],
    [13, 5, 23, 11, 439, 59, 5, 31, 7, 19, 29, 5, 19, 11, 43, 7, 5, 11, 11, 127, 43, 5, 7, 11, 19, 2113, 5, 19, 11, 7, 17, 5, 31, 11, 71, 23, 5, 31, 11, 11],
    [47, 5, 19, 7, 23, 19, 5, 17, 11, 43, 7, 5, 13, 11, 19, 23, 5, 7, 11, 29, 19, 5, 31, 11, 7, 13, 5, 31, 11, 19, 41, 5, 11, 11, 37, 19, 5, 23, 7, 19],
    [29, 5, 31, 11, 19, 7, 5, 19, 11, 47, 19, 5, 7, 11, 11, 293, 5, 31, 11, 7, 29, 5, 19, 11, 13, 11, 5, 31, 11, 47, 23, 5, 23, 7, 19, 17, 5, 13, 11, 43],
    [7, 5, 29, 11, 127, 1753, 5, 7, 11, 19, 13, 5, 17, 11, 7, 19, 5, 31, 11, 71, 43, 5, 31, 11, 19, 23, 5, 19, 7, 11, 19, 5, 31, 11, 23, 7, 5, 29, 11, 19],
    [11, 5, 7, 11, 29, 19, 5, 23, 11, 7, 131, 5, 31, 11, 19, 43, 5, 19, 11, 31, 19, 5, 11, 7, 353, 29, 5, 23, 11, 19, 7, 5, 19, 11, 926657, 13, 5, 7, 11, 29],
    [17, 5, 31, 11, 7, 311, 5, 19, 11, 23, 19, 5, 19, 11, 8191, 11, 5, 17, 7, 19, 23, 5, 19, 11, 43, 7, 5, 29, 11, 127, 3793, 5, 7, 11, 13, 43, 5, 11, 11, 7],
    [19, 5, 23, 11, 23, 29, 5, 13, 11, 19, 19, 5, 19, 7, 71, 19, 5, 31, 11, 11, 7, 5, 29, 11, 19, 727, 5, 7, 11, 19, 11, 5, 31, 11, 7, 23, 5, 23, 11, 19],
    [43, 5, 19, 11, 4217, 17, 5, 31, 7, 53, 29, 5, 11, 11, 19, 7, 5, 19, 11, 13, 19, 5, 7, 11, 29, 23, 5, 19, 11, 7, 23, 5, 13, 11, 11, 19, 5, 31, 11, 17],
    [601, 5, 31, 7, 19, 11, 5, 19, 11, 43, 7, 5, 23, 11, 31, 167, 5, 7, 11, 19, 9743, 5, 19, 11, 7, 19, 5, 11, 11, 53, 43, 5, 23, 11, 19, 127, 5, 19, 7, 59],
    [19, 5, 31, 11, 13, 7, 5, 29, 11, 11, 17, 5, 7, 11, 23, 19, 5, 13, 11, 7, 11, 5, 31, 11, 19, 23, 5, 17, 11, 67, 13, 5, 31, 7, 79, 29, 5, 23, 11, 19],
    [7, 5, 11, 11, 17, 19, 5, 7, 11, 23, 4651, 5, 31, 11, 7, 47, 5, 19, 11, 29, 19, 5, 31, 11, 11, 4663, 5, 31, 7, 13, 29, 5, 19, 11, 43, 7, 5, 29, 11, 41],
    [19, 5, 7, 11, 19, 53, 5, 19, 11, 7, 19, 5, 31, 11, 47, 13, 5, 11, 11, 19, 61, 5, 19, 7, 23, 19, 5, 31, 11, 43, 7, 5, 17, 11, 19, 23, 5, 7, 11, 11],
    [19, 5, 31, 11, 7, 3259, 5, 31, 11, 17, 11, 5, 19, 11, 13, 19, 5, 19, 7, 257, 29, 5, 31, 11, 19, 7, 5, 13, 11, 47, 19, 5, 7, 11, 29, 311, 5, 23, 11, 7],
    [13, 5, 19, 11, 71, 19, 5, 31, 11, 1777, 23, 5, 31, 7, 11, 19, 5, 19, 11, 23, 7, 5, 29, 11, 127, 11, 5, 7, 11, 19, 23, 5, 19, 11, 7, 19, 5, 17, 11, 13],
    [43, 5, 31, 11, 19, 59, 5, 11, 7, 47, 19, 5, 13, 11, 17, 7, 5, 29, 11, 19, 73, 5, 7, 11, 29, 13, 5, 31, 11, 7, 67, 5, 19, 11, 19, 43, 5, 19, 11, 2806847],
    [11, 5, 31, 7, 23, 23, 5, 23, 11, 19, 7, 5, 19, 11, 53, 19, 5, 7, 11, 29, 601, 5, 11, 11, 7, 17, 5, 19, 11, 23, 19, 5, 31, 11, 83, 9721, 5, 13, 7, 19],
    [23, 5, 17, 11, 11, 7, 5, 29, 11, 19, 13, 5, 7, 11, 19, 11, 5, 19, 11, 7, 19, 5, 23, 11, 47, 43, 5, 31, 11, 19, 127, 5, 19, 7, 21577, 19, 5, 11, 11, 43],
    [7, 5, 23, 11, 19, 41, 5, 7, 11, 13, 19, 5, 31, 11, 7, 23, 5, 31, 11, 11, 43, 5, 13, 11, 23, 19, 5, 31, 7, 29, 11, 5, 31, 11, 19, 7, 5, 19, 11, 23],
    [19, 5, 7, 11, 29, 19, 5, 17, 11, 7, 47, 5, 11, 11, 71, 19, 5, 23, 11, 23, 37, 5, 23, 7, 17, 29, 5, 19, 11, 43, 7, 5, 29, 11, 11, 131, 5, 7, 11, 19],
    [2347, 5, 19, 11, 7, 11, 5, 13, 11, 71, 23, 5, 23, 11, 19, 103, 5, 19, 7, 47, 13, 5, 19, 11, 43, 7, 5, 11, 11, 19, 443, 5, 7, 11, 23, 17, 5, 31, 11, 7],
    [83, 5, 31, 11, 19, 23, 5, 19, 11, 11, 19, 5, 17, 7, 23, 29, 5, 31, 11, 13, 7, 5, 19, 11, 107, 19, 5, 7, 11, 17, 31, 5, 13, 11, 7, 53, 5, 19, 11, 19],
    [19, 5, 11, 11, 353, 13, 5, 23, 7, 19, 29, 5, 19, 11, 29, 7, 5, 23, 11, 83, 23, 5, 7, 11, 11, 233, 5, 19, 11, 7, 19, 5, 31, 11, 53, 11, 5, 19, 11, 19],
    [17, 5, 19, 7, 13, 19, 5, 31, 11, 43, 7, 5, 29, 11, 19, 601, 5, 7, 11, 29, 19, 5, 23, 11, 7, 109, 5, 31, 11, 19, 13, 5, 19, 11, 17, 19, 5, 31, 7, 11],
    [29, 5, 31, 11, 19, 7, 5, 19, 11, 433847, 11, 5, 7, 11, 19, 23, 5, 23, 11, 7, 47, 5, 19, 11, 71, 19, 5, 31, 11, 13, 127, 5, 11, 7, 19, 29, 5, 19, 11, 23],
    [7, 5, 13, 11, 71, 17, 5, 7, 11, 19, 23, 5, 19, 11, 7, 13, 5, 31, 11, 23, 43, 5, 17, 11, 19, 11, 5, 19, 7, 1811, 19, 5, 23, 11, 43, 7, 5, 29, 11, 17],
    [59, 5, 7, 11, 29, 19, 5, 11, 11, 7, 19, 5, 23, 11, 13, 43, 5, 19, 11, 431, 19, 5, 31, 7, 251, 23, 5, 13, 11, 11, 7, 5, 19, 11, 23, 19, 5, 7, 11, 29],
    [11, 5, 31, 11, 7, 23, 5, 19, 11, 71, 17, 5, 31, 11, 41, 47, 5, 29, 7, 19, 29, 5, 11, 11, 23, 7, 5, 17, 11, 23, 61, 5, 7, 11, 19, 47, 5, 19, 11, 7],
    [19, 5, 31, 11, 11, 43, 5, 23, 11, 19, 127, 5, 13, 7, 15073, 11, 5, 31, 11, 43, 7, 5, 23, 11, 19, 13, 5, 7, 11, 29, 19, 5, 31, 11, 7, 29, 5, 11, 11, 19],
    [43, 5, 19, 11, 19, 19, 5, 31, 7, 223, 29, 5, 31, 11, 19, 7, 5, 19, 11, 11, 19, 5, 7, 11, 13, 59, 5, 31, 11, 7, 11, 5, 17, 11, 71, 19, 5, 13, 11, 1163],
    [53, 5, 19, 7, 19, 29, 5, 19, 11, 17, 7, 5, 11, 11, 59, 1553, 5, 7, 11, 19, 137, 5, 19, 11, 7, 19, 5, 31, 11, 71, 23, 5, 31, 11, 11, 107, 5, 19, 7, 23],
    [19, 5, 23, 11, 43, 7, 5, 29, 11, 13, 23, 5, 7, 11, 29, 19, 5, 31, 11, 7, 17, 5, 13, 11, 19, 23, 5, 11, 11, 2731, 19, 5, 23, 7, 23, 13, 5, 17, 11, 19],
    [7, 5, 19, 11, 59, 19, 5, 7, 11, 11, 53, 5, 31, 11, 7, 347, 5, 19, 11, 41, 11, 5, 31, 11, 31, 23, 5, 23, 7, 19, 29, 5, 19, 11, 13, 7, 5, 29, 11, 127],
    [2456963, 5, 7, 11, 19, 47, 5, 13, 11, 7, 19, 5, 31, 11, 23, 19, 5, 31, 11, 19, 13, 5, 19, 7, 11, 17, 5, 31, 11, 23, 7, 5, 29, 11, 19, 11, 5, 7, 11, 29],
    [19, 5, 17, 11, 7, 317, 5, 31, 11, 19, 43, 5, 19, 11, 113, 19, 5, 11, 7, 13, 23, 5, 23, 11, 19, 7, 5, 19, 11, 2411, 19, 5, 7, 11, 29, 23, 5, 31, 11, 7]].getD i.val []).getD j.val 0
    1 < d ∧ ((d < b ∧ b%d=0) ∨
      (d < 2*3^(b-1)-1 ∧ d < (3^b-1)/2 ∧
       ((2*3^(b-1)-1)%d=0 ∨ (2*3^(b-1)+1)%d=0 ∨
         (3^b-2)%d=0 ∨ ((3^b-1)/2)%d=0))) := by
  decide +kernel

private theorem threshold {b : ℕ} (hb : 13 ≤ b) (hr : b%12=1) (pr : b.Prime)
    (l : (2*3^(b-1)-1).Prime) (u : (2*3^(b-1)+1).Prime)
    (r : ((3^b-1)/2).Prime) (p : (3^b-2).Prime) : 22573 ≤ b := by
  by_contra! low
  let i : Fin 47 := ⟨(b/12-1)/40,by omega⟩
  let j : Fin 40 := ⟨(b/12-1)%40,by omega⟩
  have eq : 12*(40*i.val+j.val+1)+1 = b := by dsimp [i,j]; omega
  have aux : ∃ d : ℕ, 1 < d ∧ ((d < b ∧ b%d=0) ∨
      (d < 2*3^(b-1)-1 ∧ d < (3^b-1)/2 ∧
       ((2*3^(b-1)-1)%d=0 ∨ (2*3^(b-1)+1)%d=0 ∨
         (3^b-2)%d=0 ∨ ((3^b-1)/2)%d=0))) := by
    rw [←eq]
    exact ⟨_,certificate i j⟩
  obtain ⟨d,hd,⟨small,h⟩|⟨sm,sr,h|h|h|h⟩⟩ := aux
  · exact bad pr hd small (Nat.dvd_of_mod_eq_zero h)
  · exact bad l hd sm (Nat.dvd_of_mod_eq_zero h)
  · exact bad u hd (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact bad p hd (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact bad r hd sr (Nat.dvd_of_mod_eq_zero h)

/-- A proper power on the plus side would require an odd exponent
and the same order condition modulo a prime and its higher powers. -/
private theorem plus_restrictions {b q j : ℕ} (hb : b.Prime) (bl : 7 ≤ b)
    (hq : q.Prime) (hj : 0 < j) (eq : 3^b+1=4*q^j) (ne : q ≠ 2) :
    Odd j ∧ 2*b ∣ q-1 ∧ q^j ∣ 3^(q-1)-1 := by
  have odd := hq.odd_of_ne_two ne
  have jo : Odd j := by
    rcases Nat.even_or_odd j with ⟨u,rfl⟩|o
    · have lo : 2 ≤ q^u := hq.two_le.trans (Nat.le_self_pow (by omega) q)
      have fac : 3^b = (2*q^u-1)*(2*q^u+1) := by
        rw [pow_add] at eq
        rw [Nat.sub_mul,one_mul]
        have : 2*q^u+1 ≤ 2*q^u*(2*q^u+1) := by nlinarith
        have ee : 3^b + (2*q^u+1) = 2*q^u*(2*q^u+1) := by nlinarith
        omega
      have div (x : ℕ) (lx : 1<x) (dx : x ∣ 3^b) : 3 ∣ x := by
        obtain ⟨v,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dx
        exact dvd_pow_self _ (by rintro rfl; simp at lx)
      have h1 := div (2*q^u-1) (by omega) (by rw [fac]; exact dvd_mul_right _ _)
      have h2 := div (2*q^u+1) (by omega) (by rw [fac]; exact dvd_mul_left _ _)
      omega
    exact o
  have sq : q^j ∣ 9^b-1 := by
    have fact : 9^b-1 = (3^b-1)*(3^b+1) := by
      rw [show (9:ℕ)=3^2 by decide,← pow_mul,mul_comm 2,pow_mul,Nat.sub_mul,one_mul]
      rw [mul_add,mul_one,←pow_two]
      omega
    rw [fact,eq]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have m : 1 ≡ 9^b [MOD q^j] := (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity))).mpr sq
  have dq : q ∣ q^j := dvd_pow_self _ hj.ne'
  have o : orderOf (9 : ZMod q) = b := by
    let _ : Fact b.Prime := ⟨hb⟩
    apply orderOf_eq_prime
    · have := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (m.of_dvd dq).symm
      push_cast at this
      exact this
    · intro h
      have e : ((9 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using h
      have d : q ∣ 8 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 9)).mp
        ((ZMod.natCast_eq_natCast_iff _ _ q).mp e.symm)
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow (show q ∣ 2^3 from d))
      contradiction
  have db : b ∣ q-1 := by
    let _ : Fact q.Prime := ⟨hq⟩
    rw [←o]
    apply ZMod.orderOf_dvd_card_sub_one
    intro z
    have he := pow_orderOf_eq_one (9 : ZMod q)
    rw [o,z,zero_pow hb.ne_zero] at he
    exact zero_ne_one he
  have db2 : 2*b ∣ q-1 := by
    have bo := hb.odd_of_ne_two (by omega)
    exact (Nat.coprime_two_left.mpr bo).mul_dvd_of_dvd_of_dvd
      (by have := Nat.odd_iff.mp odd; omega) db
  refine ⟨jo,db2,?_⟩
  obtain ⟨t,ht⟩ := db2
  have M := m.pow t
  rw [one_pow,show (9:ℕ)=3^2 by decide,←pow_mul,←pow_mul,←mul_assoc,←ht] at M
  exact (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity))).mp M

/-- The five simultaneous primes case. -/
def H1 : Prop :=
  ∀ b : ℕ, 22573 ≤ b → b.Prime → b%12=1 →
    (2*3^(b-1)-1).Prime → (2*3^(b-1)+1).Prime →
    ((3^b-1)/2).Prime → (3^b-2).Prime → ((3^b+1)/4).Prime →
    (2*3^b-5).primeFactors.card ≠ 2 ∨ (2*3^b-1).primeFactors.card ≠ 2 ∨
    (2*3^b+1).primeFactors.card ≠ 2

/-- A proper odd power B = q^j must also satisfy the order and
higher divisibility restrictions below. -/
def H2 : Prop :=
  ∀ b q j : ℕ, 22573 ≤ b → b.Prime → b%12=1 →
    (2*3^(b-1)-1).Prime → (2*3^(b-1)+1).Prime →
    ((3^b-1)/2).Prime → (3^b-2).Prime →
    q.Prime → 5 ≤ j → Odd j → ¬3 ∣ j → 3^b+1 = 4*q^j →
    12*b ∣ q-1 → q^j ∣ 3^(q-1)-1 →
    (2*3^b-5).primeFactors.card ≠ 2 ∨ (2*3^b-1).primeFactors.card ≠ 2 ∨
    (2*3^b+1).primeFactors.card ≠ 2

lemma last_window (h1 : H1) (h2 : H2) {b : ℕ}
    (pr : b.Prime) (hb : 13 ≤ b) (hr : b%12=1)
    (l : (2*3^(b-1)-1).Prime) (u : (2*3^(b-1)+1).Prime)
    (hm : (2*3^b-2).primeFactors.card=2) (hp : (2*3^b+2).primeFactors.card=2)
    (hc : IsPrimePow (3^b-2)) (left : (2*3^b-1).primeFactors.card=2)
    (right : (2*3^b+1).primeFactors.card=2) : (2*3^b-5).primeFactors.card ≠ 2 := by
  let A := (3^b-1)/2
  let B := (3^b+1)/4
  have hi : 3^7 ≤ 3^b := Nat.pow_le_pow_right (by decide) (by omega)
  have md : 3^b%8=3 := by
    rw [pow_rep 3 b 8 2 (by decide) (by decide),show b%2=1 by omega]
    decide
  have ea : 3^b=2*A+1 := by unfold A;omega
  have eb : 3^b+1=4*B := by unfold B;omega
  have ao : ¬2 ∣ A := by omega
  have bo : ¬2 ∣ B := by omega
  have pa : IsPrimePow A := by
    apply single Nat.prime_two (by decide : 0<2) (by omega) ao
    rwa [show 2^2*A=2*3^b-2 by omega]
  have pb : IsPrimePow B := by
    apply single Nat.prime_two (by decide : 0<3) (by omega) bo
    rwa [show 2^3*B=2*3^b+2 by omega]
  have ns := no_squares (by omega : 7 ≤ b) (Nat.odd_iff.mpr (by omega))
  have ap : A.Prime := by
    apply force_prime pa _ (by omega : A+1=2*B) pb bo
    exact fun t et => (ns t).1 (by omega)
  have cp : (3^b-2).Prime := by
    apply force_prime hc _ (by omega : 3^b-2+1=2*A) pa ao
    exact fun t et => (ns t).2 (by omega)
  have big := threshold hb hr pr l u ap cp
  have need : (2*3^b-5).primeFactors.card ≠ 2 ∨ (2*3^b-1).primeFactors.card ≠ 2 ∨
      (2*3^b+1).primeFactors.card ≠ 2 := by
    obtain ⟨q,j,hq,hj,eq⟩ := (isPrimePow_nat_iff _).mp pb
    by_cases one : j=1
    · apply h1 b big pr hr l u ap cp
      change B.Prime
      rwa [←eq,one,pow_one]
    have ne : q ≠ 2 := by
      rintro rfl
      exact bo (eq ▸ dvd_pow_self _ hj.ne')
    rw [←eq] at eb
    obtain ⟨odd,d,t⟩ := plus_restrictions pr (by omega) hq hj eb ne
    -- Cubes modulo nine are 0, 1 or −1, whereas B is 7 modulo nine.
    have h9 : 9 ∣ 3^b := pow_dvd_pow 3 (by omega : 2 ≤ b)
    have nd : ¬3 ∣ j := by
      rintro ⟨v,hv⟩
      rw [hv,mul_comm 3 v,pow_mul] at eb
      have md9 : (q^v)^3%9=7 := by clear * - eb h9; omega
      rw [Nat.pow_mod] at md9
      have : q^v%9<9 := Nat.mod_lt _ (by decide)
      interval_cases (q^v%9) <;> contradiction
    -- Since B is 1 modulo twelve and j is odd, so is its prime base.
    have ql := hq.two_le
    have qbig := Nat.le_of_dvd (by omega : 0<q-1) d
    have n3 : ¬3 ∣ q := bad hq (by decide : 1<3) (by omega)
    have sq : q^2%12=1 := by
      have oq := Nat.odd_iff.mp (hq.odd_of_ne_two ne)
      have units : ∀ r : Fin 12, r.val%2=1 → r.val%3 ≠ 0 → r.val^2%12=1 := by decide
      rw [Nat.pow_mod]
      exact units ⟨q%12,Nat.mod_lt _ (by decide)⟩
        ((Nat.mod_mod_of_dvd q (by decide : 2 ∣ 12)).trans oq)
        (fun h => n3 (Nat.dvd_of_mod_eq_zero
          ((Nat.mod_mod_of_dvd q (by decide : 3 ∣ 12)).symm.trans h)))
    have qq := pow_rep q j 12 2 (by decide) sq
    rw [Nat.odd_iff.mp odd, pow_one] at qq
    have q4 : 3^b%16=3 := by
      rw [pow_rep 3 b 16 4 (by decide) (by decide),show b%4=1 by omega];decide
    have d12 : 12 ∣ q-1 := by clear * - qq eb q4 h9; omega
    have cop : Nat.Coprime b 12 := pr.coprime_iff_not_dvd.mpr
      (fun f => by have := Nat.le_of_dvd (by decide : 0<12) f; omega)
    have db := dvd_trans (dvd_mul_left b 2) d
    have dj : 5 ≤ j := by have := Nat.odd_iff.mp odd; omega
    exact h2 b q j big pr hr l u ap cp hq dj odd nd eb
      (cop.symm.mul_dvd_of_dvd_of_dvd d12 db) t
  exact need.resolve_right (by rintro (z|z); exact z left; exact z right)

lemma finish (h1 : H1) (h2 : H2) {b : ℕ}
    (bl : 4 ≤ b) (odd : Odd b) (r : b%6 ≠ 5)
    (l : (2*3^(b-1)-1).Prime) (u : (2*3^(b-1)+1).Prime)
    (left : (2*3^b-1).primeFactors.card=2) (right : (2*3^b+1).primeFactors.card=2)
    (hm : (2*3^b-2).primeFactors.card=2) (hp : (2*3^b+2).primeFactors.card=2) :
    ((2*3^b-4).primeFactors.card ≠ 2 ∧ (2*3^b+5).primeFactors.card ≠ 2) ∨
    ((2*3^b+4).primeFactors.card ≠ 2 ∧ (2*3^b-5).primeFactors.card ≠ 2) ∨
    ((2*3^b-4).primeFactors.card ≠ 2 ∧ (2*3^b+4).primeFactors.card ≠ 2) := by
  have pr := repunit (by omega : 2 ≤ b) odd hm
  have n3 : ¬3 ∣ b := fun d => bad pr (by decide : 1<3) (by omega) d
  have res : b%6=1 := by have := Nat.odd_iff.mp odd;omega
  have hb : 7 ≤ b := by omega
  obtain ⟨m,p⟩ := side_power hb
  rcases (show b%12=1 ∨ b%12=7 by omega) with h|h
  · have md : 3^b%5=3 := by
      rw [pow_rep 3 b 5 4 (by decide) (by decide),show b%4=1 by omega];decide
    have plus : (2*3^b+4).primeFactors.card ≠ 2 := by
      intro t
      obtain ⟨k,hk⟩ := identified (by decide : Nat.Prime 5) (by omega : 5 ∣ 3^b+2) (p t)
      exact (five hb res k).2 hk
    by_cases minus : (2*3^b-4).primeFactors.card=2
    · exact .inr (.inl ⟨plus,last_window h1 h2 pr (by omega) h l u hm hp (m minus) left right⟩)
    exact .inr (.inr ⟨minus,plus⟩)
  · have md : 3^b%5=2 := by
      rw [pow_rep 3 b 5 4 (by decide) (by decide),show b%4=3 by omega];decide
    refine .inr (.inr ⟨?_,fun t => wrong_side h right (p t)⟩)
    intro t
    obtain ⟨k,hk⟩ := identified (by decide : Nat.Prime 5) (by omega : 5 ∣ 3^b-2) (m t)
    exact (five hb res k).1 hk

theorem main : H1 → H2 → OMA.R_oeis_a064709_R3.H2 := by
  rintro h1 h2 q hq ⟨a,rfl⟩ _ m p g
  have ha : 3 ≤ a := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<3) (by omega : a ≤ 2)
    omega
  have l := prime_pair (by omega : 0<a) (.inl (show 2*3^a-1+1=2*3^a by omega)) m
  have u := prime_pair (by omega : 0<a) (.inr rfl) p
  obtain ⟨even,avoid⟩ := twin_filter ha l u
  have e : 6*3^a=2*3^(a+1) := by rw [pow_succ];ring
  rw [e] at g ⊢
  apply finish h1 h2 (by omega) (Nat.odd_iff.mpr (by omega)) (by omega) l u
  · convert g 2 (by decide) (by decide) using 3; omega
  · convert g 4 (by decide) (by decide) using 3; omega
  · convert g 1 (by decide) (by decide) using 3; omega
  · convert g 5 (by decide) (by decide) using 3; omega

end OMA.R_oeis_a064709_R3_H2_R1
