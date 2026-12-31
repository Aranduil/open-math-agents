import FormalConjectures.OEIS.«245211»

/-! Reduction of OEIS A245211 by the exact 2-adic valuations of the weighted prime-power divisor sums. -/
-- Credit: @ordinarybob
namespace OMA.R_OeisA245211_conjecture_R4
open Finset

private def W (p k : ℕ) := ∑ j ∈ range k, (j+1)*p^j
private def G (p k : ℕ) := ∑ j ∈ range k, p^j
private abbrev v (n : ℕ) := padicValNat 2 n

lemma w_succ (p k : ℕ) : W p (k+1)=W p k+(k+1)*p^k := by simp [W,sum_range_succ]
lemma g_succ (p k : ℕ) : G p (k+1)=G p k+p^k := by simp [G,sum_range_succ]
lemma w_pos (p k : ℕ) (hk : 0 < k) : 0 < W p k := by
  have h:=Finset.single_le_sum (f:=fun j : ℕ => (j+1)*p^j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  change 0 < ∑ j ∈ range k, (j+1)*p^j
  exact lt_of_lt_of_le (by decide : 0 < 1) (by simpa using h)
lemma g_pos (p k : ℕ) (hk : 0 < k) : 0 < G p k := by
  have h:=Finset.single_le_sum (f:=fun j : ℕ => p^j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  change 0 < ∑ j ∈ range k, p^j
  exact lt_of_lt_of_le (by decide : 0 < 1) (by simpa using h)

lemma w_double (p k : ℕ) : W p (2*k) = (1+p^k)*W p k + k*p^k*G p k := by
  rw [show 2*k=k+k by omega]
  unfold W G;rw [sum_range_add]
  simp_rw [pow_add]
  rw [add_mul,one_mul,mul_sum,mul_sum]
  simp_rw [←sum_add_distrib]
  apply sum_congr rfl;intro i hi;ring

lemma pow_odd (p : ℕ) (hp : p%2=1) (k : ℕ) : p^k%2=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih,hp]
lemma geom_mod (p : ℕ) (hp : p%2=1) (k : ℕ) : G p k%2=k%2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [g_succ,Nat.add_mod,ih,pow_odd p hp];omega
lemma moment_mod (p : ℕ) (hp : p%2=1) (k : ℕ) : W p (2*k)%2=k%2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=(2*k+1)+1 by omega,w_succ,w_succ]
    have a : ((2*k+1)*p^(2*k))%2=1 := by rw [Nat.mul_mod,pow_odd p hp];omega
    have b : ((2*k+1+1)*p^(2*k+1))%2=0 := by rw [Nat.mul_mod,pow_odd p hp];omega
    omega

lemma v_two : v 2 = 1 := padicValNat_self
lemma vmul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : v (a*b) = v a+v b := padicValNat.mul ha.ne' hb.ne'
lemma vodd {a : ℕ} (ha : a%2=1) : v a=0 := padicValNat.eq_zero_of_not_dvd (fun hh => by have :=Nat.mod_eq_zero_of_dvd hh;omega)
lemma veven {a : ℕ} (ha : 0 < a) (h : a%2=0) : 1 ≤ v a :=
  one_le_padicValNat_of_dvd ha.ne' (Nat.dvd_of_mod_eq_zero h)
lemma vone {a : ℕ} (h : a%4=2) : v a=1 := by
  have pos : 0 < a := by omega
  have low:=veven pos (by omega)
  have upper : ¬2 ≤ v a := fun hv => by
    have hd : 2^2 ∣ a := (padicValNat_dvd_iff_le (p:=2) pos.ne').mpr hv
    have hh : a%4=0 := Nat.mod_eq_zero_of_dvd hd;omega
  omega

lemma odd_square_pow (p : ℕ) (hp : p%2=1) (k : ℕ) : p^(2*k)%4=1 := by
  have sq : p^2%4=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases (show p%4=1 ∨ p%4=3 by omega) with h|h <;> rw [h] <;> decide
  rw [pow_mul];induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih,sq]

lemma vadd_low {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : v a < v b) : v (a+b)=v a := by
  have hh : padicValRat 2 (a:ℚ) < padicValRat 2 (b:ℚ) := by simpa only [padicValRat.of_nat,Int.ofNat_lt] using h
  have z:=padicValRat.add_eq_of_lt (p:=2) (q:=(a:ℚ)) (r:=(b:ℚ)) (by positivity) (by positivity) (by positivity) hh
  rw [←Nat.cast_add,padicValRat.of_nat,padicValRat.of_nat] at z;exact_mod_cast z

lemma vremove {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : v (a+b) < v b) : v a=v (a+b) := by
  have hh : padicValRat 2 ((a+b:ℕ):ℚ) < padicValRat 2 (-(b:ℚ)) := by
    rw [padicValRat.neg,padicValRat.of_nat,padicValRat.of_nat];exact_mod_cast h
  have x : ((a+b:ℕ):ℚ) + -(b:ℚ) = (a:ℚ) := by push_cast;ring
  have z:=padicValRat.add_eq_of_lt (p:=2) (by rw [x];positivity) (by positivity) (by exact neg_ne_zero.mpr (by positivity)) hh
  rw [x,padicValRat.of_nat,padicValRat.of_nat] at z;exact_mod_cast z

theorem even_length (p : ℕ) (hp : p%2=1) (k : ℕ) : v (W p (2*k))=v k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases zero : k=0
    · subst k;rfl
    by_cases odd : k%2=1
    · rw [vodd odd,vodd (by rw [moment_mod p hp];exact odd)]
    let t:=k/2
    have ht : 0 < t := by dsimp [t];omega
    have tk : 2*t=k := by dsimp [t];omega
    have z:=ih t (by omega)
    have wp:=w_pos p (2*t) (by omega)
    have gp:=g_pos p (2*t) (by omega)
    have pp : 0 < p^(2*t) := pow_pos (by omega) _
    have va : v ((1+p^(2*t))*W p (2*t)) = 1+v t := by
      rw [vmul (by omega) wp,vone (by have := odd_square_pow p hp t;omega),z]
    have vb : 1+v t < v ((2*t)*p^(2*t)*G p (2*t)) := by
      rw [vmul (by positivity) gp,vmul (by omega) pp,vmul (by decide) ht,v_two]
      have ge:=veven gp (by rw [geom_mod p hp];omega)
      omega
    rw [←tk,w_double p (2*t),vadd_low (by positivity) (by positivity) (va ▸ vb),va,vmul (by decide) ht,v_two]

theorem odd_length (p : ℕ) (hp : p%2=1) (k : ℕ) : v (W p (2*k+1))=v (k+1) := by
  have we:=even_length p hp (k+1)
  have wpos:=w_pos p (2*k+1) (by omega)
  have pp : 0 < p^(2*k+1) := pow_pos (by omega) _
  rw [show 2*(k+1)=(2*k+1)+1 by omega,w_succ] at we
  have vv : v ((2*k+1+1)*p^(2*k+1)) = 1+v (k+1) := by
    rw [show 2*k+1+1=2*(k+1) by omega,vmul (by positivity) pp,vmul (by decide) (by omega),v_two,vodd (pow_odd p hp _)];omega
  have hh:=vremove wpos (show 0 < (2*k+1+1)*p^(2*k+1) by positivity) (by rw [we,vv];omega)
  exact hh.trans we

theorem prime_power_valuation (p e : ℕ) (hp : p%2=1) :
    v (W p (e+1))+1 = v (e+1)+v (e+2) := by
  rcases Nat.even_or_odd e with ⟨k,h⟩|⟨k,h⟩
  · have e2 : e=2*k := by omega
    rw [e2,odd_length p hp,vodd (show (2*k+1)%2=1 by omega),show 2*k+2=2*(k+1) by omega,vmul (by decide) (by omega),v_two];omega
  · have e2 : e=2*k+1 := by omega
    rw [e2,show 2*k+1+1=2*(k+1) by omega,even_length p hp,vmul (by decide) (by omega),v_two,vodd (show (2*k+1+2)%2=1 by omega)];omega

open Finset OeisA245211
private def moment (n : ℕ) := ∑ d ∈ n.divisors, d*d.divisors.card

-- Elementary multiplicativity and divisor budget from the merged R3 reduction.
private theorem moment_eq {x : ℕ} (hx : x ≠ 0) :
    (∑ d ∈ x.divisors, d * d.divisors.card) = a x + x * x.divisors.card := by
  conv_lhs => rw [← Nat.insert_self_properDivisors hx, sum_insert Nat.self_notMem_properDivisors]
  simp [a, add_comm]

private theorem moment_mul {x y : ℕ} (h : x.Coprime y) :
    (∑ d ∈ (x*y).divisors, d * d.divisors.card) = (∑ d ∈ x.divisors, d * d.divisors.card) * (∑ d ∈ y.divisors, d * d.divisors.card) := by
  rw [h.divisors_mul, sum_map]
  change (∑ z ∈ (x.divisors ×ˢ y.divisors).attach,
    z.val.1 * z.val.2 * (z.val.1 * z.val.2).divisors.card) = _
  rw [sum_attach (f := fun z : ℕ × ℕ => z.1*z.2*(z.1*z.2).divisors.card),
    sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

private theorem card_pos {x : ℕ} (hx : 0 < x) : 0 < x.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hx.ne'⟩

private theorem card_two {x : ℕ} (hx : 1 < x) : 2 ≤ x.divisors.card := by
  have h := card_pos (by omega : 0 < x)
  have h' : x.divisors.card ≠ 1 := fun e => (by omega : x ≠ 1) ((Nat.divisors_card_eq_one_iff x).mp e)
  omega

private theorem cofactor_budget {p m : ℕ} (hp : 1 < p) (hm : 1 < m)
    (hfix : a (p*m) = p*m) : m.divisors.card < p := by
  let f := fun d : ℕ => d * d.divisors.card
  have hlt : m < p*m := by nlinarith
  have hm' : m ∈ (p*m).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, hlt⟩
  have h1 : 1 ∈ (p*m).properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
  have h1' : 1 ∈ (p*m).properDivisors.erase m :=
    mem_erase.mpr ⟨by omega, h1⟩
  have hs := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) h1'
  have ht := sum_erase_add (p*m).properDivisors f hm'
  change (∑ d ∈ (p*m).properDivisors, f d) = p*m at hfix
  rw [hfix] at ht
  have hf : f 1 = 1 := by simp [f]
  rw [hf] at hs
  change _ + m * m.divisors.card = p*m at ht
  have hstrict : m * m.divisors.card < p*m := by omega
  rw [Nat.mul_comm p m] at hstrict
  exact (Nat.mul_lt_mul_left (by omega : 0 < m)).mp hstrict



lemma fixed_odd {n : ℕ} (hn : 0 < n) (hf : a n=n) : n%2=1 := by
  by_contra bad
  have he : 2*(n/2)=n := by omega
  by_cases sm : n ≤ 2
  · have eq : n=2 := by omega
    rw [eq] at hf;exact (by decide : a 2 ≠ 2) hf
  have h:=cofactor_budget (p:=2) (m:=n/2) (by decide) (by omega) (by rwa [he])
  have :=card_two (x:=n/2) (by omega)
  omega

lemma prime_moment_eq (p e : ℕ) (hp : p.Prime) : moment (p^e)=W p (e+1) := by
  unfold moment W
  rw [Nat.divisors_prime_pow hp,sum_map]
  apply sum_congr rfl;intro i _
  change p^i*(p^i).divisors.card=(i+1)*p^i
  rw [Nat.divisors_prime_pow hp,card_map,card_range,mul_comm]

lemma moments (n : ℕ) (hn : 0 < n) : moment n = ∏ p ∈ n.primeFactors, W p (n.factorization p+1) := by
  have hh:=Nat.multiplicative_factorization moment (fun _ _ h => moment_mul h) (by simp [moment]) hn.ne'
  rw [hh]
  change (∏ p ∈ n.primeFactors, moment (p^n.factorization p)) = _
  exact prod_congr rfl (fun p hp => prime_moment_eq _ _ (Nat.prime_of_mem_primeFactors hp))

lemma tau (n : ℕ) (hn : 0 < n) : n.divisors.card= ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
  have hh:=Nat.multiplicative_factorization (fun x : ℕ => x.divisors.card) (fun _ _ h => h.card_divisors_mul) (by simp) hn.ne'
  rw [hh]
  change (∏ p ∈ n.primeFactors, (p^n.factorization p).divisors.card) = _
  exact prod_congr rfl (fun p hp => by simp [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)])

lemma vprod {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ S, 0 < f i) :
    v (∏ i ∈ S,f i) = ∑ i ∈ S,v (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [v]
  | insert i S hi ih =>
    have is:=h i (mem_insert_self ..)
    have rs : ∀ j ∈ S, 0 < f j := fun j hj=>h j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,vmul is (prod_pos rs),ih rs]

lemma fixed_sum {n : ℕ} (hn : 0 < n) (hf : a n=n) :
    v (n.divisors.card+1) = ∑ p ∈ n.primeFactors, v (W p (n.factorization p+1)) := by
  have eq : moment n = n*(n.divisors.card+1) := by
    rw [moment,moment_eq hn.ne',hf];ring
  rw [←vprod _ _ (fun _ _=>w_pos _ _ (by omega)),←moments n hn,eq,vmul hn (by omega),vodd (fixed_odd hn hf),zero_add]

lemma factor_odd {n p : ℕ} (h : n%2=1) (hp : p ∈ n.primeFactors) : p%2=1 := by
  have hd:=Nat.dvd_of_mem_primeFactors hp
  by_contra bad
  have hh : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  have :=Nat.mod_eq_zero_of_dvd (hh.trans hd)
  omega

theorem exponent_balance {n : ℕ} (hn : 0 < n) (hf : a n=n) :
    v (n.divisors.card+1)+n.primeFactors.card =
      ∑ p ∈ n.primeFactors, (v (n.factorization p+1)+v (n.factorization p+2)) := by
  rw [fixed_sum hn hf]
  calc (∑ p ∈ n.primeFactors, v (W p (n.factorization p+1))) + n.primeFactors.card =
       ∑ p ∈ n.primeFactors, (v (W p (n.factorization p+1)) + 1) := by simp [sum_add_distrib]
       _ = _ := sum_congr rfl (fun p hp => prime_power_valuation p _ (factor_odd (fixed_odd hn hf) hp))

lemma even_tau_of_odd_exp {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors) (h : n.factorization p%2=1) :
    n.divisors.card%2=0 := by
  have d : 2 ∣ n.factorization p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  rw [tau n hn]
  exact Nat.mod_eq_zero_of_dvd (d.trans (Finset.dvd_prod_of_mem (fun x => n.factorization x+1) hp))

theorem allowed_exponents {n : ℕ} (hn : 0 < n) (hf : a n=n) (ht : n.divisors.card%2=0) :
    ∀ p ∈ n.primeFactors, n.factorization p%4 ≤ 1 := by
  intro p hp
  have h:=fixed_sum hn hf
  rw [vodd (show (n.divisors.card+1)%2=1 by omega)] at h
  have q:=single_le_sum (f:=fun x : ℕ => v (W x (n.factorization x+1))) (fun _ _ => Nat.zero_le _) hp
  have vv:=prime_power_valuation p (n.factorization p) (factor_odd (fixed_odd hn hf) hp)
  have zero : v (W p (n.factorization p+1))=0 := by omega
  have not4 (t : ℕ) (htp : 0 < t) (h : 4 ∣ t) : 2 ≤ v t :=
    (padicValNat_dvd_iff_le (p:=2) htp.ne').mp h
  by_contra bad
  rcases (show n.factorization p%4=2 ∨ n.factorization p%4=3 by omega) with eq|eq
  · have :=not4 (n.factorization p+2) (by omega) (Nat.dvd_of_mod_eq_zero (by omega));omega
  · have :=not4 (n.factorization p+1) (by omega) (Nat.dvd_of_mod_eq_zero (by omega));omega

open Finset OeisA245211

lemma val_odd_power_add_one (x k : ℕ) (hx : 1 < x) (odd : x%2=1) :
    v (x^(2*k+1)+1)=v (x+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq : x^(2*(k+1)+1)+1 = (x^(2*k+1)+1) + (x^(2*k+1)*(x-1))*(x+1) := by
      obtain ⟨y,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,Nat.succ_sub_one,Nat.succ_eq_add_one];ring
    have pp : 0 < x^(2*k+1) := pow_pos (by omega) _
    have xm : 0 < x-1 := by omega
    have hh := veven xm (show (x-1)%2=0 by omega)
    rw [eq,vadd_low (by omega) (by positivity),ih]
    rw [ih,vmul (by positivity) (by omega),vmul pp xm];omega

theorem no_uniform_even {n e : ℕ} (hn : 0 < n) (he : 0 < e) (even : e%2=0)
    (hu : ∀ p ∈ n.primeFactors, n.factorization p=e) : a n ≠ n := by
  intro hf
  let k:=n.primeFactors.card
  have tc : n.divisors.card = (e+1)^k := by
    rw [tau n hn]
    calc ∏ p ∈ n.primeFactors,(n.factorization p+1) = ∏ _ ∈ n.primeFactors,(e+1) :=
           prod_congr rfl (fun p hp => by rw [hu p hp])
         _ = _ := by simp [k]
  have balance:=exponent_balance hn hf
  have sumv : (∑ p ∈ n.primeFactors,(v (n.factorization p+1)+v (n.factorization p+2))) =
      k*v (e+2) := by
    calc _ = ∑ _ ∈ n.primeFactors,v (e+2) := sum_congr rfl (fun p hp => by rw [hu p hp,vodd (show (e+1)%2=1 by omega),zero_add])
         _ = _ := by simp [k]
  rw [tc,sumv] at balance
  change v ((e+1)^k+1)+k=k*v (e+2) at balance
  have vpos : 1 ≤ v (e+2) := veven (by omega) (by omega)
  let c:=v (e+2)-1
  have vc : v (e+2)=c+1 := by dsimp [c];omega
  rw [vc,mul_add,mul_one] at balance
  have eq : v ((e+1)^k+1)=k*c := by omega
  rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · have kk : k=2*j := by omega
    have vv:=odd_square_pow (e+1) (show (e+1)%2=1 by omega) j
    rw [kk,vone (show ((e+1)^(2*j)+1)%4=2 by omega)] at eq
    rw [mul_assoc] at eq;omega
  · have kk : k=2*j+1 := by omega
    rw [kk,val_odd_power_add_one _ j (by omega) (by omega)] at eq
    have h : c+1=(2*j+1)*c := by simpa only [←vc,show e+1+1=e+2 by omega] using eq
    by_cases j0 : j=0
    · subst j;simp at h
    · have : 3*c ≤ (2*j+1)*c := Nat.mul_le_mul_right c (by omega)
      by_cases cc : c=0
      · simp [cc] at h
      · have cp : 1 ≤ c := by omega
        omega

lemma square_of_even_exponents {n : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, n.factorization p%2=0) : IsSquare n := by
  let b:=∏ p ∈ n.primeFactors,p^(n.factorization p/2)
  refine ⟨b,?_⟩
  rw [←pow_two];dsimp only [b];rw [←Finset.prod_pow]
  calc n = ∏ p ∈ n.primeFactors,p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn.ne'
       _ = _ := prod_congr rfl (fun p hp => by rw [←pow_mul,show n.factorization p/2*2=n.factorization p by have :=h p hp;omega])

theorem nonsquare_exponents {n : ℕ} (hn : 0 < n) (hf : a n=n) (hs : ¬IsSquare n) :
    ∀ p ∈ n.primeFactors, n.factorization p%4 ≤ 1 := by
  have non : ¬∀ p ∈ n.primeFactors,n.factorization p%2=0 := fun h => hs (square_of_even_exponents hn h)
  push Not at non
  obtain ⟨p,hp,hd⟩:=non
  exact allowed_exponents hn hf (even_tau_of_odd_exp hn hp (by omega))

theorem fourth_power_or_squarefree {n : ℕ} (hn : 0 < n) (hf : a n=n) :
    Squarefree n ∨ ∃ p ∈ n.primeFactors, 4 ≤ n.factorization p := by
  classical
  by_contra! bad
  obtain ⟨hs,small⟩:=bad
  have repeatedPrime : ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p := by
    by_contra! no
    apply hs;apply Nat.squarefree_of_factorization_le_one hn.ne'
    intro p
    by_cases mem : p ∈ n.primeFactors
    · have :=no p mem;omega
    · have h0 : n.factorization p=0 := Finsupp.notMem_support_iff.mp mem
      omega
  obtain ⟨p,pm,ep⟩:=repeatedPrime
  by_cases hoe : ∃ q ∈ n.primeFactors,n.factorization q%2=1
  · obtain ⟨q,qm,eq⟩:=hoe
    have :=allowed_exponents hn hf (even_tau_of_odd_exp hn qm eq) p pm
    have :=small p pm;omega
  · push Not at hoe
    apply no_uniform_even hn (by decide : 0 < 2) (by decide) _ hf
    intro q qm
    have qe : 0 < n.factorization q := Finsupp.mem_support_iff.mp qm |> Nat.pos_of_ne_zero
    have :=small q qm;have :=hoe q qm;omega

open Finset OeisA245211

private def flag (e : ℕ) : ℕ := if e%4=2 then 1 else 0

private lemma prod_mod_four (S : Finset ℕ) (f : ℕ → ℕ) (ev : ∀ p ∈ S,f p%2=0) :
    (∏ p ∈ S, (f p+1))%4 = if (∑ p ∈ S,flag (f p))%2=0 then 1 else 3 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have ep:=ev p (mem_insert_self _ _)
    have prev:=ih (fun q hq => ev q (mem_insert_of_mem hq))
    rw [prod_insert hp, sum_insert hp, Nat.mul_mod, prev]
    by_cases eb : f p%4=2
    · rw [show (f p+1)%4=3 by omega, flag, if_pos eb]
      split <;> split <;> omega
    · rw [show (f p+1)%4=1 by omega, flag, if_neg eb]
      split <;> split <;> omega

private lemma val_two {a : ℕ} (ha : a%8=4) : v a=2 := by
  have lo : 2 ≤ v a := (padicValNat_dvd_iff_le (p:=2) (a:=a) (n:=2) (by omega)).mp (Nat.dvd_of_mod_eq_zero (by norm_num;omega))
  have hi : ¬3 ≤ v a := fun t => by
    have hh : 2^3 ∣ a := (padicValNat_dvd_iff_le (p:=2) (by omega : a≠0)).mpr t
    have :=Nat.mod_eq_zero_of_dvd hh;norm_num at this;omega
  omega

theorem exceptional_profile {n : ℕ} (hn : 0 < n) (hf : a n=n)
    (ev : ∀ p ∈ n.primeFactors, n.factorization p%2=0) :
    let k:=∑ p ∈ n.primeFactors, (if n.factorization p%4=2 then 1 else 0 : ℕ)
    k%2=1 ∧ (k=1 → ∃ p ∈ n.primeFactors,n.factorization p%8=6) := by
  let K:=∑ p ∈ n.primeFactors,flag (n.factorization p)
  change K%2=1 ∧ (K=1 → _)
  have t:=prod_mod_four n.primeFactors n.factorization ev
  rw [←tau n hn] at t
  change n.divisors.card%4=(if K%2=0 then 1 else 3) at t
  have wt (p : ℕ) (hp : p ∈ n.primeFactors) :
      v (W p (n.factorization p+1))+1 = v (n.factorization p+2) := by
    have h:=prime_power_valuation p (n.factorization p) (factor_odd (fixed_odd hn hf) hp)
    have :=ev p hp
    simpa only [vodd (show (n.factorization p+1)%2=1 by omega),zero_add] using h
  have low : K ≤ v (n.divisors.card+1) := by
    rw [fixed_sum hn hf];apply sum_le_sum
    intro p hp
    unfold flag;split
    · have hh : 2 ≤ v (n.factorization p+2) :=
        (padicValNat_dvd_iff_le (p:=2) (a:=n.factorization p+2) (n:=2) (by omega)).mp (Nat.dvd_of_mod_eq_zero (by norm_num;omega))
      have :=wt p hp;omega
    · omega
  have odd : K%2=1 := by
    by_contra bad
    rw [if_pos (show K%2=0 by omega)] at t
    have one:=vone (show (n.divisors.card+1)%4=2 by omega)
    have zero : K=0 := by omega
    have vv : v (n.divisors.card+1)=0 := by
      rw [fixed_sum hn hf];apply sum_eq_zero
      intro p hp
      have h:=single_le_sum (f:=fun p => flag (n.factorization p)) (fun _ _ => Nat.zero_le _) hp
      change flag (n.factorization p) ≤ K at h
      have he:=ev p hp
      have noq : n.factorization p%4≠2 := by intro eq;simp [flag,eq,zero] at h
      have :=vone (show (n.factorization p+2)%4=2 by omega)
      have :=wt p hp;omega
    omega
  refine ⟨odd,?_⟩
  intro one
  by_contra! no
  rw [if_neg (by omega)] at t
  have high : 2 ≤ v (n.divisors.card+1) :=
    (padicValNat_dvd_iff_le (p:=2) (a:=n.divisors.card+1) (n:=2) (by omega)).mp (Nat.dvd_of_mod_eq_zero (by norm_num;omega))
  have exactK : v (n.divisors.card+1)=K := by
    rw [fixed_sum hn hf];apply sum_congr rfl
    intro p hp
    have hd:=ev p hp
    have hh:=no p hp
    have hw:=wt p hp
    unfold flag;split
    · have :=val_two (show (n.factorization p+2)%8=4 by omega);omega
    · have :=vone (show (n.factorization p+2)%4=2 by omega);omega
  omega

open Finset OeisA245211

/-- For fixed points with an odd prime exponent, only exponents 0 and 1 modulo 4 survive. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n%2=1 →
    (∃ p ∈ n.primeFactors, n.factorization p%2=1) →
    (∀ p ∈ n.primeFactors, n.factorization p%4 ≤ 1) →
    (Squarefree n ∨ ∃ p ∈ n.primeFactors, 4 ≤ n.factorization p) →
    a n = n → n = 21

/-- For squares, only nonuniform exponent lists containing a fourth power and an odd
number of exponents congruent to 2 modulo 4 can survive. A single such exponent must
be 6 modulo 8. The full valuation equation also holds. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n%2=1 →
    (∀ p ∈ n.primeFactors, n.factorization p%2=0) →
    (¬ ∃ e : ℕ, 0 < e ∧ e%2=0 ∧ ∀ p ∈ n.primeFactors,n.factorization p=e) →
    (∃ p ∈ n.primeFactors, 4 ≤ n.factorization p) →
    (let k:=∑ p ∈ n.primeFactors, (if n.factorization p%4=2 then 1 else 0 : ℕ)
     k%2=1 ∧ (k=1 → ∃ p ∈ n.primeFactors,n.factorization p%8=6)) →
    padicValNat 2 (n.divisors.card+1)+n.primeFactors.card =
      ∑ p ∈ n.primeFactors, (padicValNat 2 (n.factorization p+1)+padicValNat 2 (n.factorization p+2)) →
    a n ≠ n

theorem main : H1 → H2 → type_of% @OeisA245211.conjecture := by
  intro h1 h2 n hn
  constructor
  · intro hf
    have hgt : 1<n := by
      by_contra! hle
      obtain rfl : n=1 := by omega
      have hzero : a 1=0 := by decide
      omega
    by_cases odd : ∃ p ∈ n.primeFactors,n.factorization p%2=1
    · obtain ⟨p,hp,ep⟩:=odd
      exact h1 n hgt (fixed_odd hn hf) ⟨p,hp,ep⟩
        (allowed_exponents hn hf (even_tau_of_odd_exp hn hp ep))
        (fourth_power_or_squarefree hn hf) hf
    · push Not at odd
      have ev : ∀ p ∈ n.primeFactors,n.factorization p%2=0 := by
        intro p hp;have :=odd p hp;omega
      have nunif : ¬ ∃ e : ℕ, 0 < e ∧ e%2=0 ∧ ∀ p ∈ n.primeFactors,n.factorization p=e := by
        rintro ⟨e,he,ee,hh⟩;exact no_uniform_even hn he ee hh hf
      have fourth : ∃ p ∈ n.primeFactors,4 ≤ n.factorization p := by
        by_contra! small
        apply nunif
        refine ⟨2,by decide,by decide,?_⟩
        intro p hp
        have pos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have :=ev p hp;have :=small p hp;omega
      exact (h2 n hgt (fixed_odd hn hf) ev nunif fourth (exceptional_profile hn hf ev)
          (exponent_balance hn hf) hf).elim
  · rintro rfl;decide

end OMA.R_OeisA245211_conjecture_R4
