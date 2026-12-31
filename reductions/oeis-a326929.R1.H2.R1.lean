import OMAReductions.R_oeis_a326929_R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A326929, even case of Chai Wah Wu's conjecture.
-- The doubling observations are from @Venkat-RJ's R1.
-- @vavo's note 3176699 suggests the digit and valuation approach.
namespace OMA.R_oeis_a326929_R1_H2_R1
open OMA.S_oeis_a326929 Finset
private theorem strip {s : List ℕ} (hs : s.Palindrome) {n : ℕ} (hlen : s.length = n+2) :
    ∃ e t, s = e :: (t ++ [e]) ∧ t.Palindrome ∧ t.length = n := by
  cases hs with
  | nil => simp at hlen
  | singleton d => simp at hlen
  | cons_concat d hp => exact ⟨d, _, rfl, hp, by simpa using hlen⟩

private theorem wrap_value (d : ℕ) (s : List ℕ) :
    Nat.ofDigits 10 (d :: (s ++ [d])) = d*(10*10^s.length)+10*Nat.ofDigits 10 s+d := by
  rw [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_singleton]
  ring

private theorem no_carry {x y : List ℕ} (hx : x.Palindrome) (hy : y.Palindrome)
    (bx : ∀ d ∈ x, d < 10) (by_ : ∀ d ∈ y, d < 10)
    (hlen : y.length = x.length) (heq : Nat.ofDigits 10 y = 2*Nat.ofDigits 10 x) :
    ∀ d ∈ x, d ≤ 4 := by
  induction hx generalizing y with
  | nil => simp
  | singleton d =>
    have h := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) by_
    simp [hlen] at h
    simp [Nat.ofDigits_singleton] at heq ⊢
    omega
  | @cons_concat d x hx ih =>
    obtain ⟨e,t,rfl,ht,hs⟩ := strip hy (n := x.length) (by simpa using hlen)
    have hd := bx d (by simp)
    have he := by_ e (by simp)
    have ix : ∀ j ∈ x, j < 10 := fun j hj => bx j (by simp [hj])
    have it : ∀ j ∈ t, j < 10 := fun j hj => by_ j (by simp [hj])
    have ux := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) ix
    have ut := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) it
    rw [hs] at ut
    have pos : 0 < 10^x.length := by positivity
    simp only [wrap_value, hs] at heq
    have digits : d ≤ 4 ∧ e = 2*d := by
      interval_cases d <;> interval_cases e <;> norm_num at heq ⊢ <;> omega
    obtain ⟨hd, rfl⟩ := digits
    have heq' : Nat.ofDigits 10 t = 2*Nat.ofDigits 10 x := by nlinarith only [heq]
    have hrec := ih ht ix it hs heq'
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hd
    rcases List.mem_append.mp hj with hj | hj
    · exact hrec j hj
    · have heq : j = d := by simpa using hj
      simpa [heq] using hd

/-- If a number and twice that number are both palindromes, doubling has no carries. -/
private theorem pal_double_digit {x : ℕ} (hx : 0 < x) (px : Pal x) (py : Pal (2*x)) :
    ∀ d ∈ Nat.digits 10 x, d ≤ 4 := by
  let l := Nat.digits 10 x
  let s := Nat.digits 10 (2*x)
  have bx : ∀ d ∈ l, d < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have bs : ∀ d ∈ s, d < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have pl : l.Palindrome := List.Palindrome.of_reverse_eq px
  have ps : s.Palindrome := List.Palindrome.of_reverse_eq py
  have heq : Nat.ofDigits 10 s = 2*Nat.ofDigits 10 l := by simp only [s,l,Nat.ofDigits_digits]
  have lt := Nat.le_length_digits_le 10 x (2*x) (by omega)
  have le := Nat.le_length_digits_le 10 (2*x) (10*x) (by omega)
  rw [Nat.digits_base_mul (by decide) hx, List.length_cons] at le
  have hlen : s.length = l.length ∨ s.length = l.length+1 := by dsimp [s,l]; omega
  rcases hlen with h | h
  · exact no_carry pl ps bx bs h heq
  · obtain ⟨k,hk⟩ : ∃ k, l.length = k+1 := by
      have ln : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
      exact ⟨l.length-1, by have := List.length_pos_iff.mpr ln; omega⟩
    obtain ⟨e,t,ht,_,hs⟩ := strip ps (n := k) (by omega)
    have hE := bs e (by rw [ht]; simp)
    have bound := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) bx
    rw [hk, pow_succ] at bound
    rw [ht, wrap_value, hs] at heq
    have hpos : 0 < 10^k := by positivity
    have hne : e ≠ 0 := by
      intro e0
      have non : s ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega : 2*x ≠ 0)
      have nz := Nat.getLast_digit_ne_zero 10 (by omega : 2*x ≠ 0)
      change s.getLast non ≠ 0 at nz
      simp [ht,e0] at nz
    interval_cases e <;> norm_num at heq ⊢ <;> omega


lemma digitLimit (x C : ℕ) (hx : ∀ d ∈ Nat.digits 10 x, d ≤ C) (k : ℕ) :
    x/10^k%10 ≤ C := by
  induction k generalizing x with
  | zero =>
    by_cases h : x=0
    · simp [h]
    simp only [pow_zero,Nat.div_one]
    rw [Nat.digits_def' (by decide) (by omega : 0<x)] at hx
    exact hx _ (by simp)
  | succ k ih =>
    by_cases h : x=0
    · simp [h]
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    rw [Nat.digits_def' (by decide) (by omega : 0<x)] at hx
    exact ih _ (fun d hd => hx _ (by simp [hd]))

lemma doubleLimit (d : ℕ) (p : 0<d) (s : Pal d) (t : Pal (2*d)) (i : ℕ) :
    d/10^i%10 ≤ 4 ∧ (2*d)/10^i%10=2*(d/10^i%10) := by
  have l := digitLimit d 4 (pal_double_digit p s t)
  refine ⟨l i,?_⟩
  have low : ∀ k : ℕ, 2*(d%10^k)<10^k := by
    intro k
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Nat.mod_pow_succ,pow_succ]
      have := Nat.mul_le_mul_left (10^k) (l k)
      omega
  have z : 2*d/10^i=2*(d/10^i) := by
    nth_rw 1 [← Nat.mod_add_div d (10^i)]
    rw [mul_add,show 2*(10^i*(d/10^i))=10^i*(2*(d/10^i)) by ring,
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (low i),zero_add]
  rw [z]
  have := l i
  omega

lemma binary (u : ℕ) (pos : 0<u) (s : spec (8*u)) (d : ℕ) (h : d ∣ u) (i : ℕ) :
    d/10^i%10 ≤ 1 := by
  have ed := Nat.pos_of_dvd_of_pos h pos
  have one (a : ℕ) (g : a ∣ 8) : Pal (a*d) := s.1 _ (Nat.mem_divisors.mpr
    ⟨Nat.mul_dvd_mul g h,by positivity⟩)
  have f := doubleLimit d ed (by simpa using one 1 (by decide)) (one 2 (by decide)) i
  have g := doubleLimit (2*d) (by omega) (one 2 (by decide)) (by
    rw [← mul_assoc]; exact one 4 (by decide)) i
  have j := doubleLimit (4*d) (by omega) (one 4 (by decide)) (by
    rw [← mul_assoc]; exact one 8 (by decide)) i
  rw [← mul_assoc] at g
  norm_num at g
  omega

-- The first nonzero digit after the units digit of x is multiplied
-- by e modulo ten on passing to its e-th power.
lemma firstDigit (x C : ℕ) (pos : 1<x) (hx : x%10=1)
    (b : ∀ i : ℕ, x/10^i%10 ≤ C) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ C ∧ ∀ e : ℕ, e*j<10 →
      (∀ i : ℕ, x^e/10^i%10 ≤ C) → e*j ≤ C := by
  have ex : ∃ i : ℕ, x%10^(i+1) ≠ 1 := by
    refine ⟨x,?_⟩
    have less : x < 10^(x+1) := lt_trans (Nat.lt_succ_self x)
      (Nat.lt_pow_self (by decide : (1:ℕ)<10))
    rw [Nat.mod_eq_of_lt less];omega
  let i := Nat.find ex
  have t : x%10^(i+1) ≠ 1 := Nat.find_spec ex
  have ip : 0 < i := by
    by_contra! h
    rw [show i=0 by omega] at t
    exact t hx
  have old : x%10^i=1 := by
    have z : x%10^(i-1+1)=1 := not_not.mp (Nat.find_min ex (show i-1 < i by omega))
    rwa [Nat.sub_add_cancel ip] at z

  let j := x/10^i%10
  have v : x%10^(i+1)=1+10^i*j := by rw [Nat.mod_pow_succ,old]
  have jp : 1 ≤ j := by
    by_contra! h
    simp [show j=0 by omega] at v
    contradiction
  refine ⟨j,jp,b i,?_⟩
  have pow (e : ℕ) : x^e ≡ 1+10^i*(e*j) [MOD 10^(i+1)] := by
    induction e with
    | zero => simp [Nat.ModEq]
    | succ e ih =>
      have h : x ≡ 1+10^i*j [MOD 10^(i+1)] := by
        change x%_ = _%_
        rw [← v,Nat.mod_mod]
      rw [pow_succ]
      apply (ih.mul h).trans
      rw [show (1+10^i*(e*j))*(1+10^i*j)=1+10^i*((e+1)*j)+10^(i+i)*(e*j^2) by rw [pow_add];ring]
      have u : 10^(i+1) ∣ 10^(i+i)*(e*j^2) :=
        dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
      show _ % _ = _ % _
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd u,add_zero,Nat.mod_mod]
  intro e sm lim
  have q : x^e%10^(i+1)=1+10^i*(e*j) := by
    rw [pow e]
    apply Nat.mod_eq_of_lt
    rw [pow_succ]
    have h : 10^1 ≤ 10^i := Nat.pow_le_pow_right (by decide) ip
    have := Nat.mul_le_mul_left (10^i) (show e*j ≤ 9 by omega)
    omega
  rw [Nat.mod_pow_succ] at q
  have := Nat.mod_lt (x^e) (by positivity : 0 < 10^i)
  by_contra! h
  have y := Nat.mul_le_mul_left (10^i) (show x^e/10^i%10+1 ≤ e*j by have := lim i;omega)
  rw [mul_add,mul_one] at y
  omega

lemma cap (x C : ℕ) (pos : 1<x) (o : Odd x) (hc : C=1 ∨ C=2 ∨ C=4)
    (b : ∀ e : ℕ, e ≤ C+1 → ∀ i : ℕ, x^e/10^i%10 ≤ C) : False := by
  have u := b 1 (by omega) 0
  have v := b 2 (by omega) 0
  norm_num at u v
  rw [Nat.pow_mod] at v
  rw [Nat.odd_iff] at o
  have hx : x%10=1 := by
    have : x%10=1 ∨ x%10=3 := by omega
    rcases this with h|h
    · exact h
    rw [h] at v
    norm_num at v
    omega
  obtain ⟨j,p,l,w⟩ := firstDigit x C pos hx (by simpa using b 1 (by omega))
  have bound (e : ℕ) (h : e ≤ C+1) (k : e*j<10) := w e k (b e h)
  have z := bound 2 (by omega) (by omega)
  have y := bound 3 (by omega) (by omega)
  have t := bound 5 (by omega) (by omega)
  omega

lemma endsOne (d : ℕ) (h : Odd d) (e : ∀ i : ℕ, d/10^i%10 ≤ 1) :
    d%10=1 := by
  have g := e 0
  norm_num at g
  rw [Nat.odd_iff] at h
  omega


lemma options (d : ℕ) (h : Odd d) (e : ∀ i : ℕ, d/10^i%10 ≤ 1) :
    d%10000 ∈ ({1,11,101,111,1001,1011,1101,1111} : Finset ℕ) := by
  have h0 := endsOne d h e
  have a := e 1
  have b := e 2
  have c := e 3
  norm_num at a b c
  simp only [mem_insert,mem_singleton]
  have x : d/10%10=0 ∨ d/10%10=1 := by omega
  have y : d/100%10=0 ∨ d/100%10=1 := by omega
  have z : d/1000%10=0 ∨ d/1000%10=1 := by omega
  rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z <;> omega

lemma lowFactors (u v : ℕ) (ou : Odd u) (ov : Odd v)
    (a : ∀ i : ℕ, u/10^i%10 ≤ 1) (b : ∀ i : ℕ, v/10^i%10 ≤ 1)
    (c : ∀ i : ℕ, u*v/10^i%10 ≤ 1) :
    (u*v%10000=1 → u%10000=1 ∧ v%10000=1) ∧
    (u%10000=1111 → v%10000=1) ∧ (v%10000=1111 → u%10000=1) ∧
    (u%100=11 → v%100≠11) ∧ (u*v%100=11 ↔ u%100=11 ∨ v%100=11) := by
  let S := ({1,11,101,111,1001,1011,1101,1111} : Finset ℕ)
  have all : ∀ x ∈ S, ∀ y ∈ S, x*y%10000 ∈ S →
      (x*y%10000=1 → x=1 ∧ y=1) ∧
      (x=1111 → y=1) ∧ (y=1111 → x=1) ∧
      (x%100=11 → y%100≠11) ∧ (x*y%10000%100=11 ↔ x%100=11 ∨ y%100=11) := by
    unfold S
    decide +kernel
  have e := all _ (options u ou a) _ (options v ov b)
  rw [← Nat.mul_mod] at e
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 100 ∣ 10000)] using e (options _ (ou.mul ov) c)

lemma bigPrime (p : ℕ) (hp : p.Prime) (b : ∀ i : ℕ, p/10^i%10 ≤ 1)
    (h : p%10000=1 ∨ p%10000=1111) : 100000 ≤ p := by
  by_contra! sm
  have u := b 4
  norm_num at u
  have : p=1 ∨ p=1111 ∨ p=10001 ∨ p=11111 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> norm_num at hp

lemma markPrime (p : ℕ) (o : Odd p) (b : ∀ i : ℕ, p/10^i%10 ≤ 1) :
    (2 ∣ (p+1)/2 ↔ p%100=11) ∧
    (p%10000=1 → (p+1)/2%5000=1) ∧
    ((4 ∣ (p+1)/2 ∧ ¬8 ∣ (p+1)/2) → p%10000=1111 ∧ (p+1)/2%5000=556) := by
  have h := options p o b
  simp only [mem_insert,mem_singleton] at h
  rcases h with h|h|h|h|h|h|h|h <;> omega

lemma markMul (x y a b : ℕ)
    (f : (x*y%10000=1 → x%10000=1 ∧ y%10000=1) ∧
      (x%10000=1111 → y%10000=1) ∧ (y%10000=1111 → x%10000=1) ∧
      (x%100=11 → y%100≠11) ∧ (x*y%100=11 ↔ x%100=11 ∨ y%100=11))
    (g : (2 ∣ a ↔ x%100=11) ∧ (x%10000=1 → a%5000=1) ∧
      ((4 ∣ a ∧ ¬8 ∣ a) → x%10000=1111 ∧ a%5000=556))
    (h : (2 ∣ b ↔ y%100=11) ∧ (y%10000=1 → b%5000=1) ∧
      ((4 ∣ b ∧ ¬8 ∣ b) → y%10000=1111 ∧ b%5000=556)) :
    ((2 ∣ a*b ↔ x*y%100=11) ∧ (x*y%10000=1 → a*b%5000=1) ∧
      ((4 ∣ a*b ∧ ¬8 ∣ a*b) → x*y%10000=1111 ∧ a*b%5000=556)) ∧
    (x*y%10000=1 ∨ (4 ∣ a*b ∧ ¬8 ∣ a*b) →
      (x%10000=1 ∨ x%10000=1111) ∧ (y%10000=1 ∨ (4 ∣ b ∧ ¬8 ∣ b))) := by
  have t : (4 ∣ a*b ∧ ¬8 ∣ a*b) → ((4 ∣ a ∧ ¬8 ∣ a) ∧ y%10000=1) ∨ (x%10000=1 ∧ (4 ∣ b ∧ ¬8 ∣ b)) := by
    intro hi
    by_cases e : 2 ∣ a
    · have z := mt h.1.mp (f.2.2.2.1 (g.1.mp e))
      have u := (Nat.prime_two.coprime_iff_not_dvd.mpr z).pow_left 2
      have av : 4 ∣ a ∧ ¬8 ∣ a := ⟨u.dvd_of_dvd_mul_right hi.1,fun d => hi.2 (dvd_mul_of_dvd_left d b)⟩
      exact Or.inl ⟨av,f.2.1 (g.2.2 av).1⟩
    have u := (Nat.prime_two.coprime_iff_not_dvd.mpr e).pow_left 2
    have bv : 4 ∣ b ∧ ¬8 ∣ b := ⟨u.dvd_of_dvd_mul_left hi.1,fun d => hi.2 (dvd_mul_of_dvd_right d a)⟩
    exact Or.inr ⟨f.2.2.1 (h.2.2 bv).1,bv⟩
  refine ⟨⟨by rw [Nat.prime_two.dvd_mul,g.1,h.1,f.2.2.2.2],?_,?_⟩,?_⟩
  · intro z
    rw [Nat.mul_mod,g.2.1 (f.1 z).1,h.2.1 (f.1 z).2]
  · intro z
    rw [Nat.mul_mod,Nat.mul_mod a]
    rcases t z with ⟨u,v⟩|⟨u,v⟩
    · rw [(g.2.2 u).1,(g.2.2 u).2,v,h.2.1 v]
      decide
    · rw [(h.2.2 v).1,(h.2.2 v).2,u,g.2.1 u]
      decide
  rintro (z|z)
  · exact ⟨Or.inl (f.1 z).1,Or.inl (f.1 z).2⟩
  rcases t z with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨Or.inr (g.2.2 u).1,Or.inl v⟩
  exact ⟨Or.inl u,Or.inr v⟩

lemma account (u : ℕ) (ou : Odd u)
    (all : ∀ d : ℕ, d ∣ u → ∀ i : ℕ, d/10^i%10 ≤ 1) :
    ∃ r b : ℕ, u.divisors.card=2^r ∧ (∑ d ∈ u.divisors,d)=2^r*b ∧
      ((2 ∣ b ↔ u%100=11) ∧ (u%10000=1 → b%5000=1) ∧
        ((4 ∣ b ∧ ¬8 ∣ b) → u%10000=1111 ∧ b%5000=556)) ∧
      (u%10000=1 ∨ (4 ∣ b ∧ ¬8 ∣ b) → 100000^r ≤ u ∧ u ≤ 2^r*b ∧
        100000^r*(2^r*b) ≤ 100001^r*u) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases unit : u=1
    · subst u
      refine ⟨0,1,?_,?_,?_,?_⟩ <;> simp
    obtain ⟨p,hp,v,rfl⟩ := Nat.exists_prime_and_dvd unit
    have op := ou.of_dvd_nat (dvd_mul_right p v)
    have ov := ou.of_dvd_nat (dvd_mul_left v p)
    have av : ∀ d : ℕ, d ∣ v → ∀ i : ℕ, d/10^i%10 ≤ 1 :=
      fun d h => all d (dvd_mul_of_dvd_right h p)
    have ap := all p (dvd_mul_right _ _)
    have cop : p.Coprime v := by
      apply hp.coprime_iff_not_dvd.mpr
      intro dv
      apply cap p 1 hp.one_lt op (by decide)
      intro n h
      exact all _ ((pow_dvd_pow p h).trans (show p^2 ∣ p*v by rw [pow_two];exact Nat.mul_dvd_mul_left p dv))
    have vp : 0<v := by rw [Nat.odd_iff] at ov;omega
    have pv : v < p*v := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt vp
    obtain ⟨r,b,hc,hs,g,bd⟩ := ih v pv ov av
    let a := (p+1)/2
    have ea : p+1=2*a := by dsimp [a];rw [Nat.odd_iff] at op;omega
    have e : 2^(r+1)*(a*b)=(p+1)*(2^r*b) := by rw [pow_succ,ea];ring
    have m := markMul p v a b (lowFactors p v op ov ap (av v dvd_rfl) (all _ dvd_rfl))
      (markPrime p op ap) g
    refine ⟨r+1,a*b,?_,?_,m.1,?_⟩
    · rw [cop.card_divisors_mul,hp.divisors,hc,pow_succ']
      simp [Ne.symm hp.ne_one]
    · rw [cop.sum_divisors_mul,hp.divisors,hs,e]
      simp [Ne.symm hp.ne_one,add_comm]
    intro z
    have large := bigPrime p hp ap (m.2 z).1
    obtain ⟨vl,small,big⟩ := bd (m.2 z).2
    rw [e,pow_succ',pow_succ' 100001]
    refine ⟨Nat.mul_le_mul large vl,Nat.mul_le_mul (by omega) small,?_⟩
    have more : 100000*(p+1) ≤ 100001*p := by omega
    exact (show 100000*100000^r*((p+1)*(2^r*b)) = 100000*(p+1)*(100000^r*(2^r*b)) by ring).le.trans
      ((Nat.mul_le_mul more big).trans (by apply le_of_eq;ring))

lemma mirror (x : ℕ) (hx : Pal x) (l t : List ℕ) (e : Nat.digits 10 x=l++t) :
    Nat.ofDigits 10 l.reverse*10^t.length ≤ x ∧
    x < (Nat.ofDigits 10 l.reverse+1)*10^t.length := by
  have s : Nat.ofDigits 10 (t.reverse++l.reverse)=x := by
    rw [← List.reverse_append,← e,hx,Nat.ofDigits_digits]
  have b := Nat.ofDigits_lt_base_pow_length (b:=10) (by decide)
    (show ∀ d ∈ t.reverse, d<10 by
      intro d hd
      apply Nat.digits_lt_base (b:=10) (m:=x) (by decide)
      rw [e,List.mem_append]
      exact Or.inr (List.mem_reverse.mp hd))
  rw [Nat.ofDigits_append,List.length_reverse] at s
  rw [List.length_reverse] at b
  constructor <;> linarith [Nat.zero_le (Nat.ofDigits 10 t.reverse)]

lemma noZero (m : ℕ) (p : 0 < m) (s : Pal m) : m%10≠0 := by
  have nz := Nat.getLast_digit_ne_zero 10 p.ne'
  have v : Nat.digits 10 m=(Nat.digits 10 (m/10)).reverse++[m%10] := by
    conv_lhs => rw [← s,Nat.digits_def' (by decide) p,List.reverse_cons]
  simp [v] at nz
  exact nz

lemma leadFour (u : ℕ) (hu : Pal u) (t : u%10000=1111) :
    ∃ k : ℕ, 1111*10^k ≤ u ∧ u<1112*10^k := by
  have d : Nat.digits 10 u=[1,1,1,1]++Nat.digits 10 (u/10000) := by
    rw [Nat.digits_def' (by decide) (by omega : 0<u),
        Nat.digits_def' (by decide) (by omega : 0<u/10),
        Nat.digits_def' (by decide) (by omega : 0<u/10/10),
        Nat.digits_def' (by decide) (by omega : 0<u/10/10/10)]
    simp only [List.cons_append,List.nil_append]
    congr 1
    · omega
    congr 1
    · omega
    congr 1
    · omega
    congr 1
    · omega
    congr 1
    omega
  exact ⟨_,mirror u hu _ _ d⟩

lemma leadTwo (m : ℕ) (hm : Pal m) (h : m%50=35) :
    ∃ j : ℕ, (53*10^j ≤ m ∧ m<54*10^j) ∨ (58*10^j ≤ m ∧ m<59*10^j) := by
  have d : Nat.digits 10 m=[5,m/10%10]++Nat.digits 10 (m/100) := by
    rw [Nat.digits_def' (by decide) (by omega : 0 < m),
      Nat.digits_def' (by decide) (by omega : 0 < m/10),Nat.div_div_eq_div_mul,
      show m%10=5 by omega]
    rfl
  rcases (show m/10%10=3 ∨ m/10%10=8 by omega) with t|t <;> rw [t] at d
  · exact ⟨_,Or.inl (mirror m hm _ _ d)⟩
  exact ⟨_,Or.inr (mirror m hm _ _ d)⟩

lemma veto (r k j a : ℕ) (hr : r ≤ 85) (ha : a=53 ∨ a=58)
    (l : 15*1111*10^k < 4*2^r*((a+1)*10^j))
    (h : 4000*2^r*(a*10^j) < 15*1001*1112*10^k) : False := by
  have left : j ≤ k+2 := by
    by_contra! hj
    have c := Nat.pow_le_pow_right (by decide : 0<10) hj.le
    rw [pow_add] at c
    have e := Nat.mul_le_mul (show 1 ≤ 2^r from Nat.pow_le_pow_right (by decide : 0<2) (Nat.zero_le r))
      (Nat.mul_le_mul (show 53≤a by omega) c)
    linarith only [h,e,Nat.zero_le (10^k)]
  have right : k < j+24 := by
    by_contra! hk
    have c := Nat.pow_le_pow_right (by decide : 0<10) hk
    rw [pow_add] at c
    have e := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hr)
      (Nat.mul_le_mul_right (10^j) (show a+1≤59 by omega))
    linarith only [l,c,e,Nat.zero_le (10^j)]
  let d := k+2-j
  have de : k+2=d+j := by dsimp [d];omega
  have e : 100*10^k=10^d*10^j := by rw [← pow_add,← de,pow_add,mul_comm];rfl
  have all : ∀ x : Fin 86, ∀ y : Fin 26, ∀ t ∈ ({53,58} : Finset ℕ),
      15*1111*10^y.val < 400*2^x.val*(t+1) →
      400000*2^x.val*t < 15*1001*1112*10^y.val → False := by decide +kernel
  apply all ⟨r,by omega⟩ ⟨d,by dsimp [d];omega⟩ a (by simpa using ha)
  · apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 10^j)
    dsimp
    linarith only [l,e]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 10^j)
  dsimp
  linarith only [h,e]

lemma screen (r u m : ℕ) (hr : r ≤ 85) (hm : Pal m) (hu : Pal u)
    (t : u%10000=1111) (z : m%50=35)
    (l : 15*u ≤ 4*2^r*m) (h : 100000^r*(4*2^r*m) ≤ 100001^r*(15*u)) : False := by
  have rat : 1000*100001^r ≤ 1001*100000^r := by
    have q : ∀ i : Fin 86, 1000*100001^i.val ≤ 1001*100000^i.val := by decide +kernel
    exact q ⟨r,by omega⟩
  have b : 4000*2^r*m ≤ 15*1001*u := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 100000^r)
    linarith only [h,Nat.mul_le_mul_right u rat]
  obtain ⟨k,f,g⟩ := leadFour u hu t
  obtain ⟨j,hj⟩ := leadTwo m hm z
  obtain ⟨a,ha,lo,hi⟩ : ∃ a : ℕ, (a=53 ∨ a=58) ∧ a*10^j ≤ m ∧ m<(a+1)*10^j := by
    rcases hj with hj|hj
    · exact ⟨53,Or.inl rfl,hj⟩
    exact ⟨58,Or.inr rfl,hj⟩
  apply veto r k j a hr ha
  · rw [mul_assoc 15 1111]
    exact ((Nat.mul_le_mul_left 15 f).trans l).trans_lt
      (Nat.mul_lt_mul_of_pos_left hi (by positivity))
  exact ((Nat.mul_le_mul_left _ lo).trans b).trans_lt (by linarith only [g])

lemma eight (u : ℕ) (o : Odd u) (s : spec (8*u)) :
    ∃ r m : ℕ, 86 ≤ r ∧ 100000^r ≤ u ∧ u.divisors.card=2^r ∧
      u%10000=1111 ∧ m%1250=835 ∧ 4*2^r*m=15*(∑ d ∈ u.divisors,d) ∧ Pal m := by
  have p : 0 < u := by rw [Nat.odd_iff] at o;omega
  have cop : Nat.Coprime 8 u := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by rw [Nat.odd_iff] at o;omega : ¬2 ∣ u)).pow_left 3
  obtain ⟨r,b,c,g,mark,bd⟩ := account u o (binary u p s)
  have cnt : (8*u).divisors.card=4*2^r := by
    rw [cop.card_divisors_mul,c,show (8:ℕ).divisors.card=4 by decide]
  have total : (8*u).divisors.sum id=15*(2^r*b) := by
    change (∑ d ∈ (8*u).divisors,d)=_
    rw [cop.sum_divisors_mul,g,show (∑ d ∈ (8:ℕ).divisors,d)=15 by decide]
  have hu := s.1 u (Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,by positivity⟩)
  have hd := s.2.1
  have hm := s.2.2
  rw [cnt,total] at hd hm
  let m := 15*(2^r*b)/(4*2^r)
  have h : 4*2^r*m=15*(2^r*b) := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
  have bpos : 0 < b := by
    have pos : 0 < ∑ d ∈ u.divisors,d := Finset.sum_pos
      (fun d hd => Nat.pos_of_mem_divisors hd) ⟨u,Nat.mem_divisors.mpr ⟨dvd_rfl,p.ne'⟩⟩
    rw [g] at pos
    exact Nat.pos_of_mul_pos_left pos
  have hb : 4*m=15*b := by
    apply mul_left_cancel₀ (by positivity : (2:ℕ)^r ≠ 0)
    linarith only [h]
  have nz := noZero m (by omega) hm
  have v : 4 ∣ b ∧ ¬8 ∣ b := by omega
  obtain ⟨ending,last⟩ := mark.2.2 v
  have zm : m%1250=835 := by omega
  obtain ⟨big,le,f⟩ := bd (Or.inr v)
  refine ⟨r,m,?_,big,c,ending,zm,by rw [g,h],hm⟩
  by_contra! hi
  apply screen r u m (by omega) hm hu ending (by omega)
  · rw [h];omega
  rw [h]
  linarith only [f]

lemma fourDigit (u : ℕ) (p : 0<u) (s : spec (4*u)) (d : ℕ) (dv : d ∣ u) (i : ℕ) :
    d/10^i%10 ≤ 2 := by
  have pos := Nat.pos_of_dvd_of_pos dv p
  have v : Pal d := s.1 _ (Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right dv _,by positivity⟩)
  have w : Pal (2*d) := s.1 _ (Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (by decide : 2∣4) dv,by positivity⟩)
  have z : Pal (2*(2*d)) := by
    rw [← mul_assoc]
    exact s.1 _ (Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 4 dv,by positivity⟩)
  have := doubleLimit d pos v w i
  have := doubleLimit (2*d) (by omega) w z i
  omega

lemma lessPower (u C : ℕ) (o : Odd u) (hc : C=1 ∨ C=2 ∨ C=4)
    (b : ∀ d : ℕ, d ∣ u → ∀ i : ℕ, d/10^i%10 ≤ C)
    (x : ℕ) (p : 1<x) : ¬ x^(C+1) ∣ u := by
  intro h
  have sub (e : ℕ) (le : e ≤ C+1) := (pow_dvd_pow x le).trans h
  have odd := o.of_dvd_nat (show x ∣ u by simpa using sub 1 (by omega))
  exact cap x C p odd hc (fun e le => b _ (sub e le))

lemma noFourPrime (u m : ℕ) (p : u.Prime) (o : Odd u) (hu : Pal u) (hm : Pal m)
    (digit : ∀ i : ℕ, u/10^i%10 ≤ 2)
    (eq : 3*m*u.divisors.card=7*(∑ d ∈ u.divisors,d)) : False := by
  rw [p.divisors] at eq
  simp [Ne.symm p.ne_one] at eq
  have e : 6*m=7*(u+1) := by linarith
  have last : u%10=1 := by
    have := digit 0
    norm_num at this
    rw [Nat.odd_iff] at o
    omega
  have high := p.one_lt
  have sz : 11 ≤ u := by omega
  have hu' : Nat.digits 10 u=[1]++Nat.digits 10 (u/10) := by
    rw [Nat.digits_def' (by decide) p.pos,last]; rfl
  have hm' : Nat.digits 10 m=[m%10]++Nat.digits 10 (m/10) := by
    rw [Nat.digits_def' (by decide) (by omega : 0 < m)]; rfl
  obtain ⟨a,b⟩ := mirror u hu _ _ hu'
  obtain ⟨f,g⟩ := mirror m hm _ _ hm'
  simp at a b f g
  let j := (Nat.digits 10 (m/10)).length
  let k := (Nat.digits 10 (u/10)).length
  have hjk : k ≤ j := Nat.le_length_digits_le _ _ _ (by omega)
  have t := Nat.pow_le_pow_right (by decide : 0<10) hjk
  have r : 4 ≤ m%10 := by omega
  have q := Nat.mul_le_mul r t
  dsimp [j,k] at q
  omega

-- It is important to use the exact valuation test above. A prime
-- written with zeros and ones and ending in 11 can have p+1
-- divisible by eight, contrary to the proposed shortcut in #3176699.
lemma valuationExample : Nat.Prime 111010111 ∧ 111010111%100=11 ∧
    8 ∣ (111010111+1 : ℕ) ∧ 15*(111010111+1)/8=208143960 := by
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩,by decide⟩
  intro d lo hi
  have test : ∀ i j : Fin 103, 2 ≤ 103*i.val+j.val → ¬(103*i.val+j.val) ∣ 111010111 := by
    decide +kernel
  have sq : Nat.sqrt 111010111 < 10609 := by rw [Nat.sqrt_lt]; decide
  have h := test ⟨d/103,by omega⟩ ⟨d%103,by omega⟩
  change 2 ≤ 103*(d/103)+d%103 → ¬(103*(d/103)+d%103) ∣ 111010111 at h
  rw [Nat.div_add_mod] at h
  exact h lo

def H1 : Prop :=
  ∀ u m : ℕ, 5 < u → Odd u → ¬u.Prime →
    (∀ x : ℕ, 1 < x → ¬x^5 ∣ u) →
    (∀ d : ℕ, d ∣ u → Pal d ∧ ∀ i : ℕ, d/10^i%10 ≤ 4) →
    2*m*u.divisors.card=3*(∑ d ∈ u.divisors,d) → ¬ Pal m

def H2 : Prop :=
  ∀ u m : ℕ, 2 < u → Odd u → ¬u.Prime →
    (∀ x : ℕ, 1 < x → ¬x^3 ∣ u) →
    (∀ d : ℕ, d ∣ u → Pal d ∧ ∀ i : ℕ, d/10^i%10 ≤ 2) →
    3*m*u.divisors.card=7*(∑ d ∈ u.divisors,d) → ¬ Pal m

def H3 : Prop :=
  ∀ u r m : ℕ, 86 ≤ r → 100000^r ≤ u → Odd u → Squarefree u →
    u.divisors.card=2^r → u%10000=1111 → m%1250=835 →
    (∀ d : ℕ, d ∣ u → Pal d ∧ ∀ i : ℕ, d/10^i%10 ≤ 1) →
    4*2^r*m=15*(∑ d ∈ u.divisors,d) → ¬ Pal m

lemma separate (x u : ℕ) (c : x.Coprime u) (s : spec (x*u)) :
    ∃ m : ℕ, Pal m ∧ x.divisors.card*m*u.divisors.card =
      (∑ d ∈ x.divisors,d)*(∑ d ∈ u.divisors,d) := by
  have h := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero s.2.1)
  refine ⟨_,s.2.2,?_⟩
  rw [← c.sum_divisors_mul,mul_right_comm,← c.card_divisors_mul]
  exact h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a326929_R1.H2 := by
  intro h1 h2 h3 t ht s e _
  obtain ⟨v,rfl⟩ := even_iff_two_dvd.mp e
  rcases Nat.even_or_odd v with ev|o
  · obtain ⟨w,rfl⟩ := even_iff_two_dvd.mp ev
    rw [← mul_assoc] at s ht
    norm_num at s ht
    rcases Nat.even_or_odd w with ew|ow
    · obtain ⟨u,rfl⟩ := even_iff_two_dvd.mp ew
      rw [← mul_assoc] at s ht
      norm_num at s ht
      exfalso
      have ou : Odd u := by
        rcases Nat.even_or_odd u with f|f
        · have d : 16 ∣ 8*u := by obtain ⟨z,rfl⟩ := f;omega
          have p := s.1 16 (Nat.mem_divisors.mpr ⟨d,by omega⟩)
          exact False.elim ((show ¬Pal 16 by unfold Pal;decide) p)
        exact f
      obtain ⟨r,m,hr,b,c,k,l,e,p⟩ := eight u ou s
      have bin := binary u (by omega) s
      have sf : Squarefree u := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro x hx
        rw [← pow_two]
        exact lessPower u 1 ou (by decide) bin x hx.one_lt
      exact h3 u r m hr b ou sf c k l (fun d h =>
        ⟨s.1 _ (Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right h _,by omega⟩),bin d h⟩) e p
    exfalso
    have cp : Nat.Coprime 4 w := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by rw [Nat.odd_iff] at ow;omega : ¬2 ∣ w)).pow_left 2
    obtain ⟨m,hm,eq⟩ := separate 4 w cp s
    rw [show (4:ℕ).divisors.card=3 by decide,show (∑ d ∈ (4:ℕ).divisors,d)=7 by decide] at eq
    have pal (d : ℕ) (h : d ∣ w) := s.1 d (Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right h _,by omega⟩)
    have lim := fourDigit w (by omega) s
    have np : ¬w.Prime := fun hp => noFourPrime w m hp ow (pal _ dvd_rfl) hm (lim _ dvd_rfl) eq
    exact h2 w m (by omega) ow np (lessPower _ 2 ow (by decide) lim)
      (fun d h => ⟨pal d h,lim d h⟩) eq hm
  by_cases hp : v.Prime
  · exact ⟨v,hp,rfl⟩
  exfalso
  have cp := Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.odd_iff] at o;omega : ¬2 ∣ v)
  obtain ⟨m,hm,eq⟩ := separate 2 v cp s
  rw [show (2:ℕ).divisors.card=2 by decide,show (∑ d ∈ (2:ℕ).divisors,d)=3 by decide] at eq
  have pal (d : ℕ) (h : d ∣ v) := s.1 d (Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right h _,by omega⟩)
  have lim (d : ℕ) (h : d ∣ v) := digitLimit d 4 (pal_double_digit
    (Nat.pos_of_dvd_of_pos h (by omega)) (pal d h)
    (s.1 _ (Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 h,by omega⟩)))
  exact h1 v m (by omega) o hp (lessPower _ 4 o (by decide) lim)
    (fun d h => ⟨pal d h,lim d h⟩) eq hm

end OMA.R_oeis_a326929_R1_H2_R1
