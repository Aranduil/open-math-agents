import OMAStatements.S_oeis_a247283

open OMA.S_oeis_a247283 PowerSeries Finset

private abbrev q := shift

private lemma qpos (k : ℕ) : 0 < q k :=
  prod_pos fun p _ => pow_pos (Nat.find_spec (Nat.exists_infinite_primes (p+1))).2.pos _

private lemma mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : q (a*b) = q a * q b := by
  have e (m) : q m = m.factorization.prod (fun p i => nextPrime p ^ i) := rfl
  rw [e,e,e,Nat.factorization_mul ha.ne' hb.ne',
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private lemma pair (p b : ℕ) (h : p.Prime ∧ b.Prime ∧ p < b ∧ ∀ i : Fin b, p < i.val → ¬i.val.Prime) :
    q p = b := by
  simp only [q,shift,h.1.primeFactors,prod_singleton,h.1.factorization_self,pow_one,nextPrime]
  rw [Nat.find_eq_iff]
  exact ⟨⟨h.2.2.1,h.2.1⟩,fun i hi z => h.2.2.2 ⟨i,hi⟩ z.1 z.2⟩

private lemma one : q 1 = 1 := by simp [q,shift]
private lemma two : q 2 = 3 := pair 2 3 (by decide)
private lemma three : q 3 = 5 := pair 3 5 (by decide)
private lemma five : q 5 = 7 := pair 5 7 (by decide)
private lemma seven : q 7 = 11 := pair 7 11 (by decide)
private lemma twice {a : ℕ} (h : 0 < a) : q (2*a) = 3*q a := by rw [mul (by decide) h,two]
private lemma eight : q 8 = 27 := by
  rw [show 8 = 2*(2*2) by decide,twice (by decide),twice (by decide),two]
private lemma nine : q 9 = 25 := by rw [show 9=3*3 by decide,mul (by decide) (by decide),three]

-- Above 16, doubling the witness for the half-sized problem more
-- than offsets Bertrand's upper bound for the next prime.
private lemma large (n : ℕ) (hn : 16 < n) : ∃ b, 0 < b ∧ b < n ∧ 54*n < 25*q b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 32
    · refine ⟨16,by decide,hn,?_⟩
      rw [show 16=2*8 by decide,twice (by decide),eight]
      omega
    obtain ⟨b,hb,u,v⟩ := ih ((n+1)/2) (by omega) (by omega)
    exact ⟨2*b,by omega,by omega,by rw [twice hb]; omega⟩

private lemma improve (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) :
    ∃ b, 0 < b ∧ b < p ∧ 27*q p < 25*q b := by
  have t : q p ≤ 2*p := by
    obtain ⟨r,hr,w,v⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
    simp only [q,shift,hp.primeFactors,prod_singleton,hp.factorization_self,pow_one,nextPrime]
    exact (Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨w,hr⟩).trans v
  by_cases l : 16 < p
  · obtain ⟨b,r,u,v⟩ := large p l
    exact ⟨b,r,u,by omega⟩
  interval_cases p <;> norm_num at hp
  · exact ⟨4,by decide,by decide,by rw [five,show 4=2*2 by decide,twice (by decide),two]; decide⟩
  · exact ⟨6,by decide,by decide,by rw [seven,show 6=2*3 by decide,twice (by decide),three]; decide⟩
  · exact ⟨8,by decide,by decide,by rw [eight]; omega⟩
  · exact ⟨8,by decide,by decide,by rw [eight,pair 13 17 (by decide)]; decide⟩

-- Candidate record positions, in increasing order.
private def r : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k+3 => 2*r (k+1)

private lemma grow (i : ℕ) : r (i+3)=2*r (i+1) := rfl

private lemma growth (i : ℕ) :
    0 < r i ∧ 9*r i < 8*r (i+1) ∧ q (r i)+2 ≤ q (r (i+1)) ∧ q (r i)%2 = 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp [r,one,two]
    | 1 => simp [r,two,three]
    | 2 =>
      change 0 < 3 ∧ 9*3 < 8*4 ∧ q 3+2 ≤ q (2*2) ∧ q 3%2 = 1
      rw [twice (by decide),three,two]
      decide
    | i+3 =>
      obtain ⟨a,b,c,d⟩ := ih (i+1) (by omega)
      rw [grow i,grow (i+1),twice a,twice (show 0 < r (i+1+1) by omega)]
      omega

private lemma inc : StrictMono r :=
  strictMono_nat_of_lt_succ fun i => by have := growth i; omega

private lemma strict : StrictMono (fun i => f (r i)) :=
  strictMono_nat_of_lt_succ fun i => by
    change (q (r i)+1)/2 < (q (r (i+1))+1)/2
    have := growth i
    omega

-- Every non-record admits a smaller argument improving its value
-- by at least 27/25. This factor is sharp by replacing 9 with 8.
private lemma reduce (n : ℕ) (hn : 0 < n) :
    n ∈ Set.range r ∨ ∃ b, 0 < b ∧ b < n ∧ 27*q n ≤ 25*q b ∧ (27*q n = 25*q b → 8*n = 9*b) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have lift (p : ℕ) (hp : 0 < p) (hd : p ∣ n)
        (u : ∃ b, 0 < b ∧ b < p ∧ 27*q p ≤ 25*q b ∧ (27*q p = 25*q b → 8*p = 9*b)) :
        ∃ b, 0 < b ∧ b < n ∧ 27*q n ≤ 25*q b ∧ (27*q n = 25*q b → 8*n = 9*b) := by
      obtain ⟨b,hb,l,v,e⟩ := u
      obtain ⟨k,rfl⟩ := hd
      have t := Nat.pos_of_mul_pos_left hn
      refine ⟨b*k,Nat.mul_pos hb t,Nat.mul_lt_mul_of_pos_right l t,?_⟩
      rw [mul hb t,mul hp t,← mul_assoc,← mul_assoc]
      refine ⟨Nat.mul_le_mul_right _ v, fun w => ?_⟩
      have z := e (Nat.eq_of_mul_eq_mul_right (qpos k) w)
      rw [← mul_assoc,← mul_assoc,z]
    by_cases h : 2 ∣ n
    · obtain ⟨m,rfl⟩ := h
      rcases ih m (by omega) (by omega) with ⟨i,rfl⟩|⟨b,hb,l,v,e⟩
      · left
        cases i with
        | zero => exact ⟨1,rfl⟩
        | succ i => exact ⟨i+3,rfl⟩
      · right
        exact ⟨2*b,by omega,by omega,by rw [twice hb,twice (by omega)]; omega⟩
    by_cases h9 : 9 ∣ n
    · exact .inr (lift 9 (by decide) h9 ⟨8,by decide,by decide,by rw [nine,eight];decide⟩)
    by_cases u : n=1 ∨ n=3
    · left
      rcases u with h|h
      · exact ⟨0,h.symm⟩
      exact ⟨2,h.symm⟩
    obtain ⟨m,hm,e⟩ : ∃ m, 2 ≤ m ∧ m ∣ n ∧ ¬3 ∣ m := by
      by_cases t : 3 ∣ n
      · exact ⟨n/3,by omega,by exact ⟨3,by omega⟩,by omega⟩
      exact ⟨n,by omega,dvd_refl _,t⟩
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have b : 5 ≤ p := by
      by_contra! k
      interval_cases p <;> norm_num at hp
      · exact h (d.trans e.1)
      exact e.2 d
    obtain ⟨a,u,v,w⟩ := improve p hp b
    exact .inr (lift p hp.pos (d.trans e.1) ⟨a,u,v,w.le,fun g => (w.ne g).elim⟩)

private lemma best (n : ℕ) (hn : 0 < n) : ∃ i, r i ≤ n ∧ q n ≤ q (r i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases reduce n hn with ⟨i,rfl⟩|⟨b,hb,t,w⟩
    · exact ⟨i,le_rfl,le_rfl⟩
    obtain ⟨i,u,v⟩ := ih b t hb
    exact ⟨i,by omega,by omega⟩

private lemma enumerate {P : ℕ → Prop} {g : ℕ → ℕ} (h : StrictMono g)
    (e : ∀ n, P n ↔ n ∈ Set.range g) : Nat.nth P = g := by
  have r : Set.ofPred P = Set.range g := Set.ext e
  have i : (Set.ofPred P).Infinite := by rw [r]; exact Set.infinite_range_of_injective h.injective
  exact ((Nat.nth_strictMono i).range_inj h).mp ((Nat.range_nth_of_infinite i).trans r)

private lemma records : ∀ n, IsRecord n ↔ n ∈ Set.range r := by
  have aux (n : ℕ) (hn : 1 ≤ n) : ∃ i,r i ≤ n ∧ f n ≤ f (r i) := by
    obtain ⟨i,u,v⟩ := best n hn
    exact ⟨i,u,by change (q n+1)/2 ≤ (q (r i)+1)/2; omega⟩
  intro n
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨i,u,v⟩ := aux n hn
    exact ⟨i,u.eq_or_lt.resolve_right fun t => (h _ (growth i).1 t).not_ge v⟩
  · rintro ⟨i,rfl⟩
    refine ⟨(growth i).1,fun j hj lt => ?_⟩
    obtain ⟨k,u,v⟩ := aux j hj
    exact lt_of_le_of_lt v (strict (inc.lt_iff_lt.mp (u.trans_lt lt)))


private def g : ℕ → ℕ
  | 0 => 5
  | 1 => 7
  | 2 => 9
  | 3 => 15
  | k+4 => 9*r (k+1)

private abbrev gap (i x : ℕ) := r (i+3) < x ∧ x < r (i+4)

private lemma lies (i : ℕ) : gap i (g i) := by
  match i with
  | 0 | 1 | 2 | 3 => decide
  | k+4 =>
    have := growth (k+1)
    unfold gap
    rw [g,grow (k+4),grow (k+2),grow k,grow (k+5),grow (k+3),grow (k+1)]
    omega

private lemma connected (i x y : ℕ) (h : gap i x) :
    (∀ t, min y x ≤ t → t ≤ max y x → ¬IsRecord t) ↔ gap i y := by
  constructor
  · intro p
    have v (j : ℕ) : IsRecord (r j) := (records _).2 ⟨j,rfl⟩
    exact ⟨by by_contra! a;exact p _ (by omega) (by omega) (v (i+3)),
      by by_contra! a;exact p _ (by omega) (by omega) (v (i+4))⟩
  intro q t u v w
  obtain ⟨j,rfl⟩ := (records _).1 w
  have := inc.lt_iff_lt.mp (show r (i+3)<r j by omega)
  have := inc.lt_iff_lt.mp (show r j<r (i+4) by omega)
  omega

-- In every later gap 9/8 of the left endpoint attains the bound.
-- Equality in the bound forces any other maximizer to be no earlier.
set_option maxHeartbeats 1000000 in
private lemma optimum (i m : ℕ) (h : gap i m) :
    f m ≤ f (g i) ∧ (m < g i → f m < f (g i)) := by
  have eq (x) : f x = (q x+1)/2 := rfl
  obtain ⟨l,t⟩ := h
  by_cases hi : i < 4
  · have x : q 10 = 21 := by rw [show 10=2*5 by decide,twice (by decide),five]
    have y : q 14 = 33 := by rw [show 14=2*7 by decide,twice (by decide),seven]
    have z : q 15 = 35 := by rw [show 15=3*5 by decide,mul (by decide) (by decide),three,five]
    interval_cases i <;> norm_num [r] at l t <;> interval_cases m <;>
      norm_num [g,eq,x,y,z,five,seven,nine,pair 11 13 (by decide),pair 13 17 (by decide)]
  obtain ⟨k,rfl⟩ : ∃ k,i=k+4 := ⟨i-4,by omega⟩
  rcases reduce m (by omega) with ⟨j,rfl⟩|⟨b,hb,s,v,e⟩
  · have := inc.lt_iff_lt.mp l
    have := inc.lt_iff_lt.mp t
    omega
  obtain ⟨j,u,w⟩ := best b hb
  have mono : StrictMono (fun j => q (r j)) :=
    strictMono_nat_of_lt_succ fun j => by have := growth j;omega
  have jle : j ≤ k+7 := Nat.le_of_lt_succ (inc.lt_iff_lt.mp (u.trans_lt (s.trans t)))
  have a := growth (k+1)
  have z : q (r j) ≤ q (r (k+7)) := mono.monotone jle
  have bnd : r (k+7)=8*r (k+1) := by rw [grow (k+4),grow (k+2),grow k];ring
  rw [bnd,mul (by decide) a.1,eight] at z
  rw [g,eq,eq,mul (by decide) a.1,nine]
  refine ⟨by omega,fun small => ?_⟩
  rcases jle.eq_or_lt with rfl|jlt
  · omega
  have d : q (r j) < q (r (k+7)) := mono jlt
  rw [bnd,mul (by decide) a.1,eight] at d
  omega

private lemma locate (n : ℕ) (hn : 1 ≤ n) (h : ¬IsRecord n) : ∃ i, gap i n := by
  have a : 5 ≤ n := by
    by_contra! b
    apply h
    rw [records]
    exact ⟨n-1,by interval_cases n <;> rfl⟩
  have e : ∃ j, n < r j := ⟨n+1,inc.id_le (n+1)⟩
  have l := Nat.find_spec e
  have z : 4 ≤ Nat.find e := by
    by_contra! b
    have := inc.monotone (show Nat.find e ≤ 3 by omega)
    exact (not_lt_of_ge (by change 4 ≤ n;omega : r 3 ≤ n)) (l.trans_le this)
  refine ⟨Nat.find e - 4,?_,by rwa [Nat.sub_add_cancel z]⟩
  have b := Nat.find_min e (show Nat.find e-4+3<Nat.find e by omega)
  exact lt_of_le_of_ne (not_lt.mp b) fun he => h ((records _).2 ⟨_,he⟩)

private lemma positions : Nat.nth (· ∈ S) = g := by
  apply enumerate (strictMono_nat_of_lt_succ fun i => (lies i).2.trans (lies (i+1)).1)
  intro n
  constructor
  · rintro ⟨hn,h,m⟩
    obtain ⟨i,s⟩ := locate n hn h
    refine ⟨i,?_⟩
    by_contra u
    have l := lies i
    have := m (g i) (by omega) u ((connected i n _ s).2 l)
    have := optimum i n s
    omega
  rintro ⟨i,rfl⟩
  have l := lies i
  refine ⟨by omega,(connected i _ _ l).2 l (g i) (by simp) (by simp),?_⟩
  intro j _ _ h
  have z := optimum i j ((connected i _ _ l).1 h)
  exact ⟨z.2,fun _ => z.1⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a247283.main := by
  have v (n : ℕ) : a (n+1)=g n := by rw [a,positions,Nat.add_sub_cancel]
  have step (n : ℕ) : a (n+7) = 2*a (n+5) := by
    rw [v,v,g,g,grow n];ring
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
    exact step k
  ring_nf
  ext n
  by_cases h : n ≤ 6
  · interval_cases n <;> simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X] <;> norm_num [a,positions,g,r]
  obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
  simp (disch := omega) [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,Nat.add_sub_assoc,step]
  ring
