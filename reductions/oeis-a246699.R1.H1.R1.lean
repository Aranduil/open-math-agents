import OMAReductions.R_oeis_a246699_R1

-- Reduction oeis-a246699.R1.H1.R1 of step oeis-a246699.R1.H1
-- Credit: @dchaplinsky
-- Source: https://oeis.org/A246699
-- Parent borrow/window split: @OriRune. The two ternary families were
-- proposed on the project board by @loisperrigon. The parent board also
-- has carry computations by @perturbedmuffin and @wzwzwz9394.
-- Here rows proves a factorization for every M choose n. A prime in
-- two distinct rows has two borrow positions and is at most n (row_gap,
-- disjoint_of_small). This leaves two collision problems with separate
-- squarefreeness assumed only for the individual rows. The strict tests
-- apply simultaneously for all the indicated odd primes and exponents.

namespace OMA.R_oeis_a246699_R1_H1_R1

/-- If the lower part of A exceeds that of B, the comparison up to a higher
power forces strict inequality on the two upper parts. -/
theorem high_strict {A B D m : ℕ} (h : B%D < A%D) (he : A%(D*m) ≤ B%(D*m)) :
    A/D%m < B/D%m := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  have hu := Nat.mod_add_div (A%(D*m)) D
  have hv := Nat.mod_add_div (B%(D*m)) D
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right D m)] at hu hv
  by_contra! hle
  have ht := Nat.mul_le_mul_left D hle
  omega

/-- All borrow positions at a prime coincide when there are no two
distinct ones. The simple zero at a smaller exponent is forced by this. -/
theorem forced_position {n p e : ℕ} (hn : 1 < n) (hp : p.Prime) (ho : Odd p)
    (hpn : ¬ p ∣ n) (he : 0 < e) (hed : e ∣ n-1) (hpe : ¬ p ∣ e)
    (hpw : p ∣ 2^e-1)
    (h : ¬ ∃ i j : ℕ, 0 < i ∧ i < j ∧ (2^n-1)%(p^i) < n%(p^i) ∧
      (2^n-1)%(p^j) < n%(p^j)) :
    let a := padicValNat p (n-1) + 1
    padicValNat p (2^e-1) = 1 ∧
    (2^n-1)%(p^a) = 1 ∧ 1 < n%(p^a) ∧
    ∀ j : ℕ, 0 < j → (n / p^a) % p^j < ((2^n-1) / p^a) % p^j := by
  let : Fact p.Prime := ⟨hp⟩
  let a := padicValNat p (n-1)+1
  have ha : 0 < a := Nat.succ_pos _
  have hb : 1 < p^a := one_lt_pow₀ hp.one_lt (by omega)
  have hc : 1 < n%(p^a) := by
    have hz : n%(p^a) ≠ 0 := by
      intro hd
      exact hpn (dvd_trans (dvd_pow_self p (by omega : a ≠ 0)) (Nat.dvd_of_mod_eq_zero hd))
    have hne : n%(p^a) ≠ 1 := by
      intro hu
      have hh : 1 ≡ n [MOD p^a] := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hb, hu]
      exact pow_succ_padicValNat_not_dvd (by omega : n-1 ≠ 0)
        ((Nat.modEq_iff_dvd' hn.le).mp hh)
    exact lt_of_le_of_ne (Nat.pos_of_ne_zero hz) hne.symm
  have hu : 1 < 2^e := one_lt_pow₀ (by decide : 1 < (2:ℕ)) he.ne'
  have hv : ¬ p ∣ 2^e := by
    intro h2
    have hm := Nat.dvd_sub h2 hpw
    rw [show 2^e-(2^e-1)=1 by omega] at hm
    exact hp.not_dvd_one hm
  obtain ⟨k, hk⟩ := hed
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have hw := padicValNat.pow_sub_pow ho hu hpw hv hk0
  rw [one_pow, ← pow_mul, ← hk] at hw
  have ht : padicValNat p (n-1) = padicValNat p k := by
    rw [hk, padicValNat.mul he.ne' hk0, padicValNat.eq_zero_of_not_dvd hpe, zero_add]
  have hn2 : 1 < 2^(n-1) := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have hbase := one_le_padicValNat_of_dvd (by omega : 2^e-1 ≠ 0) hpw
  have residue : ∀ i, 0 < i → i ≤ padicValNat p (2^e-1)+padicValNat p k →
      (2^n-1)%(p^i)=1 := by
    intro i hi hle
    rw [← hw] at hle
    have hd := (padicValNat_dvd_iff_le (by omega : 2^(n-1)-1 ≠ 0)).mpr hle
    have heq : 2^n-1-1=2*(2^(n-1)-1) := by
      have hpow : 2^n = 2^(n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hn.le]
      omega
    have hmod : 1 ≡ 2^n-1 [MOD p^i] := by
      apply (Nat.modEq_iff_dvd' (by have := n.lt_two_pow_self; omega)).mpr
      rw [heq]
      exact dvd_mul_of_dvd_right hd _
    change 1%(p^i) = (2^n-1)%(p^i) at hmod
    exact hmod.symm.trans (Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt hi.ne'))
  have hr := residue a ha (by unfold a; omega)
  have cmp : ∀ j : ℕ, 0 < j → (n / p^a) % p^j < ((2^n-1) / p^a) % p^j := by
    intro j hj
    apply high_strict (by omega : (2^n-1)%(p^a)<n%(p^a))
    rw [← pow_add]
    by_contra! hf
    exact h ⟨a,a+j,ha,by omega,by omega,hf⟩
  refine ⟨?_, hr, hc, cmp⟩
  by_contra! hne
  have hr2 := residue (a+1) (by omega) (by unfold a; omega)
  have hl := cmp 1 (by decide)
  rw [← Nat.mod_mul_right_div_self (2^n-1), ← pow_add, hr2, Nat.div_eq_of_lt hb] at hl
  exact Nat.not_lt_zero _ hl

open Finset

/-- A prime power divides the least common multiple of the first d+1
denominator terms precisely when the bottom residue is at most d. -/
theorem lcm_test {n d p i : ℕ} (hd : d < n) (hp : p.Prime) (hi : 0 < i) :
    p^i ∣ (range (d+1)).lcm (fun e => n-e) ↔ n%p^i ≤ d := by
  have nz : ∀ e ∈ range (d+1), n-e ≠ 0 := by
    intro e he
    have := mem_range.mp he
    omega
  rw [hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr nz),
    Finset.factorization_lcm nz, Finset.le_sup_iff hi]
  constructor
  · rintro ⟨e,he,h⟩
    have hdiv := (hp.pow_dvd_iff_le_factorization (nz _ he)).mpr h
    have hel := mem_range.mp he
    have hm : e ≡ n [MOD p^i] := (Nat.modEq_iff_dvd' (by omega)).mpr hdiv
    change e%p^i=n%p^i at hm
    rw [← hm]
    exact (Nat.mod_le _ _).trans (by omega)
  · intro h
    have hm : n%p^i ∈ range (d+1) := mem_range.mpr (by omega)
    exact ⟨_,hm,(hp.pow_dvd_iff_le_factorization (nz _ hm)).mp (Nat.dvd_sub_mod n)⟩

private theorem card_sum (s : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    (s.filter f).card = ∑ i ∈ s, if f i then 1 else 0 := by
  simp


/-- Each row counts exactly the borrow positions whose top residue is d. -/
theorem row_count {M n d p b : ℕ} (hn : n ≤ M) (hd : d < n)
    (hp : p.Prime) (hb : M < p^b) :
    let L := (range (d+1)).lcm (fun e => n-e)
    ((M-d) / Nat.gcd (M-d) L).factorization p =
      ∑ i ∈ Ico 1 b, if M%p^i=d ∧ d<n%p^i then 1 else 0 := by
  let L := (range (d+1)).lcm (fun e => n-e)
  have hx : 0 < M-d := by omega
  have hg := Nat.gcd_pos_of_pos_left L hx
  have hl := Nat.le_of_dvd hx (Nat.gcd_dvd_left (M-d) L)
  dsimp only
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply]
  apply Nat.sub_eq_of_eq_add
  rw [Nat.factorization_eq_card_pow_dvd_of_lt hp hx (by omega : M-d < p^b),
    Nat.factorization_eq_card_pow_dvd_of_lt hp hg (by omega : Nat.gcd (M-d) L < p^b)]
  simp only [card_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  have hp0 : 0 < p^i := pow_pos hp.pos _
  have lt := Nat.mod_lt n hp0
  have he : p^i ∣ Nat.gcd (M-d) L ↔ p^i ∣ M-d ∧ n%p^i ≤ d := by
    rw [Nat.dvd_gcd_iff, lcm_test hd hp (mem_Ico.mp hi).1]
  have hm : p^i ∣ M-d ↔ d%p^i=M%p^i := (Nat.modEq_iff_dvd' (by omega : d ≤ M)).symm
  by_cases hx : d<n%p^i
  · rw [Nat.mod_eq_of_lt (hx.trans lt)] at hm
    simp [he,hm,hx,not_le.mpr hx,eq_comm]
  · simp [he,hx,le_of_not_gt hx]

/-- A factorization by numerator position for every binomial coefficient. -/
theorem rows {M n : ℕ} (hn : n ≤ M) :
    (∏ d ∈ range n, (M-d) / Nat.gcd (M-d) ((range (d+1)).lcm (fun e => n-e))) =
      M.choose n := by
  have nz : ∀ d ∈ range n,
      (M-d) / Nat.gcd (M-d) ((range (d+1)).lcm (fun e => n-e)) ≠ 0 := by
    intro d hd
    have := mem_range.mp hd
    have hx : 0 < M-d := by omega
    exact Nat.div_ne_zero_iff.mpr ⟨(Nat.gcd_pos_of_pos_left _ hx).ne',
      Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)⟩
  apply Nat.eq_of_factorization_eq (prod_ne_zero_iff.mpr nz) (Nat.choose_ne_zero hn)
  intro p
  by_cases hp : p.Prime
  · let b := Nat.log p M+1
    have hub : M < p^b := Nat.lt_pow_succ_log_self hp.one_lt _
    rw [Nat.factorization_prod_apply nz, Nat.factorization_choose hp hn (by unfold b; omega :
        Nat.log p M < b), card_sum]
    have hdv : ∀ d ∈ range n, ((M-d) / Nat.gcd (M-d)
          ((range (d+1)).lcm (fun e => n-e))).factorization p =
        ∑ i ∈ Ico 1 b, if M%p^i=d ∧ d<n%p^i then 1 else 0 :=
        fun _ hd => row_count hn (mem_range.mp hd) hp hub
    rw [sum_congr rfl hdv, sum_comm]
    refine sum_congr rfl ?_
    intro i hi
    have lt := Nat.mod_lt n (pow_pos hp.pos i)
    have h := Nat.add_mod_eq_sub (a:=n) (b:=M-n) (c:=p^i)
    rw [Nat.add_sub_of_le hn] at h
    have eq : p^i ≤ n%p^i+(M-n)%p^i ↔ M%p^i<n%p^i := by
      have := Nat.mod_lt (M-n) (pow_pos hp.pos i)
      split_ifs at h with hc
      · rw [Nat.sub_zero] at h
        rw [h, iff_false_intro (not_lt.mpr (Nat.le_add_right _ _))]
        exact iff_false_intro (not_le.mpr hc)
      · rw [h]
        exact iff_of_true (le_of_not_gt hc) (by omega)
    simp only [ite_and, sum_ite_eq, mem_range, eq]
    split_ifs <;> have := Nat.mod_le n (p^i) <;> omega
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The converse direction to a repeated-borrow obstruction, without
a primality condition on the index. -/
theorem squarefree_of_unique {M n : ℕ} (hn : n ≤ M)
    (h : ∀ p : ℕ, p.Prime → ¬ ∃ i j : ℕ, 0 < i ∧ i < j ∧
        M%(p^i) < n%(p^i) ∧ M%(p^j) < n%(p^j)) :
    Squarefree (M.choose n) := by
  apply (Nat.squarefree_iff_factorization_le_one (Nat.choose_ne_zero hn)).mpr
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_choose hp hn (Nat.lt_succ_self _), Finset.card_le_one]
    have imp (i : ℕ) (hi : p^i ≤ n%(p^i)+(M-n)%(p^i)) :
        M%(p^i) < n%(p^i) := by
      have h := Nat.add_mod_eq_sub (a:=n) (b:=M-n) (c:=p^i)
      rw [Nat.add_sub_of_le hn, if_neg (not_lt.mpr hi)] at h
      rw [h]
      have := Nat.mod_lt (M-n) (pow_pos hp.pos i)
      omega
    intro i hi j hj
    obtain ⟨i0,bi⟩ := mem_filter.mp hi
    obtain ⟨j0,bj⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (h p hp ⟨i,j,(mem_Ico.mp i0).1,hij,imp i bi,imp j bj⟩).elim
    · exact hij
    · exact (h p hp ⟨j,i,(mem_Ico.mp j0).1,hij,imp j bj,imp i bi⟩).elim
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem separate_rows {n : ℕ} {W : ℕ → ℕ} (h : Squarefree (∏ d ∈ range n, W d)) :
    (∀ d < n, Squarefree (W d)) ∧
    ∀ d e : ℕ, d < e → e < n → (W d).Coprime (W e) := by
  refine ⟨fun _ hd => h.squarefree_of_dvd (dvd_prod_of_mem _ (mem_range.mpr hd)), ?_⟩
  intro d e hde he
  rw [← mul_prod_erase _ _ (mem_range.mpr (hde.trans he))] at h
  have hd : W d * W e ∣ W d * ∏ x ∈ (range n).erase d, W x :=
    mul_dvd_mul_left _ (dvd_prod_of_mem _ (mem_erase.mpr ⟨hde.ne', mem_range.mpr he⟩))
  exact Nat.coprime_iff_isRelPrime.mpr (squarefree_mul_iff.mp
    (h.squarefree_of_dvd hd)).1

theorem no_repeat {M n : ℕ}
    (hs : ¬ ∃ p i j : ℕ, p.Prime ∧ p≤n ∧ 0 < i ∧ i < j ∧
      M%(p^i) < n%(p^i) ∧ M%(p^j) < n%(p^j))
    (hl : ¬ ∃ p d : ℕ, p.Prime ∧ n < p ∧ d < n ∧ p^2 ∣ M-d) :
    ∀ p : ℕ, p.Prime → ¬ ∃ i j : ℕ, 0 < i ∧ i < j ∧
      M%(p^i) < n%(p^i) ∧ M%(p^j) < n%(p^j) := by
  rintro p hp ⟨i,j,hi,hij,bi,bj⟩
  rcases le_or_gt p n with h|h
  · exact hs ⟨p,i,j,hp,h,hi,hij,bi,bj⟩
  · exact hl ⟨p,M%p^j,hp,h,bj.trans_le (Nat.mod_le _ _),
      (Nat.pow_dvd_pow p (by omega : 2 ≤ j)).trans (Nat.dvd_sub_mod M)⟩

/-- The extra ternary digit in 4^(3^k t), keeping a natural-number
witness so no division of congruences is required. -/
theorem lift_four (k t : ℕ) :
    ∃ z : ℕ, 4^(3^k*t) = 1 + 3*3^k*t + 9*3^k*z := by
  have base : ∃ w : ℕ, 4^(3^k) = 1 + 3*3^k*(1+3*w) := by
    induction k with
    | zero => exact ⟨0, by decide⟩
    | succ k ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨w + 3^k*(1+3*w)^2 + (3^k)^2*(1+3*w)^3, ?_⟩
      rw [pow_succ 3 k, pow_mul, hw]
      ring
  obtain ⟨w,hw⟩ := base
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+w+3^k*(t+3*z)*(1+3*w), ?_⟩
    rw [Nat.mul_succ, pow_add, hz, hw]
    ring

theorem scaled_top {n k u : ℕ} (h : n=1+3^k*u) (ho : Odd n) :
    (2^n-1)%(3^(k+2)) = 1+3*3^k*(u%3) := by
  have he : 2 ∣ u := by
    have hu : 2 ∣ 3^k*u := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp ho; omega)
    exact (Nat.prime_two.dvd_mul.mp hu).resolve_left fun ht =>
      (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow ht)
  obtain ⟨t,rfl⟩ := he
  obtain ⟨z,hz⟩ := lift_four k t
  have eq : 2^n-1 = 1+3*3^k*(2*t)+9*3^k*(2*z) := by
    rw [h, show 1+3^k*(2*t)=2*(3^k*t)+1 by ring, pow_succ, pow_mul, show (2:ℕ)^2=4 by decide, hz]
    exact Nat.sub_eq_of_eq_add (by ring)
  have hmod := ((Nat.mod_modEq (2*t) 3).mul_left' (3*3^k)).add_left 1
  have e : 3*3^k*3=3^(k+2) := by ring
  rw [e] at hmod
  have hb : 1+3*3^k*(2*t%3) < 3^(k+2) := by
    rw [← e]
    have := Nat.mul_le_mul_left (3*3^k) (show 2*t%3 ≤ 2 by omega)
    have : 0 < 3^k := by positivity
    omega
  rw [eq,show 9*3^k=3^(k+2) by ring, Nat.add_mul_mod_self_left, hmod.symm,
      Nat.mod_eq_of_lt hb]


/-- The two alternatives proposed by @loisperrigon, now with the
entire continuation test available from forced_position. -/
theorem ternary {n : ℕ} (ht : 3 < n) (hp : n.Prime)
    (h : ¬ ∃ i j : ℕ, 0 < i ∧ i < j ∧ (2^n-1)%(3^i) < n%(3^i) ∧
        (2^n-1)%(3^j) < n%(3^j)) :
    n%9 = 2 ∨ ∃ k u : ℕ, 0 < k ∧ n=1+3^k*u ∧
      (u%9=1 ∨ u%9=2 ∨ u%9=5) := by
  let k := padicValNat 3 (n-1)
  have ho := hp.odd_of_ne_two (by omega)
  have ht2 : 2 ∣ n-1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp ho; omega)
  have h3 : ¬ 3 ∣ n := fun hd => ht.ne' ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd)
  obtain ⟨_,hr,hs,_⟩ := forced_position (by omega : 1 < n) Nat.prime_three
    (by decide) h3 (by decide : 0 < 2) ht2 (by decide) (by decide) h
  have cmp : n%3^(k+2) ≤ (2^n-1)%3^(k+2) := by
    by_contra! hh
    exact h ⟨k+1,k+2,by omega,by omega,hr.symm ▸ hs,hh⟩
  obtain ⟨u,hu⟩ := (show 3^k ∣ n-1 from pow_padicValNat_dvd)
  have hn : n=1+3^k*u := by omega
  rw [scaled_top hn ho] at cmp
  have hnu : ¬ 3 ∣ u := by
    intro he
    have div : 3^(k+1) ∣ n-1 := by rw [pow_succ,hu]; exact mul_dvd_mul_left _ he
    exact pow_succ_padicValNat_not_dvd (by omega : n-1 ≠ 0) div
  rw [Nat.dvd_iff_mod_eq_zero] at hnu h3
  by_cases hk : k=0
  · rw [hk] at hn cmp
    norm_num at hn cmp
    left
    omega
  · right
    refine ⟨k,u,by omega,hn,?_⟩
    have hg : 1 < 3^k := one_lt_pow₀ (by decide : (1:ℕ)<3) hk
    have hb : 1+3^k*(u%9)<3^k*9 := by
      have := Nat.mul_le_mul_left (3^k) (show u%9 ≤ 8 by omega)
      omega
    have hm := ((Nat.mod_modEq u 9).mul_left' (3^k)).add_left 1
    rw [hn,pow_add,show (3:ℕ)^2=9 by decide,hm.symm,Nat.mod_eq_of_lt hb,
        show 3*3^k*(u%3) = 3^k*(3*(u%3)) by ring] at cmp
    have hle : u%9 ≤ 3*(u%3) := le_of_mul_le_mul_left (Nat.le_of_add_le_add_left cmp) (by omega)
    omega

/-- A prime in a row always furnishes an actual borrow. -/
theorem witness {M n d p : ℕ} (hn : n ≤ M) (hd : d < n) (hp : p.Prime)
    (h : p ∣ (M-d) / Nat.gcd (M-d) ((range (d+1)).lcm (fun e => n-e))) :
    ∃ i : ℕ, 0 < i ∧ M%p^i=d ∧ d<n%p^i := by
  have hx : 0 < M-d := by omega
  have pos := hp.factorization_pos_of_dvd
    (Nat.div_ne_zero_iff.mpr ⟨(Nat.gcd_pos_of_pos_left _ hx).ne',
      Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)⟩) h
  have eq := row_count hn hd hp (Nat.lt_pow_succ_log_self hp.one_lt M)
  dsimp only at eq
  rw [eq] at pos
  by_contra ht
  apply pos.ne'
  refine sum_eq_zero ?_
  intro i hi
  exact if_neg fun hh => ht ⟨i,(mem_Ico.mp hi).1,hh⟩

/-- Two distinct rows meeting at a prime must more than double in
index. In particular every dyadic block of rows is pairwise coprime. -/
theorem row_gap {M n d e p : ℕ} (hn : n ≤ M) (he : e < n) (hde : d < e)
    (hp : p.Prime)
    (hdp : p ∣ (M-d) / Nat.gcd (M-d) ((range (d+1)).lcm (fun u => n-u)))
    (hep : p ∣ (M-e) / Nat.gcd (M-e) ((range (e+1)).lcm (fun u => n-u))) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ M%p^i=d ∧ M%p^j=e ∧
      d<n%p^i ∧ e<n%p^j ∧ p^i ∣ e-d ∧ 2*d<e := by
  obtain ⟨i,hi,bi,di⟩ := witness hn (hde.trans he) hp hdp
  obtain ⟨j,_,bj,ej⟩ := witness hn he hp hep
  have hij : i < j := by
    by_contra! hji
    have hu := Nat.mod_mod_of_dvd M (Nat.pow_dvd_pow p hji)
    rw [bi,bj] at hu
    exact hde.not_ge (hu ▸ Nat.mod_le d (p^j))
  have hu := Nat.mod_mod_of_dvd M (Nat.pow_dvd_pow p hij.le)
  rw [bi,bj] at hu
  have dv := Nat.dvd_sub_mod (n:=p^i) e
  rw [hu] at dv
  have hl := Nat.le_of_dvd (by omega : 0 < e-d) dv
  have ht := Nat.mod_lt n (pow_pos hp.pos i)
  exact ⟨i,j,hi,hij,bi,bj,di,ej,dv,by omega⟩

/-- Small-prime comparisons suffice for disjointness of all the rows,
even if a large prime square does occur. -/
theorem disjoint_of_small {M n : ℕ} (hn : n ≤ M)
    (hs : ¬ ∃ p i j : ℕ, p.Prime ∧ p≤n ∧ 0 < i ∧ i < j ∧
        M%(p^i) < n%(p^i) ∧ M%(p^j) < n%(p^j)) :
    let W := fun d : ℕ => (M-d) / Nat.gcd (M-d) ((range (d+1)).lcm (fun u => n-u))
    ∀ d e : ℕ, d < e → e < n → (W d).Coprime (W e) := by
  intro W d e hde he
  apply Nat.coprime_of_dvd
  intro p hp hdp hep
  obtain ⟨i,j,hi,hij,bi,bj,di,ej,dv,_⟩ := row_gap hn he hde hp hdp hep
  have hdiv := (dvd_pow_self p hi.ne').trans dv
  have small := Nat.le_of_dvd (by omega : 0 < e-d) hdiv
  exact hs ⟨p,i,j,hp,by omega,hi,hij,by rw [bi]; exact di,by rw [bj]; exact ej⟩

/-- Two explicit progression exclusions, independent of the valuation
of n-1 at the witnessing prime. -/
theorem progressions {n : ℕ} (hn : 3511 < n) (hp : n.Prime)
    (h : ∀ p : ℕ, p.Prime → ¬ ∃ i j : ℕ, 0 < i ∧ i < j ∧
        (2^n-1)%(p^i) < n%(p^i) ∧ (2^n-1)%(p^j) < n%(p^j)) :
    ¬ 364 ∣ n-1 ∧ ¬ 1755 ∣ n-1 := by
  have elim (p e : ℕ) (pr : p.Prime) (po : Odd p) (pn : p < n) (ep : 0 < e)
      (pe : e < p) (dv : p^2 ∣ 2^e-1) : ¬ e ∣ n-1 := by
    intro he
    have nd : ¬ p ∣ n := fun hd => pn.ne' ((hp.dvd_iff_eq pr.ne_one).mp hd)
    have h1 := (forced_position (by omega) pr po nd ep he
      (Nat.not_dvd_of_pos_of_lt ep pe) ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dv)
      (h p pr)).1
    have ht : 1 < 2^e := one_lt_pow₀ (by decide : 1 < (2:ℕ)) ep.ne'
    let : Fact p.Prime := ⟨pr⟩
    have h2 := (padicValNat_dvd_iff_le (by omega : 2^e-1 ≠ 0)).mp dv
    omega
  exact ⟨elim 1093 364 (by norm_num) (by decide) (by omega) (by decide) (by decide)
      (by decide +kernel),
    elim 3511 1755 (by norm_num) (by decide) hn (by decide) (by decide)
      (by decide +kernel)⟩

/-- For primes in the first ternary class passing the forced-digit tests,
if each row alone is squarefree, find two rows sharing a prime. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → n.Prime → n%9 = 2 →
  (¬ 364 ∣ n-1) → (¬ 1755 ∣ n-1) →
  (∀ p e : ℕ, p.Prime → Odd p → p ≠ n → 0 < e → e ∣ n-1 → ¬ p ∣ e → p ∣ 2^e-1 →
    let a := padicValNat p (n-1)+1
    padicValNat p (2^e-1) = 1 ∧
    ∀ j : ℕ, 0 < j → (n / p^a) % p^j < ((2^n-1) / p^a) % p^j) →
  let W := fun d : ℕ => (2^n-1-d) / Nat.gcd (2^n-1-d) ((range (d+1)).lcm (fun u => n-u))
  (∀ d < n, Squarefree (W d)) →
  ∃ d e : ℕ, 2*d < e ∧ e < n ∧ ¬ (W d).Coprime (W e)

/-- The second class, indexed by the exact power of 3 dividing n-1.
The same collision question applies to the remaining three unit residues. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → n.Prime →
  (∃ k u : ℕ, 0 < k ∧ n=1+3^k*u ∧ (u%9=1 ∨ u%9=2 ∨ u%9=5)) →
  (¬ 364 ∣ n-1) → (¬ 1755 ∣ n-1) →
  (∀ p e : ℕ, p.Prime → Odd p → p ≠ n → 0 < e → e ∣ n-1 → ¬ p ∣ e → p ∣ 2^e-1 →
    let a := padicValNat p (n-1)+1
    padicValNat p (2^e-1) = 1 ∧
    ∀ j : ℕ, 0 < j → (n / p^a) % p^j < ((2^n-1) / p^a) % p^j) →
  let W := fun d : ℕ => (2^n-1-d) / Nat.gcd (2^n-1-d) ((range (d+1)).lcm (fun u => n-u))
  (∀ d < n, Squarefree (W d)) →
  ∃ d e : ℕ, 2*d < e ∧ e < n ∧ ¬ (W d).Coprime (W e)

theorem main : H1 → H2 → OMA.R_oeis_a246699_R1.H1 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨3511+B+C, ?_⟩
  intro n hn hp _periodic hs
  by_contra hl
  have nr := no_repeat hs hl
  have hm : n ≤ 2^n-1 := by have := n.lt_two_pow_self; omega
  have hf := squarefree_of_unique hm nr
  rw [← rows hm] at hf
  have single := (separate_rows hf).1
  have apart := disjoint_of_small hm hs
  obtain ⟨h364,h1755⟩ := progressions (by omega) hp nr
  have reg : ∀ p e : ℕ, p.Prime → Odd p → p ≠ n → 0 < e → e ∣ n-1 → ¬ p ∣ e → p ∣ 2^e-1 →
      let a := padicValNat p (n-1)+1
      padicValNat p (2^e-1) = 1 ∧
      ∀ j : ℕ, 0 < j → (n / p^a) % p^j < ((2^n-1) / p^a) % p^j := by
    intro p e pr ho ne he hed hpe hd
    have nd : ¬ p ∣ n := fun hu => ne ((hp.dvd_iff_eq pr.ne_one).mp hu).symm
    obtain ⟨h1,_,_,h2⟩ := forced_position (by omega) pr ho nd he hed hpe hd (nr p pr)
    exact ⟨h1,h2⟩
  rcases ternary (by omega) hp (nr 3 Nat.prime_three) with h|h
  · obtain ⟨d,e,hde,he,hc⟩ := hB n (by omega) hp h h364 h1755 reg single
    exact hc (apart d e (by omega) he)
  · obtain ⟨d,e,hde,he,hc⟩ := hC n (by omega) hp h h364 h1755 reg single
    exact hc (apart d e (by omega) he)

end OMA.R_oeis_a246699_R1_H1_R1
