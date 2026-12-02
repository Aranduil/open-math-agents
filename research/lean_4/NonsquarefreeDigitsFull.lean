import OMAReductions.R_oeis_a182750_R1_H3_R1

namespace DivisorDigitBase
open Finset

/-- All positive integer bases at least two satisfy this convenient decimal bound. -/
theorem fourth_le_ten_pow {i : ℕ} (hi : 2 ≤ i) : i^4 ≤ 10^i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero => norm_num
  | succ k ih =>
    change ((2+k)+1)^4 ≤ 10^((2+k)+1)
    rw [pow_succ 10]
    have h : ((2+k)+1)^4 ≤ 10*(2+k)^4 := by
      nlinarith only [Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3), Nat.zero_le (k^4)]
    exact h.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 10 (ih (by omega)))

theorem card_succ_le_prod {S : Finset ℕ} {a : ℕ → ℕ} (ha : ∀ i ∈ S, 2 ≤ a i) :
    S.card+1 ≤ S.prod a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, prod_insert hi]
    have h := ih (fun j hj => ha j (mem_insert_of_mem hj))
    have hi2 := ha i (mem_insert_self i S)
    nlinarith only [h, Nat.mul_le_mul hi2 h]

/-- Every prime base has a different factor big enough to pay for its logarithm. -/
theorem product_size {S : Finset ℕ} {a : ℕ → ℕ} (hne : S.Nonempty)
    (hi2 : ∀ i ∈ S, 2 ≤ i) (ha : ∀ i ∈ S, 2 ≤ a i)
    (cover : ∀ i ∈ S, ∃ j ∈ S, j ≠ i ∧ i ≤ a j) :
    (∏ i ∈ S, i^(a i-1))^4 ≤ 10^(2*S.prod a) := by
  have pairBound (i : ℕ) (hi : i ∈ S) : S.card*(i*(a i-1)) ≤ 2*S.prod a := by
    obtain ⟨j,hj,hji,hcover⟩ := cover i hi
    have hj' := mem_erase_of_ne_of_mem hji hj
    let T := (S.erase i).erase j
    have H : T.prod a*a j*a i = S.prod a := by
      rw [show T.prod a*a j = (S.erase i).prod a from prod_erase_mul _ _ hj', prod_erase_mul _ _ hi]
    have hcard : T.card+2 = S.card := by
      have hh := Finset.one_lt_card.mpr ⟨j,hj,i,hi,hji⟩
      simp only [T, card_erase_of_mem hj', card_erase_of_mem hi]
      omega
    have ht := card_succ_le_prod (S:=T) (a:=a) (fun u hu => ha u ((erase_subset _ _ (erase_subset _ _ hu))))
    have hc : S.card ≤ 2*T.prod a := by omega
    calc
      _ ≤ S.card*(a j*a i) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hcover (Nat.sub_le _ _))
      _ ≤ (2*T.prod a)*(a j*a i) := Nat.mul_le_mul_right _ hc
      _ = 2*S.prod a := by rw [← H]; ring
  have sums := sum_le_sum (s:=S) (g:=fun _ => 2*S.prod a) (fun i hi => pairBound i hi)
  rw [← Finset.mul_sum] at sums
  simp only [sum_const, smul_eq_mul] at sums
  have exps := Nat.le_of_mul_le_mul_left sums (Finset.card_pos.mpr hne)
  calc
    _ = ∏ i ∈ S, (i^(a i-1))^4 := (prod_pow _ _ _).symm
    _ ≤ ∏ i ∈ S, 10^(i*(a i-1)) := prod_le_prod' (fun i hi => by
      rw [← pow_mul, Nat.mul_comm (a i-1) 4, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (fourth_le_ten_pow (hi2 i hi)) _)
    _ = 10^(∑ i ∈ S, i*(a i-1)) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exps

/-- Convert a list of distinct prime bases and chosen divisor-count factors to an integer. -/
theorem realize {n d : ℕ} (hn : 0 < n) (a : ℕ → ℕ)
    (he : ∀ i ∈ n.primeFactors, n.factorization i+1 ≤ a i)
    (hc : n.primeFactors.prod a = d) (size : (∏ i ∈ n.primeFactors, i^(a i-1))^4 ≤ 10^n) :
    ∃ B : ℕ, 0 < B ∧ n ∣ B ∧ B.divisors.card = d ∧ B^4 ≤ 10^n ∧
      ∀ q : ℕ, q.Prime → q ∣ B → q ∣ n := by
  let f : ℕ →₀ ℕ := Finsupp.onFinset n.primeFactors (fun i => if i ∈ n.primeFactors then a i-1 else 0)
    (fun i hi => by by_contra h; simp [h] at hi)
  have fval (i : ℕ) (hi : i ∈ n.primeFactors) : f i=a i-1 := by simp only [f, Finsupp.onFinset_apply, if_pos hi]
  have support : f.support = n.primeFactors := by
    ext i
    by_cases hi : i ∈ n.primeFactors
    · have hpos : n.factorization i ≠ 0 := Finsupp.mem_support_iff.mp ((Nat.support_factorization n).symm ▸ hi)
      have := he i hi
      simp [Finsupp.mem_support_iff, fval i hi, hi, show a i-1 ≠ 0 by omega]
    · exact iff_of_false (fun h => hi (Finsupp.support_onFinset_subset h)) hi
  let B := f.prod (fun i k => i^k)
  have decomp : B = ∏ i ∈ n.primeFactors, i^(a i-1) := by
    change (∏ i ∈ f.support, i^(f i)) = _
    rw [support]
    exact prod_congr rfl fun i hi => by rw [fval i hi]
  have hB : 0 < B := by rw [decomp]; exact prod_pos fun i hi => pow_pos (Nat.mem_primeFactors.mp hi).1.pos _
  have fact : B.factorization = f := Nat.prod_pow_factorization_eq_self (by
    intro i hi; exact (Nat.mem_primeFactors.mp (support ▸ hi)).1)
  have same : B.primeFactors = n.primeFactors := by rw [←Nat.support_factorization, fact, support]
  refine ⟨B,hB,?_,?_,decomp ▸ size,?_⟩
  · rw [Nat.prod_primeFactors_pow_factorization hn.ne', decomp]
    apply prod_dvd_prod_of_dvd
    intro i hi
    have := he i hi
    exact pow_dvd_pow _ (by omega)
  · rw [Nat.card_divisors hB.ne', same, fact, ←hc]
    apply prod_congr rfl
    intro i hi
    rw [fval i hi]
    have := he i hi
    omega
  · intro q hq hqB
    exact (Nat.mem_primeFactors.mp (same ▸ (Nat.mem_primeFactors.mpr ⟨hq,hqB,hB.ne'⟩))).2.1

theorem power_room (b t k : ℕ) (hb : 2 ≤ b) (ht : 0 < t) : k+t ≤ b^k*t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul hb ih
    nlinarith only [h, ht, Nat.zero_le k]

theorem replace_product {S T : Finset ℕ} {a f : ℕ → ℕ} {p : ℕ} (sub : T ⊆ S)
    (same : ∀ i ∈ S, i ∉ T → a i = f i) (key : p*T.prod a = T.prod f) :
    p*S.prod a = S.prod f := by
  have rest : (S\T).prod a = (S\T).prod f := prod_congr rfl fun i hi =>
    same i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  calc
    _ = (S\T).prod a*(p*T.prod a) := by rw [← prod_sdiff sub (f:=a)]; ring
    _ = _ := by rw [rest,key,prod_sdiff sub]

theorem mixed_base {n p L : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (hL : L ∈ n.primeFactors) (hne : L ≠ p) (hmax : ∀ i ∈ n.primeFactors, i ≤ L)
    (a : ℕ → ℕ) (hprod : p*n.primeFactors.prod a=n)
    (cap : ∀ i ∈ n.primeFactors, n.factorization i+1 ≤ a i)
    (maxCover : L ≤ a p) (minCover : p ≤ a L) :
    ∃ B : ℕ, 0 < B ∧ n ∣ B ∧ B.divisors.card*p = n ∧ B^4 ≤ 10^n ∧
      ∀ q : ℕ, q.Prime → q ∣ B → q ∣ n := by
  have hp2 := (Nat.mem_primeFactors.mp hp).1.two_le
  have two (i : ℕ) (hi : i ∈ n.primeFactors) : 2 ≤ a i := by
    have := cap i hi
    have hpos : n.factorization i ≠ 0 := Finsupp.mem_support_iff.mp ((Nat.support_factorization n).symm ▸ hi)
    omega
  have cover (i : ℕ) (hi : i ∈ n.primeFactors) : ∃ j ∈ n.primeFactors, j ≠ i ∧ i ≤ a j := by
    by_cases h : i=p
    · exact ⟨L,hL,h ▸ hne,h ▸ minCover⟩
    · exact ⟨p,hp,Ne.symm h,(hmax i hi).trans maxCover⟩
  have small := product_size (S:=n.primeFactors) (a:=a) ⟨p,hp⟩
    (fun i hi => (Nat.mem_primeFactors.mp hi).1.two_le) two cover
  have upper : 2*n.primeFactors.prod a ≤ n := (Nat.mul_le_mul_right _ hp2).trans_eq hprod
  obtain ⟨B,hB,hd,hc,hs,hsu⟩ := realize hn a cap rfl (small.trans (Nat.pow_le_pow_right (by decide) upper))
  exact ⟨B,hB,hd,by rw [hc,Nat.mul_comm,hprod],hs,hsu⟩

theorem construct {n : ℕ} (hn : 0 < n) (hs : ¬Squarefree n) (hyp : 5 ≤ n.minFac ∨ ¬∃ k : ℕ, n=n.minFac^k) :
    ∃ B : ℕ, 0 < B ∧ n ∣ B ∧ B.divisors.card*n.minFac = n ∧ B^4 ≤ 10^n ∧
      ∀ q : ℕ, q.Prime → q ∣ B → q ∣ n := by
  let S := n.primeFactors
  let e := n.factorization
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by rintro rfl; exact hs (by simp))
  have hpS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd n,hn.ne'⟩
  let L := S.max' ⟨p,hpS⟩
  have hLS : L ∈ S := S.max'_mem _
  have top (i : ℕ) (hi : i ∈ S) : i ≤ L := S.le_max' i hi
  have bot (i : ℕ) (hi : i ∈ S) : p ≤ i :=
    Nat.minFac_le_of_dvd (Nat.mem_primeFactors.mp hi).1.two_le (Nat.mem_primeFactors.mp hi).2.1
  have hp2 := hp.two_le
  have hLp0 := bot L hLS
  have epos (i : ℕ) (hi : i ∈ S) : 0 < e i := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp ((Nat.support_factorization n).symm ▸ hi))
  have repeated : ∃ s ∈ S, 2 ≤ e s := by
    by_contra! h
    apply hs
    apply (Nat.squarefree_iff_factorization_le_one hn.ne').mpr
    intro i
    by_cases hi : i ∈ S
    · have := h i hi; change e i ≤ 1; omega
    · have : i ∉ e.support := by simpa only [e,Nat.support_factorization] using hi
      exact (Finsupp.notMem_support_iff.mp this).le.trans (by decide)
  have fn : (∏ i ∈ S, i^(e i)) = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have cap0 (i : ℕ) (hi : i ∈ S) : e i+1 ≤ i^(e i) := by
    simpa using power_room i 1 (e i) (by have := bot i hi; omega) one_pos
  have split (b k : ℕ) (hk : 0 < k) : b^(k-1)*b = b^k := by
    rw [←pow_succ]; congr 1; omega
  by_cases same : L=p
  · have onlyP : S={p} := by
      ext i
      simp only [mem_singleton]
      exact ⟨fun hi => by have := top i hi; have := bot i hi; omega,fun he => he ▸ hpS⟩
    have hp5' : 5 ≤ p := hyp.elim id fun no => (no ⟨e p,by simpa only [onlyP,prod_singleton] using fn.symm⟩).elim
    obtain ⟨s,hS,he⟩ := repeated
    have eqs : s=p := by simpa only [onlyP,mem_singleton] using hS
    subst s
    let a : ℕ → ℕ := fun _ => p^(e p-1)
    have hfac : a p*p = n := by
      have hh : p^(e p)=n := by simpa [onlyP] using fn
      exact (split _ _ (epos p hpS)).trans hh
    have hroom : e p+1 ≤ a p := by
      change e p+1 ≤ p^(e p-1)
      have := power_room p p (e p-2) (by omega) (by omega)
      rw [show e p-1 = (e p-2)+1 by omega, pow_succ]
      omega
    have hsize : (p^(a p-1))^4 ≤ 10^n := by
      calc
        _ = (p^4)^(a p-1) := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ (10^p)^(a p-1) := Nat.pow_le_pow_left (fourth_le_ten_pow (by omega)) _
        _ ≤ 10^n := by
          rw [←pow_mul]
          apply Nat.pow_le_pow_right (by decide)
          rw [←hfac,Nat.mul_comm (a p) p]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have cap (i : ℕ) (hi : i ∈ n.primeFactors) : n.factorization i+1 ≤ a i := by
      have hi' : i ∈ S := hi
      have : i=p := by simpa only [onlyP,mem_singleton] using hi'
      exact this ▸ hroom
    obtain ⟨B,hB,hd,hc,hsize',hsu⟩ := realize hn a cap
      (show n.primeFactors.prod a = a p by change S.prod a = _; simp [onlyP])
      (by change (∏ i ∈ S, i^(a i-1))^4 ≤ _; simpa [onlyP] using hsize)
    exact ⟨B,hB,hd,by rw [hc]; exact hfac,hsize',hsu⟩
  · have hLp : L ≠ p := same
    have hpL : p ≠ L := Ne.symm same
    have hL3 : 3 ≤ L := by omega
    by_cases ep : 2 ≤ e p
    · let a : ℕ → ℕ := fun i => if i=p then p^(e p-2)*L else if i=L then L^(e L-1)*p else i^(e i)
      have aP : a p = p^(e p-2)*L := by simp [a]
      have aL : a L = L^(e L-1)*p := by simp [a,hLp]
      apply mixed_base hn hpS hLS hLp top a
      · change p*S.prod a=n
        rw [←fn]
        apply replace_product (T:={p,L})
        · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hpS hLS
        · intro i _ hi
          have hh : i≠p ∧ i≠L := by simpa only [mem_insert,mem_singleton,not_or] using hi
          simp [a,hh.1,hh.2]
        · simp only [prod_insert (by simpa using hpL : p ∉ ({L}:Finset ℕ)),prod_singleton,aP,aL]
          have hp2 : p^(e p-2)*p*p=p^(e p) := by
            rw [←pow_succ,←pow_succ]; congr 1; omega
          rw [←hp2,←split L (e L) (epos L hLS)]
          ring
      · intro i hi
        by_cases hip : i=p
        · subst i; rw [aP]
          have := power_room p L (e p-2) (by omega) (by omega)
          change e p+1 ≤ _; omega
        by_cases hiL : i=L
        · subst i; rw [aL]
          have := power_room L p (e L-1) (by omega) (by omega)
          have := epos L hLS; change e L+1 ≤ _; omega
        · change e i+1 ≤ a i
          simpa [a,hip,hiL] using cap0 i hi
      · rw [aP]; exact Nat.le_mul_of_pos_left L (pow_pos hp.pos _)
      · rw [aL]; exact Nat.le_mul_of_pos_left p (pow_pos (by omega) _)
    · have ep1 : e p=1 := by have := epos p hpS; omega
      obtain ⟨s,hsS,es⟩ := repeated
      have hsp : s ≠ p := by rintro rfl; omega
      have hs3 : 3 ≤ s := by have := bot s hsS; omega
      have sroom : e s+1 ≤ s^(e s-1) := by
        have := power_room s s (e s-2) (by omega) (by omega)
        rw [show e s-1 = (e s-2)+1 by omega,pow_succ]; omega
      have smul : p ≤ s^(e s-1) := by
        have : s^1 ≤ s^(e s-1) := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using (bot s hsS).trans (by simpa using this)
      by_cases iss : s=L
      · subst s
        let a : ℕ → ℕ := fun i => if i=p then L else if i=L then L^(e L-1) else i^(e i)
        have aP : a p=L := by simp [a]
        have aL : a L=L^(e L-1) := by simp [a,hLp]
        apply mixed_base hn hpS hLS hLp top a
        · change p*S.prod a=n
          rw [←fn]
          apply replace_product (T:={p,L})
          · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hpS hLS
          · intro i _ hi
            have hh : i≠p ∧ i≠L := by simpa only [mem_insert,mem_singleton,not_or] using hi
            simp [a,hh.1,hh.2]
          · simp only [prod_insert (by simpa using hpL : p ∉ ({L}:Finset ℕ)),prod_singleton,aP,aL,ep1,pow_one]
            rw [←split L (e L) (epos L hLS)]; ring
        · intro i hi
          by_cases h : i=p
          · subst i; change e p+1 ≤ _; rw [ep1,aP]; omega
          by_cases h' : i=L
          · subst i; rw [aL]; exact sroom
          · change e i+1 ≤ a i; simpa [a,h,h'] using cap0 i hi
        · exact aP.ge
        · exact aL ▸ smul
      · have hLs : L ≠ s := Ne.symm iss
        let a : ℕ → ℕ := fun i => if i=p then L else if i=L then L^(e L-1)*s else if i=s then s^(e s-1) else i^(e i)
        have aP : a p=L := by simp [a]
        have aL : a L=L^(e L-1)*s := by simp [a,hLp]
        have aS : a s=s^(e s-1) := by simp [a,hsp,iss]
        apply mixed_base hn hpS hLS hLp top a
        · change p*S.prod a=n
          rw [←fn]
          apply replace_product (T:={p,L,s})
          · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hpS (And.intro hLS hsS)
          · intro i _ hi
            have hh : i≠p ∧ i≠L ∧ i≠s := by simpa only [mem_insert,mem_singleton,not_or] using hi
            simp [a,hh.1,hh.2.1,hh.2.2]
          · have h1 : p ∉ ({L,s}:Finset ℕ) := by simp [hpL,Ne.symm hsp]
            have h2 : L ∉ ({s}:Finset ℕ) := by simp [hLs]
            simp only [prod_insert h1,prod_insert h2,prod_singleton,aP,aL,aS,ep1,pow_one]
            rw [←split L (e L) (epos L hLS),←split s (e s) (epos s hsS)]
            ring
        · intro i hi
          by_cases h : i=p
          · subst i; change e p+1 ≤ _; rw [ep1,aP]; omega
          by_cases h' : i=L
          · subst i; rw [aL]
            have := power_room L s (e L-1) (by omega) (by omega)
            have := epos L hLS; change e L+1 ≤ _; omega
          by_cases hs' : i=s
          · subst i; rw [aS]; exact sroom
          · change e i+1 ≤ a i; simpa [a,h,h',hs'] using cap0 i hi
        · exact aP.ge
        · rw [aL]
          exact (bot s hsS).trans (Nat.le_mul_of_pos_left s (pow_pos (by omega) _))

theorem power_small {B n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ 3) (h : B^4 ≤ 10^n) :
    B^k ≤ 10^(n-1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    (B^k)^4 = (B^4)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (10^n)^k := Nat.pow_le_pow_left h _
    _ ≤ (10^(n-1))^4 := by
      rw [←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left n hk).trans (by omega))

theorem nonsquarefree_four {n : ℕ} (hn : 0 < n) (hs : ¬Squarefree n) : 4 ≤ n := by
  by_contra! h
  interval_cases n
  · exact hs (by simp)
  · exact hs Nat.prime_two.prime.squarefree
  · exact hs Nat.prime_three.prime.squarefree

/-- The entire A182750 positivity conjecture follows from Dusart's published Proposition 6.8. -/
theorem full (gap : OMA.R_oeis_a182750_R1_H3_R1.H2) :
    ∀ n : ℕ, 0 < n → ¬Squarefree n → n ≠ 4 →
      ∃ m : ℕ, n ∣ m ∧ (Nat.digits 10 m).length = n ∧ m.divisors.card=n := by
  apply OMA.R_oeis_a182750_R1.main
  · intro n hn he hs _ hpow
    have H := (Nat.minFac_eq_two_iff n).mpr (even_iff_two_dvd.mp he)
    obtain ⟨B,hB,hd,hc,hsize,_⟩ := construct hn hs (Or.inr (by simpa only [H] using hpow))
    exact ⟨B,hB,hd,by simpa only [H] using hc,by simpa [sq] using power_small (k:=2) (nonsquarefree_four hn hs) (by decide) hsize⟩
  · intro n hn ho hs h3 hpow
    have hprime := Nat.minFac_prime (by rintro rfl; exact hs (by simp) : n ≠ 1)
    have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h3
    have hne : n.minFac ≠ 2 := fun h => ho.not_two_dvd_nat ((Nat.minFac_eq_two_iff n).mp h)
    have H : n.minFac=3 := by have := hprime.two_le; omega
    obtain ⟨B,hB,hd,hc,hsize,_⟩ := construct hn hs (Or.inr (by simpa only [H] using hpow))
    exact ⟨B,hB,hd,by simpa only [H] using hc,by simpa [pow_succ] using power_small (k:=3) (nonsquarefree_four hn hs) (by decide) hsize⟩
  · apply OMA.R_oeis_a182750_R1_H3_R1.main _ gap
    intro n hn odd hs hthree
    have hp := Nat.minFac_prime (by rintro rfl; exact hs (by simp) : n ≠ 1)
    have hpn := Nat.minFac_dvd n
    apply construct hn hs (Or.inl ?_)
    have h2 := hp.two_le
    rcases hp.eq_two_or_odd with h|h
    · exact (odd.not_two_dvd_nat (h ▸ hpn)).elim
    by_contra! hsmall
    have heq : n.minFac=3 := by omega
    exact hthree (heq ▸ hpn)

end DivisorDigitBase
#print axioms DivisorDigitBase.full
