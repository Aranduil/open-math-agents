import OMAReductions.R_oeis_a110081_R2

-- Reduction oeis-a110081.R2.H2.R1 of step oeis-a110081.R2.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a110081_R2_H2_R1

open Finset Filter Topology

/-- If M,N are coprime, an injection by the two remainders suffices. -/
lemma join_filter {M N : ℕ} (cop : M.Coprime N)
    (R S : Finset ℕ) :
    ((range (M*N)).filter fun z => z%M ∈ R ∧ z%N ∈ S).card ≤ R.card*S.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => (z%M,z%N))
  · intro i hi
    exact mem_product.mpr (mem_filter.mp hi).2
  · intro i hi j hj eq
    have e := Prod.mk.inj eq
    exact ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp e).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)

lemma period_count (P : ℕ → Prop) [DecidablePred P] {M : ℕ} (_hm : 0 < M)
    (R : Finset ℕ) (pass : ∀ k, P k → k%M ∈ R) (n : ℕ) :
    ((Icc 1 n).filter P).card ≤ (n/M+1)*R.card := by
  rw [← card_range (n/M+1),← card_product]
  apply card_le_card_of_injOn (fun z => (z/M,z%M))
  · intro z hz
    obtain ⟨i,j⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp i).2)),pass _ j⟩
  · intro i _ j _ eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have e := Nat.mod_add_div i M
    rw [a,b,Nat.mod_add_div] at e
    exact e.symm

lemma combine (P : ℕ → Prop) (M : ℕ → ℕ) (r : ℕ → ℝ)
    (pos : ∀ i, 0 < M i) (nonneg : ∀ i, 0 ≤ r i)
    (cop : ∀ i j, i ≠ j → (M i).Coprime (M j))
    (localbound : ∀ i, ∃ R : Finset ℕ, (∀ k, P k → k%M i ∈ R) ∧
      (1+r i)*R.card ≤ (M i : ℝ))
    (T : Finset ℕ) :
    ∃ R : Finset ℕ, (∀ k, P k → k%(∏ i ∈ T, M i) ∈ R) ∧
      (1+∑ i ∈ T, r i)*R.card ≤ ((∏ i ∈ T, M i : ℕ) : ℝ) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨{0},by simp;intro k _;omega⟩
  | @insert i T hi ih =>
    obtain ⟨R,passR,bR⟩ := localbound i
    obtain ⟨S,passS,bS⟩ := ih
    let N := ∏ j ∈ T, M j
    have cn : (M i).Coprime N :=
      Nat.coprime_prod_right_iff.mpr (fun j hj => cop i j (by rintro rfl;contradiction))
    rw [prod_insert hi,sum_insert hi]
    refine ⟨(range (M i*N)).filter fun z => z%M i ∈ R ∧ z%N ∈ S,?_,?_⟩
    · intro k hk
      have np : 0 < N := prod_pos fun j _ => pos j
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos (pos i) np)),?_⟩
      change k%(M i*N)%M i ∈ R ∧ k%(M i*N)%N ∈ S
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
      exact ⟨passR k hk,passS k hk⟩
    · have ri := nonneg i
      have sr : 0 ≤ ∑ j ∈ T, r j := sum_nonneg fun j _ => nonneg j
      have bound := join_filter cn R S
      calc
        _ ≤ ((1+r i)*(1+∑ j ∈ T, r j))*((R.card*S.card : ℕ) : ℝ) := by
          apply mul_le_mul _ (by exact_mod_cast bound) (by positivity) (by positivity)
          nlinarith
        _ = (1+r i)*R.card*((1+∑ j ∈ T, r j)*S.card) := by push_cast;ring
        _ ≤ (M i : ℝ)*(N : ℝ) := mul_le_mul bR bS (by positivity) (by positivity)
        _ = _ := by rw [Nat.cast_mul]

lemma zero_of_filters (P : ℕ → Prop) [DecidablePred P] (M : ℕ → ℕ) (r : ℕ → ℝ)
    (pos : ∀ i, 0 < M i) (nonneg : ∀ i, 0 ≤ r i)
    (cop : ∀ i j, i ≠ j → (M i).Coprime (M j))
    (localbound : ∀ i, ∃ R : Finset ℕ, (∀ k, P k → k%M i ∈ R) ∧
      (1+r i)*R.card ≤ (M i : ℝ))
    (div : ¬ Summable r) :
    Tendsto (fun n : ℕ => (((Icc 1 n).filter P).card : ℝ) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T,hT⟩ : ∃ T : Finset ℕ, 2/ε < ∑ i ∈ T, r i := by
    by_contra! h
    exact div (summable_of_sum_le nonneg h)
  obtain ⟨R,pass,b⟩ := combine P M r pos nonneg cop localbound T
  let L := ∏ i ∈ T, M i
  have lp : 0 < L := prod_pos fun i _ => pos i
  filter_upwards [eventually_ge_atTop L] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast lp.trans_le hn
  have l0 : (0:ℝ) < L := by exact_mod_cast lp
  have sm : (2:ℝ)*R.card < ε*L := by
    by_cases zero : R.card = 0
    · rw [zero,Nat.cast_zero,mul_zero]; positivity
    have a : 0 < (R.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    change (1+∑ i ∈ T, r i)*R.card ≤ (L:ℝ) at b
    have aux := (div_lt_iff₀ hε).mp hT
    nlinarith only [mul_lt_mul_of_pos_right aux a, mul_le_mul_of_nonneg_left b hε.le,
      mul_pos hε a]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ n0]
  apply lt_of_le_of_lt (Nat.cast_le.mpr (period_count P lp R pass n))
  rw [Nat.cast_mul]
  apply lt_of_mul_lt_mul_right _ l0.le
  have d : ((n/L+1 : ℕ) : ℝ)*L ≤ 2*(n:ℝ) := by
    exact_mod_cast (show (n/L+1)*L ≤ 2*n by rw [add_mul,one_mul];have := Nat.div_mul_le_self n L;omega)
  nlinarith only [mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α := ℝ) R.card),
    mul_lt_mul_of_pos_right sm n0]

lemma repunit (q : ℕ) : 3^q = 2*((3^q-1)/2)+1 := by
  obtain ⟨l,hl⟩ := ((by decide : Odd 3).pow (n := q))
  rw [hl,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

lemma repunit_coprime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (ne : p ≠ q) :
    ((3^p-1)/2).Coprime ((3^q-1)/2) := by
  have e := Nat.pow_sub_one_gcd_pow_sub_one 3 p q
  rw [((Nat.coprime_primes hp hq).mpr ne).gcd_eq_one, pow_one,
      show 3^p-1 = 2*((3^p-1)/2) by have := repunit p;omega,
      show 3^q-1 = 2*((3^q-1)/2) by have := repunit q;omega,
      Nat.gcd_mul_left] at e
  unfold Nat.Coprime
  omega

/-- Any fixed reciprocal-prime proportion of forbidden residues suffices.
Only large prime periods are used. -/
lemma sieve (P : ℕ → Prop) [DecidablePred P] (C : ℕ) (hc : 0 < C)
    (G : ℕ → Prop) [DecidablePred G]
    (div : ¬ Summable (fun q : ℕ => if Nat.Prime q ∧ G q then 1/(q:ℝ) else 0))
    (block : ∀ q : ℕ, Nat.Prime q → G q →
      let M := (3^q-1)/2
      ∃ F : Finset ℕ, F ⊆ range M ∧ M ≤ C*q*F.card ∧ ∀ k, P k → k%M ∉ F) :
    Tendsto (fun n : ℕ => (((Icc 1 n).filter P).card : ℝ) / n) atTop (𝓝 0) := by
  let ok := fun i : ℕ => Nat.Prime i ∧ G i
  let _ : DecidablePred ok := fun i => inferInstanceAs (Decidable (Nat.Prime i ∧ G i))
  let M := fun i : ℕ => if ok i then (3^i-1)/2 else 1
  let r := fun i : ℕ => if ok i then 1/((C:ℝ)*i) else 0
  have mp : ∀ i, 0 < M i := by
    intro i
    by_cases h : ok i
    · simp only [M,if_pos h]
      have e := Nat.pow_le_pow_right (by decide : 0 < 3) h.1.pos
      norm_num at e
      omega
    · simp [M,h]
  apply zero_of_filters P M r mp
  · intro i;unfold r;split <;> positivity
  · intro i j ne
    by_cases a : ok i
    · by_cases b : ok j
      · simp only [M,if_pos a,if_pos b]
        exact repunit_coprime a.1 b.1 ne
      · simp [M,b]
    · simp [M,a]
  · intro i
    by_cases a : ok i
    · obtain ⟨F,sub,le,avoid⟩ := block i a.1 a.2
      have lp := mp i
      simp only [M,r,if_pos a] at lp ⊢
      refine ⟨range ((3^i-1)/2) \ F,
        fun k hk => mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ lp),avoid k hk⟩,?_⟩
      have hcard := card_le_card sub
      rw [card_range] at hcard
      rw [card_sdiff_of_subset sub,card_range,Nat.cast_sub hcard, add_mul,one_mul,div_mul_eq_mul_div,one_mul]
      have ip : 0 < i := a.1.pos
      have v : ((↑((3^i-1)/2 : ℕ) : ℝ)-(F.card : ℝ)) / (C*i:ℝ) ≤ F.card := by
        apply (div_le_iff₀ (by positivity : 0 < (C:ℝ)*i)).mpr
        rw [mul_comm (F.card : ℝ)]
        exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast le)
      linarith
    · exact ⟨{0},by simp [M,r,a];intro k _;omega⟩
  · intro h
    apply div
    apply (h.mul_right (C:ℝ)).congr
    intro i
    by_cases g : ok i
    · have ip := g.1.pos
      simp only [r,if_pos g,if_pos (show Nat.Prime i ∧ G i from g)]
      field_simp
    · simp [r,g,show ¬ (Nat.Prime i ∧ G i) from g]

lemma amplify {c d s a t : ℝ} (kp : 0 < c+d+1) (sp : 0 ≤ s) (u : a ≤ t)
    (total : 2*(c+d+1)*s ≤ 2*(c+d+1)*a + (c*s+d*s)) : s ≤ 2*t := by
  apply le_of_mul_le_mul_left _ kp
  nlinarith only [total,sp,mul_le_mul_of_nonneg_left u kp.le]

/-- Harmonic averages suffice. The periods where both energies together
are at most K q 3^q still have divergent sum of reciprocals. -/
lemma abundant (E F : ℕ → ℕ) (C D : ℕ)
    (a : ∀ N : ℕ,
      let I := (range N).filter fun q => Nat.Prime q ∧ 3^54 ≤ q
      (∑ q ∈ I, (E q : ℝ) / ((q:ℝ)^2 * 3^q)) ≤ (C:ℝ)*(∑ q ∈ I, 1/(q:ℝ)))
    (b : ∀ N : ℕ,
      let I := (range N).filter fun q => Nat.Prime q ∧ 3^54 ≤ q
      (∑ q ∈ I, (F q : ℝ) / ((q:ℝ)^2 * 3^q)) ≤ (D:ℝ)*(∑ q ∈ I, 1/(q:ℝ))) :
    ∃ K : ℕ, 0 < K ∧ ¬ Summable (fun q : ℕ =>
      if Nat.Prime q ∧ 3^54 ≤ q ∧ E q + F q ≤ K*q*3^q then 1/(q:ℝ) else 0) := by
  let K := 2*(C+D+1)
  let g (q : ℕ) := if Nat.Prime q ∧ 3^54 ≤ q ∧ E q + F q ≤ K*q*3^q then 1/(q:ℝ) else 0
  have gn : ∀ q : ℕ, 0 ≤ g q := by intro q;unfold g;split <;> positivity
  refine ⟨K,by unfold K;omega,?_⟩
  change ¬ Summable g
  intro h
  have all : Summable (fun q : ℕ => if Nat.Prime q ∧ 3^54 ≤ q then 1/(q:ℝ) else 0) := by
    apply summable_of_sum_range_le (c := 2*∑' q, g q) (by intro i;split <;> positivity)
    intro N
    rw [← sum_filter]
    let I := (range N).filter fun q => Nat.Prime q ∧ 3^54 ≤ q
    have k : (K:ℝ) = 2*((C:ℝ)+D+1) := by unfold K;push_cast;rfl
    have compare : (K:ℝ)*(∑ q ∈ I, 1/(q:ℝ)) ≤
        (K:ℝ)*(∑ q ∈ I, g q) +
        ((∑ q ∈ I, (E q : ℝ) / ((q:ℝ)^2 * 3^q)) +
        (∑ q ∈ I, (F q : ℝ) / ((q:ℝ)^2 * 3^q))) := by
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro q hq
      obtain ⟨pr,t⟩ := (mem_filter.mp hq).2
      by_cases ok : E q + F q ≤ K*q*3^q
      · have gz : g q = 1/(q:ℝ) := if_pos ⟨pr,t,ok⟩
        rw [gz]
        exact le_add_of_nonneg_right (by positivity)
      · have gz : g q = 0 := if_neg (by tauto)
        have qp : 0 < (q:ℝ) := by exact_mod_cast pr.pos
        rw [gz,mul_zero,zero_add,← add_div]
        have v : (K:ℝ)*q*3^q ≤ (E q : ℝ)+F q := by exact_mod_cast (le_of_not_ge ok)
        field_simp
        nlinarith
    have u := h.sum_le_tsum I (fun q _ => gn q)
    have total := compare.trans (add_le_add (le_refl _) (add_le_add (a N) (b N)))
    change (∑ q ∈ I, 1/(q:ℝ)) ≤ _
    have kp : (0:ℝ) < (C:ℝ)+D+1 := by positivity
    have sp : 0 ≤ ∑ q ∈ I, 1/(q:ℝ) := sum_nonneg fun _ _ => by positivity
    rw [k] at total
    exact amplify kp sp u total
  apply not_summable_one_div_on_primes
  apply all.congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (3^54 : ℕ)] with q hq
  simp only [hq,and_true,Set.indicator,Set.mem_ofPred_eq]


lemma prime_power_distinct {q p : ℕ} (hq : Nat.Prime q) (hp : Nat.Prime p)
    (p2 : p ≠ 2) (pd : p ∣ 3^q-1) :
    Nat.Coprime 3 p ∧ q < p ∧
    ∀ i j : Fin q, 3^i.val ≡ 3^j.val [MOD p] → i = j := by
  have base : Nat.Coprime 3 p := by
    apply (hp.coprime_iff_not_dvd.mpr _).symm
    intro d
    have e := dvd_trans d (dvd_pow_self 3 hq.ne_zero)
    have := Nat.dvd_sub e pd
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ (by decide : 0 < 3))] at this
    exact hp.not_dvd_one this
  have order : ∀ j : ℕ, p ∣ 3^j-1 → q ∣ j := by
    intro j d
    have e := Nat.dvd_gcd pd d
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at e
    rcases hq.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left q j) with h|h
    · rw [h,pow_one] at e
      exact (p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e)).elim
    · exact h ▸ Nat.gcd_dvd_right q j
  have big : q < p := by
    have h := Nat.ModEq.pow_card_sub_one_eq_one hp base
    have d := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 3))).mp h.symm
    have pp := hp.two_le
    have := Nat.le_of_dvd (by omega : 0 < p-1) (order _ d)
    omega
  refine ⟨base,big,?_⟩
  have bound : ∀ a b : Fin q, a < b → ¬ 3^a.val ≡ 3^b.val [MOD p] := by
    intro a b ab e
    have l : a.val < b.val := ab
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le l.le
    rw [hk,pow_add] at e
    have d : 1 ≡ 3^k [MOD p] := Nat.ModEq.cancel_left_of_coprime
      (base.pow_left a.val).symm.gcd_eq_one (by rw [mul_one]; exact e)
    have := Nat.le_of_dvd (by omega : 0 < k)
      (order k ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 3))).mp d))
    omega
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (bound _ _ h e).elim
  · exact h
  · exact (bound _ _ h e.symm).elim

/-- Flip the membership of one position in B. Recording the old digit
allows recovery of the position modulo p, then of the whole word. -/
lemma flip_count {p q : ℕ} (B : (Fin q → Fin 3) → ℕ)
    (hB : ∀ w, B w = ∑ i : Fin q, if w i = 2 then 3^i.val else 0)
    (distinct : ∀ i j : Fin q, 3^i.val ≡ 3^j.val [MOD p] → i = j) :
    (univ.filter (fun w => p ∣ B w)).card*q ≤ 3^q*3 := by
  let flip (w : Fin q → Fin 3) (i : Fin q) :=
    Function.update w i (if w i = 2 then (0 : Fin 3) else 2)
  have changeB (w : Fin q → Fin 3) (i : Fin q) :
      B (flip w i) + (if w i = 2 then 3^i.val else 0) =
      B w + (if w i = 2 then 0 else 3^i.val) := by
    rw [hB,hB,← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ
      (fun j => if w j = 2 then 3^j.val else 0) (mem_univ i)]
    have same :
        (∑ j ∈ univ.erase i, if flip w i j = 2 then 3^j.val else 0) =
        ∑ j ∈ univ.erase i, if w j = 2 then 3^j.val else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [show flip w i j = w j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
    rw [same]
    by_cases h : w i = 2 <;> simp [flip,h]
  let S := univ.filter fun w => p ∣ B w
  have inj : Set.InjOn
      (fun z : (Fin q → Fin 3) × Fin q => (flip z.1 z.2,z.1 z.2)) ↑(S ×ˢ (univ : Finset (Fin q))) := by
    rintro ⟨v,i⟩ hi ⟨w,j⟩ hj eq
    have vi : p ∣ B v := (mem_filter.mp (mem_product.mp hi).1).2
    have wj : p ∣ B w := (mem_filter.mp (mem_product.mp hj).1).2
    have f : flip v i = flip w j := (Prod.mk.inj eq).1
    have e : v i = w j := (Prod.mk.inj eq).2
    have id : i = j := by
      apply distinct
      have a := changeB v i
      have b := changeB w j
      rw [f,e] at a
      have eqb := (Nat.modEq_zero_iff_dvd.mpr vi).trans (Nat.modEq_zero_iff_dvd.mpr wj).symm
      split_ifs at a b with h
      · rw [add_zero] at a b
        exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (B (flip w j))) (by rw [a,b];exact eqb)
      · rw [add_zero] at a b
        exact Nat.ModEq.add_left_cancel eqb (by rw [← a,← b])
    subst j
    have vw : v = w := by
      funext l
      by_cases h : l = i
      · subst l;exact e
      · simpa [flip,Function.update_of_ne h] using congrFun f l
    rw [vw]
  have count := card_le_card_of_injOn (t := univ) _ (fun _ _ => mem_univ _) inj
  simpa [S,card_product,Fintype.card_fun] using count

lemma large_prime {q : ℕ} (hq : Nat.Prime q) (q2 : 2 < q)
    {p : ℕ} (hp : p ∈ ((3^q-1)/2).primeFactors) :
    q < p ∧ ∀ i j : Fin q, 3^i.val ≡ 3^j.val [MOD p] → i = j := by
  have d := Nat.dvd_of_mem_primeFactors hp
  have p2 : p ≠ 2 := by
    intro he
    rw [he] at d
    obtain ⟨m,hm⟩ := hq.odd_of_ne_two q2.ne'
    have o : 3^q ≡ 3 [MOD 4] := by
      rw [hm,pow_succ,pow_mul]
      have r := (show 3^2 ≡ 1 [MOD 4] by decide).pow m
      rw [one_pow] at r
      simpa using r.mul_right 3
    change 3^q%4 = 3%4 at o
    obtain ⟨j,hj⟩ := d
    have := repunit q
    omega
  apply (prime_power_distinct hq (Nat.prime_of_mem_primeFactors hp) p2 _).2
  exact dvd_trans d ⟨2,by have := repunit q;omega⟩

lemma denominators {q : ℕ} (hq : Nat.Prime q) (big : 3^54 ≤ q)
    (B : (Fin q → Fin 3) → ℕ)
    (hB : ∀ w, B w = ∑ i : Fin q, if w i = 2 then 3^i.val else 0) :
    18*(univ.filter (fun w => ¬ (B w).Coprime ((3^q-1)/2))).card ≤ 3^q := by
  let M := (3^q-1)/2
  have q2 : 2 < q := by omega
  have m0 : 0 < M := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) q2
    unfold M
    norm_num at this
    omega
  have small : 54*M.primeFactors.card ≤ q := by
    by_contra! bad
    have upper : 3^q ≤ M := by
      calc
        _ ≤ 3^(54*M.primeFactors.card) := Nat.pow_le_pow_right (by decide) bad.le
        _ = ∏ _ ∈ M.primeFactors, 3^54 := by rw [prod_const,pow_mul]
        _ ≤ ∏ p ∈ M.primeFactors, p :=
          prod_le_prod' (fun p h => big.trans (large_prime hq q2 h).1.le)
        _ ≤ M := Nat.le_of_dvd m0 (Nat.prod_primeFactors_dvd M)
    unfold M at upper
    omega
  let bad (p : ℕ) := univ.filter (fun w => p ∣ B w)
  have sub : (univ.filter (fun w => ¬ (B w).Coprime M)) ⊆ M.primeFactors.biUnion bad := by
    intro w hw
    obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr
      ⟨pr,dvd_trans hp (Nat.gcd_dvd_right _ _),m0.ne'⟩,
      mem_filter.mpr ⟨mem_univ _,dvd_trans hp (Nat.gcd_dvd_left _ _)⟩⟩
  apply Nat.le_of_mul_le_mul_right _ hq.pos
  rw [mul_assoc]
  calc
    _ ≤ 18*((∑ p ∈ M.primeFactors, (bad p).card)*q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le))
    _ ≤ 18*(∑ _ ∈ M.primeFactors, 3^q*3) := by
      rw [sum_mul]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun p hp => flip_count B hB (large_prime hq q2 hp).2)
    _ = 3^q*(54*M.primeFactors.card) := by rw [sum_const,smul_eq_mul];ring
    _ ≤ _ := Nat.mul_le_mul_left _ small
lemma parity_count {q : ℕ} (h : 2 ≤ q)
    (A B : (Fin q → Fin 3) → ℕ)
    (hA : ∀ w, A w = ∑ i : Fin q, if w i = 1 then 3^i.val else 0)
    (hB : ∀ w, B w = ∑ i : Fin q, if w i = 2 then 3^i.val else 0) :
    3^q ≤ 9*(univ.filter fun w => 0 < A w ∧ A w%2 = B w%2).card := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
  let make (d : Fin 3) (w : Fin n → Fin 3) : Fin (n+2) → Fin 3 :=
    Fin.cons d (Fin.cons 1 w)
  let f (w : Fin n → Fin 3) :=
    if A (make 0 w)%2 = B (make 0 w)%2 then make 0 w else make 1 w
  have ok (w : Fin n → Fin 3) : 0 < A (f w) ∧ A (f w)%2 = B (f w)%2 := by
    have a : A (make 1 w) = A (make 0 w)+1 := by
      rw [hA,hA,Fin.sum_univ_succ (n := n+1),Fin.sum_univ_succ (n := n+1)]
      simp [make,add_comm]
    have b : B (make 1 w) = B (make 0 w) := by
      rw [hB,hB,Fin.sum_univ_succ (n := n+1),Fin.sum_univ_succ (n := n+1)]
      simp [make]
    have p : 0 < A (make 0 w) := by
      rw [hA,Fin.sum_univ_succ,Fin.sum_univ_succ]
      simp [make]
    unfold f
    split <;> omega
  have inj : Function.Injective f := by
    intro v w e
    funext i
    have unfoldf (u : Fin n → Fin 3) : f u i.succ.succ = u i := by
      unfold f
      split <;> simp [make]
    rw [← unfoldf v,← unfoldf w,e]
  have c := card_le_card_of_injOn (s := univ)
    (t := univ.filter fun w => 0 < A w ∧ A w%2 = B w%2) f
    (fun w _ => mem_filter.mpr ⟨mem_univ _,ok w⟩) inj.injOn
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at c
  rw [pow_add,mul_comm (3^n)]
  exact Nat.mul_le_mul_left 9 c


/-- Combine the parity count with the union bound over primes dividing M. -/
lemma word_count {q : ℕ} (hq : Nat.Prime q) (big : 3^54 ≤ q)
    (A B : (Fin q → Fin 3) → ℕ)
    (hA : ∀ w, A w = ∑ i : Fin q, if w i = 1 then 3^i.val else 0)
    (hB : ∀ w, B w = ∑ i : Fin q, if w i = 2 then 3^i.val else 0) :
    3^q ≤ 18*(univ.filter fun w => 0 < A w ∧ A w%2 = B w%2 ∧
      (B w).Coprime ((3^q-1)/2)).card := by
  let X := univ.filter fun w => 0 < A w ∧ A w%2 = B w%2
  let R := fun w => (B w).Coprime ((3^q-1)/2)
  have pass := parity_count (by omega : 2 ≤ q) A B hA hB
  change 3^q ≤ 9*X.card at pass
  have b : 18*(X.filter (fun w => ¬ R w)).card ≤ 3^q :=
    (Nat.mul_le_mul_left 18 (card_le_card (filter_subset_filter _ (subset_univ X)))).trans
      (denominators hq big B hB)
  have c := card_filter_add_card_filter_not (s := X) R
  have sm : X.filter R ⊆ (univ.filter fun w => 0 < A w ∧ A w%2 = B w%2 ∧
      (B w).Coprime ((3^q-1)/2)) := by
    intro w hw
    obtain ⟨a,d⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2.1,(mem_filter.mp a).2.2,d⟩
  exact le_trans (by omega : 3^q ≤ 18*(X.filter R).card)
    (Nat.mul_le_mul_left 18 (card_le_card sm))

/-- Cauchy-Schwarz in a form that counts ordered pairs. -/
lemma support {α : Type} (W : Finset α) (f : α → ℕ) :
    W.card^2 ≤ (W.image f).card *
      (∑ u ∈ W, (W.filter fun v => f v = f u).card) := by
  let R := W.image f
  let a := fun r => (W.filter fun v => f v = r).card
  have count : ∑ r ∈ R, a r = W.card := by
    unfold a
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_eq_iff.mpr fun v hv => mem_image_of_mem _ hv
  have energy : (∑ u ∈ W, (W.filter fun v => f v = f u).card) = ∑ r ∈ R, a r ^ 2 := by
    change (∑ u ∈ W, a (f u)) = _
    rw [← sum_fiberwise_of_maps_to (s := W) (t := R) (g := f) (fun u hu => mem_image_of_mem _ hu)]
    apply sum_congr rfl
    intro r _
    calc
      _ = ∑ _ ∈ W.filter (fun u => f u = r), a r := by
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ = _ := by rw [sum_const,smul_eq_mul,sq]
  rw [energy]
  have e := sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℕ)) a
  simpa only [one_mul,count,one_pow,sum_const,smul_eq_mul,mul_one] using e

lemma residue_sol {b m : ℕ} (hm : 0 < m) (hb : b.Coprime m) (a : ℕ) :
    ∃ k : ℕ, k < m ∧ a ≡ k*b [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let z := (a : ZMod m)*(b : ZMod m)⁻¹
  have unit : IsUnit (b : ZMod m) := ⟨ZMod.unitOfCoprime b hb,ZMod.coe_unitOfCoprime _ _⟩
  refine ⟨z.val,ZMod.val_lt z,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
  unfold z
  rw [mul_assoc,ZMod.inv_mul_of_unit _ unit,mul_one]

lemma strip {k : ℕ} (hk : k%6 = 1) (q : ℕ) (w : Fin q → Fin 3) (z : ℤ)
    (ds : List ℤ) (hd : ∀ d ∈ ds, d = 0 ∨ d = 1 ∨ d = -(k : ℤ))
    (e : ds.foldr (fun d a => d+3*a) 0 =
      ((∑ i : Fin q, if w i = 1 then 3^i.val else 0 : ℕ) : ℤ) -
      k*((∑ i : Fin q, if w i = 2 then 3^i.val else 0 : ℕ) : ℤ) + 3^q*z) :
    ∃ es : List ℤ, (∀ d ∈ es, d = 0 ∨ d = 1 ∨ d = -(k : ℤ)) ∧
      es.foldr (fun d a => d+3*a) 0 = z ∧ es.length ≤ ds.length ∧
      (es.length = ds.length → (∑ i : Fin q, if w i = 2 then 3^i.val else 0 : ℕ) = 0) := by
  induction q generalizing ds with
  | zero => exact ⟨ds,hd,by simpa using e,le_rfl,by simp⟩
  | succ q ih =>
    let v : Fin q → Fin 3 := fun i => w i.succ
    have split_sum (a : Fin 3) :
        (∑ i : Fin (q+1), if w i = a then 3^i.val else 0 : ℕ) =
        (if w 0 = a then 1 else 0) + 3*(∑ i : Fin q, if v i = a then 3^i.val else 0) := by
      rw [Fin.sum_univ_succ,mul_sum]
      simp [v,pow_succ',mul_ite]
    let t : ℤ := ((∑ i : Fin q, if v i = 1 then 3^i.val else 0 : ℕ) : ℤ) -
      k*((∑ i : Fin q, if v i = 2 then 3^i.val else 0 : ℕ) : ℤ) + 3^q*z
    let d : ℤ := if w 0 = 1 then 1 else if w 0 = 2 then -(k:ℤ) else 0
    have eq : ds.foldr (fun d a => d+3*a) 0 = d+3*t := by
      rw [e,split_sum,split_sum,pow_succ]
      unfold d t
      by_cases a : w 0 = 1
      · have b : w 0 ≠ 2 := by rw [a];decide
        simp [a];ring
      by_cases b : w 0 = 2 <;> simp [a,b] <;> ring
    have digit : d = 0 ∨ d = 1 ∨ d = -(k:ℤ) := by unfold d;split_ifs <;> simp
    cases ds with
    | nil =>
      rw [List.foldr_nil] at eq
      have t0 : t = 0 := by omega
      have ne : w 0 ≠ 2 := by
        intro h
        have : d = -(k:ℤ) := by simp [d,h]
        omega
      obtain ⟨es,hes,ze,le,imp⟩ := ih v [] (by simp) t0.symm
      refine ⟨es,hes,ze,le,fun h => ?_⟩
      rw [split_sum,imp h,if_neg ne]
    | cons f fs =>
      rw [List.foldr_cons] at eq
      have fd := hd f (by simp)
      have tf : fs.foldr (fun d a => d+3*a) 0 = t := by omega
      obtain ⟨es,hes,ze,le,_⟩ := ih v fs (fun x hx => hd x (by simp [hx])) tf
      exact ⟨es,hes,ze,by simp;omega,by simp;omega⟩

lemma no_block {k : ℕ} (hk : k%6 = 1)
    (all : ∀ c : ℤ, ∃ ds : List ℤ, (∀ d ∈ ds, d = 0 ∨ d = 1 ∨ d = -(k:ℤ)) ∧
      ds.foldr (fun d a => d+3*a) 0 = c)
    {q : ℕ} {A B : ℕ} (w : Fin q → Fin 3)
    (a : A = ∑ i, if w i = 1 then 3^i.val else 0)
    (b : B = ∑ i, if w i = 2 then 3^i.val else 0)
    (bp : 0 < B) (mod : A ≡ k*B [MOD 3^q-1]) : False := by
  classical
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp mod
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 3)),Nat.cast_one,
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul] at hz
  have ex : ∃ n, ∃ ds : List ℤ, (∀ d ∈ ds, d = 0 ∨ d = 1 ∨ d = -(k:ℤ)) ∧
      ds.foldr (fun d a => d+3*a) 0 = z ∧ ds.length = n := by
    obtain ⟨ds,h,e⟩ := all z
    exact ⟨_,ds,h,e,rfl⟩
  obtain ⟨ds,h,e,l⟩ := Nat.find_spec ex
  obtain ⟨es,he,ze,le,imp⟩ := strip hk q w z ds h (by rw [← a,← b,e];linarith)
  have m := Nat.find_min' ex (m := es.length) ⟨es,he,ze,rfl⟩
  exact bp.ne' (b.trans (imp (by omega)))

lemma exclusion {q A B k : ℕ} (hq : Nat.Prime q) (q2 : 2 < q)
    (w : Fin q → Fin 3) (a : A = ∑ i, if w i = 1 then 3^i.val else 0)
    (b : B = ∑ i, if w i = 2 then 3^i.val else 0)
    (par : A%2 = B%2) (cop : B.Coprime ((3^q-1)/2))
    (hk : k%6 = 1)
    (all : ∀ c : ℤ, ∃ ds : List ℤ, (∀ d ∈ ds, d = 0 ∨ d = 1 ∨ d = -(k:ℤ)) ∧
      ds.foldr (fun d a => d+3*a) 0 = c)
    (mod : A ≡ k*B [MOD (3^q-1)/2]) : False := by
  have m := repunit q
  have big := Nat.pow_le_pow_right (by decide : 0 < 3) q2
  norm_num at big
  have bp : 0 < B := by
    by_contra! h
    rw [show B = 0 by omega,Nat.coprime_zero_left] at cop
    omega
  apply no_block hk all w a b bp
  have o : Odd ((3^q-1)/2) := by
    rw [Nat.odd_iff]
    obtain ⟨j,hj⟩ := hq.odd_of_ne_two q2.ne'
    have e : 3^q ≡ 3 [MOD 4] := by
      rw [hj,pow_succ,pow_mul]
      simpa using ((show 3^2 ≡ 1 [MOD 4] by decide).pow j).mul_right 3
    change 3^q%4 = 3%4 at e
    omega
  have two : A ≡ k*B [MOD 2] := by
    show A%2 = k*B%2
    rw [Nat.mul_mod, show k%2 = 1 by omega,one_mul,Nat.mod_mod,par]
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr o)).mp ⟨two,mod⟩
  rwa [show 2*((3^q-1)/2) = 3^q-1 by omega] at both

lemma forbidden {q K : ℕ} (hq : Nat.Prime q) (big : 3^54 ≤ q)
    (A B : (Fin q → Fin 3) → ℕ)
    (hA : ∀ w, A w = ∑ i : Fin q, if w i = 1 then 3^i.val else 0)
    (hB : ∀ w, B w = ∑ i : Fin q, if w i = 2 then 3^i.val else 0)
    (W : Finset (Fin q → Fin 3))
    (hw : W = univ.filter fun w => 0 < A w ∧ A w%2 = B w%2 ∧
      (B w).Coprime ((3^q-1)/2))
    (bound : (∑ u ∈ W, (W.filter fun v => A v*B u = A u*B v).card) +
      (∑ u ∈ W, (W.filter fun v => A v*B u ≠ A u*B v ∧
        A v*B u ≡ A u*B v [MOD (3^q-1)/2]).card) ≤ K*q*3^q) :
    let M := (3^q-1)/2
    ∃ F : Finset ℕ, F ⊆ range M ∧ M ≤ 324*K*q*F.card ∧
      ∀ k : ℕ, (1 ≤ k ∧ k%6 = 1 ∧
        ∀ c : ℤ, ∃ ds : List ℤ, (∀ d ∈ ds, d = 0 ∨ d = 1 ∨ d = -(k:ℤ)) ∧
          ds.foldr (fun d a => d+3*a) 0 = c) → k%M ∉ F := by
  classical
  intro M
  have large := Nat.pow_le_pow_right (by decide : 0 < 3) hq.two_le
  norm_num at large
  have mpos : 0 < M := by unfold M;omega
  have info : ∀ w ∈ W, 0 < A w ∧ A w%2 = B w%2 ∧ (B w).Coprime M := by
    rw [hw];exact fun _ h => (mem_filter.mp h).2
  choose! f lt eq using (fun w h => residue_sol mpos (info w h).2.2 (A w))
  have congr (u v) (hu : u ∈ W) (hv : v ∈ W) (same : f v = f u) :
      A v*B u ≡ A u*B v [MOD M] := by
    apply ((eq v hv).mul_right (B u)).trans
    rw [same,mul_assoc,mul_comm (B v),← mul_assoc]
    exact ((eq u hu).mul_right (B v)).symm
  refine ⟨W.image f,?_,?_,?_⟩
  · intro r hr
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (lt v hv)
  · have en : (∑ u ∈ W, (W.filter fun v => f v = f u).card) ≤ K*q*3^q := by
      refine le_trans ?_ bound
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro u hu
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro v hv
      obtain ⟨hv,e⟩ := mem_filter.mp hv
      by_cases same : A v*B u = A u*B v
      · exact mem_union_left _ (mem_filter.mpr ⟨hv,same⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv,same,congr u v hu hv e⟩)
    have size : 3^q ≤ 18*W.card := by rw [hw];exact word_count hq big A B hA hB
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^q by positivity)
    calc
      _ ≤ 3^q*3^q := Nat.mul_le_mul_right _ (by unfold M;omega)
      _ ≤ (18*W.card)^2 := by rw [sq];exact Nat.mul_le_mul size size
      _ = 324*W.card^2 := by ring
      _ ≤ 324*((W.image f).card*(K*q*3^q)) :=
        Nat.mul_le_mul_left _ ((support W f).trans (Nat.mul_le_mul_left _ en))
      _ = _ := by ring
  · rintro k ⟨_,hk,all⟩ hit
    obtain ⟨w,hw',e⟩ := mem_image.mp hit
    obtain ⟨_,par,co⟩ := info w hw'
    apply exclusion hq (by omega) w (hA w) (hB w) par co hk all
    have em : f w ≡ k [MOD M] := by rw [e];exact Nat.mod_mod _ _
    exact (eq w hw').trans (em.mul_right _)

/- The open estimates concern ordinary and modular coincidences
of ratios. Averages are weighted by the reciprocal of the period.
All the counts in the hypotheses are finite and explicit. -/
def H1 : Prop :=
  let A := fun (q : ℕ) (w : Fin q → Fin 3) => ∑ i : Fin q, if w i = 1 then (3:ℕ)^i.val else 0
  let B := fun (q : ℕ) (w : Fin q → Fin 3) => ∑ i : Fin q, if w i = 2 then (3:ℕ)^i.val else 0
  let W := fun q : ℕ => univ.filter fun w : Fin q → Fin 3 =>
    0 < A q w ∧ A q w%2 = B q w%2 ∧ (B q w).Coprime ((3^q-1)/2)
  let E := fun q : ℕ => ∑ u ∈ W q, ((W q).filter fun v => A q v*B q u = A q u*B q v).card
  ∃ C : ℕ, ∀ N : ℕ,
    let I := (range N).filter fun q => Nat.Prime q ∧ 3^54 ≤ q
    (∑ q ∈ I, (E q : ℝ) / ((q:ℝ)^2 * 3^q)) ≤ (C:ℝ)*(∑ q ∈ I, 1/(q:ℝ))

def H2 : Prop :=
  let A := fun (q : ℕ) (w : Fin q → Fin 3) => ∑ i : Fin q, if w i = 1 then (3:ℕ)^i.val else 0
  let B := fun (q : ℕ) (w : Fin q → Fin 3) => ∑ i : Fin q, if w i = 2 then (3:ℕ)^i.val else 0
  let W := fun q : ℕ => univ.filter fun w : Fin q → Fin 3 =>
    0 < A q w ∧ A q w%2 = B q w%2 ∧ (B q w).Coprime ((3^q-1)/2)
  let F := fun q : ℕ => ∑ u ∈ W q, ((W q).filter fun v => A q v*B q u ≠ A q u*B q v ∧
    A q v*B q u ≡ A q u*B q v [MOD (3^q-1)/2]).card
  ∃ C : ℕ, ∀ N : ℕ,
    let I := (range N).filter fun q => Nat.Prime q ∧ 3^54 ≤ q
    (∑ q ∈ I, (F q : ℝ) / ((q:ℝ)^2 * 3^q)) ≤ (C:ℝ)*(∑ q ∈ I, 1/(q:ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a110081_R2.H2 := by
  classical
  intro h₁ h₂
  let A := fun (q : ℕ) (w : Fin q → Fin 3) => ∑ i : Fin q, if w i = 1 then (3:ℕ)^i.val else 0
  let B := fun (q : ℕ) (w : Fin q → Fin 3) => ∑ i : Fin q, if w i = 2 then (3:ℕ)^i.val else 0
  let W := fun q : ℕ => univ.filter fun w : Fin q → Fin 3 =>
    0 < A q w ∧ A q w%2 = B q w%2 ∧ (B q w).Coprime ((3^q-1)/2)
  let E := fun q : ℕ => ∑ u ∈ W q, ((W q).filter fun v => A q v*B q u = A q u*B q v).card
  let F := fun q : ℕ => ∑ u ∈ W q, ((W q).filter fun v => A q v*B q u ≠ A q u*B q v ∧
    A q v*B q u ≡ A q u*B q v [MOD (3^q-1)/2]).card
  obtain ⟨C,a⟩ := h₁
  obtain ⟨D,b⟩ := h₂
  obtain ⟨K,hk,div⟩ := abundant E F C D a b
  unfold OMA.R_oeis_a110081_R2.H2
  apply sieve _ (324*K) (by positivity)
    (fun q => 3^54 ≤ q ∧ E q + F q ≤ K*q*3^q) div
  intro q hq good
  exact forbidden hq good.1 (A q) (B q) (fun _ => rfl) (fun _ => rfl) (W q) rfl good.2

end OMA.R_oeis_a110081_R2_H2_R1
