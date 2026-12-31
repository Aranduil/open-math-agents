import OMAStatements.S_oeis_a257347
-- Credit: @PythonProgrammer77
-- Source: OEIS A257347 and A257329.
-- Inspired by the moment argument of @IvanTrendafilov and the neighborhood
-- criterion of @AllInStride in the notes on A257347.
namespace OMA.R_oeis_a257347_R2
open OMA.S_oeis_a257347 Finset

lemma arm_unique (s r t u : ℕ) (hs : s < 4) (ht : t < 4)
    (he : armCell s r = armCell t u) : s = t ∧ r = u := by
  have hr := Nat.sqrt_le r
  have hu := Nat.sqrt_le u
  have hr' := Nat.lt_succ_sqrt r
  have hu' := Nat.lt_succ_sqrt u
  rw [Nat.succ_mul, Nat.mul_succ] at hr' hu'
  simp only [armCell, pow_two] at he
  by_cases h : r.sqrt = u.sqrt
  · rw [h] at he hr hr'
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  · split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega

lemma different : Function.Injective pos := by
  intro i j he
  obtain ⟨a,b⟩ := arm_unique _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) he
  omega

lemma degree (I : Finset ℕ) (v : ℕ) (h : ∀ j ∈ I, Adj (pos j) (pos v)) :
    I.card ≤ 8 := by
  let A : Finset (ℤ × ℤ) := {(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)}
  let f : ℕ → ℤ × ℤ := fun j => pos j - pos v
  have m : Set.MapsTo f ↑I ↑A := by
    intro j hj
    have a := h j hj
    unfold Adj at a
    change ((pos j).1 - (pos v).1, (pos j).2 - (pos v).2) ∈ A
    simp only [A, mem_insert, mem_singleton, Prod.mk.injEq]
    rw [max_def] at a
    split at a <;> omega
  have u : Function.Injective f := fun _ _ e => different (sub_left_inj.mp e)
  exact (card_le_card_of_injOn f m u.injOn).trans (by decide)

lemma symmAdj {x y : ℤ × ℤ} (h : Adj x y) : Adj y x := by
  unfold Adj at *
  omega

lemma lengthTab (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

lemma priorGet (n j : ℕ) (hj : j < n) : (tab n).getD j 0 = next (tab j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tab]
    by_cases h : j < n
    · rw [List.getD_append _ _ _ _ (by rwa [lengthTab])]
      exact ih h
    · have : j = n := by omega
      subst j
      rw [List.getD_append_right _ _ _ _ (by rw [lengthTab]), lengthTab, Nat.sub_self]
      rfl

lemma used (n d : ℕ) : d ∈ tab n ↔ ∃ j < n, next (tab j) = d := by
  induction n with
  | zero => simp [tab]
  | succ n ih => rw [Nat.exists_lt_succ_right]; simp [tab, ih, eq_comm]

lemma rule (i : ℕ) :
    IsLeast {d : ℕ | 2 ≤ d ∧ (∀ j < i, next (tab j) ≠ d) ∧
      ∀ j < i, Adj (pos j) (pos i) → Nat.Coprime d (next (tab j))}
      (next (tab i)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have e : next (tab i) = sInf {d : ℕ | 2 ≤ d ∧ (∀ j < i, next (tab j) ≠ d) ∧
        ∀ j < i, Adj (pos j) (pos i) → Nat.Coprime d (next (tab j))} := by
      rw [next]
      congr 1
      ext d
      simp only [Set.mem_ofPred_eq, lengthTab, used, not_exists, not_and]
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      exact forall_congr' fun j => forall_congr' fun hj => by rw [priorGet _ _ hj]
    let H := ∑ j ∈ range i, next (tab j)
    obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (H+1)
    have lt (j : ℕ) (hj : j < i) : next (tab j) < p :=
      lt_of_le_of_lt (single_le_sum (f := fun k => next (tab k)) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr hj)) hp
    rw [e]
    refine ⟨Nat.sInf_mem ⟨p,pr.two_le,fun j hj => (lt j hj).ne,?_⟩,fun _ h => Nat.sInf_le h⟩
    intro j hj _
    apply pr.coprime_iff_not_dvd.mpr
    exact fun h => (lt j hj).not_ge (Nat.le_of_dvd (by have := (ih j hj).1.1; omega) h)

lemma unique : Function.Injective (fun j => next (tab j)) := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact ((rule j).1.2.1 i h he).elim
  · exact h
  · exact ((rule i).1.2.1 j h he.symm).elim
/-- A uniform remainder for the count of integers avoiding a list of primes. -/
lemma deviation (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (x : ℕ) :
    |((#((Icc 1 x).filter fun j => ∀ p ∈ S, ¬p ∣ j) : ℕ) : ℝ) -
      x * ∏ p ∈ S, (1 - 1/(p:ℝ))| ≤ (2:ℝ)^S.card - 1 := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [Nat.card_Icc]
  | @insert p S hp ih =>
    have pr := hs p (mem_insert_self _ _)
    have pp := pr.pos
    have ps : ∀ q ∈ S, Nat.Prime q := fun q h => hs q (mem_insert_of_mem h)
    let good := fun n => (Icc 1 n).filter fun j => ∀ q ∈ S, ¬q ∣ j
    have bij : #((good x).filter (fun j => p ∣ j)) = #(good (x/p)) := by
      apply card_bij' (fun j _ => j/p) (fun j _ => j*p)
      · intro j hj
        obtain ⟨hj,d⟩ := mem_filter.mp hj
        obtain ⟨h,g⟩ := mem_filter.mp hj
        obtain ⟨lo,hi⟩ := mem_Icc.mp h
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le pp).2 ?_,Nat.div_le_div_right hi⟩,
          fun q hq dq => g q hq (dvd_trans dq (Nat.div_dvd_of_dvd d))⟩
        rw [one_mul]
        exact Nat.le_of_dvd lo d
      · intro j hj
        obtain ⟨h,g⟩ := mem_filter.mp hj
        obtain ⟨lo,hi⟩ := mem_Icc.mp h
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos lo pp,
          (Nat.le_div_iff_mul_le pp).1 hi⟩,?_⟩,dvd_mul_left _ _⟩
        intro q hq d
        rcases (ps q hq).dvd_mul.mp d with a | a
        · exact g q hq a
        · exact hp (((Nat.prime_dvd_prime_iff_eq (ps q hq) pr).mp a) ▸ hq)
      · intro j hj
        exact Nat.div_mul_cancel (mem_filter.mp hj).2
      · intro j _
        exact Nat.mul_div_cancel _ pp
    have eq : ((Icc 1 x).filter fun j => ∀ q ∈ insert p S, ¬q ∣ j) =
        (good x).filter fun j => ¬p ∣ j := by
      ext j
      simp only [mem_filter,good,forall_mem_insert]
      tauto
    rw [eq, prod_insert hp, card_insert_of_notMem hp, pow_succ]
    have card := card_filter_add_card_filter_not (s := good x) fun j => p ∣ j
    rw [bij] at card
    have add : ((#((good x).filter fun j => ¬p ∣ j)):ℝ) =
        (#(good x):ℝ) - #(good (x/p)) := by
      rw [eq_sub_iff_add_eq,add_comm]
      exact_mod_cast card
    rw [add]
    let b := ∏ q ∈ S, (1-1/(q:ℝ))
    have hp' : (0:ℝ) < p := by exact_mod_cast pp
    have nonneg (q : ℕ) (hq : q ∈ S) : 0 ≤ 1 - 1/(q:ℝ) := by
      have hh : (1:ℝ) ≤ q := by exact_mod_cast (ps q hq).pos
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hh |>.trans (by norm_num))
    have h0 : 0 ≤ b := prod_nonneg nonneg
    have h1 : b ≤ 1 := prod_le_one nonneg (fun q hq => sub_le_self _ (by positivity))
    have low : (↑(x/p):ℝ) ≤ x/(p:ℝ) :=
      (le_div_iff₀ hp').mpr (by exact_mod_cast Nat.div_mul_le_self x p)
    have up : (x:ℝ)/p ≤ (↑(x/p):ℝ)+1 := by
      apply (div_le_iff₀ hp').mpr
      exact_mod_cast (Nat.div_lt_iff_lt_mul pp).mp (Nat.lt_succ_self (x/p)) |>.le
    have iw := abs_le.mp (ih ps x)
    have id := abs_le.mp (ih ps (x/p))
    change -_ ≤ ((#(good x):ℝ) - x * b) ∧ _ at iw
    change -_ ≤ ((#(good (x/p)):ℝ) - ↑(x/p) * b) ∧ _ at id
    have c : 0 ≤ ((x:ℝ)/p - ↑(x/p)) * b := mul_nonneg (sub_nonneg.mpr low) h0
    have d : ((x:ℝ)/p - ↑(x/p)) * b ≤ 1 := mul_le_one₀ (by linarith) h0 h1
    change |(#(good x):ℝ) - #(good (x/p)) - x * ((1-1/(p:ℝ)) * b)| ≤ _
    simp only [div_eq_mul_inv] at c d ⊢
    apply abs_le.mpr
    constructor <;> linarith only [iw.1,iw.2,id.1,id.2,c,d]
/-- Sum of a multiplicative weight over an interval. Extra factors are charged
at the multiples of a prime, dividing the cost of each by that prime. -/
lemma meanWeight (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (x : ℕ) :
    (∑ j ∈ Icc 1 x, ∏ p ∈ S, (if p ∣ j then 1 + (256:ℝ)/p else 1)) ≤
     x * ∏ p ∈ S, (1 + (256:ℝ)/p/p) := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [Nat.card_Icc]
  | @insert p S hp ih =>
    have pr := hs p (mem_insert_self _ _)
    have pp := pr.pos
    have ps : ∀ q ∈ S, Nat.Prime q := fun q h => hs q (mem_insert_of_mem h)
    let g := fun j : ℕ => ∏ q ∈ S, (if q ∣ j then 1 + (256:ℝ)/q else 1)
    let B := ∏ q ∈ S, (1 + (256:ℝ)/q/q)
    have eq : (∑ j ∈ Icc 1 x with p ∣ j, g j) = ∑ j ∈ Icc 1 (x/p), g j := by
      symm
      apply sum_bij' (fun j _ => j*p) (fun j _ => j/p)
      · intro j hj
        obtain ⟨lo,hi⟩ := mem_Icc.mp hj
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos lo pp, (Nat.le_div_iff_mul_le pp).1 hi⟩,
          dvd_mul_left _ _⟩
      · intro j hj
        obtain ⟨h,d⟩ := mem_filter.mp hj
        obtain ⟨lo,hi⟩ := mem_Icc.mp h
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le pp).mpr (by rw [one_mul]; exact Nat.le_of_dvd lo d),
          Nat.div_le_div_right hi⟩
      · exact fun j _ => Nat.mul_div_cancel _ pp
      · exact fun j h => Nat.div_mul_cancel (mem_filter.mp h).2
      · intro j _
        apply prod_congr rfl
        intro q hq
        have d : ¬q ∣ p := fun e =>
          hp (((Nat.prime_dvd_prime_iff_eq (ps q hq) pr).mp e) ▸ hq)
        simp only [(ps q hq).dvd_mul,d,or_false]
    have B0 : 0 ≤ B := prod_nonneg fun _ _ => by positivity
    have pp' : (0:ℝ) < p := by exact_mod_cast pp
    have low : (↑(x/p):ℝ) ≤ x/(p:ℝ) :=
      (le_div_iff₀ pp').mpr (by exact_mod_cast Nat.div_mul_le_self x p)
    rw [prod_insert hp]
    calc
      _ = (∑ j ∈ Icc 1 x, g j) + (256:ℝ)/p * ∑ j ∈ Icc 1 x with p ∣ j, g j := by
        rw [sum_filter,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        rw [prod_insert hp]
        change _ * g j = _
        split <;> ring
      _ ≤ x * B + (256:ℝ)/p * (x/(p:ℝ)*B) := by
        rw [eq]
        exact add_le_add (ih ps x) (mul_le_mul_of_nonneg_left
          ((ih ps (x/p)).trans (mul_le_mul_of_nonneg_right low B0)) (by positivity))
      _ = _ := by change _ = (x:ℝ) * ((1+256/p/p)*B); ring
lemma eulerCost (x : ℕ) :
    (∏ p ∈ Icc 513 (x+512), (1 + (256:ℝ)/p/p)) ≤ 2 - 512/(x+512:ℝ) := by
  induction x with
  | zero => norm_num
  | succ x ih =>
    rw [show x.succ + 512 = x + 512 + 1 by omega, show Icc 513 (x+512+1) = insert (x+512+1) (Icc 513 (x+512)) by
        ext p; simp only [mem_insert, mem_Icc]; omega,
      prod_insert (by simp)]
    push_cast
    have xpos : 0 < (x:ℝ)+512 := by positivity
    have kpos : 0 < (x:ℝ)+512+1 := by positivity
    apply (mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+256/((x:ℝ)+512+1)/((x:ℝ)+512+1) by
      positivity)).trans
    field_simp
    linarith

lemma budget (x : ℕ) :
    (∑ j ∈ Icc 1 x, ∏ p ∈ j.primeFactors with 512 < p, (1 + (256:ℝ)/p)) ≤ 2 * x := by
  let S := (Icc 513 (x+512)).filter Nat.Prime
  have P : ∀ p ∈ S, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have sub : (∏ p ∈ S, (1 + (256:ℝ)/p/p)) ≤ 2 :=
    (prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))).trans
        ((eulerCost x).trans (sub_le_self _ (by positivity)))
  calc
    _ = ∑ j ∈ Icc 1 x, ∏ p ∈ S, (if p ∣ j then 1 + (256:ℝ)/p else 1) := by
      apply sum_congr rfl
      intro j hj
      rw [← prod_filter]
      apply prod_congr _ (fun _ _ => rfl)
      ext p
      simp only [mem_filter, S, mem_Icc, Nat.mem_primeFactors]
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      exact ⟨fun ⟨⟨pr,d,_⟩,h⟩ => ⟨⟨⟨h,(Nat.le_of_dvd lo d).trans (by omega)⟩,pr⟩,d⟩,
        fun ⟨⟨⟨h,_⟩,pr⟩,d⟩ => ⟨⟨pr,d,by omega⟩,h⟩⟩
    _ ≤ _ := (meanWeight S P x).trans ((mul_le_mul_of_nonneg_left sub (by positivity : 0 ≤ (x:ℝ))).trans_eq
      (mul_comm _ _))
lemma repay {p : ℕ} (hp : 512 < p) :
    ((1-1/(p:ℝ))⁻¹)^128 ≤ 1 + 256/(p:ℝ) := by
  have h : (512:ℝ) < p := by exact_mod_cast hp
  have t : (0:ℝ) < p := by linarith
  have k : 0 < 1-1/(p:ℝ) := by rw [sub_pos, div_lt_iff₀ t]; linarith
  have b : 1 - 128/(p:ℝ) ≤ (1-1/(p:ℝ))^128 := by
    have h1 := one_add_mul_le_pow (a := -(1/(p:ℝ))) (by linarith) 128
    rw [show (1:ℝ)-128/p = 1 + ((128:ℕ):ℝ) * -(1/p) by push_cast; ring,
      show (1:ℝ)-1/p = 1 + -(1/p) by ring]
    exact h1
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity),mul_comm (1+_)]
  calc
    (1:ℝ) ≤ (1-128/p)*(1+256/p) := by field_simp; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)

lemma singleRatio {p : ℕ} (hp : p.Prime) :
    1 ≤ (1-1/(p:ℝ))⁻¹ ∧ (1-1/(p:ℝ))⁻¹ ≤ 2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have t : (0:ℝ) < p := by linarith
  have k : 0 < 1-1/(p:ℝ) := by rw [sub_pos, div_lt_iff₀ t]; linarith
  rw [← one_div,le_div_iff₀ k, div_le_iff₀ k]
  constructor <;> field_simp <;> linarith

lemma smallPrimes (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S with p ≤ 512, (1-1/(p:ℝ))⁻¹) ≤ 12 := by
  let A := (range 513).filter Nat.Prime
  have bound : (∏ p ∈ A, p) ≤ 12 * ∏ p ∈ A, (p-1) := by
    unfold A
    decide +kernel
  have pos (p : ℕ) (hp : p ∈ A) : 2 ≤ p := (mem_filter.mp hp).2.two_le
  have pos' (p : ℕ) (hp : p ∈ A) : 0 < ((p-1:ℕ):ℝ) := by
    exact_mod_cast (show 0 < p-1 by have := pos p hp; omega)
  have u : (S.filter fun p => p ≤ 512) ⊆ A := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hs p h⟩
  apply (prod_le_prod_of_subset_of_one_le u
    (fun p hp => zero_le_one.trans (singleRatio (hs p (mem_filter.mp hp).1)).1)
    (fun p hp _ => (singleRatio (mem_filter.mp hp).2).1)).trans
  clear_value A
  have eq : (∏ p ∈ A, (1-1/(p:ℝ))⁻¹) = (∏ p ∈ A, (p:ℝ)) / ∏ p ∈ A, ((p-1:ℕ):ℝ) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have h : 1 ≤ p := by have := pos p hp; omega
    have hn : (p:ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [Nat.cast_sub h,Nat.cast_one,  show (1-1/(p:ℝ)) = (p-1)/p by rw [sub_div, div_self hn], inv_div]
  rw [eq,div_le_iff₀ (prod_pos pos')]
  have hb : ((∏ p ∈ A, p : ℕ) : ℝ) ≤ ((12 * ∏ p ∈ A, (p-1) : ℕ) : ℝ) := Nat.cast_le.mpr bound
  simp only [Nat.cast_mul,Nat.cast_prod,Nat.cast_ofNat] at hb
  exact hb
lemma errorConstant :
    ∃ C : ℕ, ∀ (S : Finset ℕ), 0 ∉ S → C > 0 ∧
      (4 ^ S.card : ℕ)^16 ≤ C * ∏ p ∈ S, p := by
  let B := (4:ℕ)^16
  have h : 0 < B := by unfold B; positivity
  refine ⟨B^B, fun S hz => ⟨pow_pos h _,?_⟩⟩
  rw [← pow_mul, mul_comm S.card, pow_mul]
  change B ^ S.card ≤ _
  calc
    _ = ∏ _p ∈ S, B := by simp
    _ ≤ ∏ p ∈ S, ((if p < B then B else 1) * p) := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      by_cases hp' : p < B
      · rw [if_pos hp']
        exact Nat.le_mul_of_pos_right B (Nat.pos_of_ne_zero fun e => hz (e ▸ hp))
      · rw [if_neg hp',one_mul]
        omega
    _ ≤ _ := by
      rw [prod_mul_distrib,← prod_filter,prod_const]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right h
      exact (card_le_card (show S.filter (· < B) ⊆ range B from
        fun _ hp => mem_range.mpr (mem_filter.mp hp).2)).trans (by simp)
lemma errorAt (L : ℕ) :
    ∃ N : ℕ, ∀ (x m : ℕ), N ≤ x → 0 < m → m ≤ (L*x)^8 →
    8 * (4:ℝ)^m.primeFactors.card ≤ x := by
  obtain ⟨C,hC⟩ := errorConstant
  refine ⟨8^16 * C * L^8 + 1, ?_⟩
  intro x m hx hm ub
  have key := (hC m.primeFactors (by simp)).2
  have m1 := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have h : 8 * (4:ℕ)^m.primeFactors.card ≤ x := by
    apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
    rw [mul_pow]
    calc
      _ ≤ 8^16 * (C * (L*x)^8) :=
        Nat.mul_le_mul_left _ (key.trans (Nat.mul_le_mul_left _ (m1.trans ub)))
      _ = (8^16 * C * L^8) * x^8 := by ring
      _ ≤ x^8 * x^8 := Nat.mul_le_mul_right _ (le_trans (Nat.le_of_succ_le hx)
        (le_self_pow₀ (by omega) (by decide : 8 ≠ 0)))
      _ = x^16 := (pow_add x 8 8).symm
  exact_mod_cast h
open scoped Classical

lemma earlierProduct (J : Finset ℕ) : 0 < ∏ j ∈ J, next (tab j) :=
  prod_pos fun j _ => lt_of_lt_of_le (by decide : 0 < 2) (rule j).1.1

/-- Every eligible multiple up to the chosen label has appeared, apart from 1. -/
lemma charge (i m x : ℕ) (hm : 0 < m) (hx : m*x ≤ next (tab i))
    (eligible : ∀ j < i, Adj (pos j) (pos i) → Nat.Coprime m (next (tab j))) :
    let P := ∏ j ∈ range i with Adj (pos j) (pos i), next (tab j) ;
    #((Icc 1 x).filter fun d => ∀ p ∈ P.primeFactors, ¬ p ∣ d) ≤
      #((range (i+1)).filter fun j => m ∣ next (tab j)) + 1 := by
  classical
  intro P
  let J := (range i).filter fun j => Adj (pos j) (pos i)
  let I := (range (i+1)).filter fun j => m ∣ next (tab j)
  have h : Set.MapsTo (fun d => m*d)
      ↑((Icc 1 x).filter fun d => ∀ p ∈ P.primeFactors, ¬ p ∣ d)
      ↑(insert 1 (I.image fun j => next (tab j))) := by
    intro d hd
    obtain ⟨h,g⟩ := mem_filter.mp hd
    obtain ⟨lo,hi⟩ := mem_Icc.mp h
    have hd1 := Nat.mul_pos hm lo
    by_cases e : m*d = 1
    · exact mem_insert.mpr (Or.inl e)
    have ed : ∃ j ≤ i, next (tab j) = m*d := by
      by_cases u : ∃ j < i, next (tab j) = m*d
      · obtain ⟨j,hj,ej⟩ := u
        exact ⟨j,hj.le,ej⟩
      have a : next (tab i) ≤ m*d := by
        apply (rule i).2
        refine ⟨by omega,fun j hj eq => u ⟨j,hj,eq⟩,?_⟩
        intro j hj near
        apply (eligible j hj near).mul_left
        apply Nat.coprime_of_dvd
        intro p hp dv dp
        have pdiv : p ∣ P := dvd_trans dp (dvd_prod_of_mem (fun j => next (tab j))
           (show j ∈ J from mem_filter.mpr ⟨mem_range.mpr hj,near⟩))
        exact g p (Nat.mem_primeFactors.mpr ⟨hp,pdiv,(earlierProduct J).ne'⟩) dv
      exact ⟨i,le_rfl,le_antisymm a ((Nat.mul_le_mul_left _ hi).trans hx)⟩
    obtain ⟨j,hj,ej⟩ := ed
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨j,mem_filter.mpr
      ⟨mem_range.mpr (by omega),by rw [ej]; exact dvd_mul_right _ _⟩,ej⟩))
  have inj : Function.Injective (fun d => m*d) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hm e
  exact (card_le_card_of_injOn _ h inj.injOn).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))

lemma joinCost (A B : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ A ∪ B, 1 ≤ f p) :
    (∏ p ∈ A ∪ B, f p) ≤ (∏ p ∈ A, f p) * ∏ p ∈ B, f p := by
  rw [← prod_union_inter]
  exact le_mul_of_one_le_right (prod_nonneg fun p hp => zero_le_one.trans (hf p hp))
    (one_le_prod (fun p hp => hf p (mem_union_left _ (mem_inter.mp hp).1)))

lemma combined (J : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p : ℕ, p.Prime → 1 ≤ f p) :
    (∏ p ∈ (∏ j ∈ J, next (tab j)).primeFactors, f p) ≤
    ∏ j ∈ J, ∏ p ∈ (next (tab j)).primeFactors, f p := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    have h := (rule j).1.1
    rw [prod_insert hj,prod_insert hj,Nat.primeFactors_mul (by omega) (earlierProduct J).ne']
    apply (joinCost _ _ _ ?_).trans
    · exact mul_le_mul_of_nonneg_left ih (prod_nonneg fun p hp =>
        zero_le_one.trans (hf p (Nat.mem_primeFactors.mp hp).1))
    · intro p hp
      rcases mem_union.mp hp with a | a <;> exact hf p (Nat.mem_primeFactors.mp a).1

lemma localCost (J : Finset ℕ) (hJ : J.card ≤ 8)
    (b : ℝ) (hb : 1 ≤ b)
    (small : ∀ j ∈ J, (∏ p ∈ (next (tab j)).primeFactors with 512 < p,
      (1 + (256:ℝ)/p)) ≤ b^16) :
    (∏ p ∈ (∏ j ∈ J, next (tab j)).primeFactors, (1 - 1/(p:ℝ))⁻¹) ≤ 12*b := by
  let S := (∏ j ∈ J, next (tab j)).primeFactors
  let f := fun p : ℕ => if 512 < p then (1 - 1/(p:ℝ))⁻¹ else 1
  have hf (p : ℕ) (hp : p.Prime) : 1 ≤ f p := by
    unfold f
    split
    · exact (singleRatio hp).1
    · exact le_rfl
  have small' (j : ℕ) (hj : j ∈ J) :
      (∏ p ∈ (next (tab j)).primeFactors, f p)^128 ≤ b^16 := by
    unfold f
    rw [← prod_filter,← prod_pow]
    refine (prod_le_prod ?_ ?_).trans (small j hj)
    · exact fun p hp => by positivity
    · exact fun p hp => repay (mem_filter.mp hp).2
  have hc : (∏ p ∈ S, f p) ≤ b := by
    apply (combined J f hf).trans
    apply le_of_pow_le_pow_left₀ (by decide : 128 ≠ 0) (by linarith : 0 ≤ b)
    rw [← prod_pow]
    calc
      _ ≤ (∏ _j ∈ J, b^16) := prod_le_prod (fun _ _ => by positivity) small'
      _ = b^(16*J.card) := by rw [prod_const,pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hb (by omega)
  have ps : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Nat.mem_primeFactors.mp hp).1
  change (∏ p ∈ S, (1-1/(p:ℝ))⁻¹) ≤ _
  rw [← prod_filter_mul_prod_filter_not S (· ≤ 512)]
  simp only [not_le]
  unfold f at hc
  rw [← prod_filter] at hc
  exact mul_le_mul (smallPrimes _ ps) hc
    (prod_nonneg fun p hp => zero_le_one.trans (singleRatio (ps p (mem_filter.mp hp).1)).1)
    (by norm_num)
lemma estimate (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (x : ℕ) (H b : ℝ)
    (h : ((#((Icc 1 x).filter fun d => ∀ p ∈ S, ¬p ∣ d)):ℝ) ≤ H)
    (hb : 0 ≤ H) (hcost : (∏ p ∈ S, (1-1/(p:ℝ))⁻¹) ≤ 12*b)
    (he : 8*(4:ℝ)^S.card ≤ x) : (x:ℝ) ≤ 16*b*H := by
  let D := ∏ p ∈ S, (1-1/(p:ℝ))
  have hD : 0 < D := by
    refine prod_pos fun p hp => ?_
    have hh : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
    rw [sub_pos, div_lt_iff₀ (by linarith : 0 < (p:ℝ))]
    linarith
  have h1 : (x:ℝ)*D ≤ H + 2^S.card := by
    have e := (abs_le.mp (deviation S hs x)).1
    unfold D
    linarith only [e,h]
  have h2 : D⁻¹ ≤ 2^S.card := by
    unfold D
    rw [← prod_inv_distrib]
    apply (prod_le_prod (fun p hp => zero_le_one.trans (singleRatio (hs p hp)).1)
      (fun p hp => (singleRatio (hs p hp)).2)).trans
    simp
  rw [prod_inv_distrib] at hcost
  change D⁻¹ ≤ _ at hcost
  have u : (x:ℝ) ≤ 12*b*H + 4^S.card := by
    apply (show (x:ℝ) = ((x:ℝ)*D) * D⁻¹ from by field_simp).le.trans
    apply (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hD.le)).trans
    rw [add_mul, mul_comm H, show (4:ℝ) = 2*2 by norm_num,mul_pow]
    exact add_le_add (mul_le_mul_of_nonneg_right hcost hb)
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  linarith

lemma tollAt (L : ℕ) (hp : 0 < L) (N : ℕ) (hne : ∀ (x M : ℕ), N ≤ x → 0 < M → M ≤ (L*x)^8 →
    8 * (4:ℝ)^M.primeFactors.card ≤ x)
    (i m x : ℕ) (hm : 0 < m) (hx : m*x ≤ next (tab i)) (nx : N ≤ x) (xp : 0 < x)
    (eligible : ∀ j < i, Adj (pos j) (pos i) → Nat.Coprime m (next (tab j)))
    (b : ℝ) (hb : 1 ≤ b)
    (small : ∀ j < i, Adj (pos j) (pos i) → next (tab j) ≤ L*x ∧
      (∏ p ∈ (next (tab j)).primeFactors with 512 < p, (1 + (256:ℝ)/p)) ≤ b^16) :
    (x:ℝ) ≤ 16*b*(↑(#((range (i+1)).filter fun j => m ∣ next (tab j))) + 1) := by
  classical
  let J := (range i).filter fun j => Adj (pos j) (pos i)
  have e (j : ℕ) (hj : j ∈ J) := small j (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2
  have d : J.card ≤ 8 := degree J i (fun j hj => (mem_filter.mp hj).2)
  have bd : (∏ j ∈ J, next (tab j)) ≤ (L*x)^8 := by
    apply (prod_le_prod (fun _ _ => Nat.zero_le _) (fun j hj => (e j hj).1)).trans
    rw [prod_const]
    exact Nat.pow_le_pow_right (by positivity) d
  apply estimate _ (fun _ hp => (Nat.mem_primeFactors.mp hp).1) _ _ _ _
    (by positivity) (localCost J d b hb (fun j hj => (e j hj).2)) (hne _ _ nx (earlierProduct J) bd)
  exact_mod_cast charge i m x hm hx eligible

lemma coverCost (s t : Finset ℕ)
    (h : ∀ i ∈ s, ∃ j ∈ t, Adj (pos j) (pos i)) :
    s.card ≤ 8*t.card := by
  let V := fun j => s.filter fun i => Adj (pos j) (pos i)
  have inc : s ⊆ t.biUnion V := by
    intro i hi
    obtain ⟨j,hj,a⟩ := h i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,a⟩⟩
  calc
    _ ≤ _ := (card_le_card inc).trans card_biUnion_le
    _ ≤ ∑ _j ∈ t, 8 := sum_le_sum fun j _ =>
      degree _ j (fun i h => symmAdj (mem_filter.mp h).2)
    _ = _ := by simp [mul_comm]

lemma heavy (s : Finset ℕ) (x k : ℕ)
    (h : ∀ j ∈ s, next (tab j) ≤ x ∧
      (k:ℝ)^16 ≤ ∏ p ∈ (next (tab j)).primeFactors with 512 < p, (1 + (256:ℝ)/p)) :
    k^16*s.card ≤ 2*x := by
  let g := fun y : ℕ => ∏ p ∈ y.primeFactors with 512 < p, (1 + (256:ℝ)/p)
  have sub : (s.image fun j => next (tab j)) ⊆ Icc 1 x := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_Icc.mpr ⟨(by have := (rule i).1.1; omega),(h i hi).1⟩
  have key : (k:ℝ)^16*s.card ≤ 2*x := by
    calc
      _ = ∑ _j ∈ s, (k:ℝ)^16 := by simp [mul_comm]
      _ ≤ ∑ j ∈ s, g (next (tab j)) := sum_le_sum fun j hj => (h j hj).2
      _ = ∑ y ∈ s.image (fun j => next (tab j)), g y := (sum_image unique.injOn).symm
      _ ≤ ∑ y ∈ Icc 1 x, g y := sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
      _ ≤ _ := budget x
  exact_mod_cast key

/-- A large label forces a much larger predecessor, or one of a bounded
number of predecessors having large multiplicative weight. -/
lemma thinStep (N : ℕ) (hne : ∀ (x M : ℕ), N ≤ x → 0 < M → M ≤ (16*x)^8 →
    8 * (4:ℝ)^M.primeFactors.card ≤ x) (n k : ℕ) (hn : N ≤ n) (np : 0 < n) (kp : 0 < k) :
    let F := fun b : ℕ => #((range n).filter fun i => 32*b*n < next (tab i)) ;
    (16*k)^15 * F (16*k) ≤ 16384*n → k^15 * F k ≤ 16384*n := by
  intro F ih
  let x := 32*k*n
  let U := (range n).filter fun j => 32*(16*k)*n < next (tab j)
  let V := (range n).filter fun j => next (tab j) ≤ 16*x ∧
      (k:ℝ)^16 ≤ ∏ p ∈ (next (tab j)).primeFactors with 512 < p, (1 + (256:ℝ)/p)
  have nv : k^16 * V.card ≤ 2*(16*x) := heavy V _ k (fun j hj => (mem_filter.mp hj).2)
  have nx : n ≤ x := Nat.le_mul_of_pos_left _ (by omega)
  have step : F k ≤ 8 * (F (16*k) + V.card) := by
    apply le_trans (b := 8*(U∪V).card) _ (Nat.mul_le_mul_left _ (card_union_le U V))
    apply coverCost
    intro i hi
    obtain ⟨ri,ex⟩ := mem_filter.mp hi
    have il := mem_range.mp ri
    change x < next (tab i) at ex
    by_contra! h
    have sm (j : ℕ) (hj : j < i) (a : Adj (pos j) (pos i)) :
        next (tab j) ≤ 16*x ∧
        (∏ p ∈ (next (tab j)).primeFactors with 512 < p, (1 + (256:ℝ)/p)) ≤ (k:ℝ)^16 := by
      have no : j ∉ U∪V := fun mem => h j mem a
      have rj := mem_range.mpr (hj.trans il)
      have u : next (tab j) ≤ 16*x := by
        by_contra! he
        rw [show 16*x = 32*(16*k)*n by unfold x; ring] at he
        exact no (mem_union_left _ (mem_filter.mpr ⟨rj,he⟩))
      exact ⟨u,le_of_not_ge (fun d => no (mem_union_right _ (mem_filter.mpr ⟨rj,u,d⟩)))⟩
    have c := tollAt 16 (by decide) N hne i 1 x (by decide) (by simpa using ex.le)
      (hn.trans nx) (np.trans_le nx) (fun _ _ _ => Nat.coprime_one_left _) k
      (by exact_mod_cast kp) sm
    simp only [one_dvd,filter_true,card_range] at c
    have b : x ≤ 16*k*(i+1+1) := by exact_mod_cast c
    have pos := Nat.mul_pos (by decide : 0 < 16) kp
    have slight : n ≠ 1 := by
      intro e
      have hi0 : i = 0 := by omega
      have l : next (tab 0) ≤ 2 := (rule 0).2 ⟨le_rfl,by simp,by simp⟩
      rw [hi0] at ex
      unfold x at ex
      rw [e,mul_one] at ex
      omega
    have y := Nat.mul_lt_mul_of_pos_left (show i+1+1 < 2*n by omega) pos
    exact (lt_self_iff_false _).mp (lt_of_le_of_lt b (y.trans_eq (by unfold x; ring)))
  apply Nat.le_of_mul_le_mul_left _ kp
  have a := Nat.mul_le_mul_left (k^16) step
  have c := Nat.mul_le_mul_left k ih
  unfold x at nv
  have d := Nat.zero_le (k^16 * F (16*k))
  linarith only [a,c,nv,d]

lemma thin :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 0 < k →
    k^15 * #((range n).filter fun i => 32*k*n < next (tab i)) ≤ 16384*n := by
  obtain ⟨N,hN⟩ := errorAt 16
  refine ⟨N+1,?_⟩
  intro n hn k kp
  let y := (range n).sup fun i => next (tab i)
  generalize hd : y-k = d
  induction d using Nat.strong_induction_on generalizing k with
  | h d ih =>
    by_cases h : y ≤ k
    · have z : ((range n).filter fun i => 32*k*n < next (tab i)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨a,b⟩ := mem_filter.mp hi
        have e : next (tab i) ≤ y := le_sup (f := fun i => next (tab i)) a
        have p : 32*k ≤ 32*k*n := Nat.le_mul_of_pos_right _ (by omega)
        omega
      simp [z]
    · apply thinStep N hN n k (by omega) (by omega) kp
      exact ih (y-16*k) (by omega) _ (by omega) rfl
/-- Large primes have uniformly small upper density among the labels. -/
lemma rare :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ r p : ℕ, 0 < r → 10000*r^5 ≤ p →
    90*r^4 * #((range n).filter fun j => p ∣ next (tab j)) ≤ n := by
  obtain ⟨N,t⟩ := thin
  refine ⟨N,?_⟩
  intro n hn r p hr h
  have pp : 0 < p := lt_of_lt_of_le (by positivity) h
  let x := 32*(3*r)*n
  let I := (range n).filter fun j => p ∣ next (tab j)
  let B := I.filter fun j => next (tab j) ≤ x
  let T := (range n).filter fun j => x < next (tab j)
  have a : I.card ≤ B.card + T.card := by
    apply le_trans _ (card_union_le B T)
    apply card_le_card
    intro i hi
    by_cases e : next (tab i) ≤ x
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_of_not_ge e⟩)
  have b : B.card ≤ x/p := by
    have sub : Set.MapsTo (fun j => next (tab j) / p) ↑B ↑(Icc 1 (x/p)) := by
      intro j hj
      obtain ⟨hj,ej⟩ := mem_filter.mp hj
      have v : p ∣ next (tab j) := (mem_filter.mp hj).2
      have q := (rule j).1.1
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le pp).mpr (by rw [one_mul]; exact Nat.le_of_dvd (by omega) v),
        Nat.div_le_div_right ej⟩
    have inj : Set.InjOn (fun j => next (tab j) / p) ↑B := by
      intro i hi j hj eq
      apply unique
      have dv (a : ℕ) (ha : a ∈ B) : p ∣ next (tab a) := (mem_filter.mp (mem_filter.mp ha).1).2
      exact (Nat.mul_div_cancel' (dv i hi)).symm.trans
        ((congrArg (p * ·) eq).trans (Nat.mul_div_cancel' (dv j hj)))
    simpa [Nat.card_Icc] using card_le_card_of_injOn _ sub inj
  have ub := (Nat.mul_le_mul_left B.card h).trans ((Nat.le_div_iff_mul_le pp).mp b)
  have ub' : 10000*(r^4*B.card) ≤ 96*n := by
    apply Nat.le_of_mul_le_mul_left _ hr
    unfold x at ub
    linarith only [ub]
  have c : (3*r)^15*T.card ≤ 16384*n := t n hn (3*r) (by omega)
  have c' : 3^15*(r^4*T.card) ≤ 16384*n := by
    rw [mul_pow] at c
    rw [← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hr (by decide : 4 ≤ 15)))) c
  change 90*r^4*I.card ≤ n
  linarith only [ub',c',Nat.mul_le_mul_left (r^4) a]
/-- Every prime by itself leaves at least a ninth of all sites available. -/
lemma available (p n : ℕ) (pr : p.Prime) :
    n ≤ 9 * #((range n).filter fun i => ∀ j < i, Adj (pos j) (pos i) →
      ∀ q ∈ ({p} : Finset ℕ), ¬q ∣ next (tab j)) := by
  let E := fun i => ∀ j < i, Adj (pos j) (pos i) → ∀ q ∈ ({p} : Finset ℕ), ¬q ∣ next (tab j)
  let A := (range n).filter E
  have h : #((range n).filter fun i => ¬ E i) ≤ 8*A.card := by
    apply coverCost
    intro i hi
    obtain ⟨hi,u⟩ := mem_filter.mp hi
    unfold E at u
    push Not at u
    obtain ⟨j,hj,e,q,hq,d⟩ := u
    have eq := mem_singleton.mp hq
    subst q
    refine ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans (mem_range.mp hi)),?_⟩,e⟩
    intro l hl near r hr dr
    have eq := mem_singleton.mp hr
    subst r
    have c := (rule j).1.2.2 l hl near
    exact pr.not_dvd_one (c.gcd_eq_one ▸ Nat.dvd_gcd d dr : p ∣ 1)
  have e := card_filter_add_card_filter_not (s := range n) E
  rw [card_range] at e
  unfold A at h
  change n ≤ 9* #((range n).filter E)
  omega

lemma loss (S : Finset ℕ) (p n : ℕ) :
    let A := fun T : Finset ℕ => #((range n).filter fun i =>
      ∀ j < i, Adj (pos j) (pos i) → ∀ q ∈ T, ¬q ∣ next (tab j)) ;
    A S ≤ A (insert p S) + 8* #((range n).filter fun j => p ∣ next (tab j)) := by
  intro A
  let F := fun (T : Finset ℕ) => (range n).filter fun i =>
    ∀ j < i, Adj (pos j) (pos i) → ∀ q ∈ T, ¬q ∣ next (tab j)
  have h : (F S \ F (insert p S)).card ≤ 8* #((range n).filter fun j => p ∣ next (tab j)) := by
    apply coverCost
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    obtain ⟨u,h⟩ := mem_filter.mp a
    by_contra! no
    apply b
    refine mem_filter.mpr ⟨u,?_⟩
    intro j hj adj q hq d
    rcases mem_insert.mp hq with rfl | e
    · exact no j (mem_filter.mpr ⟨mem_range.mpr (hj.trans (mem_range.mp u)),d⟩) adj
    · exact h j hj adj q e d
  change (F S).card ≤ (F (insert p S)).card + _
  exact le_trans (card_le_card (show F S ⊆ F (insert p S) ∪ (F S \ F (insert p S)) by
    intro i hi
    by_cases c : i ∈ F (insert p S)
    · exact mem_union_left _ c
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,c⟩)))
    ((card_union_le _ _).trans (Nat.add_le_add_left h _))

lemma preserve (n r a b c : ℕ) (hr : 0 < r)
    (ha : n ≤ 9*r^3*a) (hb : a ≤ b + 8*c) (hc : 90*r^4*c ≤ n) :
    n ≤ 9*(r+1)^3*b := by
  have l := Nat.mul_le_mul_left (5*r) ha
  have m := Nat.mul_le_mul_left (45*r^4) hb
  have t : 5*r*n ≤ 45*r^4*b + 4*n := by linarith only [l,m,hc]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have e : 45*(s+1)^4 ≤ (5*s+1)*(9*(s+1+1)^3) := by
    linarith only [Nat.zero_le s, Nat.zero_le (s^2), Nat.zero_le (s^3)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 5*s+1 by omega)
  linarith only [t,Nat.mul_le_mul_right b e]

lemma enlarge :
    let A := fun (S : Finset ℕ) (n : ℕ) => #((range n).filter fun i =>
      ∀ j < i, Adj (pos j) (pos i) → ∀ q ∈ S, ¬q ∣ next (tab j)) ;
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℕ, 0 < S.card →
      n ≤ 9*S.card^3*A S n → ∀ p : ℕ, 10000*S.card^5 ≤ p →
      n ≤ 9*(S.card+1)^3*A (insert p S) n := by
  intro A
  obtain ⟨N,h⟩ := rare
  exact ⟨N,fun n hn S hs ha p hp =>
    preserve n S.card _ _ _ hs ha (loss S p n) (h n hn _ p hs hp)⟩

lemma manySites (D m n : ℕ) (hd : 0 < D) (hm : 2 ≤ m)
    (tailBound : (4*D)^15 * #((range n).filter fun i => 32*(4*D)*n < next (tab i)) ≤ 16384*n)
    (h : n ≤ D * #((range n).filter fun i => ∀ j < i, Adj (pos j) (pos i) →
      ∀ q ∈ m.primeFactors, ¬q ∣ next (tab j)))
    (x : ℕ) (hx : 0 < x) (hn : n = 4*D*m*x) :
    ∃ i < n, m*x ≤ next (tab i) ∧
      (∀ j < i, Adj (pos j) (pos i) → Nat.Coprime m (next (tab j))) ∧
      ∀ j < i, Adj (pos j) (pos i) → next (tab j) ≤ 32*(4*D)*n ∧
        (∏ p ∈ (next (tab j)).primeFactors with 512 < p, (1 + (256:ℝ)/p)) ≤ (↑(4*D:ℕ):ℝ)^16 := by
  let k := 4*D
  let E := (range n).filter fun i => ∀ j < i, Adj (pos j) (pos i) →
      ∀ q ∈ m.primeFactors, ¬q ∣ next (tab j)
  let T := (range n).filter fun j => 32*k*n < next (tab j)
  let V := (range n).filter fun j => next (tab j) ≤ 32*k*n ∧
      (k:ℝ)^16 ≤ ∏ p ∈ (next (tab j)).primeFactors with 512 < p, (1 + (256:ℝ)/p)
  let B := E.filter fun i => m*x ≤ next (tab i)
  have hv : k^16 * V.card ≤ 2*(32*k*n) := heavy V _ k (fun _ hj => (mem_filter.mp hj).2)
  have ht : k^15*T.card ≤ 16384*n := tailBound
  have kp : 0 < k := by unfold k; omega
  have hv' : k^15 * V.card ≤ 64*n := by
    apply Nat.le_of_mul_le_mul_left _ kp
    linarith only [hv]
  have low : E.card ≤ B.card + m*x := by
    let F := E.filter fun i => ¬ m*x ≤ next (tab i)
    have z : F.card ≤ m*x := by
      have sub : Set.MapsTo (fun i => next (tab i)) ↑F ↑(range (m*x)) :=
        fun i hi => mem_range.mpr (lt_of_not_ge (mem_filter.mp hi).2)
      simpa using card_le_card_of_injOn _ sub unique.injOn
    rw [← card_filter_add_card_filter_not (s := E) fun i => m*x ≤ next (tab i)]
    exact Nat.add_le_add_left z _
  by_contra! no
  have high : B.card ≤ 8*(T.card + V.card) := by
    apply le_trans (b := 8*(T∪V).card) _ (Nat.mul_le_mul_left _ (card_union_le T V))
    apply coverCost
    intro i hi
    obtain ⟨hi,lb⟩ := mem_filter.mp hi
    obtain ⟨ri,go⟩ := mem_filter.mp hi
    have il := mem_range.mp ri
    have av (j : ℕ) (hj : j < i) (a : Adj (pos j) (pos i)) :
        Nat.Coprime m (next (tab j)) :=
      Nat.coprime_of_dvd fun p pr d => go j hj a p (Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩)
    obtain ⟨j,hj,near,bad⟩ := no i il lb av
    have rj := mem_range.mpr (hj.trans il)
    refine ⟨j,?_,near⟩
    by_cases ub : next (tab j) ≤ 32*k*n
    · exact mem_union_right _ (mem_filter.mpr ⟨rj,ub,(bad ub).le⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨rj,lt_of_not_ge ub⟩)
  change n ≤ D * E.card at h
  have lift : (4:ℕ)^15*D ≤ k^15 := by
    unfold k
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (le_self_pow₀ hd (by decide))
  have mp : 0 < m := by omega
  have np : 0 < n := by rw [hn]; positivity
  linarith only [np, h, ht, hv', hn, Nat.mul_le_mul_left D low, Nat.mul_le_mul_left D high,
    Nat.mul_le_mul_right T.card lift, Nat.mul_le_mul_right V.card lift]

/-- A quantitative bridge from the frequency of available sites to that of
actual multiples. The factor m may have arbitrarily high prime powers. -/
lemma frequent (m D : ℕ) (hm : 2 ≤ m) (hd : 0 < D)
    (den : ∃ N, ∀ n ≥ N, n ≤ D * #((range n).filter fun i => ∀ j < i, Adj (pos j) (pos i) →
      ∀ q ∈ m.primeFactors, ¬q ∣ next (tab j))) :
    ∃ X, ∀ x ≥ X, x ≤ 64*D*(#((range (4*D*m*x)).filter fun i => m ∣ next (tab i)) + 1) := by
  obtain ⟨N,hN⟩ := den
  obtain ⟨M,hM⟩ := thin
  let L := 32*(4*D)*(4*D*m)
  have mp : 0 < m := by omega
  have lp : 0 < L := by unfold L; positivity
  obtain ⟨U,hU⟩ := errorAt L
  refine ⟨N+M+U+1,?_⟩
  intro x hx
  let n := 4*D*m*x
  have nx : x ≤ n := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨i,hi,b,h,g⟩ := manySites D m n hd hm (hM n (by omega) _ (by positivity))
    (hN n (by omega)) x (by omega) rfl
  rw [show 32*(4*D)*n = L*x by unfold n L; ring] at g
  have t := tollAt L lp U hU i m x mp b (by omega) (by omega) h (↑(4*D:ℕ))
    (by exact_mod_cast (show 1 ≤ 4*D by omega)) g
  have t' : x ≤ 16*(4*D)*(#((range (i+1)).filter fun j => m ∣ next (tab j)) + 1) := by
    exact_mod_cast t
  rw [show 16*(4*D) = 64*D by omega] at t'
  exact t'.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_card
    (filter_subset_filter _ (range_mono (show i+1 ≤ n from hi)))) _))

lemma covers (m D : ℕ) (hm : 2 ≤ m) (hd : 0 < D)
    (den : ∃ N, ∀ n ≥ N, n ≤ D * #((range n).filter fun i => ∀ j < i, Adj (pos j) (pos i) →
      ∀ q ∈ m.primeFactors, ¬q ∣ next (tab j))) :
    ∃ n, m ∈ tab n := by
  obtain ⟨X,hX⟩ := frequent m D hm hd den
  let x := X+64*D+1
  have h := hX x (by unfold x; omega)
  have hn : 0 < #((range (4*D*m*x)).filter fun j => m ∣ next (tab j)) := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,zero_add,mul_one] at h
    unfold x at h
    omega
  obtain ⟨i,hi⟩ := card_pos.mp hn
  have d := (mem_filter.mp hi).2
  by_cases a : m ∈ tab i
  · exact ⟨i,a⟩
  have le : next (tab i) ≤ m := by
    refine (rule i).2 ⟨hm,fun j hj e => a ((used i m).mpr ⟨j,hj,e⟩),fun j hj adj => ?_⟩
    exact ((rule i).1.2.2 j hj adj).of_dvd_left d
  exact ⟨i+1,(used _ _).mpr ⟨i,Nat.lt_succ_self _,le_antisymm le (Nat.le_of_dvd
    (by have := (rule i).1.1; omega) d)⟩⟩

/-- Add the prime factors in increasing order. The hypothesis concerns only
the short gaps left over after the uniform large-prime estimate. -/
lemma walk (S : Finset ℕ) (hs : S.Nonempty) (pr : ∀ p ∈ S, Nat.Prime p) :
    let A := fun (T : Finset ℕ) (n : ℕ) => #((range n).filter fun i =>
      ∀ j < i, Adj (pos j) (pos i) → ∀ q ∈ T, ¬q ∣ next (tab j)) ;
    (∀ T : Finset ℕ, T ⊆ S → 0 < T.card → ∀ p ∈ S, (∀ q ∈ T, q < p) →
      p < 10000*T.card^5 →
      (∃ N, ∀ n ≥ N, n ≤ 9*T.card^3*A T n) →
      ∃ N, ∀ n ≥ N, n ≤ 9*(T.card+1)^3*A (insert p T) n) →
    ∃ N, ∀ n ≥ N, n ≤ 9*S.card^3*A S n := by
  intro A step
  obtain ⟨U,hU⟩ := enlarge
  suffices ∀ T : Finset ℕ, T ⊆ S → T.Nonempty →
      ∃ N, ∀ n ≥ N, n ≤ 9*T.card^3*A T n from this S (Subset.refl _) hs
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    intro _ h
    simp at h
  | insert p T lt ih =>
    intro sub _
    have hp := sub (mem_insert_self p T)
    have s : T ⊆ S := fun q hq => sub (mem_insert_of_mem hq)
    have np : p ∉ T := fun h => (lt p h).false
    rw [card_insert_of_notMem np]
    rcases T.eq_empty_or_nonempty with rfl | ne
    · exact ⟨0,fun n _ => by simpa only [card_empty,zero_add,one_pow,mul_one,
        insert_empty_eq] using available p n (pr _ hp)⟩
    have ht := ih s ne
    by_cases b : p < 10000*T.card^5
    · exact step T s (card_pos.mpr ne) p hp lt b ht
    obtain ⟨V,hV⟩ := ht
    exact ⟨U+V,fun n hn => hU n (by omega) T (card_pos.mpr ne) (hV n (by omega)) p
      (le_of_not_gt b)⟩

/-- Unconditional result for every set of widely spaced prime factors.
In particular all prime powers and all products of two prime powers with
larger prime at least 10000 occur. -/
lemma spaced (m : ℕ) (hm : 2 ≤ m)
    (gaps : ∀ p ∈ m.primeFactors,
      10000 * (#(m.primeFactors.filter fun q => q < p))^5 ≤ p) :
    (∃ n, m ∈ tab n) ∧
    ∃ X, ∀ x ≥ X, x ≤ 64*(9*m.primeFactors.card^3)*
      (#((range (4*(9*m.primeFactors.card^3)*m*x)).filter fun i => m ∣ next (tab i)) + 1) := by
  have ne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm
  have pos := card_pos.mpr ne
  have d := walk m.primeFactors ne (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
  have free := d fun T sub _ p hp lt small _ => by
    have inc : T ⊆ m.primeFactors.filter (· < p) :=
      fun q hq => mem_filter.mpr ⟨sub hq,lt q hq⟩
    exact False.elim (small.not_ge (le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (card_le_card inc) _)) (gaps p hp)))
  exact ⟨covers m _ hm (by positivity) free,frequent m _ hm (by positivity) free⟩

/-- Pairs of small primes. Test the fraction of sites that see neither
prime on any previously filled neighbor. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → q < 10000 →
    ∃ N, ∀ n ≥ N, n ≤ 72 * #((range n).filter fun i =>
      ∀ j < i, Adj (pos j) (pos i) → ∀ r ∈ ({q,p} : Finset ℕ), ¬r ∣ next (tab j))

/-- For three or more primes only a bounded range of new primes has
to be considered for each cardinality. -/
def H2 : Prop :=
  let A := fun (T : Finset ℕ) (n : ℕ) => #((range n).filter fun i =>
    ∀ j < i, Adj (pos j) (pos i) → ∀ q ∈ T, ¬q ∣ next (tab j)) ;
  ∀ T : Finset ℕ, 2 ≤ T.card → ∀ p : ℕ, p.Prime → (∀ q ∈ T, q.Prime ∧ q < p) →
    p < 10000*T.card^5 →
    (∃ N, ∀ n ≥ N, n ≤ 9*T.card^3*A T n) →
    ∃ N, ∀ n ≥ N, n ≤ 9*(T.card+1)^3*A (insert p T) n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257347.main := by
  intro pair more m hm
  have ne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm
  have pos := card_pos.mpr ne
  have pr : ∀ p ∈ m.primeFactors, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
  apply covers m (9*m.primeFactors.card^3) hm (by positivity)
  apply walk m.primeFactors ne pr
  intro T sub non p hp lt small old
  by_cases b : T.card = 1
  · obtain ⟨q,rfl⟩ := card_eq_one.mp b
    have hq := mem_singleton_self q
    have a : p < 10000 := by simpa using small
    simpa only [card_singleton,show 9*((1:ℕ)+1)^3=72 by decide] using
      pair q p (pr q (sub hq)) (pr p hp) (lt q hq) a
  exact more T (by omega) p (pr p hp) (fun q hq => ⟨pr q (sub hq),lt q hq⟩) small old

end OMA.R_oeis_a257347_R2
