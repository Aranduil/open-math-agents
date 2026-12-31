import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2
-- Credit: @para1lel

/- Each non-Mersenne q ≡ 1 (mod 3) can charge its weight to an odd prime
p dividing q+1. The balance equation lets each p be charged only once.
The generic bound improves at p ≡ 2 (mod 3), since then q+1 ≥ 4p. We
also use a gap after 61, and pass that saving back to 31. The remaining
weights cost at most 2019/2000 per factor of 3 in q+1, with two explicit
corrections for q = 47 and 71. -/

open Finset

private def factor (p : ℕ) : ℚ := ((p : ℚ)+1)/p
private def budget (p : ℕ) : ℚ :=
  if p = 31 then 248/243 else if p = 61 then 244/243 else
  if p % 3 = 2 then (2*(p : ℚ))/(2*p-1) else (p : ℚ)/(p-1)
private def weight (p : ℕ) : ℚ := factor p * budget p

private lemma budget_bounds {p : ℕ} (h : 3 < p) :
    1 ≤ budget p ∧ budget p ≤ (p : ℚ)/(p-1) := by
  have hq : 3 < (p : ℚ) := by exact_mod_cast h
  have h₁ : 0 < (p : ℚ)-1 := by linarith
  have h₂ : 0 < 2*(p : ℚ)-1 := by linarith
  unfold budget
  split_ifs with h31 h61 h3
  · subst p; norm_num
  · subst p; norm_num
  · exact ⟨(one_le_div h₂).mpr (by linarith),
      (div_le_div_iff₀ h₂ h₁).mpr (by nlinarith)⟩
  · exact ⟨(one_le_div h₁).mpr (by linarith),le_rfl⟩

private lemma weight_bounds {p : ℕ} (h : 3 < p) :
    1 ≤ weight p ∧ weight p ≤ ((p : ℚ)+1)/(p-1) := by
  have hp : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hf : 1 ≤ factor p := (one_le_div hp).mpr (by linarith)
  refine ⟨one_le_mul_of_one_le_of_one_le hf (budget_bounds h).1,?_⟩
  apply (mul_le_mul_of_nonneg_left (budget_bounds h).2 (zero_le_one.trans hf)).trans
  unfold factor
  rw [div_mul_div_cancel₀ hp.ne']

private lemma charge {p q : ℕ} (hp : p.Prime) (hp₃ : 3 < p) (hq : q.Prime)
    (hq₃ : 3 < q) (hmod : q % 3 ≠ 2) (hd : p ∣ q+1) : weight q ≤ budget p := by
  obtain ⟨k,hk⟩ := hd
  have ho := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hk₂ : 2 ∣ k := by
    have hd₂ : 2 ∣ p*k := by rw [← hk]; omega
    exact (Nat.prime_two.dvd_mul.mp hd₂).resolve_left
      (fun h => (show 2 ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h))
  have hk₀ : k ≠ 0 := by intro he; rw [he,mul_zero] at hk; omega
  have lo : 2*p ≤ q+1 := by
    rw [hk,mul_comm 2]
    exact Nat.mul_le_mul_left p (by omega)
  have hq' : 3 < (q : ℚ) := by exact_mod_cast hq₃
  have hp' : 3 < (p : ℚ) := by exact_mod_cast hp₃
  have pos : 0 < (q : ℚ)-1 := by linarith
  have lo' : 2*(p : ℚ) ≤ q+1 := by exact_mod_cast lo
  unfold budget
  split_ifs with h31 h61 h3
  · subst p
    by_cases h : q = 61
    · subst q; norm_num [weight,factor,budget]
    have hu : 4 ≤ k := by omega
    have hu' : 123 ≤ (q : ℚ) := by exact_mod_cast (show 123 ≤ q by omega)
    exact (weight_bounds hq₃).2.trans ((div_le_iff₀ pos).mpr (by linarith))
  · subst p
    have hu : 8 ≤ k := by
      by_contra! h
      have hc : q = 121 ∨ q = 243 ∨ q = 365 := by omega
      rcases hc with h|h|h <;> subst q <;> norm_num at hq
    have hu' : 487 ≤ (q : ℚ) := by exact_mod_cast (show 487 ≤ q by omega)
    exact (weight_bounds hq₃).2.trans ((div_le_iff₀ pos).mpr (by linarith))
  · have hn : k ≠ 2 := by
      intro he
      rw [he] at hk
      have hd : 3 ∣ q := by omega
      have := (Nat.dvd_prime hq).mp hd
      omega
    have hu : 4*p ≤ q+1 := by
      rw [hk,mul_comm 4]
      exact Nat.mul_le_mul_left p (by omega)
    have hu' : 4*(p : ℚ) ≤ q+1 := by exact_mod_cast hu
    exact (weight_bounds hq₃).2.trans
      ((div_le_div_iff₀ pos (by linarith : 0 < 2*(p : ℚ)-1)).mpr (by nlinarith))
  · exact (weight_bounds hq₃).2.trans
      ((div_le_div_iff₀ pos (by linarith : 0 < (p : ℚ)-1)).mpr (by nlinarith))

private def base : ℚ := 2019/2000
private def corr47 : ℚ := (96/93)/base
private def corr71 : ℚ := (144/141)/base^2
private def cost (p : ℕ) := (p+1).factorization 3

private lemma exceptional {E : Finset ℕ} (hc : ∑ p ∈ E, cost p ≤ 9)
    (hp : ∀ p ∈ E, 3 < p ∧ p % 3 = 2 ∧ p.Prime ∧
      (p = 47 ∨ p = 53 ∨ p = 71 ∨ p = 107 ∨ 159 ≤ p)) :
    ∏ p ∈ E, weight p ≤ 1116/1000 := by
  have hw (p : ℕ) (h : p ∈ E) : weight p ≤ base ^ cost p *
      (if p = 47 then corr47 else 1) * (if p = 71 then corr71 else 1) := by
    obtain ⟨hl,hm,hpr,hs⟩ := hp p h
    rcases hs with h47|h53|h71|h107|hl'
    · subst p; rw [show cost 47 = 1 by decide +kernel]; norm_num [weight,factor,budget,corr47,base]
    · subst p; rw [show cost 53 = 3 by decide +kernel]; norm_num [weight,factor,budget,base]
    · subst p; rw [show cost 71 = 2 by decide +kernel]; norm_num [weight,factor,budget,corr71,base]
    · subst p; rw [show cost 107 = 3 by decide +kernel]; norm_num [weight,factor,budget,base]
    have hs : 1 ≤ cost p := Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
    have hq' : 159 ≤ (p : ℚ) := by exact_mod_cast hl'
    simp only [weight,factor,budget,if_neg (show p ≠ 31 by omega),if_neg (show p ≠ 61 by omega),
      if_pos hm,if_neg (show p ≠ 47 by omega),if_neg (show p ≠ 71 by omega),mul_one]
    have hq : 0 < (p : ℚ) := by linarith
    rw [div_mul_div_comm, ← mul_assoc, mul_comm _ (p : ℚ), mul_div_mul_left _ _ hq.ne']
    apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ base by norm_num [base]) hs)
    rw [pow_one]
    exact (div_le_iff₀ (by linarith : 0 < 2*(p : ℚ)-1)).mpr (by unfold base; linarith)
  apply (prod_le_prod (fun p h => zero_le_one.trans (weight_bounds (hp p h).1).1) hw).trans
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_ite_eq',prod_ite_eq']
  have hpow := pow_le_pow_right₀ (show 1 ≤ base by norm_num [base]) hc
  unfold corr47 corr71 base at *
  split_ifs <;> linarith

private def Binary (p : ℕ) := ∃ k : ℕ, p+1 = 2^k

private lemma mersenne_tail (S : Finset ℕ) (k : ℕ) (hk : 9 ≤ k)
    (hu : ∀ p ∈ S, ∃ i : ℕ, p+1 = 2^i ∧ k ≤ i) :
    ∏ p ∈ S, weight p ≤ (2 : ℚ)^k/(2^k-4) := by
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    have hpow : 512 ≤ (2 : ℚ)^k := by
      exact (show (512 : ℚ) ≤ 2^9 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hk)
    rcases S.eq_empty_or_nonempty with hS|hS
    · rw [hS,prod_empty]
      exact (one_le_div (by linarith : 0 < (2 : ℚ)^k-4)).mpr (by linarith)
    let p := S.min' hS
    have hp : p ∈ S := min'_mem _ _
    obtain ⟨i,he,hki⟩ := hu p hp
    have hpow' : (2 : ℚ)^k ≤ 2^i := pow_le_pow_right₀ (by norm_num) hki
    have hpi : (p : ℚ)+1 = 2^i := by exact_mod_cast he
    have hl : 3 < p := by exact_mod_cast (show 3 < (p : ℚ) by linarith)
    have htail := ih (S.erase p) (erase_ssubset hp) (i+1) (by omega) (by
      intro q hq
      obtain ⟨hne,hm⟩ := mem_erase.mp hq
      obtain ⟨j,hj,_⟩ := hu q hm
      refine ⟨j,hj,?_⟩
      by_contra! hle
      have hpow'' := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ i by omega)
      have hpq : p ≤ q := min'_le _ _ hm
      omega)
    rw [pow_succ] at htail
    rw [← mul_prod_erase _ _ hp]
    apply (mul_le_mul (weight_bounds hl).2 htail (by
      have ht : ∀ q ∈ S.erase p, 0 ≤ weight q := fun q h =>
        zero_le_one.trans (weight_bounds (hl.trans_le (min'_le _ _ (mem_erase.mp h).2))).1
      exact prod_nonneg ht) (by
        have : 0 < (p : ℚ)-1 := by linarith
        positivity)).trans
    rw [hpi,show (p : ℚ)-1 = 2^i-2 by linarith]
    have hx : 0 < (2 : ℚ)^k-4 := by linarith
    have hy : 0 < (2 : ℚ)^i-2 := by linarith
    have hz : 0 < (2 : ℚ)^i*2-4 := by linarith
    have hv : 0 < (2 : ℚ)^i-4 := by linarith
    apply le_trans _ (show (2 : ℚ)^i/(2^i-4) ≤ 2^k/(2^k-4) from
      (div_le_div_iff₀ hv hx).mpr (by nlinarith))
    field_simp
    nlinarith [sq_nonneg ((2 : ℚ)^i)]

private lemma mersenne_bound {M : Finset ℕ} (hp : ∀ p ∈ M, 3 < p ∧ p.Prime ∧ Binary p)
    (h7 : 7 ∉ M) : ∏ p ∈ M, weight p ≤ 1075/1000 := by
  have small : ∀ p ∈ M, p ≤ 511 → p ∈ ({31,127} : Finset ℕ) := by
    intro p h hl
    obtain ⟨hg,pr,k,hk⟩ := hp p h
    have hb : k ≤ 9 := by
      by_contra! hx
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ k from hx)
      omega
    have hcases : p = 7 ∨ p = 15 ∨ p = 31 ∨ p = 63 ∨ p = 127 ∨ p = 255 ∨ p = 511 := by
      interval_cases k <;> norm_num at hk <;> omega
    have h3 : ¬ 3 ∣ p := fun hd => by have := (Nat.dvd_prime pr).mp hd; omega
    have hn : p ≠ 7 := fun he => h7 (he ▸ h)
    have h₇ : ¬ 7 ∣ p := fun hd => by have := (Nat.dvd_prime pr).mp hd; omega
    simp only [mem_insert,mem_singleton]
    omega
  rw [← prod_filter_mul_prod_filter_not M (fun p => p ≤ 511)]
  have h₁ : (∏ p ∈ M with p ≤ 511, weight p) ≤ ∏ p ∈ ({31,127} : Finset ℕ), weight p := by
    refine prod_le_prod_of_subset_of_one_le (fun p h => small p (mem_filter.mp h).1
      (mem_filter.mp h).2) (fun p h => zero_le_one.trans
        (weight_bounds (hp p (mem_filter.mp h).1).1).1) ?_
    intro p h _
    simp only [mem_insert,mem_singleton] at h
    exact (weight_bounds (by omega : 3 < p)).1
  have h₂ := mersenne_tail (M.filter fun p => ¬p ≤ 511) 10 (by decide) (by
    intro p h
    obtain ⟨hm,hl⟩ := mem_filter.mp h
    obtain ⟨k,hk⟩ := (hp p hm).2.2
    refine ⟨k,hk,?_⟩
    by_contra! hx
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 9 from by omega)
    omega)
  apply (mul_le_mul h₁ h₂ (prod_nonneg (fun p h => zero_le_one.trans
    (weight_bounds (hp p (mem_filter.mp h).1).1).1)) (by norm_num [weight,factor,budget])).trans
  norm_num [weight,factor,budget]

/-- Every non-binary positive integer has an odd prime divisor. -/
private lemma odd_divisor (q : ℕ) (h : ¬Binary q) : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ q+1 := by
  suffices aux : ∀ n : ℕ, 0 < n → ¬(∃ k : ℕ, n = 2^k) →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n from aux (q+1) (by omega) h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h₂
    have hn₁ : n ≠ 1 := by rintro rfl; exact h₂ ⟨0,rfl⟩
    obtain ⟨p,pr,hd⟩ := Nat.exists_prime_and_dvd hn₁
    by_cases he : p = 2
    · subst p
      obtain ⟨m,rfl⟩ := hd
      obtain ⟨p,pr,hp,hm⟩ := ih m (by omega) (by omega) (by
        rintro ⟨k,hk⟩
        exact h₂ ⟨k+1,by rw [hk,pow_succ,mul_comm]⟩)
      exact ⟨p,pr,hp,dvd_mul_of_dvd_right hm _⟩
    exact ⟨p,pr,he,hd⟩

private lemma nonroot {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (closed : ∀ q ∈ P, ∀ p : ℕ, p.Prime → 3 < p → p ∣ q+1 → p ∈ P)
    (sq : ∀ p : ℕ, p.Prime → 3 < p → ¬p*p ∣ ∏ q ∈ P, (q+1))
    {S : Finset ℕ} (hs : S ⊆ P) (hS : ∀ q ∈ S, q % 3 ≠ 2 ∧ ¬Binary q) :
    (∏ q ∈ S, weight q) ≤ ∏ p ∈ P, budget p := by
  have aux : ∀ q ∈ S, ∃ p, p.Prime ∧ 3 < p ∧ p ∣ q+1 := by
    intro q hq
    obtain ⟨p,pr,h2,hd⟩ := odd_divisor q (hS q hq).2
    have hm := (hS q hq).1
    have := pr.two_le
    have h3 : p ≠ 3 := by rintro rfl; omega
    exact ⟨p,pr,by omega,hd⟩
  choose! f hf using aux
  have sub : S.image f ⊆ P := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact closed q (hs hq) _ (hf q hq).1 (hf q hq).2.1 (hf q hq).2.2
  have inj : Set.InjOn f S := by
    intro q hq r hr her
    by_contra hne
    apply sq (f q) (hf q hq).1 (hf q hq).2.1
    have sub₂ : ({q,r} : Finset ℕ) ⊆ P := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact hs hq
      · exact hs hr
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun t => t+1) sub₂)
    rw [prod_pair hne]
    exact Nat.mul_dvd_mul (hf q hq).2.2 (by rw [her]; exact (hf r hr).2.2)
  calc
    _ ≤ ∏ q ∈ S, budget (f q) := prod_le_prod
      (fun q hq => zero_le_one.trans (weight_bounds (hp q (hs hq)).2).1)
      (fun q hq => charge (hf q hq).1 (hf q hq).2.1 (hp q (hs hq)).1 (hp q (hs hq)).2
        (hS q hq).1 (hf q hq).2.2)
    _ = ∏ p ∈ S.image f, budget p := (prod_image inj).symm
    _ ≤ ∏ p ∈ P, budget p := prod_le_prod_of_subset_of_one_le sub
      (fun p h => zero_le_one.trans (budget_bounds (hp p (sub h)).2).1)
      (fun p h _ => (budget_bounds (hp p h).2).1)

private lemma supply {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (he : (2^a+1)*32768*(∏ p ∈ P, (p+1)) = 2^(a+1)*19683*(∏ p ∈ P, p))
    {p : ℕ} (pr : p.Prime) (hl : 2 < p) :
    (∏ q ∈ P, (q+1)).factorization p ≤ if p = 3 then 9 else 1 := by
  have h : (∏ q ∈ P, (q+1)) ∣ 2^(a+1)*19683*(∏ p ∈ P, p) := by rw [← he]; exact dvd_mul_left _ _
  have nn : ∏ q ∈ P, q ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hp q hq).1.ne_zero
  have hs : (∏ q ∈ P, (q+1)) ≠ 0 := prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q
  have hv := (Nat.factorization_le_iff_dvd hs
    (show 2^(a+1)*19683*(∏ p ∈ P, p) ≠ 0 by positivity)).mpr h p
  apply hv.trans
  rw [show (19683 : ℕ) = 3^9 by norm_num,Nat.factorization_mul (by positivity) nn,
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
    Nat.factorization_prod (fun q hq => (hp q hq).1.ne_zero),
    Finsupp.add_apply,Finsupp.add_apply,Finsupp.single_apply,Finsupp.single_apply,
    Finsupp.finsetSum_apply]
  have ht : ∀ q ∈ P, q.factorization p = if q = p then 1 else 0 := by
    intro q hq
    rw [(hp q hq).1.factorization,Finsupp.single_apply]
  have h3 : 3 ∉ P := by intro h; exact (lt_irrefl 3) (hp 3 h).2
  rw [sum_congr rfl ht]
  by_cases hx : p = 3
  · subst p; simp [h3]
  · simp [hx,Ne.symm hx,show 2 ≠ p by omega]; split <;> omega

private def excluded : Finset ℕ := {5,7,11,13,17,19,23,29,37,41,43,59,67,73,79,83,89,97,101,
  103,109,113,137,139,149,157,167,179,199,547,617,398581}

private lemma small_exception {p : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : p % 3 = 2)
    (he : p ∉ excluded) (h11 : ¬11 ∣ p+1) :
    p = 47 ∨ p = 53 ∨ p = 71 ∨ p = 107 ∨ 159 ≤ p := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have ht : ∀ q : ℕ, q ∈ excluded → ¬q ∣ p := by
    intro q h hd
    have := (Nat.dvd_prime hp).mp hd
    rcases this with rfl|rfl
    · exact (by decide : 1 ∉ excluded) h
    · exact he h
  have hx := ht 5 (by decide)
  have hy := ht 7 (by decide)
  have hz := ht 11 (by decide)
  have hb : p ∉ ({5,11,17,23,29,41,59,83,89,101,113,137,149} : Finset ℕ) :=
    fun h => he ((by decide : ({5,11,17,23,29,41,59,83,89,101,113,137,149} : Finset ℕ) ⊆ excluded) h)
  simp only [mem_insert,mem_singleton,not_or] at hb
  by_contra h
  have hc : p = 35 ∨ p = 65 ∨ p = 77 ∨ p = 95 ∨ p = 119 ∨ p = 125 ∨ p = 131 ∨
      p = 143 ∨ p = 155 := by
    clear h11 hx hy hz
    omega
  rcases hc with h|h|h|h|h|h|h|h|h <;> omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  classical
  refine ⟨32,?_⟩
  intro t P ht hP ban closed' _ he
  exfalso
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 3 < p := by
    obtain ⟨pr,h₂,h₃⟩ := hP p h
    exact ⟨pr,by have := pr.two_le; omega⟩
  have closed (q : ℕ) (hq : q ∈ P) (p : ℕ) (pr : p.Prime) (hl : 3 < p) (hd : p ∣ q+1) :=
    closed' q hq p pr (by omega) (by omega) hd
  have sq (p : ℕ) (pr : p.Prime) (hl : 3 < p) : ¬ p*p ∣ ∏ q ∈ P, (q+1) := by
    rw [← sq,pr.pow_dvd_iff_le_factorization (prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))]
    have hv := supply hp he pr (by omega)
    rw [if_neg (by omega : p ≠ 3)] at hv
    exact Nat.not_le.mpr (Nat.lt_succ_of_le hv)
  let E := P.filter fun p => p % 3 = 2
  have hc : ∑ p ∈ E, cost p ≤ 9 := by
    apply (sum_le_sum_of_subset (show E ⊆ P from filter_subset _ _)).trans
    have hv := supply hp he Nat.prime_three (by decide)
    rw [Nat.factorization_prod (fun _ _ => Nat.succ_ne_zero _),Finsupp.finsetSum_apply,if_pos rfl] at hv
    exact hv
  let Q := P.filter fun p => p % 3 ≠ 2
  have hQ : Q ⊆ P := filter_subset _ _
  have h₁ := exceptional hc (by
    intro p h
    obtain ⟨h,hm⟩ := mem_filter.mp h
    have hd : ¬11 ∣ p+1 := fun h₁ => ban 11 (by decide) (closed p h 11 (by decide) (by decide) h₁)
    exact ⟨(hp p h).2,hm,(hp p h).1,small_exception (hp p h).1 (hp p h).2 hm
      (fun hx => ban p hx h) hd⟩)
  have h₂ := mersenne_bound (M := Q.filter Binary) (by
    intro p h
    obtain ⟨h,hb⟩ := mem_filter.mp h
    exact ⟨(hp p (hQ h)).2,(hp p (hQ h)).1,hb⟩) (fun h => ban 7 (by decide) (hQ (mem_filter.mp h).1))
  have h₃ := nonroot hp closed sq
    (S := Q.filter fun p => ¬Binary p) ((filter_subset _ _).trans hQ) (by
      intro p h
      obtain ⟨h,hb⟩ := mem_filter.mp h
      exact ⟨(mem_filter.mp h).2,hb⟩)
  have hn (T : Finset ℕ) (ht : T ⊆ P) : 0 ≤ ∏ p ∈ T, weight p :=
    prod_nonneg fun p h => zero_le_one.trans (weight_bounds (hp p (ht h)).2).1
  have hub : ∏ p ∈ P, weight p ≤
      (1116/1000 : ℚ)*(1075/1000)*(∏ p ∈ P, budget p) := by
    rw [← prod_filter_mul_prod_filter_not P (fun p => p % 3 = 2)]
    change _ * (∏ p ∈ Q, weight p) ≤ _
    rw [← prod_filter_mul_prod_filter_not Q Binary, ← mul_assoc]
    exact mul_le_mul (mul_le_mul h₁ h₂ (hn _ ((filter_subset _ _).trans hQ)) (by norm_num))
      h₃ (hn _ ((filter_subset _ _).trans hQ)) (by norm_num)
  have hb : 0 < ∏ p ∈ P, budget p := prod_pos fun p h =>
    zero_lt_one.trans_le (budget_bounds (hp p h).2).1
  unfold weight at hub
  rw [prod_mul_distrib] at hub
  have hu := (mul_le_mul_iff_left₀ hb).mp hub
  have hprod : 0 < ∏ p ∈ P, (p : ℚ) := prod_pos fun p h => by
    exact_mod_cast (hp p h).1.pos
  have he' : ((2 : ℚ)^(2^t : ℕ)+1)*32768*(∏ p ∈ P, ((p : ℚ)+1)) =
      2^((2^t : ℕ)+1)*19683*(∏ p ∈ P, (p : ℚ)) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) he
    push_cast at h
    exact h
  unfold factor at hu
  rw [prod_div_distrib,div_le_iff₀ hprod] at hu
  have ha' : 4096 ≤ (2 : ℚ)^(2^t : ℕ) := by
    exact (show (4096 : ℚ) ≤ 2^12 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by have := Nat.lt_two_pow_self (n := t); omega))
  rw [pow_succ] at he'
  have hq := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((2 : ℚ)^(2^t : ℕ)+1)*32768)
  nlinarith only [he',hq,mul_le_mul_of_nonneg_right ha' hprod.le,hprod]
