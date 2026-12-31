import OMAReductions.R_OeisA234642_conjecture_R2

-- Credit: @kumagi
-- Source: OEIS A234642, composite-half step in reduction R2.
/-!
A simultaneous sieve with cutoff the cube root of N = 2t.
The two estimates below are conjectural. Neither tests primality
of the two summands. The first compares an interval count to a
complete period. The second is a sum of counts on progressions
of medium prime modulus. Their normalizations agree by CRT.
-/

namespace OMA.R_OeisA234642_conjecture_R2_H1_R3
open Finset

/-- Lower estimate for the simultaneous sieve in the interval. -/
def H1 : Prop := ∀ t : ℕ, 8 ≤ t → ¬ t.Prime →
  let N := 2*t
  let D := (Icc 2 N).filter fun p => p.Prime ∧ p^3 ≤ N
  let M := ∏ p ∈ D, p
  let good := fun a : ℕ => ∀ p ∈ D, a % p ≠ 0 ∧ a % p ≠ N % p
  9 * (N-9) * ((range M).filter good).card <
    10 * M * ((Icc 5 (N-5)).filter good).card

/-- Upper estimate for the progression sum. The same two residue
classes are excluded in every progression. -/
def H2 : Prop := ∀ t : ℕ, 8 ≤ t → ¬ t.Prime →
  let N := 2*t
  let D := (Icc 2 N).filter fun p => p.Prime ∧ p^3 ≤ N
  let M := ∏ p ∈ D, p
  let good := fun a : ℕ => ∀ p ∈ D, a % p ≠ 0 ∧ a % p ≠ N % p
  let K := (Icc 2 N).filter fun p => p.Prime ∧ N < p^3 ∧ p^2 ≤ N
  25 * M * (∑ p ∈ K, ((Icc (max 5 (p^2)) (N-5)).filter
    fun a => good a ∧ p ∣ a).card) ≤
      11 * (N-9) * ∏ p ∈ D, (p - if p ∣ N then 1 else 2)

lemma one_prime (N p : ℕ) (hp : p.Prime) :
    ((range p).filter fun a => a ≠ 0 ∧ a ≠ N % p).card =
      p - if p ∣ N then 1 else 2 := by
  have h0 : 0 ∈ range p := mem_range.mpr hp.pos
  have h1 : N % p ∈ range p := mem_range.mpr (Nat.mod_lt _ hp.pos)
  rw [show ((range p).filter fun a => a ≠ 0 ∧ a ≠ N % p) =
    ((range p).erase 0).erase (N % p) by ext; simp; tauto]
  by_cases h : p ∣ N
  · simp only [if_pos h,Nat.mod_eq_zero_of_dvd h,erase_eq_of_notMem (notMem_erase 0 (range p)),card_erase_of_mem h0,card_range]
  · have h' : N % p ∈ (range p).erase 0 :=
      mem_erase.mpr ⟨mt Nat.dvd_of_mod_eq_zero h,h1⟩
    rw [if_neg h, card_erase_of_mem h',card_erase_of_mem h0,card_range]
    omega

set_option maxHeartbeats 800000 in
/-- Count a complete period without any probabilistic assumptions. -/
theorem period (N : ℕ) (D : Finset ℕ) (hD : ∀ p ∈ D, Nat.Prime p) :
    ((range (∏ p ∈ D, p)).filter fun a =>
      ∀ p ∈ D, a % p ≠ 0 ∧ a % p ≠ N % p).card =
      ∏ p ∈ D, (p - if p ∣ N then 1 else 2) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hn ih =>
    have hp := hD p (mem_insert_self _ _)
    have hd : ∀ q ∈ D, Nat.Prime q := fun q hq => hD q (mem_insert_of_mem hq)
    let M := ∏ q ∈ D, q
    have hm : M ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hd q hq).ne_zero
    have hco : Nat.Coprime p M := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply hp.coprime_iff_not_dvd.mpr
      intro he
      exact hn (((Nat.dvd_prime (hd q hq)).mp he).resolve_left hp.ne_one |>.symm ▸ hq)
    have red (a q : ℕ) (hq : q ∈ D) : a % M % q = a % q :=
      Nat.mod_mod_of_dvd _ (dvd_prod_of_mem (fun x => x) hq)
    rw [prod_insert hn,prod_insert hn,← one_prime N p hp,← ih hd,← card_product]
    refine card_bij (fun a _ => (a % p,a % M)) ?_ ?_ ?_
    · intro a ha
      have h := (mem_filter.mp ha).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),
        h p (mem_insert_self _ _)⟩, mem_filter.mpr ⟨mem_range.mpr
          (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)),?_⟩⟩
      intro q hq
      rw [red a q hq]
      exact h q (mem_insert_of_mem hq)
    · intro a ha b hb he
      have hc : a ≡ b [MOD p*M] := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
        (Prod.mk.inj he)
      exact hc.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ha).1)
        (mem_range.mp (mem_filter.mp hb).1)
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
      obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
      let z := Nat.chineseRemainder hco a b
      have hza : z.val % p = a := Eq.trans z.property.1 (Nat.mod_eq_of_lt (mem_range.mp ha1))
      have hzb : z.val % M = b := Eq.trans z.property.2 (Nat.mod_eq_of_lt (mem_range.mp hb1))
      refine ⟨z.val,mem_filter.mpr ⟨mem_range.mpr
        (Nat.chineseRemainder_lt_mul hco a b hp.ne_zero hm),?_⟩,Prod.ext hza hzb⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · rw [hza]; exact ha2
      · rw [← red z.val q hq,hzb]; exact hb2 q hq

lemma rough {N a : ℕ} (ha : a ≤ N) (ha5 : 5 ≤ a)
    (good : ∀ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ p^3 ≤ N),
      a % p ≠ 0 ∧ a % p ≠ N % p) :
    N < a.minFac ^ 3 := by
  have hp := Nat.minFac_prime (show a ≠ 1 by omega)
  have hle := Nat.le_of_dvd (by omega : 0 < a) (Nat.minFac_dvd a)
  by_contra! h
  exact (good _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hle.trans ha⟩,
    hp,h⟩)).1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd a))

/-- No double counting in the progression sum. A product of three
prime factors above the cutoff would exceed the whole interval. -/
lemma small_divisor {N a p : ℕ} (ha : a ≤ N) (ha5 : 5 ≤ a)
    (hr : N < a.minFac ^ 3) (hp : p.Prime) (hd : p ∣ a) (hs : p^2 ≤ a) :
    ¬ a.Prime ∧ a.minFac = p ∧ (a / p).Prime := by
  have hnp : ¬ a.Prime := by
    intro h
    have he := ((Nat.dvd_prime h).mp hd).resolve_left hp.ne_one
    have := hp.two_le
    nlinarith
  have he := Nat.mul_div_cancel' hd
  have hu : p ≤ a / p := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [he]
    simpa [sq] using hs
  have hmin := Nat.minFac_le_of_dvd hp.two_le hd
  have hq : (a / p).Prime := by
    by_contra hn
    have hp2 := hp.two_le
    have hq0 : 0 < a / p := by omega
    have hqm := Nat.minFac_prime (show a / p ≠ 1 by omega)
    have hml := Nat.minFac_le_of_dvd hqm.two_le
      ((Nat.minFac_dvd (a / p)).trans (Nat.div_dvd_of_dvd hd))
    have hle : a.minFac ^ 3 ≤ N := calc
      _ = a.minFac * a.minFac ^ 2 := by ring
      _ ≤ p * (a / p) := Nat.mul_le_mul hmin
        ((Nat.pow_le_pow_left hml 2).trans (Nat.minFac_sq_le_self hq0 hn))
      _ ≤ N := by rw [he]; exact ha
    omega
  have hv := Nat.minFac_prime (show a ≠ 1 by omega)
  have hdv : a.minFac ∣ p * (a / p) := by rw [he]; exact Nat.minFac_dvd a
  refine ⟨hnp,?_,hq⟩
  rcases hv.dvd_mul.mp hdv with h | h
  · exact ((Nat.dvd_prime hp).mp h).resolve_left hv.ne_one
  · have := ((Nat.dvd_prime hq).mp h).resolve_left hv.ne_one
    omega

set_option maxHeartbeats 800000 in
/-- Exact ledger of excluded summands. Each composite contributes
one progression, including a prime square just once. -/
theorem progression_count (N : ℕ) :
    let D := (Icc 2 N).filter fun p => p.Prime ∧ p^3 ≤ N
    let good := fun a : ℕ => ∀ p ∈ D, a % p ≠ 0 ∧ a % p ≠ N % p
    let K := (Icc 2 N).filter fun p => p.Prime ∧ N < p^3 ∧ p^2 ≤ N
    let R := (Icc 5 (N-5)).filter good
    (R.filter fun a => ¬ a.Prime).card =
      ∑ p ∈ K, ((Icc (max 5 (p^2)) (N-5)).filter fun a => good a ∧ p ∣ a).card := by
  intro D good K R
  let S := fun p : ℕ => (Icc (max 5 (p^2)) (N-5)).filter fun a => good a ∧ p ∣ a
  change _ = ∑ p ∈ K, (S p).card
  rw [← card_sigma]
  refine card_bij (fun a _ => (⟨a.minFac,a⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨har,hn⟩ := mem_filter.mp ha
    obtain ⟨hab,hg⟩ := mem_filter.mp har
    obtain ⟨ha5,hau⟩ := mem_Icc.mp hab
    have hle : a ≤ N := by omega
    have hp := Nat.minFac_prime (show a ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < a) hn
    have hd := Nat.minFac_dvd a
    have hu := Nat.le_of_dvd (by omega : 0 < a) hd
    have hr := rough hle ha5 hg
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hu.trans hle⟩,
      hp,hr,hs.trans hle⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨max_le ha5 hs,hau⟩,hg,hd⟩⟩
  · intro a _ b _ he
    exact congrArg (fun x : Σ _ : ℕ, ℕ => x.2) he
  · rintro ⟨p,a⟩ hpa
    obtain ⟨hp,hs⟩ := mem_sigma.mp hpa
    obtain ⟨hab,hg,hd⟩ := mem_filter.mp hs
    obtain ⟨hl,hu⟩ := mem_Icc.mp hab
    obtain ⟨h5,hp2⟩ := max_le_iff.mp hl
    have hle : a ≤ N := le_trans hu (Nat.sub_le _ _)
    obtain ⟨hn,he,_⟩ := small_divisor hle h5 (rough hle h5 hg)
      (mem_filter.mp hp).2.1 hd hp2
    exact ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h5,hu⟩,hg⟩,hn⟩,by rw [he]⟩

lemma reflected {N a : ℕ} (ha : a ≤ N) (p : ℕ) :
    ((N-a) % p ≠ 0 ∧ (N-a) % p ≠ N % p) ↔
      (a % p ≠ 0 ∧ a % p ≠ N % p) := by
  have h1 : a % p = N % p ↔ (N-a) % p = 0 :=
    (Nat.modEq_iff_dvd' ha).trans Nat.dvd_iff_mod_eq_zero
  have h2 : (N-a) % p = N % p ↔ a % p = 0 := by
    have h := Nat.modEq_iff_dvd' (n := p) (Nat.sub_le N a)
    rw [Nat.sub_sub_self ha] at h
    exact h.trans Nat.dvd_iff_mod_eq_zero
  exact ⟨fun h => ⟨mt h2.mpr h.2,mt h1.mp h.1⟩,fun h => ⟨mt h1.mpr h.2,mt h2.mp h.1⟩⟩

/-- The pair count plus twice the composite count equals the
survivor count plus the number with two composite entries. -/
lemma balance (N : ℕ) (R : Finset ℕ)
    (h : ∀ a ∈ R, a ≤ N ∧ N-a ∈ R) :
    (R.filter fun a => a.Prime ∧ (N-a).Prime).card +
      2 * (R.filter fun a => ¬ a.Prime).card =
    R.card + (R.filter fun a => ¬ a.Prime ∧ ¬ (N-a).Prime).card := by
  let B := R.filter fun a => ¬ a.Prime
  let C := R.filter fun a => ¬ (N-a).Prime
  have hc : B.card = C.card := by
    refine card_bij (fun a _ => N-a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨hm,hn⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(h a hm).2,by rwa [Nat.sub_sub_self (h a hm).1]⟩
    · intro a ha b hb he
      have := (h a (mem_filter.mp ha).1).1
      have := (h b (mem_filter.mp hb).1).1
      omega
    · intro a ha
      obtain ⟨hm,hn⟩ := mem_filter.mp ha
      exact ⟨N-a,mem_filter.mpr ⟨(h a hm).2,hn⟩,Nat.sub_sub_self (h a hm).1⟩
  have hu : R \ (B ∪ C) = R.filter fun a => a.Prime ∧ (N-a).Prime := by
    ext; simp [B,C]; tauto
  have hi : B ∩ C = R.filter fun a => ¬ a.Prime ∧ ¬ (N-a).Prime := by
    ext; simp [B,C]; tauto
  have hsub : B ∪ C ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
  have h1 := card_sdiff_add_card_eq_card hsub
  rw [hu] at h1
  have h2 := card_union_add_card_inter B C
  rw [hi] at h2
  change _ + 2 * B.card = _
  omega

/-- A coarse elementary bound for the reciprocal density. For odd
primes the factors p/(p−2) telescope if we include every odd number.
The prime 2 costs a single factor of 2 because N is even. -/
lemma density (N : ℕ) (he : 2 ∣ N) (D : Finset ℕ) (z : ℕ) (hz : 1 ≤ z)
    (hd : ∀ p ∈ D, Nat.Prime p ∧ (p = 2 ∨ p ≤ z)) :
    (∏ p ∈ D, p) ≤ 2*z * ∏ p ∈ D, (p - if p ∣ N then 1 else 2) := by
  induction D using Finset.induction_on_max generalizing z with
  | empty => simp; omega
  | insert p D hmax ih =>
    have hn : p ∉ D := fun h => (lt_irrefl p) (hmax p h)
    obtain ⟨hp,hpz⟩ := hd p (mem_insert_self _ _)
    have hD (q : ℕ) (hq : q ∈ D) := (hd q (mem_insert_of_mem hq)).1
    rw [prod_insert hn,prod_insert hn]
    by_cases h : p = 2
    · subst p
      have hd0 : D = ∅ := eq_empty_of_forall_notMem fun q hq =>
        not_lt.mpr (hD q hq).two_le (hmax q hq)
      simp [hd0,he,hz]
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hz' : p ≤ z := hpz.resolve_left h
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two h)
    have hprev := ih (p-2) (by omega) (by
      intro q hq
      refine ⟨hD q hq,?_⟩
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      have := Nat.odd_iff.mp ((hD q hq).odd_of_ne_two hq2)
      have := hmax q hq
      omega)
    let B := ∏ q ∈ D, (q - if q ∣ N then 1 else 2)
    calc
      _ ≤ p * (2*(p-2) * B) := Nat.mul_le_mul_left p hprev
      _ = 2*p * ((p-2)*B) := by ring
      _ ≤ 2*z * ((p - if p ∣ N then 1 else 2)*B) := by
        have hh : p-2 ≤ p - if p ∣ N then 1 else 2 := by split <;> omega
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hz') (Nat.mul_le_mul_right B hh)

set_option maxHeartbeats 1000000 in
/-- Conditional quantitative conclusion. The count is for ordered
pairs. The auxiliary multiplier z is at most the cube root of N. -/
theorem many (a : H1) (b : H2) (t : ℕ) (ht : 8 ≤ t) (h : ¬ t.Prime) :
    let N := 2*t
    ∃ z : ℕ, z^3 ≤ N ∧ N-9 < 100*z *
      ((Icc 5 (N-5)).filter fun x => x.Prime ∧ (N-x).Prime).card := by
  intro N
  let D := (Icc 2 N).filter fun p => p.Prime ∧ p^3 ≤ N
  let M := ∏ p ∈ D, p
  let good := fun x : ℕ => ∀ p ∈ D, x % p ≠ 0 ∧ x % p ≠ N % p
  let R := (Icc 5 (N-5)).filter good
  let K := (Icc 2 N).filter fun p => p.Prime ∧ N < p^3 ∧ p^2 ≤ N
  let B := R.filter fun x => ¬ x.Prime
  have hD : ∀ p ∈ D, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2.1
  have h₁ : 9 * (N-9) * ((range M).filter good).card < 10*M*R.card := a t ht h
  have h₂ : 25 * M * B.card ≤ 11 * (N-9) * ((range M).filter good).card := by
    have he : B.card =
        ∑ p ∈ K, ((Icc (max 5 (p^2)) (N-5)).filter fun x => good x ∧ p ∣ x).card :=
      progression_count N
    rw [he,show ((range M).filter good).card = _ from period N D hD]
    exact b t ht h
  have hN : 16 ≤ N := by unfold N; omega
  have symm (x : ℕ) (hx : x ∈ R) : x ≤ N ∧ N-x ∈ R := by
    obtain ⟨hm,hg⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    have hx' : x ≤ N := by omega
    exact ⟨hx',mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      fun p hp => (reflected hx' p).mpr (hg p hp)⟩⟩
  have hbal := balance N R symm
  let C := ((range M).filter good).card
  let G := (R.filter fun x => x.Prime ∧ (N-x).Prime).card
  have hle : R.card ≤ G + 2 * B.card := by
    rw [hbal]
    exact Nat.le_add_right _ _
  have gap : (N-9)*C < 50*M*G := by
    change 9 * (N-9)*C < 10*M*R.card at h₁
    change 25*M*B.card ≤ 11*(N-9)*C at h₂
    have aux := Nat.mul_le_mul_left (10*M) hle
    linarith only [h₁,h₂,aux]
  have hdne : D.Nonempty := ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,
    Nat.prime_two,by norm_num; omega⟩⟩
  let z := D.max' hdne
  have hz : z ∈ D := max'_mem D hdne
  have hz2 := (hD z hz).two_le
  have den : M ≤ 2*z*C := by
    unfold C
    rw [show ((range M).filter good).card = _ from period N D hD]
    exact density N (dvd_mul_right _ _) D z (by omega)
      (fun p hp => ⟨hD p hp,Or.inr (le_max' D p hp)⟩)
  have raw : N-9 < 100*z*G := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le C)
    calc
      _ < 50*M*G := gap
      _ ≤ 50*(2*z*C)*G := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ den)
      _ = 100*z*G*C := by ring
  refine ⟨z,(mem_filter.mp hz).2.2,lt_of_lt_of_le raw (Nat.mul_le_mul_left _ ?_)⟩
  exact card_le_card fun x hx => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2.H1 := by
  intro a b t ht h
  let N := 2*t
  obtain ⟨z,_,hz⟩ := many a b t ht h
  have pos : 0 < ((Icc 5 (N-5)).filter fun x => x.Prime ∧ (N-x).Prime).card := by
    by_contra! h0
    rw [show ((Icc 5 (2*t-5)).filter fun x => x.Prime ∧ (2*t-x).Prime).card = 0
      from Nat.eq_zero_of_le_zero h0,mul_zero] at hz
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨hm,hp,hq⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  have hN : 16 ≤ N := by unfold N; omega
  change ∃ p q : ℕ, 5 ≤ p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧ p+q = N
  rcases le_total x (N-x) with hle | hle
  · exact ⟨x,N-x,hl,hle,hp,hq,by omega⟩
  · exact ⟨N-x,x,by omega,hle,hq,hp,by omega⟩

end OMA.R_OeisA234642_conjecture_R2_H1_R3
