import OMAStatements.S_mo_415671_c2

-- Credit: @pankajarm
-- The mathematics is due to Max A. Alekseyev and Basile Beyer de Ryke,
-- Coprime matchings of divisor sets, arXiv 2610.37512v2, Lemmas 2.1, 4.1,
-- 5.1, Theorem 1.3 and Corollaries 1.4 and 5.2, and Nathan McNew and
-- Carl Pomerance, Matchable numbers, arXiv 2604.05304v2, Corollary 4.
-- Alekseyev answered MathOverflow 415671 in answer 516494 on 28 October 2026.
-- The parent by @Genbox in PR 80463 and the proof by @zarnab222-dev in
-- PR 82048 on 29 November 2026 cover the two examples. The criteria give
-- both examples here. The density proof uses finite sieves and the divergence
-- of the prime reciprocal sum. Only this Lean proof is claimed.

namespace OMA.S_mo_415671_c2

open Finset Filter
noncomputable section

-- The exponents in a multivariate binomial expansion index actual divisors.
lemma exponent_choice {m : ℕ} (hm : m ≠ 0)
    (k : ∀ p ∈ m.primeFactors, ℕ)
    (hk : ∀ p hp, k p hp ≤ m.factorization p) :
    ∃ d ∈ m.divisors, ∀ p hp, d.factorization p = k p hp := by
  let S := m.primeFactors
  let f := fun q : ↥S => q.val ^ k q.val q.property
  have hz : ∀ q : ↥S, f q ≠ 0 := fun q =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.property).ne_zero
  let d := ∏ q ∈ S.attach, f q
  have hd : d ≠ 0 := prod_ne_zero_iff.mpr fun q _ => hz q
  have hf (p : ℕ) (hp : p ∈ S) : d.factorization p = k p hp := by
    unfold d
    rw [Nat.factorization_prod_apply (fun q _ => hz q),
      sum_eq_single_of_mem (⟨p, hp⟩ : ↥S) (mem_attach _ _)]
    · exact Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors hp)
    · intro q _ hq
      have hne : q.val ≠ p := fun he => hq (Subtype.ext he)
      simp [f, (Nat.prime_of_mem_primeFactors q.property).factorization_pow, hne]
  refine ⟨d, Nat.mem_divisors.mpr ⟨(Nat.factorization_le_iff_dvd hd hm).mp ?_, hm⟩, hf⟩
  intro p
  by_cases hp : p ∈ S
  · exact (hf p hp).le.trans (hk p hp)
  ·
    unfold d
    rw [Nat.factorization_prod_apply (fun q _ => hz q)]
    apply le_trans (b := 0) _ (Nat.zero_le _)
    apply le_of_eq
    apply sum_eq_zero
    intro q _
    have hne : q.val ≠ p := by
      rintro rfl
      exact hp q.property
    simp [f, (Nat.prime_of_mem_primeFactors q.property).factorization_pow, hne]

lemma shift_span {m : ℕ} (hm : m ≠ 0) (x : Fin m.divisors.card → ℕ → ℂ)
    (c : Fin m.divisors.card → ℂ)
    (h : ∀ d ∈ m.divisors, ∑ t, c t * ∏ p ∈ m.primeFactors,
      (x t p - 1) ^ d.factorization p = 0) (d : ℕ) (hd : d ∈ m.divisors) :
    ∑ t, c t * ∏ p ∈ m.primeFactors, x t p ^ d.factorization p = 0 := by
  let S := m.primeFactors
  let R := fun p => range (d.factorization p + 1)
  let A := fun p i => (d.factorization p).choose i
  have expand (t : Fin m.divisors.card) :
      ∏ p ∈ S, x t p ^ d.factorization p =
      ∑ k ∈ S.pi R, (∏ q ∈ S.attach, (A q.val (k q.val q.property) : ℂ)) *
        ∏ q ∈ S.attach, (x t q.val - 1) ^ k q.val q.property := by
    calc
      _ = ∏ p ∈ S, ∑ i ∈ R p, (A p i : ℂ) * (x t p - 1) ^ i := by
        apply prod_congr rfl
        intro p _
        simpa [R, A, mul_comm] using add_pow (x t p - 1) 1 (d.factorization p)
      _ = _ := by
        rw [prod_sum]
        simp only [prod_mul_distrib]
  change ∑ t, c t * ∏ p ∈ S, x t p ^ d.factorization p = 0
  simp_rw [expand, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hd
  have hle := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hm hdn) hm).mpr hdn
  obtain ⟨u, hu, he⟩ := exponent_choice hm k fun p hp =>
    (Nat.le_of_lt_succ (mem_range.mp (mem_pi.mp hk p hp))).trans (hle p)
  simp_rw [← he]
  have hprod (t : Fin m.divisors.card) := prod_attach S
    (fun p => (x t p - 1) ^ u.factorization p)
  simp_rw [hprod]
  simp only [mul_left_comm (c _)]
  rw [← mul_sum]
  exact mul_eq_zero_of_right _ (h u hu)

def root (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

lemma root_order {p : ℕ} (hp : p.Prime) : IsPrimitiveRoot (root p) p :=
  Complex.isPrimitiveRoot_exp p hp.ne_zero

lemma exponent_bound {m : ℕ} (hm : m ≠ 0) (hM : MNumber m)
    {d : ℕ} (hd : d ∈ m.divisors) {p : ℕ} (hp : p.Prime) :
    d.factorization p < p := by
  have hdn := (Nat.mem_divisors.mp hd).1
  have hd0 := ne_zero_of_dvd_ne_zero hm hdn
  exact lt_of_le_of_lt ((Nat.factorization_le_iff_dvd hd0 hm).mpr hdn p)
    (lt_of_not_ge fun h => hM p hp ((hp.pow_dvd_iff_le_factorization hm).mpr h))

lemma isolate {m : ℕ} (d b : ℕ) {p : ℕ} (hp : p ∈ m.primeFactors) :
    (∏ q ∈ m.primeFactors, root q ^ (b * d.factorization q)) ^
      (∏ q ∈ m.primeFactors.erase p, q) =
    (root p ^ (b * ∏ q ∈ m.primeFactors.erase p, q)) ^ d.factorization p := by
  let P := ∏ q ∈ m.primeFactors.erase p, q
  rw [← prod_pow, prod_eq_single_of_mem p hp]
  · rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  · intro q hq hne
    have hdiv : q ∣ P := dvd_prod_of_mem (fun q => q) (mem_erase.mpr ⟨hne, hq⟩)
    rw [← pow_mul, (root_order (Nat.prime_of_mem_primeFactors hq)).pow_eq_one_iff_dvd]
    exact dvd_mul_of_dvd_right hdiv _

lemma base_inj {m b : ℕ} (hm : m ≠ 0) (hM : MNumber m) (hb : b.Coprime m) :
    Set.InjOn (fun d : ℕ => ∏ p ∈ m.primeFactors, root p ^ (b * d.factorization p))
      (m.divisors : Set ℕ) := by
  intro d hd e he heq
  dsimp only at heq
  have hd' := (Nat.mem_divisors.mp hd).1
  have he' := (Nat.mem_divisors.mp he).1
  apply Nat.eq_of_factorization_eq (ne_zero_of_dvd_ne_zero hm hd')
    (ne_zero_of_dvd_ne_zero hm he')
  intro p
  by_cases hp : p ∈ m.primeFactors
  · have pp := Nat.prime_of_mem_primeFactors hp
    have hc : (b * ∏ q ∈ m.primeFactors.erase p, q).Coprime p := by
      apply Nat.Coprime.mul_left
      · exact hb.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)
      · apply Nat.coprime_prod_left_iff.mpr
        intro q hq
        obtain ⟨hne, hq'⟩ := mem_erase.mp hq
        exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq') pp).mpr hne
    apply ((root_order pp).pow_of_coprime _ hc).pow_inj
      (exponent_bound hm hM hd pp) (exponent_bound hm hM he pp)
    rw [← isolate d b hp, ← isolate e b hp, heq]
  · have hzero (a : ℕ) (ha : a ∣ m) : a.factorization p = 0 := by
      by_contra h
      have hmem : p ∈ a.factorization.support := Finsupp.mem_support_iff.mpr h
      exact hp (Nat.primeFactors_mono ha hm hmem)
    rw [hzero d hd', hzero e he']

lemma perm_of_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (h : ∀ c : Fin N → ℂ, (∀ j, ∑ i, c i * A i j = 0) → c = 0) :
    ∃ s : Equiv.Perm (Fin N), ∀ j, A (s j) j ≠ 0 := by
  have hd : A.det ≠ 0 := by
    intro he
    obtain ⟨c, hc, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
    exact hc (h c (fun j => congrFun hz j))
  by_contra hn
  push Not at hn
  apply hd
  rw [Matrix.det_apply]
  apply sum_eq_zero
  intro s _
  obtain ⟨j, hj⟩ := hn s
  rw [prod_eq_zero (f := fun i => A (s i) i) (mem_univ j) hj, smul_zero]

lemma root_entry {m d : ℕ} (hm : m ≠ 0) (hd : d ∈ m.divisors) (u : ℕ)
    (hne : ∏ p ∈ m.primeFactors, (root p ^ u - 1) ^ d.factorization p ≠ 0) :
    d.Coprime u := by
  by_contra hc
  obtain ⟨p, hp, hpd, hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hdm := (Nat.mem_divisors.mp hd).1
  have hpm := hp.mem_primeFactors (hpd.trans hdm) hm
  apply hne
  apply prod_eq_zero hpm
  rw [((root_order hp).pow_eq_one_iff_dvd _).mpr hpu, sub_self]
  exact zero_pow (hp.factorization_pos_of_dvd (ne_zero_of_dvd_ne_zero hm hdm) hpd).ne'

lemma progression {m b : ℕ} (hm : m ≠ 0) (hM : MNumber m) (hb : b.Coprime m)
    (a : ℕ) : ∃ e : Fin m.divisors.card ≃ ↥m.divisors, ∀ t,
      Nat.Coprime (e t).val (a + b * t.val) := by
  let I := Fin m.divisors.card
  let e := m.divisors.equivFin.symm
  let x := fun (t : I) p => root p ^ (a + b * t.val)
  let A : Matrix I I ℂ := Matrix.of fun t j =>
    ∏ p ∈ m.primeFactors, (x t p - 1) ^ (e j).val.factorization p
  have left (c : I → ℂ) (hc : ∀ j, ∑ t, c t * A t j = 0) : c = 0 := by
    have vanish (d : ℕ) (hd : d ∈ m.divisors) :
        ∑ t, c t * ∏ p ∈ m.primeFactors, (x t p - 1) ^ d.factorization p = 0 := by
      obtain ⟨j, hj⟩ := e.surjective ⟨d, hd⟩
      simpa only [A, Matrix.of_apply, hj] using hc j
    let v := fun j => ∏ p ∈ m.primeFactors, root p ^ (b * (e j).val.factorization p)
    have hv : Function.Injective v := by
      intro i j hij
      exact e.injective (Subtype.ext
        (base_inj hm hM hb (e i).property (e j).property hij))
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hv
    intro j
    let z := ∏ p ∈ m.primeFactors, root p ^ (a * (e j).val.factorization p)
    have hz : z ≠ 0 := prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ ((root_order (Nat.prime_of_mem_primeFactors hp)).ne_zero
        (Nat.prime_of_mem_primeFactors hp).ne_zero)
    refine (mul_eq_zero.mp (show z * (∑ t, c t * v j ^ t.val) = 0 from ?_)).resolve_left hz
    rw [mul_sum]
    refine Eq.trans (sum_congr rfl ?_) (shift_span hm x c vanish (e j).val (e j).property)
    intro t _
    rw [mul_left_comm]
    apply congrArg (c t * ·)
    unfold z v
    rw [← prod_pow, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    unfold x
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  obtain ⟨s, hs⟩ := perm_of_left A left
  refine ⟨s.symm.trans e, fun t => root_entry hm (e (s.symm t)).property _ ?_⟩
  simpa only [A, Matrix.of_apply, x, Equiv.apply_symm_apply] using hs (s.symm t)

lemma count_pos {n : ℕ} (hn : n ≠ 0) : 0 < n.divisors.card :=
  card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩

lemma count_split {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    n.divisors.card = (n.factorization p + 1) * (n / p ^ n.factorization p).divisors.card := by
  have h := ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)).card_divisors_mul
  change (p ^ n.factorization p * (n / p ^ n.factorization p)).divisors.card = _ at h
  rw [show p ^ n.factorization p * (n / p ^ n.factorization p) = n from
    Nat.ordProj_mul_ordCompl_eq_self n p] at h
  rw [← ArithmeticFunction.sigma_zero_apply (p ^ n.factorization p), ArithmeticFunction.sigma_zero_apply_prime_pow hp] at h
  exact h

lemma count_mono {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) : d.divisors.card ≤ n.divisors.card :=
  card_le_card (Nat.divisors_subset_of_dvd hn hd)

lemma count_quotient {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    (n / p).divisors.card = n.divisors.card - n.divisors.card / (n.factorization p + 1) := by
  have he := hp.factorization_pos_of_dvd hn hpn
  have hq := ne_zero_of_dvd_ne_zero hn (Nat.div_dvd_of_dvd hpn)
  have hx : (n / p).factorization p = n.factorization p - 1 := by
    simp [Nat.factorization_div hpn, hp.factorization]
  have hy : n / p / p ^ (n / p).factorization p = n / p ^ n.factorization p := by
    rw [hx, Nat.div_div_eq_div_mul, ← pow_succ', Nat.sub_add_cancel he]
  rw [count_split hq hp, hy, hx, Nat.sub_add_cancel he, count_split hn hp,
    Nat.mul_div_cancel_left _ (Nat.succ_pos _), add_mul, one_mul]
  omega

lemma count_test {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hbad : p ^ p ∣ n) :
    n.divisors.card / p ≤ n.divisors.card / (n.factorization p + 1) ↔
    (n.factorization p + 1 - p) * (n / p ^ n.factorization p).divisors.card < p := by
  have he := (hp.pow_dvd_iff_le_factorization hn).mp hbad
  rw [count_split hn hp, Nat.mul_div_cancel_left _ (Nat.succ_pos _),
    ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp.pos]
  let T := (n / p ^ n.factorization p).divisors.card
  have h := Nat.sub_add_cancel (show p ≤ n.factorization p + 1 by omega)
  have h1 := congrArg (· * T) h
  unfold T at h1
  rw [add_mul] at h1
  rw [Nat.succ_mul (n / p ^ n.factorization p).divisors.card p,
    mul_comm (n / p ^ n.factorization p).divisors.card p]
  omega

lemma small_residual {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hbad : p ^ p ∣ n)
    (h : PrimeBound n) : (n / p ^ n.factorization p).divisors.card < p := by
  have he := (hp.pow_dvd_iff_le_factorization hn).mp hbad
  have hh := (count_test hn hp hbad).mp (h p hp ((dvd_pow_self p hp.ne_zero).trans hbad))
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hh

lemma tally_mem {P : ℕ → Prop} [DecidablePred P] {x : ℕ} :
    tally P x = ((Icc 1 x).filter P).card := by
  unfold tally
  congr 2

lemma scale (P : ℕ → Prop) {a : ℕ} (ha : 0 < a) (x : ℕ) :
    tally (fun n => a ∣ n ∧ P (n / a)) x = tally P (x / a) := by
  classical
  rw [tally_mem, tally_mem]
  symm
  apply card_bij (fun j _ => a * j)
  · intro j hj
    obtain ⟨hj, hP⟩ := mem_filter.mp hj
    obtain ⟨hj0, hjx⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hj0,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha).mp hjx⟩, dvd_mul_right _ _, by
        rw [Nat.mul_div_cancel_left _ ha]
        exact hP⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left ha he
  · intro n hn
    obtain ⟨hn, hd, hP⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnx⟩ := mem_Icc.mp hn
    exact ⟨n / a, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos
      (Nat.le_of_dvd hn0 hd) ha, Nat.div_le_div_right hnx⟩, hP⟩, Nat.mul_div_cancel' hd⟩

lemma tally_univ (x : ℕ) : tally (fun _ => True) x = x := by
  classical
  simp [tally_mem]

lemma count_multiples {a : ℕ} (ha : 0 < a) (x : ℕ) :
    tally (fun n => a ∣ n) x = x / a := by
  simpa [tally_univ] using scale (fun _ => True) ha x

lemma tally_congr {P Q : ℕ → Prop} {x : ℕ}
    (h : ∀ n, 0 < n → n ≤ x → (P n ↔ Q n)) : tally P x = tally Q x := by
  classical
  rw [tally_mem, tally_mem]
  congr 1
  ext n
  simp only [mem_filter, mem_Icc]
  exact and_congr_right fun hn => h n hn.1 hn.2

lemma tally_add (P Q : ℕ → Prop) (x : ℕ) :
    tally (fun n => P n ∧ Q n) x + tally (fun n => P n ∧ ¬ Q n) x = tally P x := by
  classical
  simp only [tally_mem, ← filter_filter]
  exact card_filter_add_card_filter_not Q

lemma tally_mono {P Q : ℕ → Prop} {x : ℕ}
    (h : ∀ n, 0 < n → n ≤ x → P n → Q n) : tally P x ≤ tally Q x := by
  classical
  rw [tally_mem, tally_mem]
  apply card_le_card
  intro n hn
  obtain ⟨hn, hP⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn, h n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hP⟩

lemma tally_union {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) (x : ℕ) :
    tally (fun n => ∃ i ∈ s, P i n) x ≤ ∑ i ∈ s, tally (P i) x := by
  classical
  simp only [tally_mem]
  refine le_trans (card_le_card (t := s.biUnion (fun i => (Icc 1 x).filter (P i))) ?_)
    (card_biUnion_le)
  intro n hn
  obtain ⟨hn, i, hi, hP⟩ := mem_filter.mp hn
  exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hn, hP⟩⟩

lemma div_error (x : ℕ) {a : ℕ} (ha : 0 < a) :
    |((x / a : ℕ) : ℝ) - (x : ℝ) / a| ≤ 1 := by
  have h : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : ((x / a : ℕ) : ℝ) * a ≤ x := by exact_mod_cast Nat.div_mul_le_self x a
  have h2 : (x : ℝ) < (((x / a : ℕ) : ℝ) + 1) * a := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (x / a))
  have hh := (le_div_iff₀ h).mpr h1
  have hh' := (div_lt_iff₀ h).mpr h2
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith

lemma sieve_split (s : Finset Nat.Primes) (p : Nat.Primes) (hp : p ∉ s)
    (f : Nat.Primes → ℕ) (x : ℕ) :
    tally (fun n => ∀ q ∈ insert p s, ¬ q.val ^ f q ∣ n) x +
      tally (fun n => ∀ q ∈ s, ¬ q.val ^ f q ∣ n) (x / p.val ^ f p) =
    tally (fun n => ∀ q ∈ s, ¬ q.val ^ f q ∣ n) x := by
  let P := fun n => ∀ q ∈ s, ¬ q.val ^ f q ∣ n
  let a := p.val ^ f p
  have ha : 0 < a := pow_pos p.property.pos _
  have eq1 : tally (fun n => ∀ q ∈ insert p s, ¬ q.val ^ f q ∣ n) x =
      tally (fun n => P n ∧ ¬ a ∣ n) x := by
    apply tally_congr
    intro n _ _
    simp [P, a, and_comm]
  have eq2 : tally (fun n => a ∣ n ∧ P (n / a)) x = tally (fun n => P n ∧ a ∣ n) x := by
    apply tally_congr
    intro n _ _
    rw [and_comm (a := P n)]
    refine and_congr_right fun hd => ?_
    unfold P
    apply forall_congr'
    intro q
    apply forall_congr'
    intro hq
    have hne : q.val ≠ p.val := fun he => hp (Subtype.ext he ▸ hq)
    have hc := Nat.coprime_pow_primes (f q) (f p) q.property p.property hne
    have h := hc.dvd_mul_left (n := n / a)
    change q.val ^ f q ∣ a * (n / a) ↔ _ at h
    rw [Nat.mul_div_cancel' hd] at h
    exact not_congr h.symm
  rw [eq1, ← scale P ha x, eq2, add_comm]
  exact tally_add P (fun n => a ∣ n) x

lemma finite_sieve (s : Finset Nat.Primes) (f : Nat.Primes → ℕ)
    (x : ℕ) :
    |(tally (fun n => ∀ p ∈ s, ¬ p.val ^ f p ∣ n) x : ℝ) -
      x * ∏ p ∈ s, (1 - 1 / (p.val : ℝ) ^ f p)| ≤ 3 ^ s.card := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [tally_univ]
  | @insert p s hp ih =>
    let A := fun s : Finset Nat.Primes => fun n => ∀ q ∈ s, ¬ q.val ^ f q ∣ n
    let V := fun s : Finset Nat.Primes => ∏ q ∈ s, (1 - 1 / (q.val : ℝ) ^ f q)
    let a := p.val ^ f p
    have ha : 0 < a := pow_pos p.property.pos _
    have hv : 0 ≤ V s ∧ V s ≤ 1 := by
      have h (q : Nat.Primes) : 0 ≤ 1 - 1 / (q.val : ℝ) ^ f q ∧
          1 - 1 / (q.val : ℝ) ^ f q ≤ 1 := by
        have hq : (1 : ℝ) ≤ q.val := by exact_mod_cast q.property.one_lt.le
        exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ hq)
          (by positivity)), sub_le_self _ (by positivity)⟩
      exact ⟨prod_nonneg fun q _ => (h q).1, prod_le_one (fun q _ => (h q).1) (fun q _ => (h q).2)⟩
    have split : (tally (A (insert p s)) x : ℝ) + tally (A s) (x / a) =
        tally (A s) x := by exact_mod_cast sieve_split s p hp f x
    have hv' : V (insert p s) = (1 - 1 / (a : ℝ)) * V s := by
      simp [V, a, prod_insert hp]
    change |(tally (A (insert p s)) x : ℝ) - x * V (insert p s)| ≤ _
    rw [hv', card_insert_of_notMem hp, pow_succ]
    rw [show (tally (A (insert p s)) x : ℝ) - x * ((1 - 1 / (a : ℝ)) * V s) =
      (tally (A s) x - (x : ℝ) * V s) -
      (tally (A s) (x / a) - ((x / a : ℕ) : ℝ) * V s) +
      ((x : ℝ) / a - ((x / a : ℕ) : ℝ)) * V s by
        rw [← split]
        ring]
    have h0 : |((x : ℝ) / a - ((x / a : ℕ) : ℝ)) * V s| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hv.1, abs_sub_comm]
      exact mul_le_one₀ (div_error x ha) hv.1 hv.2
    have h1 := abs_sub (tally (A s) x - (x : ℝ) * V s)
      (tally (A s) (x / a) - ((x / a : ℕ) : ℝ) * V s)
    have h2 := abs_add_le (tally (A s) x - (x : ℝ) * V s -
      (tally (A s) (x / a) - ((x / a : ℕ) : ℝ) * V s))
      (((x : ℝ) / a - ((x / a : ℕ) : ℝ)) * V s)
    have hx := ih x
    have hy := ih (x / a)
    change |(tally (A s) x : ℝ) - x * V s| ≤ _ at hx
    change |(tally (A s) (x / a) : ℝ) - ((x / a : ℕ) : ℝ) * V s| ≤ _ at hy
    have hp' : (1 : ℝ) ≤ 3 ^ s.card := one_le_pow₀ (by norm_num)
    exact h2.trans ((add_le_add (h1.trans (add_le_add hx hy)) h0).trans (by linarith))

lemma thin_sieve (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset Nat.Primes, ∏ p ∈ s, (1 - 1 / (p.val : ℝ)) < ε := by
  obtain ⟨s, hs⟩ : ∃ s : Finset Nat.Primes, -Real.log ε < ∑ p ∈ s, 1 / (p.val : ℝ) := by
    by_contra hn
    push Not at hn
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun p => by positivity) hn)
  refine ⟨s, ?_⟩
  calc
    _ ≤ ∏ p ∈ s, Real.exp (-(1 / (p.val : ℝ))) := by
      apply Finset.prod_le_prod
      · intro p _
        exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast p.property.one_le)
          (by positivity))
      · intro p _
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (p.val : ℝ)))
    _ < ε := by
      rw [← Real.exp_sum, sum_neg_distrib, ← Real.exp_log hε]
      exact Real.exp_lt_exp.mpr (by linarith)

lemma sieve_prop (s : Finset Nat.Primes) (f : Nat.Primes → ℕ) :
    Tendsto (fun x : ℕ => (tally (fun n => ∀ p ∈ s, ¬ p.val ^ f p ∣ n) x : ℝ) / x)
      atTop (nhds (∏ p ∈ s, (1 - 1 / (p.val : ℝ) ^ f p))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (3 ^ s.card : ℝ)).eventually (gt_mem_nhds hε)]
    with x hx h
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  rw [Real.dist_eq, div_sub' hx'.ne', abs_div, abs_of_pos hx']
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (finite_sieve s f x) hx'.le) h

lemma small_count (k : ℕ) :
    Tendsto (fun x : ℕ => (tally (fun n => n.divisors.card ≤ k) x : ℝ) / x)
      atTop (nhds 0) := by
  induction k with
  | zero =>
    have h (x : ℕ) : tally (fun n => n.divisors.card ≤ 0) x = 0 := by
      classical
      rw [tally_mem, card_filter_eq_zero_iff]
      exact fun _ hn => not_le.mpr (count_pos (Nat.ne_of_gt (mem_Icc.mp hn).1))
    simp only [h, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  | succ k ih =>
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨s, hs⟩ := thin_sieve (ε / 2) (by positivity)
    let P := fun n => ∀ p ∈ s, ¬p.val ∣ n
    let Q := fun p : Nat.Primes => fun n => p.val ∣ n ∧ (n / p.val).divisors.card ≤ k
    have hb (x : ℕ) : tally (fun n => n.divisors.card ≤ k+1) x ≤
        tally P x + ∑ p ∈ s, tally (Q p) x := by
      have he : tally (fun n => n.divisors.card ≤ k+1 ∧ P n) x +
          tally (fun n => n.divisors.card ≤ k+1 ∧ ¬ P n) x =
          tally (fun n => n.divisors.card ≤ k+1) x := tally_add _ _ _
      rw [← he]
      refine add_le_add (tally_mono fun _ _ _ h => h.2) (le_trans ?_ (tally_union s Q x))
      apply tally_mono
      intro n hn _ h
      obtain ⟨h1, h2⟩ := h
      unfold P at h2
      push Not at h2
      obtain ⟨p, hp, hpd⟩ := h2
      refine ⟨p, hp, hpd, ?_⟩
      have hl : n / p.val < n := Nat.div_lt_self hn p.property.one_lt
      have hh := card_lt_card (s := (n / p.val).divisors) (t := n.divisors)
        ⟨Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd hpd), by
          intro hsub
          have hn' := hsub (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩)
          exact hl.not_ge (Nat.divisor_le hn')⟩
      omega
    have hP : Tendsto (fun x : ℕ => (tally P x : ℝ) / x) atTop
        (nhds (∏ p ∈ s, (1 - 1 / (p.val : ℝ)))) := by
      simpa [P] using sieve_prop s (fun _ => 1)
    have hS : Tendsto (fun x : ℕ => ∑ p ∈ s, (tally (Q p) x : ℝ) / x) atTop (nhds 0) := by
      have hQ (p : Nat.Primes) : Tendsto (fun x : ℕ => (tally (Q p) x : ℝ) / x)
          atTop (nhds 0) := by
        have ht : Tendsto (fun x : ℕ => x / p.val) atTop atTop := by
          apply tendsto_atTop.2
          intro b
          filter_upwards [eventually_ge_atTop (b * p.val)] with x hx
          exact (Nat.le_div_iff_mul_le p.property.pos).mpr hx
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ih.comp ht)
        · exact Eventually.of_forall fun x => by positivity
        · filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
          dsimp [Q]
          rw [scale (fun n => n.divisors.card ≤ k) (a := p.val) p.property.pos x]
          have hxx : (0 : ℝ) < x := by exact_mod_cast hx
          have hy : (x / p.val : ℕ) ≤ x := Nat.div_le_self _ _
          by_cases h0 : x / p.val = 0
          · simp [h0, tally_mem]
          · exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero h0)
              (by exact_mod_cast hy)
      simpa using tendsto_finsetSum s (fun p _ => hQ p)
    filter_upwards [hP.eventually (gt_mem_nhds hs), hS.eventually (gt_mem_nhds
      (show (0 : ℝ) < ε / 2 by positivity))] with x h1 h2
    have hh : (tally (fun n => n.divisors.card ≤ k+1) x : ℝ) / x ≤
        (tally P x : ℝ) / x + ∑ p ∈ s, (tally (Q p) x : ℝ) / x := by
      rw [← sum_div, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hb x) (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hh.trans_lt (by linarith)

def weight (p : Nat.Primes) : ℝ := 1 / (p.val : ℝ) ^ p.val

lemma weight_nonneg (p : Nat.Primes) : 0 ≤ weight p := by unfold weight; positivity

lemma weight_bound (s : Finset Nat.Primes) : ∑ p ∈ s, weight p ≤ 1 / 4 + 1 / 18 := by
  let g := fun n : ℕ => (1 / 3 : ℝ) ^ n
  let t := s.filter fun p => p.val ≠ 2
  have hl : ∑ p ∈ t, weight p ≤ 1 / 18 := by
    have hh : ∑ p ∈ t, weight p ≤ (1 / 3 : ℝ) ^ 3 * ∑ p ∈ t, g (p.val - 3) := by
      rw [mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have h2 := p.property.two_le
      have h3 : 3 ≤ p.val := by have := (mem_filter.mp hp).2; omega
      have hp' : (3 : ℝ) ≤ p.val := by exact_mod_cast h3
      rw [show g (p.val - 3) = (1 / 3 : ℝ) ^ (p.val - 3) from rfl, ← pow_add,
        Nat.add_sub_of_le h3, div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hp' _)
    have hi : Set.InjOn (fun p : Nat.Primes => p.val - 3) (t : Set Nat.Primes) := by
      intro p hp q hq he
      dsimp only at he
      have hp2 := p.property.two_le
      have hq2 := q.property.two_le
      have hp3 := (mem_filter.mp hp).2
      have hq3 := (mem_filter.mp hq).2
      exact Subtype.ext (by omega)
    have hg : Summable g := summable_geometric_of_abs_lt_one (by norm_num)
    have hsum : ∑ p ∈ t, g (p.val - 3) ≤ 3 / 2 := by
      rw [← sum_image hi]
      apply le_trans (hg.sum_le_tsum _ (fun n _ => by unfold g; positivity))
      unfold g
      rw [tsum_geometric_of_abs_lt_one (by norm_num)]
      norm_num
    exact hh.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans (by norm_num))
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  have ht : t = s.erase two := by
    ext p
    unfold t
    rw [mem_filter, mem_erase, and_comm]
    exact and_congr (not_congr ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩) Iff.rfl
  rw [ht] at hl
  by_cases h : two ∈ s
  · rw [← add_sum_erase s weight h]
    exact add_le_add (by norm_num [weight, two]) hl
  · rw [erase_eq_of_notMem h] at hl
    linarith

lemma weight_summable : Summable weight :=
  summable_of_sum_le weight_nonneg weight_bound

lemma product_convergence : HasProd (fun p : Nat.Primes => 1 - weight p) primeProduct := by
  have h := Real.multipliable_one_add_of_summable weight_summable.neg
  simp only [← sub_eq_add_neg] at h
  exact h.hasProd

-- Arithmetic for the partition into residue classes and a short final interval.
def blockValue (p T e t : ℕ) : ℕ :=
  if e = 0 then p * (t + 1) else if e < p then e + p * t else e * T + t + 1

lemma block_bounds {p T c e t : ℕ} (hp : 0 < p) (he : e < p + c) (ht : t < T) :
    1 ≤ blockValue p T e t ∧ blockValue p T e t ≤ (p+c)*T ∧
    (blockValue p T e t ≤ p*T ↔ e < p) := by
  unfold blockValue
  split
  · have h := Nat.mul_le_mul_left p (show t+1 ≤ T by omega)
    have h' := Nat.mul_le_mul_right T (show p ≤ p+c by omega)
    have h0 := Nat.mul_pos hp (show 0 < t+1 by omega)
    omega
  · split
    · have h := Nat.mul_le_mul_left p (show t+1 ≤ T by omega)
      have h' := Nat.mul_le_mul_right T (show p ≤ p+c by omega)
      rw [mul_add, mul_one] at h
      omega
    · have h := Nat.mul_le_mul_right T (show e+1 ≤ p+c by omega)
      have h' := Nat.mul_le_mul_right T (show p ≤ e by omega)
      rw [add_mul, one_mul] at h
      omega

lemma block_mod {p T e t : ℕ} (_hp : 0 < p) (he : e < p) :
    blockValue p T e t % p = e := by
  by_cases h : e = 0
  · simp [blockValue, h]
  · rw [blockValue, if_neg h, if_pos he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]

lemma block_injective {p T c : ℕ} (hp : 0 < p) (hT : 0 < T) :
    Function.Injective (fun i : Fin (p+c) × Fin T => blockValue p T i.1.val i.2.val) := by
  rintro ⟨e,t⟩ ⟨f,u⟩ h
  change blockValue p T e.val t.val = blockValue p T f.val u.val at h
  have h1 := (block_bounds hp e.isLt t.isLt).2.2
  have h2 := (block_bounds hp f.isLt u.isLt).2.2
  rw [h] at h1
  by_cases he : e.val < p
  · have hf := h2.mp (h1.mpr he)
    have hef : e.val = f.val := by
      rw [← block_mod (T := T) (t := t.val) hp he, h, block_mod hp hf]
    apply Prod.ext (Fin.ext hef)
    apply Fin.ext
    change t.val = u.val
    rw [← hef] at h
    by_cases h0 : e.val = 0
    · simp only [blockValue, h0, if_true] at h
      have := Nat.eq_of_mul_eq_mul_left hp h
      omega
    · simp only [blockValue, h0, if_false, he, if_true] at h
      exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)
  · have hf : ¬ f.val < p := fun hf => he (h1.mp (h2.mpr hf))
    have he0 : e.val ≠ 0 := by omega
    have hf0 : f.val ≠ 0 := by omega
    simp only [blockValue, he0, hf0, he, hf, if_false] at h
    have hdiv (a b : ℕ) (hb : b < T) : (a*T+b)/T = a := by
      rw [add_comm, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt hb, zero_add]
    have hef : e.val = f.val := by
      rw [← hdiv e.val t.val t.isLt, ← hdiv f.val u.val u.isLt, Nat.add_right_cancel h]
    apply Prod.ext (Fin.ext hef)
    apply Fin.ext
    change t.val = u.val
    rw [hef] at h
    omega

lemma block_coprime {p T c e t : ℕ} (hp : p.Prime) (hc : c*T < p)
    (he : e < p+c) (ht : t < T) : (p ^ e).Coprime (blockValue p T e t) := by
  by_cases h0 : e = 0
  · simp [h0]
  have hnd : ¬p ∣ blockValue p T e t := by
    by_cases h : e < p
    · rw [Nat.dvd_iff_mod_eq_zero, block_mod hp.pos h]
      exact h0
    · have h1 := (block_bounds hp.pos he ht).2
      have h2 : p*T < blockValue p T e t := lt_of_not_ge (fun h' => h (h1.2.mp h'))
      rw [add_mul] at h1
      intro hd
      have hd' := Nat.dvd_sub hd (dvd_mul_right p T)
      have hl : 0 < blockValue p T e t - p*T := by omega
      have := Nat.le_of_dvd hl hd'
      omega
  exact (hp.coprime_pow_of_not_dvd hnd).symm

lemma match_arrays {n : ℕ} {ι : Type*} [Fintype ι] (hc : Fintype.card ι = n.divisors.card)
    (d y : ι → ℕ) (hd : ∀ i, d i ∈ n.divisors) (hy : ∀ i, y i ∈ Icc 1 n.divisors.card)
    (id : Function.Injective d) (iy : Function.Injective y)
    (hcop : ∀ i, (d i).Coprime (y i)) : Matchable n := by
  have b1 : Function.Bijective (fun i => (⟨d i, hd i⟩ : ↥n.divisors)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun _ _ h => id (congrArg Subtype.val h), by simpa using hc⟩
  have b2 : Function.Bijective (fun i => (⟨y i, hy i⟩ : ↥(Icc 1 n.divisors.card))) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun _ _ h => iy (congrArg Subtype.val h), by simpa using hc⟩
  classical
  let f := fun a => if ha : a ∈ n.divisors then y ((Equiv.ofBijective _ b1).symm ⟨a, ha⟩) else 0
  have he (i : ι) : f (d i) = y i := by
    simp only [f, dif_pos (hd i)]
    exact congrArg y ((Equiv.ofBijective _ b1).symm_apply_apply i)
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, hi⟩ := b1.surjective ⟨a, ha⟩
    have h := congrArg Subtype.val hi
    change d i = a at h
    rw [← h, he]
    exact hy i
  · intro a ha b hb h
    obtain ⟨i, hi⟩ := b1.surjective ⟨a, ha⟩
    obtain ⟨j, hj⟩ := b1.surjective ⟨b, hb⟩
    have h1 : d i = a := congrArg Subtype.val hi
    have h2 : d j = b := congrArg Subtype.val hj
    rw [← h1, ← h2, he, he] at h
    rw [← h1, ← h2, iy h]
  · intro b hb
    obtain ⟨i, hi⟩ := b2.surjective ⟨b, hb⟩
    exact ⟨d i, hd i, (he i).trans (congrArg Subtype.val hi)⟩
  · intro a ha
    obtain ⟨i, hi⟩ := b1.surjective ⟨a, ha⟩
    have h : d i = a := congrArg Subtype.val hi
    rw [← h, he]
    exact hcop i

-- A finite union suffices for the power divisibility events in any initial interval.
lemma power_union (x : ℕ) (s : Finset Nat.Primes) :
    ∃ t : Finset Nat.Primes, Disjoint t s ∧
      (tally (fun n => ∃ p : Nat.Primes, p ∉ s ∧ p.val ^ p.val ∣ n) x : ℝ) ≤
        x * ∑ p ∈ t, weight p := by
  let t : Finset Nat.Primes := ((range (x + 1)).filter Nat.Prime).attach.image
    (fun p => (⟨p.val, (mem_filter.mp p.property).2⟩ : Nat.Primes)) \ s
  refine ⟨t, sdiff_disjoint, ?_⟩
  let P := fun (p : Nat.Primes) (n : ℕ) => p.val ^ p.val ∣ n
  have h : tally (fun n => ∃ p : Nat.Primes, p ∉ s ∧ P p n) x ≤
      tally (fun n => ∃ p ∈ t, P p n) x := by
    apply tally_mono
    rintro n hn hx ⟨p, hp, hd⟩
    have hle := (Nat.le_of_dvd hn ((dvd_pow_self p.val p.property.ne_zero).trans hd)).trans hx
    have hmem : p.val ∈ (range (x + 1)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), p.property⟩
    exact ⟨p, mem_sdiff.mpr ⟨mem_image.mpr ⟨⟨p.val, hmem⟩, mem_attach _ _, rfl⟩, hp⟩, hd⟩
  apply le_trans (Nat.cast_le.mpr (h.trans (tally_union t P x)))
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have hp : 0 < p.val ^ p.val := pow_pos p.property.pos _
  change (tally (fun n => p.val ^ p.val ∣ n) x : ℝ) ≤ _
  rw [count_multiples hp, weight, mul_one_div, ← Nat.cast_pow]
  apply (le_div_iff₀ (by exact_mod_cast hp)).mpr
  exact_mod_cast Nat.div_mul_le_self x (p.val ^ p.val)


lemma subset_capacity {s t : Finset ℕ} {f : ℕ → ℕ}
    (hf : Set.SurjOn f (s : Set ℕ) (t : Set ℕ)) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ d ∈ s, Q (f d) → P d) :
    (t.filter Q).card ≤ (s.filter P).card := by
  apply le_trans (card_le_card (t := (s.filter P).image f) ?_) card_image_le
  intro a ha
  obtain ⟨ha, hq⟩ := mem_filter.mp ha
  obtain ⟨d, hd, he⟩ := hf ha
  exact mem_image.mpr ⟨d, mem_filter.mpr ⟨hd, h d hd (he.symm ▸ hq)⟩, he⟩

lemma product_estimate (s : Finset Nat.Primes) :
    1 - ∑ p ∈ s, weight p ≤ ∏ p ∈ s, (1 - weight p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have h1 : weight p ≤ 1 := by
      have h := weight_bound {p}
      rw [sum_singleton] at h
      linarith
    have h2 := Finset.sum_nonneg (s := s) (fun q _ => weight_nonneg q)
    have h3 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h1)
    nlinarith [mul_nonneg (weight_nonneg p) h2]

lemma product_floor : 1 - (1 / 4 + 1 / 18) ≤ primeProduct := by
  apply ge_of_tendsto product_convergence
  exact Eventually.of_forall fun s =>
    (sub_le_sub_left (weight_bound s) 1).trans (product_estimate s)


-- For a fixed prime, a bound on the divisor count after removing its powers
-- still gives a set of density zero.
lemma residual_zero (p : Nat.Primes) (k : ℕ) :
    Tendsto (fun x : ℕ => (tally (fun n => (n / p.val ^ n.factorization p.val).divisors.card ≤ k) x : ℝ) / x)
      atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt (2 / ε) hp
  have ha : 0 < p.val ^ B := pow_pos p.property.pos _
  let P := fun n : ℕ => (n / p.val ^ n.factorization p.val).divisors.card ≤ k
  let Q := fun n : ℕ => p.val ^ B ∣ n
  let R := fun n : ℕ => n.divisors.card ≤ B * k
  have hc (x : ℕ) : tally P x ≤ x / p.val ^ B + tally R x := by
    rw [← tally_add P Q, ← count_multiples ha]
    apply add_le_add
    · exact tally_mono fun _ _ _ h => h.2
    · apply tally_mono
      rintro n hn _ ⟨h, hq⟩
      have he : n.factorization p.val < B :=
        lt_of_not_ge fun he => hq ((p.property.pow_dvd_iff_le_factorization hn.ne').mpr he)
      unfold R
      rw [count_split hn.ne' p.property]
      exact Nat.mul_le_mul he h
  filter_upwards [(small_count (B*k)).eventually (gt_mem_nhds
    (show (0 : ℝ) < ε / 2 by positivity)), eventually_gt_atTop (0 : ℕ)] with x hx hx0
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx0
  have h1 : ((x / p.val ^ B : ℕ) : ℝ) / x ≤ 1 / (p.val : ℝ) ^ B := by
    rw [div_le_div_iff₀ hx' (by positivity), one_mul, ← Nat.cast_pow]
    exact_mod_cast Nat.div_mul_le_self x (p.val ^ B)
  have h2 : 1 / (p.val : ℝ) ^ B < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ hε] at hB
    linarith
  have h3 : (tally P x : ℝ) / x ≤ ((x / p.val ^ B : ℕ) : ℝ) / x + (tally R x : ℝ) / x := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc x) hx'.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact h3.trans_lt (by unfold R; linarith)

lemma sparse_union {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ s, Tendsto (fun x : ℕ => (tally (P i) x : ℝ) / x) atTop (nhds 0)) :
    Tendsto (fun x : ℕ => (tally (fun n => ∃ i ∈ s, P i n) x : ℝ) / x)
      atTop (nhds 0) := by
  have hs := tendsto_finsetSum s h
  rw [Finset.sum_const_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
  · exact Eventually.of_forall fun x => by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (tally_union s P x)) (by positivity)

lemma power_tail (x : ℕ) (s : Finset Nat.Primes) :
    (tally (fun n => ∃ p : Nat.Primes, p ∉ s ∧ p.val ^ p.val ∣ n) x : ℝ) ≤
      x * ((∑' p, weight p) - ∑ p ∈ s, weight p) := by
  obtain ⟨t, hd, ht⟩ := power_union x s
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_sub_iff_add_le, ← sum_union hd]
  exact weight_summable.sum_le_tsum _ (fun p _ => weight_nonneg p)

lemma residual_ge {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hqbad : q ^ q ∣ n) :
    q < (n / p ^ n.factorization p).divisors.card := by
  have hdiv : q ^ q ∣ n / p ^ n.factorization p :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hqbad (fun h => hne (Nat.prime_eq_prime_of_dvd_pow hp hq h).symm)
  have h := count_mono (ne_zero_of_dvd_ne_zero hn (Nat.ordCompl_dvd n p)) hdiv
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hq] at h
  exact h

lemma prime_criterion {n : ℕ} (hn : n ≠ 0) : PrimeBound n ↔ MNumber n ∨ Exceptional n := by
  constructor
  · intro h
    by_cases hm : MNumber n
    · exact Or.inl hm
    right
    unfold MNumber at hm
    push Not at hm
    obtain ⟨p, hp, hb⟩ := hm
    refine ⟨p, hp, hb, ?_, (count_test hn hp hb).mp (h p hp ((dvd_pow_self p hp.ne_zero).trans hb))⟩
    intro q hq hqb
    by_contra hne
    have h1 := (residual_ge hn hp hq hne hqb).trans (small_residual hn hp hb h)
    have h2 := (residual_ge hn hq hp (Ne.symm hne) hb).trans (small_residual hn hq hqb h)
    exact (lt_asymm h1 h2)
  · intro h p hp _
    by_cases hb : p ^ p ∣ n
    · rcases h with hm | ⟨q, _, _, hu, hc⟩
      · exact (hm p hp hb).elim
      have heq := hu p hp hb
      subst q
      exact (count_test hn hp hb).mpr hc
    have he := mt (hp.pow_dvd_iff_le_factorization hn).mpr hb
    exact Nat.div_le_div_left (by omega) (Nat.succ_pos _)

lemma divisor_criterion {n : ℕ} (hn : n ≠ 0) : PrimeBound n ↔ DivisorBound n := by
  constructor
  · intro h k hk _ hkn
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hpn := hpk.trans hkn
    have h1 := count_mono (ne_zero_of_dvd_ne_zero hn (Nat.div_dvd_of_dvd hpn))
      (Nat.div_dvd_div_left hkn hpk)
    have h2 := Nat.div_le_div_left (Nat.le_of_dvd (by omega : 0 < k) hpk) hp.pos (a := n.divisors.card)
    rw [count_quotient hn hp hpn] at h1
    have h3 := h p hp hpn
    omega
  · intro h p hp hpn
    have h1 := h p hp.one_lt hp.squarefree hpn
    rw [count_quotient hn hp hpn] at h1
    have h2 := Nat.div_le_self n.divisors.card p
    omega

lemma necessary {n : ℕ} (hn : n ≠ 0) (h : Matchable n) : PrimeBound n := by
  obtain ⟨f, hf, hcop⟩ := h
  intro p hp _
  have h1 := subset_capacity hf.surjOn (fun d => ¬ p ∣ d) (fun y => p ∣ y) (by
    intro d hd hy hpd
    exact hp.not_dvd_one ((Nat.dvd_gcd hpd hy).trans (hcop d hd).dvd))
  have h2 : n.divisors.filter (fun d => ¬ p ∣ d) ⊆ (n / p ^ n.factorization p).divisors := by
    intro d hd
    obtain ⟨hd, hpd⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.mem_divisors.mp hd).1 hpd,
      ne_zero_of_dvd_ne_zero hn (Nat.ordCompl_dvd n p)⟩
  have h3 := h1.trans (card_le_card h2)
  rw [← count_multiples hp.pos n.divisors.card]
  conv_rhs => rw [count_split hn hp, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  rw [tally_mem]
  exact h3

lemma block_partner {m p : ℕ} (hm : m ≠ 0) (hM : MNumber m) (_hp : p.Prime)
    (hpm : p.Coprime m) (e : ℕ) :
    ∃ f : Fin m.divisors.card ≃ ↥m.divisors, ∀ t, (f t).val.Coprime
      (blockValue p m.divisors.card e t.val) := by
  by_cases h0 : e = 0
  · obtain ⟨f, hf⟩ := progression hm hM (Nat.coprime_one_left m) 1
    refine ⟨f, fun t => ?_⟩
    have h := hpm.symm.of_dvd_left (Nat.mem_divisors.mp (f t).property).1
    simpa [blockValue, h0, add_comm] using h.mul_right (hf t)
  by_cases he : e < p
  · simpa [blockValue, h0, he] using progression hm hM hpm e
  · simpa [blockValue, h0, he, add_assoc, add_comm, add_left_comm] using
      progression hm hM (Nat.coprime_one_left m) (e * m.divisors.card + 1)

lemma exceptional_match {n : ℕ} (hn : n ≠ 0) (h : Exceptional n) : Matchable n := by
  obtain ⟨p, hp, hb, hu, hc⟩ := h
  let m := n / p ^ n.factorization p
  let c := n.factorization p + 1 - p
  have hpm : p.Coprime m := Nat.coprime_ordCompl hp hn
  have hmd : m ∣ n := Nat.ordCompl_dvd n p
  have hm := ne_zero_of_dvd_ne_zero hn hmd
  have hM : MNumber m := by
    intro q hq hqb
    have he := hu q hq (hqb.trans hmd)
    subst q
    exact hp.coprime_iff_not_dvd.mp hpm ((dvd_pow_self p hp.ne_zero).trans hqb)
  have he := (hp.pow_dvd_iff_le_factorization hn).mp hb
  have hlen : p+c = n.factorization p + 1 := by unfold c; omega
  have hcard : (p+c)*m.divisors.card = n.divisors.card := by
    rw [hlen, count_split hn hp]
  choose f hf using (block_partner hm hM hp hpm)
  let I := Fin (p+c) × Fin m.divisors.card
  let d := fun i : I => p ^ i.1.val * (f i.1.val i.2).val
  let y := fun i : I => blockValue p m.divisors.card i.1.val i.2.val
  refine match_arrays (by simp [I, hcard]) d y ?_ ?_ ?_ (block_injective hp.pos (count_pos hm)) ?_
  · intro i
    have hpow : p ^ i.1.val ∣ p ^ n.factorization p :=
      pow_dvd_pow p (by have hi := i.1.isLt; omega)
    have hd := (Nat.mem_divisors.mp (f i.1.val i.2).property).1
    exact Nat.mem_divisors.mpr ⟨(mul_dvd_mul hpow hd).trans
      (dvd_of_eq (Nat.ordProj_mul_ordCompl_eq_self n p)), hn⟩
  · intro i
    have hi := block_bounds hp.pos i.1.isLt i.2.isLt
    rw [← hcard]
    exact mem_Icc.mpr ⟨hi.1, hi.2.1⟩
  · have hval (i : I) : (d i).factorization p = i.1.val := by
      have hd := (Nat.mem_divisors.mp (f i.1.val i.2).property).1
      have hnd := hp.coprime_iff_not_dvd.mp (hpm.of_dvd_right hd)
      unfold d
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (ne_zero_of_dvd_ne_zero hm hd)]
      simp [hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hnd]
    rintro ⟨e,t⟩ ⟨u,v⟩ h
    have eq := (hval (e,t)).symm.trans ((congrArg (fun z => z.factorization p) h).trans (hval (u,v)))
    have heu : e = u := Fin.ext eq
    subst u
    have ht := mul_left_cancel₀ (pow_ne_zero e.val hp.ne_zero) h
    exact Prod.ext rfl ((f e.val).injective (Subtype.ext ht))
  · intro i
    exact (block_coprime hp hc i.1.isLt i.2.isLt).mul_left (hf i.1.val i.2)

lemma match_iff {n : ℕ} (hn : n ≠ 0) : Matchable n ↔ PrimeBound n := by
  refine ⟨necessary hn, fun h => ?_⟩
  rcases (prime_criterion hn).mp h with hm | hx
  · obtain ⟨f, hf⟩ := progression hn hm (Nat.coprime_one_left n) 1
    refine match_arrays (Fintype.card_fin _) (fun t => (f t).val) (fun t => t.val + 1)
      (fun t => (f t).property) (fun t => mem_Icc.mpr ⟨by omega, t.isLt⟩)
      (fun _ _ h => f.injective (Subtype.ext h))
      (fun _ _ h => Fin.ext (Nat.add_right_cancel h)) ?_
    intro t
    simpa [add_comm] using hf t
  · exact exceptional_match hn hx

lemma hereditary {n d : ℕ} (hn : n ≠ 0) (h : Matchable n) (hd : d ∣ n) : Matchable d := by
  have hd0 := ne_zero_of_dvd_ne_zero hn hd
  apply (match_iff hd0).mpr
  intro p hp _
  by_cases hb : p ^ p ∣ d
  · apply (count_test hd0 hp hb).mpr
    have h1 := (count_test hn hp (hb.trans hd)).mp
      (necessary hn h p hp ((dvd_pow_self p hp.ne_zero).trans (hb.trans hd)))
    have h2 := count_mono (ne_zero_of_dvd_ne_zero hn (Nat.ordCompl_dvd n p))
      (Nat.ordCompl_dvd_ordCompl_of_dvd hd p)
    have h3 := (hp.pow_dvd_iff_le_factorization hn).mp
      (((hp.pow_dvd_iff_le_factorization hd0).mpr le_rfl).trans hd)
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) h2) h1
  · have he := mt (hp.pow_dvd_iff_le_factorization hd0).mpr hb
    exact Nat.div_le_div_left (by omega) (Nat.succ_pos _)

lemma sieve_bounds (x : ℕ) (s : Finset Nat.Primes) :
    tally Matchable x ≤ tally (fun n => ∀ p ∈ s, ¬p.val ^ p.val ∣ n) x +
      tally (fun n => ∃ p ∈ s, (n / p.val ^ n.factorization p.val).divisors.card ≤ p.val) x ∧
    tally (fun n => ∀ p ∈ s, ¬p.val ^ p.val ∣ n) x ≤ tally Matchable x +
      tally (fun n => ∃ p : Nat.Primes, p ∉ s ∧ p.val ^ p.val ∣ n) x := by
  let Q := fun n => ∀ p ∈ s, ¬p.val ^ p.val ∣ n
  constructor
  · rw [← tally_add Matchable Q]
    apply add_le_add (tally_mono fun _ _ _ h => h.2)
    apply tally_mono
    rintro n hn _ ⟨h, hq⟩
    unfold Q at hq
    push Not at hq
    obtain ⟨p, hp, hb⟩ := hq
    exact ⟨p, hp, (small_residual hn.ne' p.property hb (necessary hn.ne' h)).le⟩
  · change tally Q x ≤ _
    rw [← tally_add Q Matchable]
    apply add_le_add (tally_mono fun _ _ _ h => h.2)
    apply tally_mono
    rintro n hn _ ⟨h, hq⟩
    have hm : ¬ MNumber n :=
      fun hm => hq ((match_iff hn.ne').mpr ((prime_criterion hn.ne').mpr (Or.inl hm)))
    unfold MNumber at hm
    push Not at hm
    obtain ⟨p, hp, hb⟩ := hm
    exact ⟨⟨p, hp⟩, fun hs => h ⟨p, hp⟩ hs hb, hb⟩

lemma density : Tendsto (fun x : ℕ => (tally Matchable x : ℝ) / x) atTop (nhds primeProduct) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨s, hs, ht⟩ := ((product_convergence.eventually (Metric.ball_mem_nhds _ hhalf)).and
    (weight_summable.hasSum.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity)))).exists
  rw [Real.dist_eq, abs_lt] at hs ht
  change -(ε / 2) < (∏ p ∈ s, (1 - weight p)) - primeProduct ∧
    (∏ p ∈ s, (1 - weight p)) - primeProduct < ε / 2 at hs
  let Q := fun n => ∀ p ∈ s, ¬p.val ^ p.val ∣ n
  let R := fun (p : Nat.Primes) (n : ℕ) => (n / p.val ^ n.factorization p.val).divisors.card ≤ p.val
  let U := fun n => ∃ p : Nat.Primes, p ∉ s ∧ p.val ^ p.val ∣ n
  have hr := sparse_union s R (fun p _ => residual_zero p p.val)
  have hq := sieve_prop s (fun p => p.val)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hq.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity)),
    hr.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with x hx hqx hrx
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  change dist ((tally Q x : ℝ) / x) (∏ p ∈ s, (1 - weight p)) < ε / 4 at hqx
  rw [Real.dist_eq, abs_lt] at hqx
  have h1 : (tally Matchable x : ℝ) / x ≤ (tally Q x : ℝ) / x +
      (tally (fun n => ∃ p ∈ s, R p n) x : ℝ) / x := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (sieve_bounds x s).1) hx'.le
  have h2 : (tally Q x : ℝ) / x ≤ (tally Matchable x : ℝ) / x + (tally U x : ℝ) / x := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (sieve_bounds x s).2) hx'.le
  have h3 : (tally U x : ℝ) / x ≤ (∑' p, weight p) - ∑ p ∈ s, weight p := by
    rw [div_le_iff₀ hx', mul_comm]
    exact power_tail x s
  rw [Real.dist_eq, abs_lt]
  change (tally (fun n => ∃ p ∈ s, R p n) x : ℝ) / x < ε / 4 at hrx
  constructor <;> linarith

lemma majority (x : ℕ) (hx : 0 < x) : tally (fun n => ¬ Matchable n) x < tally Matchable x := by
  obtain ⟨t, _, ht⟩ := power_union x ∅
  have hb : (tally (fun n => ¬ Matchable n) x : ℝ) ≤ x * (1 / 4 + 1 / 18) := by
    apply le_trans _ (ht.trans (mul_le_mul_of_nonneg_left (weight_bound t) (by positivity)))
    apply Nat.cast_le.mpr
    apply tally_mono
    intro n hn _ h
    have hm : ¬ MNumber n :=
      fun hm => h ((match_iff hn.ne').mpr ((prime_criterion hn.ne').mpr (Or.inl hm)))
    unfold MNumber at hm
    push Not at hm
    obtain ⟨p, hp, hd⟩ := hm
    exact ⟨⟨p, hp⟩, notMem_empty _, hd⟩
  have h := tally_add (fun _ => True) Matchable x
  simp only [true_and, tally_univ] at h
  have he : (tally Matchable x : ℝ) + tally (fun n => ¬ Matchable n) x = x := by exact_mod_cast h
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  exact Nat.cast_lt (α := ℝ) |>.mp (by linarith)

lemma examples : ¬ Matchable 36 ∧ Matchable 54 := by
  constructor
  · intro h
    have h1 := small_residual (by decide : 36 ≠ 0) Nat.prime_two (by decide) (necessary (by decide) h)
    have he : Nat.factorization 36 2 = 2 := by
      rw [show 36 = 2^2 * 9 by decide, Nat.factorization_mul (by decide) (by decide)]
      rw [Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd
        (show ¬ 2 ∣ 9 by decide), add_zero]
    rw [he, show 36 / 2^2 = 3^2 by decide, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_three] at h1
    omega
  · apply exceptional_match (by decide)
    refine ⟨3, Nat.prime_three, by decide, ?_, ?_⟩
    · intro q hq h
      have h1 := Nat.le_of_dvd (by decide : 0 < 54) h
      have h2 : q ≤ 54 := Nat.le_of_dvd (by decide) ((dvd_pow_self q hq.ne_zero).trans h)
      have h3 : q ≤ 3 := by
        by_contra h4
        have h5 : 4^4 ≤ q^q :=
          (Nat.pow_le_pow_left (show 4 ≤ q by omega) 4).trans (Nat.pow_le_pow_right hq.pos (by omega))
        omega
      have h4 := hq.two_le
      by_contra hn
      have he : q = 2 := by omega
      subst q
      exact (by decide : ¬ 2^2 ∣ 54) h
    · have he : Nat.factorization 54 3 = 3 := by
        rw [show 54 = 3^3 * 2 by decide, Nat.factorization_mul (by decide) (by decide)]
        rw [Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_three, Nat.factorization_eq_zero_of_not_dvd
          (show ¬ 3 ∣ 2 by decide), add_zero]
      rw [he, show 54 / 3^3 = 2^1 by decide, ← ArithmeticFunction.sigma_zero_apply,
        ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]
      decide

end
end OMA.S_mo_415671_c2

open OMA.S_mo_415671_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_415671_c2.main := by
  refine ⟨?_, majority, density, ?_, examples⟩
  · intro n hn
    have h := match_iff hn.ne'
    have hm := h.trans (prime_criterion hn.ne')
    exact ⟨h, h.trans (divisor_criterion hn.ne'), hm, fun hM => hm.mpr (Or.inl hM),
      fun hN _ hd => hereditary hn.ne' hN hd⟩
  · exact lt_of_lt_of_le (by norm_num) product_floor
