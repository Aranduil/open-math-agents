import OMAStatements.S_oeis_a135470

-- Credit: @dchaplinsky
/-!
A135470. The first input restricts the 2-adic order and size of the
quotient for odd counterexamples. The second uses complementary
divisors to construct terms with two distinct simple odd prime factors.
-/
namespace OMA.R_oeis_a135470_R3
open OMA.S_oeis_a135470 ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/OeisA245212.conjecture.R1.H2.R1.lean#L13-L18 (via LTS Wiki)
private lemma order_odd {a : ℕ} (ha : Odd a) : padicValNat 2 a = 0 :=
  padicValNat.eq_zero_of_not_dvd ha.not_two_dvd_nat

private lemma order_two_mul {a : ℕ} (ha : 0 < a) :
    padicValNat 2 (2*a) = 1 + padicValNat 2 a := by
  rw [padicValNat.mul (by decide) ha.ne', padicValNat_self]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/OeisA245212.conjecture.R1.H2.R1.lean#L29-L31 (via LTS Wiki)
private lemma geom_positive (p n : ℕ) (hn : 0 < n) :
    0 < ∑ j ∈ range n, p^j :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr hn, by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/OeisA245212.conjecture.R1.H2.R1.lean#L37-L42 (via LTS Wiki)
private lemma geom_double (p n : ℕ) :
    (∑ j ∈ range (2*n), p^j) = (1+p^n)*(∑ j ∈ range n, p^j) := by
  rw [two_mul, sum_range_add]
  simp_rw [pow_add]
  rw [← mul_sum]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/OeisA245212.conjecture.R1.H2.R1.lean#L55-L70 (via LTS Wiki)
private lemma order_geom_ge (p n : ℕ) (hp : Odd p) (hn : 0 < n) :
    padicValNat 2 n ≤ padicValNat 2 (∑ j ∈ range n, p^j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨t, ht⟩ := he
      have hnt : n = 2*t := by omega
      have ht0 : 0 < t := by omega
      have hind := ih t (by omega) ht0
      have hpow := Nat.odd_iff.mp (hp.pow : Odd (p^t))
      have hd : 2^1 ∣ 1+p^t := by simpa using (show 2 ∣ 1+p^t by omega)
      have hu := (padicValNat_dvd_iff_le (by omega : 1+p^t ≠ 0)).mp hd
      rw [hnt, geom_double, padicValNat.mul (by omega) (geom_positive p t ht0).ne', order_two_mul ht0]
      omega
    · rw [order_odd ho]
      exact Nat.zero_le _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/OeisA245212.conjecture.R1.H2.R1.lean#L143-L150 (via LTS Wiki)
private lemma order_prod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ s, f p ≠ 0) :
    padicValNat 2 (∏ p ∈ s, f p) = ∑ p ∈ s, padicValNat 2 (f p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have h := fun q hq => hf q (mem_insert_of_mem hq)
    rw [prod_insert hps, sum_insert hps, padicValNat.mul (hf p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr h), ih h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/OeisA245212.conjecture.R1.H2.R1.lean#L178-L190 (via LTS Wiki)
private lemma prime_factor_odd {m p : ℕ} (hm : Odd m) (hp : p ∈ m.primeFactors) : Odd p := by
  apply (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
  rintro rfl
  exact hm.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)

private lemma order_tau_le_sigma (m : ℕ) (hm : Odd m) :
    padicValNat 2 m.divisors.card ≤ padicValNat 2 (σ 1 m) := by
  rw [Nat.card_divisors hm.pos.ne',
    sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.pos.ne']
  simp only [mul_one]
  rw [order_prod _ _ (fun p _ => by omega),
    order_prod _ _ (fun p _ => (geom_positive p _ (by omega)).ne')]
  exact sum_le_sum fun p hp => order_geom_ge p _ (prime_factor_odd hm hp) (by omega)

theorem order_quotient {n k : ℕ} (h : Odd n)
    (e : 2*σ 1 n = n*k + n.divisors.card) :
    padicValNat 2 k = padicValNat 2 n.divisors.card := by
  let j := padicValNat 2 n.divisors.card
  have pos : 0 < n.divisors.card := Finset.card_pos.mpr
    ⟨1,Nat.one_mem_divisors.mpr h.pos.ne'⟩
  have s : 0 < σ 1 n := by omega
  have big : 2^(j+1) ∣ n*k + n.divisors.card := by
    rw [← e,padicValNat_dvd_iff_le (by omega : 2*σ 1 n ≠ 0),order_two_mul s]
    unfold j
    have := order_tau_le_sigma n h
    omega
  have small := (pow_dvd_pow 2 (show j ≤ j+1 by omega)).trans big
  have nd : ¬ 2^(j+1) ∣ n.divisors.card := by
    rw [padicValNat_dvd_iff_le pos.ne']
    unfold j
    omega
  have ne : ¬ 2^(j+1) ∣ n*k := fun d => nd ((Nat.dvd_add_iff_right d).mpr big)
  have nz : n*k ≠ 0 := fun u => ne (by rw [u]; exact dvd_zero _)
  have nk : k ≠ 0 := by intro u; rw [u,mul_zero] at nz; contradiction
  have st : 2^j ∣ n*k := (Nat.dvd_add_iff_left pow_padicValNat_dvd).mpr small
  rw [padicValNat_dvd_iff_le nz, padicValNat.mul h.pos.ne' nk, order_odd h] at st ne
  unfold j at st ne
  omega

lemma odd_exponent_count {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.filter (fun p => Odd (n.factorization p))).card ≤
      padicValNat 2 n.divisors.card := by
  rw [Nat.card_divisors hn, order_prod _ _ (fun p _ => by omega)]
  let F := n.primeFactors.filter (fun p => Odd (n.factorization p))
  calc
    _ = ∑ _p ∈ F, 1 := by simp [F]
    _ ≤ ∑ p ∈ F, padicValNat 2 (n.factorization p + 1) := by
      apply Finset.sum_le_sum
      intro p hp
      have := Nat.odd_iff.mp (Finset.mem_filter.mp hp).2
      exact (padicValNat_dvd_iff_le (by omega : n.factorization p + 1 ≠ 0)).mp
        (show 2^1 ∣ n.factorization p + 1 by rw [pow_one]; omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma odd_product (s : Finset ℕ) (ho : ∀ p ∈ s, 2 < p ∧ Odd p) :
    (∏ p ∈ s, p)^2 ≤ (2*s.card+1) * (∏ p ∈ s, (p-1))^2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have hp := ho p (Finset.mem_insert_self _ _)
    have ht (x : ℕ) (hx : x ∈ s) := ho x (Finset.mem_insert_of_mem hx)
    have no : p ∉ s := fun h => lt_irrefl _ (hmax _ h)
    have size : 2*s.card+3 ≤ p := by
      have inj : Set.InjOn (fun x : ℕ => x/2-1) (↑s : Set ℕ) := by
        intro a ha b hb he
        have u := ht a ha
        have v := ht b hb
        have := Nat.odd_iff.mp u.2
        have := Nat.odd_iff.mp v.2
        dsimp at he
        omega
      have sub : s.image (fun x : ℕ => x/2-1) ⊆ range (p/2-1) := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
        have := Nat.odd_iff.mp (ht x hx).2
        have := hmax x hx
        have := (ht x hx).1
        rw [Finset.mem_range]
        omega
      have c := Finset.card_le_card sub
      rw [Finset.card_image_of_injOn inj,Finset.card_range] at c
      have := Nat.odd_iff.mp hp.2
      omega
    have step : p^2 * (2*s.card+1) ≤ (2*(s.card+1)+1) * (p-1)^2 := by
      obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le size
      rw [show p-1=2*s.card+2+u by omega,eu]
      nlinarith
    rw [Finset.prod_insert no, Finset.prod_insert no, Finset.card_insert_of_notMem no,
      mul_pow, mul_pow]
    calc
      _ ≤ p^2 * ((2*s.card+1) * (∏ x ∈ s, (x-1))^2) := Nat.mul_le_mul_left _ (ih ht)
      _ = p^2 * (2*s.card+1) * (∏ x ∈ s, (x-1))^2 := by ac_rfl
      _ ≤ (2*(s.card+1)+1) * (p-1)^2 * (∏ x ∈ s, (x-1))^2 := Nat.mul_le_mul_right _ step
      _ = _ := by ac_rfl

lemma ratio (n : ℕ) (hn : Odd n) :
    (σ 1 n)^2 ≤ (2*n.primeFactors.card+1) * n^2 := by
  let A := ∏ p ∈ n.primeFactors, p
  let B := ∏ p ∈ n.primeFactors, (p-1)
  have odd (p : ℕ) (hp : p ∈ n.primeFactors) : 2 < p ∧ Odd p := by
    have o := prime_factor_odd hn hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    exact ⟨by have := Nat.odd_iff.mp o; omega,o⟩
  have pos : 0 < B := Finset.prod_pos fun p hp => by have := (odd p hp).1; omega
  have first : σ 1 n * B ≤ n * A := by
    unfold A B
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.pos.ne',
      ← Finset.prod_mul_distrib]
    conv_rhs => lhs; rw [Nat.prod_primeFactors_pow_factorization hn.pos.ne']
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    have h := (odd p hp).1
    simp only [mul_one, Nat.geomSum_eq (by omega : 2 ≤ p)]
    exact (Nat.div_mul_le_self _ _).trans (by rw [pow_succ]; omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B^2 by positivity)
  have bound : A^2 ≤ (2*n.primeFactors.card+1) * B^2 := odd_product _ odd
  calc
    _ = (σ 1 n * B)^2 := (mul_pow _ _ _).symm
    _ ≤ (n*A)^2 := Nat.pow_le_pow_left first _
    _ = n^2 * A^2 := by rw [mul_pow]
    _ ≤ n^2 * ((2*n.primeFactors.card+1)*B^2) := Nat.mul_le_mul_left _ bound
    _ = _ := by ac_rfl

theorem size_quotient {n k : ℕ} (h : Odd n)
    (e : 2*σ 1 n = n*k + n.divisors.card) : k^2 < 4*(2*n.primeFactors.card+1) := by
  have pos : 0 < n.divisors.card := Finset.card_pos.mpr
    ⟨1,Nat.one_mem_divisors.mpr h.pos.ne'⟩
  have eq : n*k < 2*σ 1 n := by omega
  have bound := Nat.pow_lt_pow_left eq (show 2 ≠ 0 by decide)
  rw [mul_pow,mul_pow,show (2:ℕ)^2 = 4 by decide] at bound
  have z := lt_of_lt_of_le bound (Nat.mul_le_mul_left 4 (ratio n h))
  rw [← mul_assoc, mul_comm _ (n^2)] at z
  exact lt_of_mul_lt_mul_left' z

-- The next two lemmas come from @OriRune's R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/oeis-a135470.R1.lean#L14-L34 (via LTS Wiki)
lemma abundance {n : ℕ} (h : IsTerm n) : 3*n+n.divisors.card ≤ 2*sigma 1 n := by
  obtain ⟨hn,hc,t,ht⟩ := h
  have hn' : n ≠ 0 := by omega
  have factor := Nat.minFac_prime (show n ≠ 1 by omega)
  have proper : n.minFac ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨Nat.minFac_dvd n,(Nat.not_prime_iff_minFac_lt hn).mp hc⟩
  have card : 1 < n.properDivisors.card := Finset.one_lt_card.mpr
    ⟨1,Nat.one_mem_properDivisors_iff_one_lt.mpr hn,_,proper,factor.one_lt.ne⟩
  have tcard : n.divisors.card = n.properDivisors.card+1 := by
    rw [← Nat.cons_self_properDivisors hn', Finset.card_cons]
  have tsum : n.properDivisors.card ≤ ∑ d ∈ n.properDivisors, d := by
    simpa using (Finset.sum_le_sum (fun d hd => Nat.pos_of_mem_properDivisors hd) :
      (∑ _ ∈ n.properDivisors, 1) ≤ ∑ d ∈ n.properDivisors, d)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at ht ⊢
  have high : 2*n < n*t := by omega
  have qt : 3 ≤ t := by
    by_contra! low
    have := Nat.mul_le_mul_left n (show t ≤ 2 by omega)
    omega
  have := Nat.mul_le_mul_left n qt
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/oeis-a135470.R1.lean#L47-L88 (via LTS Wiki)
lemma cofactor_criterion {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (large : 5 ≤ p) :
    IsTerm (2^a*p) ↔ p+a+2=2^(a+1) := by
  let D := 2^a
  have four : 4 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have expbound : a+1 ≤ D := a.lt_two_pow_self
  have cop : Nat.Coprime D p := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by intro hd; rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega)).pow_left _
  have cp : p.divisors.card = 2 := by simp [hp.divisors,hp.one_lt.ne]
  have cd : D.divisors.card = a+1 := by rw [← sigma_zero_apply]; exact sigma_zero_apply_prime_pow Nat.prime_two
  have sp : sigma 1 p = p+1 := by simp [sigma_one_apply,hp.divisors,hp.one_lt.ne,add_comm]
  have sd : sigma 1 D + 1 = 2*D := by
    simp only [D,sigma_one_apply_prime_pow Nat.prime_two,Nat.geomSum_eq (by decide : 2 ≤ 2),
      Nat.reduceSub, Nat.div_one, pow_succ']
    omega
  let E := 2*sigma 1 (D*p)-(D*p).divisors.card
  have identity : E+2*p+2*(a+2) = 4*(D*p)+4*D := by
    dsimp only [E]
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,cop.card_divisors_mul,cp,cd,sp]
    have enough : (a+1)*2 ≤ 2*(sigma 1 D*(p+1)) := by nlinarith
    have cancel := Nat.sub_add_cancel enough
    nlinarith [congrArg (· * p) sd]
  have lo : 3*(D*p) < E := by nlinarith [Nat.mul_le_mul_right p four]
  have hi : E < 5*(D*p) := by nlinarith [Nat.mul_le_mul_left D large]
  change IsTerm (D*p) ↔ p+a+2=2^(a+1)
  rw [pow_succ']
  change IsTerm (D*p) ↔ p+a+2=2*D
  constructor
  · rintro ⟨_,_,t,ht⟩
    change E=D*p*t at ht
    have below : t < 5 := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left (D*p) h]
    have above : 3 < t := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left (D*p) h]
    have : t=4 := by omega
    subst t
    omega
  · intro eqn
    refine ⟨by nlinarith [Nat.mul_le_mul_right p four], Nat.not_prime_mul (by omega) (by omega),4,?_⟩
    change E=D*p*4
    omega

/-- An exact factor-pair test for quotient four with two simple prime cofactors. -/
theorem pair_criterion {a M d e : ℕ} (ha : 2 ≤ a) (hm : M+1=2^(a+1))
    (hd : 0 < d) (he : d < e) (hp : (M+d).Prime) (hq : (M+e).Prime) :
    2*σ 1 (2^a*(M+d)*(M+e)) = 2^a*(M+d)*(M+e)*4 + (2^a*(M+d)*(M+e)).divisors.card
      ↔ d*e+2*(a+1)=M*(M+1) := by
  have large : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  rw [pow_succ'] at hm
  have cp : (2^a).Coprime (M+d) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left _
  have cq : (2^a*(M+d)).Coprime (M+e) :=
    (((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_left _).mul_left
      ((Nat.coprime_primes hp hq).mpr (by omega))
  have card {p : ℕ} (h : p.Prime) : p.divisors.card = 2 := by simp [h.divisors,h.one_lt.ne]
  have sums {p : ℕ} (h : p.Prime) : σ 1 p = p+1 := by
    simp [sigma_one_apply,h.divisors,h.one_lt.ne,add_comm]
  have cd : (2^a).divisors.card = a+1 := by
    rw [← sigma_zero_apply]
    exact sigma_zero_apply_prime_pow Nat.prime_two
  have sd : σ 1 (2^a) = M := by
    simp only [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (by decide : 2 ≤ 2),
      Nat.reduceSub, Nat.div_one, pow_succ']
    omega
  rw [isMultiplicative_sigma.map_mul_of_coprime cq,
    isMultiplicative_sigma.map_mul_of_coprime cp, cq.card_divisors_mul, cp.card_divisors_mul,
    cd, card hp, card hq, sd, sums hp, sums hq]
  have idn : 2*(M*(M+d+1)*(M+e+1)) + 2*(d*e+2*(a+1)) =
      2^a*(M+d)*(M+e)*4 + (a+1)*2*2 + 2*(M*(M+1)) := by
    linear_combination 2*(M+d)*(M+e)*hm
  omega

/-- Exclude odd solutions for the short list of possible quotients. -/
def H1 : Prop := ∀ n k : ℕ, 1 < n → Odd n → 3 ≤ k →
    k^2 < 4*(2*n.primeFactors.card+1) →
    padicValNat 2 k = padicValNat 2 n.divisors.card →
    (n.primeFactors.filter (fun p => Odd (n.factorization p))).card ≤ padicValNat 2 k →
    2*σ 1 n ≠ n*k + n.divisors.card

/-- Either prime cofactors as in R1 or pairs obtained from complementary divisors
of M(M+1)-2(a+1), with arbitrarily large a between the two families. -/
def H2 : Prop := ∀ B : ℕ, ∃ a : ℕ, B ≤ a ∧ 2 ≤ a ∧
    ((∃ p : ℕ, 5 ≤ p ∧ p.Prime ∧ p+a+2=2^(a+1)) ∨
    (∃ M d e : ℕ, M+1=2^(a+1) ∧ 0 < d ∧ d < e ∧
        d*e+2*(a+1)=M*(M+1) ∧ (M+d).Prime ∧ (M+e).Prime))

theorem pair_term {a M d e : ℕ} (ha : 2 ≤ a) (hm : M+1=2^(a+1))
    (hd : 0 < d) (he : d < e) (hf : d*e+2*(a+1)=M*(M+1))
    (hp : (M+d).Prime) (hq : (M+e).Prime) : IsTerm (2^a*(M+d)*(M+e)) := by
  have large : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have p := hp.two_le
  have q := hq.two_le
  have u : 2 ≤ 2^a*(M+d) := by nlinarith
  refine ⟨by nlinarith, Nat.not_prime_mul (by omega) (by omega),4,?_⟩
  rw [(pair_criterion ha hm hd he hp hq).mpr hf, Nat.add_sub_cancel]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a135470.main := by
  intro exclude primes
  constructor
  · intro n h
    by_contra no
    have odd := Nat.not_even_iff_odd.mp no
    have bound := abundance h
    obtain ⟨k,hk⟩ := h.2.2
    have e : 2*σ 1 n = n*k + n.divisors.card := by omega
    have hk3 : 3 ≤ k := Nat.le_of_mul_le_mul_left (by rw [mul_comm n 3]; omega) odd.pos
    have v := order_quotient odd e
    exact exclude n k h.1 odd hk3 (size_quotient odd e) v
      (v.symm ▸ odd_exponent_count odd.pos.ne') e
  · apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨a,ha,two,h⟩ := primes B
    have lt : B < 2^a := ha.trans_lt a.lt_two_pow_self
    rcases h with ⟨p,five,hp,eqn⟩ | ⟨M,d,e,hm,hd,he,hf,hp,hq⟩
    · exact ⟨2^a*p,(cofactor_criterion two hp five).mpr eqn,
        lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)⟩
    · exact ⟨2^a*(M+d)*(M+e),pair_term two hm hd he hf hp hq,
        (lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)).trans_le
          (Nat.le_mul_of_pos_right _ hq.pos)⟩

end OMA.R_oeis_a135470_R3

