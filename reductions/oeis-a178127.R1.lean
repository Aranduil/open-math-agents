import OMAStatements.S_oeis_a178127

-- Credit: @dchaplinsky
/-!
A finite-window reduction of Sondow's Conjecture 3 in section 7 of
https://arxiv.org/abs/0907.5232, under the OEIS A178127 convention.
The upper twin argument is from Sondow, Nicholson and Noe,
https://arxiv.org/abs/1105.2249, Propositions 1 and 2, also noted by
@AllInStride. Beyond the short test at doubled primes, all later losses
are covered by geometrically spaced prime-count comparisons at arbitrary
integer origins. A linear cutoff is proved by an elementary argument.
-/
namespace OMA.R_oeis_a178127_R1
open OMA.S_oeis_a178127 Nat Finset

/-- Surplus of upper twins passing a short test, with no infinite tail.
    Only doubled primes strictly beyond the upper twin need inspection. -/
def H1 : Prop :=
  ∀ n : ℕ, 570 < n →
    let b := (64 * (Nat.log 2 n + 1)^2 + 2^(Nat.log 2 n / 5))
    twins n + 4*(n / (Nat.log 2 n + 2)^3) < 4 * Set.ncard {p : ℕ | p < n ∧ 5 < p ∧ p.Prime ∧ (p+2).Prime ∧
      ∀ r : ℕ, r.Prime → p+2 < 2*r → 2*r ≤ p+2+b →
        primeCounting (p+2) - primeCounting ((p+2)/2) ≤ primeCounting (2*r) - primeCounting r}

/-- A short-interval prime estimate on a geometric sequence of lengths.
    This counts all origins, regardless of primality, using only two
    ordinary prime counts on intervals of relative lengths 1 and 3/4. -/
def H2 : Prop :=
  ∀ n : ℕ, 570 < n →
    let b := (64 * (Nat.log 2 n + 1)^2 + 2^(Nat.log 2 n / 5))
    Set.ncard {p : ℕ | p < n ∧ ∃ j : ℕ, j ≤ 64*(n+2) ∧
      let t := (fun k : ℕ => k + k/2)^[j] b
      t ≤ 64*(n+2) ∧
      primeCounting (p+2+t) - primeCounting (p+2) <
        primeCounting ((p+2+t+t/2)/2) - primeCounting ((p+2)/2)} ≤
      (n / (Nat.log 2 n + 2)^3)

-- The small-prime estimate adapts the proof by Patrick Stevens and
-- Bolton Bailey in Mathlib/NumberTheory/Bertrand.lean, copyright 2020, Apache-2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/proofs/oeis-a204814.R1.H2.lean#L66-L113 (via LTS Wiki)
theorem centralBinom_with_count (t : ℕ) (ht : 2 < t) :
    centralBinom t ≤ (2*t) ^ (2*t).sqrt * 4^(2*t/3) *
      (2*t) ^ (primeCounting (2*t) - primeCounting t) := by
  let f := fun p : ℕ => p ^ (centralBinom t).factorization p
  have hpos : 0 < 2*t := by omega
  have hall : centralBinom t = ∏ p ∈ primesLE (2*t), f p := by
    rw [← t.prod_pow_factorization_centralBinom, primesLE_eq_filter_range]
    symm
    apply Finset.prod_filter_of_ne
    intro p _ h
    contrapose h
    simp [f, Nat.factorization_eq_zero_of_not_prime _ h]
  have hbody : ∏ p ∈ primesLE t, f p = ∏ p ∈ primesLE (2*t/3), f p := by
    symm
    apply Finset.prod_subset (primesLE_mono (by omega))
    intro p hp hnot
    have hle := Nat.le_of_mem_primesLE hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hl : 2*t/3 < p := by
      by_contra! hn
      exact hnot (Nat.mem_primesLE.mpr ⟨hn, hprime⟩)
    have hh : 2*t < 3*p := by omega
    simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul ht hle hh]
  have hsmall : ∏ p ∈ primesLE t, f p ≤ (2*t) ^ (2*t).sqrt * 4^(2*t/3) := by
    rw [hbody, ← Finset.prod_filter_mul_prod_filter_not (primesLE (2*t/3)) (· ≤ (2*t).sqrt)]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (show f p ≤ 2*t from Nat.pow_factorization_choose_le hpos)).trans ?_
      rw [Finset.prod_const]
      apply pow_right_mono₀ hpos
      refine (Finset.card_le_card (t := Icc 1 ((2*t).sqrt)) ?_).trans (by simp)
      intro p hp
      obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(prime_of_mem_primesLE hp).one_lt.le, hle⟩
    · apply le_trans _ (primorial_le_four_pow (2*t/3))
      refine (Finset.prod_le_prod' fun p hp => (show f p ≤ p from ?_)).trans ?_
      · obtain ⟨hpp, hlarge⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (one_lt_of_mem_primesLE hpp).le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge hlarge))
      · apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        intro p hp _
        exact (prime_of_mem_primesLE hp).one_lt.le
  have hsub : primesLE t ⊆ primesLE (2*t) := primesLE_mono (by omega)
  have htail : ∏ p ∈ primesLE (2*t) \ primesLE t, f p ≤
      (2*t)^(primeCounting (2*t) - primeCounting t) := by
    refine (Finset.prod_le_prod' fun p _ => (show f p ≤ 2*t from Nat.pow_factorization_choose_le hpos)).trans ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hsub, primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
  rw [hall, ← Finset.prod_sdiff hsub, mul_comm]
  exact Nat.mul_le_mul hsmall htail

lemma count_product (t : ℕ) (ht : 512 ≤ t) :
    t ^ primeCounting t ≤ (2*t) ^ (2*t).sqrt * (4^t)^2 := by
  let S := (primesLE t).filter (· ≤ (2*t).sqrt)
  let L := (primesLE t).filter (fun p => ¬ p ≤ (2*t).sqrt)
  have he : t ^ primeCounting t = (∏ _p ∈ S, t) * (∏ _p ∈ L, t) := by
    unfold S L
    rw [Finset.prod_filter_mul_prod_filter_not, Finset.prod_const,primesLE_card_eq_primeCounting]
  rw [he]
  apply Nat.mul_le_mul
  · have hc : S.card ≤ (2*t).sqrt := by
      refine (Finset.card_le_card (t := Icc 1 (2*t).sqrt) ?_).trans (by simp)
      intro p hp
      obtain ⟨pa,pb⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(prime_of_mem_primesLE pa).one_lt.le,pb⟩
    rw [Finset.prod_const]
    exact (Nat.pow_le_pow_left (show t ≤ 2*t by omega) _).trans (pow_right_mono₀ (by omega) hc)
  · calc
      _ ≤ ∏ p ∈ L, p^2 := by
        apply Finset.prod_le_prod'
        intro p hp
        have h := Nat.sqrt_lt'.mp (lt_of_not_ge (Finset.mem_filter.mp hp).2)
        omega
      _ = (∏ p ∈ L, p)^2 := Finset.prod_pow L 2 (fun p => p)
      _ ≤ (primorial t)^2 := by
        apply Nat.pow_le_pow_left
        change (∏ p ∈ L, p) ≤ ∏ p ∈ primesLE t, p
        apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        intro p hp _
        exact (prime_of_mem_primesLE hp).one_lt.le
      _ ≤ (4^t)^2 := Nat.pow_le_pow_left (primorial_le_four_pow _) _

lemma small_cost (t : ℕ) (ht : 512 ≤ t) : (2*t) ^ (2*t).sqrt ≤ 4^(t-2*t/3) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^(2*t/3) by positivity)
  rw [← pow_add,Nat.sub_add_cancel (by omega : 2*t/3 ≤ t)]
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega : 0 < t))).trans
    (bertrand_main_inequality ht)

lemma rescale (m t : ℕ) (ht : 512 ≤ t) (h : t = m/32) :
    2*m ≤ t^2 ∧ (2*m).sqrt + 1 ≤ 6*(2*t).sqrt := by
  have up : 2*m ≤ 64*t + 62 := by omega
  constructor
  · nlinarith
  · have lo : 32 ≤ (2*t).sqrt := Nat.le_sqrt.mpr (by omega)
    have sharp := Nat.lt_succ_sqrt (2*t)
    have sq := Nat.sqrt_le (2*m)
    by_contra! hfalse
    have e : 6*(2*t).sqrt ≤ (2*m).sqrt := by omega
    have pow := Nat.mul_self_le_mul_self e
    nlinarith

/-- A linear prime-count comparison beyond the observation window. -/
theorem dyadic_lower (m : ℕ) (hm : 16384 ≤ m) :
    primeCounting (m/32) < primeCounting (2*m) - primeCounting m := by
  let t := m/32
  have ht : 512 ≤ t := by unfold t; omega
  obtain ⟨le,sq⟩ := rescale m t ht rfl
  have cost := small_cost t ht
  have small : m * (2*m)^(2*m).sqrt ≤ 4^((t-2*t/3)*12) := by
    calc
      _ ≤ (2*m)^((2*m).sqrt+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ ((2*t)^2)^(6*(2*t).sqrt) := by
        apply le_trans (Nat.pow_le_pow_left (le.trans (Nat.pow_le_pow_left (by omega : t ≤ 2*t) _)) _)
        exact pow_right_mono₀ (show 1 ≤ (2*t)^2 by nlinarith) sq
      _ = ((2*t)^(2*t).sqrt)^12 := by
        rw [← pow_mul,← pow_mul]
        congr 1
        omega
      _ ≤ (4^(t-2*t/3))^12 := Nat.pow_le_pow_left cost _
      _ = _ := (pow_mul _ _ _).symm
  have large : (2*m)^(primeCounting t) ≤ 4^(((t-2*t/3)+t*2)*2) := by
    have est := (count_product t ht).trans (Nat.mul_le_mul_right _ cost)
    calc
      _ ≤ (t^2)^(primeCounting t) := Nat.pow_le_pow_left le _
      _ = (t^(primeCounting t))^2 := by rw [← pow_mul,← pow_mul,mul_comm 2]
      _ ≤ (4^(t-2*t/3) * (4^t)^2)^2 := Nat.pow_le_pow_left est _
      _ = _ := by rw [← pow_mul,← pow_add,← pow_mul]
  by_contra! h
  have cb := centralBinom_with_count m (by omega)
  have low := Nat.four_pow_lt_mul_centralBinom m (by omega)
  apply (not_le_of_gt low)
  calc
    _ ≤ m * ((2*m)^(2*m).sqrt * 4^(2*m/3) *
        (2*m)^(primeCounting (2*m)-primeCounting m)) := Nat.mul_le_mul_left m cb
    _ = m * (2*m)^(2*m).sqrt * 4^(2*m/3) *
        (2*m)^(primeCounting (2*m)-primeCounting m) := by ac_rfl
    _ ≤ 4^((t-2*t/3)*12) * 4^(2*m/3) * 4^(((t-2*t/3)+t*2)*2) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ small)
        ((pow_right_mono₀ (by omega : 1 ≤ 2*m) h).trans large)
    _ ≤ 4^m := by
      rw [← pow_add,← pow_add]
      apply pow_right_mono₀ (by decide)
      unfold t
      omega

theorem linear_cutoff (x n : ℕ) (hn : 570 < n) (hx : 64*(n+2) ≤ x) :
    primeCounting (n+2) < primeCounting x - primeCounting (x/2) := by
  have e := dyadic_lower (x/2) (by omega)
  have a := monotone_primeCounting (show n+2 ≤ x/2/32 by omega)
  have b := monotone_primeCounting (show 2*(x/2) ≤ x by omega)
  omega

lemma jump (p : ℕ) (hp : p.Prime) (ho : 2 < p) :
    primeCounting p - primeCounting (p/2) =
    primeCounting (p-1) - primeCounting ((p-1)/2) + 1 := by
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have ex : primeCounting p = primeCounting (p-1) + 1 := by
    rw [primeCounting_sub_one]
    exact Nat.count_succ_eq_succ_count_iff.mpr hp
  have e : (p-1)/2 = p/2 := by omega
  have := monotone_primeCounting (show p/2 ≤ p-1 by omega)
  rw [e,ex]
  omega

lemma persistent (p : ℕ) (hp : p.Prime) (ho : 2 < p)
    (h : ∀ x : ℕ, p ≤ x → primeCounting p - primeCounting (p/2) ≤
      primeCounting x - primeCounting (x/2)) : IsRamanujanPrime p := by
  let k := primeCounting p - primeCounting (p/2)
  let S := {v : ℕ | ∀ x : ℕ, v ≤ x → k ≤ primeCounting x - primeCounting (x/2)}
  have hm : p ∈ S := h
  have hmin : sInf S ∈ S := Nat.sInf_mem ⟨p,hm⟩
  have j := jump p hp ho
  refine ⟨k,by unfold k; omega,?_⟩
  change sInf S = p
  apply le_antisymm (Nat.sInf_le hm)
  by_contra! e
  have := hmin (p-1) (by omega)
  unfold k at this
  omega

lemma no_middle (p : ℕ) (hp : p.Prime) (hq : (p+2).Prime) (ho : 5 < p) :
    ¬ ((p+2)/2).Prime := by
  have e : ¬ 3 ∣ p := fun h =>
    (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h)
  have f : ¬ 3 ∣ p+2 := fun h =>
    (by omega : 3 ≠ p+2) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp h)
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have d : 3 ∣ (p+2)/2 := by
    have r : p%3 = 2 := by omega
    have d : 3 ∣ 2*((p+2)/2) := ⟨p/3+1,by omega⟩
    exact ((by decide : Nat.Prime 3).dvd_mul.mp d).resolve_left (by decide)
  intro u
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) u).mp d
  omega

lemma twin_persistent (p : ℕ) (hp : p.Prime) (hq : (p+2).Prime) (ho : 5 < p)
    (h : ∀ x : ℕ, p+2 ≤ x → primeCounting (p+2) - primeCounting ((p+2)/2) ≤
      primeCounting x - primeCounting (x/2)) :
    IsRamanujanPrime p ∧ IsRamanujanPrime (p+2) := by
  refine ⟨persistent p hp (by omega) ?_,persistent (p+2) hq (by omega) h⟩
  have mid := no_middle p hp hq ho
  have e : primeCounting ((p+2)/2) = primeCounting (p/2) := by
    rw [show p/2 = (p+2)/2-1 by omega,primeCounting_sub_one]
    exact Nat.count_succ_eq_count mid
  intro x hx
  by_cases le : p+2 ≤ x
  · have := h x le
    have := monotone_primeCounting (show p ≤ p+2 by omega)
    omega
  · have := monotone_primeCounting hx
    have := monotone_primeCounting (show x/2 ≤ (p+2)/2 by omega)
    omega

lemma down_step (x : ℕ) (hx : 0 < x)
    (h : primeCounting x - primeCounting (x/2) <
      primeCounting (x-1) - primeCounting ((x-1)/2)) :
    x = 2*(x/2) ∧ (x/2).Prime ∧ primeCounting (x-1) - primeCounting ((x-1)/2) =
      primeCounting x - primeCounting (x/2) + 1 := by
  have mono := monotone_primeCounting (show x-1 ≤ x by omega)
  have le : primeCounting ((x-1)/2) < primeCounting (x/2) := by omega
  have div : (x-1)/2 < x/2 := by
    by_contra! e
    have := monotone_primeCounting e
    omega
  have e : (x-1)/2 = x/2-1 := by omega
  have prime : (x/2).Prime := by
    by_contra u
    have eq : primeCounting (x/2) = primeCounting ((x-1)/2) := by
      rw [e,primeCounting_sub_one]
      exact Nat.count_succ_eq_count u
    omega
  have eq : primeCounting (x/2) = primeCounting ((x-1)/2) + 1 := by
    rw [e,primeCounting_sub_one]
    exact Nat.count_succ_eq_succ_count_iff.mpr prime
  exact ⟨by omega,prime,by omega⟩

lemma first_fall (a x : ℕ) (ha : a ≤ x)
    (hx : primeCounting x - primeCounting (x/2) < primeCounting a - primeCounting (a/2)) :
    ∃ r : ℕ, r.Prime ∧ a < 2*r ∧ 2*r ≤ x ∧
      primeCounting (2*r) - primeCounting r + 1 = primeCounting a - primeCounting (a/2) ∧
      ∀ z : ℕ, a ≤ z → z < 2*r → primeCounting a - primeCounting (a/2) ≤
        primeCounting z - primeCounting (z/2) := by
  let P := fun i : ℕ => a ≤ i ∧
    primeCounting i - primeCounting (i/2) < primeCounting a - primeCounting (a/2)
  have ex : ∃ i, P i := ⟨x,ha,hx⟩
  let y := Nat.find ex
  have yx : y ≤ x := Nat.find_min' ex ⟨ha,hx⟩
  have spec : P y := Nat.find_spec ex
  unfold P at spec
  have ay : a < y := lt_of_le_of_ne spec.1 (by intro h; rw [h] at spec; omega)
  have prev (z : ℕ) (hz : a ≤ z) (lt : z < y) : primeCounting a - primeCounting (a/2) ≤
      primeCounting z - primeCounting (z/2) :=
    le_of_not_gt fun h => Nat.find_min ex lt ⟨hz,h⟩
  have last := prev (y-1) (by omega) (by omega)
  obtain ⟨e,pr,drop⟩ := down_step y (by omega) (lt_of_lt_of_le spec.2 last)
  refine ⟨y/2,pr,by omega,by omega,?_,fun z hz lt => prev z hz (by omega)⟩
  rw [← e]
  omega

lemma scale_cover (b d : ℕ) (hb : 2 ≤ b) (hd : b ≤ d) :
    ∃ j : ℕ, j ≤ d ∧ let t := (fun k : ℕ => k + k/2)^[j] b
      t ≤ d ∧ d ≤ t + t/2 := by
  let f := fun k : ℕ => k + k/2
  have step (i : ℕ) : b+i ≤ f^[i] b := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      change b+i.succ ≤ f^[i] b + f^[i] b/2
      omega
  have ex : ∃ j : ℕ, d < f^[j] b :=
    ⟨d,lt_of_lt_of_le (by omega) (step d)⟩
  have h := Nat.find_spec ex
  have hle := Nat.find_min' ex (show d < f^[d] b from lt_of_lt_of_le (by omega) (step d))
  cases e : Nat.find ex with
  | zero =>
    rw [e,Function.iterate_zero_apply] at h
    omega
  | succ j =>
    have prev := Nat.find_min ex (show j < Nat.find ex by omega)
    rw [e,Function.iterate_succ_apply'] at h
    exact ⟨j,by omega,le_of_not_gt prev,h.le⟩

lemma transfer (n b : ℕ) (hn : 570 < n) (hb : 2 ≤ b) :
    {p : ℕ | p < n ∧ 5 < p ∧ p.Prime ∧ (p+2).Prime ∧
      ∀ r : ℕ, r.Prime → p+2 < 2*r → 2*r ≤ p+2+b →
        primeCounting (p+2) - primeCounting ((p+2)/2) ≤ primeCounting (2*r) - primeCounting r} ⊆
      {p : ℕ | p < n ∧ IsRamanujanPrime p ∧ IsRamanujanPrime (p+2)} ∪
      {p : ℕ | p < n ∧ ∃ j : ℕ, j ≤ 64*(n+2) ∧
      let t := (fun k : ℕ => k + k/2)^[j] b
      t ≤ 64*(n+2) ∧
      primeCounting (p+2+t) - primeCounting (p+2) <
        primeCounting ((p+2+t+t/2)/2) - primeCounting ((p+2)/2)} := by
  rintro p ⟨pn,ho,hp,hq,short⟩
  by_cases ok : ∀ x : ℕ, p+2 ≤ x → primeCounting (p+2) - primeCounting ((p+2)/2) ≤
      primeCounting x - primeCounting (x/2)
  · exact .inl ⟨pn,twin_persistent p hp hq ho ok⟩
  push Not at ok
  obtain ⟨x,hx,loss⟩ := ok
  have far : x < 64*(n+2) := by
    by_contra! h
    have := linear_cutoff x n hn h
    have := monotone_primeCounting (show p+2 ≤ n+2 by omega)
    omega
  obtain ⟨r,hr,lo,hi,drop,_⟩ := first_fall (p+2) x hx loss
  have late : p+2+b < 2*r := by
    by_contra! h
    have := short r hr lo h
    omega
  obtain ⟨j,hj,H⟩ := scale_cover b (2*r-(p+2)) hb (by omega)
  let t := (fun k : ℕ => k + k/2)^[j] b
  change t ≤ 2*r-(p+2) ∧ 2*r-(p+2) ≤ t+t/2 at H
  refine .inr ⟨pn,j,by omega,?_⟩
  change t ≤ 64*(n+2) ∧ primeCounting (p+2+t) - primeCounting (p+2) <
    primeCounting ((p+2+t+t/2)/2) - primeCounting ((p+2)/2)
  have f := monotone_primeCounting (show p+2+t ≤ 2*r by omega)
  have g := monotone_primeCounting (show r ≤ (p+2+t+t/2)/2 by omega)
  have u := monotone_primeCounting (show r ≤ 2*r by omega)
  have v := monotone_primeCounting (show (p+2)/2 ≤ p+2 by omega)
  have w := monotone_primeCounting (show p+2 ≤ p+2+t by omega)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178127.main := by
  intro short excess n hn
  specialize short n hn
  specialize excess n hn
  let b := (64 * (Nat.log 2 n + 1)^2 + 2^(Nat.log 2 n / 5))
  have hb : 2 ≤ b := by
    have : 1 ≤ (Nat.log 2 n + 1)^2 := Nat.one_le_pow _ _ (by omega)
    exact le_trans (show 2 ≤ 64*(Nat.log 2 n + 1)^2 by omega) (Nat.le_add_right _ _)
  let Rset := {p : ℕ | p < n ∧ IsRamanujanPrime p ∧ IsRamanujanPrime (p+2)}
  let E := {p : ℕ | p < n ∧ ∃ j : ℕ, j ≤ 64*(n+2) ∧
      let t := (fun k : ℕ => k + k/2)^[j] b
      t ≤ 64*(n+2) ∧
      primeCounting (p+2+t) - primeCounting (p+2) <
        primeCounting ((p+2+t+t/2)/2) - primeCounting ((p+2)/2)}
  have fr : Rset.Finite := (Set.finite_Iio n).subset (fun _ h => h.1)
  have fe : E.Finite := (Set.finite_Iio n).subset (fun _ h => h.1)
  have cnt := (Set.ncard_le_ncard (transfer n b hn hb) (fr.union fe)).trans
    (Set.ncard_union_le Rset E)
  have est := lt_of_lt_of_le short (Nat.mul_le_mul_left 4 cnt)
  change Set.ncard E ≤ (n / (Nat.log 2 n + 2)^3) at excess
  change twins n < 4 * Set.ncard Rset
  omega

end OMA.R_oeis_a178127_R1

