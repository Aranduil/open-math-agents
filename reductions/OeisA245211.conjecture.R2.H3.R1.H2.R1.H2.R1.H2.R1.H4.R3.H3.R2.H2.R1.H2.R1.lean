import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1
import Mathlib

/-!
Split this squarefree step (`r ≥ 99`) by the number `K` of non-doubling steps
of the prime cycle, and discharge `K ≤ 2` for every odd `r ≥ 3`.

For a squarefree fixed point with prime set `P`, `r = |P|` odd, the product equation
`∏ (2p + 1) = (2^r + 1) ∏ p` makes `P` one cycle `p ↦ p'` with `2p' + 1 = d_p · p`,
`∏ d_p = 2^r + 1`.  A step is *doubling* (`d_p = 1`) exactly when `p = 2p' + 1`, so
`K = #{p ∈ P : p ≠ 2q + 1 for all q ∈ P}` counts the steps with `d_p ≠ 1`.

`K ≤ 2` is impossible (proved below, `no_cycle_small_K`):
* the step carrying the factor `3` of `2^r + 1` must be followed directly by another
  non-doubling step (otherwise `3` divides a prime of `P`);
* so `K = 2` and the cycle is `A, B, 1^(r-2)`.  Along the run of `r - 2` doubling steps after `B`,
  every prime `ℓ ∣ B` has `2^j ≢ 1 (mod ℓ)` for `1 ≤ j < r` (else `ℓ` divides a prime of `P`),
  hence `ord_ℓ 2 = 2r` and `B ≡ 1 (mod r)`;
* modulo the least prime `q ∣ r` the cycle then has a single visible multiplier
  `≡ 2^r + 1`, which forces `p + 1 ≡ 2^(2r-1-j) (mod q)` along the cycle; some `j < r`
  gives `q ∣ p`, impossible since every `p > 2^(r-1) ≥ r`.

Two unconditional children cut out finitely many counts `r`, by the block argument
of the merged proof `…H4.R1.H2.R1.H1` (one block of `L` unit steps forces minus one
modulo every prime of a set `Q` with `2` primitive, then a closed table of
(unused product, residues) states never returns): `H1` is `r ∈ {209, 215, 221, 235,
259, 265, 299}`, `H2` is `r = 207`.

What stays open: `H3` (exactly three non-doubling steps) and `H4` (at least four),
both for the other counts.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1

open Finset Function



theorem baseProduct_lt {ι : Type*} (p : ι → ℕ) (s : Finset ι)
    (hs : s.Nonempty) (hp : ∀ i, (p i).Prime) :
    2 ^ s.card * (∏ i ∈ s, p i) < ∏ i ∈ s, (2 * p i + 1) := by
  rw [← prod_const, ← prod_mul_distrib]
  exact prod_lt_prod_of_nonempty (fun i _ => by have := (hp i).pos; positivity)
    (fun _ _ => Nat.lt_succ_self _) hs

theorem large_prime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hr : 2 ≤ Fintype.card ι)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (i : ι) : 2 ^ (Fintype.card ι - 1) < p i := by
  let s : Finset ι := univ.erase i
  have hcard : s.card = Fintype.card ι - 1 := by simp [s]
  have hc : s.card + 1 = Fintype.card ι := by omega
  have hs : s.Nonempty := card_pos.mp (by omega)
  have hpos : 0 < ∏ j ∈ s, p j := prod_pos fun j _ => (hp j).pos
  have hp1 : (2 * p i + 1) * (∏ j ∈ s, (2 * p j + 1)) =
      (2 ^ Fintype.card ι + 1) * (p i * ∏ j ∈ s, p j) := by
    dsimp [s]
    rw [mul_prod_erase _ (fun j => 2 * p j + 1) (mem_univ i),
      mul_prod_erase _ p (mem_univ i)]
    exact hprod
  have hlt := Nat.mul_lt_mul_of_pos_left (baseProduct_lt p s hs hp) (by positivity : 0 < 2 * p i + 1)
  rw [hp1, ← hc, pow_succ] at hlt
  simp only [← mul_assoc] at hlt
  have := (Nat.mul_lt_mul_right hpos).mp hlt
  have hgoal : 2 ^ s.card < p i := by nlinarith only [this]
  simpa [hcard] using hgoal

section Cycle
variable {ι : Type*} (p : ι → ℕ)

theorem baseProduct (s : Finset ι) :
    2 ^ s.card * (∏ i ∈ s, p i) ≤ ∏ i ∈ s, (2 * p i + 1) := by
  rw [← prod_const, ← prod_mul_distrib]
  exact prod_le_prod' fun _ _ => Nat.le_succ _

variable [Fintype ι] [DecidableEq ι]

theorem closed_eq_univ (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (hf : ι → ι) (hdvd : ∀ i, p i ∣ 2 * p (hf i) + 1)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (s : Finset ι) (hs : s.Nonempty) (hclosed : ∀ i ∈ s, hf i ∈ s) : s = univ := by
  have hd : (∏ i ∈ s, p i) ∣ ∏ i ∈ s, (2 * p i + 1) := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hne
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hne (hinj h)))
    · intro i hi
      exact (hdvd i).trans (dvd_prod_of_mem _ (hclosed i hi))
  obtain ⟨d, hd⟩ := hd
  have hpos : 0 < ∏ i ∈ s, p i := prod_pos fun i _ => (hp i).pos
  have hds : 2 ^ s.card + 1 ≤ d := by
    have hh := baseProduct_lt p s hs hp
    rw [hd, mul_comm (∏ i ∈ s, p i)] at hh
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hpos).mp hh)
  let t := univ \ s
  have hdis : Disjoint t s := disjoint_sdiff_self_left
  have hunion : t ∪ s = univ := sdiff_union_of_subset (subset_univ s)
  have hcard : Fintype.card ι = t.card + s.card := by
    rw [← card_union_of_disjoint hdis, hunion, card_univ]
  have hbalance : d * (∏ i ∈ t, (2 * p i + 1)) =
      (2 ^ (t.card + s.card) + 1) * ∏ i ∈ t, p i := by
    rw [← hunion, prod_union hdis, prod_union hdis, hd, hcard] at hprod
    apply Nat.eq_of_mul_eq_mul_right hpos
    linarith only [hprod]
  by_contra hne
  have ht : t.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    apply hne
    simpa [he] using hunion
  have ht2 : 2 ≤ 2 ^ t.card := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (card_pos.mpr ht))
  have htp : 0 < ∏ i ∈ t, p i := prod_pos fun i _ => (hp i).pos
  have hle := Nat.mul_le_mul hds (baseProduct p t)
  rw [hbalance, pow_add, ← mul_assoc] at hle
  have : (2 ^ s.card + 1) * 2 ^ t.card ≤ 2 ^ t.card * 2 ^ s.card + 1 :=
    le_of_mul_le_mul_right hle htp
  rw [add_mul, one_mul, mul_comm (2 ^ s.card)] at this
  omega

theorem orbit_length (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (f : ι → ι) (hdvd : ∀ i, p i ∣ 2 * p (f i) + 1)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    [Nonempty ι] : Bijective f ∧ ∀ x, minimalPeriod f x = Fintype.card ι := by
  have hsurj : Surjective f := by
    intro x
    have hi : univ.image f = univ := closed_eq_univ p hp hinj f hdvd hprod _
      (univ_nonempty.image f) (fun i _ => mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    obtain ⟨y, _, hy⟩ := mem_image.mp (hi ▸ mem_univ x)
    exact ⟨y, hy⟩
  have hfinj : Injective f := Finite.injective_iff_surjective.mpr hsurj
  refine ⟨⟨hfinj, hsurj⟩, fun x => ?_⟩
  let r := minimalPeriod f x
  have hr : 0 < r := minimalPeriod_pos_of_mem_periodicPts (hfinj.mem_periodicPts x)
  let s := (range r).image fun i => f^[i] x
  have hs : s.Nonempty := ⟨x, mem_image.mpr ⟨0, mem_range.mpr hr, rfl⟩⟩
  have hclosed (i : ι) (hi : i ∈ s) : f i ∈ s := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    apply mem_image.mpr
    refine ⟨(j + 1) % r, mem_range.mpr (Nat.mod_lt _ hr), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have hu := closed_eq_univ p hp hinj f hdvd hprod s hs hclosed
  have hcard : s.card = r := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi)
      (mem_range.mp hj)).mp hij
  rw [hu, card_univ] at hcard
  exact hcard.symm

end Cycle

theorem three_dvd_pow_add_one {r : ℕ} (ho : Odd r) : 3 ∣ 2 ^ r + 1 := by
  have h : (2 : ZMod 3) = -1 := by decide
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [h, ho.neg_one_pow, neg_add_cancel]

/-- A prime above `2 ^ (r - 1)` does not divide `2 ^ r + 1` (for odd `r ≥ 3`). -/
theorem large_not_dvd {r P : ℕ} (ho : Odd r) (hr : 3 ≤ r) (hP : P.Prime)
    (hlt : 2 ^ (r - 1) < P) : ¬ P ∣ 2 ^ r + 1 := by
  rintro ⟨c, hc⟩
  have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : 4 ≤ 2 ^ (r - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ 3 ≤ c by omega) with h | h | h | h
  · subst h; omega
  · subst h
    obtain ⟨k, hk⟩ := three_dvd_pow_add_one ho
    have h3 : 3 ∣ P := ⟨k, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hP).mp h3
    omega
  · subst h; omega
  · have : 3 * P ≤ P * c := by rw [mul_comm]; exact Nat.mul_le_mul_left P h
    omega

/-- Order lemma: if `ℓ ∣ 2 ^ r + 1` is prime and `2 ^ j ≠ 1` modulo `ℓ` for `1 ≤ j < r`,
then `ℓ ≡ 1 (mod 2r)`. -/
theorem prime_mod_of_order {r ℓ : ℕ} (hr : 0 < r) (hl : ℓ.Prime) (hdvd : ℓ ∣ 2 ^ r + 1)
    (hno : ∀ j, 1 ≤ j → j < r → (2 : ZMod ℓ) ^ j ≠ 1) : 2 * r ∣ ℓ - 1 := by
  have : Fact ℓ.Prime := ⟨hl⟩
  have hsum : (2 : ZMod ℓ) ^ r + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ r + 1) ℓ).mpr hdvd
  have hneg : (2 : ZMod ℓ) ^ r = -1 := by linear_combination hsum
  have hl2 : ℓ ≠ 2 := by
    rintro rfl
    have : (2 : ℕ) ∣ 2 ^ r + 1 := hdvd
    have h2 : 2 ∣ 2 ^ r := dvd_pow_self 2 hr.ne'
    omega
  have htwo : (2 : ZMod ℓ) ≠ 0 := by
    intro hz
    have := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by exact_mod_cast hz)
    exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp this)
  have hone : (-1 : ZMod ℓ) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod ℓ) = 0 := by linear_combination -h
    exact htwo h2
  set o := orderOf (2 : ZMod ℓ) with ho
  have hodvd : o ∣ 2 * r := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show (2 : ZMod ℓ) ^ (2 * r) = ((2 : ZMod ℓ) ^ r) ^ 2 by rw [← pow_mul, mul_comm]]
    rw [hneg]; ring
  have hopos : 0 < o := Nat.pos_of_dvd_of_pos hodvd (by omega)
  have hpow : (2 : ZMod ℓ) ^ o = 1 := pow_orderOf_eq_one _
  have hge : r ≤ o := by
    by_contra h
    exact hno o hopos (by omega) hpow
  have hne : o ≠ r := by
    intro h
    rw [h, hneg] at hpow
    exact hone hpow
  have heq : o = 2 * r := by
    obtain ⟨k, hk⟩ := hodvd
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with h | h | h | h
    · subst h; omega
    · subst h; omega
    · subst h; omega
    · have : o * 3 ≤ o * k := Nat.mul_le_mul_left o h
      omega
  rw [← heq]
  exact ZMod.orderOf_dvd_card_sub_one htwo

theorem two_step_impossible {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ι → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (hodd : Odd (Fintype.card ι)) (hr3 : 3 ≤ Fintype.card ι)
    (f : ι → ι) (d : ι → ℕ) (he : ∀ i, 2 * p (f i) + 1 = p i * d i)
    (hK : ∀ a b c, d a ≠ 1 → d b ≠ 1 → d c ≠ 1 → a = b ∨ a = c ∨ b = c) : False := by
  have hdvd : ∀ i, p i ∣ 2 * p (f i) + 1 := fun i => ⟨d i, he i⟩
  obtain ⟨hbij, hperiod⟩ := orbit_length p hp hinj f hdvd hprod
  have hlarge (i : ι) : 2 ^ (Fintype.card ι - 1) < p i :=
    large_prime p hp (by omega) hprod i
  have hprod_d : (∏ i, d i) = 2 ^ Fintype.card ι + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, d i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (he i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ Fintype.card ι + 1) := hprod.trans (mul_comm _ _)
  set r := Fintype.card ι with hrdef
  have h4 : 4 ≤ 2 ^ (r - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd_dvd (i : ι) : d i ∣ 2 ^ r + 1 := by
    rw [← hprod_d]; exact dvd_prod_of_mem d (mem_univ i)
  -- the coordinate carrying 3
  obtain ⟨x, hx⟩ : ∃ x, 3 ∣ d x := by
    have h3 : 3 ∣ ∏ i, d i := by rw [hprod_d]; exact three_dvd_pow_add_one hodd
    obtain ⟨i, _, hi⟩ := ((show Nat.Prime 3 by decide).prime.dvd_finsetProd_iff d).mp h3
    exact ⟨i, hi⟩
  have hdx : d x ≠ 1 := by intro h; rw [h] at hx; norm_num at hx
  set y := f x with hy
  -- the step after the 3-step is not a doubling step
  have hdy : d y ≠ 1 := by
    intro h1
    have e1 := he y
    rw [h1, mul_one] at e1
    have e2 : 2 * p y + 1 = p x * d x := he x
    have h3 : 3 ∣ 2 * p y + 1 := by rw [e2]; exact Dvd.dvd.mul_left hx _
    rw [← e1] at h3
    have h3' : 3 ∣ p (f y) := by omega
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hp (f y))).mp h3'
    have := hlarge (f y)
    omega
  have hxy : x ≠ y := by
    intro h
    have hfix : IsFixedPt f x := h.symm
    have h1 := hperiod x
    rw [minimalPeriod_eq_one_iff_isFixedPt.mpr hfix] at h1
    omega
  have hothers (z : ι) (hzx : z ≠ x) (hzy : z ≠ y) : d z = 1 := by
    by_contra hz
    rcases hK x y z hdx hdy hz with h | h | h
    · exact hxy h
    · exact hzx h.symm
    · exact hzy h.symm
  have hloop : f^[r - 1] y = x := by
    have h1 : f^[r - 1] (f x) = f^[r - 1 + 1] x := (iterate_succ_apply f (r - 1) x).symm
    rw [show r - 1 + 1 = r by omega] at h1
    rw [show y = f x from rfl, h1, ← hperiod x, iterate_minimalPeriod]
  have hny (j : ℕ) (hj1 : 1 ≤ j) (hjr : j < r) : f^[j] y ≠ y := by
    intro h
    have hl : j < minimalPeriod f y := by rw [hperiod]; exact hjr
    have h0 : 0 < minimalPeriod f y := by rw [hperiod]; omega
    have := (iterate_eq_iterate_iff_of_lt_minimalPeriod hl h0).mp
      (by rw [iterate_zero_apply]; exact h)
    omega
  have hnx (j : ℕ) (hjr : j < r - 1) : f^[j] y ≠ x := by
    intro h
    have hl : j < minimalPeriod f y := by rw [hperiod]; omega
    have hl2 : r - 1 < minimalPeriod f y := by rw [hperiod]; omega
    have := (iterate_eq_iterate_iff_of_lt_minimalPeriod hl hl2).mp (h.trans hloop.symm)
    omega
  have hrun (j : ℕ) (hj1 : 1 ≤ j) (hj : j < r - 1) :
      p (f^[j] y) = 2 * p (f^[j + 1] y) + 1 := by
    have h1 := he (f^[j] y)
    rw [hothers _ (hnx j hj) (hny j hj1 (by omega)), mul_one] at h1
    rw [iterate_succ_apply']; exact h1.symm
  have hchain (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ r - 1) :
      p (f^[1] y) + 1 = 2 ^ (j - 1) * (p (f^[j] y) + 1) := by
    induction j with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      · rw [ih hk (by omega), hrun k hk (by omega)]
        rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ]; ring
  -- run-length lemma: every prime of `d y` is `≡ 1 (mod 2r)`
  have hprime_mod (ℓ : ℕ) (hl : ℓ.Prime) (hld : ℓ ∣ d y) : 2 * r ∣ ℓ - 1 := by
    apply prime_mod_of_order (by omega) hl (hld.trans (hd_dvd y))
    intro j hj1 hjr hpow
    have : Fact ℓ.Prime := ⟨hl⟩
    have hl1 : ℓ ∣ 2 * p (f^[1] y) + 1 := by
      rw [iterate_one, he y]; exact Dvd.dvd.mul_left hld _
    have hc := hchain j hj1 (by omega)
    have hz : ((2 * p (f^[1] y) + 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hl1
    have hc' : ((p (f^[1] y) + 1 : ℕ) : ZMod ℓ) =
        ((2 ^ (j - 1) * (p (f^[j] y) + 1) : ℕ) : ZMod ℓ) := by rw [hc]
    push_cast at hz hc'
    have key : ((p (f^[j] y) : ℕ) : ZMod ℓ) = 0 := by
      have h2j : (2 : ZMod ℓ) ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h5 : (2 : ZMod ℓ) ^ j * (((p (f^[j] y) : ℕ) : ZMod ℓ) + 1) = 1 := by
        rw [h2j]; linear_combination hz - 2 * hc'
      rw [hpow, one_mul] at h5
      linear_combination h5
    have hdv := (ZMod.natCast_eq_zero_iff _ _).mp key
    have heq := (Nat.prime_dvd_prime_iff_eq hl (hp _)).mp hdv
    have hbad : p (f^[j] y) ∣ 2 ^ r + 1 := by rw [← heq]; exact hld.trans (hd_dvd y)
    exact large_not_dvd hodd hr3 (hp _) (hlarge _) hbad
  -- work modulo the least prime factor `q` of `r`
  obtain ⟨q, hqdef⟩ : ∃ q, r.minFac = q := ⟨_, rfl⟩
  have hq : q.Prime := hqdef ▸ Nat.minFac_prime (by omega)
  have hqr : q ∣ r := hqdef ▸ Nat.minFac_dvd r
  have hqle : q ≤ r := hqdef ▸ Nat.minFac_le (by omega)
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hqr
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqr)
  have : Fact q.Prime := ⟨hq⟩
  have hdyq : ((d y : ℕ) : ZMod q) = 1 := by
    have key : ∀ m, m ∣ d y → ((m : ℕ) : ZMod q) = 1 := by
      intro m
      induction m using induction_on_primes with
      | zero =>
        intro h
        have h2 : 2 ^ r + 1 = 0 := Nat.eq_zero_of_zero_dvd (h.trans (hd_dvd y))
        exact absurd h2 (Nat.succ_ne_zero _)
      | one => intro _; simp
      | prime_mul ℓ m hl ih =>
        intro h
        have hℓ : 2 * r ∣ ℓ - 1 := hprime_mod ℓ hl ((dvd_mul_right ℓ m).trans h)
        have hm := ih ((dvd_mul_left m ℓ).trans h)
        have hlq : ((ℓ : ℕ) : ZMod q) = 1 := by
          obtain ⟨c, hc⟩ := hqr
          obtain ⟨e, he'⟩ := hℓ
          have h1 : ℓ = 2 * r * e + 1 := (Nat.sub_eq_iff_eq_add (by have := hl.two_le; omega)).mp he'
          rw [h1, hc]; push_cast; simp
        push_cast
        rw [hlq, hm, one_mul]
    exact key _ dvd_rfl
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro hz
    have h0 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hz
    have := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hA (j : ℕ) (hj : j ≤ r - 1) :
      ((p y : ℕ) : ZMod q) + 1 = 2 ^ j * (((p (f^[j] y) : ℕ) : ZMod q) + 1) := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · have h1 := he y
      have hc := hchain j hpos hj
      have h1' : ((2 * p (f y) + 1 : ℕ) : ZMod q) = ((p y * d y : ℕ) : ZMod q) := by rw [h1]
      have hc' : ((p (f^[1] y) + 1 : ℕ) : ZMod q) =
          ((2 ^ (j - 1) * (p (f^[j] y) + 1) : ℕ) : ZMod q) := by rw [hc]
      push_cast at h1' hc'
      rw [hdyq, mul_one] at h1'
      rw [iterate_one] at hc'
      have h2j : (2 : ZMod q) ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [h2j]
      linear_combination (-1 : ZMod q) * h1' + 2 * hc'
  have hdxq : ((d x : ℕ) : ZMod q) = 2 ^ r + 1 := by
    have hcast : ((∏ i, d i : ℕ) : ZMod q) = ((2 ^ r + 1 : ℕ) : ZMod q) := by rw [hprod_d]
    push_cast at hcast
    rw [← mul_prod_erase univ (fun i => ((d i : ℕ) : ZMod q)) (mem_univ x)] at hcast
    have hrest : ∏ i ∈ univ.erase x, ((d i : ℕ) : ZMod q) = 1 := by
      apply prod_eq_one
      intro i hi
      have hix : i ≠ x := ne_of_mem_erase hi
      by_cases hiy : i = y
      · rw [hiy]; exact hdyq
      · rw [hothers i hix hiy]; simp
    rw [hrest, mul_one] at hcast
    exact hcast
  have hX : ((p x : ℕ) : ZMod q) + 1 = 2 ^ r := by
    have h1 : 2 * p y + 1 = p x * d x := he x
    have h1' : ((2 * p y + 1 : ℕ) : ZMod q) = ((p x * d x : ℕ) : ZMod q) := by rw [h1]
    push_cast at h1'
    rw [hdxq] at h1'
    have hA' := hA (r - 1) le_rfl
    rw [hloop] at hA'
    have h2r : (2 : ZMod q) ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ']; congr 1; omega
    linear_combination (-1 : ZMod q) * h1' + 2 * hA' - (((p x : ℕ) : ZMod q) + 1) * h2r
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  set j0 := (2 * r - 1) % (q - 1) with hj0
  have hj0lt : j0 < q - 1 := Nat.mod_lt _ (by omega)
  have hj0r : j0 ≤ r - 1 := by omega
  have hpowq : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2q
  have hsplit : (2 : ZMod q) ^ (2 * r - 1) = 2 ^ j0 := by
    rw [← Nat.mod_add_div (2 * r - 1) (q - 1), pow_add, pow_mul, hpowq, one_pow, mul_one]
  have hmain := hA j0 hj0r
  have hAx := hA (r - 1) le_rfl
  rw [hloop, hX] at hAx
  have h2r1 : (2 : ZMod q) ^ (r - 1) * 2 ^ r = 2 ^ (2 * r - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [h2r1, hsplit] at hAx
  rw [hAx] at hmain
  have hunit : (2 : ZMod q) ^ j0 ≠ 0 := pow_ne_zero _ h2q
  have hP : ((p (f^[j0] y) : ℕ) : ZMod q) = 0 := by
    have h5 : (2 : ZMod q) ^ j0 * ((p (f^[j0] y) : ℕ) : ZMod q) = 0 := by
      linear_combination (-1 : ZMod q) * hmain
    exact (mul_eq_zero.mp h5).resolve_left hunit
  have hdv := (ZMod.natCast_eq_zero_iff _ _).mp hP
  have heq := (Nat.prime_dvd_prime_iff_eq hq (hp _)).mp hdv
  have hl := hlarge (f^[j0] y)
  have hrlt : r - 1 < 2 ^ (r - 1) := Nat.lt_two_pow_self
  omega

/-- Set-level form: a set of primes satisfying the squarefree fixed-point product equation, of odd
size at least 3, has at least three primes `p` that are not of the form `2q + 1` with `q` in the
set. -/
theorem no_cycle_small_K (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hodd : Odd P.card)
    (h3 : 3 ≤ P.card)
    (hK : (P.filter (fun p => ∀ q ∈ P, p ≠ 2 * q + 1)).card ≤ 2)
    (he : (∏ p ∈ P, (2 * p + 1)) = (2 ^ P.card + 1) * ∏ p ∈ P, p) : False := by
  classical
  have hc : Fintype.card P = P.card := by simp
  obtain ⟨a0, ha0⟩ := card_pos.mp (show 0 < P.card by omega)
  have : Nonempty P := ⟨⟨a0, ha0⟩⟩
  let p : P → ℕ := fun i => i.1
  have hpP : ∀ i : P, (p i).Prime := fun i => hp i.1 i.2
  have hinj : Injective p := Subtype.val_injective
  have hprod : (∏ i : P, (2 * p i + 1)) = (2 ^ Fintype.card P + 1) * ∏ i : P, p i := by
    have h1 : (∏ i : P, (2 * p i + 1)) = ∏ q ∈ P, (2 * q + 1) :=
      Finset.prod_coe_sort P (fun q => 2 * q + 1)
    have h2 : (∏ i : P, p i) = ∏ q ∈ P, q := Finset.prod_coe_sort P (fun q => q)
    rw [h1, h2, hc]; exact he
  have hex : ∀ i : P, ∃ j : P, p i ∣ 2 * p j + 1 ∧
      ((∃ k : P, p i = 2 * p k + 1) → p i = 2 * p j + 1) := by
    intro i
    by_cases h : ∃ k : P, p i = 2 * p k + 1
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, ⟨1, by rw [mul_one]; exact hk.symm⟩, fun _ => hk⟩
    · have hd : p i ∣ ∏ j : P, p j := dvd_prod_of_mem p (mem_univ i)
      have hL : p i ∣ ∏ j : P, (2 * p j + 1) := by
        rw [hprod]; exact dvd_mul_of_dvd_right hd _
      obtain ⟨j, _, hj⟩ := ((hpP i).prime.dvd_finsetProd_iff (fun j => 2 * p j + 1)).mp hL
      exact ⟨j, hj, fun h' => absurd h' h⟩
  choose f hf hf2 using hex
  choose d hd using hf
  have hgood : ∀ i : P, d i ≠ 1 → p i ∈ P.filter (fun p => ∀ q ∈ P, p ≠ 2 * q + 1) := by
    intro i hi
    refine mem_filter.mpr ⟨i.2, fun q hq h => hi ?_⟩
    have h1 := hf2 i ⟨⟨q, hq⟩, h⟩
    have h2 := hd i
    rw [← h1] at h2
    have h3 : p i * 1 = p i * d i := by rw [mul_one]; exact h2
    exact (Nat.eq_of_mul_eq_mul_left (hpP i).pos h3).symm
  have hK' : ∀ a b c : P, d a ≠ 1 → d b ≠ 1 → d c ≠ 1 → a = b ∨ a = c ∨ b = c := by
    intro a b c ha hb hc'
    by_contra hcon
    push Not at hcon
    obtain ⟨hab, hac, hbc⟩ := hcon
    have hsub : ({p a, p b, p c} : Finset ℕ) ⊆
        P.filter (fun p => ∀ q ∈ P, p ≠ 2 * q + 1) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hgood a ha
      · exact hgood b hb
      · exact hgood c hc'
    have hcard : ({p a, p b, p c} : Finset ℕ).card = 3 :=
      card_eq_three.mpr ⟨p a, p b, p c, fun h => hab (hinj h), fun h => hac (hinj h),
        fun h => hbc (hinj h), rfl⟩
    have := card_le_card hsub
    omega
  exact two_step_impossible hpP hinj hprod (by rw [hc]; exact hodd) (by rw [hc]; exact h3)
    f d hd hK'


/-- Seven counts closed by the block argument (blocks of 17 modulo 3, 5, 11, 13, 19; for 235
blocks of 27 modulo 3, 5, 11, 13, 19, 29). -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card ∈ ({209, 215, 221, 235, 259, 265, 299} : Finset ℕ) → OeisA245211.a n ≠ n

/-- The count 207 (blocks of 17 modulo 3, 5, 11, 13, 19; a larger table). -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card = 207 → OeisA245211.a n ≠ n

/-- Exactly three non-doubling steps in the prime cycle. -/
def H3 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n → 99 ≤ n.primeFactors.card → Odd n.primeFactors.card → (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) → (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) → n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 → n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 → n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 → n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 141 → (¬ ( (∃ m t e : ℕ, ∃ L : List ℕ, m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧ t + 2 ≤ n.primeFactors.card ∧ 2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧ 2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧ (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧ (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧ e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) ∨ (∃ l : ℕ, l.Prime ∧ 3 < l ∧ n.primeFactors.card = 3 * l ∧ IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧ ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3))) → 199 < n.primeFactors.card ∧ n.primeFactors.card ≤ 300 →
    n.primeFactors.card ≠ 207 → n.primeFactors.card ∉ ({209, 215, 221, 235, 259, 265, 299} : Finset ℕ) →
    (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3 → OeisA245211.a n ≠ n

/-- At least four non-doubling steps in the prime cycle. -/
def H4 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n → 99 ≤ n.primeFactors.card → Odd n.primeFactors.card → (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) → (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) → n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 → n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 → n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 → n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 141 → (¬ ( (∃ m t e : ℕ, ∃ L : List ℕ, m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧ t + 2 ≤ n.primeFactors.card ∧ 2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧ 2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧ (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧ (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧ e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) ∨ (∃ l : ℕ, l.Prime ∧ 3 < l ∧ n.primeFactors.card = 3 * l ∧ IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧ ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3))) → 199 < n.primeFactors.card ∧ n.primeFactors.card ≤ 300 →
    n.primeFactors.card ≠ 207 → n.primeFactors.card ∉ ({209, 215, 221, 235, 259, 265, 299} : Finset ℕ) →
    4 ≤ (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card → OeisA245211.a n ≠ n

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1.H2 := by
  intro hS hT hA hB n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  by_cases h207 : n.primeFactors.card = 207
  · exact hT n h1 h207
  by_cases hS1 : n.primeFactors.card ∈ ({209, 215, 221, 235, 259, 265, 299} : Finset ℕ)
  · exact hS n h1 hS1
  by_cases hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card ≤ 2
  · intro ha
    exact no_cycle_small_K _ (fun p hp => Nat.prime_of_mem_primeFactors hp) h3 (by omega) hK
      (OMA.R_OeisA245211_conjecture_R2.squarefree_fixed_point_product h1 ha)
  · rcases (show (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3 ∨ 4 ≤ (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card by omega) with h | h
    · exact hA n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h207 hS1 h
    · exact hB n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h207 hS1 h

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1
