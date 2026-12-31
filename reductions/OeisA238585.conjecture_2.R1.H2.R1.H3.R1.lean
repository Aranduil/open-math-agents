import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R1

/-!
# A cube-root sieve for the second index

The finite certificate gives two indices throughout the range from 45 to 144.
Above that range, sieve the norms by small primes. Each composite survivor
is a product of two large primes congruent to one modulo four. Distinct
indices give distinct factor pairs, so a bound on pairs controls the loss.
-/

namespace OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H3_R1

open Finset

private noncomputable def base (p : ℕ) := Nat.nth Nat.Prime (p - 1)

private noncomputable def value (n p : ℕ) := base p ^ 2 + (base n - 1) ^ 2

private def table : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
  727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829]

private def indices : List (ℕ × ℕ) := [
  (17, 41), (3, 23), (5, 7), (19, 31), (5, 13), (3, 19), (3, 19), (23, 37),
  (13, 23), (17, 23), (5, 13), (3, 19), (3, 23), (7, 37), (11, 17), (19, 29),
  (3, 7), (19, 23), (11, 13), (5, 17), (3, 19), (3, 13), (13, 31), (3, 5),
  (11, 53), (37, 61), (7, 19), (2, 3), (3, 5), (19, 73), (31, 59), (2, 3),
  (7, 23), (3, 29), (2, 17), (19, 31), (3, 7), (5, 23), (5, 7), (3, 23),
  (7, 23), (3, 19), (2, 23), (5, 41), (7, 11), (19, 23), (11, 29), (3, 7),
  (11, 13), (2, 11), (7, 31), (2, 3), (7, 19), (7, 17), (37, 71), (5, 11),
  (5, 53), (17, 29), (7, 31), (2, 3), (5, 7), (3, 5), (5, 17), (19, 23),
  (2, 19), (7, 17), (3, 5), (19, 31), (11, 29), (3, 19), (13, 17), (2, 7),
  (3, 23), (5, 13), (7, 23), (3, 7), (7, 17), (3, 7), (3, 5), (2, 19),
  (17, 43), (5, 17), (31, 37), (7, 23), (83, 127), (3, 23), (73, 103), (19, 31),
  (5, 7), (5, 11), (5, 13), (19, 31), (3, 7), (5, 13), (11, 17), (7, 71),
  (5, 7), (5, 17), (7, 31), (13, 47)]

private def slow (v : ℕ) : Bool :=
  decide (2 ≤ v) && (List.range' 2 (v.sqrt - 1)).all (fun d => decide (¬ d ∣ v))

private lemma slow_spec (v : ℕ) : slow v = true ↔ v.Prime := by
  have interval (d : ℕ) : d ∈ List.range' 2 (v.sqrt - 1) ↔ 2 ≤ d ∧ d ≤ v.sqrt := by
    rw [List.mem_range'_1]
    omega
  simp [slow, List.all_eq_true, interval, Nat.prime_def_le_sqrt, and_imp]

private def test (v : ℕ) : Bool :=
  if v ≤ 30 then slow v else decide (v.gcd (Nat.factorial 30) = 1)

private lemma gcd_test {v B : ℕ} (h : B < v) (hv : v < B^2) :
    v.gcd B.factorial = 1 ↔ v.Prime := by
  have hB : 1 < B := by
    by_contra! he
    interval_cases B <;> norm_num at hv; omega
  constructor
  · intro hg
    by_contra hn
    have hp := Nat.minFac_prime (show v ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < v by omega) hn
    have hle : v.minFac ≤ B := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos hle)
    rw [hg] at hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => h.not_ge ((hp.dvd_factorial).mp hd))

private lemma test_spec (v : ℕ) (hv : v < 830) : test v = true ↔ v.Prime := by
  unfold test
  split
  · exact slow_spec v
  · rw [decide_eq_true_eq, gcd_test (by omega) (by norm_num; omega)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private lemma table_ok : (Nat.primesBelow 830).sort = table := by
  let L := (List.range 830).filter test
  have he : L.toFinset = Nat.primesBelow 830 := by
    ext x
    by_cases h : x < 830
    · simp [L, test_spec x h, Nat.primesBelow, h]
    · simp [L, Nat.primesBelow, h]
  have hs : L.toFinset.sort = L :=
    (List.toFinset_sort (· ≤ ·) (List.nodup_range.filter _)).mpr
      (List.pairwise_le_range.filter _)
  rw [← he, hs]
  unfold L
  decide +kernel

set_option maxRecDepth 5000 in
private lemma lookup {p : ℕ} (hp : p ≤ 144) : base p = table.getD (p-1) 0 := by
  let P := fun x : ℕ => x < 830 ∧ x.Prime
  have hf : (Set.ofPred P).Finite := (Set.finite_lt_nat 830).subset fun _ h => h.1
  have he : hf.toFinset = Nat.primesBelow 830 := by
    ext x
    simp [P, Nat.primesBelow]
  have hs : p-1 < table.length := lt_of_lt_of_le (by omega : p-1 < 144) (by decide)
  rw [← table_ok, length_sort, Nat.primesBelow_card_eq_primeCounting'] at hs
  have hb : base p < 830 := Nat.nth_lt_of_lt_count hs
  have hc : Nat.count P (base p) = Nat.count Nat.Prime (base p) := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    ext x
    simp only [mem_filter, mem_range, P]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.trans hb,h.2⟩⟩
  have h := Nat.nth_count (p := P) (n := base p) ⟨hb, Nat.prime_nth_prime _⟩
  rw [hc, base, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
    Nat.nth_eq_getD_sort hf, he] at h
  rw [← table_ok]
  exact h.symm

private def largeTest (v : ℕ) : Bool :=
  decide (1024 < v ∧ v < 1024^2 ∧ v.gcd (Nat.factorial 1024) = 1)

private lemma largeTest_spec {v : ℕ} (h : largeTest v = true) : v.Prime := by
  simp only [largeTest, decide_eq_true_eq] at h
  exact (gcd_test h.1 h.2.1).mp h.2.2

private def valid (n p : ℕ) : Bool :=
  decide (p < n) && test p && largeTest ((table.getD (p-1) 0)^2 + (table.getD (n-1) 0 - 1)^2)

private def checkRow (n : ℕ) : Bool :=
  let r := indices.getD (n-45) (0,0)
  decide (r.1 < r.2) && valid n r.1 && valid n r.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private lemma rows : (List.range' 45 100).all checkRow = true := by decide +kernel

private lemma finite_pairs (n : ℕ) (lo : 45 ≤ n) (hi : n ≤ 144) :
    ∃ i j : ℕ, i < j ∧ (i < n ∧ i.Prime ∧ (value n i).Prime) ∧
      (j < n ∧ j.Prime ∧ (value n j).Prime) := by
  have hr := List.all_eq_true.mp rows n (by rw [List.mem_range'_1]; omega)
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hr
  have sound (p : ℕ) (h : valid n p = true) : p < n ∧ p.Prime ∧ (value n p).Prime := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := (test_spec p (by omega)).mp h.1.2
    have hy := largeTest_spec h.2
    refine ⟨h.1.1, hp, ?_⟩
    rw [value, lookup (h.1.1.le.trans hi), lookup hi]
    exact hy
  exact ⟨_, _, hr.1.1, sound _ hr.1.2, sound _ hr.2⟩

open scoped Classical

private noncomputable def bound (n : ℕ) := 2 * (base n - 1)^2

private noncomputable def survivors (n : ℕ) : Finset ℕ :=
  (Ico 5 n).filter fun p => p.Prime ∧
    ∀ d : ℕ, d.Prime → d^3 ≤ bound n → ¬ d ∣ value n p

private def represents (n v : ℕ) : Prop :=
  ∃ p ∈ Ico 5 n, p.Prime ∧ value n p = v

private noncomputable def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 2 (bound n)) ×ˢ (Icc 2 (bound n))).filter fun ab =>
    ab.1.Prime ∧ ab.2.Prime ∧ ab.1 ≤ ab.2 ∧ bound n < ab.1^3 ∧
    ab.1 % 4 = 1 ∧ ab.2 % 4 = 1 ∧
    represents n (ab.1 * ab.2)

private lemma factor {v B : ℕ} (hv : 1 < v) (hb : v ≤ B) (hn : ¬ v.Prime)
    (hs : ∀ d : ℕ, d.Prime → d^3 ≤ B → ¬ d ∣ v) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ B < a^3 ∧ v = a*b := by
  let a := v.minFac
  have ha : a.Prime := Nat.minFac_prime hv.ne'
  have hd : a ∣ v := Nat.minFac_dvd _
  have hcube : B < a^3 := lt_of_not_ge fun h => hs a ha h hd
  obtain ⟨b, he⟩ := hd
  have hab : a ≤ b := by
    have hsq : a^2 ≤ v := Nat.minFac_sq_le_self (by omega) hn
    rw [sq, he] at hsq
    exact le_of_mul_le_mul_left hsq ha.pos
  have hbp : b.Prime := by
    by_contra h
    have ht : 1 < b := ha.one_lt.trans_le hab
    have hsmall : a ≤ b.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime ht.ne').two_le
        ((Nat.minFac_dvd b).trans (he.symm ▸ dvd_mul_left b a : b ∣ v))
    have hsq := Nat.minFac_sq_le_self (show 0 < b by omega) h
    have hle : a^3 ≤ B := calc
      a^3 = a * a^2 := by ring
      _ ≤ a * b := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hsmall 2).trans hsq)
      _ = v := he.symm
      _ ≤ B := hb
    exact hcube.not_ge hle
  exact ⟨a,b,ha,hbp,hab,hcube,he⟩

private lemma split_prime {n p q : ℕ} {r : ℕ} (hpn : p < n) (hp : 5 ≤ p)
    (hq : q.Prime) (hr : r.Prime) (hbig : bound n < q^3) (heq : value n p = q*r) : q % 4 = 1 := by
  have hn : n-1+2 ≤ base n := Nat.add_two_le_nth_prime _
  have ht : 2 < q := by
    by_contra! h
    have hu := Nat.pow_le_pow_left h 3
    unfold bound at hbig
    nlinarith [show 5 ≤ base n - 1 by omega]
  have : Fact q.Prime := ⟨hq⟩
  have hd : q ∣ value n p := ⟨r, heq⟩
  have hz := (ZMod.natCast_eq_zero_iff _ q).2 hd
  unfold value at hz
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at hz
  have hne : ((base p : ℕ) : ZMod q) ≠ 0 := by
    intro he
    have hqp := (ZMod.natCast_eq_zero_iff _ q).1 he
    have hbase : (base p).Prime := Nat.prime_nth_prime _
    have hqp' := ((Nat.dvd_prime hbase).mp hqp).resolve_left hq.ne_one
    rw [he, zero_pow two_ne_zero, zero_add] at hz
    have hd' := (ZMod.natCast_eq_zero_iff (base n - 1) q).1 (by
      exact Classical.byContradiction fun h => pow_ne_zero 2 h hz)
    have hdiv : q^2 ∣ value n p := by
      apply dvd_add
      · exact pow_dvd_pow_of_dvd hqp _
      · exact pow_dvd_pow_of_dvd hd' _
    rw [heq, sq] at hdiv
    have hqr := ((Nat.dvd_prime hr).mp
      (Nat.dvd_of_mul_dvd_mul_left hq.pos hdiv)).resolve_left hq.ne_one
    unfold value at heq
    rw [← hqr, hqp'] at heq
    nlinarith [show 0 < base n - 1 by omega]
  have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := ((base n - 1 : ℕ) : ZMod q))
    hne (by linear_combination hz)
  rcases hq.eq_two_or_odd with h | h <;> omega

private lemma loss (n : ℕ) :
    ((survivors n).filter fun p => ¬ (value n p).Prime).card ≤ (pairs n).card := by
  let bad := (survivors n).filter fun p => ¬ (value n p).Prime
  have rep (p : ℕ) (hp : p ∈ bad) :
      ∃ z ∈ pairs n, value n p = z.1*z.2 := by
    obtain ⟨hs, hn⟩ := mem_filter.mp hp
    obtain ⟨hi, hprime, sieve⟩ := mem_filter.mp hs
    obtain ⟨hlo,hup⟩ := mem_Ico.mp hi
    have hx : base p < base n :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : p-1 < n-1)
    have hx' : 2 ≤ base p := (Nat.prime_nth_prime _).two_le
    have hv : 1 < value n p := by unfold value; nlinarith
    have hb : value n p ≤ bound n := by
      unfold value bound
      nlinarith [show base p ≤ base n - 1 by omega]
    obtain ⟨a,b,ha,hd,hab,hc,he⟩ := factor hv hb hn sieve
    have hb' : b ≤ bound n := by
      rw [he] at hb
      exact (Nat.le_mul_of_pos_left b ha.pos).trans hb
    have hra := split_prime hup hlo ha hd hc he
    have hrb := split_prime hup hlo hd ha (hc.trans_le (Nat.pow_le_pow_left hab 3))
      (he.trans (Nat.mul_comm a b))
    refine ⟨(a,b), ?_, he⟩
    rw [pairs, mem_filter, mem_product]
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact mem_Icc.mpr ⟨ha.two_le, hab.trans hb'⟩
    · exact mem_Icc.mpr ⟨hd.two_le, hb'⟩
    · exact ⟨ha,hd,hab,hc,hra,hrb,p,hi,hprime,he⟩
  choose! f hf he using rep
  apply card_le_card_of_injOn f hf
  intro p hp q hq heq
  have hv : value n p = value n q := by rw [he p hp, he q hq, heq]
  have hi : 5 ≤ p := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hj : 5 ≤ q := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  unfold value at hv
  have heq' : base p = base q := by nlinarith
  have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq'
  omega

private lemma two (n : ℕ) (hn : 44 < n)
    (hc : 144 < n → 6 ≤ (survivors n).card)
    (hd : 144 < n → 5 * (pairs n).card ≤ 4 * (survivors n).card) :
    ∃ i j : ℕ, i < j ∧ (i < n ∧ i.Prime ∧ (value n i).Prime) ∧
      (j < n ∧ j.Prime ∧ (value n j).Prime) := by
  rcases le_or_gt n 144 with hl | hl
  · exact finite_pairs n hn hl
  specialize hc hl
  specialize hd hl
  have he := loss n
  have hf := card_filter_add_card_filter_not (s := survivors n) (fun p => (value n p).Prime)
  have hg : 1 < ((survivors n).filter fun p => (value n p).Prime).card := by omega
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hg
  have spec (p : ℕ) (h : p ∈ (survivors n).filter fun p => (value n p).Prime) :
      p < n ∧ p.Prime ∧ (value n p).Prime := by
    obtain ⟨hs, hv⟩ := mem_filter.mp h
    obtain ⟨hr,hp,_⟩ := mem_filter.mp hs
    exact ⟨(mem_Ico.mp hr).2,hp,hv⟩
  rcases hne.lt_or_gt with h | h
  · exact ⟨i,j,h,spec i hi,spec j hj⟩
  · exact ⟨j,i,h,spec j hj,spec i hi⟩

/-- Lower bound for the sifted set when neither small index works. -/
def H1 : Prop :=
  ∀ n : ℕ, 144 < n → ¬ (value n 2).Prime → ¬ (value n 3).Prime →
    6 ≤ (survivors n).card

/-- Upper bound for ordered-by-size prime pairs on the same sequence of norms. -/
def H2 : Prop :=
  ∀ n : ℕ, 144 < n → ¬ (value n 2).Prime → ¬ (value n 3).Prime →
    5 * (pairs n).card ≤ 4 * (survivors n).card

theorem main : H1 → H2 → OMA.R_OeisA238585_conjecture_2_R1_H2_R1.H3 := by
  intro h1 h2 n p hn ha hb hp _ hfirst
  change ¬ Nat.Prime (9 + (base n - 1)^2) at ha
  change ¬ Nat.Prime (25 + (base n - 1)^2) at hb
  have ha' : ¬ (value n 2).Prime := by simpa [value, base] using ha
  have hb' : ¬ (value n 3).Prime := by simpa [value, base] using hb
  obtain ⟨i,j,hij,⟨hin,hip,hiv⟩,hjn,hjp,hjv⟩ := two n hn
    (fun hl => h1 n hl ha' hb') (fun hl => h2 n hl ha' hb')
  have hi : 5 ≤ i := by
    by_contra! h
    have := hip.two_le
    interval_cases i
    · exact ha' hiv
    · exact hb' hiv
    · exact (by decide : ¬ Nat.Prime 4) hip
  have hpi : p ≤ i := by
    by_contra! h
    exact hfirst i hi h ⟨mem_Ico.mpr ⟨by omega,hin⟩,hip,hiv⟩
  exact ⟨j,hpi.trans_lt hij,mem_Ico.mpr ⟨by omega,hjn⟩,hjp,hjv⟩

end OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H3_R1
