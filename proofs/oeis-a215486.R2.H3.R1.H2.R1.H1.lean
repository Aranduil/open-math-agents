import OMAReductions.R_oeis_a215486_R2_H3_R1_H2_R1

/-!
A215486. A composite counterexample congruent to 2 modulo 3 must have at
least 21341 distinct prime factors at least 2520, hence is at least
2520^21341. The proof uses the prime-factor ratio method of my Erdős 828
calculation (PR 406685), with two changes.

First, every prime factor is 5 modulo 6 and the quotient (n-1)/φ(n)
is 1 modulo 3, hence at least 4. Second, each block of 210 has only
24 admissible residues for factors above 2520. Sorted large factors
therefore have p_j ≥ 2328 + 8j, starting at j = 0. Bernoulli's inequality
bounds (p_j/(p_j-1))^8 by p_j/(p_j-8). The resulting bounds telescope.
The kernel checks the small-prime contribution is less than 7/3.
-/

namespace ThinFactors
open Finset


-- Between b and b² one gcd tests all possible small prime factors.
private lemma window {b n : ℕ} (hb : 1 ≤ b) (lo : b < n) (hi : n ≤ b*b) :
    n.gcd b.factorial = 1 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    rw [sq] at hsq
    have hle : n.minFac ≤ b := by
      by_contra! big
      exact (Nat.not_lt_of_ge (hsq.trans hi)) (Nat.mul_self_lt_mul_self big)
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos hle)
    rw [h] at hd
    exact hp.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def test (n : ℕ) : Bool :=
  if n ≤ 51 then decide n.Prime else decide (n.gcd (Nat.factorial 51) = 1)

private lemma test_iff {n : ℕ} (h : n ≤ 2601) : test n = true ↔ n.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  · rw [decide_eq_true_eq]
    exact window (b := 51) (by decide) (by omega) h

private def small : Finset ℕ :=
  (range 2520).filter fun p => p % 6 = 5 ∧ test p = true

private def residues : Finset ℕ :=
  (range 210).filter fun i => i%6 = 5 ∧ i%5 ≠ 0 ∧ i%7 ≠ 0

private lemma capacity : residues.card = 24 := by decide +kernel

private lemma small_bound :
    3*(∏ p ∈ small, p) < 7*(∏ p ∈ small, (p-1)) := by decide +kernel

private lemma rank {p : ℕ} {s : Finset ℕ}
    (hp : 2520 ≤ p)
    (hs : ∀ q ∈ s, 2520 ≤ q ∧ q.Prime ∧ q%6 = 5 ∧ q < p) :
    2328 + 8*s.card ≤ p := by
  let rect := Icc 12 (p/210) ×ˢ residues
  have subset : s ⊆ rect.image (fun z => 210*z.1+z.2) := by
    intro q hq
    obtain ⟨lo,pr,rem,hlt⟩ := hs q hq
    have a : q%5 ≠ 0 := by
      intro h
      have := (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have b : q%7 ≠ 0 := by
      intro h
      have := (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    refine mem_image.mpr ⟨(q/210,q%210), mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩, Nat.div_add_mod q 210⟩
    dsimp
    rw [Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 210),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 210), Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 210)]
    exact ⟨rem,a,b⟩
  have h := (card_le_card subset).trans card_image_le
  dsimp only [rect] at h
  rw [card_product, capacity, Nat.card_Icc] at h
  omega

private def ratio (s : Finset ℕ) : ℚ := ∏ p ∈ s, ((p : ℚ) / (↑(p-1 : ℕ) : ℚ))

private lemma factor {p j : ℕ} (h : 2328 + 8*j ≤ p) :
    ((p : ℚ) / (↑(p-1 : ℕ) : ℚ)) ^ 8 ≤ (2328 + 8*(j:ℚ))/(2320 + 8*j) := by
  have hp : (2328 : ℚ) + 8*j ≤ p := by exact_mod_cast h
  have big : (9:ℚ) ≤ p := by linarith
  have pos : (0:ℚ) < p := by linarith
  have above : (0:ℚ) < p-1 := by linarith
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hB := one_add_mul_le_pow (a := -1/(p:ℚ))
    (by rw [le_div_iff₀ pos]; linarith) 8
  norm_num at hB
  rw [show (1:ℚ) + -1/p = (p-1)/p by field_simp; ring] at hB
  rw [show ((p:ℚ)/(p-1)) = (((p:ℚ)-1)/p)⁻¹ by rw [inv_div], inv_pow]
  apply le_trans (b := (p:ℚ)/(p-8))
  · rw [inv_le_iff_one_le_mul₀' (by positivity)]
    have : (0:ℚ) < p-8 := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right hB (by positivity))
    apply le_of_eq
    field_simp
    ring
  · rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith

private lemma large (s : Finset ℕ)
    (hs : ∀ q ∈ s, 2520 ≤ q ∧ q.Prime ∧ q%6 = 5) :
    (ratio s)^8 ≤ (2320 + 8*(s.card : ℚ))/2320 := by
  induction s using Finset.induction_on_max with
  | empty => norm_num [ratio]
  | insert p s h ih =>
    have hp := hs p (mem_insert_self p s)
    have old := fun q hq => hs q (mem_insert_of_mem hq)
    have hb := rank (s := s) hp.1 fun q hq =>
      ⟨(old q hq).1, (old q hq).2.1, (old q hq).2.2, h q hq⟩
    have hn : p ∉ s := fun u => lt_irrefl p (h p u)
    have e : ratio (insert p s) = (p:ℚ) / (↑(p-1 : ℕ) : ℚ) * ratio s := by
      rw [ratio, prod_insert hn, ratio]
    rw [e, mul_pow, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    refine (mul_le_mul (factor hb) (ih old) (by positivity) (by positivity)).trans ?_
    apply le_of_eq
    have pos : (0:ℚ) < 2320 + 8*s.card := by positivity
    field_simp
    ring

private lemma tiny (s : Finset ℕ) (hs : s ⊆ small) : ratio s < 7/3 := by
  have big : ∀ p ∈ small, 2 ≤ p := by
    intro p hp
    have := (mem_filter.mp hp).2.1
    omega
  have le : ratio s ≤ ratio small := by
    refine prod_le_prod_of_subset_of_one_le hs (fun i _ => by positivity) ?_
    intro p hp _
    have h : (1:ℚ) < p := by exact_mod_cast (big p hp)
    rw [Nat.cast_sub (by have := big p hp; omega : 1 ≤ p), Nat.cast_one,
      le_div_iff₀ (by linarith)]
    linarith
  apply le.trans_lt
  have pos : (0:ℚ) < ∏ p ∈ small, (↑(p-1:ℕ) : ℚ) := by
    apply prod_pos
    intro p hp
    exact_mod_cast (show 0 < p-1 by have := big p hp; omega)
  rw [ratio, prod_div_distrib, div_lt_div_iff₀ pos (by norm_num), mul_comm _ 3]
  have auxiliary {s : Finset ℕ}
      (e : 3*(∏ p ∈ s, p) < 7*(∏ p ∈ s, (p-1))) :
      3*(∏ p ∈ s, (p : ℚ)) < 7*(∏ p ∈ s, (↑(p-1:ℕ) : ℚ)) := by
    rw [← Nat.cast_prod, ← Nat.cast_prod]
    exact_mod_cast e
  exact auxiliary small_bound

private lemma nonneg (s : Finset ℕ) : 0 ≤ ratio s := by
  unfold ratio
  exact prod_nonneg (fun _ _ => by positivity)

private lemma below (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p%6 = 5)
    (hc : (s.filter fun p => 2520 ≤ p).card ≤ 21340) :
    ratio s < 4 := by
  let l := s.filter fun p => p < 2520
  let t := s.filter fun p => 2520 ≤ p
  have low : l ⊆ small := by
    intro p hp
    obtain ⟨inS,lt⟩ := mem_filter.mp hp
    have hh := hs p inS
    exact mem_filter.mpr ⟨mem_range.mpr lt, hh.2, (test_iff (by omega)).mpr hh.1⟩
  have high : ∀ p ∈ t, 2520 ≤ p ∧ Nat.Prime p ∧ p%6 = 5 := by
    intro p hp
    obtain ⟨inS,le⟩ := mem_filter.mp hp
    exact ⟨le, hs p inS⟩
  have split : ratio l * ratio t = ratio s := by
    simp only [ratio,l,t]
    simpa only [not_lt] using prod_filter_mul_prod_filter_not s
      (fun p => p < 2520) (fun p => (p : ℚ) / (↑(p-1 : ℕ) : ℚ))
  have size : (t.card : ℚ) ≤ 21340 := by exact_mod_cast hc
  have last : (ratio t)^8 ≤ ((2320:ℚ) + 8*21340)/2320 :=
    (large t high).trans (by linarith)
  rw [← split]
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num) h 8
  rw [mul_pow] at hh
  have hleft := pow_le_pow_left₀ (nonneg l) (tiny l low).le 8
  have bad := hh.trans (mul_le_mul hleft last (by positivity) (by positivity))
  norm_num at bad

private lemma residues_of_dvd {n : ℕ} (ho : Odd n) (hr : n%3 = 2)
    (hd : n.totient ∣ n-1) : ∀ p ∈ n.primeFactors, Nat.Prime p ∧ p%6 = 5 := by
  intro p hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  have h : p-1 ∣ n-1 := by
    rw [← Nat.totient_prime pr]
    exact (Nat.totient_dvd_of_dvd dv).trans hd
  have a : ¬ 3 ∣ p := fun u => by
    have := u.trans dv
    omega
  have b : ¬ 3 ∣ p-1 := fun u => by
    have := u.trans h
    omega
  have c : ¬ 2 ∣ p := fun u => ho.not_two_dvd_nat (u.trans dv)
  have f : p%3 = 2 := by omega
  have g : p%2 = 1 := by omega
  refine ⟨pr, ?_⟩
  have h₁ : p%6%2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]
  have h₂ : p%6%3 = 2 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
  have lim : p%6 < 6 := Nat.mod_lt _ (by decide)
  generalize p%6 = u at h₁ h₂ lim ⊢
  interval_cases u <;> first | rfl | contradiction

theorem obstruction {n : ℕ} (hn : 1 < n) (ho : Odd n) (hr : n%3 = 2)
    (np : ¬ n.Prime) (sq : Squarefree n) (bad : (n-1)%n.totient = 0) :
    21340 < (n.primeFactors.filter fun p => 2520 ≤ p).card := by
  have hd := Nat.dvd_of_mod_eq_zero bad
  have hs := residues_of_dvd ho hr hd
  have mul := Nat.totient_mul_prod_primeFactors n
  have fac := Nat.prod_primeFactors_of_squarefree sq
  rw [fac, Nat.mul_comm n.totient] at mul
  have den := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) mul
  have md : n.totient % 3 = 1 := by
    rw [den]
    apply prod_induction (fun p : ℕ => p-1) (fun z => z%3 = 1)
    · intro a b ha hb
      rw [Nat.mul_mod,ha,hb]
    · rfl
    · intro p hp
      have := (hs p hp).2
      omega
  obtain ⟨k,hk⟩ := hd
  have mk := congrArg (fun z : ℕ => z%3) hk
  change (n-1)%3 = (n.totient*k)%3 at mk
  rw [Nat.mul_mod, md, one_mul, Nat.mod_mod] at mk
  have notOne : k ≠ 1 := by
    rintro rfl
    rw [Nat.mul_one] at hk
    exact np ((Nat.totient_eq_iff_prime (by omega)).mp hk.symm)
  have big : 4 ≤ k := by omega
  have size : 4*n.totient < n := by
    have := Nat.mul_le_mul_left n.totient big
    rw [Nat.mul_comm n.totient 4] at this
    omega
  by_contra! smallCard
  have lt := below _ hs smallCard
  have pos : (0:ℚ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < n by omega)
  rw [ratio, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, fac, ← den,
      div_lt_iff₀ pos] at lt
  exact (by exact_mod_cast size : (4:ℚ)*n.totient < n).not_ge lt.le

-- As in the parent R2 reduction, divisibility forces squarefreeness.
theorem many {n : ℕ} (hr : n%3 = 2) (np : ¬ n.Prime) (bad : (n-1)%n.totient = 0) :
    21340 < (n.primeFactors.filter fun p => 2520 ≤ p).card := by
  have hn : 2 < n := by
    by_contra! h
    have : n = 2 := by omega
    exact np (this ▸ Nat.prime_two)
  have hd := Nat.dvd_of_mod_eq_zero bad
  have ht : 2 ∣ n-1 := (even_iff_two_dvd.mp (Nat.totient_even hn)).trans hd
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have sq : Squarefree n := by
    by_contra h
    obtain ⟨p, hp, d⟩ := by simpa [Nat.squarefree_iff_prime_squarefree] using h
    have e : p ∣ (p*p).totient := by
      rw [Nat.totient_mul_of_prime_of_dvd hp dvd_rfl]
      exact dvd_mul_right _ _
    have hsub := Nat.dvd_sub ((dvd_mul_right p p).trans d)
      ((e.trans (Nat.totient_dvd_of_dvd d)).trans hd)
    rw [show n - (n-1) = 1 by omega] at hsub
    exact hp.not_dvd_one hsub
  exact obstruction (by omega) ho hr np sq bad

private lemma product_lower {n b k : ℕ} (hn : 0 < n) (hb : 0 < b)
    (h : k ≤ (n.primeFactors.filter fun p => b ≤ p).card) : b^k ≤ n := by
  let t := n.primeFactors.filter fun p => b ≤ p
  have hd : (∏ p ∈ t, p) ∣ n :=
    (prod_dvd_prod_of_subset t n.primeFactors id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  calc
    b^k ≤ b^t.card := Nat.pow_le_pow_right hb h
    _ = ∏ _ ∈ t, b := (prod_const b).symm
    _ ≤ ∏ p ∈ t, p := prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (mem_filter.mp hp).2
    _ ≤ n := Nat.le_of_dvd hn hd

theorem magnitude {n : ℕ} (hr : n%3 = 2) (np : ¬ n.Prime) (bad : (n-1)%n.totient = 0) :
    2520^21341 ≤ n :=
  product_lower (by omega) (by decide) (many hr np bad)

end ThinFactors

theorem OMA.solution : OMA.R_oeis_a215486_R2_H3_R1_H2_R1.H1 := by
  intro n _ hi _ np _ hr bad
  have card := ThinFactors.many hr np bad
  have sub : (n.primeFactors.filter fun p => 2520 ≤ p) ⊆ Finset.range 1401 := by
    intro p hp
    have := Nat.le_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact Finset.mem_range.mpr (by omega)
  have lt := Finset.card_le_card sub
  rw [Finset.card_range] at lt
  omega
