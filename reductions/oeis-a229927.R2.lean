import OMAStatements.S_oeis_a229927

/-!
# A229927 via distinct prime divisors of sifted blocks

Source: https://oeis.org/A229927 (Pierre CAMI)
Credit: @winsid96

Write F(k) = (4^n−1)2^k−1 with n fixed and k ≥ n ≥ 1. The key
unconditional fact is that F(k) cannot be a proper power a^b.
Reduction modulo 3 forces b odd and a congruent to 2. Since a is
odd, the factor (a^b+1)/(a+1) is odd, hence 2^k divides a+1.
But a^3 ≤ F(k) < 2^(3k) forces a+1 = 2^k, impossible modulo 3.

For w = 2^j, keep those k in [n+2w,n+3w) with no prime divisor
of F(k) at most 2^w. A shared prime would divide 2^d−1 for a gap
d < w. So the surviving terms have disjoint sets of prime factors.
Each composite survivor contributes at least two distinct primes.

H1 asks for infinitely many survivors. H2 bounds the cumulative number
of distinct prime factors counted block by block, with slope strictly
below two and an additive constant. H2 permits finitely many survivors.
Both estimates are open. Together they give primes F(k) for arbitrarily
large exponents k.
-/

namespace OMA.R_oeis_a229927_R2

open Finset
open scoped Classical

section

/-- For an odd base and odd exponent the alternating quotient is odd. -/
lemma oddQuotient (a : ℕ) (ha : Odd a) (r : ℕ) :
    ∃ q : ℕ, Odd q ∧ a^(2*r+1)+1 = (a+1)*q := by
  obtain ⟨s, hs⟩ := ha
  induction r with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ r ih =>
    obtain ⟨q, hq, eq⟩ := ih
    refine ⟨2*s * a^(2*r+1) + q, ?_, ?_⟩
    · obtain ⟨v,hv⟩ := hq
      exact ⟨s * a^(2*r+1) + v, by rw [hv]; ring⟩
    · rw [show 2*(r+1)+1 = 2*r+1+2 by omega, pow_add, mul_add (a+1), ← eq]
      rw [hs]
      ring

lemma powerBase {a b k : ℕ} (hb : Odd b) (hk : 1 ≤ k)
    (h : 2^k ∣ a^b+1) : 2^k ∣ a+1 := by
  have ha : Odd a := by
    have d : 2 ∣ a^b+1 := dvd_trans (by simpa only [pow_one] using pow_dvd_pow 2 hk : 2 ∣ 2^k) h
    rw [Nat.odd_iff]
    by_contra ne
    have da : 2 ∣ a := by omega
    have ha' : 2 ∣ a^b := dvd_pow da hb.pos.ne'
    omega
  obtain ⟨r,rfl⟩ := hb
  obtain ⟨q,hq,e⟩ := oddQuotient a ha r
  rw [e] at h
  exact ((Nat.coprime_two_left.mpr hq).pow_left k).dvd_of_dvd_mul_right h

lemma modThree {n k a b : ℕ} (hb : 1 ≤ b)
    (eq : a^b + 1 = (4^n-1)*2^k) : Odd b ∧ a % 3 = 2 := by
  have h4 : 4^n ≡ 1 [MOD 3] := by
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow n
  have hd : 3 ∣ 4^n-1 := by
    change 4^n % 3 = 1 % 3 at h4
    omega
  have ht : 3 ∣ a^b+1 := by rw [eq]; exact dvd_mul_of_dvd_left hd _
  have hp : a^b % 3 = 2 := by omega
  constructor
  · rw [Nat.odd_iff]
    by_contra h
    obtain ⟨r, hr⟩ : ∃ r, b = 2*r := ⟨b/2,by omega⟩
    rw [hr,mul_comm,pow_mul,Nat.pow_mod] at hp
    have small : (a^r)%3 = 0 ∨ (a^r)%3 = 1 ∨ (a^r)%3 = 2 := by omega
    rcases small with h|h|h <;> rw [h] at hp <;> contradiction
  · rw [Nat.pow_mod] at hp
    by_contra h
    rcases (show a%3 = 0 ∨ a%3 = 1 by omega) with h0|h1
    · simp [h0,zero_pow (by omega : b ≠ 0)] at hp
    · simp [h1] at hp

end

section

/-- No term in the search is a proper power, including at k=n. -/
lemma noPower {n k a b : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) (hb : 2 ≤ b)
    (e : (4^n-1)*2^k-1 = a^b) : False := by
  have h4 : 4 ≤ 4^n := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 4) hn
  have hx : 0 < (4^n-1)*2^k := mul_pos (by omega) (by positivity)
  have eq : a^b + 1 = (4^n-1)*2^k := by omega
  obtain ⟨odd, three⟩ := modThree (by omega : 1 ≤ b) eq
  have div := powerBase odd (hn.trans hk)
    (by rw [eq]; exact dvd_mul_left _ _ : 2^k ∣ a^b+1)
  have h3 : 3 ≤ b := by rw [Nat.odd_iff] at odd; omega
  have ha : 1 < a := by omega
  have small : a^3 < (2^k)^3 := calc
    a^3 ≤ a^b := Nat.pow_le_pow_right (by omega) h3
    _ < (4^n-1)*2^k := by omega
    _ ≤ 4^k*2^k := Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans
      (Nat.pow_le_pow_right (by decide) hk))
    _ = (2^k)^3 := by rw [show 4 = 2^2 by decide, ← pow_mul, mul_comm 2 k, pow_mul]; ring
  have lt : a < 2^k := lt_of_not_ge fun h => small.not_ge (Nat.pow_le_pow_left h 3)
  have forced : a+1 = 2^k := le_antisymm (by omega) (Nat.le_of_dvd (by omega) div)
  have d : 3 ∣ 2^k := by rw [← forced];omega
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)

lemma twoFactors {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k)
    (composite : ¬ ((4^n-1)*2^k-1).Prime) :
    2 ≤ ((4^n-1)*2^k-1).primeFactors.card := by
  have h4 : 4 ≤ 4^n := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 4) hn
  have large : 2 ≤ (4^n-1)*2^k-1 := by
    have := Nat.mul_le_mul (show 3 ≤ 4^n-1 by omega) (show 1 ≤ 2^k by exact Nat.succ_le_of_lt (by positivity))
    omega
  apply Finset.one_lt_card_iff_nontrivial.mpr
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le large).mp
  intro hp
  obtain ⟨p,b,prime,pos,heq⟩ := (isPrimePow_nat_iff _).mp hp
  by_cases h : b = 1
  · rw [h,pow_one] at heq
    exact composite (heq ▸ prime)
  · exact noPower hn hk (by omega : 2 ≤ b) heq.symm

end

section

/-- A divisor shared by two terms divides the Mersenne number of
their exponent gap. This works for any positive multiplier. -/
lemma common {A i j p : ℕ} (ha : 1 ≤ A) (hij : i < j)
    (hi : p ∣ A*2^i-1) (hj : p ∣ A*2^j-1) :
    p ∣ 2^(j-i)-1 := by
  have pos (x : ℕ) : 1 ≤ A*2^x := Nat.succ_le_of_lt (by positivity)
  have h₁ := (Nat.modEq_iff_dvd' (pos i)).mpr hi
  have h₂ := (Nat.modEq_iff_dvd' (pos j)).mpr hj
  have h := h₁.mul_right (2^(j-i))
  rw [one_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hij.le] at h
  exact (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity : 0 < 2^(j-i)))).mp
    (h₂.trans h.symm)

lemma separate {A w i j p : ℕ} (ha : 1 ≤ A) (hij : i < j)
    (gap : j-i ≤ w) (large : 2^w < p) (hi : p ∣ A*2^i-1) (hj : p ∣ A*2^j-1) :
    False := by
  have gt : 1 < 2^(j-i) := one_lt_pow₀ (by decide) (by omega)
  have lo := Nat.le_of_dvd (show 0 < 2^(j-i)-1 by omega) (common ha hij hi hj)
  have up : 2^(j-i) ≤ 2^w := Nat.pow_le_pow_right (by decide) gap
  omega

/-- Count distinct prime divisors in a block after removing candidates
with a prime divisor at most 2^w. -/
lemma countBlock {n w : ℕ} (hn : 1 ≤ n) (composite :
    ∀ k : ℕ, n+2*w ≤ k → ¬ ((4^n-1)*2^k-1).Prime) :
    let P := fun k : ℕ => ((4^n-1)*2^k-1).primeFactors
    let S := (Ico (n+2*w) (n+3*w)).filter fun k => ∀ p ∈ P k, 2^w < p
    2 * S.card ≤ (S.biUnion P).card := by
  intro P S
  have h4 : 4 ≤ 4^n := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 4) hn
  have ha : 1 ≤ 4^n-1 := by omega
  have bounds {k : ℕ} (hk : k ∈ S) : n+2*w ≤ k ∧ k < n+3*w :=
    mem_Ico.mp (mem_filter.mp hk).1
  have disj : (S : Set ℕ).PairwiseDisjoint P := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    have left := bounds hi
    have right := bounds hj
    have large := (mem_filter.mp (show i ∈ S from hi)).2 p hpi
    have di := Nat.dvd_of_mem_primeFactors hpi
    have dj := Nat.dvd_of_mem_primeFactors hpj
    rcases lt_or_gt_of_ne ne with hij|hji
    · exact separate ha hij (by omega) large di dj
    · exact separate ha hji (by omega) large dj di
  rw [card_biUnion disj]
  calc
    2 * S.card = ∑ _k ∈ S, (2:ℕ) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun k hk => by
      have h := bounds hk
      exact twoFactors hn (by omega : n ≤ k) (composite k (by omega))

end

/-- Infinitely many exponents survive sieving through 2^w in blocks
of width w, even after skipping any fixed number of initial blocks. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
  let P := fun k : ℕ => ((4^n-1)*2^k-1).primeFactors
  let S := fun j : ℕ =>
    (Ico (n+2*2^j) (n+3*2^j)).filter fun k => ∀ p ∈ P k, 2^(2^j) < p
  ∀ m B : ℕ, ∃ J : ℕ, B < ∑ j ∈ Ico m J, (S j).card

/-- A bound on distinct prime divisors per survivor, counting the
union once per block. The coefficient after division by C is 2−1/C.
The additive error may depend on n and the initial block. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
  let P := fun k : ℕ => ((4^n-1)*2^k-1).primeFactors
  let S := fun j : ℕ =>
    (Ico (n+2*2^j) (n+3*2^j)).filter fun k => ∀ p ∈ P k, 2^(2^j) < p
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, ∃ B : ℕ, ∀ J : ℕ,
    C * (∑ j ∈ Ico m J, ((S j).biUnion P).card) + (∑ j ∈ Ico m J, (S j).card) ≤
      C * (2 * ∑ j ∈ Ico m J, (S j).card) + B

lemma arbitrarilyLarge (rough : H1) (mean : H2) (n m : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, m ≤ k ∧ ((4^n-1)*2^k-1).Prime := by
  let P := fun k : ℕ => ((4^n-1)*2^k-1).primeFactors
  let S := fun j : ℕ =>
    (Ico (n+2*2^j) (n+3*2^j)).filter fun k => ∀ p ∈ P k, 2^(2^j) < p
  obtain ⟨C,_,bound⟩ := mean n hn
  obtain ⟨B,est⟩ := bound m
  obtain ⟨J,many⟩ := rough n hn m B
  by_contra no
  have step : 2 * (∑ j ∈ Ico m J, (S j).card) ≤
      ∑ j ∈ Ico m J, ((S j).biUnion P).card := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    apply countBlock (w := 2^j) hn
    intro k hk prime
    have mj := (mem_Ico.mp hj).1
    have jp : j < 2^j := Nat.lt_two_pow_self
    exact no ⟨k,by omega,prime⟩
  exact many.not_ge (Nat.le_of_add_le_add_left (le_trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left C step) _) (est J)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229927.main := by
  intro rough mean n hn
  exact arbitrarilyLarge rough mean n n hn

end OMA.R_oeis_a229927_R2
