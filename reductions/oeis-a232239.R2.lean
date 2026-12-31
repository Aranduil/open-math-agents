import OMAStatements.S_oeis_a232239

-- Credit: @dchaplinsky
/-!
Medium prime divisors in blocks of odd binary length.

For a form n of size below Y, first remove all prime divisors d with
d^5 < Y^2. Among survivors count prime divisors up to sqrt(n). The count
is zero for primes and exactly one for composites, including squares.
The sum J of the four counts thus takes values in {0,1,2,3,4}.

H1 asks for nonempty sifted blocks. H2 bounds the total number of
single incidences from above. H3 bounds pair incidences from below.
The second moment gives a quantitative result: at least one fortieth
of each qualifying block survives all four primality tests.
-/

namespace OMA.R_oeis_a232239_R2

open Finset
open OMA.S_oeis_a232239 (T)

theorem one_small_factor {n Y p q : ℕ} (hn : 1 < n) (hu : n < Y)
    (hr : ∀ d : ℕ, d.Prime → d ∣ n → Y^2 ≤ d^5)
    (hp : p.Prime) (hq : q.Prime) (dp : p ∣ n) (dq : q ∣ n)
    (bp : p ≤ n.sqrt) (bq : q ≤ n.sqrt) : p = q := by
  by_contra h
  have pq := ((Nat.coprime_primes hp hq).mpr h).mul_dvd_of_dvd_of_dvd dp dq
  obtain ⟨c, e⟩ := pq
  have hc : c ≠ 1 := by
    intro he
    rw [he, mul_one] at e
    have a := Nat.le_sqrt.mp bp
    have b := Nat.le_sqrt.mp bq
    rw [e] at a b
    rw [mul_comm p q] at b
    exact h (le_antisymm (Nat.le_of_mul_le_mul_left a hp.pos)
      (Nat.le_of_mul_le_mul_left b hq.pos))
  have cp : 0 < c := by
    by_contra! hh
    simp [show c = 0 by omega] at e
    omega
  obtain ⟨d,hd,dvd⟩ := Nat.exists_prime_and_dvd hc
  have dc : c ∣ n := ⟨p*q, e.trans (mul_comm _ _)⟩
  have third := (hr d hd (dvd.trans dc)).trans
    (Nat.pow_le_pow_left (Nat.le_of_dvd cp dvd) 5)
  have impossible : Y^6 ≤ n^5 := by
    calc
      Y^6 = Y^2 * Y^2 * Y^2 := by ring
      _ ≤ p^5 * q^5 * c^5 := Nat.mul_le_mul (Nat.mul_le_mul (hr p hp dp) (hr q hq dq)) third
      _ = n^5 := by rw [e, mul_pow, mul_pow]
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left hu (by decide : 5 ≠ 0))) <|
    (Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 5 ≤ 6)).trans impossible

theorem medium_test (n Y : ℕ) (hn : 1 < n) (hu : n < Y)
    (hr : ∀ d : ℕ, d.Prime → d ∣ n → Y^2 ≤ d^5) :
    ((range (n.sqrt+1)).filter (fun d => d.Prime ∧ d ∣ n ∧ Y^2 ≤ d^5)).card =
      if n.Prime then 0 else 1 := by
  split_ifs with hp
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro d h
    obtain ⟨e,hd,dvd,_⟩ := mem_filter.mp h
    exact (Nat.prime_def_le_sqrt.mp hp).2 d hd.two_le
      (Nat.lt_succ_iff.mp (mem_range.mp e)) dvd
  have small : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≤ n.sqrt := by
    by_contra! h
    apply hp
    refine Nat.prime_def_le_sqrt.mpr ⟨hn,?_⟩
    intro d hd bd dvd
    have pe := Nat.minFac_prime (by omega : d ≠ 1)
    have de := Nat.minFac_dvd d
    exact (h d.minFac pe (de.trans dvd)).not_ge ((Nat.le_of_dvd (by omega) de).trans bd)
  obtain ⟨q,hq,dq,bq⟩ := small
  refine card_eq_one.mpr ⟨q,?_⟩
  ext d
  rw [mem_singleton,mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨bd,hd,dd,_⟩
    exact one_small_factor hn hu hr hd hq dd dq bd bq
  · rintro rfl
    exact ⟨bq,hq,dq,hr _ hq dq⟩

theorem second_moment (S : Finset ℕ) (J : ℕ → ℕ) (h : ∀ n ∈ S, J n ≤ 4) :
    4*S.card + 2*(∑ n ∈ S, (J n).choose 2) ≤
    4*(∑ n ∈ S, J n) + 4*(S.filter (fun n => J n = 0)).card := by
  have total : 4*S.card = ∑ _n ∈ S, (4:ℕ) := by simp [mul_comm]
  rw [total, card_filter, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have four := h n hn
  generalize J n = j at four ⊢
  interval_cases j <;> decide

theorem many_zeros (S : Finset ℕ) (J : ℕ → ℕ) (h : ∀ n ∈ S, J n ≤ 4)
    (h₁ : 5 * (∑ n ∈ S, J n) ≤ 6 * S.card)
    (h₂ : 9 * S.card ≤ 20 * (∑ n ∈ S, (J n).choose 2)) :
    S.card ≤ 40 * (S.filter (fun n => J n = 0)).card := by
  have := second_moment S J h
  omega

theorem in_band {k p : ℕ} (hk : k ≥ 3) (hl : 2^(k-1) ≤ p) (hu : p + 2 < 2^k) :
    1 < p ∧ p.size = k ∧ (p+2).size = k ∧
    p*2^k+(p+2) < (2^k)^2 ∧ (p+2)*2^k+p < (2^k)^2 := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k-1)
  have f := Nat.lt_size.mpr hl
  have r := Nat.lt_size.mpr (show 2^(k-1) ≤ p+2 by omega)
  have s := Nat.size_le.mpr (show p < 2^k by omega)
  have t := Nat.size_le.mpr hu
  have u := Nat.mul_le_mul_right (2^k) (show (p+2)+1 ≤ 2^k by omega)
  have v := Nat.mul_le_mul_right (2^k) (show p+1 ≤ 2^k by omega)
  rw [Nat.add_mul,one_mul] at u v
  rw [sq]
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem capped_test (n Y : ℕ) (hn : 1 < n) (hu : n < Y)
    (hr : ∀ d ∈ range (n+1), Nat.Prime d → d ∣ n → Y^2 ≤ d^5) :
    ((range (n.sqrt+1)).filter (fun d => d.Prime ∧ d ∣ n ∧ Y^2 ≤ d^5)).card =
      if n.Prime then 0 else 1 := by
  apply medium_test n Y hn hu
  intro d hd dd
  exact hr d (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) dd))) hd dd

theorem block_test (k : ℕ) (hk : k ≥ 3) :
    let X := 2^k
    let sift := fun n Y : ℕ => ∀ d ∈ range (n+1), Nat.Prime d → d ∣ n → Y^2 ≤ d^5
    let S := (Ico (2^(k-1)) X).filter (fun p =>
      p+2 < X ∧ sift p X ∧ sift (p+2) X ∧
        sift (p*X+(p+2)) (X^2) ∧ sift ((p+2)*X+p) (X^2))
    let E := fun n Y : ℕ =>
      ((range (n.sqrt+1)).filter (fun d => d.Prime ∧ d ∣ n ∧ Y^2 ≤ d^5)).card
    let J := fun p : ℕ =>
      E p X + E (p+2) X + E (p*X+(p+2)) (X^2) + E ((p+2)*X+p) (X^2)
    ∀ p ∈ S, J p ≤ 4 ∧ (J p = 0 → T p) := by
  intro X sift S E J p h
  obtain ⟨hl,hu⟩ := mem_filter.mp h
  obtain ⟨lo,pX⟩ := mem_Ico.mp hl
  obtain ⟨hi,hp,hq,hf,hb⟩ := hu
  obtain ⟨hn,sp,sq,bf,bb⟩ := in_band hk lo hi
  have a : E p X = if p.Prime then 0 else 1 :=
    capped_test p X hn pX hp
  have b : E (p+2) X = if (p+2).Prime then 0 else 1 :=
    capped_test (p+2) X (by omega) hi hq
  have c : E (p*X+(p+2)) (X^2) = if (p*X+(p+2)).Prime then 0 else 1 :=
    capped_test _ _ (by omega) bf hf
  have d : E ((p+2)*X+p) (X^2) = if ((p+2)*X+p).Prime then 0 else 1 :=
    capped_test _ _ (by omega) bb hb
  dsimp only [J]
  rw [a,b,c,d]
  constructor
  · split_ifs <;> decide
  · intro hz
    unfold T
    rw [sq,sp]
    change p.Prime ∧ (p+2).Prime ∧ (p*X+(p+2)).Prime ∧ ((p+2)*X+p).Prime
    simp only [Nat.add_eq_zero_iff, ite_eq_left_iff, one_ne_zero, imp_false, not_not] at hz
    exact ⟨hz.1.1.1,hz.1.1.2,hz.1.2,hz.2⟩

/-- Infinitely many odd binary lengths have a nonempty sifted block. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N < k ∧ Odd k ∧
    let X := 2^k
    let sift := fun n Y : ℕ => ∀ d ∈ range (n+1), Nat.Prime d → d ∣ n → Y^2 ≤ d^5
    let S := (Ico (2^(k-1)) X).filter (fun p =>
      p+2 < X ∧ sift p X ∧ sift (p+2) X ∧
        sift (p*X+(p+2)) (X^2) ∧ sift ((p+2)*X+p) (X^2))
    0 < S.card

/-- Eventual upper bound 6/5 on the mean number of medium prime divisors. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, Odd k →
    let X := 2^k
    let sift := fun n Y : ℕ => ∀ d ∈ range (n+1), Nat.Prime d → d ∣ n → Y^2 ≤ d^5
    let S := (Ico (2^(k-1)) X).filter (fun p =>
      p+2 < X ∧ sift p X ∧ sift (p+2) X ∧
        sift (p*X+(p+2)) (X^2) ∧ sift ((p+2)*X+p) (X^2))
    let E := fun n Y : ℕ =>
      ((range (n.sqrt+1)).filter (fun d => d.Prime ∧ d ∣ n ∧ Y^2 ≤ d^5)).card
    let J := fun p : ℕ =>
      E p X + E (p+2) X + E (p*X+(p+2)) (X^2) + E ((p+2)*X+p) (X^2)
    5 * (∑ p ∈ S, J p) ≤ 6 * S.card

/-- Eventual lower bound 9/20 on the mean number of unordered pairs of incidences. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, Odd k →
    let X := 2^k
    let sift := fun n Y : ℕ => ∀ d ∈ range (n+1), Nat.Prime d → d ∣ n → Y^2 ≤ d^5
    let S := (Ico (2^(k-1)) X).filter (fun p =>
      p+2 < X ∧ sift p X ∧ sift (p+2) X ∧
        sift (p*X+(p+2)) (X^2) ∧ sift ((p+2)*X+p) (X^2))
    let E := fun n Y : ℕ =>
      ((range (n.sqrt+1)).filter (fun d => d.Prime ∧ d ∣ n ∧ Y^2 ≤ d^5)).card
    let J := fun p : ℕ =>
      E p X + E (p+2) X + E (p*X+(p+2)) (X^2) + E ((p+2)*X+p) (X^2)
    9 * S.card ≤ 20 * (∑ p ∈ S, (J p).choose 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a232239.main := by
  rintro h₁ ⟨A,h₂⟩ ⟨B,h₃⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k,hk,hodd,hS⟩ := h₁ (N.size + A + B + 3)
  let X := 2^k
  let sift := fun n Y : ℕ => ∀ d ∈ range (n+1), Nat.Prime d → d ∣ n → Y^2 ≤ d^5
  let S := (Ico (2^(k-1)) X).filter (fun p =>
    p+2 < X ∧ sift p X ∧ sift (p+2) X ∧
      sift (p*X+(p+2)) (X^2) ∧ sift ((p+2)*X+p) (X^2))
  let E := fun n Y : ℕ =>
    ((range (n.sqrt+1)).filter (fun d => d.Prime ∧ d ∣ n ∧ Y^2 ≤ d^5)).card
  let J := fun p : ℕ =>
    E p X + E (p+2) X + E (p*X+(p+2)) (X^2) + E ((p+2)*X+p) (X^2)
  have test : ∀ p ∈ S, J p ≤ 4 ∧ (J p = 0 → T p) := block_test k (by omega)
  have size := many_zeros S J (fun p hp => (test p hp).1)
    (h₂ k (by omega) hodd) (h₃ k (by omega) hodd)
  have nonempty : 0 < S.card := hS
  have pos : 0 < (S.filter (fun p => J p = 0)).card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp pos
  obtain ⟨hp,hj⟩ := mem_filter.mp hp
  refine ⟨p,(test p hp).2 hj,?_⟩
  have hl := (mem_Ico.mp (mem_filter.mp hp).1).1
  have big := Nat.lt_size.mpr hl
  by_contra! h
  have := Nat.size_le_size h
  omega

end OMA.R_oeis_a232239_R2

