import OMAStatements.S_oeis_a236443

/-!
Eight simultaneous primes from a small distinct-factor count.

Credit: the 210 progression also appears in PR #335886. Here only
sufficiency is used. For each pair of forms the determinant divides
210^5, and no form meets a prime divisor of 210. Thus at most eight
distinct primes in their product forces each form to be a prime power.
We count all possible proper powers by base and exponent, charging
each to a single index by injectivity. H2 is proved below.

H1 remains open. It asks for a quantitative lower bound on the
small-support values in arbitrarily large dyadic intervals, with no
primality or squarefreeness condition on any individual value.
-/

namespace OMA.R_oeis_a236443_R2
open Finset

def H1 : Prop :=
  ∀ B : ℕ, ∃ t : ℕ, B < t ∧
    let a := fun i : Fin 8 => 210 * 2^(i.val/2)
    let b := fun i : Fin 8 => a i - 1 + 2*(i.val%2)
    480*t*(Nat.log 2 ((60*t)^2)+1) <
      ((Ico (t^2) (2*t^2)).filter fun k =>
        (∏ i : Fin 8, (a i*k+b i)).primeFactors.card ≤ 8).card

def H2 : Prop :=
  ∀ (f : Fin 8 → ℕ → ℕ) (A : Finset ℕ) (R : ℕ),
    (∀ i, Function.Injective (f i)) →
    (∀ k ∈ A, ∃ (i : Fin 8) (p e : ℕ), 2 ≤ p ∧ 2 ≤ e ∧
      f i k = p^e ∧ p^e ≤ R^2) →
    A.card ≤ 8*R*(Nat.log 2 (R^2)+1)

theorem H2_holds : H2 := by
  intro f A R inj bad
  classical
  choose! i p e hp he eq le using bad
  let boxes := (univ (α:=Fin 8) ×ˢ Icc 1 R) ×ˢ range (Nat.log 2 (R^2)+1)
  have h : A.card ≤ boxes.card := by
    apply card_le_card_of_injOn (fun k => ((i k,p k),e k))
    · intro k hk
      have b := (Nat.pow_le_pow_right (by have := hp k hk; omega : 0 < p k) (he k hk)).trans (le k hk)
      have l := Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.pow_le_pow_left (hp k hk) (e k)).trans (le k hk))
      change ((i k,p k),e k) ∈ boxes
      simp only [boxes, mem_product, mem_univ, mem_Icc, mem_range, true_and]
      exact ⟨⟨by have := hp k hk; omega, by nlinarith⟩,by omega⟩
    · intro k hk m hm h
      simp only [Prod.mk.injEq] at h
      apply inj (i k)
      rw [eq k hk, h.1.1, h.1.2, h.2, eq m hm]
  simpa [boxes, Nat.card_Icc] using h

private theorem separate (a b : Fin 8 → ℕ)
    (det : ∀ i j, i ≠ j →
      ((a i : ℤ)*b j - (a j : ℤ)*b i) ∣ (210:ℤ)^5)
    (base : ∀ i, 210 ∣ a i ∧ Nat.Coprime 210 (b i))
    (k : ℕ) {i j : Fin 8} {p : ℕ} (hp : p.Prime)
    (hi : p ∣ a i*k + b i) (hj : p ∣ a j*k + b j) : i = j := by
  by_contra ne
  have c : (p : ℤ) ∣ (210:ℤ)^5 := by
    apply dvd_trans _ (det i j ne)
    have x : (p : ℤ) ∣ (a i : ℤ)*k + b i := by exact_mod_cast hi
    have y : (p : ℤ) ∣ (a j : ℤ)*k + b j := by exact_mod_cast hj
    convert dvd_sub (dvd_mul_of_dvd_right y (a i : ℤ))
      (dvd_mul_of_dvd_right x (a j : ℤ)) using 1
    ring
  have d := hp.dvd_of_dvd_pow (show p ∣ 210^5 by exact_mod_cast c)
  have e := (Nat.dvd_add_right (dvd_mul_of_dvd_left (d.trans (base i).1) k)).mp hi
  exact hp.not_dvd_one ((base i).2 ▸ Nat.dvd_gcd d e : p ∣ 1)

private theorem power (f : Fin 8 → ℕ) (pos : ∀ i, 1 < f i)
    (sep : ∀ {i j : Fin 8} {p : ℕ}, p.Prime → p ∣ f i → p ∣ f j → i = j)
    (few : (∏ i, f i).primeFactors.card ≤ 8) (i : Fin 8) :
    ∃ p e : ℕ, p.Prime ∧ f i = p^e := by
  let g := fun i => (f i).minFac
  have prime (j) : (g j).Prime := Nat.minFac_prime (pos j).ne'
  have dvd (j) : g j ∣ f j := Nat.minFac_dvd _
  have inj : Function.Injective g := by
    intro j k h
    exact sep (prime j) (dvd j) (h.symm ▸ dvd k)
  have nz : (∏ j, f j) ≠ 0 := ne_of_gt (prod_pos (fun j _ => lt_trans Nat.zero_lt_one (pos j)))
  have cover : univ.image g = (∏ j, f j).primeFactors := by
    apply eq_of_subset_of_card_le
    · intro p h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact Nat.mem_primeFactors.mpr ⟨prime j,(dvd j).trans (dvd_prod_of_mem f (mem_univ j)),nz⟩
    · simpa [card_image_of_injective _ inj] using few
  have single : (f i).primeFactors = {g i} := by
    ext q
    rw [mem_singleton]
    constructor
    · intro h
      have d := Nat.primeFactors_mono (dvd_prod_of_mem f (mem_univ i)) nz h
      rw [← cover] at d
      obtain ⟨j,_,rfl⟩ := mem_image.mp d
      exact congrArg g (sep (prime j) (dvd j) (Nat.mem_primeFactors.mp h).2.1)
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨prime i,dvd i,by have := pos i; omega⟩
  refine ⟨g i,(f i).factorization (g i),prime i,?_⟩
  have e := Nat.prod_factorization_pow_eq_self (n := f i) (by have := pos i; omega)
  simpa only [Finsupp.prod,Nat.support_factorization,single,prod_singleton] using e.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236443.main := by
  intro many upper
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t,gt,large⟩ := many B
  let a := fun i : Fin 8 => 210 * 2^(i.val/2)
  let b := fun i : Fin 8 => a i - 1 + 2*(i.val%2)
  let f := fun i k => a i*k+b i
  let A := (Ico (t^2) (2*t^2)).filter fun k =>
    (∏ i : Fin 8, f i k).primeFactors.card ≤ 8
  change 480*t*(Nat.log 2 ((60*t)^2)+1) < A.card at large
  have bounds : ∀ i, 0 < a i ∧ a i ≤ 1680 ∧ 1 < b i ∧ b i ≤ 1681 := by
    unfold b a
    decide +kernel
  have inj (i) : Function.Injective (f i) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left (bounds i).1 (Nat.add_right_cancel h)
  have witness : ∃ k ∈ A, ∀ i, (f i k).Prime := by
    by_contra! no
    apply large.not_ge
    rw [show 480*t=8*(60*t) by ring]
    apply upper f A (60*t) inj
    intro k hk
    obtain ⟨i,fail⟩ := no k hk
    obtain ⟨rangeK,few⟩ := mem_filter.mp hk
    have pos (j) : 1 < f j k := by unfold f; have := bounds j; omega
    have det : ∀ i j, i ≠ j → ((a i : ℤ)*b j - (a j : ℤ)*b i) ∣ (210:ℤ)^5 := by
      unfold b a
      decide +kernel
    have base : ∀ i, 210 ∣ a i ∧ Nat.Coprime 210 (b i) := by
      unfold b a
      decide +kernel
    obtain ⟨p,e,pr,eq⟩ := power (fun j => f j k) pos (separate a b det base k) few i
    have two : 2 ≤ e := by
      by_contra! lt
      interval_cases e
      · have := pos i
        simp at eq
        omega
      · simp only [pow_one] at eq
        exact fail (eq.symm ▸ pr)
    refine ⟨i,p,e,pr.two_le,two,eq,?_⟩
    rw [← eq]
    change a i*k+b i ≤ _
    have h := (mem_Ico.mp rangeK).2
    have h1 := Nat.mul_le_mul (bounds i).2.1 (show k+1 ≤ 2*t^2 by omega)
    have h2 := (bounds i).2.2.2
    have ht : 1 ≤ t^2 := by nlinarith
    nlinarith [(bounds i).1, Nat.mul_le_mul_right k (bounds i).2.1]
  obtain ⟨k,hk,h⟩ := witness
  refine ⟨210*k+209,?_,?_⟩
  · simp only [Set.mem_setOf_eq]
    have p0 := h 0
    have p1 := h 1
    have p2 := h 2
    have p3 := h 3
    have p4 := h 4
    have p5 := h 5
    have p6 := h 6
    have p7 := h 7
    norm_num [f,b,a] at p0 p1 p2 p3 p4 p5 p6 p7
    refine ⟨p0,?_,?_,?_,?_,?_,?_,?_⟩
    · exact p1
    · convert p2 using 1; ring
    · convert p3 using 1; ring
    · convert p4 using 1; ring
    · convert p5 using 1; ring
    · convert p6 using 1; ring
    · convert p7 using 1; ring
  · have h0 := (mem_Ico.mp (mem_filter.mp hk).1).1
    nlinarith

end OMA.R_oeis_a236443_R2
