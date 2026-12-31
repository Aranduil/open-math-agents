import OMAReductions.R_oeis_a054906_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A054906
namespace OMA.GapMinima
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def s (x : ℕ) := ∏ p ∈ x.primeFactors,
  ∑ i ∈ Finset.range (x.primeFactorsList.count p + 1), p ^ i

def t (x : ℕ) := ∏ p ∈ x.primeFactors, p ^ (x.primeFactorsList.count p - 1) * (p - 1)

theorem s_eq {x : ℕ} (h : 0 < x) : s x = σ 1 x := by
  rw [sigma_one_apply, Nat.sum_divisors h.ne']
  simp only [s, Nat.primeFactorsList_count_eq]

theorem t_eq {x : ℕ} (h : 0 < x) : t x = x.totient := by
  rw [Nat.totient_eq_prod_factorization h.ne']
  simp only [t, Finsupp.prod, Nat.support_factorization, Nat.primeFactorsList_count_eq]

-- One byte per candidate prime. Minimality is checked for both functions.
private def choices : ℕ := 0xd1303050305070d030507110b030305070b0b0d1111131717251d1d0303050703050703050305070d0b0d13030507170b0d030507350b030507130305070305070305071d0b03050713030507110b0d17111303050305070305071303050703050305070d0b0d13030507170b0d1d11030305030507030305070b0b0d030507170b030507130b0d2503050305070d030507110b030305070b0b0305070303050305070d03050703050303050305070305070305071f0305030305070b0b030507130b0d1f030507170b0d03050305070d030507110b0d1711030305070b0b0d030507170b0d1d11133b170305070303050703050305070d030507110b030507130b0d251113030507250b0d2b11133d172b43030503050703050713030507110b0d03050703050305070d0b0d13030507030507030507470b0d0305070305030507030305030507030507130b0d25030507030503050703030507030507110b0d1711131d17030305070b0b0d0305030507030507030507250305030305070b0b0d11110305071f0305030305070b0b0d11110305071f03050703050305070d0b0d1311131f171d030507250b0d2b11130305073d030507110b030305030507030305070b0b0d1111030305070b0b0d030507170b030305030305070b0b0d0305070305071d0b030507130b0d1f030507170b030305070b0b03050703050725030503030503050703050713030507030507170b0d1d11132917030305070b0b0d1111030305070b0b0d111113030507030507030507290b0d030507350b030305030305030507030507130b0d1f030507170b0d1d1103050743030507110b0d0305071d0b030507130b0d030305030507030507130b0d3d11130305070305070305070305074f030507110b030305070b0b0d030507170b0303050305070d0b0d13111325171d030305030507030507130b0d4311131f0305071d0b0305070303050703050303050703050305070d0b0d1303050305070d03050305070d0305070305030507030507130b0d0305071f030507110b0d0305071d0b0d0305070305030305030305070b0b030507130b0d0305070303050305070d03050703050303050305070d0b0d13030507170b030507130b0d2b1113030507250305070305070305071d0b0d35111329171f2f1d1f3529030507030305070b0b0d0305030305030507030305070305030305070b0b0d1111130305071d0b030507130b0d0305070303050703050703050305070d0b0d0305071f0305070305070305071d0b03050713030507110b030305070b0b0d11111317170305070305070305072b03050703050703050303050305070d0b0d131113030507030305070b0b030305070b0b030507030305070b0b0303050703050305070d0b0d0305070305071f03050703050703050305070d0b0d1303050703050703050305070d030507110b0305071303050305070d0b0d1311132b03050303050305070d0b0d1303050303050305070d0b0d13030507170b030305030305070b0b030305070b0b0d030507170b030507130b0d2503050305070d03050305070305071303050305070305070305072b030507110b03050713030507110b0305071303050703050305070d0b0d030305070305070305030305070b0b030507130b0d03030503050703050703030507030507030507170b03050703030507030507030507170b0305070305071f0b0d1f1113030305070b0b0d03050703050305070d03050305070d030507110b0d03050303050305070d0305070305030507030305070b0b030305070b0b0305071303050305070d03050703050305070305070305071f0305070305030305070b0b0305070305071f0b0d1f03050303050305070d0b0d13030507170b030305030507030305070305070305070305071d0b0303050703050303050305070d0b0d0305071f0b0d030305030305070b0b030305070305070305030507030507030305070b0b0303050703050305070d0b0d1303050303050303050305070d03050703050305070303050305070303050703050703050303050305070303050703050303050303050303
def first (n : ℕ) := (choices >>> (8*(n-1))) &&& 255

def earlier (n p : ℕ) : Bool :=
  (List.range (p-1)).all fun i =>
    let x := i+1
    decide (s (x+2*n) ≠ s x + 2*n ∧ t (x+2*n) ≠ t x + 2*n)

local instance (priority := 1100) (n : ℕ) : Decidable n.Prime := Nat.decidablePrime' n

def checked (n : ℕ) := decide ((first n).Prime ∧ (first n + 2*n).Prime ∧ earlier n (first n) = true)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem allRows : (List.range 1512).all (fun i => checked (i+1)) = true := by
  decide +kernel

theorem sum_eq {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

theorem tot_eq {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (e : q = p + 2*n) :
    q.totient = p.totient + 2*n := by
  rw [Nat.totient_prime hq, Nat.totient_prime hp]
  have := hp.two_le
  omega

theorem phi_loss {y m q : ℕ} (hm : 1 < m) (e : y = m*q) :
    y.totient + q ≤ y := by
  let F := (Finset.range y).filter (fun j => ¬ y.Coprime j)
  have h : q ≤ F.card := by
    rw [← Finset.card_range q]
    refine Finset.card_le_card_of_injOn (fun i => m*i) ?_ ?_
    · intro i hi
      have hlt := Finset.mem_range.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · rw [e]
        exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
      · intro hc
        have hd : m ∣ y := e.symm ▸ dvd_mul_right m q
        have h1 := Nat.Coprime.of_dvd_left hd hc
        have h2 := Nat.Coprime.of_dvd_right (dvd_mul_right m i) h1
        have ht := h2.gcd_eq_one
        rw [Nat.gcd_self] at ht
        omega
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h
  have hc : y.totient + F.card = y := by
    rw [Nat.totient_eq_card_coprime]
    unfold F
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  omega

/-- A composite y has both the divisor excess and the totient loss
at least y divided by its least prime factor, hence at least √y. -/
theorem deficit {y B : ℕ} (hy : 1 < y) (hb : B^2 < y) (hc : ¬ y.Prime) :
    y + B < σ 1 y ∧ y.totient + B < y := by
  have hp := Nat.minFac_prime hy.ne'
  have h2 := hp.two_le
  obtain ⟨q, e⟩ := Nat.minFac_dvd y
  have hq : y.minFac ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← e, ← pow_two]
    exact Nat.minFac_sq_le_self (by omega) hc
  have hl : B < q := by
    by_contra! h
    have h' := Nat.mul_le_mul (hq.trans h) h
    nlinarith
  have hlt : q < y := by nlinarith
  have hs : q ≤ ∑ d ∈ y.properDivisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_properDivisors.mpr ⟨⟨y.minFac, by rw [Nat.mul_comm]; exact e⟩, hlt⟩)
  have ht := phi_loss h2 e
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

open OMA.S_oeis_a054906

def Agree (n : ℕ) := aSigma n = aPhi n ∧ aSigma n = aPrime n

theorem conclude (n p : ℕ) (hp : p.Prime) (hq : (p+2*n).Prime)
    (minimal : ∀ x : ℕ, 0 < x → x < p →
      σ 1 (x+2*n) ≠ σ 1 x + 2*n ∧ (x+2*n).totient ≠ x.totient + 2*n) : Agree n := by
  have h1 : aSigma n = p := by
    apply IsLeast.csInf_eq
    refine ⟨⟨hp.pos, ?_⟩, ?_⟩
    · rw [sum_eq hq, sum_eq hp]
      omega
    · rintro x ⟨hx, e⟩
      exact le_of_not_gt fun h => (minimal x hx h).1 e
  have h2 : aPhi n = p := by
    apply IsLeast.csInf_eq
    refine ⟨⟨hp.pos, tot_eq hp hq rfl⟩, ?_⟩
    rintro x ⟨hx, e⟩
    exact le_of_not_gt fun h => (minimal x hx h).2 e
  have h3 : aPrime n = p := by
    apply IsLeast.csInf_eq
    refine ⟨⟨hp,hq⟩, ?_⟩
    rintro x ⟨hx,hy⟩
    exact le_of_not_gt fun h => (minimal x hx.pos h).2 (tot_eq hx hy rfl)
  exact ⟨h1.trans h2.symm, h1.trans h3.symm⟩

theorem initial (n : ℕ) (hn : 0 < n) (hi : n ≤ 1512) : Agree n := by
  have h := List.all_eq_true.mp allRows (n-1) (List.mem_range.mpr (by omega))
  change checked (n-1+1) = true at h
  rw [Nat.sub_add_cancel hn] at h
  unfold checked at h
  obtain ⟨hp,hq,he⟩ := of_decide_eq_true h
  apply conclude n (first n) hp hq
  intro x hx hl
  have e := List.all_eq_true.mp he (x-1) (List.mem_range.mpr (by omega))
  dsimp only at e
  have z := of_decide_eq_true e
  have hy : 0 < x+2*n := by omega
  rwa [Nat.sub_add_cancel hx, s_eq hx, s_eq hy, t_eq hx, t_eq hy] at z

/-- An unbounded criterion. It suffices to find a prime pair with first member
strictly below B+1, when all smaller divisor excesses are at most B
and the gap is at least B². -/
theorem criterion {n p B : ℕ} (hp : p.Prime) (hq : (p+2*n).Prime)
    (hb : p ≤ B) (hn : B^2 ≤ 2*n)
    (he : ∀ x : ℕ, 0 < x → x < p → σ 1 x ≤ x+B) : Agree n := by
  let P := fun a : ℕ => a.Prime ∧ (a+2*n).Prime
  have hex : ∃ a, P a := ⟨p,hp,hq⟩
  let a := Nat.find hex
  have ha : P a := Nat.find_spec hex
  have hap : a ≤ p := Nat.find_min' hex (show P p from ⟨hp,hq⟩)
  apply conclude n a ha.1 ha.2
  intro x hx hxa
  have hxp := hxa.trans_le hap
  have hb2 := hp.two_le
  have hy : 1 < x+2*n := by nlinarith
  by_cases h : (x+2*n).Prime
  · have hnpx : ¬ x.Prime := fun h' =>
      hxa.not_ge (Nat.find_min' hex (show P x from ⟨h',h⟩))
    constructor
    · intro e
      rw [sum_eq h, sigma_one_apply,
        Nat.sum_divisors_eq_sum_properDivisors_add_self] at e
      exact hnpx (Nat.sum_properDivisors_eq_one_iff_prime.mp (by omega))
    · intro e
      rw [Nat.totient_prime h] at e
      exact hnpx ((Nat.totient_eq_iff_prime hx).mp (by omega))
  · obtain ⟨hs, ht⟩ := deficit (B := B) hy (by omega) h
    have he' := he x hx hxp
    constructor <;> omega

theorem small_pair {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : (p+2*n).Prime)
    (h : p ≤ 43) : Agree n := by
  by_cases hi : n ≤ 1512
  · exact initial n hn hi
  apply criterion (B := 55) hp hq (by omega) (by omega)
  intro x hx hxp
  have tab : ∀ j : Fin 42, s (j.val+1) ≤ j.val+1+55 := by decide +kernel
  have t' := tab ⟨x-1, by omega⟩
  change s (x-1+1) ≤ x-1+1+55 at t'
  rwa [Nat.sub_add_cancel hx, s_eq hx] at t'

end OMA.GapMinima

theorem OMA.solution : OMA.R_oeis_a054906_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi
  exact (OMA.GapMinima.initial n (by omega) (by omega)).1
