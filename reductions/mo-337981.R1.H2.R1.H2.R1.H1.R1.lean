import OMAReductions.R_mo_337981_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.GeomSum

/- Reduction of the simultaneous-moment obstruction of @MonMothma1ABY.
   Credit: @qtyan0721, with OpenAI Codex. The moment split and the
   prime-valuation viewpoint follow the public notes of @brennanmceachran
   (2433217 and 2433498) and the parent reduction.

   Orient by the exponent at the largest prime p, rather than by size.
   Replace the two divisor moments by two products with local numerators
   1 + q + ... + q^e and q^(e+1) + 1. The leading side must supply p
   through a smaller base in the second product. In the first it must
   either get p from the opposite divisor count or use a different
   smaller base. Two exponent-two bases cannot do both jobs. In
   particular no stripped pair with all exponents at most two survives.
-/
namespace OMA.R_mo_337981_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  let T (n : ℕ) := ∏ z ∈ n.primeFactors, (n.factorization z + 1)
  let S (n : ℕ) := ∏ z ∈ n.primeFactors, ∑ k ∈ range (n.factorization z + 1), z ^ k
  let C (n : ℕ) := ∏ z ∈ n.primeFactors, (z ^ (n.factorization z + 1) + 1)
  let D (n : ℕ) := ∏ z ∈ n.primeFactors, (z + 1)
  ∀ x y p : ℕ, 0 < x → 0 < y → Odd x → Odd y →
    (∀ u v d : ℕ, x = u*d → y = v*d → u.Coprime d → v.Coprime d → d ≤ 1) →
    (∀ r : ℕ, x.factorization r % 2 = y.factorization r % 2) →
    p.Prime → (∀ z ∈ x.primeFactors ∪ y.primeFactors, z ≤ p) →
    y.factorization p < x.factorization p →
    ∀ q ∈ x.primeFactors, q < p → p ∣ q ^ (x.factorization q + 1) + 1 →
    (∃ r ∈ y.primeFactors, p ∣ y.factorization r + 1) →
    x * (S y * T x)^2 = y * (S x * T y)^2 →
    x * (C y * D x)^2 ≠ y * (C x * D y)^2

def H2 : Prop :=
  let T (n : ℕ) := ∏ z ∈ n.primeFactors, (n.factorization z + 1)
  let S (n : ℕ) := ∏ z ∈ n.primeFactors, ∑ k ∈ range (n.factorization z + 1), z ^ k
  let C (n : ℕ) := ∏ z ∈ n.primeFactors, (z ^ (n.factorization z + 1) + 1)
  let D (n : ℕ) := ∏ z ∈ n.primeFactors, (z + 1)
  ∀ x y p : ℕ, 0 < x → 0 < y → Odd x → Odd y →
    (∀ u v d : ℕ, x = u*d → y = v*d → u.Coprime d → v.Coprime d → d ≤ 1) →
    (∀ r : ℕ, x.factorization r % 2 = y.factorization r % 2) →
    p.Prime → (∀ z ∈ x.primeFactors ∪ y.primeFactors, z ≤ p) →
    y.factorization p < x.factorization p →
    ∀ q ∈ x.primeFactors, q < p → p ∣ q ^ (x.factorization q + 1) + 1 →
    ¬ p ∣ T y →
    ∀ r ∈ x.primeFactors, r < p → q ≠ r →
    p ∣ (∑ k ∈ range (x.factorization r + 1), r ^ k) →
    (x.factorization q ≠ 2 ∨ x.factorization r ≠ 2) →
    x * (S y * T x)^2 = y * (S x * T y)^2 →
    x * (C y * D x)^2 ≠ y * (C x * D y)^2

lemma geom_pair (z k : ℕ) (hz : 1 < z) :
    (∑ i ∈ range k, z ^ (i*2)) * (z+1) = (∑ i ∈ range k, z ^ i) * (z^k+1) := by
  apply Int.ofNat_inj.mp
  push_cast
  have h := geom_sum_mul ((z : ℤ)^2) k
  simp only [← pow_mul, mul_comm 2] at h
  apply mul_right_cancel₀ (show (z:ℤ)-1 ≠ 0 by omega)
  linear_combination h - ((z:ℤ)^k+1) * geom_sum_mul (z:ℤ) k

private lemma balance (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, d^2) * (∏ z ∈ n.primeFactors, (z+1)) =
      (∑ d ∈ n.divisors, d) * (∏ z ∈ n.primeFactors, (z^(n.factorization z+1)+1)) := by
  rw [← ArithmeticFunction.sigma_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne',
      Nat.sum_divisors hn.ne', ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun z hz => geom_pair z _ (Nat.prime_of_mem_primeFactors hz).one_lt

private lemma transfer {x y sx sy tx ty ux uy cx cy dx dy : ℕ}
    (hx : 0 < x) (hs : 0 < sy) (ht : 0 < tx)
    (hx' : ux*dx=sx*cx) (hy' : uy*dy=sy*cy)
    (h : x*(sy*tx)^2 = y*(sx*ty)^2) (k : x*tx*uy = y*ty*ux) :
    x*(cy*dx)^2 = y*(cx*dy)^2 := by
  have e : x*(sy*tx)*(cy*dx) = y*(sx*ty)*(cx*dy) := by
    calc
      _ = x*tx*(sy*cy)*dx := by ring
      _ = x*tx*uy*dy*dx := by rw [← hy']; ring
      _ = y*ty*(ux*dx)*dy := by rw [k]; ring
      _ = _ := by rw [hx']; ring
  apply Nat.eq_of_mul_eq_mul_left (show 0 < x*(sy*tx)^2 by positivity)
  calc
    _ = (x*(sy*tx)*(cy*dx))^2 := by ring
    _ = (y*(sx*ty)*(cx*dy))^2 := by rw [e]
    _ = _ := by rw [h]; ring

private lemma needed {x y p u v : ℕ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (hlt : y.factorization p < x.factorization p) (heq : x*u^2 = y*v^2) : p ∣ v := by
  by_contra hn
  have hv : v ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have eq := congrArg (fun m : ℕ => m.factorization p) heq
  rw [Nat.factorization_mul hx.ne' (pow_ne_zero _ hu.ne'),
      Nat.factorization_mul hy.ne' (pow_ne_zero _ hv), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow v 2, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hn,
      smul_zero] at eq
  omega

private lemma short_dvd {p u : ℕ} (hd : p ∣ u) (hu : 0 < u) (h : u < 2*p) : u = p := by
  obtain ⟨k,rfl⟩ := hd
  have h2 : k < 2 := by
    by_contra! he
    have := Nat.mul_le_mul_left p he
    omega
  interval_cases k <;> simp_all

private lemma incompatible {p q r : ℕ} (hp : p.Prime)
    (ho : Odd p) (hq : Odd q) (hr : Odd r) (hqr : q < p) (hrr : r < p)
    (h1 : p ∣ q^3+1) (h2 : p ∣ ∑ i ∈ range 3, r^i) : False := by
  have hq0 : 0 < q := by obtain ⟨j,hj⟩ := hq; omega
  have no : ¬ p ∣ q+1 := by
    intro hd
    have := short_dvd hd (by omega) (by omega)
    rw [Nat.odd_iff] at ho hq
    omega
  have eq : q^3+1 = (q+1)*(q^2+1-q) := by
    have hle : q ≤ q^2+1 := by nlinarith
    zify [hle]
    ring
  rw [eq] at h1
  have a := (hp.dvd_mul.mp h1).resolve_left no
  have b : p ∣ r^2+r+1 := by
    convert h2 using 1
    simp [sum_range_succ]; ring
  have d : p ∣ (q+r)*(q+p-(r+1)) := by
    have cross : (q+r)*(q+p-(r+1)) + (r^2+r+1) = (q^2+1-q) + p*(q+r) := by
      have hle : q ≤ q^2+1 := by nlinarith
      have hr' : r+1 ≤ q+p := by omega
      zify [hle,hr']
      ring
    apply (Nat.dvd_add_left b).mp
    rw [cross]
    exact dvd_add a (dvd_mul_right _ _)
  rcases hp.dvd_mul.mp d with hd|hd
  · have := short_dvd hd (by omega) (by omega)
    rw [Nat.odd_iff] at ho hq hr
    omega
  · have := short_dvd hd (by omega) (by omega)
    rw [Nat.odd_iff] at hq hr
    omega

set_option maxHeartbeats 2200000 in
private lemma oriented (hc : H1) (hpairs : H2) {x y p : ℕ}
    (hx : 0 < x) (hy : 0 < y) (ox : Odd x) (oy : Odd y)
    (st : ∀ u v d : ℕ, x = u*d → y = v*d → u.Coprime d → v.Coprime d → d ≤ 1)
    (par : ∀ r : ℕ, x.factorization r % 2 = y.factorization r % 2)
    (hp : p.Prime) (hm : ∀ z ∈ x.primeFactors ∪ y.primeFactors, z ≤ p)
    (hl : y.factorization p < x.factorization p)
    (h : x*((∑ d ∈ y.divisors, d)*x.divisors.card)^2 =
      y*((∑ d ∈ x.divisors, d)*y.divisors.card)^2)
    (k : x*x.divisors.card*(∑ d ∈ y.divisors, d^2) =
      y*y.divisors.card*(∑ d ∈ x.divisors, d^2)) : False := by
  let C (n : ℕ) := ∏ z ∈ n.primeFactors, (z^(n.factorization z+1)+1)
  let D (n : ℕ) := ∏ z ∈ n.primeFactors, (z+1)
  have hs : 0 < ∑ d ∈ y.divisors, d :=
    sum_pos (fun _ hd => Nat.pos_of_mem_divisors hd) ⟨y, Nat.mem_divisors.mpr ⟨dvd_refl _,hy.ne'⟩⟩
  have ht : 0 < x.divisors.card :=
    card_pos.mpr ⟨x, Nat.mem_divisors.mpr ⟨dvd_refl _,hx.ne'⟩⟩
  have hC : x*(C y * D x)^2 = y*(C x * D y)^2 :=
    transfer hx hs ht (balance x hx) (balance y hy) h k
  have op : Odd p := by
    have hd := Nat.dvd_of_factorization_pos (show x.factorization p ≠ 0 by omega)
    obtain ⟨a,ha⟩ := hd
    rw [ha, Nat.odd_mul] at ox
    exact ox.1
  have gt : 2 < p := by have := hp.two_le; rw [Nat.odd_iff] at op; omega
  have oddmem {z n : ℕ} (oh : Odd n) (hz : z ∈ n.primeFactors) : Odd z := by
    obtain ⟨t,hh⟩ := Nat.dvd_of_mem_primeFactors hz
    rw [hh, Nat.odd_mul] at oh
    exact oh.1
  have nd : ¬p ∣ D y := by
    intro hdy
    obtain ⟨z,hz,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdy
    have hz' := hm z (mem_union_right _ hz)
    have hh := short_dvd hd (by omega) (by omega)
    have oz := oddmem oy hz
    rw [Nat.odd_iff] at oz op
    omega
  have hcpos : 0 < C y * D x := Nat.mul_pos
    (prod_pos fun _ _ => Nat.succ_pos _) (prod_pos fun _ _ => Nat.succ_pos _)
  have hd := (hp.dvd_mul.mp (needed hx hy hcpos hl hC)).resolve_right nd
  unfold C at hd
  obtain ⟨q,hq,hqpow⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hqp : q < p := by
    refine lt_of_le_of_ne (hm q (mem_union_left _ hq)) ?_
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self q
      (Nat.succ_ne_zero (x.factorization q)))).mp hqpow)
  have hS := hp.dvd_mul.mp (needed hx hy (Nat.mul_pos hs ht) hl h)
  rw [Nat.sum_divisors hx.ne', Nat.sum_divisors hy.ne',
      Nat.card_divisors hx.ne', Nat.card_divisors hy.ne'] at h
  by_cases hty : p ∣ y.divisors.card
  · rw [Nat.card_divisors hy.ne'] at hty
    exact hc x y p hx hy ox oy st par hp hm hl q hq hqp hqpow
      ((hp.prime.dvd_finsetProd_iff _).mp hty) h hC
  have d := hS.resolve_right hty
  rw [Nat.sum_divisors hx.ne'] at d
  obtain ⟨r,hr,hrsum⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
  have hrpow : p ∣ r^(x.factorization r+1)-1 := by
    have hr1 := (Nat.prime_of_mem_primeFactors hr).one_lt
    have hg := geom_sum_mul_add (r-1) (x.factorization r+1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hg
    rw [← hg, Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left hrsum _
  have hrp : r < p := by
    refine lt_of_le_of_ne (hm r (mem_union_left _ hr)) ?_
    rintro rfl
    have he := dvd_pow_self r (Nat.succ_ne_zero (x.factorization r))
    have ht' : 1 ≤ r^(x.factorization r+1) := pow_pos hp.pos _
    exact hp.not_dvd_one ((Nat.dvd_sub_iff_right ht' he).mp hrpow)
  have hne : q ≠ r := by
    rintro rfl
    have hle : 1 ≤ q^(x.factorization q+1) :=
      pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
    have hd2 := Nat.dvd_sub hqpow hrpow
    rw [show q^(x.factorization q+1)+1-(q^(x.factorization q+1)-1)=2 by omega] at hd2
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have hdiff : x.factorization q ≠ 2 ∨ x.factorization r ≠ 2 := by
    by_contra! he
    rw [he.1] at hqpow
    rw [he.2] at hrsum
    exact incompatible hp op (oddmem ox hq) (oddmem ox hr) hqp hrp hqpow hrsum
  rw [Nat.card_divisors hy.ne'] at hty
  exact hpairs x y p hx hy ox oy st par hp hm hl q hq hqp hqpow hty
    r hr hrp hne hrsum hdiff h hC

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_mo_337981_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b ha hab st oa ob par _ _ he hk
  have hb : 0 < b := by omega
  have y : a*((∑ d ∈ b.divisors, d)*a.divisors.card)^2 =
      b*((∑ d ∈ a.divisors, d)*b.divisors.card)^2 := by
    apply Int.ofNat_inj.mp
    push_cast
    try dsimp only at he
    push_cast at he
    linear_combination -he
  have x : a*a.divisors.card*(∑ d ∈ b.divisors, d^2) =
      b*b.divisors.card*(∑ d ∈ a.divisors, d^2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a.divisors.card*b.divisors.card from
      Nat.mul_pos (card_pos.mpr ⟨a, Nat.mem_divisors.mpr ⟨dvd_refl _,ha.ne'⟩⟩)
        (card_pos.mpr ⟨b,Nat.mem_divisors.mpr ⟨dvd_refl _,hb.ne'⟩⟩))
    apply Int.ofNat_inj.mp
    push_cast
    try dsimp only at hk
    push_cast at hk
    linear_combination -hk
  let s := a.primeFactors ∪ b.primeFactors
  have hne : s.Nonempty :=
    (Nat.nonempty_primeFactors.mpr (show 1 < b by omega)).mono subset_union_right
  let p := s.max' hne
  have hp' : p ∈ s := max'_mem s hne
  have hm : ∀ z ∈ s, z ≤ p := fun z hz => le_max' s z hz
  have hp : p.Prime := (mem_union.mp hp').elim Nat.prime_of_mem_primeFactors
    Nat.prime_of_mem_primeFactors
  rcases lt_trichotomy (b.factorization p) (a.factorization p) with hl|heq|hl
  · exact oriented h1 h2 ha hb oa ob st par hp hm hl y x
  · have he' : 0 < a.factorization p := by
      rcases mem_union.mp hp' with hp1|hp1
      · exact hp.factorization_pos_of_dvd ha.ne' (Nat.dvd_of_mem_primeFactors hp1)
      · rw [← heq]
        exact hp.factorization_pos_of_dvd hb.ne' (Nat.dvd_of_mem_primeFactors hp1)
    have hpa : a = (a / p ^ a.factorization p) * p^a.factorization p := by
      rw [mul_comm]
      exact (Nat.ordProj_mul_ordCompl_eq_self a p).symm
    have hpb : b = (b / p ^ b.factorization p) * p^a.factorization p := by
      rw [← heq,mul_comm]
      exact (Nat.ordProj_mul_ordCompl_eq_self b p).symm
    have hsmall := st _ _ _ hpa hpb
      ((Nat.coprime_ordCompl hp ha.ne').symm.pow_right _)
      ((Nat.coprime_ordCompl hp hb.ne').symm.pow_right _)
    exact (not_le_of_gt (Nat.one_lt_pow he'.ne' hp.one_lt)) hsmall
  · refine oriented h1 h2 hb ha ob oa ?_ (fun r => (par r).symm) hp ?_ hl y.symm x.symm
    · exact fun u v d hx hy hu hv => st v u d hy hx hv hu
    · intro z hz
      exact hm z (by rwa [union_comm] at hz)

end OMA.R_mo_337981_R1_H2_R1_H2_R1_H1_R1
