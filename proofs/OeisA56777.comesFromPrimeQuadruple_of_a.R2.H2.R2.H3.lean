import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
A squarefree triple of primes cannot satisfy the two shifted divisor equations with
an endpoint having at least five prime factors, counted with multiplicity. The even
case uses a sum of totient deficits. The odd cases use the factor-count bounds and
the cubic inequalities for the exceptional prime-power partners.

The exact-five factor classification and discriminant bounds are adapted from
`reductions/OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R1.lean`, with the
fourth-power contradiction from the recovered proof of its H2. The parent reduction
records the problem of Choudhury and Wei (arXiv:2606.10331).
-/
namespace OeisA56777OddAtLeastSix

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem compare_excess (d c l : ℚ) (hd : 0 ≤ d)
    (hl : 0 < l) (hlc : l ≤ c) (hc : c ≤ 2 * d)
    (h : (d + l / 2)^2 ≤ (49/36) * l) :
    (d + c / 2)^2 ≤ (49/36) * c := by
  have hc0 : 0 ≤ c := hl.le.trans hlc
  have hcross : c * l ≤ 4 * d^2 := by
    calc
      c * l ≤ (2 * d) * (2 * d) := mul_le_mul hc (hlc.trans hc) hl.le (by positivity)
      _ = _ := by ring
  have hk := mul_nonneg (sub_nonneg.mpr hlc) (show 0 ≤ d^2 - c*l/4 by linarith)
  have hdiff : (d+l/2)^2*c - (d+c/2)^2*l = (c-l)*(d^2-c*l/4) := by ring
  apply le_of_mul_le_mul_right (a := l) _ hl
  nlinarith only [hk, hdiff, mul_le_mul_of_nonneg_right h hc0]

private theorem normalized_bound (d c : ℚ) (hd : 0 < d) (hdmax : d ≤ 5/8)
    (hc : (1-d)*c ≤ d^2) (hbig : (2/3)*d^2 ≤ (1-d)*c)
    (hsmall : d ≤ 1/3 → d^2 ≤ c) : (d+c/2)^2 ≤ (49/36)*c := by
  have hA : 0 < 1-d := by linarith
  have hc2 : c ≤ 2*d := by
    apply le_of_mul_le_mul_left (a := 1-d) _ hA
    exact hc.trans (by nlinarith only [mul_nonneg hd.le (show 0 ≤ 2-3*d by linarith)])
  by_cases hds : d ≤ 1/3
  · apply compare_excess d c (d^2) hd.le (by positivity) (hsmall hds) hc2
    have h := mul_nonneg (show 0 ≤ 1/3-d by linarith) (show 0 ≤ 13/3+d by positivity)
    nlinarith only [mul_nonneg (sq_nonneg d) h]
  · let l : ℚ := (2/3)*d^2/(1-d)
    have hdl : (1-d)*l = (2/3)*d^2 := by
      dsimp [l]
      field_simp
    have hl : 0 < l := by dsimp [l]; positivity
    have hlc : l ≤ c := by
      apply le_of_mul_le_mul_left (a := 1-d) _ hA
      rwa [hdl]
    apply compare_excess d c l hd.le hl hlc hc2
    apply le_of_mul_le_mul_right (a := (1-d)^2) _ (by positivity)
    have h := mul_nonneg (show 0 ≤ 3*d-1 by linarith) (show 0 ≤ 5-8*d by linarith)
    dsimp [l]
    field_simp
    nlinarith only [h]
private def phiRatio (n : ℕ) : ℚ := (n.totient : ℚ) / n
private def sigmaRatio (n : ℕ) : ℚ := (σ 1 n : ℚ) / n

private theorem phiRatio_nonneg (n : ℕ) : 0 ≤ phiRatio n := by
  unfold phiRatio
  positivity

private theorem phiRatio_le_one (n : ℕ) : phiRatio n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, phiRatio]
  unfold phiRatio
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
  simpa using (show (n.totient : ℚ) ≤ n by exact_mod_cast Nat.totient_le n)

private theorem phiRatio_mul {a b : ℕ} (hc : a.Coprime b) :
    phiRatio (a*b) = phiRatio a * phiRatio b := by
  simp only [phiRatio, Nat.totient_mul hc, Nat.cast_mul, mul_div_mul_comm]

private theorem sigmaRatio_mul {a b : ℕ} (hc : a.Coprime b) :
    sigmaRatio (a*b) = sigmaRatio a * sigmaRatio b := by
  simp only [sigmaRatio, isMultiplicative_sigma.map_mul_of_coprime hc, Nat.cast_mul, mul_div_mul_comm]

private theorem phiRatio_prime_pow {p k : ℕ} (hp : p.Prime) :
    phiRatio (p^(k+1)) = 1 - 1/(p:ℚ) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [phiRatio, Nat.totient_prime_pow_succ hp]
  push_cast [hp.one_lt.le]
  rw [pow_succ]
  field_simp

private theorem prime_pow_error {p k : ℕ} (hp : p.Prime) :
    1 - phiRatio (p^(k+1)) * sigmaRatio (p^(k+1)) = 1/(p:ℚ)^(k+2) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [phiRatio_prime_pow hp, sigmaRatio, sigma_one_apply_prime_pow hp]
  push_cast
  have h := geom_sum_mul (p:ℚ) (k+2)
  rw [pow_succ (p:ℚ) (k+1)] at h ⊢
  field_simp
  linear_combination -h

private theorem reciprocal_le_deficit {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpnd : p ∣ n) :
    1/(p:ℚ) ≤ 1-phiRatio n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => simp [hp.ne_one] at hpnd
  | prime_pow r k hr hk =>
    obtain rfl : p = r := ((Nat.dvd_prime hr).mp (hp.dvd_of_dvd_pow hpnd)).resolve_left hp.ne_one
    obtain ⟨e, rfl⟩ : ∃ e, k = e+1 := ⟨k-1, by omega⟩
    rw [phiRatio_prime_pow hp]
    ring_nf; rfl
  | coprime a b ha hb hc iha ihb =>
    rw [phiRatio_mul hc]
    rcases hp.dvd_mul.mp hpnd with h | h
    · have hmul := mul_le_mul_of_nonneg_left (phiRatio_le_one b) (phiRatio_nonneg a)
      nlinarith only [hmul, iha (by omega) h]
    · have hmul := mul_le_mul_of_nonneg_right (phiRatio_le_one a) (phiRatio_nonneg b)
      nlinarith only [hmul, ihb (by omega) h]

private theorem deficit_square_add (a b : ℚ) (ha : a ≤ 1) (hb : b ≤ 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : 3/8 ≤ a*b) :
    (1-a)^2 + (1-b)^2 ≤ (1-a*b)^2 := by
  have ha' : 3/8 ≤ a := by nlinarith only [hab, mul_le_mul_of_nonneg_left hb ha0]
  have hb' : 3/8 ≤ b := by nlinarith only [hab, mul_le_mul_of_nonneg_right ha hb0]
  have h := mul_le_mul (show 1-a ≤ 5/8 by linarith) (show 1-b ≤ 5/8 by linarith)
    (by linarith : 0 ≤ 1-b) (by norm_num : (0:ℚ) ≤ 5/8)
  have hdiff := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (show 0 ≤ 2*a*b-(1-a)*(1-b) by linarith)
  nlinarith only [hdiff]

private theorem powerful_error_bounds {n : ℕ} {x : ℚ} (hx : 0 ≤ x)
    (ha : 3/8 ≤ phiRatio n)
    (hr : ∀ p : ℕ, p.Prime → p ∣ n → 1/(p:ℚ) ≤ x)
    (hpw : ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n) :
    0 ≤ 1-phiRatio n * sigmaRatio n ∧ 1-phiRatio n * sigmaRatio n ≤ x * (1-phiRatio n)^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => norm_num [phiRatio] at ha
  | one => simp [phiRatio, sigmaRatio]
  | prime_pow p k hp hk =>
    have hpow : p^2 ∣ p^k := hpw p hp (dvd_pow_self p hk.ne')
    have hk2 : 2 ≤ k := by
      simpa only [Nat.factorization_pow_self hp] using
        (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hp.ne_zero)).mp hpow
    obtain ⟨j, rfl⟩ : ∃ j, k = (j+1)+1 := ⟨k-2, by omega⟩
    rw [prime_pow_error hp, phiRatio_prime_pow hp]
    have hp1 : (1:ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
    have hxp := hr p hp (dvd_pow_self p (by omega))
    have hj : (p:ℚ) ≤ p^(j+1) := by
      have := pow_le_pow_right₀ hp1 (show 1 ≤ j+1 by omega)
      simpa using this
    constructor
    · positivity
    · have he : (1:ℚ)/p^((j+1)+2) = (1/p^(j+1))*(1/p)^2 := by
        rw [pow_add]
        field_simp
      rw [he, show (1:ℚ)-(1-1/(p:ℚ)) = 1/p by ring]
      exact mul_le_mul_of_nonneg_right
        ((one_div_le_one_div_of_le hp0 hj).trans hxp) (sq_nonneg _)
  | coprime a b ha1 hb1 hc iha ihb =>
    rw [phiRatio_mul hc] at ha
    have ha' : 3/8 ≤ phiRatio a := by
      nlinarith only [ha, mul_le_mul_of_nonneg_left (phiRatio_le_one b) (phiRatio_nonneg a)]
    have hb' : 3/8 ≤ phiRatio b := by
      nlinarith only [ha, mul_le_mul_of_nonneg_right (phiRatio_le_one a) (phiRatio_nonneg b)]
    have ha'₁ {p : ℕ} (h : p ∣ a) : p ∣ a*b := dvd_mul_of_dvd_left h b
    have hb'₁ {p : ℕ} (h : p ∣ b) : p ∣ a*b := dvd_mul_of_dvd_right h a
    obtain ⟨ea, ea'⟩ := iha ha' (fun p hp h => hr p hp (ha'₁ h))
      (fun p hp h => ((hc.of_dvd_left h).pow_left 2).dvd_of_dvd_mul_right (hpw p hp (ha'₁ h)))
    obtain ⟨eb, eb'⟩ := ihb hb' (fun p hp h => hr p hp (hb'₁ h))
      (fun p hp h => ((hc.of_dvd_right h).symm.pow_left 2).dvd_of_dvd_mul_left (hpw p hp (hb'₁ h)))
    have sa : 0 ≤ sigmaRatio a := by unfold sigmaRatio; positivity
    have sb : 0 ≤ sigmaRatio b := by unfold sigmaRatio; positivity
    have hmul := mul_le_mul (show phiRatio a * sigmaRatio a ≤ 1 by linarith)
      (show phiRatio b * sigmaRatio b ≤ 1 by linarith)
      (mul_nonneg (phiRatio_nonneg b) sb) (by norm_num : (0:ℚ) ≤ 1)
    have hsq := deficit_square_add (phiRatio a) (phiRatio b) (phiRatio_le_one a)
      (phiRatio_le_one b) (phiRatio_nonneg a) (phiRatio_nonneg b) ha
    rw [phiRatio_mul hc, sigmaRatio_mul hc]
    constructor
    · nlinarith only [hmul]
    · nlinarith only [ea', eb', mul_nonneg ea eb, mul_le_mul_of_nonneg_left hsq hx]

private theorem odd_prime_ge_three {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have := hp.two_le
  have := Nat.odd_iff.mp ho
  omega

private theorem odd_prime_ge_five {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : p ≠ 3) : 5 ≤ p := by
  have := odd_prime_ge_three hp ho
  have := Nat.odd_iff.mp ho
  omega

private theorem ratio_prime_lower {p k : ℕ} (h : k ≤ p) (hk : 0 < k) :
    1 - 1/(k:ℚ) ≤ 1 - 1/(p:ℚ) := by
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have h' : (k:ℚ) ≤ p := by exact_mod_cast h
  linarith only [one_div_le_one_div_of_le hk' h']

private theorem phiRatio_triple_lower {a b c : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (oa : Odd a) (ob : Odd b) (oc : Odd c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 32/75 ≤ phiRatio (a*b*c) := by
  have hc₁ := (Nat.coprime_primes pa pb).mpr hab
  have hc₂ := ((Nat.coprime_primes pa pc).mpr hac).mul_left ((Nat.coprime_primes pb pc).mpr hbc)
  have base {p : ℕ} (hp : p.Prime) : phiRatio p = 1 - 1/(p:ℚ) := by
    simpa using phiRatio_prime_pow (k:=0) hp
  have ha3 : 2/3 ≤ phiRatio a := by
    rw [base pa]; linarith only [ratio_prime_lower (odd_prime_ge_three pa oa) (by decide : 0 < 3)]
  have hb3 : 2/3 ≤ phiRatio b := by
    rw [base pb]; linarith only [ratio_prime_lower (odd_prime_ge_three pb ob) (by decide : 0 < 3)]
  have hc3 : 2/3 ≤ phiRatio c := by
    rw [base pc]; linarith only [ratio_prime_lower (odd_prime_ge_three pc oc) (by decide : 0 < 3)]
  have lower {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : p ≠ 3) : 4/5 ≤ phiRatio p := by
    rw [base hp]; linarith only [ratio_prime_lower (odd_prime_ge_five hp ho h) (by decide : 0 < 5)]
  have combine {p q r : ℕ} (hp : 2/3 ≤ phiRatio p) (hq : 4/5 ≤ phiRatio q)
      (hr : 4/5 ≤ phiRatio r) : 32/75 ≤ phiRatio p * phiRatio q * phiRatio r := by
    calc
      32/75 = (2/3)*(4/5)*(4/5) := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul hp hq (by norm_num) (phiRatio_nonneg p))
        hr (by norm_num) (mul_nonneg (phiRatio_nonneg p) (phiRatio_nonneg q))
  rw [phiRatio_mul hc₂, phiRatio_mul hc₁]
  by_cases ha : a = 3
  · exact combine ha3 (lower pb ob (by omega)) (lower pc oc (by omega))
  by_cases hb : b = 3
  · rw [mul_comm (phiRatio a)]
    exact combine hb3 (lower pa oa ha) (lower pc oc (by omega))
  rw [mul_comm]
  rw [← mul_assoc]
  exact combine hc3 (lower pa oa ha) (lower pb ob hb)

private theorem triple_formulas {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((a*b*c).totient : ℚ) = ((a:ℚ)-1)*(b-1)*(c-1) ∧
    (σ 1 (a*b*c) : ℚ) = ((a:ℚ)+1)*(b+1)*(c+1) := by
  have h₁ := (Nat.coprime_primes ha hb).mpr hab
  have h₂ := ((Nat.coprime_primes ha hc).mpr hac).mul_left ((Nat.coprime_primes hb hc).mpr hbc)
  have sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
    simpa using sigma_one_apply_prime_pow (i:=1) hp
  rw [Nat.totient_mul h₂, Nat.totient_mul h₁, Nat.totient_prime ha, Nat.totient_prime hb,
    Nat.totient_prime hc, isMultiplicative_sigma.map_mul_of_coprime h₂,
    isMultiplicative_sigma.map_mul_of_coprime h₁, sigma_prime ha, sigma_prime hb, sigma_prime hc]
  push_cast [ha.one_lt.le, hb.one_lt.le, hc.one_lt.le]
  exact ⟨rfl, rfl⟩

/-- A squarefree triple of odd primes cannot have a sufficiently large odd powerful
partner at distance twelve with the same totient deficit and divisor-sum surplus. -/
theorem no_odd_powerful_partner {a b c m : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (oa : Odd a) (ob : Odd b) (oc : Odd c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hm : 243 ≤ m) (hmo : Odd m)
    (hgap : a*b*c+12=m ∨ m+12=a*b*c)
    (hphi : (a*b*c).totient+m=m.totient+a*b*c)
    (hsigma : σ 1 (a*b*c)+m=σ 1 m+a*b*c)
    (hpw : ∀ p : ℕ, p.Prime → p ∣ m → p^2 ∣ m) : False := by
  let n := a*b*c
  change n+12=m ∨ m+12=n at hgap
  change n.totient+m=m.totient+n at hphi
  change σ 1 n+m=σ 1 m+n at hsigma
  have hn0 : (0:ℚ) < n := by dsimp [n]; exact_mod_cast (mul_pos (mul_pos pa.pos pb.pos) pc.pos)
  have hm0 : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm' : (243:ℚ) ≤ m := by exact_mod_cast hm
  have hdiff : (m:ℚ)-12 ≤ n ∧ (n:ℚ) ≤ m+12 := by
    have h₁ : (m:ℚ) ≤ n+12 := by exact_mod_cast (by omega : m ≤ n+12)
    have h₂ : (n:ℚ) ≤ m+12 := by exact_mod_cast (by omega : n ≤ m+12)
    exact ⟨by linarith, h₂⟩
  have hphi' : (n.totient:ℚ)+m=(m.totient:ℚ)+n := by exact_mod_cast hphi
  have hsigma' : (σ 1 n:ℚ)+m=(σ 1 m:ℚ)+n := by exact_mod_cast hsigma
  have ha : 3/8 ≤ phiRatio m := by
    have hn := phiRatio_triple_lower pa pb pc oa ob oc hab hac hbc
    change 32/75 ≤ (n.totient:ℚ)/n at hn
    have hn' := (le_div_iff₀ hn0).mp hn
    unfold phiRatio
    apply (le_div_iff₀ hm0).mpr
    linarith only [hn', hphi', hm', hdiff.2]
  let d : ℚ := 1-phiRatio m
  let e : ℚ := sigmaRatio m + phiRatio m - 2
  have hd : 0 < d := by
    have hm1 : m ≠ 1 := by omega
    have h := reciprocal_le_deficit (by omega : m ≠ 0) (Nat.minFac_prime hm1) (Nat.minFac_dvd m)
    have hprime := Nat.minFac_prime hm1
    have hpos : (0:ℚ) < m.minFac := by exact_mod_cast hprime.pos
    exact (one_div_pos.mpr hpos).trans_le h
  have hrel : (1-d)*e = d^2 - (1-phiRatio m * sigmaRatio m) := by dsimp [d,e]; ring
  have ordinary p (hp : p.Prime) (hpm : p ∣ m) : 1/(p:ℚ) ≤ 1/3 := by
    obtain ⟨k,hk⟩ := hpm
    have hop := (Nat.odd_mul.mp (hk ▸ hmo)).1
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast odd_prime_ge_three hp hop)
  obtain ⟨he, he'⟩ := powerful_error_bounds (by norm_num : (0:ℚ) ≤ 1/3) ha ordinary hpw
  have hb := normalized_bound d e hd (by dsimp [d]; linarith only [ha])
    (by linarith only [hrel, he]) (by linarith only [hrel, he']) (fun _ => by
      obtain ⟨_,h⟩ := powerful_error_bounds hd.le ha
        (fun p hp hpm => reciprocal_le_deficit (by omega) hp hpm) hpw
      have hh : (1-d)*e ≥ (1-d)*d^2 := by nlinarith only [hrel, h]
      exact le_of_mul_le_mul_left hh (by dsimp [d]; linarith only [ha]))
  obtain ⟨hf,hs⟩ := triple_formulas pa pb pc hab hac hbc
  change (n.totient : ℚ) = _ at hf
  change (σ 1 n : ℚ) = _ at hs
  have ha0 : (0:ℚ) < a := by exact_mod_cast pa.pos
  let s : ℚ := (a:ℚ)+b+c
  let t : ℚ := (a:ℚ)*b+(a:ℚ)*c+(b:ℚ)*c
  have hnprod : (n:ℚ) = (a:ℚ)*b*c := by simp [n]
  have heq : (m:ℚ)*e = 2*s := by
    dsimp [e, sigmaRatio, phiRatio, s]
    field_simp
    linear_combination hf + hs - 2*hnprod - hphi' - hsigma'
  have hdeq : (m:ℚ)*(d+e/2) = t+1 := by
    dsimp [d,e,sigmaRatio,phiRatio,t]
    field_simp
    linear_combination hs-hf+hphi'-hsigma'
  have hnwt : 3*s*n ≤ t^2 := by
    rw [hnprod]
    dsimp [s,t]
    nlinarith only [sq_nonneg ((a:ℚ)*b-(a:ℚ)*c), sq_nonneg ((a:ℚ)*b-(b:ℚ)*c),
      sq_nonneg ((a:ℚ)*c-(b:ℚ)*c)]
  have hupper : (t+1)^2 ≤ (49/18)*s*m := by
    calc
      (t+1)^2 = (m:ℚ)^2*(d+e/2)^2 := by rw [← hdeq, mul_pow]
      _ ≤ (m:ℚ)^2*((49/36)*e) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = (49/18)*s*m := by linear_combination (49/36)*(m:ℚ)*heq
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hlt : (49/18)*s*m < 3*s*n := by
    have hmr : (49/18)*(m:ℚ) < 3*n := by linarith only [hm', hdiff.1]
    nlinarith only [mul_lt_mul_of_pos_left hmr hs0]
  nlinarith only [hlt, hupper, hnwt, ht]

/-- The combined excess is the sum of the totient deficits of the proper divisors. -/
private theorem proper_divisor_deficit {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hne : d ≠ n) :
    d-d.totient+2*n ≤ σ 1 n+n.totient := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩
  have hsum := Finset.sum_erase_add n.divisors (fun x => x) hmem
  have htot := Finset.sum_erase_add n.divisors Nat.totient hmem
  rw [Nat.sum_totient] at htot
  rw [sigma_one_apply]
  have hdmem := Finset.mem_erase.mpr ⟨hne, Nat.mem_divisors.mpr ⟨hd,hn⟩⟩
  have hsingleton := Finset.single_le_sum (f:=fun x : ℕ => x-x.totient)
    (s:=n.divisors.erase n) (fun _ _ => Nat.zero_le _) hdmem
  have he := Finset.sum_tsub_distrib (s:=n.divisors.erase n) (fun i _ => Nat.totient_le i)
  have hdt := Nat.totient_le d
  have hle : ∑ x ∈ n.divisors.erase n, x.totient ≤ ∑ x ∈ n.divisors.erase n, x :=
    Finset.sum_le_sum (fun i _ => Nat.totient_le i)
  rw [he] at hsingleton
  rw [←hsum]
  omega

private theorem odd_factor_min {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactorsList) : 3 ≤ p := by
  obtain ⟨v,hv⟩ := Nat.dvd_of_mem_primeFactorsList hp
  exact odd_prime_ge_three (Nat.prime_of_mem_primeFactorsList hp) (Nat.odd_mul.mp (hv ▸ ho)).1

private theorem odd_prime_count_lower {n : ℕ} (ho : Odd n) (k : ℕ)
    (hk : k ≤ n.primeFactorsList.length) : 3^k ≤ n := by
  have h0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have hcomp := List.prod_map_le_prod_map₀ (s:=n.primeFactorsList) (fun _ => (3:ℕ)) id
    (fun _ _ => by decide) (fun p hp => odd_factor_min ho hp)
  simpa [List.map_const, Nat.prod_primeFactorsList h0] using
    (Nat.pow_le_pow_right (by decide : 0 < 3) hk).trans (by simpa [List.map_const, Nat.prod_primeFactorsList h0] using hcomp)

private theorem omega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).primeFactorsList.length=a.primeFactorsList.length+b.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul ha hb).length_eq

private theorem odd_len_four_excess {n : ℕ} (ho : Odd n) (hlen : 4 ≤ n.primeFactorsList.length) :
    2*n+9 ≤ σ 1 n+n.totient := by
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have hn1 : n ≠ 1 := by rintro rfl; simp at hlen
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime hn1
  obtain ⟨d,hd⟩ := Nat.minFac_dvd n
  change n=r*d at hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; contradiction
  have hdo := (Nat.odd_mul.mp (hd ▸ ho)).2
  have hdl : 3 ≤ d.primeFactorsList.length := by
    rw [hd,omega_mul hr.ne_zero hd0,Nat.primeFactorsList_prime hr] at hlen
    simp at hlen
    omega
  have hd1 : d ≠ 1 := by rintro rfl; simp at hdl
  let s := d.minFac
  have hs : s.Prime := Nat.minFac_prime hd1
  obtain ⟨b,hb⟩ := Nat.minFac_dvd d
  change d=s*b at hb
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; contradiction
  have hbo := (Nat.odd_mul.mp (hb ▸ hdo)).2
  have hbl : 2 ≤ b.primeFactorsList.length := by
    rw [hb,omega_mul hs.ne_zero hb0,Nat.primeFactorsList_prime hs] at hdl
    simp at hdl
    omega
  have hb9 : 9 ≤ b := odd_prime_count_lower hbo 2 hbl
  have hdlt : d ≠ n := by
    have hdr := hr.two_le
    have hh := Nat.mul_le_mul_right d hdr
    rw [←hd] at hh
    omega
  have hdvd : d ∣ n := ⟨r,by rw [hd,mul_comm]⟩
  have hdef := proper_divisor_deficit hn0 hdvd hdlt
  have hrec := reciprocal_le_deficit hd0 hs (Nat.minFac_dvd d)
  have hs0 : (0:ℚ) < s := by exact_mod_cast hs.pos
  have hbd : (0:ℚ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hh : (b:ℚ)+(d.totient:ℚ) ≤ d := by
    have hq : (d:ℚ)=(s:ℚ)*b := by exact_mod_cast hb
    have hm := mul_le_mul_of_nonneg_right hrec (show (0:ℚ) ≤ d by positivity)
    dsimp [phiRatio] at hm
    field_simp at hm
    apply le_of_mul_le_mul_left (a := (s:ℚ)) _ hs0
    nlinarith only [hm, hq]
  have hh' : b+d.totient ≤ d := by exact_mod_cast hh
  omega

/-- An even squarefree triple has no partner with five or more prime factors. -/
theorem no_two_distinct_primes_times_two_partner {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hpq : p ≠ q)
    (hm : 5 ≤ m.primeFactorsList.length)
    (hg : 2*(p*q)+12=m ∨ m+12=2*(p*q))
    (hphi : (2*(p*q)).totient+m=m.totient+2*(p*q))
    (hsigma : σ 1 (2*(p*q))+m=σ 1 m+2*(p*q)) : False := by
  have ho := hop.mul hoq
  have hom := Nat.odd_iff.mp ho
  have he : 2 ∣ m := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨u,rfl⟩ := he
  have hu : Odd u := Nat.odd_iff.mpr (by omega)
  have hu0 : u ≠ 0 := by have := Nat.odd_iff.mp hu; omega
  have hu4 : 4 ≤ u.primeFactorsList.length := by
    rw [omega_mul (by decide : (2:ℕ) ≠ 0) hu0, Nat.primeFactorsList_prime Nat.prime_two] at hm
    simp at hm
    omega
  have hcore := odd_len_four_excess hu hu4
  have sig2 {a : ℕ} (ha : Odd a) : σ 1 (2*a)=3*σ 1 a := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ha.coprime_two_left,show σ 1 (2:ℕ)=3 by decide]
  rw [Nat.totient_two_mul_of_odd ho,Nat.totient_two_mul_of_odd hu] at hphi
  rw [sig2 ho,sig2 hu] at hsigma
  have hc := (Nat.coprime_primes hp hq).mpr hpq
  have sigP {a : ℕ} (ha : a.Prime) : σ 1 a=a+1 := by simpa using sigma_one_apply_prime_pow (i:=1) ha
  have hsmall : σ 1 (p*q)+(p*q).totient=2*(p*q)+2 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,sigP hp,sigP hq,Nat.totient_mul hc,
      Nat.totient_prime hp,Nat.totient_prime hq]
    have hp1 := hp.one_lt.le
    have hq1 := hq.one_lt.le
    zify [hp1,hq1]
    ring
  omega

private theorem large_exponent_cubic_core (r s u v a b c δ : ℤ)
    (hr : r=3 ∨ 7≤r) (hs : 3 ≤ s) (hrs : r=3 → 5 ≤ s)
    (hv : r^4≤v) (hu : r^3≤u) (huv : v=(r-1)*u+1)
    (ha : 3≤a) (hab : a+2≤b) (hbc : b≤c) (heven : (a+b)%2=0)
    (hgap₁ : -12≤δ) (hgap₂ : δ≤12)
    (hprod : a*b*c=r*v*s+δ)
    (hsum : 2*(a+b+c)=u*(s+1)+2*v)
    (hpair : a*b+a*c+b*c+1=v*(r+s-1)+(a+b+c)) : False := by
  let L := a+b+c
  let z := a+b
  let w := a*b
  have hr3 : 3≤r := by rcases hr with h | h <;> omega
  have hL : 0<L := by dsimp [L]; omega
  have hz : 8≤z := by dsimp [z]; omega
  have hz0 : 0≤z := by omega
  have hw0 : 0≤w := mul_nonneg (by omega : 0≤a) (by omega : 0≤b)
  have hu27 : 27≤u := by
    have h := pow_le_pow_left₀ (by decide : (0:ℤ)≤3) hr3 3
    norm_num at h
    omega
  have hL4 : r^4≤L := by
    have hp := mul_nonneg (show 0≤u by omega) (show 0 ≤ s+1 by omega)
    change 2*L=u*(s+1)+2*v at hsum
    omega
  have hsqrt : 4*w≤z^2 := by dsimp [w,z]; nlinarith only [sq_nonneg (a-b)]
  have hsl : 4*(s+1)≤L := by
    have hh := mul_nonneg (show 0≤u-8 by omega) (show 0 ≤ s+1 by omega)
    have hv0 : 0≤v := (by positivity : 0≤r^4).trans hv
    change 2*L=u*(s+1)+2*v at hsum
    nlinarith only [hsum,hh,hv0]
  have hVL : v*(r+s-1)=(2*r-2)*L-r*v+s+1 := by
    linear_combination (s+1)*huv-(r-1)*hsum
  have hrv : 0≤r*v := mul_nonneg (by omega) ((by positivity : 0≤r^4).trans hv)
  have hbound : 4*(v*(r+s-1))≤(8*r-7)*L := by nlinarith only [hVL,hsl,hrv]
  have hT : 4*(a*b+a*c+b*c)<(8*r-3)*L := by nlinarith only [hbound,hpair]
  have hzc : L*z≤3*(a*b+a*c+b*c) := by
    have hh := mul_nonneg (show 0≤3*c-L by dsimp [L]; omega) hz0
    dsimp [L,z,w] at hh hw0 ⊢
    nlinarith only [hh,hw0]
  have hzpre : 4*z<3*(8*r-3) := by
    have h₁ := mul_lt_mul_of_pos_left hT (by decide : (0:ℤ)<3)
    have h₂ := mul_le_mul_of_nonneg_left hzc (by decide : (0:ℤ)≤4)
    apply lt_of_mul_lt_mul_right (a := L) _ hL.le
    nlinarith only [h₁,h₂]
  have heq : L*(z-1)=v*(r+s-1)+z^2-w-1 := by
    dsimp [L,z,w] at hpair ⊢
    linear_combination hpair
  have hzsmall : z≤2*r-2 := by
    rcases hr with hr3 | hr7
    · have hs5 := hrs hr3
      subst r
      have hv81 : 81≤v := by simpa using hv
      have hu40 : 40≤u := by omega
      have hprod₁ := mul_le_mul hu40 (show 6 ≤ s+1 by omega) (by decide : (0:ℤ)≤6) (by omega : 0≤u)
      have hL201 : 201≤L := by omega
      have hz14 : z≤14 := by change z%2=0 at heven; omega
      have hzSq := pow_le_pow_left₀ hz0 hz14 2
      norm_num at hzSq
      have hh := mul_le_mul_of_nonneg_right (show (7:ℤ)≤z-1 by omega) hL.le
      nlinarith only [hh,heq,hbound,hzSq,hL201,hw0]
    · have hzle : z≤6*r := by omega
      have hzSq := pow_le_pow_left₀ hz0 hzle 2
      have hh := mul_le_mul_of_nonneg_left
        (show (49:ℤ)≤r^2 by have h := pow_le_pow_left₀ (by decide : (0:ℤ)≤7) hr7 2; norm_num at h; exact h) (sq_nonneg r)
      have hsq : 4*z^2<3*L := by
        nlinarith only [hh,hL4,hzSq,show 0<r^2 by positivity]
      by_contra! h
      have hzlarge : 2*r≤z := by change z%2=0 at heven; omega
      have hl := mul_le_mul_of_nonneg_right (show 2*r-1≤z-1 by omega) hL.le
      nlinarith only [hl,heq,hbound,hsq,hw0]
  let E := w-(2*r-1)*z+2*r^2-2*r+1
  have hLW : L*w=r*v*s+δ+z*w := by dsimp [L,z,w]; linear_combination hprod
  have hE : L*E=z*w-(2*r-1)*z^2+(2*r-1)*w+(2*r-1)+δ-(r-1)*(s+1) := by
    dsimp [E]
    linear_combination hLW-(2*r-1)*heq-(r-1)*hVL
  have hElow : -L<L*E := by
    have hUb : (2*r-1)*(2*r-2)^2+12 < r^4 := by
      have h := hr.resolve_left (fun he => by omega)
      by_cases hr8 : 8≤r
      · have hsq := pow_le_pow_left₀ (show 0≤2*r-2 by omega) (show 2*r-2≤2*r by omega) 2
        have hmult := mul_le_mul_of_nonneg_left hsq (show 0≤2*r-1 by omega)
        have hp := mul_nonneg (show 0≤r-8 by omega) (show 0≤r^3 by positivity)
        nlinarith only [hmult,hp,show (49:ℤ)≤r^2 by nlinarith only [sq_nonneg (r-7),h]]
      · have hr7 : r=7 := by omega
        rw [hr7]; decide
    have hU : 2*(r-1)*(s+1)≤u*(s+1) := by
      have hh := mul_nonneg (show 0≤r-3 by omega) (show 0≤r^2 by positivity)
      have hq : 2*(r-1)≤u := by
        nlinarith only [hu,hh,hr3,sq_nonneg (r-1)]
      nlinarith only [mul_le_mul_of_nonneg_right hq (show 0 ≤ s+1 by omega)]
    have hSq := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz0 hzsmall 2) (show 0≤2*r-1 by omega)
    have hZW := mul_nonneg hz0 hw0
    have hRW := mul_nonneg (show 0≤2*r-1 by omega) hw0
    nlinarith only [hE,hSq,hUb,hU,hsum,hv,hgap₁,hRW,hZW,hr3]
  have hEhi : L*E<0 := by
    have hp1 := mul_le_mul_of_nonneg_right (show z+2*r-1≤2*(2*r-1) by omega) hw0
    have hp2 := mul_le_mul_of_nonneg_left hsqrt (show 0≤2*r-1 by omega)
    have hSq := pow_le_pow_left₀ (by decide : (0:ℤ)≤8) hz 2
    norm_num at hSq
    have hp3 := mul_le_mul_of_nonneg_left hSq (show 0≤2*r-1 by omega)
    have hs' := mul_nonneg (show 0≤r-1 by omega) (show 0 ≤ s+1 by omega)
    nlinarith only [hE,hp1,hp2,hp3,hs',hgap₂,hr3]
  by_cases h : 0≤E
  · exact (not_lt_of_ge (mul_nonneg hL.le h)) hEhi
  · have hh := mul_le_mul_of_nonneg_left (show E≤-1 by omega) hL.le
    linarith only [hh,hElow]

/-- No ordered odd squarefree triple can have a partner r^(k+2)*s for k at least three. -/
theorem no_three_distinct_vs_high_power {a b c r s k : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hr : r.Prime) (hs : s.Prime)
    (hoa : Odd a) (hob : Odd b) (hos : Odd s)
    (hab : a<b) (hbc : b<c) (hrs : r ≠ s) (hr4 : r%4=3) (hk : 3≤k)
    (hg : a*b*c+12=r^(k+2)*s ∨ r^(k+2)*s+12=a*b*c)
    (hphi : (a*b*c).totient+r^(k+2)*s=(r^(k+2)*s).totient+a*b*c)
    (hsigma : σ 1 (a*b*c)+r^(k+2)*s=σ 1 (r^(k+2)*s)+a*b*c) : False := by
  let u : ℕ := ∑ j ∈ Finset.range (k+1), r^j
  let v := r^(k+1)
  have hcop := ((Nat.coprime_primes hr hs).mpr hrs).pow_left (k+2)
  have hsm : σ 1 (r^(k+2)*s)=(r^(k+2)+v+u)*(s+1) := by
    have hs' : σ 1 s=s+1 := by simpa using sigma_one_apply_prime_pow (i:=1) hs
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,hs',sigma_one_apply_prime_pow hr,
      Finset.sum_range_succ,Finset.sum_range_succ]
    congr 1
    dsimp only [u,v]
    omega
  have htm : (r^(k+2)*s).totient=v*(r-1)*(s-1) := by
    rw [Nat.totient_mul hcop,Nat.totient_prime_pow_succ hr (k+1),Nat.totient_prime hs]
  obtain ⟨ht,hs'⟩ := triple_formulas ha hb hc hab.ne (hab.trans hbc).ne hbc.ne
  have hphi' : ((a*b*c).totient:ℚ)+(r:ℚ)^(k+2)*s=((r^(k+2)*s).totient:ℚ)+(a:ℚ)*b*c := by exact_mod_cast hphi
  have hsig' : (σ 1 (a*b*c):ℚ)+(r:ℚ)^(k+2)*s=(σ 1 (r^(k+2)*s):ℚ)+(a:ℚ)*b*c := by exact_mod_cast hsigma
  have hexp : (r:ℚ)^(k+2)=(r:ℚ)*v := by dsimp [v]; push_cast; rw [pow_succ (r:ℚ) (k+1)]; ring
  rw [ht,htm] at hphi'
  rw [hs',hsm] at hsig'
  push_cast [hr.one_lt.le,hs.one_lt.le] at hphi' hsig'
  rw [hexp] at hphi' hsig'
  have hsumQ : 2*((a:ℚ)+b+c)=(u:ℚ)*(s+1)+2*v := by linear_combination hphi'+hsig'
  have hpairQ : (a:ℚ)*b+(a:ℚ)*c+(b:ℚ)*c+1=(v:ℚ)*((r:ℚ)+s-1)+((a:ℚ)+b+c) := by
    linear_combination -hphi'
  have hsumZ : 2*((a:ℤ)+b+c)=(u:ℤ)*(s+1)+2*v := by exact_mod_cast hsumQ
  have hpairZ : (a:ℤ)*b+(a:ℤ)*c+(b:ℤ)*c+1=(v:ℤ)*((r:ℤ)+s-1)+((a:ℤ)+b+c) := by exact_mod_cast hpairQ
  have huv : (v:ℤ)=((r:ℤ)-1)*u+1 := by
    dsimp only [v,u]
    push_cast
    linarith only [geom_sum_mul (r:ℤ) (k+1)]
  have hv : (r:ℤ)^4 ≤ (v:ℤ) := by
    exact_mod_cast (Nat.pow_le_pow_right hr.pos (show 4 ≤ k+1 by omega) : r^4 ≤ v)
  have hu : (r:ℤ)^3 ≤ (u:ℤ) := by
    have h₁ := Nat.pow_le_pow_right hr.pos hk
    have h₂ : r^k ≤ u := Finset.single_le_sum (fun j _ => Nat.zero_le (r^j)) (Finset.mem_range.mpr (by omega))
    exact_mod_cast h₁.trans h₂
  have hrcase : (r:ℤ)=3 ∨ 7≤(r:ℤ) := by omega
  have hs3 := odd_prime_ge_three hs hos
  have hs5 : (r:ℤ)=3 → 5≤(s:ℤ) := by intro h; have := Nat.odd_iff.mp hos; omega
  have hab' : (a:ℤ)+2 ≤ b := by have := Nat.odd_iff.mp hoa; have := Nat.odd_iff.mp hob; omega
  have hmod : ((a:ℤ)+(b:ℤ))%2=0 := by have := Nat.odd_iff.mp hoa; have := Nat.odd_iff.mp hob; omega
  have hh (δ : ℤ) (hδ₁ : -12≤δ) (hδ₂ : δ≤12)
      (he : (a:ℤ)*b*c=(r:ℤ)*v*s+δ) : False :=
    large_exponent_cubic_core r s u v a b c δ hrcase (by exact_mod_cast hs3) hs5 hv hu huv
      (by exact_mod_cast odd_prime_ge_three ha hoa) hab' (by exact_mod_cast hbc.le) hmod hδ₁ hδ₂
      he hsumZ hpairZ
  have hPow : (r:ℤ)^(k+2)=(r:ℤ)*v := by dsimp [v]; rw [pow_succ (r:ℤ) (k+1)]; ring
  rcases hg with h | h
  · have htZ : (a:ℤ)*b*c+12=(r:ℤ)^(k+2)*s := by exact_mod_cast h
    rw [hPow] at htZ
    exact hh (-12) (by decide) (by decide) (by linear_combination htZ)
  · have htZ : (r:ℤ)^(k+2)*s+12=(a:ℤ)*b*c := by exact_mod_cast h
    rw [hPow] at htZ
    exact hh 12 (by decide) (by decide) htZ.symm

private theorem totient_eight_of_odd_three_bases {m : ℕ} (hm : Odd m) (hc : 3 ≤ m.primeFactors.card) :
    8 ∣ m.totient := by
  have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  have hh : 2^m.primeFactors.card ∣ m.totient := by
    rw [Nat.totient_eq_prod_factorization hm0,Finsupp.prod,Nat.support_factorization,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    obtain ⟨j,hj⟩ := (Nat.mem_primeFactors.mp hr).2.1
    have hodd := Nat.odd_iff.mp (Nat.odd_mul.mp (hj ▸ hm)).1
    exact dvd_mul_of_dvd_right (show 2 ∣ r-1 by omega) _
  exact (pow_dvd_pow 2 hc).trans hh

/-- Exclusion of the odd squarefree triple against all partners with at least six factors. -/
theorem no_squarefree_three_vs_at_least_six {n m : ℕ} (hn : n.primeFactorsList.length=3)
    (hns : Squarefree n) (hno : Odd n) (hm : 6 ≤ m.primeFactorsList.length)
    (hg : n+12=m ∨ m+12=n) (hphi : n.totient+m=m.totient+n)
    (hsigma : σ 1 n+m=σ 1 m+n) : False := by
  have hmo : Odd m := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hno; omega)
  have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp hmo; omega
  have hm243 : 243 ≤ m := odd_prime_count_lower hmo 5 (by omega)
  have hn0 := hns.ne_zero
  obtain ⟨a,b,c,hlist⟩ := List.length_eq_three.mp hn
  have hsize : n=a*b*c := by simpa [hlist,mul_assoc] using (Nat.prod_primeFactorsList hn0).symm
  have ha := Nat.prime_of_mem_primeFactorsList (n:=n) (p:=a) (by simp [hlist])
  have hb := Nat.prime_of_mem_primeFactorsList (n:=n) (p:=b) (by simp [hlist])
  have hc := Nat.prime_of_mem_primeFactorsList (n:=n) (p:=c) (by simp [hlist])
  have hnodup := hns.nodup_primeFactorsList
  rw [hlist] at hnodup
  have hab : a ≠ b := by have := (List.nodup_cons.mp hnodup).1; simp at this; tauto
  have hac : a ≠ c := by have := (List.nodup_cons.mp hnodup).1; simp at this; tauto
  have hbc : b ≠ c := by have := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1; simpa using this
  have hsrt := (Nat.primeFactorsList_sorted n).pairwise
  rw [hlist] at hsrt
  have hab' : a < b := lt_of_le_of_ne ((List.pairwise_cons.mp hsrt).1 _ (by simp)) hab
  have hbc' : b < c := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsrt).2).1 _ (by simp)) hbc
  have ⟨⟨hoa,hob⟩,hoc⟩ := Nat.odd_mul.mp (hsize ▸ hno) |>.imp Nat.odd_mul.mp id
  have hnc : 3 ≤ n.primeFactors.card := by
    rw [←Nat.toFinset_factors,List.toFinset_card_of_nodup hns.nodup_primeFactorsList,hn]
  have hn8 := totient_eight_of_odd_three_bases hno hnc
  have hm8 : ¬8 ∣ m.totient := by simp only [Nat.dvd_iff_mod_eq_zero] at hn8 ⊢; omega
  have hmC : m.primeFactors.card ≤ 2 := by
    by_contra! h
    exact hm8 (totient_eight_of_odd_three_bases hmo h)
  have hpos : 0 < m.primeFactors.card := by
    by_contra! h
    have hzero := Finset.card_eq_zero.mp (by omega : m.primeFactors.card=0)
    rcases Nat.primeFactors_eq_empty.mp hzero with h | h <;> simp [h] at hm
  rw [hsize] at hg hphi hsigma
  have hpw : ¬ (∀ r : ℕ, r.Prime → r ∣ m → r^2 ∣ m) := fun h =>
    no_odd_powerful_partner ha hb hc hoa hob hoc hab hac hbc hm243 hmo hg hphi hsigma h
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod,Nat.support_factorization] at hfac
  rcases (show m.primeFactors.card=1 ∨ m.primeFactors.card=2 by omega) with hone | htwo
  · obtain ⟨r,hrm⟩ := Finset.card_eq_one.mp hone
    have hr := Nat.prime_of_mem_primeFactors (show r∈m.primeFactors by simp [hrm])
    rw [hrm,Finset.prod_singleton] at hfac
    rw [←hfac,hr.primeFactorsList_pow,List.length_replicate] at hm
    apply hpw
    intro t ht htM
    rw [←hfac] at htM ⊢
    have htr : t=r := ((Nat.dvd_prime hr).mp (ht.dvd_of_dvd_pow htM)).resolve_left ht.ne_one
    subst t
    exact pow_dvd_pow r (by omega)
  · obtain ⟨r,s,hrs,hrsm⟩ := Finset.card_eq_two.mp htwo
    have hrm : r ∈ m.primeFactors := by simp [hrsm]
    have hsm : s ∈ m.primeFactors := by simp [hrsm]
    obtain ⟨hr,hrdvd,_⟩ := Nat.mem_primeFactors.mp hrm
    obtain ⟨hs,hsdvd,_⟩ := Nat.mem_primeFactors.mp hsm
    let e := m.factorization r
    let f := m.factorization s
    have he : 0<e := hr.factorization_pos_of_dvd hm0 hrdvd
    have hf : 0<f := hs.factorization_pos_of_dvd hm0 hsdvd
    rw [hrsm,Finset.prod_insert (by simpa using hrs),Finset.prod_singleton] at hfac
    change r^e*s^f=m at hfac
    have hel := omega_mul (pow_ne_zero e hr.ne_zero) (pow_ne_zero f hs.ne_zero)
    rw [hfac,hr.primeFactorsList_pow,hs.primeFactorsList_pow,List.length_replicate,List.length_replicate] at hel
    have hsingle : e=1 ∨ f=1 := by
      by_contra! h
      apply hpw
      intro t ht htM
      rw [←hfac] at htM ⊢
      rcases ht.dvd_mul.mp htM with h | h
      · have htR : t=r := ((Nat.dvd_prime hr).mp (ht.dvd_of_dvd_pow h)).resolve_left ht.ne_one
        subst t
        exact (pow_dvd_pow r (by omega : 2≤e)).trans (dvd_mul_right _ _)
      · have htS : t=s := ((Nat.dvd_prime hs).mp (ht.dvd_of_dvd_pow h)).resolve_left ht.ne_one
        subst t
        exact (pow_dvd_pow s (by omega : 2≤f)).trans (dvd_mul_left _ _)
    have hcase {r s e : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (he : 5≤e)
        (hmEq : r^e*s=m) : False := by
      have hro : Odd r := by
        have hd : r ∣ m := hmEq ▸ (dvd_pow_self r (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
        obtain ⟨w,hw⟩ := hd
        exact (Nat.odd_mul.mp (hw ▸ hmo)).1
      have hso : Odd s := (Nat.odd_mul.mp (hmEq ▸ hmo)).2
      have hrc : r%4=3 := by
        by_contra h
        have h4 : 4∣r-1 := by have := Nat.odd_iff.mp hro; omega
        have h2 : 2∣s-1 := by have := Nat.odd_iff.mp hso; omega
        apply hm8
        rw [←hmEq,Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left e),
          Nat.totient_prime_pow hr (by omega),Nat.totient_prime hs]
        exact mul_dvd_mul (dvd_mul_of_dvd_right h4 _) h2
      obtain ⟨k,hk⟩ : ∃ k, e=k+2 := ⟨e-2,by omega⟩
      rw [hk] at hmEq
      rw [←hmEq] at hg hphi hsigma
      exact no_three_distinct_vs_high_power ha hb hc hr hs hoa hob hso hab' hbc' hrs hrc (by omega) hg hphi hsigma
    rcases hsingle with he1 | hf1
    · rw [he1,pow_one,mul_comm] at hfac
      exact hcase hs hr hrs.symm (by omega) hfac
    · rw [hf1,pow_one] at hfac
      exact hcase hr hs hrs (by omega) hfac

end OeisA56777OddAtLeastSix
namespace A056777OddExactFive

open OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2
open Nat Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem odd_prime_factor {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hd : p∣n) : Odd p := by
  rcases hp.eq_two_or_odd' with rfl|h
  · have hm := Nat.odd_iff.mp hn
    omega
  · exact h

private theorem odd_square_mod_four {p : ℕ} (h : Odd p) : p^2%4=1 := by
  have hov := Nat.odd_iff.mp h
  have hres : p%4=1 ∨ p%4=3 := by omega
  rw [Nat.pow_mod]
  rcases hres with h|h <;> rw [h]

private theorem sigma_fifth_not_four_mod_eight {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hφ : (p^5).totient%8=4) : σ 1 (p^5)%8 ≠ 4 := by
  have hd : 4∣(p^5).totient := by omega
  have hφp : (p^5).totient=p^4*(p-1) := Nat.totient_prime_pow_succ hp 4
  rw [hφp] at hd
  have hc := (ho.coprime_two_left.pow_left 2).pow_right 4
  have hp4 : 4∣p-1 := hc.dvd_of_dvd_mul_left hd
  have hp1 : 1 ≤ p := hp.pos
  have hpplus : (p+1)%4=2 := by omega
  have hpp := odd_square_mod_four ho
  have hpiv : p^4%4=1 := by
    rw [show p^4=(p^2)^2 by ring,Nat.pow_mod, hpp]
  have hgeom : (p^4+p^2+1)%4=3 := by omega
  have hs : σ 1 (p^5)=(p+1)*(p^4+p^2+1) := by
    simp only [sigma_one_apply_prime_pow hp,Finset.sum_range_succ,Finset.sum_range_zero,
      pow_zero,pow_one,zero_add]
    ring
  have hs4 : σ 1 (p^5)%4=2 := by rw [hs,Nat.mul_mod,hpplus,hgeom]
  omega

private theorem odd_bases_mod_four {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hop : Odd p) (hoq : Odd q) (ha : 0<a) (hb : 0<b)
    (hnd : ¬8∣(p^a*q^b).totient) : p%4=3 ∧ q%4=3 := by
  have hoc := (((Nat.coprime_primes hp hq).mpr hne).pow_left a).pow_right b
  have hφ : (p^a*q^b).totient=(p^(a-1)*(p-1))*(q^(b-1)*(q-1)) := by
    rw [Nat.totient_mul hoc,Nat.totient_prime_pow hp ha,Nat.totient_prime_pow hq hb]
  have hp2 := Nat.odd_iff.mp hop
  have hq2 := Nat.odd_iff.mp hoq
  constructor
  · by_contra h
    have h4 : 4∣p-1 := by omega
    have h2 : 2∣q-1 := by omega
    exact hnd (hφ ▸ mul_dvd_mul (dvd_mul_of_dvd_right h4 _) (dvd_mul_of_dvd_right h2 _))
  · by_contra h
    have h2 : 2∣p-1 := by omega
    have h4 : 4∣q-1 := by omega
    exact hnd (hφ ▸ mul_dvd_mul (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h4 _))

private theorem cube_square_sigma_eight {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (h4 : p%4=3)
    (ho : Odd p) : 8∣σ 1 (p^3*q^2) := by
  have hc := (((Nat.coprime_primes hp hq).mpr hne).pow_left 3).pow_right 2
  have h : σ 1 (p^3)=(p+1)*(p^2+1) := by
    simp only [sigma_one_apply_prime_pow hp,Finset.sum_range_succ,Finset.sum_range_zero,
      pow_zero,pow_one,zero_add]
    ring
  have hpD : 4∣p+1 := by omega
  have hpD' : 2∣p^2+1 := by have := odd_square_mod_four ho; omega
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,h]
  exact dvd_mul_of_dvd_left (mul_dvd_mul hpD hpD') _

private theorem quintic_shape {m : ℕ}
    (hm : Odd m) (hlen : m.primeFactorsList.length=5)
    (hφ : m.totient%8=4) (hσ : σ 1 m%8=4) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%4=3 ∧ q%8=3 ∧ m=p^4*q := by
  have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  have hnd : ¬8∣m.totient := by omega
  have hcard : m.primeFactors.card ≤ 2 := by
    by_contra! h
    exact hnd ((pow_dvd_pow 2 h).trans (A056777OddFour.two_pow_card_dvd_totient hm))
  have hpos : 0 < m.primeFactors.card := by
    by_contra! h
    have he : m.primeFactors=∅ := Finset.card_eq_zero.mp (by omega)
    rcases Nat.primeFactors_eq_empty.mp he with rfl|rfl <;> simp at hlen
  have hprod := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod,Nat.support_factorization] at hprod
  rcases (show m.primeFactors.card=1 ∨ m.primeFactors.card=2 by omega) with h₁|h₂
  · obtain ⟨p,hpF⟩ := Finset.card_eq_one.mp h₁
    have hmem : p∈m.primeFactors := by simp [hpF]
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hop := odd_prime_factor hm hp (Nat.mem_primeFactors.mp hmem).2.1
    rw [hpF,Finset.prod_singleton] at hprod
    rw [← hprod,hp.primeFactorsList_pow,List.length_replicate] at hlen
    rw [hlen] at hprod
    rw [←hprod] at hφ hσ
    exact (sigma_fifth_not_four_mod_eight hp hop hφ hσ).elim
  · obtain ⟨p,q,hne,hpF⟩ := Finset.card_eq_two.mp h₂
    have hpm : p∈m.primeFactors := by simp [hpF]
    have hqm : q∈m.primeFactors := by simp [hpF]
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hq := Nat.prime_of_mem_primeFactors hqm
    have hop := odd_prime_factor hm hp (Nat.mem_primeFactors.mp hpm).2.1
    have hoq := odd_prime_factor hm hq (Nat.mem_primeFactors.mp hqm).2.1
    let a := m.factorization p
    let b := m.factorization q
    have ha : 0<a := hp.factorization_pos_of_dvd hm0 (Nat.mem_primeFactors.mp hpm).2.1
    have hb : 0<b := hq.factorization_pos_of_dvd hm0 (Nat.mem_primeFactors.mp hqm).2.1
    rw [hpF,Finset.prod_insert (by simpa using hne),Finset.prod_singleton] at hprod
    change p^a*q^b=m at hprod
    have hlen' := (Nat.perm_primeFactorsList_mul (pow_ne_zero a hp.ne_zero)
      (pow_ne_zero b hq.ne_zero)).length_eq
    rw [hprod,hlen,hp.primeFactorsList_pow,hq.primeFactorsList_pow,
      List.length_append,List.length_replicate,List.length_replicate] at hlen'
    have hnd' : ¬8∣(p^a*q^b).totient := by rw [hprod]; exact hnd
    obtain ⟨hp4,hq4⟩ := odd_bases_mod_four hp hq hne hop hoq ha hb hnd'
    have rcase : (a=4 ∧ b=1) ∨ (a=1 ∧ b=4) ∨ (a=3 ∧ b=2) ∨ (a=2 ∧ b=3) := by omega
    have residue_of_four_mul {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
        (hneq : u ≠ v) (hv4 : v%4=3) (he : u^4*v=m) : v%8=3 := by
      have hc := ((Nat.coprime_primes hu hv).mpr hneq).pow_left 4
      have hsigv : σ 1 v=v+1 := by simpa using sigma_one_apply_prime_pow (i:=1) hv
      by_contra hn
      have hvD : 8∣v+1 := by omega
      rw [←he,isMultiplicative_sigma.map_mul_of_coprime hc,hsigv] at hσ
      have hd := dvd_mul_of_dvd_right hvD (σ 1 (u^4))
      omega
    rcases rcase with ⟨ha',hb'⟩ | ⟨ha',hb'⟩ | ⟨ha',hb'⟩ | ⟨ha',hb'⟩ <;>
      rw [ha',hb'] at hprod
    · rw [pow_one] at hprod
      exact ⟨p,q,hp,hq,hne,hp4,residue_of_four_mul hp hq hne hq4 hprod,hprod.symm⟩
    · rw [pow_one,mul_comm] at hprod
      exact ⟨q,p,hq,hp,hne.symm,hq4,residue_of_four_mul hq hp hne.symm hp4 hprod,hprod.symm⟩
    · rw [←hprod] at hσ
      have hd := cube_square_sigma_eight hp hq hne hp4 hop
      omega
    · rw [mul_comm] at hprod
      rw [←hprod] at hσ
      have hd := cube_square_sigma_eight hq hp hne.symm hq4 hoq
      omega

/-- An odd squarefree three-factor endpoint can only be paired with an odd p⁴q
endpoint on the five-factor side. The two jump equalities impose the displayed
residues on the repeated prime and the other prime. -/
private theorem remaining_odd_squarefree_three_five {n m : ℕ}
    (hn : n.primeFactorsList.length=3) (hm : m.primeFactorsList.length=5)
    (hs : Squarefree n) (ho : Odd n)
    (hgap : n+12=m ∨ m+12=n)
    (hφ : n.totient+m=m.totient+n) (hσ : σ 1 n+m=σ 1 m+n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%4=3 ∧ q%8=3 ∧ m=p^4*q := by
  have hom : Odd m := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega)
  have hncard : 3 ≤ n.primeFactors.card := by
    rw [← Nat.toFinset_factors,List.toFinset_card_of_nodup hs.nodup_primeFactorsList,hn]
  have hdφ : 8∣n.totient := (pow_dvd_pow 2 hncard).trans
    (A056777OddFour.two_pow_card_dvd_totient ho)
  have hfilt : (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p))=n.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have ⟨hpp,hpd,hzero⟩ := Nat.mem_primeFactors.mp hp
    have ho' := odd_prime_factor ho hpp hpd
    have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬Odd 2) ho'
    have hpos := hpp.factorization_pos_of_dvd hzero hpd
    have hle := hs.natFactorization_le_one p
    have h1 : n.factorization p=1 := by omega
    exact ⟨hp2,h1 ▸ (by decide : Odd 1)⟩
  have hd := A056777Squarefree.two_pow_card_odd_exponents_dvd_sigma hs.ne_zero
  rw [hfilt] at hd
  have hdσ : 8∣σ 1 n := (pow_dvd_pow 2 hncard).trans hd
  exact quintic_shape hom hm (by omega) (by omega)

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p=p+1 := by
  simpa using sigma_one_apply_prime_pow (i:=1) hp

private theorem triple_formulas {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a*b*c).totient+(a*b+a*c+b*c)+1=a*b*c+(a+b+c) ∧
      σ 1 (a*b*c)+(a*b*c).totient=2*(a*b*c)+2*(a+b+c) := by
  have h₁ := (Nat.coprime_primes ha hb).mpr hab
  have h₂ := ((Nat.coprime_primes ha hc).mpr hac).mul_left ((Nat.coprime_primes hb hc).mpr hbc)
  rw [Nat.totient_mul h₂,Nat.totient_mul h₁,Nat.totient_prime ha,Nat.totient_prime hb,
    Nat.totient_prime hc,isMultiplicative_sigma.map_mul_of_coprime h₂,
    isMultiplicative_sigma.map_mul_of_coprime h₁,sigma_prime ha,sigma_prime hb,sigma_prime hc]
  have ha1 := ha.pos
  have hb1 := hb.pos
  have hc1 := hc.pos
  zify [ha1,hb1,hc1]
  constructor <;> ring

private theorem fourth_times_prime_formulas {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (p^4*q).totient+p^3*(p+q-1)=p^4*q ∧
      σ 1 (p^4*q)+(p^4*q).totient=2*(p^4*q)+(p^2+p+1)*(q+1)+2*p^3 := by
  have hc := ((Nat.coprime_primes hp hq).mpr hpq).pow_left 4
  have hsig : σ 1 (p^4)=1+p+p^2+p^3+p^4 := by
    simp only [sigma_one_apply_prime_pow hp,Finset.sum_range_succ,Finset.sum_range_zero,
      pow_zero,pow_one,zero_add]
  rw [Nat.totient_mul hc,show (p^4).totient=p^3*(p-1) from Nat.totient_prime_pow_succ hp 3,
    Nat.totient_prime hq,isMultiplicative_sigma.map_mul_of_coprime hc,hsig,sigma_prime hq]
  have hp1 := hp.pos
  have hq1 := hq.pos
  have hpq1 : 1 ≤ p+q := by omega
  zify [hp1,hq1,hpq1]
  constructor <;> ring

private def twiceSum (p q : ℤ) : ℤ := (p^2+p+1)*(q+1)+2*p^3
private def twicePairSum (p q : ℤ) : ℤ := 2*p^3*(p+q-1)+twiceSum p q-2

private def scaledDiscriminant (p q D : ℤ) : ℤ :=
  let L := twiceSum p q
  let M := twicePairSum p q
  let Z := p^4*q+D
  16*L^2*M^2-128*M^3-128*L^3*Z-6912*Z^2+1152*L*M*Z

private theorem negative_cubic_plus (p q : ℤ) (hp : 4 ≤ p) (hq : p ≤ 2*q) :
    scaledDiscriminant p q (12) < 0 := by
  let U := p-4
  let V := 2*q-p
  have hU : 0 ≤ U := by dsimp [U]; omega
  have hV : 0 ≤ V := by dsimp [V]; omega
  let c0 : ℤ := 45450586608+U*(151269655936+U*(237320663240+U*(231465309744+U*(156079495591+U*(76680177212+U*(28220821398+U*(7886565180+U*(1679079177+U*(270726024+U*(32515910+U*(2819452+U*(166767+U*(6020+U*(100))))))))))))))
  let c1 : ℤ := 58430090880+U*(186815798768+U*(275986987392+U*(249166894932+U*(153250173200+U*(67766232432+U*(22154623152+U*(5420113236+U*(992076744+U*(134155248+U*(13025848+U*(859860+U*(34584+U*(640)))))))))))))
  let c2 : ℤ := 8711949896+U*(25465819824+U*(34106887762+U*(27658865496+U*(15119219492+U*(5867108552+U*(1656955142+U*(343082072+U*(51683492+U*(5523792+U*(397538+U*(17296+U*(344))))))))))))
  let c3 : ℤ := 476170592+U*(1250465508+U*(1491138928+U*(1065569808+U*(506973776+U*(168622804+U*(40009560+U*(6772528+U*(801544+U*(63172+U*(2984+U*(64)))))))))))
  let c4 : ℤ := 9175887+U*(21161196+U*(21952614+U*(13495932+U*(5446985+U*(1508544+U*(290422+U*(38388+U*(3335+U*(172+U*(4))))))))))
  have hpos : 0 < c0+V*(c1+V*(c2+V*(c3+V*(c4)))) := by dsimp [c0, c1, c2, c3, c4]; positivity
  have he : -scaledDiscriminant p q (12) = c0+V*(c1+V*(c2+V*(c3+V*(c4)))) := by
    dsimp [scaledDiscriminant, twiceSum, twicePairSum, U, V, c0, c1, c2, c3, c4]
    ring
  rw [←he] at hpos
  exact neg_pos.mp hpos

private theorem negative_cubic_minus (p q : ℤ) (hp : 4 ≤ p) (hq : p ≤ 2*q) :
    scaledDiscriminant p q (-12) < 0 := by
  let U := p-4
  let V := 2*q-p
  have hU : 0 ≤ U := by dsimp [U]; omega
  have hV : 0 ≤ V := by dsimp [V]; omega
  let c0 : ℤ := 28253174256+U*(113486935936+U*(200507752136+U*(210590123952+U*(148488609319+U*(74845082684+U*(27925988886+U*(7856221500+U*(1677264777+U*(270678024+U*(32515910+U*(2819452+U*(166767+U*(6020+U*(100))))))))))))))
  let c1 : ℤ := 55491509376+U*(181214714864+U*(271321109760+U*(246949079508+U*(152592613904+U*(67641780720+U*(22139948976+U*(5419128276+U*(992047944+U*(134155248+U*(13025848+U*(859860+U*(34584+U*(640)))))))))))))
  let c2 : ℤ := 8539509320+U*(25188341040+U*(33915677650+U*(27585708888+U*(15102436004+U*(5864799944+U*(1656778886+U*(343076312+U*(51683492+U*(5523792+U*(397538+U*(17296+U*(344))))))))))))
  let c3 : ℤ := 472614368+U*(1245893220+U*(1488671344+U*(1064854416+U*(506856272+U*(168612436+U*(40009176+U*(6772528+U*(801544+U*(63172+U*(2984+U*(64)))))))))))
  let c4 : ℤ := 9175887+U*(21161196+U*(21952614+U*(13495932+U*(5446985+U*(1508544+U*(290422+U*(38388+U*(3335+U*(172+U*(4))))))))))
  have hpos : 0 < c0+V*(c1+V*(c2+V*(c3+V*(c4)))) := by dsimp [c0, c1, c2, c3, c4]; positivity
  have he : -scaledDiscriminant p q (-12) = c0+V*(c1+V*(c2+V*(c3+V*(c4)))) := by
    dsimp [scaledDiscriminant, twiceSum, twicePairSum, U, V, c0, c1, c2, c3, c4]
    ring
  rw [←he] at hpos
  exact neg_pos.mp hpos

private theorem discriminant_nonnegative (p q a b c D : ℤ)
    (hL : 2*(a+b+c)=twiceSum p q) (hM : 2*(a*b+a*c+b*c)=twicePairSum p q)
    (hZ : a*b*c=p^4*q+D) :
    0 ≤ scaledDiscriminant p q D := by
  unfold scaledDiscriminant
  dsimp only
  rw [←hL,←hM,←hZ]
  have he :
      16*(2*(a+b+c))^2*(2*(a*b+a*c+b*c))^2-128*(2*(a*b+a*c+b*c))^3-
      128*(2*(a+b+c))^3*(a*b*c)-6912*(a*b*c)^2+
      1152*(2*(a+b+c))*(2*(a*b+a*c+b*c))*(a*b*c) =
      256*(a-b)^2*(a-c)^2*(b-c)^2 := by ring
  rw [he]
  positivity

private theorem second_newton (a b c : ℤ) :
    3*(a+b+c)*(a*b*c) ≤ (a*b+a*c+b*c)^2 := by
  nlinarith only [sq_nonneg (a*b-a*c),sq_nonneg (a*b-b*c),sq_nonneg (a*c-b*c)]

private theorem no_repeated_base_three (q a b c D : ℤ)
    (hq : 11 ≤ q) (hD : D=12∨D=-12)
    (hL : 2*(a+b+c)=twiceSum 3 q) (hM : 2*(a*b+a*c+b*c)=twicePairSum 3 q)
    (hZ : a*b*c=3^4*q+D) : False := by
  have hn := second_newton a b c
  have hmargin : 0 < 4*(3*(a+b+c)*(a*b*c)-(a*b+a*c+b*c)^2) := by
    have hq2 : 121 ≤ q^2 := by
      have h := mul_nonneg (show 0 ≤ q-11 by omega) (show 0 ≤ q+11 by omega)
      nlinarith only [h]
    have hL' := congrArg (fun x : ℤ => (3^4*q+D)*x) hL
    have hM' := congrArg (fun x : ℤ => x^2) hM
    have he : 4*(3*(a+b+c)*(a*b*c)-(a*b+a*c+b*c)^2) =
        6*twiceSum 3 q*(3^4*q+D)-(twicePairSum 3 q)^2 := by
      rw [hZ]
      linear_combination 6*hL'-hM'
    rw [he]
    dsimp [twicePairSum,twiceSum]
    rcases hD with rfl|rfl <;> nlinarith only [hq,hq2]
  nlinarith only [hn,hmargin]

private theorem no_unrepeated_base_three {p a b c : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hp : 3 ≤ p)
    (hgap : p^4*3+12=a*b*c ∨ a*b*c+12=p^4*3)
    (hL : 2*(a+b+c)=(p^2+p+1)*(3+1)+2*p^3)
    (hM : a*b+a*c+b*c+1=p^3*(p+3-1)+(a+b+c)) : False := by
  have hdiv : 3∣a*b*c := by omega
  simp only [Nat.prime_three.dvd_mul] at hdiv
  have hex {x : ℕ} (hx : x.Prime) (hh : 3∣x) : x=3 := by
    rcases (Nat.dvd_prime hx).mp hh with h|h
    · omega
    · exact h.symm
  have hP : 1 ≤ p+3 := by omega
  have hp2 : 9 ≤ p^2 := Nat.pow_le_pow_left hp 2
  rcases hdiv with (h|h)|h
  · obtain rfl := hex ha h
    zify [hP] at hgap hL hM hp hp2
    rcases hgap with hg|hg <;> nlinarith only [hg,hL,hM,hp,hp2]
  · obtain rfl := hex hb h
    zify [hP] at hgap hL hM hp hp2
    rcases hgap with hg|hg <;> nlinarith only [hg,hL,hM,hp,hp2]
  · obtain rfl := hex hc h
    zify [hP] at hgap hL hM hp hp2
    rcases hgap with hg|hg <;> nlinarith only [hg,hL,hM,hp,hp2]

private theorem fourth_power_cubic_core (r s a b c δ : ℤ)
    (hr : 23≤r) (hs : 11 ≤ s) (hrs : 2*s<r) (hso : s%2=1)
    (ha : 3≤a) (hab : a+2≤b) (hbc : b≤c) (hao : a%2=1) (hbo : b%2=1)
    (hgap₁ : -12≤δ) (hgap₂ : δ≤12)
    (hprod : a*b*c=r^4*s+δ)
    (hsum : 2*(a+b+c)=(r^2+r+1)*(s+1)+2*r^3)
    (hpair : a*b+a*c+b*c+1=r^3*(r+s-1)+(a+b+c)) : False := by
  let L := a+b+c
  let z := a+b
  let w := a*b
  have hL : 0<L := by dsimp [L]; omega
  have hz : 8≤z := by dsimp [z]; omega
  have hz0 : 0≤z := by omega
  have hw0 : 0≤w := mul_nonneg (by omega : 0≤a) (by omega : 0≤b)
  have hzEven : z%2=0 := by dsimp [z]; omega
  have hwOdd : w%2=1 := by dsimp [w]; rw [Int.mul_emod,hao,hbo]; decide
  have hr2 : 529≤r^2 := by
    have hh := pow_le_pow_left₀ (by decide : (0:ℤ)≤23) hr 2
    norm_num at hh
    exact hh
  change 2*L=(r^2+r+1)*(s+1)+2*r^3 at hsum
  have hLlow : r^3≤L := by
    have h := mul_nonneg (show 0≤r^2+r+1 by nlinarith only [sq_nonneg r,hr]) (show 0 ≤ s+1 by omega)
    nlinarith only [hsum,h]
  have hLhigh : 3*L≤4*r^3 := by
    have h := mul_le_mul_of_nonneg_right (show 2*(s+1)≤r+1 by omega)
      (show 0≤r^2+r+1 by nlinarith only [sq_nonneg r,hr])
    have h₁ := mul_nonneg (show 0≤r-23 by omega) (show 0≤r^2 by positivity)
    have h₂ := mul_nonneg (show 0≤r-23 by omega) (show 0≤r by omega)
    nlinarith only [h,h₁,h₂,hr,hsum]
  have hsl : 4*(s+1)≤L := by
    have h := mul_nonneg (show 0≤r^2+r+1-8 by nlinarith only [sq_nonneg r,hr]) (show 0 ≤ s+1 by omega)
    nlinarith only [hsum,h,show 0≤r^3 by positivity]
  have hVL : r^3*(r+s-1)=(2*r-2)*L-r^4+s+1 := by
    linear_combination -(r-1)*hsum
  have hbound : 4*(r^3*(r+s-1))≤(8*r-7)*L := by
    nlinarith only [hVL,hsl,show 0≤r^4 by positivity]
  have hT : 4*(a*b+a*c+b*c)<(8*r-3)*L := by nlinarith only [hbound,hpair]
  have hzc : L*z≤3*(a*b+a*c+b*c) := by
    have hh := mul_nonneg (show 0≤3*c-L by dsimp [L]; omega) hz0
    dsimp [L,z,w] at hh hw0 ⊢
    nlinarith only [hh,hw0]
  have hzpre : z≤6*r := by
    have h₁ := mul_lt_mul_of_pos_left hT (by decide : (0:ℤ)<3)
    have h₂ := mul_le_mul_of_nonneg_left hzc (by decide : (0:ℤ)≤4)
    have hm : (4*z)*L < (24*r)*L := by nlinarith only [h₁,h₂,hL]
    have hh := lt_of_mul_lt_mul_right hm hL.le
    omega
  have heq : L*(z-1)=r^3*(r+s-1)+z^2-w-1 := by
    dsimp [L,z,w] at hpair ⊢
    linear_combination hpair
  have hzsmall : 3*z≤4*r := by
    have hSq := pow_le_pow_left₀ hz0 hzpre 2
    have h₁ := mul_le_mul_of_nonneg_left hLhigh (show 0≤r by omega)
    have h₂ := mul_le_mul_of_nonneg_left hLlow (show 0≤r by omega)
    have h₃ := mul_le_mul_of_nonneg_right hr2 (sq_nonneg r)
    have hs' : 12*s≤6*r^2 := by nlinarith only [hrs,mul_nonneg (show 0≤r-1 by omega) (show 0≤r by omega)]
    have hErr : 12*(s+z^2)≤r*L := by nlinarith only [hSq,h₂,h₃,hs']
    have hh : L*(3*z)≤L*(4*r) := by nlinarith only [hL,heq,hVL,h₁,hErr,hw0]
    exact le_of_mul_le_mul_left hh hL
  have hzlarge : r+1≤z := by
    have hrvl : (r-1)*L<r^3*(r+s-1) := by
      have hh := mul_pos (show 0<r^3 by positivity) (show 0 < s-1 by omega)
      nlinarith only [hVL,(mul_nonneg (show 0≤r^2+r+1 by positivity) (show 0 ≤ s+1 by omega)),
        hsum, hh,show 0 ≤ s+1 by omega]
    have hw : 4*w≤z^2 := by dsimp [w,z]; nlinarith only [sq_nonneg (a-b)]
    have hzsq := pow_le_pow_left₀ (by decide : (0:ℤ)≤8) hz 2
    have hmul : L*r<L*z := by nlinarith only [heq,hrvl,hw,hzsq,hw0]
    have hh := lt_of_mul_lt_mul_left hmul hL.le
    omega
  let E := w-(2*r-1)*z+2*r^2-2*r+1
  have hLW : L*w=r^4*s+δ+z*w := by dsimp [L,z,w]; linear_combination hprod
  have hE : L*E=(z+2*r-1)*w-(2*r-1)*z^2+(2*r-1)+δ-(r-1)*(s+1) := by
    dsimp [E]
    linear_combination hLW-(2*r-1)*heq-(r-1)*hVL
  have hElo : -4*L<L*E := by
    have hSq := pow_le_pow_left₀ (by positivity : 0≤3*z) hzsmall 2
    have hh := mul_le_mul_of_nonneg_left hSq (show 0≤2*r-1 by omega)
    have h₁ := mul_le_mul_of_nonneg_left (show s+1≤r by omega) (show 0≤r-1 by omega)
    have h₂ := mul_nonneg (show 0≤z+2*r-1 by omega) hw0
    have h₃ := mul_nonneg (show 0≤r-23 by omega) (sq_nonneg r)
    nlinarith only [hh,hE,hLlow,h₁,h₂,h₃,hgap₁,hr2,hr]
  have hEhi : L*E<0 := by
    have hw : 4*w≤z^2 := by dsimp [w,z]; nlinarith only [sq_nonneg (a-b)]
    have hh : z+2*r-1≤2*(2*r-1) := by omega
    have hp := mul_le_mul_of_nonneg_right hh hw0
    have hq := mul_le_mul_of_nonneg_left hw (show 0≤2*r-1 by omega)
    have hSq := pow_le_pow_left₀ (by decide : (0:ℤ)≤8) hz 2
    have hm := mul_le_mul_of_nonneg_left hSq (show 0≤2*r-1 by omega)
    have hn := mul_nonneg (show 0≤r-1 by omega) (show 0 ≤ s+1 by omega)
    nlinarith only [hE,hp,hq,hm,hn,hgap₂,hr]
  have hEpar : E%2=0 := by
    have hm : ((2*r-1)*z)%2=0 := by rw [Int.mul_emod,hzEven]; simp
    dsimp [E]
    omega
  have hEeq : E = -2 := by
    have h₁ : -4 < E := lt_of_mul_lt_mul_left (by linarith : L*(-4)<L*E) hL.le
    have h₂ : E < 0 := lt_of_mul_lt_mul_left (by simpa using hEhi : L*E<L*0) hL.le
    omega
  let H := 2*r-s-2*z-7
  let R := (2*r+2)*z+6*r-2*s-4-δ
  have hfinal : r^2*H+R=0 := by
    have hh : L*E=-2*L := by rw [hEeq]; ring
    dsimp [E] at hEeq
    dsimp [H,R]
    linear_combination hE-hh+hsum+(z+2*r-1)*hEeq
  have hH : H%2=0 := by dsimp [H]; omega
  have hRlo : 2*r^2<R := by
    have hh := mul_le_mul_of_nonneg_left hzlarge (show 0≤2*r+2 by omega)
    dsimp [R]
    nlinarith only [hh,hrs,hgap₂,hr]
  have hRhi : R<4*r^2 := by
    have hh := mul_le_mul_of_nonneg_left hzsmall (show 0≤2*r+2 by omega)
    have hp := mul_nonneg (show 0≤r-23 by omega) (show 0≤r by omega)
    dsimp [R]
    nlinarith only [hh,hp,hs,hgap₁,hr]
  have h₁ : -4<H := by
    apply lt_of_mul_lt_mul_left (a:=r^2) _ (sq_nonneg r)
    nlinarith only [hfinal,hRhi]
  have h₂ : H < -2 := by
    apply lt_of_mul_lt_mul_left (a:=r^2) _ (sq_nonneg r)
    nlinarith only [hfinal,hRlo]
  omega

/-- In addition to its forced p⁴q shape, the quintic endpoint must have q ≥ 11
and the repeated prime strictly larger than 2q. The cubic equations then give a contradiction. -/
private theorem no_three_distinct_vs_fourth_power {a b c p q : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hoa : Odd a) (hob : Odd b) (hab : a < b) (hbc : b < c)
    (hp4 : p % 4 = 3) (hq8 : q % 8 = 3)
    (hgap : a*b*c+12=p^4*q ∨ p^4*q+12=a*b*c)
    (hL : 2*(a+b+c)=(p^2+p+1)*(q+1)+2*p^3)
    (hM : a*b+a*c+b*c+1=p^3*(p+q-1)+(a+b+c)) : False := by
  have hgap' := hgap.symm
  have hp3 : 3 ≤ p := by omega
  have hq3 : q ≠ 3 := by
    rintro rfl
    exact no_unrepeated_base_three ha hb hc hp3 hgap' hL hM
  have hq11 : 11 ≤ q := by omega
  let D : ℤ := (a:ℤ)*b*c-(p:ℤ)^4*q
  have hD : D=12∨D=-12 := by zify at hgap'; dsimp [D]; omega
  have hpq1 : 1 ≤ p+q := by omega
  zify [hpq1] at hL hM
  have hL' : 2*((a:ℤ)+b+c)=twiceSum p q := hL
  have hM' : 2*((a:ℤ)*b+(a:ℤ)*c+(b:ℤ)*c)=twicePairSum p q := by
    dsimp [twicePairSum,twiceSum]
    linarith only [hL,hM]
  have hZ : (a:ℤ)*b*c=(p:ℤ)^4*q+D := by dsimp [D]; ring
  have hp' : p ≠ 3 := by
    rintro rfl
    exact no_repeated_base_three q a b c D (by exact_mod_cast hq11) hD hL' hM' hZ
  have hpZ : (4:ℤ) ≤ p := by
    exact_mod_cast (show 4 ≤ p by omega)
  have hqP : 2*q<p := by
    by_contra! h
    have hqZ : (p:ℤ) ≤ 2*q := by exact_mod_cast h
    have hnn := discriminant_nonnegative p q a b c D hL' hM' hZ
    rcases hD with hd|hd
    · rw [hd] at hnn
      exact (not_lt_of_ge hnn) (negative_cubic_plus p q hpZ hqZ)
    · rw [hd] at hnn
      exact (not_lt_of_ge hnn) (negative_cubic_minus p q hpZ hqZ)
  have hqOdd : q % 2 = 1 := by omega
  have haOdd := Nat.odd_iff.mp hoa
  have hbOdd := Nat.odd_iff.mp hob
  have ha3 := ha.two_le
  exact fourth_power_cubic_core p q a b c D (by omega) (by exact_mod_cast hq11)
    (by exact_mod_cast hqP) (by omega) (by omega) (by omega)
    (by exact_mod_cast hbc.le) (by omega) (by omega) (by omega) (by omega) hZ hL hM

/-- An odd squarefree three-factor endpoint has no partner with exactly five prime factors,
counted with multiplicity, in either direction of the prescribed gap. -/
theorem odd_squarefree_exact_five {n m : ℕ}
    (hn : n.primeFactorsList.length = 3) (hm : m.primeFactorsList.length = 5)
    (hs : Squarefree n) (ho : Odd n) (gap : n + 12 = m ∨ m + 12 = n)
    (hphi : n.totient + m = m.totient + n) (hsig : σ 1 n + m = σ 1 m + n) : False := by
  obtain ⟨p,q,hp,hq,hpq,hp4,hq8,hm'⟩ := remaining_odd_squarefree_three_five hn hm hs ho gap hphi hsig
  have hn0 := hs.ne_zero
  obtain ⟨a,b,c,hlist⟩ := List.length_eq_three.mp hn
  have hsize : n=a*b*c := by simpa [hlist,mul_assoc] using (Nat.prod_primeFactorsList hn0).symm
  have ha := Nat.prime_of_mem_primeFactorsList (n:=n) (p:=a) (by simp [hlist])
  have hb := Nat.prime_of_mem_primeFactorsList (n:=n) (p:=b) (by simp [hlist])
  have hc := Nat.prime_of_mem_primeFactorsList (n:=n) (p:=c) (by simp [hlist])
  have hnodup := hs.nodup_primeFactorsList
  rw [hlist] at hnodup
  have hab : a ≠ b := by have := (List.nodup_cons.mp hnodup).1; simp at this; tauto
  have hbc : b ≠ c := by have := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1; simpa using this
  have hsrt := (Nat.primeFactorsList_sorted n).pairwise
  rw [hlist] at hsrt
  have hab' : a < b := lt_of_le_of_ne ((List.pairwise_cons.mp hsrt).1 _ (by simp)) hab
  have hbc' : b < c := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsrt).2).1 _ (by simp)) hbc
  have ⟨⟨hoa,hob⟩,_⟩ := Nat.odd_mul.mp (hsize ▸ ho) |>.imp Nat.odd_mul.mp id
  rw [hsize, hm'] at gap hphi hsig
  have ⟨hF, hK⟩ := fourth_times_prime_formulas hp hq hpq
  have ⟨hF', hK'⟩ := triple_formulas ha hb hc hab (hab'.trans hbc').ne hbc
  have hL : 2*(a+b+c)=(p^2+p+1)*(q+1)+2*p^3 := by omega
  have hM : a*b+a*c+b*c+1=p^3*(p+q-1)+(a+b+c) := by omega
  exact no_three_distinct_vs_fourth_power ha hb hc hoa hob hab' hbc' hp4 hq8 gap hL hM

end A056777OddExactFive
open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace A056777SquarefreeEndpoint

private theorem squarefree_triple_cases {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : Squarefree (p*q*r)) : Odd (p*q*r) ∨
    ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ Odd s ∧ Odd t ∧ s ≠ t ∧ p*q*r = 2*(s*t) := by
  have distinct {s t u : ℕ} (hsf : Squarefree (s*t*u)) (h : s.Prime) : s ≠ t := by
    rintro rfl
    exact Nat.squarefree_iff_prime_squarefree.mp hsf s h (dvd_mul_right _ _)
  have hpq := distinct hs hp
  have hpr := distinct (s := p) (t := r) (u := q) (by simpa [mul_comm, mul_left_comm, mul_assoc] using hs) hp
  have hqr := distinct (s := q) (t := r) (u := p) (by simpa [mul_comm, mul_left_comm, mul_assoc] using hs) hq
  rcases hp.eq_two_or_odd with rfl | hpO
  · right
    exact ⟨q, r, hq, hr, Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hpq.symm),
      Nat.odd_iff.mpr (hr.eq_two_or_odd.resolve_left hpr.symm), hqr, mul_assoc ..⟩
  rcases hq.eq_two_or_odd with rfl | hqO
  · right
    exact ⟨p, r, hp, hr, Nat.odd_iff.mpr hpO, Nat.odd_iff.mpr (hr.eq_two_or_odd.resolve_left hqr.symm),
      hpr, by ring⟩
  rcases hr.eq_two_or_odd with rfl | hrO
  · exact Or.inr ⟨p, q, hp, hq, Nat.odd_iff.mpr hpO, Nat.odd_iff.mpr hqO, hpq, by ring⟩
  · exact Or.inl (((Nat.odd_iff.mpr hpO).mul (Nat.odd_iff.mpr hqO)).mul (Nat.odd_iff.mpr hrO))

private theorem squarefree_endpoint
    (evenCase : ∀ {s t m : ℕ}, s.Prime → t.Prime → Odd s → Odd t → s ≠ t →
      5 ≤ m.primeFactorsList.length → (2*(s*t)+12=m ∨ m+12=2*(s*t)) →
      (2*(s*t)).totient+m=m.totient+2*(s*t) → σ 1 (2*(s*t))+m=σ 1 m+2*(s*t) → False)
    (fiveCase : ∀ {n m : ℕ}, n.primeFactorsList.length=3 → m.primeFactorsList.length=5 →
      Squarefree n → Odd n → (n+12=m ∨ m+12=n) → n.totient+m=m.totient+n →
      σ 1 n+m=σ 1 m+n → False)
    (sixCase : ∀ {n m : ℕ}, n.primeFactorsList.length=3 → Squarefree n → Odd n →
      6 ≤ m.primeFactorsList.length → (n+12=m ∨ m+12=n) → n.totient+m=m.totient+n →
      σ 1 n+m=σ 1 m+n → False) : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2.H3 := by
  have exclude {n m p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hn : n=p*q*r)
      (hs : Squarefree n) (hm : 5 ≤ m.primeFactorsList.length) (gap : n+12=m ∨ m+12=n)
      (hphi : n.totient+m=m.totient+n) (hsig : σ 1 n+m=σ 1 m+n) : False := by
    subst n
    rcases squarefree_triple_cases hp hq hr hs with hOdd | ⟨s,t,hs',ht,hos,hot,hst,he⟩
    · have hlen {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : (a*b).primeFactorsList.length =
          a.primeFactorsList.length + b.primeFactorsList.length := by
        simpa using (Nat.perm_primeFactorsList_mul ha hb).length_eq
      have hthree : (p*q*r).primeFactorsList.length=3 := by
        simp [hlen, hp.ne_zero, hq.ne_zero, hr.ne_zero, Nat.primeFactorsList_prime, hp, hq, hr]
      by_cases hfive : m.primeFactorsList.length=5
      · exact fiveCase hthree hfive hs hOdd gap hphi hsig
      · exact sixCase hthree hs hOdd (by omega) gap hphi hsig
    · rw [he] at gap hphi hsig
      exact evenCase hs' ht hos hot hst hm gap hphi hsig
  intro a b hgap hphi hsig hshape
  rcases hshape with ⟨p,q,r,hp,hq,hr,hn,hs,_,hm⟩ | ⟨p,q,r,hp,hq,hr,hn,hs,_,hm⟩
  · exact exclude hp hq hr hn hs hm (Or.inl hgap.symm) (by omega) (by omega)
  · exact exclude hp hq hr hn hs hm (Or.inr hgap.symm) (by omega) (by omega)

end A056777SquarefreeEndpoint

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2.H3 :=
  A056777SquarefreeEndpoint.squarefree_endpoint
    OeisA56777OddAtLeastSix.no_two_distinct_primes_times_two_partner
    A056777OddExactFive.odd_squarefree_exact_five
    OeisA56777OddAtLeastSix.no_squarefree_three_vs_at_least_six
