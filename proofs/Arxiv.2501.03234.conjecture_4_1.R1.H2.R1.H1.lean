import OMAReductions.R_Arxiv_2501_03234_conjecture_4_1_R1_H2_R1
import Mathlib

-- Step Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.H1: hypothesis H1 of reduction Arxiv.2501.03234.conjecture_4_1.R1.H2.R1
-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/270323
-- Credit: @connoranderson for the short inverse criterion.

/-!
# Short odd inverse pairs at every large prime

If no pair exists, every short odd modulus gives an even inverse of p.
The divisors of 105 force one of M = p+1 and M = 2p−1 to be divisible by 105.
Use two opposite auxiliary multipliers to lift divisibility by an odd factor q.
The two lift digits are even and sum to zero modulo q, so both vanish.
In this way M acquires factors 11 and 13 and large powers of 3 and 5.
Their product exceeds 2p. No primality condition on 2p+1 is needed.
-/

namespace ThetaShortPair

/-- Turn an odd inverse of p at the small modulus into a pair at p. -/
theorem witness {p a y : ℕ} (hp : Odd p) (ha : Odd a) (h : 1 < a) (hs : a^2 ≤ 2*p)
    (hy : y < a) (he : p*y%a = 1) (ho : Odd y) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ a < b ∧ b < p ∧ a^2 ≤ 2*p+1 ∧ a*b%p=1 := by
  let t := p*y/a
  have e : a*t+1 = p*y := by
    have := Nat.div_add_mod (p*y) a
    rwa [he] at this
  have ht : t < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left hy hp.pos)
  have ht0 : 0 < t := by
    by_contra! hn
    have h₁ : 1 < p := by nlinarith
    have h₂ : p ≤ p*y := Nat.le_mul_of_pos_right _ ho.pos
    rw [show t = 0 from Nat.eq_zero_of_le_zero hn, mul_zero] at e
    omega
  have heven : Even t := by
    have hodd := hp.mul ho
    rw [← e] at hodd
    rw [Nat.odd_iff, Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp ha, one_mul] at hodd
    rw [Nat.even_iff]
    omega
  have gap : y+2 ≤ a := by
    have := Nat.odd_iff.mp ha
    have := Nat.odd_iff.mp ho
    omega
  have high : a < p-t := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left p gap, Nat.mul_le_mul_left a (show p ≤ a+t by omega)]
  refine ⟨a,p-t,ha,?_,high,by omega,by omega,?_⟩
  · rw [Nat.odd_iff]
    have := Nat.odd_iff.mp hp
    have := Nat.even_iff.mp heven
    omega
  · have eq : a*(p-t) = (a-y)*p+1 := by
      rw [Nat.mul_sub, Nat.sub_mul, mul_comm y p]
      have := Nat.mul_le_mul_left p hy.le
      rw [mul_comm p a] at this
      omega
    rw [eq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by nlinarith)]

def Avoid (p : ℕ) : Prop :=
  ∀ a : ℕ, 1 < a → Odd a → a^2 ≤ 2*p → ∀ y < a, p*y%a = 1 → Even y

set_option synthInstance.maxSize 4096 in
lemma seed {p : ℕ} (hp : p.Prime) (hl : 273^2 ≤ 2*p) (avoid : Avoid p) :
    (105 ∣ 2*p-1) ∨ (105 ∣ p+1) := by
  have hc : p.Coprime 105 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 105) hd
    omega)
  obtain ⟨y,hy,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by decide)
  have check (a : ℕ) (ha : 1 < a) (hd : a ∣ 105) : y%a ≠ 0 ∧ y%a%2 = 0 := by
    have hlt := Nat.le_of_dvd (by decide : 0 < 105) hd
    have eq : p*(y%a)%a = 1 := by
      rw [Nat.mul_mod_mod, ← Nat.mod_mod_of_dvd (p*y) hd, he, Nat.mod_eq_of_lt ha]
    have ho : Odd a := by
      obtain ⟨k,hk⟩ := hd
      exact Nat.Odd.of_mul_left (show Odd (a*k) by rw [← hk]; decide)
    exact ⟨fun h => by simp [h] at eq, Nat.even_iff.mp (avoid a ha ho
      (by nlinarith) _ (Nat.mod_lt y (by omega)) eq)⟩
  have table : ∀ i : Fin 105,
      (i.val%3 ≠ 0 ∧ i.val%3%2 = 0) → (i.val%5 ≠ 0 ∧ i.val%5%2 = 0) →
      (i.val%7 ≠ 0 ∧ i.val%7%2 = 0) → (i.val%21 ≠ 0 ∧ i.val%21%2 = 0) →
      (i.val%35 ≠ 0 ∧ i.val%35%2 = 0) → i.val = 2 ∨ i.val = 104 := by decide +kernel
  rcases table ⟨y, hy⟩ (check 3 (by decide) (by decide)) (check 5 (by decide) (by decide))
      (check 7 (by decide) (by decide)) (check 21 (by decide) (by decide))
      (check 35 (by decide) (by decide)) with h|h
  · change y = 2 at h
    subst y
    left
    omega
  · change y = 104 at h
    subst y
    right
    omega

lemma digit {p M d q : ℕ} (hp : p.Prime) (avoid : Avoid p)
    (hM : M = 2*p-1 ∨ M = p+1)
    (hd : 1 < d) (ho : Odd d) (hq : Odd q) (hs : (d*q)^2 ≤ 2*p)
    (hdiv : d ∣ M) :
    ∃ u < q, Even u ∧ d*q ∣ M+d*p*u := by
  have hqpos := hq.pos
  have ha : 1 < d*q := lt_of_lt_of_le hd (Nat.le_mul_of_pos_right _ hqpos)
  have hodd := ho.mul hq
  have hl : d*q < p := by
    have : 3 ≤ d*q := by have := Nat.odd_iff.mp hodd; omega
    nlinarith
  have hc : p.Coprime (d*q) := hp.coprime_iff_not_dvd.mpr fun e =>
    (not_le_of_gt hl) (Nat.le_of_dvd (by omega) e)
  obtain ⟨y,hy,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc ha
  have hev := avoid _ ha hodd hs _ hy he
  have h0 : y ≠ 0 := by rintro rfl; simp at he
  have h₂ : 2 ≤ y := by have := Nat.even_iff.mp hev; omega
  have hh := Nat.div_add_mod (p*y) (d*q)
  rw [he] at hh
  have hv : ∃ r < d*q, Even r ∧ d*q ∣ M+p*r := by
    rcases hM with h|h
    · refine ⟨y-2, by omega, ?_, p*y/(d*q), ?_⟩
      · rw [Nat.even_iff] at hev ⊢; omega
      · rw [h, Nat.mul_sub, mul_comm p 2]
        have hle := Nat.mul_le_mul_left p h₂
        rw [mul_comm p 2] at hle
        omega
    · refine ⟨d*q-y-1, by omega, ?_, p-p*y/(d*q), ?_⟩
      · have := Nat.odd_iff.mp hodd
        rw [Nat.even_iff] at hev ⊢
        omega
      · rw [h, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub, mul_one, mul_comm p (d*q)]
        have hh' := Nat.mul_le_mul_left p (show y+1 ≤ d*q by omega)
        rw [mul_add, mul_one, mul_comm p (d*q)] at hh'
        omega
  obtain ⟨r,hr,her,hdr⟩ := hv
  have hdr' : d ∣ r := (hp.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ d by
      intro hh'
      have := Nat.le_of_dvd (by omega) hh'
      have := Nat.le_mul_of_pos_right d hqpos
      omega)).symm.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right hdiv).mpr
        (dvd_trans (dvd_mul_right d q) hdr))
  obtain ⟨u,rfl⟩ := hdr'
  refine ⟨u, Nat.lt_of_mul_lt_mul_left hr, ?_, ?_⟩
  · rw [Nat.even_mul] at her
    exact her.resolve_left (Nat.not_even_iff_odd.mpr ho)
  · rwa [show d*p*u = p*(d*u) by ring]

/-- Two opposite multipliers force both lift digits to vanish. -/
lemma opposite {p M x q b c : ℕ} (hp : p.Prime) (avoid : Avoid p)
    (hM : M = 2*p-1 ∨ M = p+1)
    (hx : Odd x) (hq : Odd q) (hqp : q < p)
    (hb : Odd b) (hc : Odd c) (hb1 : 1 < b) (hc1 : 1 < c)
    (hadd : q ∣ b+c) (hcop : q.Coprime b)
    (hs : (x*b*q)^2 ≤ 2*p) (ht : (x*c*q)^2 ≤ 2*p)
    (hbM : x*b ∣ M) (hcM : x*c ∣ M) : x*q ∣ M := by
  have hx0 := hx.pos
  obtain ⟨u,hu,heu,hdu⟩ := digit hp avoid hM
    (lt_of_lt_of_le hb1 (Nat.le_mul_of_pos_left b hx0)) (hx.mul hb) hq hs hbM
  obtain ⟨v,hv,hev,hdv⟩ := digit hp avoid hM
    (lt_of_lt_of_le hc1 (Nat.le_mul_of_pos_left c hx0)) (hx.mul hc) hq ht hcM
  have h₁ : x*q ∣ M+x*b*p*u := dvd_trans ⟨b, by ring⟩ hdu
  have h₂ : x*q ∣ M+x*c*p*v := dvd_trans ⟨c, by ring⟩ hdv
  have h₃ : x*q ∣ x*(b+c)*p*v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ hadd) _) _
  have h₄ : x*q ∣ x*(b*p*(u+v)) := by
    apply (Nat.dvd_add_iff_right h₂).mpr
    rw [show M+x*c*p*v+x*(b*p*(u+v)) = M+x*b*p*u+x*(b+c)*p*v by ring]
    exact dvd_add h₁ h₃
  have hcp : q.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun h =>
    (not_le_of_gt hqp) (Nat.le_of_dvd hq.pos h))).symm
  have h₅ : q ∣ u+v := (hcop.mul_right hcp).dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul_iff_left hx0).mp h₄)
  obtain ⟨k,hk⟩ := h₅
  have hlt : k < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    omega
  have hu0 : u = 0 := by
    have := Nat.odd_iff.mp hq
    have := Nat.even_iff.mp (heu.add hev)
    interval_cases k <;> simp only [mul_zero, mul_one] at hk <;> omega
  simpa [hu0] using h₁

/-- Lift a whole power by reusing two fixed auxiliary divisors. -/
lemma powers {p M q b c : ℕ} (hp : p.Prime) (avoid : Avoid p)
    (hM : M = 2*p-1 ∨ M = p+1)
    (hq : Odd q) (hqp : q < p)
    (hb : Odd b) (hc : Odd c) (hb1 : 1 < b) (hc1 : 1 < c)
    (hb7 : b ≤ 7) (hc7 : c ≤ 7) (hadd : q ∣ b+c)
    (hcop : q.Coprime b) (hcop' : q.Coprime c) (hbm : b ∣ M) (hcm : c ∣ M)
    (e : ℕ) (he : (7*q^e)^2 ≤ 2*p) : q^e ∣ M := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hq0 := hq.pos
    have hle : 7*q^e ≤ 7*q^(e+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq0 (by omega))
    have hdiv := ih (le_trans (Nat.pow_le_pow_left hle 2) he)
    have hs (b : ℕ) (hb : b ≤ 7) : (q^e*b*q)^2 ≤ 2*p := by
      refine le_trans (Nat.pow_le_pow_left ?_ 2) he
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (q^e*q) hb]
    rw [pow_succ]
    exact opposite hp avoid hM (show Odd (q^e) from hq.pow) hq hqp hb hc hb1 hc1 hadd hcop
      (hs _ hb7) (hs _ hc7) ((hcop.pow_left e).mul_dvd_of_dvd_of_dvd hdiv hbm)
      ((hcop'.pow_left e).mul_dvd_of_dvd_of_dvd hdiv hcm)

/-- Pick an exponent whose next power has already crossed the short-row threshold. -/
lemma scale {p q : ℕ} (hl : 273^2 ≤ 2*p) (hq : 1 < q) :
    ∃ e : ℕ, (7*q^e)^2 ≤ 2*p ∧ 2*p < (7*q^(e+1))^2 := by
  let x := Nat.sqrt (2*p)
  have hx : 273 ≤ x := Nat.le_sqrt.mpr (by simpa [sq] using hl)
  refine ⟨Nat.log q (x/7), ?_, ?_⟩
  · rw [sq, ← Nat.le_sqrt, mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < 7)]
    exact Nat.pow_log_le_self _ (by omega)
  · rw [sq, ← Nat.sqrt_lt]
    have ht := Nat.lt_pow_succ_log_self hq (x/7)
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 7)).mp ht |>.trans_eq (mul_comm _ _)

theorem impossible {p M : ℕ} (hp : p.Prime) (hl : 273^2 ≤ 2*p)
    (avoid : Avoid p) (hM : M = 2*p-1 ∨ M = p+1) (h : 105 ∣ M) : False := by
  have h₇ : 7 ∣ M := dvd_trans (by decide : 7 ∣ 105) h
  have h₅ : 5 ∣ M := dvd_trans (by decide : 5 ∣ 105) h
  have h₃ : 3 ∣ M := dvd_trans (by decide : 3 ∣ 105) h
  have h₁₁ : 11 ∣ M := by
    have h' := opposite (x:=1) (b:=7) (c:=15) (q:=11) hp avoid hM
      (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) (by omega)
      (dvd_trans (by decide : 1*7 ∣ 105) h) (dvd_trans (by decide : 1*15 ∣ 105) h)
    simpa using h'
  have h₁₃ : 13 ∣ M := by
    have h' := opposite (x:=1) (b:=5) (c:=21) (q:=13) hp avoid hM
      (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) (by omega)
      (dvd_trans (by decide : 1*5 ∣ 105) h) (dvd_trans (by decide : 1*21 ∣ 105) h)
    simpa using h'
  obtain ⟨e,he,he'⟩ := scale (q:=3) hl (by decide)
  obtain ⟨f,hf,hf'⟩ := scale (q:=5) hl (by decide)
  have heM : 3^e ∣ M := powers (b:=5) (c:=7) hp avoid hM (by decide)
    (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₅ h₇ e he
  have hfM : 5^f ∣ M := powers (b:=3) (c:=7) hp avoid hM (by decide)
    (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₃ h₇ f hf
  have hfix : 1001 ∣ M :=
    (show Nat.Coprime 7 (11*13) by decide).mul_dvd_of_dvd_of_dvd h₇
      ((show Nat.Coprime 11 13 by decide).mul_dvd_of_dvd_of_dvd h₁₁ h₁₃)
  have hprod : 1001*(3^e*5^f) ∣ M :=
    (((show Nat.Coprime 1001 3 by decide).pow_right e).mul_right
      ((show Nat.Coprime 1001 5 by decide).pow_right f)).mul_dvd_of_dvd_of_dvd hfix
      (((show Nat.Coprime 3 5 by decide).pow e f).mul_dvd_of_dvd_of_dvd heM hfM)
  have hu := Nat.le_of_dvd (show 0 < M by omega) hprod
  have ht : 2*p < 7*3^(e+1)*(7*5^(f+1)) := by
    rcases le_total (7*3^(e+1)) (7*5^(f+1)) with ha | ha
    · exact he'.trans_le (by rw [sq]; exact Nat.mul_le_mul_left _ ha)
    · exact hf'.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ ha)
  rw [pow_succ, pow_succ] at ht
  have hm : M ≤ 2*p := by omega
  nlinarith only [ht, hu, hm, Nat.zero_le (3^e*5^f)]

/-- Uniform version, including primes for which 2p+1 is composite. -/
theorem large_prime (p : ℕ) (hp : p.Prime) (hl : 273^2 ≤ 2*p) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ a < b ∧ b < p ∧ a^2 ≤ 2*p+1 ∧ a*b%p=1 := by
  by_contra hn
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have avoid : Avoid p := by
    intro a ha ha' hs y hy he
    by_contra hy'
    exact hn (witness ho ha' ha hs hy he (Nat.not_even_iff_odd.mp hy'))
  rcases seed hp hl avoid with h | h
  · exact impossible hp hl avoid (Or.inl rfl) h
  · exact impossible hp hl avoid (Or.inr rfl) h

end ThetaShortPair

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_1_R1_H2_R1.H1 := by
  intro p hp hl _
  exact ThetaShortPair.large_prime p hp (by omega)
